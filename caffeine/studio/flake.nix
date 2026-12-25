{
  description = "Caffeine studio: a GPUI interface module and an Emscripten checker module";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
    rust-overlay.url = "github:oxalica/rust-overlay";
    rust-overlay.inputs.nixpkgs.follows = "nixpkgs";
  };

  outputs = { self, nixpkgs, rust-overlay }:
    let
      system = "x86_64-linux";
      pkgs = import nixpkgs { inherit system; overlays = [ rust-overlay.overlays.default ]; };
      rust = pkgs.rust-bin.stable."1.100.1".minimal.override {
        targets = [ "wasm32-unknown-unknown" "wasm32-unknown-emscripten" ];
        extensions = [ "rustfmt" ];
      };
      # CMake, Ninja and Python build the Z3 archive the worker links.
      tools = [ rust pkgs.wasm-bindgen-cli_0_2_127 pkgs.emscripten pkgs.cmake pkgs.ninja pkgs.python3 ];
      # The worker depends on crates outside this folder, which a flake rooted here
      # cannot see, so the site is built from the working tree by build.sh.
      build = pkgs.writeShellApplication {
        name = "caffeine-studio-build";
        runtimeInputs = tools;
        text = ''
          export EMSCRIPTEN_SEED_CACHE=${pkgs.emscripten}/share/emscripten/cache
          exec bash "''${1:-$PWD}/build.sh"
        '';
      };
      serverConfig = pkgs.writeText "Caddyfile" ''
        {
          admin off
          persist_config off
        }

        http://:{$CAFFEINE_STUDIO_PORT} {
          bind 127.0.0.1
          root * {$CAFFEINE_STUDIO_SITE}
          encode zstd gzip
          file_server
        }
      '';
      serve = pkgs.writeShellApplication {
        name = "caffeine-studio-serve";
        text = ''
          export CAFFEINE_STUDIO_PORT="''${1:-8790}"
          export CAFFEINE_STUDIO_SITE="''${CAFFEINE_STUDIO_SITE:-''${CAFFEINE_STUDIO_BUILD:-/var/tmp/caffeine-studio-build}/site}"
          test -f "$CAFFEINE_STUDIO_SITE/index.html" || { echo "no site at $CAFFEINE_STUDIO_SITE: run build.sh first" >&2; exit 1; }
          exec ${pkgs.caddy}/bin/caddy run --config ${serverConfig} --adapter caddyfile
        '';
      };
    in
    {
      packages.${system}.default = build;
      apps.${system} = {
        default = self.apps.${system}.serve;
        build = {
          type = "app";
          program = "${build}/bin/caffeine-studio-build";
          meta.description = "Build the studio site from the working tree";
        };
        serve = {
          type = "app";
          program = "${serve}/bin/caffeine-studio-serve";
          meta.description = "Serve the built studio site on localhost";
        };
      };
      devShells.${system}.default = pkgs.mkShell {
        packages = tools;
        EMSCRIPTEN_SEED_CACHE = "${pkgs.emscripten}/share/emscripten/cache";
      };
    };
}
