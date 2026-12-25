{
  inputs.nixpkgs.url = "https://releases.nixos.org/nixos/unstable/nixos-26.11pre1046609.643809054d65/nixexprs.tar.xz";
  inputs.rust-overlay.url = "github:oxalica/rust-overlay/67021b279bfffe654a0201ede805748a255ae5a7";
  inputs.rust-overlay.inputs.nixpkgs.follows = "nixpkgs";
  outputs = { nixpkgs, rust-overlay, ... }:
    let
      system = "x86_64-linux";
      pkgs = import nixpkgs { inherit system; overlays = [ (import rust-overlay) ]; };
      rust = pkgs.rust-bin.nightly."2026-11-25".minimal.override {
        extensions = [ "rustc-dev" "rust-src" ];
        targets = [ "wasm32-unknown-unknown" "wasm32-unknown-emscripten" ];
      };
    in {
      packages.${system}.default = rust;
      devShells.${system}.default = pkgs.mkShell {
        packages = [ rust pkgs.nodejs ];
        CHARON_TOOLCHAIN_IS_IN_PATH = "1";
        NIX_LD_LIBRARY_PATH = pkgs.lib.makeLibraryPath [ rust ];
      };
    };
}
