{
  description = "Caffeine independent proof checker";
  inputs.nixpkgs.url = "nixpkgs";
  outputs = { self, nixpkgs }:
    let
      system = "x86_64-linux";
      pkgs = nixpkgs.legacyPackages.${system};
      checker = pkgs.rustPlatform.buildRustPackage {
        pname = "caffeine";
        version = "0.1.0";
        src = pkgs.lib.cleanSource ./.;
        cargoLock.lockFile = ./Cargo.lock;
        cargoBuildFlags = [ "-p" "caffeine-front" ];
        cargoTestFlags = [ "-p" "caffeine-front" "-p" "caffeine-kernel" "-p" "caffeine-evidence" "-p" "caffeine-discovery" ];
        meta.mainProgram = "caffeine";
      };
    in {
      devShells.${system} = {
        default = pkgs.mkShell {
          packages = with pkgs; [ cargo rustc rustfmt clippy ninja cmake python3 ];
        };
        review = pkgs.mkShellNoCC {
          packages = [
            pkgs.git
            (pkgs.python3.withPackages (ps: [ ps.tree-sitter ] ++ (with ps.tree-sitter-grammars; [
              tree-sitter-bash tree-sitter-javascript tree-sitter-cpp tree-sitter-python tree-sitter-rust
            ])))
          ];
        };
      };
      packages.${system}.default = checker;
      checks.${system}.default = checker;
      apps.${system}.default = {
        type = "app";
        meta.description = "Check Caffeine proofs independently";
        program = "${checker}/bin/caffeine";
      };
    };
}
