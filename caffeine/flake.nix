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
        cargoTestFlags = [ "-p" "caffeine-rational" "-p" "caffeine-front" "-p" "caffeine-kernel" "-p" "caffeine-steps" "-p" "caffeine-evidence" "-p" "caffeine-discovery" ];
        meta.mainProgram = "caffeine";
      };
    in {
      devShells.${system} = {
        proofs = pkgs.mkShell { packages = [ pkgs.lean4 ]; };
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
      checks.${system} = {
        default = checker;
        arithmetic = pkgs.runCommand "caffeine-arithmetic-rules" {
          nativeBuildInputs = [ pkgs.lean4 ];
        } ''
          cd ${./verification}
          mkdir -p "$out/Arithmetic"
          export LEAN_PATH="$out"
          for unit in Sparse Rules Replay; do
            lean -DwarningAsError=true -o "$out/Arithmetic/$unit.olean" "Arithmetic/$unit.lean"
          done
          lean -DwarningAsError=true -o "$out/Arithmetic/Euclidean.olean" Arithmetic/Euclidean.lean > "$out/audit"
          lean -DwarningAsError=true -o "$out/Arithmetic/Division.olean" Arithmetic/Division.lean >> "$out/audit"
          lean -DwarningAsError=true -o "$out/Arithmetic/DivisionZero.olean" Arithmetic/DivisionZero.lean >> "$out/audit"
          lean -DwarningAsError=true -o "$out/Arithmetic.olean" Arithmetic.lean >> "$out/audit"
          cat "$out/audit"
          test "$(grep -c "^#print axioms " Arithmetic.lean)" -ge 20
          test "$(grep -c "^#print axioms " Arithmetic/Euclidean.lean)" -ge 19
          test "$(grep -c "^#print axioms " Arithmetic/Division.lean)" -ge 27
          test "$(grep -c "^#print axioms " Arithmetic/DivisionZero.lean)" -eq 7
          test "$(wc -l < "$out/audit")" -eq "$(grep -h "^#print axioms " Arithmetic.lean Arithmetic/Euclidean.lean Arithmetic/Division.lean Arithmetic/DivisionZero.lean | wc -l)"
          if grep -Ev "(does not depend on any axioms|depends on axioms: \[propext\])$" "$out/audit"; then
            exit 1
          fi
          bash check-real.sh
        '';
      };
      apps.${system}.default = {
        type = "app";
        meta.description = "Check Caffeine proofs independently";
        program = "${checker}/bin/caffeine";
      };
    };
}
