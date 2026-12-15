{
  description = "rocq-bottom: build environment";

  inputs.nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";

  outputs = { self, nixpkgs }:
    let
      systems = [ "x86_64-linux" "aarch64-linux" "x86_64-darwin" "aarch64-darwin" ];
      forAll = f: nixpkgs.lib.genAttrs systems (s: f nixpkgs.legacyPackages.${s});
    in {
      # `nix develop -c make all validate` builds and checks the library.
      devShells = forAll (pkgs:
        let
          rocq = pkgs.rocqPackages;
          # The OCaml Rocq was built with, so the extracted code links against it.
          ocamlPkgs = rocq.rocq-core.ocamlPackages;
        in {
          default = pkgs.mkShell {
            packages = [
              rocq.rocq-core
              rocq.stdlib
              ocamlPkgs.ocaml
              ocamlPkgs.findlib
              ocamlPkgs.dune_3
              ocamlPkgs.zarith
              pkgs.gnumake
            ];
          };
        });
    };
}
