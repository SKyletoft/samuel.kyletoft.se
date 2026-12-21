{
	description = "samuel.kyletoft.se";

	inputs.nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";

	outputs = { self, nixpkgs }:
	let
		systems = [ "x86_64-linux" "aarch64-linux" ];
		forAllSystems = f: nixpkgs.lib.genAttrs systems (system: f nixpkgs.legacyPackages.${system});
	in {
		packages = forAllSystems (pkgs:
		let
			website = pkgs.stdenvNoCC.mkDerivation {
				pname = "samuel.kyletoft.se";
				version = "0.1.0";
				src = ./.;

				nativeBuildInputs = with pkgs; [
					gnumake
					pandoc
				];

				buildPhase = ''
					runHook preBuild
					make clean
					make -j
					runHook postBuild
				'';

				installPhase = ''
					runHook preInstall
					mkdir -p $out
					cp -r . $out/
					rm -rf $out/.git $out/.gitignore $out/.envrc $out/.editorconfig
					runHook postInstall
				'';
			};
		in {
			default = website;
			website = website;
		});

		devShells = forAllSystems (pkgs: {
			default = pkgs.mkShell {
				packages = with pkgs; [
					gnumake
					pandoc
				];
			};
		});
	};
}
