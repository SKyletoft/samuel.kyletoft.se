{
	description = "samuel.kyletoft.se";

	inputs = {
		nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
		cv = {
			url = "github:SKyletoft/cv";
			inputs.nixpkgs.follows = "nixpkgs";
		};
		valkompass = {
			url = "github:SKyletoft/valkompass_2022";
			inputs.nixpkgs.follows = "nixpkgs";
		};
	};

	outputs = { self, nixpkgs, cv, valkompass }:
	let
		systems = [ "x86_64-linux" "aarch64-linux" ];
		forAllSystems = f: nixpkgs.lib.genAttrs systems (system: f nixpkgs.legacyPackages.${system});
	in {
		packages = forAllSystems (pkgs:
		let
			cvPackage = cv.packages.${pkgs.stdenv.hostPlatform.system}.default;
			valkompassPackage = valkompass.packages.${pkgs.stdenv.hostPlatform.system}.default;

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
					install -Dm644 ${cvPackage}/en.pdf $out/cv/en/CV.pdf
					install -Dm644 ${cvPackage}/sv.pdf $out/cv/sv/CV.pdf
					cp -r ${valkompassPackage} $out/valkompass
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
