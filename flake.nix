{
  description = "Vow, a language for Cardano protocols";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixpkgs-unstable";
    rust-overlay = {
      url = "github:oxalica/rust-overlay";
      inputs.nixpkgs.follows = "nixpkgs";
    };
  };

  outputs = { nixpkgs, rust-overlay, ... }:
    let
      inherit (nixpkgs) lib;

      # The names and hashes of the release archives for each system.
      systems = {
        x86_64-linux = {
          roc = { name = "linux_x86_64"; hash = "sha256-QPPkP3YtvxhZcgFzmm9kW63NBe2/nqNTgFxUU6kzbP0="; };
          aiken = { name = "x86_64-unknown-linux-musl"; hash = "sha256-w3iszNr5Uz8zdepiPJSNPcsh9+jF7Lt0EWLFNlNHCxM="; };
          zig = { name = "x86_64-linux"; hash = "sha256-NYGGPjy8/Q/ODvxoLOfp6T2pZmipd3kdNWom0qfpsXo="; };
        };
        aarch64-linux = {
          roc = { name = "linux_arm64"; hash = "sha256-Y1w4oBKP3HfP5PIl7NLiE+JPBP5l48y6/qXKIOBB0B8="; };
          aiken = { name = "aarch64-unknown-linux-musl"; hash = "sha256-+uoktgynU8Pv5l/xvR22JiIIhXXhcCNJxbhKdasmtLw="; };
          zig = { name = "aarch64-linux"; hash = "sha256-oVRtVkbrGEQ3kY1mNcprdioOiJ6sCc73IO56HtP+d5U="; };
        };
        aarch64-darwin = {
          roc = { name = "macos_apple_silicon"; hash = "sha256-YUPtfrK1vrrvpsS0j5fe3g6XZE1P3gdrYlgHbL7PxQQ="; };
          aiken = { name = "aarch64-apple-darwin"; hash = "sha256-X6pS+0Zmhq1RHADhuFwNPrBiCxMZKwZOEW+AiS5BlnY="; };
          zig = { name = "aarch64-macos"; hash = "sha256-dfG8eh6YUvF+yaDBiV92fE7FbUa8ioNJIO7OHQNZ3Y0="; };
        };
      };

      perSystem = system: archives:
        let
          pkgs = nixpkgs.legacyPackages.${system}.extend rust-overlay.overlays.default;

          # The releases are static, so they run as they are.
          released = pname: version: url: hash: pkgs.stdenvNoCC.mkDerivation {
            inherit pname version;
            src = pkgs.fetchurl { inherit url hash; };
            installPhase = "install -Dm755 ${pname} $out/bin/${pname}";
            dontFixup = true;
          };
          roc = released "roc" "0.1.0"
            "https://github.com/roc-lang/roc/releases/download/0.1.0/roc-${archives.roc.name}-0.1.0.tar.gz"
            archives.roc.hash;
          aiken = released "aiken" "1.1.24"
            "https://github.com/aiken-lang/aiken/releases/download/v1.1.24/aiken-${archives.aiken.name}.tar.gz"
            archives.aiken.hash;
          # Zig finds its library next to its executable.
          zig = pkgs.stdenvNoCC.mkDerivation {
            name = "zig-0.17.1";
            src = pkgs.fetchurl {
              url = "https://ziglang.org/download/0.17.1/zig-${archives.zig.name}-0.17.1.tar.xz";
              inherit (archives.zig) hash;
            };
            installPhase = "mkdir -p $out/bin && cp -r zig lib $out/bin";
            dontFixup = true;
          };

          # The platform that `src/main.roc` names, and the package that it names in turn. Roc would download them.
          rocPackages = [
            (pkgs.fetchurl {
              url = "https://github.com/roc-lang/basic-cli/releases/download/0.29.0/9WyaGWRAjfxQYBS6Q1BkXR3F1mauDvLUzQDaQmLVAWWC.tar.zst";
              hash = "sha256-Vv51ofpSvEVCcjHM8Jjuh3SD22sxx3EBSC9tZ3l9Vao=";
            })
            (pkgs.fetchurl {
              url = "https://github.com/roc-lang/http/releases/download/1.0.0/6ZUwqYhCS8PU9Mo6MF7oV82ET2o7KYb57CLKDq4cq4sS.tar.zst";
              hash = "sha256-6e+qlQ5y9vds326vAEJFcvppsEumEnMjV6wEU2ePArQ=";
            })
          ];

          vow = pkgs.stdenvNoCC.mkDerivation {
            name = "vow";
            src = lib.fileset.toSource { root = ./.; fileset = ./src; };
            nativeBuildInputs = [ roc pkgs.zstd ];
            buildPhase = ''
              export XDG_CACHE_HOME=$TMPDIR/cache
              for archive in ${toString rocPackages}; do
                folder=$XDG_CACHE_HOME/roc/packages/$(basename "$archive" .tar.zst | cut -d- -f2-)
                mkdir -p "$folder"
                tar --zstd -xf "$archive" -C "$folder"
              done
              roc build src/main.roc --specialize=no --output=vow
            '';
            installPhase = "install -Dm755 vow $out/bin/vow";
            dontFixup = true;
            meta.mainProgram = "vow";
          };

          # The page that runs the compiler in the browser.
          web = pkgs.stdenvNoCC.mkDerivation {
            name = "vow-web";
            src = lib.fileset.toSource { root = ./.; fileset = lib.fileset.unions [ ./src ./web ./protocols ]; };
            nativeBuildInputs = [ roc zig ];
            buildPhase = "XDG_CACHE_HOME=$TMPDIR ZIG_GLOBAL_CACHE_DIR=$TMPDIR/zig sh web/build $out";
            dontInstall = true;
            dontFixup = true;
          };
        in
        {
          packages = { default = vow; inherit web; };
          # Everything that `./verify` needs.
          devShells.default = pkgs.mkShell {
            packages = [ roc aiken zig pkgs.nodejs pkgs.perl (pkgs.rust-bin.fromRustupToolchainFile ./measure/rust-toolchain.toml) ];
          };
        };

      each = lib.mapAttrs perSystem systems;
    in
    {
      packages = lib.mapAttrs (_: s: s.packages) each;
      devShells = lib.mapAttrs (_: s: s.devShells) each;
    };
}
