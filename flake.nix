# =============================================================================
# agda-groups: Nix flake
#
# File: flake.nix
#
# `nix develop` drops you in a shell with exactly the Agda, standard library
# and Agda Universal Algebra Library (agda-algebras) this library is checked
# against, and the roadmap engine that keeps the plan.  `nix develop .#lean`
# drops you in a shell without Agda, for the checks that need none
# (`make check-lean`).  Both export ALGEBRAS, a directory holding the pinned
# agda-algebras' src/, which the barrel check reads (`make barrels`).
#
# `nix build .#agda-groups` builds this library with its interface files,
# for a downstream library to load (see "This library's package", below).
#
# Pinning:
#
#   +  agda-algebras, the library this one builds on, is a flake input,
#      pinned in its URL at commit 55e14417 of its master branch (the merge
#      of its pull request 646, which exports the library with its
#      interface files, on the released Agda 2.9.0 and standard library
#      2.4.1) and by flake.lock at that commit.  Since the URL names the
#      commit, `nix flake update` cannot move it; to move it, edit the URL,
#      run `nix flake lock`, check, and ask the cache for the new package
#      (README, "From another flake").
#   +  The Agda is the environment agda-algebras exports
#      (`packages.<system>.default`): the released Agda 2.9.0, built from
#      agda/agda at the tag v2.9.0 by Agda's own flake, with the released
#      standard library 2.4.1.  Neither comes from nixpkgs, so the one pin
#      above fixes the library, the compiler and the standard library
#      together.  Building that Agda from source takes about an hour; the
#      public Cachix cache `formalverification` holds it (see the README).
#   +  nixpkgs follows agda-algebras' own pin and supplies the rest of the
#      shell: make, git and gh.
#   +  The roadmap engine (williamdemeo/github-project) is an input of its
#      own, pinned by flake.lock, with its own nixpkgs; `nix flake update
#      github-project` moves it.
#
# Library resolution:
#
#   +  agda-algebras resolves to its package,
#      `packages.<system>.agda-algebras`: its sources, its library file and
#      an interface file for every module, built by Nix and served by the
#      cache `formalverification`.  The shell's libraries file names the
#      package's agda-algebras.agda-lib in the store, so Agda loads those
#      interfaces and checks none of its modules.  To use a checkout of
#      agda-algebras instead (one under development, say), enter the shell
#      with AGDA_ALGEBRAS_DIR set to its root; Agda then checks the modules
#      this library imports and writes their interfaces into that checkout,
#      and the shell does not check that it matches the pin.
#   +  Agda loads an interface from the store only if the check passes no
#      option that the interface's build did not, and the package's build
#      passes none but RTS options.  On the command line, `--exact-split` or
#      `-WnoUserWarning` makes Agda check the stored modules again and fail
#      writing their interfaces into the read-only store (`Failed to write
#      interface`, `permission denied`); RTS options, `--library` flags and
#      `--profile=modules` are harmless (Agda 2.9.0, 2026-11-30).  Options
#      belong in each module's OPTIONS pragma, where make safety holds them.
#   +  The shell writes a project-local AGDA_DIR (.agda/), so nothing in the
#      user's Agda configuration directory is consulted.  The standard
#      library's .agda-lib is read from the Agda environment's own library
#      file (its `libraryFile` attribute), so this flake never names the
#      standard library's store path or version itself; the library file
#      agda-groups.agda-lib asks for `standard-library-2.4`, which resolves
#      only to a 2.4 release.
#   +  The wrapper at .agda/bin/agda execs the environment's store path,
#      never `command -v agda`, which can resolve to the wrapper itself and
#      loop.  It passes --library-file after the Nix wrapper's own (Agda's
#      last flag wins) and --no-default-libraries, so a user's own defaults
#      file cannot contribute.
#
# This library's package:
#
#   +  `packages.<system>.agda-groups` holds the sources, agda-groups.agda-lib
#      and an interface file for every module, built as agda-algebras builds
#      its own, by the `mkDerivation` of the package set agda-algebras
#      exports (`legacyPackages.<system>.agdaPackages`), on the standard
#      library and agda-algebras' package.  CI pushes it to the cache on
#      pushes to main.  `legacyPackages.<system>.agdaPackages` is that set
#      with this package added, for the next library down.
#   +  `checks.<system>.downstream` checks, in the sandbox, a scratch module
#      that imports Groups.Finite.Group against the two packages, and
#      passes only if that module is the only one Agda checks.
#
# This flake needs Nix 2.28 or later, as agda-algebras' does: the agda/agda
# tree it locks holds empty directories that an older Nix drops when hashing.
# =============================================================================
{
  description = "agda-groups: finite group theory in Agda, on the Agda Universal Algebra Library";

  inputs = {
    # Commit 55e14417 of agda-algebras' master: the merge of its pull request
    # 646 (the library exported with its interface files).
    agda-algebras.url = "github:ualib/agda-algebras/55e144173775a1a955cc6dd4a838c5aa91a38cca";
    nixpkgs.follows = "agda-algebras/nixpkgs";
    github-project.url = "github:williamdemeo/github-project";
  };

  outputs = { self, nixpkgs, agda-algebras, github-project }:
    let
      systems = [
        "x86_64-linux"
        "aarch64-linux"
        "x86_64-darwin"
        "aarch64-darwin"
      ];

      forAllSystems = f:
        nixpkgs.lib.genAttrs systems (system:
          f { inherit system; pkgs = import nixpkgs { inherit system; }; });

      # The Agda environment agda-algebras exports: Agda 2.9.0 with the
      # standard library 2.4.1 registered in its own library file.
      mkAgdaEnv = system: agda-algebras.packages.${system}.default;

      # The package set agda-algebras builds from: the same Agda, the
      # standard library, agda-algebras with its interface files, and the
      # set's mkDerivation.
      mkAgdaPackages = system: agda-algebras.legacyPackages.${system}.agdaPackages;

      # What both shells hold besides Agda: make, git, gh and the engine.
      mkBasePackages = system: pkgs: [
        pkgs.gnumake
        pkgs.git
        pkgs.gh
        github-project.packages.${system}.gh-project-engine
      ];

      # Project-local AGDA_DIR, a libraries file naming agda-algebras'
      # package (or the checkout AGDA_ALGEBRAS_DIR names), and an agda
      # wrapper that passes --library-file again after the Nix wrapper's own
      # (Agda's last-flag-wins rule), with --no-default-libraries so a
      # user's own defaults file cannot contribute.
      mkAgdaShellSetup = agdaEnv: algebras: ''
        ROOT="$PWD"
        if command -v git >/dev/null 2>&1 && git rev-parse --show-toplevel >/dev/null 2>&1; then
          ROOT="$(git rev-parse --show-toplevel)"
        fi

        export AGDA_DIR="$ROOT/.agda"
        mkdir -p "$AGDA_DIR"

        if [ -n "''${AGDA_ALGEBRAS_DIR:-}" ]; then
          ALGEBRAS="$AGDA_ALGEBRAS_DIR"
        else
          ALGEBRAS="${algebras}"
        fi
        export ALGEBRAS

        {
          cat "${agdaEnv.libraryFile}"
          echo "$ALGEBRAS/agda-algebras.agda-lib"
          echo "$ROOT/agda-groups.agda-lib"
        } > "$AGDA_DIR/libraries"
        echo "standard-library" > "$AGDA_DIR/defaults"

        mkdir -p "$AGDA_DIR/bin"
        cat > "$AGDA_DIR/bin/agda" <<EOF
#!/usr/bin/env bash
exec "${agdaEnv}/bin/agda" \\
  --no-default-libraries \\
  --library-file "$AGDA_DIR/libraries" \\
  --library standard-library \\
  --library agda-algebras \\
  --library agda-groups \\
  "\$@"
EOF
        chmod +x "$AGDA_DIR/bin/agda"
        export PATH="$AGDA_DIR/bin:$PATH"
      '';

      # ---- This library, with its interface files -------------------------
      # The package holds the sources, agda-groups.agda-lib and an interface
      # file for every module, under _build/<Agda version>/agda/, where Agda
      # looks for them; a downstream that registers the package's library
      # file loads the interfaces and checks no module of this library.
      #
      # The source is src/'s modules and the library file alone, so a change
      # to the documentation, the scripts or CI reuses the cached package.
      # The generated aggregator is left out (a checkout built as a path:
      # flake may hold it), and `--build-library` checks every module under
      # the library file's `include:` instead.
      #
      # The build passes Agda no option at all, only the heap bounds of `make
      # check`, which are RTS options and leave the interfaces as a check
      # without them would write them: an interface built under an option
      # that the importing check does not use is checked again, and a
      # downstream cannot write into the store.  The install check fails the
      # build if any module lacks its interface.
      librarySrc = let fs = nixpkgs.lib.fileset; in fs.toSource {
        root = ./.;
        fileset = fs.unions [
          ./agda-groups.agda-lib
          (fs.fileFilter
            (f: nixpkgs.lib.hasSuffix ".lagda.md" f.name
                || (f.hasExt "agda" && f.name != "EverythingGroups.agda"))
            ./src)
        ];
      };

      mkAgdaGroups = ap: ap.mkDerivation {
        pname = "agda-groups";
        version = "0.1-dev";
        src = librarySrc;
        buildInputs = [ ap.standard-library ap.agda-algebras ];

        buildPhase = ''
          runHook preBuild
          agda +RTS -M6G -A128M -RTS --build-library
          runHook postBuild
        '';

        doInstallCheck = true;
        installCheckPhase = ''
          runHook preInstallCheck
          cd "$out"
          builds=( _build/*/agda )
          if [ "''${#builds[@]}" -ne 1 ] || [ ! -d "''${builds[0]}" ]; then
            echo "expected one interface directory, found: ''${builds[*]}"
            exit 1
          fi
          modules=0
          missing=0
          while IFS= read -r f; do
            m="''${f%.lagda.md}"
            m="''${m%.agda}"
            modules=$((modules + 1))
            if [ ! -f "''${builds[0]}/$m.agdai" ]; then
              echo "no interface for $f"
              missing=$((missing + 1))
            fi
          done < <(find src \( -name '*.lagda.md' -o -name '*.agda' \) | LC_ALL=C sort)
          if [ "$modules" -eq 0 ] || [ "$missing" -ne 0 ]; then
            echo "$missing of $modules modules have no interface"
            exit 1
          fi
          echo "every one of the $modules modules has its interface in ''${builds[0]}"
          runHook postInstallCheck
        '';

        meta = {
          description = "agda-groups, finite group theory in Agda, with its interface files";
          homepage = "https://github.com/ualib/agda-groups";
          license = nixpkgs.lib.licenses.asl20;
          platforms = nixpkgs.lib.platforms.unix;
        };
      };
    in
    {
      formatter = forAllSystems ({ pkgs, ... }: pkgs.nixpkgs-fmt);

      devShells = forAllSystems ({ system, pkgs }:
        let
          agdaEnv = mkAgdaEnv system;
          algebras = agda-algebras.packages.${system}.agda-algebras;
        in
        {
          default = pkgs.mkShell {
            name = "agda-groups-dev";

            packages = [ agdaEnv ] ++ mkBasePackages system pkgs;

            LANG = "C.UTF-8";
            LC_ALL = "C.UTF-8";

            shellHook = ''
              ${mkAgdaShellSetup agdaEnv algebras}

              echo ""
              echo "agda-groups dev shell"
              echo "   Agda          : ${agdaEnv.version}    ($(agda --version 2>/dev/null | head -n1))"
              echo "   stdlib        : $(cat "${agdaEnv.libraryFile}")"
              echo "   agda-algebras : $ALGEBRAS"
              echo "   AGDA_DIR      : $AGDA_DIR"
              echo ""

              case "${agdaEnv.version}" in
                2.9.*) : ;;
                *) echo "warning: expected Agda 2.9.x, got ${agdaEnv.version}" ;;
              esac
            '';
          };

          # The shell without Agda, for `make check-lean`: the options check,
          # the barrel check, their cases and the plan's lint.  The barrel
          # check reads agda-algebras' sources, which the flake input's store
          # path holds, so this shell fetches neither Agda nor the package.
          lean = pkgs.mkShell {
            name = "agda-groups-lean";
            packages = mkBasePackages system pkgs;
            ALGEBRAS = "${agda-algebras}";
            LANG = "C.UTF-8";
            LC_ALL = "C.UTF-8";
          };
        });

      # This library with its interface files; CI pushes it to the cache
      # `formalverification` on pushes to main.
      packages = forAllSystems ({ system, ... }: {
        agda-groups = mkAgdaGroups (mkAgdaPackages system);
      });

      # ---- A downstream check against the two packages --------------------
      # A scratch library that depends on the standard library, agda-algebras
      # and this one checks a module importing Groups.Finite.Group (which
      # imports modules of all three), with a libraries file that names the
      # three packages, as a downstream shell writes it.  The check passes
      # only if Agda checks the scratch module alone: every interface it
      # needs loads from the store, where a recheck could not write (the
      # sandbox's store is read-only).
      checks = forAllSystems ({ system, pkgs }:
        let
          agdaEnv = mkAgdaEnv system;
          algebras = agda-algebras.packages.${system}.agda-algebras;
          library = self.packages.${system}.agda-groups;
        in
        {
          downstream = pkgs.runCommand "agda-groups-downstream-check"
            (nixpkgs.lib.optionalAttrs (! pkgs.stdenv.hostPlatform.isDarwin) {
              LC_ALL = "C.UTF-8";
            })
            ''
              mkdir work
              cd work
              export AGDA_DIR="$PWD/.agda"
              mkdir -p "$AGDA_DIR"
              {
                cat ${agdaEnv.libraryFile}
                echo "${algebras}/agda-algebras.agda-lib"
                echo "${library}/agda-groups.agda-lib"
              } > "$AGDA_DIR/libraries"
              : > "$AGDA_DIR/defaults"
              printf '%s\n' 'name: downstream' \
                'depend: standard-library-2.4 agda-algebras agda-groups' \
                'include: .' > downstream.agda-lib
              printf '%s\n' '{-# OPTIONS --without-K --exact-split --safe #-}' \
                'module Downstream where' \
                'open import Groups.Finite.Group' > Downstream.agda
              status=0
              ${agdaEnv}/bin/agda --no-default-libraries \
                --library-file "$AGDA_DIR/libraries" Downstream.agda \
                > log 2>&1 || status=$?
              cat log
              checked=$(grep -c 'Checking' log || true)
              if [ "$status" -ne 0 ] || [ "$checked" -ne 1 ] \
                  || ! grep -q '^Checking Downstream ' log; then
                echo "expected Downstream alone to be checked, exit 0;" \
                  "got exit $status and $checked Checking lines"
                exit 1
              fi
              mkdir -p "$out"
              cp log "$out/log"
            '';
        });

      # ---- The Agda package set, for downstream libraries -----------------
      # agda-algebras' set (the pinned Agda, the standard library,
      # agda-algebras and mkDerivation) with this library added, so that a
      # downstream library builds its own package on both and takes
      # `agda.withPackages [ standard-library agda-algebras agda-groups ]`.
      legacyPackages = forAllSystems ({ system, ... }: {
        agdaPackages = mkAgdaPackages system // {
          agda-groups = self.packages.${system}.agda-groups;
        };
      });

      # `nix run .#update -- docs/GITHUB_PROJECT.md`, pinned by this
      # project's own flake.lock.
      apps = forAllSystems ({ system, ... }: github-project.apps.${system});
    };
}
