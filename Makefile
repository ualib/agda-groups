# File: Makefile
#
# Two jobs: checking the library, and keeping the plan.  `make help` (the
# default) lists the targets.
#
# Checking the library, from the repository root inside `nix develop`, so
# that `agda` is the wrapper that knows the pinned standard library and
# agda-algebras (see flake.nix), as follows:
#
#   make check         The options check (make safety) and the barrel
#                      check (make barrels), then Agda on the aggregator
#                      with a heap limit, then the plan's lint.
#   make check-lean    The options check and the barrel check, their cases
#                      (make safety-test, make barrels-test) and the plan's
#                      lint, with no Agda; `nix develop .#lean` is the
#                      shell without Agda.
#   make safety        scripts/check-safety.sh on src/ and the library file.
#   make safety-test   scripts/test-check-safety.sh, the check's cases.
#   make barrels       scripts/check-barrels.sh on src/ and the sources of
#                      the pinned agda-algebras, $(ALGEBRAS)/src, which
#                      both shells set.
#   make barrels-test  scripts/test-check-barrels.sh, the check's cases.
#   make probes        The options check over probes/, then Agda on each
#                      probe module, under a heap limit and a timeout.
#   make probe-times   scripts/check-probe-times.sh: each probe module
#                      under Agda's profile, each definition's time against
#                      the bound written beside it.
#   make probe-report  The same, printing every listed time and failing
#                      only where Agda does.
#   make probe-times-test
#                      scripts/test-check-probe-times.sh, the guard's cases.
#   make clean         Remove this library's interface files and the
#                      aggregator (agda-algebras' are in its package, in
#                      the Nix store).
#
# The aggregator, src/EverythingGroups.agda, imports every module under
# src/.  It is generated and gitignored, so that one run of Agda checks the
# whole library; it is a PHONY target, always regenerated, so that a module
# added or removed is picked up; and it is listed by `find` rather than by
# git, so that an untracked module is checked too.
#
# Keeping the plan: `make populate` and `make update` are the two
# directions of the contract stated in the README.
#
# The engine (gh_project_*.py) has exactly one home — the
# williamdemeo/github-project repository — and this Makefile finds it
# through whichever channel is available, in order:
#
#   local     scripts/gh_project_populate.py exists in THIS tree — the
#             engine repository itself, or a template copy that has not
#             yet run `make init`
#   path      gh-project-* CLIs on PATH — a Nix dev shell with the
#             engine package (see templates/consumer/flake.nix), a
#             `nix profile install`, or a future pipx install
#   checkout  GHPROJECT_DIR points at a checkout of the engine repo
#
# Variables:
#   AGDA           the agda to run      (default: the one on PATH)
#   AGDA_OPTS      extra agda flags
#   PROBE_TIME     the timeout of one probe module, in seconds (default 900)
#   PROBE_SCALE    a factor on every bound of a probe's time (default 1)
#   PROBE_PRINT    set to 1 to have make probe-times print each listed time
#   ALGEBRAS       a directory holding the pinned agda-algebras' src/
#                  (set by both shells)
#   PLAN           plan file            (default: docs/GITHUB_PROJECT.md)
#   REPO           owner/name override  (default: the plan file's
#                                        **Repository**: header)
#   PYTHON         interpreter          (default: python3)
#   GHPROJECT_DIR  engine checkout path (checkout channel only)
#   NO_ENV_PREFIX  set (to anything) wherever gh authenticates *through*
#                  GH_TOKEN/GITHUB_TOKEN — GitHub Actions included; by
#                  default the engine strips those variables so they
#                  cannot shadow a keychain-stored token.

PYTHON ?= python3
PLAN   ?= docs/GITHUB_PROJECT.md
SRCDIR := src
AGDA   ?= agda
AGDA_OPTS ?=
# A directory holding the pinned agda-algebras' src/: both shells export
# it, and the recipe of `barrels` reads it from the environment, so that
# make prints the command as written.
ALGEBRAS ?=
export ALGEBRAS
# A heap limit of 6 GiB, as in agda-lattices: a check that needs more
# fails rather than taking the machine.
RTS_OPTS := +RTS -M6G -A128M -RTS
AGGREGATOR := $(SRCDIR)/EverythingGroups.agda
REPO   ?=
GHPROJECT_DIR ?=

FLAGS := $(if $(REPO),--repo $(REPO)) $(if $(NO_ENV_PREFIX),--no-env-prefix)

ifneq (,$(wildcard scripts/gh_project_populate.py))
  ENGINE_MODE := local
  POPULATE := $(PYTHON) scripts/gh_project_populate.py
  UPDATE   := $(PYTHON) scripts/gh_project_update.py
  LINT     := $(PYTHON) scripts/gh_project_lint.py
else ifneq (,$(shell command -v gh-project-update 2>/dev/null))
  ENGINE_MODE := path
  POPULATE := gh-project-populate
  UPDATE   := gh-project-update
  LINT     := gh-project-lint
else ifneq (,$(wildcard $(GHPROJECT_DIR)/scripts/gh_project_populate.py))
  ENGINE_MODE := checkout
  POPULATE := $(PYTHON) $(GHPROJECT_DIR)/scripts/gh_project_populate.py
  UPDATE   := $(PYTHON) $(GHPROJECT_DIR)/scripts/gh_project_update.py
  LINT     := $(PYTHON) $(GHPROJECT_DIR)/scripts/gh_project_lint.py
else
  ENGINE_MODE := missing
endif

.PHONY: help check check-lean safety safety-test barrels barrels-test \
        probes probe-times probe-report probe-times-test clean $(AGGREGATOR) \
        populate-dry populate update update-check lint test init \
        guard-gh guard-engine engine-mode
.DEFAULT_GOAL := help

# In `path` mode the resolved CLI is (typically) a Nix wrapper carrying
# its own `gh` on a wrapped PATH, so probing the caller's ambient PATH
# would fail a `nix profile install` user whose tooling actually works;
# the CLI reports its own error if gh is genuinely absent.  local and
# checkout modes run bare python3 scripts and do need ambient gh.
ifeq ($(ENGINE_MODE),path)
GH_GUARD :=
else
GH_GUARD := guard-gh
endif

help: ## Show this help
	@grep -hE '^[a-zA-Z][a-zA-Z0-9_-]*:.*## ' $(MAKEFILE_LIST) \
	  | awk 'BEGIN {FS = ":.*## "} {printf "  \033[1m%-14s\033[0m %s\n", $$1, $$2}'

# -- Checking the library ------------------------------------------------

check: safety barrels $(AGGREGATOR) ## Check the options and the barrels, type-check every module, then lint the plan
	$(AGDA) $(RTS_OPTS) $(AGDA_OPTS) $(AGGREGATOR)
	@$(MAKE) --no-print-directory lint

check-lean: safety safety-test barrels barrels-test probe-times-test lint ## The options and barrel checks, their cases, the cases of the probes' guard and the plan's lint, with no Agda

safety: ## Every module of src/ and probes/ has the one pragma, no postulate and no unsafe pragma
	bash scripts/check-safety.sh $(SRCDIR) agda-groups.agda-lib
	bash scripts/check-safety.sh probes agda-groups.agda-lib

safety-test: ## Run the cases of the options check
	bash scripts/test-check-safety.sh

barrels: ## No module but a barrel imports a barrel, of this library or agda-algebras
	bash scripts/check-barrels.sh $(SRCDIR) "$$ALGEBRAS/src"

barrels-test: ## Run the cases of the barrel check
	bash scripts/test-check-barrels.sh

# The probes of issue 58 live in probes/, outside src/, so neither the
# aggregator nor the Nix package carries them, and `make check` does not
# run them; CI runs this target after it, and `make safety` reads probes/
# too, so the lean tier checks their options.  Each times comparisons of
# one kind, read with --profile=definitions (probes/README.md).  This
# target checks that they still check: the options check over the
# directory, then Agda on each module under a heap limit and a timeout.
PROBES     := $(sort $(wildcard probes/Scratch/*.agda))
PROBE_TIME ?= 900

probes: ## Check the probe modules of probes/: the options check, then Agda on each under a heap limit and a timeout
	bash scripts/check-safety.sh probes agda-groups.agda-lib
	@for f in $(PROBES); do \
	  echo "timeout $(PROBE_TIME) $(AGDA) +RTS -M4G -RTS -i probes $$f"; \
	  timeout $(PROBE_TIME) $(AGDA) +RTS -M4G -RTS -i probes $$f || exit 1; \
	done

# The guard on the probes' times (issue 59): each probe module under
# --profile=definitions, its interface removed first, and each definition's
# time against the bound written beside it in the module (`-- bound: N
# ms`).  A definition that the profile does not list took under 10 ms and
# is within any bound; one that it lists with no bound fails.  The cases
# need no Agda, and read the bounds of probes/ as written.
PROBE_SCALE ?= 1

PROBE_PRINT ?= 0

probe-times: ## Check each probe's time, read from Agda's profile, against the bound beside it
	AGDA="$(AGDA)" PROBE_TIME=$(PROBE_TIME) PROBE_SCALE=$(PROBE_SCALE) \
	  PROBE_PRINT=$(PROBE_PRINT) bash scripts/check-probe-times.sh probes

probe-report: ## Print every probe's time beside its bound, failing only where Agda does
	AGDA="$(AGDA)" PROBE_TIME=$(PROBE_TIME) PROBE_SCALE=$(PROBE_SCALE) \
	  bash scripts/check-probe-times.sh --report probes

probe-times-test: ## Run the cases of the guard on the probes' times
	AGDA="$(AGDA)" bash scripts/test-check-probe-times.sh

# `--exact-split` is absent from the aggregator's pragma: it constrains
# definitions, and the aggregator holds nothing but imports.  Each module
# carries it in its own pragma (make safety).
$(AGGREGATOR): ## Regenerate the aggregator from the current tree
	@{ \
	  echo "{-# OPTIONS --without-K --safe #-}"; \
	  echo ""; \
	  echo "module EverythingGroups where"; \
	  echo ""; \
	  find $(SRCDIR) \( -name '*.lagda.md' -o -name '*.agda' \) \
	      ! -path '$(AGGREGATOR)' \
	    | sed -e 's|^$(SRCDIR)/||' \
	          -e 's|\.lagda\.md$$||' \
	          -e 's|\.agda$$||' \
	          -e 's|/|.|g' \
	          -e 's|^|import |' \
	    | LC_ALL=C sort; \
	} > $(AGGREGATOR)
	@echo "wrote $(AGGREGATOR) ($$(grep -c '^import' $(AGGREGATOR)) modules)"

clean: ## Remove this library's interface files and the aggregator
	rm -rf _build
	find $(SRCDIR) -name '*.agdai' -delete
	rm -f $(AGGREGATOR)

# -- Keeping the plan -----------------------------------------------------

populate-dry: guard-engine $(GH_GUARD) ## Preview what populate would create (no mutations)
	$(POPULATE) $(PLAN) $(FLAGS) --dry-run

populate: guard-engine $(GH_GUARD) ## Create labels, milestones, issues on GitHub from $(PLAN)
	$(POPULATE) $(PLAN) $(FLAGS)

update: guard-engine $(GH_GUARD) ## Rewrite $(PLAN)'s generated regions from live GitHub state
	$(UPDATE) $(PLAN) $(FLAGS)

update-check: guard-engine $(GH_GUARD) ## Report whether $(PLAN) is stale without writing
	$(UPDATE) $(PLAN) $(FLAGS) --check

lint: guard-engine ## Validate $(PLAN)'s structure (no network)
	$(LINT) $(PLAN)

test: ## Run the engine test suite (offline; engine repo / pre-init copies only)
ifneq (,$(wildcard scripts/tests))
	$(PYTHON) -m unittest discover -s scripts/tests
else
	@echo "No local engine copy: the engine's tests run in its own repository"
	@echo "(https://github.com/williamdemeo/github-project)."
endif

init: ## Detach this template copy from the engine (one-time, consumer projects)
ifneq ($(ENGINE_MODE),local)
	@echo "Nothing to do: this tree carries no local engine copy."
else
	@echo "This removes the copied engine from this tree.  The engine's home is"
	@echo "https://github.com/williamdemeo/github-project; after this, make"
	@echo "resolves it from PATH (Nix dev shell) or GHPROJECT_DIR (checkout)."
	@if [ -z "$(INIT_YES)" ]; then \
	  printf 'Continue? [y/N] '; read ans; \
	  case "$$ans" in y|Y|yes) ;; *) echo "Aborted."; exit 1;; esac; \
	fi
	rm -f scripts/gh_project_populate.py scripts/gh_project_update.py \
	      scripts/gh_project_lint.py scripts/_gh_project_lib.py \
	      scripts/VERSION
	rm -rf scripts/_utils scripts/tests scripts/__pycache__
	@if [ -f templates/consumer/flake.nix ]; then \
	  mv templates/consumer/flake.nix flake.nix; \
	  rm -f flake.lock; \
	  rm -rf templates; \
	  echo "Installed the consumer flake (engine as a pinned input)."; \
	fi
	@echo
	@echo "Done.  Next steps:"
	@echo "  1. nix flake lock       # pin the engine (Nix channel), or set"
	@echo "     GHPROJECT_DIR to an engine checkout instead"
	@echo "  2. edit $(PLAN), then: make lint && make populate-dry"
	@echo "  3. commit the result"
endif

engine-mode: ## Print which engine channel this invocation resolved (debugging)
	@echo "$(ENGINE_MODE)"

guard-engine:
ifeq ($(ENGINE_MODE),missing)
	@echo "error: the github-project engine was not found.  Provide it via one of:"; \
	echo "  - Nix: enter the dev shell (nix develop) wired by your flake's"; \
	echo "    github-project input, so the gh-project-* CLIs are on PATH"; \
	echo "  - checkout: clone https://github.com/williamdemeo/github-project"; \
	echo "    and pass GHPROJECT_DIR=/path/to/that/clone"; \
	exit 1
endif

guard-gh:
	@command -v gh >/dev/null || { \
	  echo "error: the GitHub CLI (gh) is required for this target."; \
	  echo "       https://cli.github.com/  (or: nix develop)"; \
	  exit 1; \
	}
