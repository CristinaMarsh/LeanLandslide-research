# Verification record for the v19 research extension

Base commit 1282f6603b621fc9ec3bb79b7224ffbfd93c9ce9. No article or supplement changes. Independent review of the actual Lean code remains open.

## Local check before push

Lean 4.19.0, Mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b. The local Git client could not clone the dependencies. Pinned source tarballs and the Mathlib cache were used with a local Lake package-path override outside the repository. For the pre-push audit, the project Lean sources reachable from docs/Audit.lean were read in dependency order, with each project import expanded once under a single import Mathlib. Lean checked that combined source and all audit commands. The unchanged scripts/check_axiom_audit.py checked the resulting log against the actual docs/Audit.lean. This is a separate check from the ordinary multi-module Lake build. The latter is run by the repository CI on the branch commit.

The named list contains the original 148 declarations plus 17 from CapExchange and 19 from TransverseUnloading. All 184 names passed the allowlist check for propext, Classical.choice and Quot.sound. No new axiom or admitted proof was used. This audits a specified list of declarations. It does not validate loads, hydraulic continuity, dimensions or physical adequacy.

## Reproduction on a standard checkout

Use the committed toolchain, manifest and workflow. From the root run

```sh
lake exe cache get
lake build
lake env lean docs/Audit.lean > audit.log
python3 scripts/check_axiom_audit.py docs/Audit.lean audit.log
python3 scripts/check_exchange_unloading.py
```

The exact Python checks use rational interval intersection and the squared force law. They are independent of the Lean proof scripts. The deterministic run reported

```
Pressure grid {'excluded': 6562, 'inside': 3408, 'window': 414}
Equal-friction checks 2200. Equal-cap checks 2001.
Both attribution orders and equal-demand counterexample passed.
Swap preservation grid 63423
Signed A shear checks 14001.
Signed B shear pairs 8591
PASS. Grid counts are deterministic checks only.
```

## Reproducible artifacts

The pre-push [dependency output](EXCHANGE_AXIOMS.txt) is included. The initial run exposed line wrapping on a long declaration name. The name was shortened to same_caps_reversal and the full check was repeated without relaxing the audit parser. Verify the following SHA-256 values from the repository root.

```
c77ed92c7bb8e17462e703e8933960f56d078d8fecc0f837b14940a7f2d9b76e  LeanLandslide.lean
521afdbc25ed0f69a80f236496ca8ef3d4f83fe66269b8d089384fa08c32b712  LeanLandslide/CapExchange.lean
418c85328e94dac66889af8b094483e511491dd857ad41f9b73d71698ea5e485  LeanLandslide/TransverseUnloading.lean
4ff4bc01b7376cbaa9a3148403c56c5b34776246939155c108cfb1a18fba1bfd  docs/Audit.lean
fa4fb2cdb09f7a6372de97dfdeb6d30d41286ca30441929fdcf68870259ce1ab  scripts/check_exchange_unloading.py
baac1120e29cde7662a832139b1e7b96b6cdc59a55d90244542ac74ffc7c8bf3  scripts/check_axiom_audit.py
741d3dbc1cc2f5c04f25b67ae2795187682d31efcf5d92fc1285cead2775100f  lake-manifest.json
```
