# Verification evidence

## Same-color revision of `I55.exists_ant_possible`

Palomar's editorial review of 993410e found that `I55.exists_ant_possible`, unlike `I55.ant_main`, did not require the source set to consist of faces of the selected color. `AntCharge` constrains only faces of that color, so other-color elements of `C` were silently ignored. For RLL on the right side with reference face `(0, 0)`, the all-zero board with the ant at `(0, 0)` heading north satisfies `AntCharge` for both `{(0, 0)}` and `{(0, 0), (1, 0), (0, 1)}`.

This revision adds the hypothesis `∀ f ∈ C, SameColor o f` to `I55.exists_ant_possible` in Challenge and the proof, and states in the `AntCharge` docstring, README and metadata that other-color elements are ignored and that every grid-site theorem requires sources of the selected color. The existence proof is unchanged; the stronger hypothesis is unused and its linter warning is silenced locally. The other four public statements and every proof body are unchanged. Challenge remains the identical declaration prefix of I55Model.

The canonical Challenge, host replay and Comparator logs below were renewed for this revision; the formal-input hashes are in the host replay log. The earlier evidence for snapshot `e8c749e5580458117fc61a4e5a3b2edf4e8a033d` (published at 993410e) remains in the repository history.

## Canonical Challenge

The [hosted preflight of 6c19a62](https://github.com/josh150/odd-ant-connectivity/actions/runs/50683986770) failed in Palomar's canonical Challenge compilation because `I55AntModel` was a candidate-local import. The corrected Challenge is self-contained with pinned Mathlib imports. Its declaration prefix is identical to I55Model; the proof development imports those declarations from I55Model via the original module interface. The public statements and solution proof bodies are unchanged.

[Canonical Challenge log](canonical-challenge.log) records, for the same-color revision, the direct dependency-only Lean build to a verifier-style alias, the five expected placeholder warnings, and the source-dependency check. Run `./scripts/check-challenge.sh` after fetching pinned dependencies. The script verifies package revisions, excludes candidate-built modules from `LEAN_PATH`, and checks all Lean-reported source dependencies against the pinned closure and Lean core. The complete Mathlib manifest closure was compared with the pinned Mathlib checkout.

## Fresh host verification

[Host replay](host-replay.log) records, for the same-color revision, the successful clean build of all solution and example modules, all five target axiom reports, the RLL example and Lean kernel replay. The two unused-tactic linter warnings in I55Layer are harmless. The separately compiled Challenge has five intentional placeholders.

## Sandboxed Comparator

[Comparator log](comparator.log) records, for the same-color revision, the successful local Linux aarch64 run. It tested `de4c2a09a5a34933a7653cbc57f36d4d28fcf95d`, a disposable local snapshot commit of 993410e plus this revision, whose formal inputs are byte-identical to those hashed in the host replay log; the published commit will have a different identifier. The run used Bubblewrap 0.12.0 and Lean 4.37.0. The isolated VM used the official cache for the pinned Mathlib dependencies and ran `lake comparator --config comparator.json --paranoid`. Both modules exported all five declarations. All six kernels accepted the solution (Lean paranoid, lean4lean, nanoda, con-leche, con-ron and Lean default). The local log checker confirmed the snapshot, targets, toolchain and six verdicts. Local verification does not establish hosted acceptance. A new hosted preflight is required for the corrected revision.

## Local package checks and historical evidence

[Registered-package audit](metadata.log) compares the package against registered ant-clock and four-move-ranking releases. The official PalomarSubmission metadata and source checks were repeated for the corrected interface. MIT and the qualified AI-provenance notice match the registered reference packages. The manual preflight workflow uses the pinned official verifier and full execution mode.

The earlier shared-definition interface passed six local kernels, but the hosted preflight exposed a separate canonical compilation requirement. Its logs remain available in the repository history at `6c19a6226ab0196561856eb92e5bdd5e8159ec33`. Earlier source-model comparisons checked 2,400 individual states, charge along 133 random runs and eighteen finite-window class cases. The corrected interface relocates the model definitions intact and preserves the proof bodies. No hosted rerun or submission is recorded for this correction.
