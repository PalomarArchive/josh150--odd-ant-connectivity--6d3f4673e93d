# Verification evidence

The corrected formal input snapshot is `ecdbe8371fad0f521d38aef169ce033a30bcb93a`. The temporary Git snapshot contains the thirteen Lean files, Comparator configuration, Lake files and toolchain pin. All those inputs match this candidate.

## Fresh host verification

[Host replay](host-replay.log) records the successful clean build using the pinned dependency cache, all five axiom reports plus the RLL example, `leanchecker` replay of all twelve solution and example modules, and a standalone Challenge build with its five expected proof-hole warnings. Two unused-tactic linter warnings in I55Layer are harmless. A first host kernel attempt encountered a file read I/O error, and a complete clean retry succeeded.

A supplementary replay on the initial interface checked 2,400 model states against a separate Python model, charge conservation along 133 random runs, and all eighteen finite-window class checks. The interface correction relocated the model definitions byte-for-byte and left the proof bodies intact. These checks provide additional evidence for the definitions.

## Sandboxed Comparator

[Comparator log](comparator.log) records the complete successful local Linux aarch64 run with Bubblewrap 0.12.0 and Lean 4.37.0, using `lake comparator --config comparator.json --paranoid`. All five declarations exported from both Challenge and Solution, and all six kernels accepted the solution: Lean paranoid, lean4lean, nanoda, con-leche, con-ron and Lean default. The log checker confirmed the snapshot, toolchain, targets and six verdicts. All seventeen formal input files in the final candidate were compared byte-for-byte against the tested commit. The separate packaging files were prepared after the formal input snapshot.

The first Comparator attempt, recorded below, failed at constant comparison. The corrected complete run passed on 20 December 2026. Hosted preflight and registry acceptance remain pending.

## Local package checks

[Registered-package audit](metadata.log) compares this package with the registered ant-clock and four-move-ranking releases and records both official verifier revisions. The qualified AI rights notice and MIT terms have been authorized for this project.

The cached PalomarSubmission verifier at caa497978142027688f3644be6a876fc0a797180 accepts formalization.yaml. All thirteen Lean files meet its module-header and line-limit source requirements. Its conventional-root-license check finds exactly one regular LICENSE. Metadata theorem alignment and permitted axioms match comparator.json.

The manual preflight workflow has only the workflow_dispatch trigger and contents-read permissions. The official reusable-workflow revision and pipeline_commit both equal caa497978142027688f3644be6a876fc0a797180. Its argument names and required fields match that revision's workflow_call contract. It supplies the full mode, palomar-standard-v1 profile, comparator configuration path and responsible-author-or-maintainer declaration. The workflow was checked locally against the cached official source.

The MIT License and qualified NOTICE are authorized by the responsible maintainer and match the two registered Wander packages byte-for-byte. Ruby license classification and hosted preflight remain pending.

## Interface correction

The first Comparator attempt built Challenge and Solution, then rejected the independently duplicated Letter.turn declaration during constant comparison. The corrected package shares its trusted definitions through I55Model and I55AntModel. Those modules import no solution proofs. Good was relocated unchanged to I55Model. Proof bodies were preserved. The corrected formal interface has thirteen Lean source files, including ten proof/model modules, Challenge, Solution and Examples.

## Historical source evidence

The earlier source formalization used Lean 4.37.0 and Mathlib b19a33db. Its recorded checks include axiom reports for main results and critical lemmas, leanchecker on all nine original proof modules, an independent 2,400-state Python comparison and finite-window class counts in eighteen cases. That historical evidence applies to the source formalization. Candidate replay and Comparator results must name their own tested snapshot.
