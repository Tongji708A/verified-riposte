# Verified Riposte DPF Reverse-PIR Anonymous Broadcast Messaging in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-riposte/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-riposte/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Riposte: An Anonymous Messaging System Handling Millions of Users* by Henry Corrigan-Gibbs, Dan Boneh, and David Mazi{\`e}res (IEEE Symposium on Security and Privacy 2015, pp. 321–338 / [IACR ePrint 2015/321](https://eprint.iacr.org/2015/321)), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **Riposte** (19 machine-checked declarations across 4 modules, kernel trust level 0):

- **Exact Point-Write Reconstruction (`DPFPointWriteShare.lean`)**: Proves that summing server DPF vectors `v_0(j) + v_1(j)` writes `msg` at target slot `j = loc` and `0` at every other slot `j ≠ loc`, while `v_0` alone is a uniform pad!
- **Distinct-Slot Epoch Accumulation (`EpochTableAccumulation.lean`)**: Proves that when `Clients` pick distinct write slots, final table slot `loc_i` equals `msg_i` with zero cross-talk!
- **Algebraic 2-Collision Recovery (`TwoCollisionXORSystem.lean`)**: Proves over `[CommRing R]` that from collided slot sums `S_1 = m_1 + m_2` and `S_2 = α_1 * m_1 + α_2 * m_2` (`(α_1 - α_2)` invertible), `m_1` and `m_2` are uniquely recovered!
- **Whole-Table Vandalism Attack & Unit-Hot Audit (`RiposteSoundnessExtractor.lean`)**: Exhibits how **one** malicious client submitting secret shares of `(noise, noise, ..., noise)` corrupts **every** honest user's slot simultaneously without Riposte's seed-tree / SNIP audit, and proves at-most-1 corrupted slot when `∑_j b_j = 1 ∧ b_j ∈ {0, 1}`!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| 2-server / `s`-server Distributed Point Function (`DPF`) write vector `k_A(j) + k_B(j) = (if j == loc then msg else 0)` | `dpf_sum_at_target_writes_msg`, `dpf_sum_away_from_target_writes_zero`, `dpf_sum_point_function`, `single_server_shareA_hides_loc_and_msg`, `zero_message_indistinguishable_idle_write` | [`DPFPointWriteShare.lean`](VerifiedRiposte/DPFPointWriteShare.lean) |
| Commutative `N`-client × `L`-slot database table accumulation landing each client's message cleanly into its chosen slot `loc_i` | `server_table_sum_commutes_with_clients`, `unoccupied_slot_reads_zero`, `unique_occupant_slot_reads_exact_message`, `two_colliding_clients_sum_in_slot`, `sum_across_all_slots_equals_sum_of_messages` | [`EpochTableAccumulation.lean`](VerifiedRiposte/EpochTableAccumulation.lean) |
| Riposte's 2-table / algebraic collision recovery recovering both `m_1` and `m_2` when `m_1 + m_2` and `m_1 + c · m_2` are collected | `collision_eliminates_m2`, `recover_m1_from_two_moments`, `recover_m2_after_m1`, `degenerate_equal_tag_loses_rank`, `concrete_collision_recovery_example` | [`TwoCollisionXORSystem.lean`](VerifiedRiposte/TwoCollisionXORSystem.lean) |
| Malicious client multi-hot whole-table vandalism (`writing non-zero to ALL L slots`!) when one-hot DPF audit is omitted, plus unit-weight bound | `unverified_all_ones_vector_corrupts_every_slot`, `unit_weight_binary_vector_touches_at_most_one_slot`, `scaled_payload_on_unit_hot_vanishes_elsewhere`, `table_sizing_no_overflow` | [`RiposteSoundnessExtractor.lean`](VerifiedRiposte/RiposteSoundnessExtractor.lean) |

Total machine-checked declarations audited: **19** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Single-Client Epoch-Wide Denial-of-Service Without One-Hot Vector Audit ([`RiposteSoundnessExtractor.lean`](VerifiedRiposte/RiposteSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: Reverse PIR hides which slot a client writes to, which inversely lets a malicious client write non-zero garbage to **all `L` slots at once** (`1` bad request destroys `L` honest messages!) unless servers audit that the shared vector has Hamming weight `≤ 1`!
   - **Our Solution**: We construct this `L`-slot vandalism counterexample and prove that enforcing `b_j * (b_j - 1) = 0` and `∑_{j=1}^L b_j ≤ 1` over `ℤ` restricts any client's non-zero writes to at most `1` slot.
2. **Unrecoverable Same-Coefficient Slot Collision (`α_1 = α_2`, [`TwoCollisionXORSystem.lean`](VerifiedRiposte/TwoCollisionXORSystem.lean))**:
   - **Open Problem During Verification**: If two colliding messages accidentally share `α_1 = α_2`, `S_2 = α_1 * S_1` is linearly dependent and cannot separate `m_1` from `m_2`!
   - **Our Solution**: We prove exact unique solvability specifically under `(α_1 - α_2) * inv = 1`!

## Scope

This repository mechanizes DPF point-write sharing, epoch table accumulation, algebraic 2-collision recovery, and one-hot anti-vandalism bounds of Riposte.

## Axiom Audit

[`VerifiedRiposte/Audit/Axioms.lean`](VerifiedRiposte/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedRiposte/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_riposte,
  author       = {Xu, Hao},
  title        = {{Verified Riposte}: A {Lean~4} Formalization of Distributed Point Function (DPF) Write Shares, Multi-Server Table Accumulation, Collision-Recovery Slot Sizing, and Malicious Multi-Hot Audit Guards},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-riposte}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Riposte: An Anonymous Messaging System Handling Millions of Users* by Henry Corrigan-Gibbs, Dan Boneh, and David Mazi{\`e}res (IEEE Symposium on Security and Privacy 2015, pp. 321–338 / [IACR ePrint 2015/321](https://eprint.iacr.org/2015/321)). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
