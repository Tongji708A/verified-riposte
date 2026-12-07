import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Basic

/-!
Riposte soundness extractor.

A honest write is a `{0,1}`-vector of weight at most one, so the payload
lands in a single slot. An unchecked all-slots vandal shifts every slot.
-/

namespace VerifiedRiposte.RiposteSoundnessExtractor

/-- One malicious all-slots vector `(fun _ => 999)` moves every slot of `range 10`. -/
theorem unverified_all_ones_vector_corrupts_every_slot :
    ((Finset.range 10).filter (fun j => (fun _ => (999 : ℤ)) j ≠ 0)).card = 10 := by
  decide

/-- A `{0,1}`-vector of weight at most one cannot put weight `1` on two distinct slots. -/
theorem unit_weight_binary_vector_touches_at_most_one_slot
    (S : Finset ℕ) (b : ℕ → ℤ)
    (hbin : ∀ j ∈ S, b j * (b j - 1) = 0)
    (hwt : S.sum b ≤ 1)
    {j1 j2 : ℕ} (hj1 : j1 ∈ S) (hj2 : j2 ∈ S) (hne : j1 ≠ j2) :
    ¬ (b j1 = 1 ∧ b j2 = 1) := by
  intro hboth
  rcases hboth with ⟨hb1, hb2⟩
  have hsub : ({j1, j2} : Finset ℕ) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hj1
    · exact hj2
  have hnn : ∀ j ∈ S, 0 ≤ b j := by
    intro j hj
    rcases Int.mul_eq_zero.mp (hbin j hj) with h0 | h1
    · omega
    · omega
  have hpair : ({j1, j2} : Finset ℕ).sum b = 2 := by
    rw [Finset.sum_pair hne, hb1, hb2]
    decide
  have hle : ({j1, j2} : Finset ℕ).sum b ≤ S.sum b :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j hj _ => hnn j hj)
  have h2 : (2 : ℤ) ≤ S.sum b := by
    simpa [hpair] using hle
  omega

/-- A zero coordinate of the unit-hot vector scales the payload to zero. -/
theorem scaled_payload_on_unit_hot_vanishes_elsewhere
    (b : ℕ → ℤ) (j : ℕ) (msg : ℤ) (h : b j = 0) :
    (b j * msg : ℤ) = 0 := by
  simp [h]

/-- A table of length `3 * N` strictly contains `N` database slots when `N ≥ 1`. -/
theorem table_sizing_no_overflow (N L : ℕ) (hL : L = 3 * N) (hN : 1 ≤ N) : N < L := by
  omega

end VerifiedRiposte.RiposteSoundnessExtractor
