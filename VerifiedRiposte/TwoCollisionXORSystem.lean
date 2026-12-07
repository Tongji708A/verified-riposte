import Mathlib.Tactic.Ring
import Mathlib.Data.Int.Basic

/-!
Riposte algebraic recovery of a 2-collision.

Two messages `m1` and `m2` land in the same database slot. Table 1 stores
their sum `S1 = m1 + m2`. Moment table 2 stores the tagged sum
`S2 = a1 * m1 + a2 * m2`. When the tag gap `a1 - a2` has a right inverse,
the first message is `(S2 - a2 * S1) * inv` and the second is `S1` minus that
value. Equal tags cancel and leave no information that separates the pair.
-/

namespace VerifiedRiposte.TwoCollisionXORSystem

variable {R : Type} [CommRing R]

/-- Eliminate `m2`: the tag gap times `m1` is the second moment minus `a2` times the first. -/
theorem collision_eliminates_m2
    (m1 m2 a1 a2 S1 S2 : R)
    (hS1 : S1 = m1 + m2) (hS2 : S2 = a1 * m1 + a2 * m2) :
    S2 - a2 * S1 = (a1 - a2) * m1 := by
  subst_vars
  ring

/-- Recover `m1` by scaling the eliminated moment with the inverse of the tag gap. -/
theorem recover_m1_from_two_moments
    (m1 m2 a1 a2 inv S1 S2 : R)
    (hS1 : S1 = m1 + m2) (hS2 : S2 = a1 * m1 + a2 * m2)
    (h_inv : (a1 - a2) * inv = 1) :
    (S2 - a2 * S1) * inv = m1 := by
  subst_vars
  calc
    (a1 * m1 + a2 * m2 - a2 * (m1 + m2)) * inv = m1 * ((a1 - a2) * inv) := by ring
    _ = m1 * 1 := by rw [h_inv]
    _ = m1 := by ring

/-- Once `m1` is known, the colliding partner is the residual of the sum table. -/
theorem recover_m2_after_m1 (m1 m2 S1 : R) (hS1 : S1 = m1 + m2) :
    S1 - m1 = m2 := by
  subst_vars
  ring

/-- Identical tags on both messages cancel, so the two tables no longer separate the pair. -/
theorem degenerate_equal_tag_loses_rank (a1 m1 m2 : R) :
    (a1 * m1 + a1 * m2) - a1 * (m1 + m2) = (0 : R) := by
  ring

/-- Concrete integers: messages 42 and 100 with tags 2 and 1 recover from sums 142 and 184. -/
theorem concrete_collision_recovery_example :
    ((184 : ℤ) - 1 * 142 = 42) ∧ (142 - 42 = 100) := by
  decide

end VerifiedRiposte.TwoCollisionXORSystem
