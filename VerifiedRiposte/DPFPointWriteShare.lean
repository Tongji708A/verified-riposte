import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Abel

/-!
Riposte (Corrigan-Gibbs, Boneh, Mazières, IEEE S&P 2015) two-server
distributed point function (DPF) write shares.

A client writes message `msg` into database slot `loc` by handing server A
the point vector masked by a random vector and server B the negation of that
mask. Their sum recovers the point function. Either share alone is uniform
over every candidate location and message.
-/

namespace VerifiedRiposte.DPFPointWriteShare

variable {G : Type} [AddCommGroup G]

/-- Server A's share: the point function at `loc` plus a random mask. -/
def shareA (loc : ℕ) (msg : G) (mask : ℕ → G) (j : ℕ) : G :=
  (if j = loc then msg else 0) + mask j

/-- Server B's share: the negation of the same mask. -/
def shareB (mask : ℕ → G) (j : ℕ) : G :=
  - mask j

/-- At the target slot the two shares sum to the written message. -/
theorem dpf_sum_at_target_writes_msg (loc : ℕ) (msg : G) (mask : ℕ → G) :
    shareA loc msg mask loc + shareB mask loc = msg := by
  unfold shareA shareB
  simp

/-- Off the target slot the two shares cancel. -/
theorem dpf_sum_away_from_target_writes_zero
    (loc : ℕ) (msg : G) (mask : ℕ → G) {j : ℕ} (h : j ≠ loc) :
    shareA loc msg mask j + shareB mask j = 0 := by
  unfold shareA shareB
  simp [h]

/-- The sum of the two shares is exactly the point function. -/
theorem dpf_sum_point_function (loc : ℕ) (msg : G) (mask : ℕ → G) (j : ℕ) :
    shareA loc msg mask j + shareB mask j = (if j = loc then msg else 0) := by
  by_cases h : j = loc <;> simp [shareA, shareB, h]

/--
Information-theoretic one-server privacy: every observation of server A's
share is explained by every candidate location and message, via an explicit
mask. A single server therefore learns nothing about `(loc, msg)`.
-/
theorem single_server_shareA_hides_loc_and_msg
    (loc' : ℕ) (msg' : G) (obsA : ℕ → G) :
    ∀ j, shareA loc' msg' (fun i => obsA i - (if i = loc' then msg' else 0)) j = obsA j := by
  intro j
  unfold shareA
  dsimp
  abel

/-- A zero message is indistinguishable from an idle write: the shares sum to zero. -/
theorem zero_message_indistinguishable_idle_write (loc : ℕ) (mask : ℕ → G) (j : ℕ) :
    shareA loc (0 : G) mask j + shareB mask j = 0 := by
  unfold shareA shareB
  simp

end VerifiedRiposte.DPFPointWriteShare
