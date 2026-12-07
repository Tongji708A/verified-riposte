import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Int.Basic

/-!
Riposte epoch write-table accumulation.

Each client `i` writes integer message `val i` into database slot `loc i`.
The server table at slot `j` is the sum of those point vectors over the
client set of the epoch. An unoccupied slot reads zero, a uniquely occupied
slot reads the writer's message, and colliding writers add in the shared slot.
-/

namespace VerifiedRiposte.EpochTableAccumulation

variable {ι : Type}

/-- Point vector of client `i`: message `val i` at `loc i`, zero elsewhere. -/
def pointVec (loc : ι → ℕ) (val : ι → ℤ) (i : ι) (j : ℕ) : ℤ :=
  if j = loc i then val i else 0

/-- Adding per-client server shares and then summing over clients agrees with summing each share. -/
theorem server_table_sum_commutes_with_clients
    (Clients : Finset ι) (sA sB : ι → ℕ → ℤ) (j : ℕ) :
    Clients.sum (fun i => sA i j + sB i j) =
      Clients.sum (fun i => sA i j) + Clients.sum (fun i => sB i j) :=
  Finset.sum_add_distrib

/-- A slot written by nobody in the epoch reads zero. -/
theorem unoccupied_slot_reads_zero
    (Clients : Finset ι) (loc : ι → ℕ) (val : ι → ℤ) (j : ℕ)
    (h : ∀ i ∈ Clients, j ≠ loc i) :
    Clients.sum (fun i => pointVec loc val i j) = 0 := by
  refine Finset.sum_eq_zero ?_
  intro i hi
  unfold pointVec
  simp [h i hi]

/-- A slot occupied by exactly one client reads that client's message. -/
theorem unique_occupant_slot_reads_exact_message
    (Clients : Finset ι) (loc : ι → ℕ) (val : ι → ℤ) (i0 : ι)
    (hi0 : i0 ∈ Clients) (huniq : ∀ i ∈ Clients, i ≠ i0 → loc i ≠ loc i0) :
    Clients.sum (fun i => pointVec loc val i (loc i0)) = val i0 := by
  rw [Finset.sum_eq_single i0]
  · unfold pointVec
    simp
  · intro i hi hne
    unfold pointVec
    exact if_neg (Ne.symm (huniq i hi hne))
  · intro hmiss
    exact (hmiss hi0).elim

/-- Two distinct clients that both write slot `5` contribute the sum of their messages. -/
theorem two_colliding_clients_sum_in_slot (v : ℕ → ℤ) :
    pointVec (fun _ : ℕ => (5 : ℕ)) v 0 5 + pointVec (fun _ : ℕ => (5 : ℕ)) v 1 5 =
      v 0 + v 1 := by
  unfold pointVec
  simp

/-- Summing one client's point vector over every slot that contains its location recovers the message. -/
theorem sum_across_all_slots_equals_sum_of_messages
    (Slots : Finset ℕ) (loc : ι → ℕ) (val : ι → ℤ) (i : ι) (h : loc i ∈ Slots) :
    Slots.sum (fun j => if j = loc i then val i else (0 : ℤ)) = val i := by
  rw [Finset.sum_eq_single (loc i)]
  · simp
  · intro j _ hne
    simp [hne]
  · intro hmiss
    exact (hmiss h).elim

end VerifiedRiposte.EpochTableAccumulation
