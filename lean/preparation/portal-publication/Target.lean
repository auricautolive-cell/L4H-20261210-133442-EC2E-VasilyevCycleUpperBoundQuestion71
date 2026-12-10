import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range

open scoped Function

/-- The positive integers, as in Definition 1.1 of the paper. -/
def VasilyevQuestion71.P : Set ℕ := {x | 0 < x}

/-- The up step, the ceiling of three halves of the input. -/
def VasilyevQuestion71.U (x : ℕ) : ℕ := (3 * x + 1) / 2

/-- The down step, the ceiling of half of the input. -/
def VasilyevQuestion71.D (x : ℕ) : ℕ := (x + 1) / 2

/-- At each integer, membership in S determines the step direction. -/
noncomputable def VasilyevQuestion71.T (S : Set ℕ) (x : ℕ) : ℕ := by
  classical
  exact if x ∈ S then VasilyevQuestion71.U x else VasilyevQuestion71.D x

/-- The number of up steps among the first ℓ iterates, starting at x. -/
noncomputable def VasilyevQuestion71.upCount (S : Set ℕ) (x ℓ : ℕ) : ℕ := by
  classical
  exact ((Finset.range ℓ).filter (fun i => (VasilyevQuestion71.T S)^[i] x ∈ S)).card

/-- Question 7.1, the strict upper bound for every positive-integer cycle. -/
def wishpool_target_prop : Prop :=
  ∀ S : Set ℕ, S ⊆ VasilyevQuestion71.P →
    ∀ x ℓ : ℕ, 0 < x → 0 < ℓ →
      (VasilyevQuestion71.T S)^[ℓ] x = x →
      (∀ k : ℕ, 0 < k → k < ℓ → (VasilyevQuestion71.T S)^[k] x ≠ x) →
      (2 : ℕ) ^ ℓ < (3 : ℕ) ^ (VasilyevQuestion71.upCount S x ℓ + 1)
