import Target
import Mathlib

open scoped Function

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

-- Bit x is set exactly when the witness takes an up step from x.
private def upMask : ℕ :=
  18609324048499690054620087914599804487069569042447287224980408555616565733503865596319948443854495544

private def movesUp (x : ℕ) : Bool := upMask.testBit x

private def witnessSet : Set ℕ := {x | x > 0 ∧ movesUp x = true}

private def step (x : ℕ) : ℕ :=
  if x > 0 && movesUp x then (3 * x + 1) / 2 else (x + 1) / 2

private theorem target_step : VasilyevQuestion71.T witnessSet = step := by
  funext x
  classical
  by_cases hx : 0 < x <;> cases hm : movesUp x <;>
    simp [VasilyevQuestion71.T, VasilyevQuestion71.U, VasilyevQuestion71.D,
      witnessSet, step, hx, hm]

private theorem returns : (step^[195]) 3 = 3 := by decide

private theorem no_early_return :
    ∀ i : Fin 195, 0 < i.val → (step^[i.val]) 3 ≠ 3 := by decide

private def upAtTime (i : ℕ) : Bool :=
  let x := (step^[i]) 3
  x > 0 && movesUp x

private theorem count_up : VasilyevQuestion71.upCount witnessSet 3 195 = 122 := by
  have h : ((Finset.range 195).filter (fun i => upAtTime i = true)).card = 122 := by decide
  classical
  unfold VasilyevQuestion71.upCount
  rw [target_step]
  have hs :
      (Finset.range 195).filter (fun i => (step^[i]) 3 ∈ witnessSet) =
        (Finset.range 195).filter (fun i => upAtTime i = true) := by
    ext i
    simp [witnessSet, upAtTime]
  rw [hs]
  exact h

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hsub : witnessSet ⊆ VasilyevQuestion71.P := fun _ hx => hx.1
  have hperiod : ((VasilyevQuestion71.T witnessSet)^[195]) 3 = 3 := by
    rw [target_step]
    exact returns
  have hleast (k : ℕ) (hk : 0 < k) (hlt : k < 195) :
      ((VasilyevQuestion71.T witnessSet)^[k]) 3 ≠ 3 := by
    rw [target_step]
    exact no_early_return ⟨k, hlt⟩ hk
  have hbound := h witnessSet hsub 3 195 (by decide) (by decide) hperiod hleast
  rw [count_up] at hbound
  exact (by decide : ¬ (2 : ℕ) ^ 195 < 3 ^ (122 + 1)) hbound
