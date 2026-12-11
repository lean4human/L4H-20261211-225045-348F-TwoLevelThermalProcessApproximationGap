import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (extraLevels : ℕ),
    let Level := Fin (extraLevels + 3)
    let ground : Level := 0
    ∀ (energy : Level → ℝ) (beta : ℝ),
      energy ground = 0 →
      (∀ i, 0 ≤ energy i) →
      0 < beta →
      let weight : Level → ℝ := fun i => Real.exp (-(beta * energy i))
      let excitedWeight := Finset.univ.sum (fun i : Level => if i = ground then 0 else weight i)
      excitedWeight ≤ 1 →
      let p : Level → ℝ := fun i => if i = ground then 1 else 0
      let r : Level → ℝ := fun i => if i = ground then 1 - excitedWeight else weight i
      let isTwoLevelThermal (T : Matrix Level Level ℝ) : Prop :=
        (∀ i j, 0 ≤ T i j) ∧
        (∀ j, Finset.univ.sum (fun i => T i j) = 1) ∧
        Matrix.mulVec T weight = weight ∧
        ∃ a b : Level, a ≠ b ∧
          ∀ i j, ((i ≠ a ∧ i ≠ b) ∨ (j ≠ a ∧ j ≠ b)) →
            T i j = (if i = j then 1 else 0)
      let sequenceOutputs : Set (Level → ℝ) :=
        {x | ∃ steps : List (Matrix Level Level ℝ),
          (∀ T ∈ steps, isTwoLevelThermal T) ∧
          x = steps.foldr (fun T state => Matrix.mulVec T state) p}
      ∃ delta : ℝ, 0 < delta ∧
        ∀ x ∈ convexHull ℝ sequenceOutputs,
          delta ≤ Finset.univ.sum (fun i => |r i - x i|)
