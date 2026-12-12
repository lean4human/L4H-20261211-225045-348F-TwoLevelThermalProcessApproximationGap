import Target

open Finset

def Thermal.initial {I : Type} [DecidableEq I] (g : I) (i : I) : ℝ :=
  if i = g then 1 else 0

def Thermal.pulse {I : Type} [DecidableEq I] (w : I → ℝ) (g i j : I) : ℝ :=
  if j = g then 1 - w i else if j = i then w i else 0

def Thermal.excess {I : Type} [Fintype I] (w : I → ℝ) (c : ℝ) (x : I → ℝ) : ℝ :=
  ∑ i, max (x i - c * w i) 0

def Thermal.twoLevel {I : Type} [Fintype I] [DecidableEq I] (w : I → ℝ)
    (T : Matrix I I ℝ) : Prop :=
  (∀ i j, 0 ≤ T i j) ∧ (∀ j, ∑ i, T i j = 1) ∧ T.mulVec w = w ∧
  ∃ a b : I, a ≠ b ∧
    ∀ i j, ((i ≠ a ∧ i ≠ b) ∨ (j ≠ a ∧ j ≠ b)) →
      T i j = (if i = j then 1 else 0)

theorem Thermal.excess_contract {I : Type} [Fintype I] [DecidableEq I]
    {w : I → ℝ} {T : Matrix I I ℝ} (hT : Thermal.twoLevel w T)
    (c : ℝ) (x : I → ℝ) : Thermal.excess w c (T.mulVec x) ≤ Thermal.excess w c x := by
  let z (j : I) := max (x j - c * w j) 0
  have hz (i : I) : max ((T.mulVec x) i - c * w i) 0 ≤ ∑ j, T i j * z j := by
    apply max_le
    · have hwi := congrFun hT.2.2.1 i
      unfold Matrix.mulVec dotProduct at hwi ⊢
      rw [← hwi, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum
      intro j _
      dsimp [z]
      rw [mul_left_comm c, ← mul_sub]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) (hT.1 i j)
    · exact Finset.sum_nonneg fun j _ => mul_nonneg (hT.1 i j) (le_max_right _ _)
  unfold Thermal.excess
  calc
    _ ≤ ∑ i, ∑ j, T i j * z j := Finset.sum_le_sum fun i _ => hz i
    _ = ∑ j, z j := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_mul, hT.2.1, one_mul]

theorem Thermal.initial_image {I : Type} [Fintype I] [DecidableEq I]
    {w : I → ℝ} {g : I} (hw : ∀ i, 0 < w i) (hwg : w g = 1)
    {T : Matrix I I ℝ} (hT : Thermal.twoLevel w T) :
    T.mulVec (Thermal.initial g) = Thermal.initial g ∨
    ∃ i ≠ g, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      T.mulVec (Thermal.initial g) = (1 - t) • Thermal.initial g + t • Thermal.pulse w g i := by
  have hcol (i : I) : (T.mulVec (Thermal.initial g)) i = T i g := by
    simp [Matrix.mulVec, dotProduct, Thermal.initial]
  have pair_case (i : I) (hig : i ≠ g) (hout : ∀ j, j ≠ g → j ≠ i → T j g = 0) :
      ∃ k ≠ g, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
        T.mulVec (Thermal.initial g) = (1 - t) • Thermal.initial g + t • Thermal.pulse w g k := by
    have hle : T i g ≤ w i := by
      have hwTi := congrFun hT.2.2.1 i
      rw [Matrix.mulVec_apply_eq_sum] at hwTi
      have h := Finset.single_le_sum
        (f := fun j => T i j * w j) (fun j _ => mul_nonneg (hT.1 i j) (hw j).le)
        (Finset.mem_univ g)
      simpa only [hwg, mul_one, hwTi] using h
    have hgg : T g g + T i g = 1 := by
      rw [← hT.2.1 g]
      symm
      rw [show T g g + T i g = ∑ j ∈ ({g, i} : Finset I), T j g by simp [Ne.symm hig]]
      exact (Finset.sum_subset (Finset.subset_univ _) (by
        intro j _ h
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
        exact hout j h.1 h.2)).symm
    let t := T i g / w i
    have ht : t * w i = T i g := div_mul_cancel₀ _ (hw i).ne'
    refine ⟨i, hig, t, div_nonneg (hT.1 i g) (hw i).le,
      (div_le_one (hw i)).2 hle, ?_⟩
    ext j
    rw [hcol]
    by_cases hjg : j = g
    · subst j
      simp [Thermal.initial, Thermal.pulse]
      nlinarith
    by_cases hji : j = i
    · subst j
      simp [Thermal.initial, Thermal.pulse, hig, ht]
    · simp [Thermal.initial, Thermal.pulse, hjg, hji, hout j hjg hji]
  obtain ⟨a, b, hab, hsupport⟩ := hT.2.2.2
  by_cases hga : g = a
  · subst a
    right
    apply pair_case b hab.symm
    intro j hjg hjb
    rw [hsupport _ _ (Or.inl ⟨hjg, hjb⟩), ite_eq_right hjg]
  by_cases hgb : g = b
  · subst b
    right
    apply pair_case a hab
    intro j hjg hja
    rw [hsupport _ _ (Or.inl ⟨hja, hjg⟩), ite_eq_right hjg]
  left
  ext i
  rw [hcol, hsupport _ _ (Or.inr ⟨hga, hgb⟩)]
  rfl

theorem Thermal.pulse_excess {I : Type} [Fintype I] [DecidableEq I]
    {w : I → ℝ} {g i : I} (hig : i ≠ g) (hw : ∀ j, 0 ≤ w j) (hwg : w g = 1)
    {d : ℝ} (hd : 0 ≤ d) (hdw : d ≤ w i) (hd1 : d ≤ 1) :
    Thermal.excess w (1 - d) (Thermal.pulse w g i) = d * w i := by
  unfold Thermal.excess
  rw [Finset.sum_eq_single i]
  · simp only [Thermal.pulse, ite_eq_right hig, ite_true]
    rw [show w i - (1 - d) * w i = d * w i by ring, max_eq_left (mul_nonneg hd (hw i))]
  · intro j _ hji
    by_cases hjg : j = g
    · subst j
      simp only [Thermal.pulse, ite_true, hwg, mul_one]
      rw [max_eq_right (by linarith)]
    · have hn := mul_nonneg (sub_nonneg.mpr hd1) (hw j)
      simp [Thermal.pulse, hjg, hji, hn]
  · simp

theorem Thermal.bound_sequences {I : Type} [Fintype I] [DecidableEq I]
    (w : I → ℝ) (g : I) (hw : ∀ i, 0 < w i) (hwg : w g = 1)
    (hexc : ∃ i, i ≠ g) (hother : ∀ i ≠ g, ∃ j, j ≠ g ∧ j ≠ i) :
    let S := ∑ i ∈ univ.erase g, w i
    let outputs : Set (I → ℝ) := {x | ∃ L : List (Matrix I I ℝ),
      (∀ T ∈ L, Thermal.twoLevel w T) ∧
      x = L.foldr (fun T s => T.mulVec s) (Thermal.initial g)}
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ convexHull ℝ outputs, ∑ i ∈ univ.erase g, x i ≤ S - d := by
  intro S outputs
  have hmin : ∃ d : ℝ, 0 < d ∧ ∀ i, d ≤ w i := by
    let W := (univ : Finset I).image w
    have hW : W.Nonempty := ⟨w g, Finset.mem_image.mpr ⟨g, mem_univ _, rfl⟩⟩
    refine ⟨W.min' hW, ?_, fun i => Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i, mem_univ _, rfl⟩)⟩
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.min'_mem W hW)
    rw [← hi]
    exact hw i
  obtain ⟨d, hd, hdw⟩ := hmin
  have hd1 : d ≤ 1 := hwg ▸ hdw g
  have hS (i : I) (hi : i ≠ g) : w i + d ≤ S := by
    obtain ⟨j, hjg, hji⟩ := hother i hi
    have hsub : ({i,j} : Finset I) ⊆ univ.erase g := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · simp [hi]
      · simp [hjg]
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => (hw k).le)
    rw [Finset.sum_insert (by simpa using hji.symm), Finset.sum_singleton] at hsum
    exact (add_le_add_right (hdw j) _).trans hsum
  let B := {x | Thermal.excess w (1 - d) x ≤ d * (S - d)}
  let p := Thermal.initial g
  let K := convexHull ℝ (insert p B)
  have hp : p ∈ K := subset_convexHull ℝ _ (Set.mem_insert _ _)
  have hK : Convex ℝ K := convex_convexHull ℝ _
  have hTmap (T : Matrix I I ℝ) (hT : Thermal.twoLevel w T) : Set.MapsTo T.mulVec K K := by
    have hB (i : I) (hi : i ≠ g) : Thermal.pulse w g i ∈ B := by
      change Thermal.excess w (1 - d) (Thermal.pulse w g i) ≤ _
      rw [Thermal.pulse_excess hi (fun j => (hw j).le) hwg hd.le (hdw i) hd1]
      exact mul_le_mul_of_nonneg_left (by linarith [hS i hi]) hd.le
    have hTp : T.mulVec p ∈ K := by
      rcases Thermal.initial_image hw hwg hT with h | ⟨i, hi, t, ht, ht1, h⟩
      · rw [show T.mulVec p = p from h]
        exact hp
      · rw [show T.mulVec p = (1 - t) • p + t • Thermal.pulse w g i from h]
        exact hK hp (subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (hB i hi)))
          (sub_nonneg.mpr ht1) ht (by ring)
    apply convexHull_min ?_ (hK.linear_preimage T.mulVecLin)
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact hTp
    · exact subset_convexHull ℝ _ (Set.mem_insert_of_mem _
        ((Thermal.excess_contract hT (1 - d) x).trans hx))
  have hfold (L : List (Matrix I I ℝ)) (hL : ∀ T ∈ L, Thermal.twoLevel w T) :
      L.foldr (fun T s => T.mulVec s) p ∈ K := by
    induction L with
    | nil => exact hp
    | cons T L ih =>
      exact hTmap T (hL T (List.mem_cons_self ..)) (ih fun U hU => hL U (List.mem_cons_of_mem _ hU))
  have hbound : K ⊆ {x | ∑ i ∈ univ.erase g, x i ≤ S - d ^ 2} := by
    apply convexHull_min
    · intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hx
      · have hnon : 0 ≤ S - d ^ 2 := by
          obtain ⟨i, hi⟩ := hexc
          nlinarith [hS i hi, mul_nonneg hd.le (sub_nonneg.mpr hd1), hw i]
        change (∑ i ∈ univ.erase g, p i) ≤ _
        calc
          _ = 0 := Finset.sum_eq_zero fun i hi => by
            simp [p, Thermal.initial, (Finset.mem_erase.mp hi).1]
          _ ≤ _ := hnon
      · change (∑ i ∈ univ.erase g, x i) ≤ _
        have hcollect : (∑ i ∈ univ.erase g, x i) - (1 - d) * S ≤ Thermal.excess w (1 - d) x := by
          dsimp [S, Thermal.excess]
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact (Finset.sum_le_sum fun i _ => le_max_left _ _).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun i _ _ => le_max_right _ _)
        change Thermal.excess w (1 - d) x ≤ d * (S - d) at hx
        nlinarith
    · apply convex_halfSpace_le
      refine ⟨?_, ?_⟩
      · intro a b
        simp [Finset.sum_add_distrib]
      · intro t a
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine ⟨d ^ 2, sq_pos_of_pos hd, fun x hx => hbound ?_⟩
  apply convexHull_min ?_ hK hx
  rintro x ⟨L, hL, rfl⟩
  exact hfold L hL

theorem wishpool_solution : wishpool_target_prop := by
  intro extraLevels I g energy beta hg _ _ w W _ p r T outputs
  let S := ∑ i ∈ univ.erase g, w i
  have hg' : w g = 1 := by simp [w, hg]
  have hi (i : I) : 0 < w i := Real.exp_pos _
  have h01 : (1 : I) ≠ g := by
    change (1 : Fin (extraLevels + 3)) ≠ 0
    norm_num [Fin.ext_iff, Fin.val_ofNat, Nat.mod_eq_of_lt (show 1 < extraLevels + 3 by omega)]
  have h02 : (2 : I) ≠ g := by
    change (2 : Fin (extraLevels + 3)) ≠ 0
    norm_num [Fin.ext_iff, Fin.val_ofNat, Nat.mod_eq_of_lt (show 2 < extraLevels + 3 by omega)]
  have h12 : (2 : I) ≠ 1 := by
    change (2 : Fin (extraLevels + 3)) ≠ 1
    norm_num [Fin.ext_iff, Fin.val_ofNat, Nat.mod_eq_of_lt (show 1 < extraLevels + 3 by omega),
      Nat.mod_eq_of_lt (show 2 < extraLevels + 3 by omega)]
  have hexc : ∃ i : I, i ≠ g := ⟨1, h01⟩
  have hother : ∀ i : I, i ≠ g → ∃ j : I, j ≠ g ∧ j ≠ i := by
    intro i _
    by_cases h : i = 1
    · exact ⟨2, h02, h ▸ h12⟩
    · exact ⟨1, h01, Ne.symm h⟩
  have hsum : W = S := by
    unfold W S
    rw [show univ.erase g = univ.filter (fun i : I => i ≠ g) by ext; simp,
      Finset.sum_filter]
    simp only [ite_not]
  obtain ⟨d, hd, hbound⟩ := Thermal.bound_sequences w g hi hg' hexc hother
  refine ⟨d, hd, ?_⟩
  intro x hx
  have hBx : (∑ i ∈ univ.erase g, x i) ≤ S - d := hbound x hx
  change d ≤ ∑ i : I, |(if i = g then 1 - W else w i) - x i|
  rw [hsum]
  calc
    d ≤ S - ∑ i ∈ univ.erase g, x i := by linarith
    _ = ∑ i ∈ univ.erase g, (w i - x i) := by rw [Finset.sum_sub_distrib]
    _ ≤ ∑ i ∈ univ.erase g, |(if i = g then 1 - S else w i) - x i| := by
      apply Finset.sum_le_sum
      intro i hi'
      rw [ite_eq_right (Finset.mem_erase.mp hi').1]
      exact le_abs_self _
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => abs_nonneg _)
