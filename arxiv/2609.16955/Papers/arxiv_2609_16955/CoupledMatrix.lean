module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Valentin Féray, Lucas Teyssier,
"The Aldous chain on cladograms mixes in order n^2 steps", arXiv:2609.16955 (v2),
https://arxiv.org/abs/2609.16955. Original paper copyright (c) 2026 Valentin Féray,
Lucas Teyssier, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2609_16955.CoupledActiveProb

/-!
# Coupled Transition Matrix, Stochasticity, Invariant Preservation, and Marginals

This module defines the full transition matrix `coupledMatrix n` of the multicolor coupling on
`CoupledState n` (`Section 2.3`, lines 2193–2216), proves that it is row-stochastic
(`isStochasticMatrix_coupledMatrix`), proves that positive-probability steps preserve
`IsCoupledInvariant` (`coupledMatrix_pos_preserves_invariant`), and verifies exact one-step
marginal intertwining onto `coloredMatrix n` (`X`) and `aldousMatrix n` (`u` and `v`).

## Main declarations

- `coupledMatrix`: transition matrix of the multicolor coupling on `CoupledState n`.
- `isStochasticMatrix_coupledMatrix`: row-stochasticity of `coupledMatrix n` for $n \ge 4$.
- `coupledMatrix_pos_preserves_invariant`: preservation of `IsCoupledInvariant` along
  positive-probability transitions of `coupledMatrix n`.
- `sum_coupledMatrix_projX`, `sum_coupledMatrix_projU`, `sum_coupledMatrix_projV`: marginal
  intertwining of `coupledMatrix n` onto `coloredMatrix n` (`X`) and `aldousMatrix n` (`u`, `v`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.16955v2`),
Section 2.3 (`\label{s: definition of the two-step coupling}`, lines 2193–2216).
-/

public section

open scoped BigOperators Finset Matrix Nat
open Finset MeasureTheory PhylogeneticTree ProbabilityTheory SimpleGraph

namespace Papers.arxiv_2609_16955

/-! ### 1. Transition Matrix `coupledMatrix` -/

/-- Transition matrix of the multicolor coupling on `CoupledState n`:
- In the active invariant phase ($C(X) = C(Y) \ge 4$, $u = \mathrm{Uncolor}(X)$,
  $v = \mathrm{Uncolor}(Y)$, $\mathcal{P}_i(X) = \mathcal{P}_i(Y)$ for $i \ge 1$), $(X, Y)$ takes a
  coupled colored step while $(u, v)$ stays equal to $(\mathrm{Uncolor}(X), \mathrm{Uncolor}(Y))$;
- Once $C(X) = 3$ with $X = Y$ and $u = v$, $(X, Y)$ stays absorbed while $u = v$ runs Aldous'
  chain simultaneously;
- Outside the invariant set, the four coordinates evolve independently (receiving zero probability
  on the trajectory law). -/
noncomputable def coupledMatrix (n : ℕ) : Matrix (CoupledState n) (CoupledState n) ℝ := by
  classical
  exact fun s t ↦
    if h1 : SameColoredComponents s.X s.Y ∧ 4 ≤ s.X.numColors ∧
        s.u = s.X.forgetColors ∧ s.v = s.Y.forgetColors then
      if t.u = t.X.forgetColors ∧ t.v = t.Y.forgetColors then
        coupledActiveProb s.X s.Y h1.2.1 h1.1 t.X t.Y
      else 0
    else if _h2 : ¬ 4 ≤ s.X.numColors ∧ s.X = s.Y ∧ s.u = s.v then
      if t.X = s.X ∧ t.Y = s.Y ∧ t.u = t.v then aldousMatrix n s.u t.u else 0
    else
      coloredMatrix n s.X t.X * coloredMatrix n s.Y t.Y *
        aldousMatrix n s.u t.u * aldousMatrix n s.v t.v

private lemma coupledMatrix_of_active {n : ℕ} {s t : CoupledState n}
    (h1 : SameColoredComponents s.X s.Y ∧ 4 ≤ s.X.numColors ∧
      s.u = s.X.forgetColors ∧ s.v = s.Y.forgetColors) :
    coupledMatrix n s t =
      if t.u = t.X.forgetColors ∧ t.v = t.Y.forgetColors then
        coupledActiveProb s.X s.Y h1.2.1 h1.1 t.X t.Y
      else 0 := by
  classical
  change (if h : SameColoredComponents s.X s.Y ∧ 4 ≤ s.X.numColors ∧
      s.u = s.X.forgetColors ∧ s.v = s.Y.forgetColors then _ else _) = _
  rw [dite_eq_left h1]

private lemma coupledMatrix_of_absorbed {n : ℕ} {s t : CoupledState n}
    (h2 : ¬ 4 ≤ s.X.numColors ∧ s.X = s.Y ∧ s.u = s.v) :
    coupledMatrix n s t =
      if t.X = s.X ∧ t.Y = s.Y ∧ t.u = t.v then aldousMatrix n s.u t.u else 0 := by
  classical
  have h1 : ¬ (SameColoredComponents s.X s.Y ∧ 4 ≤ s.X.numColors ∧
      s.u = s.X.forgetColors ∧ s.v = s.Y.forgetColors) := fun h ↦ h2.1 h.2.1
  change (if h : SameColoredComponents s.X s.Y ∧ 4 ≤ s.X.numColors ∧
      s.u = s.X.forgetColors ∧ s.v = s.Y.forgetColors then _
    else if h' : ¬ 4 ≤ s.X.numColors ∧ s.X = s.Y ∧ s.u = s.v then _ else _) = _
  rw [dite_eq_right h1, dite_eq_left h2]

private lemma coupledMatrix_of_off {n : ℕ} {s t : CoupledState n}
    (h1 : ¬ (SameColoredComponents s.X s.Y ∧ 4 ≤ s.X.numColors ∧
      s.u = s.X.forgetColors ∧ s.v = s.Y.forgetColors))
    (h2 : ¬ (¬ 4 ≤ s.X.numColors ∧ s.X = s.Y ∧ s.u = s.v)) :
    coupledMatrix n s t =
      coloredMatrix n s.X t.X * coloredMatrix n s.Y t.Y *
        aldousMatrix n s.u t.u * aldousMatrix n s.v t.v := by
  classical
  change (if h : SameColoredComponents s.X s.Y ∧ 4 ≤ s.X.numColors ∧
      s.u = s.X.forgetColors ∧ s.v = s.Y.forgetColors then _
    else if h' : ¬ 4 ≤ s.X.numColors ∧ s.X = s.Y ∧ s.u = s.v then _ else _) = _
  rw [dite_eq_right h1, dite_eq_right h2]

private def coupledStateProdEquiv (n : ℕ) :
    CoupledState n ≃ ColoredCladogram n × ColoredCladogram n × CladogramN n × CladogramN n where
  toFun t := (t.X, t.Y, t.u, t.v)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma sum_coupledState_eq_prod {n : ℕ}
    (g : ColoredCladogram n → ColoredCladogram n → CladogramN n → CladogramN n → ℝ) :
    (∑ t : CoupledState n, g t.X t.Y t.u t.v) =
      ∑ X' : ColoredCladogram n, ∑ Y' : ColoredCladogram n,
        ∑ u' : CladogramN n, ∑ v' : CladogramN n, g X' Y' u' v' := by
  have heq : (∑ t : CoupledState n, g t.X t.Y t.u t.v) =
      ∑ p : ColoredCladogram n × ColoredCladogram n × CladogramN n × CladogramN n,
        g p.1 p.2.1 p.2.2.1 p.2.2.2 :=
    Fintype.sum_equiv (coupledStateProdEquiv n) _ _ fun _ ↦ rfl
  rw [heq]
  simp_rw [Fintype.sum_prod_type]

private lemma sum_coupledState_factor {n : ℕ}
    (f1 : ColoredCladogram n → ℝ) (f2 : ColoredCladogram n → ℝ)
    (f3 : CladogramN n → ℝ) (f4 : CladogramN n → ℝ) :
    (∑ t : CoupledState n, f1 t.X * f2 t.Y * f3 t.u * f4 t.v) =
      (∑ x, f1 x) * (∑ y, f2 y) * (∑ u, f3 u) * (∑ v, f4 v) := by
  rw [sum_coupledState_eq_prod (fun X' Y' u' v' ↦ f1 X' * f2 Y' * f3 u' * f4 v')]
  have step1 : ∀ X' Y' u', (∑ v', f1 X' * f2 Y' * f3 u' * f4 v') =
      f1 X' * f2 Y' * f3 u' * ∑ v', f4 v' := fun _ _ _ ↦ by rw [← Finset.mul_sum]
  have step2 : ∀ X' Y', (∑ u', f1 X' * f2 Y' * f3 u' * ∑ v', f4 v') =
      f1 X' * f2 Y' * (∑ u', f3 u') * ∑ v', f4 v' := fun X' Y' ↦ by
    rw [← Finset.sum_mul, ← Finset.mul_sum]
  have step3 : ∀ X', (∑ Y', f1 X' * f2 Y' * (∑ u', f3 u') * ∑ v', f4 v') =
      f1 X' * (∑ Y', f2 Y') * (∑ u', f3 u') * ∑ v', f4 v' := fun X' ↦ by
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, mul_assoc, mul_assoc]
  simp_rw [step1, step2, step3, ← Finset.sum_mul]

private lemma sum_coupledState_eq_active {n : ℕ} (f : ColoredCladogram n → ColoredCladogram n → ℝ) :
    (∑ t : CoupledState n,
        if t.u = t.X.forgetColors ∧ t.v = t.Y.forgetColors then f t.X t.Y else 0) =
      ∑ X' : ColoredCladogram n, ∑ Y' : ColoredCladogram n, f X' Y' := by
  rw [sum_coupledState_eq_prod
    (fun X' Y' u' v' ↦ if u' = X'.forgetColors ∧ v' = Y'.forgetColors then f X' Y' else 0)]
  refine Finset.sum_congr rfl fun X' _ ↦ Finset.sum_congr rfl fun Y' _ ↦ ?_
  have hpt : ∀ u : CladogramN n,
      (∑ v : CladogramN n,
        if u = X'.forgetColors ∧ v = Y'.forgetColors then f X' Y' else 0) =
      if u = X'.forgetColors then f X' Y' else 0 := fun u ↦ by
    by_cases hu : u = X'.forgetColors <;> simp [hu]
  simp_rw [hpt]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma sum_coupledState_active_pred {n : ℕ}
    (P : ColoredCladogram n → Prop) [DecidablePred P]
    (f : ColoredCladogram n → ColoredCladogram n → ℝ) :
    (∑ t : CoupledState n,
      if P t.X then
        if t.u = t.X.forgetColors ∧ t.v = t.Y.forgetColors then f t.X t.Y else 0
      else 0) =
      ∑ X' : ColoredCladogram n, if P X' then ∑ Y' : ColoredCladogram n, f X' Y' else 0 := by
  have hrew : ∀ t : CoupledState n,
      (if P t.X then
        if t.u = t.X.forgetColors ∧ t.v = t.Y.forgetColors then f t.X t.Y else 0
      else 0) =
      if t.u = t.X.forgetColors ∧ t.v = t.Y.forgetColors then
        (if P t.X then f t.X t.Y else 0) else 0 := fun t ↦ by
    split_ifs <;> rfl
  simp_rw [hrew]
  rw [sum_coupledState_eq_active (fun X' Y' ↦ if P X' then f X' Y' else 0)]
  refine Finset.sum_congr rfl fun X' _ ↦ ?_
  by_cases hP : P X' <;> simp [hP]

private lemma sum_coupledState_active_predY {n : ℕ}
    (Q : ColoredCladogram n → Prop) [DecidablePred Q]
    (f : ColoredCladogram n → ColoredCladogram n → ℝ) :
    (∑ t : CoupledState n,
      if Q t.Y then
        if t.u = t.X.forgetColors ∧ t.v = t.Y.forgetColors then f t.X t.Y else 0
      else 0) =
      ∑ Y' : ColoredCladogram n, if Q Y' then ∑ X' : ColoredCladogram n, f X' Y' else 0 := by
  have hrew : ∀ t : CoupledState n,
      (if Q t.Y then
        if t.u = t.X.forgetColors ∧ t.v = t.Y.forgetColors then f t.X t.Y else 0
      else 0) =
      if t.u = t.X.forgetColors ∧ t.v = t.Y.forgetColors then
        (if Q t.Y then f t.X t.Y else 0) else 0 := fun t ↦ by
    split_ifs <;> rfl
  simp_rw [hrew]
  rw [sum_coupledState_eq_active (fun X' Y' ↦ if Q Y' then f X' Y' else 0), Finset.sum_comm]
  refine Finset.sum_congr rfl fun Y' _ ↦ ?_
  by_cases hQ : Q Y' <;> simp [hQ]

private lemma sum_coupledState_active_projU {n : ℕ} (u' : CladogramN n)
    (f : ColoredCladogram n → ColoredCladogram n → ℝ) :
    (∑ t : CoupledState n,
      if t.u = u' then
        if t.u = t.X.forgetColors ∧ t.v = t.Y.forgetColors then f t.X t.Y else 0
      else 0) =
      ∑ X' : ColoredCladogram n,
        if X'.forgetColors = u' then ∑ Y' : ColoredCladogram n, f X' Y' else 0 := by
  classical
  rw [← sum_coupledState_active_pred (fun X' ↦ X'.forgetColors = u') f]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases huv : t.u = t.X.forgetColors ∧ t.v = t.Y.forgetColors
  · by_cases hu : t.u = u'
    · have hx : t.X.forgetColors = u' := huv.1.symm.trans hu
      simp [huv, hx]
    · have hx : t.X.forgetColors ≠ u' := fun h ↦ hu (huv.1.trans h)
      simp [huv, hx]
  · simp [huv]

private lemma sum_coupledState_active_projV {n : ℕ} (v' : CladogramN n)
    (f : ColoredCladogram n → ColoredCladogram n → ℝ) :
    (∑ t : CoupledState n,
      if t.v = v' then
        if t.u = t.X.forgetColors ∧ t.v = t.Y.forgetColors then f t.X t.Y else 0
      else 0) =
      ∑ Y' : ColoredCladogram n,
        if Y'.forgetColors = v' then ∑ X' : ColoredCladogram n, f X' Y' else 0 := by
  classical
  rw [← sum_coupledState_active_predY (fun Y' ↦ Y'.forgetColors = v') f]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases huv : t.u = t.X.forgetColors ∧ t.v = t.Y.forgetColors
  · by_cases hv : t.v = v'
    · have hy : t.Y.forgetColors = v' := huv.2.symm.trans hv
      simp [huv, hy]
    · have hy : t.Y.forgetColors ≠ v' := fun h ↦ hv (huv.2.trans h)
      simp [huv, hy]
  · simp [huv]

/-! ### 2. Stochasticity, Invariant Preservation, and Marginal Projections -/

/-- `coupledMatrix n` is a row-stochastic matrix for every $n \ge 4$. -/
theorem isStochasticMatrix_coupledMatrix {n : ℕ} (hn : 4 ≤ n) :
    IsStochasticMatrix (coupledMatrix n) := by
  classical
  have hC := isStochasticMatrix_coloredMatrix hn
  have hA := isStochasticMatrix_aldousMatrix (by omega : 3 ≤ n)
  refine ⟨fun s t ↦ ?_, fun s ↦ ?_⟩
  · by_cases h1 : SameColoredComponents s.X s.Y ∧ 4 ≤ s.X.numColors ∧
        s.u = s.X.forgetColors ∧ s.v = s.Y.forgetColors
    · rw [coupledMatrix_of_active h1]
      split_ifs
      · exact coupledActiveProb_nonneg h1.2.1 h1.1 t.X t.Y
      · norm_num
    · by_cases h2 : ¬ 4 ≤ s.X.numColors ∧ s.X = s.Y ∧ s.u = s.v
      · rw [coupledMatrix_of_absorbed h2]
        split_ifs
        · exact hA.nonneg s.u t.u
        · norm_num
      · rw [coupledMatrix_of_off h1 h2]
        exact mul_nonneg (mul_nonneg (mul_nonneg (hC.nonneg s.X t.X) (hC.nonneg s.Y t.Y))
          (hA.nonneg s.u t.u)) (hA.nonneg s.v t.v)
  · by_cases h1 : SameColoredComponents s.X s.Y ∧ 4 ≤ s.X.numColors ∧
        s.u = s.X.forgetColors ∧ s.v = s.Y.forgetColors
    · simp_rw [coupledMatrix_of_active h1]
      rw [sum_coupledState_eq_active]
      simp_rw [sum_coupledActiveProb_right hn h1.2.1 h1.1]
      exact hC.row_sum s.X
    · by_cases h2 : ¬ 4 ≤ s.X.numColors ∧ s.X = s.Y ∧ s.u = s.v
      · simp_rw [coupledMatrix_of_absorbed h2]
        rw [sum_coupledState_eq_prod
          (fun X' Y' u' v' ↦ if X' = s.X ∧ Y' = s.Y ∧ u' = v' then aldousMatrix n s.u u' else 0)]
        rw [Finset.sum_eq_single s.X]
        · rw [Finset.sum_eq_single s.Y]
          · simp [hA.row_sum s.u]
          · intro Y' _ hY
            simp [hY]
          · intro hnot
            exact absurd (Finset.mem_univ _) hnot
        · intro X' _ hX
          simp [hX]
        · intro hnot
          exact absurd (Finset.mem_univ _) hnot
      · simp_rw [coupledMatrix_of_off h1 h2]
        rw [sum_coupledState_factor, hC.row_sum, hC.row_sum, hA.row_sum, hA.row_sum]
        norm_num

/-- Any transition of positive probability under `coupledMatrix n` preserves
`IsCoupledInvariant`. -/
theorem coupledMatrix_pos_preserves_invariant {n : ℕ} {s t : CoupledState n}
    (hs : IsCoupledInvariant s) (hpos : 0 < coupledMatrix n s t) :
    IsCoupledInvariant t := by
  rw [isCoupledInvariant_iff] at hs ⊢
  rcases hs with h1 | h2
  · rw [coupledMatrix_of_active h1] at hpos
    split_ifs at hpos with hcond
    · obtain ⟨hu, hv⟩ := hcond
      have hcomp := sameColoredComponents_of_coupledActiveProb_pos h1.2.1 h1.1 hpos
      by_cases h4t : 4 ≤ t.X.numColors
      · exact Or.inl ⟨hcomp, h4t, hu, hv⟩
      · have h3t : t.X.numColors = 3 := by
          have h3 := t.X.three_le_numColors
          omega
        have ht_eq := eq_of_sameColoredComponents_of_numColors_eq_three hcomp h3t
        exact Or.inr ⟨h4t, ht_eq, hu ▸ hv ▸ ht_eq ▸ rfl⟩
    · linarith
  · rw [coupledMatrix_of_absorbed h2] at hpos
    split_ifs at hpos with hcond2
    · obtain ⟨hX, hY, huv⟩ := hcond2
      rw [hX, hY]
      exact Or.inr ⟨h2.1, h2.2.1, huv⟩
    · linarith

/-- Marginal projection of `coupledMatrix n` onto the first colored coordinate `X` equals
`coloredMatrix n`. -/
theorem sum_coupledMatrix_projX {n : ℕ} (hn : 4 ≤ n) (s : CoupledState n)
    (X' : ColoredCladogram n) :
    (∑ t : CoupledState n, if t.X = X' then coupledMatrix n s t else 0) =
      coloredMatrix n s.X X' := by
  classical
  have hC := isStochasticMatrix_coloredMatrix hn
  have hA := isStochasticMatrix_aldousMatrix (by omega : 3 ≤ n)
  by_cases h1 : SameColoredComponents s.X s.Y ∧ 4 ≤ s.X.numColors ∧
      s.u = s.X.forgetColors ∧ s.v = s.Y.forgetColors
  · simp_rw [coupledMatrix_of_active h1]
    rw [sum_coupledState_active_pred (fun Z ↦ Z = X')
      (coupledActiveProb s.X s.Y h1.2.1 h1.1)]
    simp_rw [sum_coupledActiveProb_right hn h1.2.1 h1.1]
    simp
  · by_cases h2 : ¬ 4 ≤ s.X.numColors ∧ s.X = s.Y ∧ s.u = s.v
    · simp_rw [coupledMatrix_of_absorbed h2]
      rw [sum_coupledState_eq_prod
        (fun Z Y' u' v' ↦ if Z = X' then
          if Z = s.X ∧ Y' = s.Y ∧ u' = v' then aldousMatrix n s.u u' else 0 else 0)]
      rw [Finset.sum_eq_single s.X]
      · rw [Finset.sum_eq_single s.Y]
        · by_cases hXX : s.X = X'
          · rw [← hXX]
            simp [coloredMatrix_apply, coloredStepProb_of_not_four_le h2.1, hA.row_sum s.u]
          · simp [hXX, coloredMatrix_apply, coloredStepProb_of_not_four_le h2.1]
        · intro Y' _ hY
          simp [hY]
        · intro hnot
          exact absurd (Finset.mem_univ _) hnot
      · intro Z _ hZ
        simp [hZ]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    · simp_rw [coupledMatrix_of_off h1 h2]
      have hrew : ∀ t : CoupledState n,
          (if t.X = X' then coloredMatrix n s.X t.X * coloredMatrix n s.Y t.Y *
              aldousMatrix n s.u t.u * aldousMatrix n s.v t.v else 0) =
            (if t.X = X' then coloredMatrix n s.X t.X else 0) *
              coloredMatrix n s.Y t.Y * aldousMatrix n s.u t.u * aldousMatrix n s.v t.v := by
        intro t
        split_ifs <;> ring
      simp_rw [hrew]
      rw [sum_coupledState_factor (fun Z ↦ if Z = X' then coloredMatrix n s.X Z else 0),
        hC.row_sum, hA.row_sum, hA.row_sum]
      simp

/-- Marginal projection of `coupledMatrix n` onto the first uncolored coordinate `u` equals
`aldousMatrix n`. -/
theorem sum_coupledMatrix_projU {n : ℕ} (hn : 4 ≤ n) (s : CoupledState n) (u' : CladogramN n) :
    (∑ t : CoupledState n, if t.u = u' then coupledMatrix n s t else 0) =
      aldousMatrix n s.u u' := by
  classical
  have hC := isStochasticMatrix_coloredMatrix hn
  have hA := isStochasticMatrix_aldousMatrix (by omega : 3 ≤ n)
  by_cases h1 : SameColoredComponents s.X s.Y ∧ 4 ≤ s.X.numColors ∧
      s.u = s.X.forgetColors ∧ s.v = s.Y.forgetColors
  · simp_rw [coupledMatrix_of_active h1]
    rw [sum_coupledState_active_projU u' (coupledActiveProb s.X s.Y h1.2.1 h1.1)]
    simp_rw [sum_coupledActiveProb_right hn h1.2.1 h1.1]
    rw [sum_coloredMatrix_forgetColors_eq_aldousMatrix h1.2.1 u', h1.2.2.1]
  · by_cases h2 : ¬ 4 ≤ s.X.numColors ∧ s.X = s.Y ∧ s.u = s.v
    · simp_rw [coupledMatrix_of_absorbed h2]
      rw [sum_coupledState_eq_prod
        (fun X' Y' u'' v' ↦ if u'' = u' then
          if X' = s.X ∧ Y' = s.Y ∧ u'' = v' then aldousMatrix n s.u u'' else 0 else 0)]
      rw [Finset.sum_eq_single s.X]
      · rw [Finset.sum_eq_single s.Y]
        · rw [Finset.sum_eq_single u']
          · simp
          · intro u'' _ hu''
            simp [hu'']
          · intro hnot
            exact absurd (Finset.mem_univ _) hnot
        · intro Y' _ hY
          simp [hY]
        · intro hnot
          exact absurd (Finset.mem_univ _) hnot
      · intro X' _ hX
        simp [hX]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    · simp_rw [coupledMatrix_of_off h1 h2]
      have hrew : ∀ t : CoupledState n,
          (if t.u = u' then coloredMatrix n s.X t.X * coloredMatrix n s.Y t.Y *
              aldousMatrix n s.u t.u * aldousMatrix n s.v t.v else 0) =
            coloredMatrix n s.X t.X * coloredMatrix n s.Y t.Y *
              (if t.u = u' then aldousMatrix n s.u t.u else 0) * aldousMatrix n s.v t.v := by
        intro t
        split_ifs <;> ring
      simp_rw [hrew]
      rw [sum_coupledState_factor (coloredMatrix n s.X) (coloredMatrix n s.Y)
          (fun w ↦ if w = u' then aldousMatrix n s.u w else 0),
        hC.row_sum, hC.row_sum, hA.row_sum]
      simp

/-- Marginal projection of `coupledMatrix n` onto the second uncolored coordinate `v` equals
`aldousMatrix n`. -/
theorem sum_coupledMatrix_projV {n : ℕ} (hn : 4 ≤ n) (s : CoupledState n) (v' : CladogramN n) :
    (∑ t : CoupledState n, if t.v = v' then coupledMatrix n s t else 0) =
      aldousMatrix n s.v v' := by
  classical
  have hC := isStochasticMatrix_coloredMatrix hn
  have hA := isStochasticMatrix_aldousMatrix (by omega : 3 ≤ n)
  by_cases h1 : SameColoredComponents s.X s.Y ∧ 4 ≤ s.X.numColors ∧
      s.u = s.X.forgetColors ∧ s.v = s.Y.forgetColors
  · simp_rw [coupledMatrix_of_active h1]
    rw [sum_coupledState_active_projV v' (coupledActiveProb s.X s.Y h1.2.1 h1.1)]
    simp_rw [sum_coupledActiveProb_left hn h1.2.1 h1.1]
    have h4Y : 4 ≤ s.Y.numColors := h1.1.numColors_eq ▸ h1.2.1
    rw [sum_coloredMatrix_forgetColors_eq_aldousMatrix h4Y v', h1.2.2.2]
  · by_cases h2 : ¬ 4 ≤ s.X.numColors ∧ s.X = s.Y ∧ s.u = s.v
    · simp_rw [coupledMatrix_of_absorbed h2]
      rw [sum_coupledState_eq_prod
        (fun X' Y' u' v'' ↦ if v'' = v' then
          if X' = s.X ∧ Y' = s.Y ∧ u' = v'' then aldousMatrix n s.u u' else 0 else 0)]
      rw [Finset.sum_eq_single s.X]
      · rw [Finset.sum_eq_single s.Y]
        · rw [Finset.sum_eq_single v']
          · simp [h2.2.2]
          · intro u'' _ hu''
            simp [hu'']
          · intro hnot
            exact absurd (Finset.mem_univ _) hnot
        · intro Y' _ hY
          simp [hY]
        · intro hnot
          exact absurd (Finset.mem_univ _) hnot
      · intro X' _ hX
        simp [hX]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    · simp_rw [coupledMatrix_of_off h1 h2]
      have hrew : ∀ t : CoupledState n,
          (if t.v = v' then coloredMatrix n s.X t.X * coloredMatrix n s.Y t.Y *
              aldousMatrix n s.u t.u * aldousMatrix n s.v t.v else 0) =
            coloredMatrix n s.X t.X * coloredMatrix n s.Y t.Y *
              aldousMatrix n s.u t.u * (if t.v = v' then aldousMatrix n s.v t.v else 0) := by
        intro t
        split_ifs <;> ring
      simp_rw [hrew]
      rw [sum_coupledState_factor (coloredMatrix n s.X) (coloredMatrix n s.Y) (aldousMatrix n s.u)
          (fun w ↦ if w = v' then aldousMatrix n s.v w else 0),
        hC.row_sum, hC.row_sum, hA.row_sum]
      simp

end Papers.arxiv_2609_16955
