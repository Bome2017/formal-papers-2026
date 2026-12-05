module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laszlo Csirmaz, "On the Supremum of
   Singleton Ratios in Submodular Functions", arXiv:2604.23634,
   https://arxiv.org/abs/2604.23634. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_23634.Defs

import PaperLib.Probability.RandomMatrixUniversality.FredholmDet
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Upper Bound on the Supremum of Singleton Ratios

This module formalizes the extremal-ray maximum attainment and the `2 ^ (2 ^ n - 1) < 2 ^ (2 ^ n)`
upper bound for `λ_n` from László Csirmaz, *"On the Supremum of Singleton Ratios in Submodular
Functions"* (`sdsf.tex`, `arXiv:2604.23634`):

* **Extremal-ray singleton ratio bound**: every extremal ray generator `e` of `polymatroidCone N`
  with `0 < e {a}` satisfies `singletonRatio e a ≤ 2 ^ (2 ^ |N| - 1)` and
  `singletonRatio e a < 2 ^ (2 ^ |N|)`, proved by Cramer's rule on an invertible `(2^|N| - 1)`
  square submatrix of active basic Shannon constraints
  (`exists_active_basicShannonIndex_of_isExtremalRayGen`), integer determinant integrality
  (`1 ≤ |det M|`), and Hadamard's inequality (`ProbabilityTheory.abs_det_le_prod_sqrt_sum_sq`)
  combined with the row bound `sum_sq_basicShannonCoeff_le_four`.
* **Reduced-polymatroid upper bound**: every `a`-reduced polymatroid `f` with `0 < f {a}`
  satisfies `singletonRatio f a ≤ 2 ^ (2 ^ |N| - 1) < 2 ^ (2 ^ |N|)`.
* **Maximum attainment and upper bound for `lambdaRatio`**: for every `n ≥ 1`, `lambdaRatio n` is
  attained by an extremal ray generator (`lambdaRatio_eq_max_extremalRayGen`,
  `lambdaRatio_eq_max_extremal`) and satisfies `lambdaRatio n ≤ 2 ^ (2 ^ n - 1)`; for all `n : ℕ`,
  `lambdaRatio n < 2 ^ (2 ^ n)`.

## Source correspondence

From `sdsf.tex`:
* `sdsf.tex:285-308`: `lambdaRatio_eq_max_extremalRayGen`, `lambdaRatio_eq_max_extremal`.
* `sdsf.tex:310-328`: `singletonRatio_le_two_pow_sub_one_of_isExtremalRayGen`,
  `singletonRatio_lt_two_pow_of_isExtremalRayGen`,
  `singletonRatio_le_two_pow_sub_one_of_isReduced`, `singletonRatio_lt_two_pow_of_isReduced`.
* Theorem 1 (`sdsf.tex:279-281`, upper bound):
  `lambdaRatio_le_two_pow_sub_one`, `lambdaRatio_lt_two_pow_two_pow`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2604_23634

open PaperLib.Optimization.Combinatorial
open scoped Matrix

/-! ### 1. Extremal-ray and reduced-polymatroid upper bounds -/

section ExtremalBound

private lemma sum_finset_eq_add_colEquiv {N : Type*} [Fintype N]
    {D : ℕ} (a : N) (colEquiv : Fin D ≃ { S : Finset N // S ≠ {a} }) (g : Finset N → ℝ) :
    ∑ S : Finset N, g S = g {a} + ∑ j : Fin D, g (colEquiv j).1 := by
  classical
  rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ {a})]
  congr 1
  refine (Finset.sum_bij (fun (j : Fin D) _ ↦ (colEquiv j).1)
    (fun j _ ↦ Finset.mem_erase.mpr ⟨(colEquiv j).2, Finset.mem_univ _⟩)
    (fun j₁ _ j₂ _ h ↦ colEquiv.injective (Subtype.ext h))
    (fun S hS ↦ ⟨colEquiv.symm ⟨S, (Finset.mem_erase.mp hS).1⟩, Finset.mem_univ _, by simp⟩)
    (fun _ _ ↦ rfl)).symm

private lemma det_ne_zero_of_mulVec_injective {D : ℕ} (M : Matrix (Fin D) (Fin D) ℝ)
    (hinj : ∀ v : Fin D → ℝ, M *ᵥ v = 0 → v = 0) : M.det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact hv_ne (hinj v hv_mul)

/-- Every extremal ray generator `e` of `polymatroidCone N` with `0 < e {a}` satisfies
`singletonRatio e a ≤ 2 ^ (2 ^ |N| - 1)`. -/
theorem singletonRatio_le_two_pow_sub_one_of_isExtremalRayGen
    {N : Type*} [Fintype N] [DecidableEq N] {e : Finset N → ℝ} {a : N}
    (he : (polymatroidCone N).IsExtremalRayGen e) (ha : 0 < e {a}) :
    singletonRatio e a ≤ (2 : ℝ) ^ (2 ^ Fintype.card N - 1) := by
  let D : ℕ := 2 ^ Fintype.card N - 1
  obtain ⟨idx, hidx_zero, _, hidx_ker⟩ :=
    exists_active_basicShannonIndex_of_isExtremalRayGen he
  have hcard : Fintype.card { S : Finset N // S ≠ {a} } = D := by
    rw [Fintype.card_subtype_compl, Fintype.card_finset]
    congr 1
  let colEquiv : Fin D ≃ { S : Finset N // S ≠ {a} } :=
    (Fintype.equivFinOfCardEq hcard).symm
  let M_int : Matrix (Fin D) (Fin D) ℤ :=
    Matrix.of fun r j ↦ basicShannonCoeff (idx r) (colEquiv j).1
  let M_real : Matrix (Fin D) (Fin D) ℝ := M_int.map Int.cast
  let col_a : Fin D → ℝ := fun r ↦ (basicShannonCoeff (idx r) {a} : ℝ)
  have hM_mulVec_inj : ∀ v : Fin D → ℝ, M_real *ᵥ v = 0 → v = 0 := by
    intro v hv_mul
    let w : Finset N → ℝ :=
      fun S ↦ if hS : S = {a} then 0 else v (colEquiv.symm ⟨S, hS⟩)
    have hwa : w {a} = 0 := by simp [w]
    have hwj : ∀ j : Fin D, w (colEquiv j).1 = v j := fun j ↦ by
      have hne : (colEquiv j).1 ≠ {a} := (colEquiv j).2
      have hsub : (⟨(colEquiv j).1, hne⟩ : { S : Finset N // S ≠ {a} }) = colEquiv j := rfl
      simp only [w, hne, ↓reduceDIte, hsub, Equiv.symm_apply_apply]
    have hw_ker : w ∈ ⨅ r, LinearMap.ker (basicShannonDual (idx r)) := by
      rw [Submodule.mem_iInf]
      intro r
      rw [LinearMap.mem_ker, basicShannonDual_apply,
        sum_finset_eq_add_colEquiv a colEquiv, hwa, mul_zero, zero_add]
      have hsum : (∑ j : Fin D, (basicShannonCoeff (idx r) (colEquiv j).1 : ℝ) *
          w (colEquiv j).1) = (M_real *ᵥ v) r := by
        rw [Matrix.mulVec_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hwj j]
        rfl
      rw [hsum, hv_mul, Pi.zero_apply]
    rw [hidx_ker, Submodule.mem_span_singleton] at hw_ker
    obtain ⟨t, ht⟩ := hw_ker
    have hta : t * e {a} = 0 := by
      have h := congrFun ht {a}
      simpa only [Pi.smul_apply, smul_eq_mul, hwa] using h
    have ht0 : t = 0 := (mul_eq_zero.mp hta).resolve_right ha.ne'
    have hw0 : w = 0 := by
      rw [← ht, ht0, zero_smul]
    ext j
    rw [← hwj j, hw0, Pi.zero_apply, Pi.zero_apply]
  have hM_det_ne : M_real.det ≠ 0 := det_ne_zero_of_mulVec_injective M_real hM_mulVec_inj
  have hM_det_cast : M_real.det = (M_int.det : ℝ) := by
    change ((Int.castRingHom ℝ).mapMatrix M_int).det = (Int.castRingHom ℝ) M_int.det
    exact (RingHom.map_det (Int.castRingHom ℝ) M_int).symm
  have hM_int_ne : M_int.det ≠ 0 := by
    intro h0
    apply hM_det_ne
    rw [hM_det_cast, h0, Int.cast_zero]
  have hM_det_abs : (1 : ℝ) ≤ |M_real.det| := by
    rw [hM_det_cast, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hM_int_ne
  have he_poly : IsPolymatroidFn e := mem_polymatroidCone_iff.mp he.mem
  rw [singletonRatio_le_iff]
  intro b
  by_cases hba : b = a
  · subst hba
    rw [div_self ha.ne']
    exact one_le_pow₀ (by norm_num)
  · have hb_ne : ({b} : Finset N) ≠ {a} := Finset.singleton_injective.ne hba
    let j_b : Fin D := colEquiv.symm ⟨{b}, hb_ne⟩
    have hj_b : (colEquiv j_b).1 = {b} := by simp [j_b]
    let e_vec : Fin D → ℝ := fun j ↦ e (colEquiv j).1
    have he_mulVec : M_real *ᵥ e_vec = (-e {a}) • col_a := by
      ext r
      have hr0 := (hidx_zero r).symm
      rw [basicShannonDual_apply, sum_finset_eq_add_colEquiv a colEquiv] at hr0
      have hsum : (∑ j : Fin D, (basicShannonCoeff (idx r) (colEquiv j).1 : ℝ) *
          e (colEquiv j).1) = (M_real *ᵥ e_vec) r := by
        rw [Matrix.mulVec_apply]
        refine Finset.sum_congr rfl fun j _ ↦ rfl
      rw [hsum] at hr0
      have hcol : (basicShannonCoeff (idx r) {a} : ℝ) = col_a r := rfl
      rw [hcol] at hr0
      simp only [Pi.smul_apply, smul_eq_mul]
      linarith
    have hcramer : M_real.det • e_vec = (-e {a}) • M_real.cramer col_a := by
      calc
        M_real.det • e_vec = (M_real.det • (1 : Matrix (Fin D) (Fin D) ℝ)) *ᵥ e_vec := by
          rw [Matrix.smul_mulVec, Matrix.one_mulVec]
        _ = (M_real.adjugate * M_real) *ᵥ e_vec := by rw [Matrix.adjugate_mul]
        _ = M_real.adjugate *ᵥ (M_real *ᵥ e_vec) := by rw [Matrix.mulVec_mulVec]
        _ = M_real.cramer (M_real *ᵥ e_vec) := (Matrix.cramer_eq_adjugate_mulVec M_real _).symm
        _ = M_real.cramer ((-e {a}) • col_a) := by rw [he_mulVec]
        _ = (-e {a}) • M_real.cramer col_a := M_real.cramer.map_smul (-e {a}) col_a
    have hscalar : M_real.det * e {b} =
        (-e {a}) * (M_real.updateCol j_b col_a).det := by
      have h := congrFun hcramer j_b
      simp only [Pi.smul_apply, smul_eq_mul, e_vec, hj_b, Matrix.cramer_apply] at h
      exact h
    have habs_eq : |M_real.det| * e {b} =
        e {a} * |(M_real.updateCol j_b col_a).det| := by
      have h := congrArg abs hscalar
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (he_poly.nonneg {b}), abs_of_pos ha] at h
      exact h
    have heb_le : e {b} ≤ e {a} * |(M_real.updateCol j_b col_a).det| := by
      calc
        e {b} = 1 * e {b} := (one_mul _).symm
        _ ≤ |M_real.det| * e {b} := mul_le_mul_of_nonneg_right hM_det_abs (he_poly.nonneg {b})
        _ = e {a} * |(M_real.updateCol j_b col_a).det| := habs_eq
    have hdiv_le : e {b} / e {a} ≤ |(M_real.updateCol j_b col_a).det| :=
      (div_le_iff₀ ha).mpr (by linarith)
    let A : Matrix (Fin D) (Fin D) ℝ := M_real.updateCol j_b col_a
    have hhad := ProbabilityTheory.abs_det_le_prod_sqrt_sum_sq A
    have hrow_sq : ∀ r : Fin D, ∑ j : Fin D, A r j ^ 2 ≤ 4 := fun r ↦ by
      let φ : Fin D → Finset N := fun j ↦ if j = j_b then {a} else (colEquiv j).1
      have hφ_inj : Function.Injective φ := by
        intro j₁ j₂ h
        dsimp only [φ] at h
        split_ifs at h with h1 h2 h2
        · exact h1.trans h2.symm
        · exact False.elim ((colEquiv j₂).2 h.symm)
        · exact False.elim ((colEquiv j₁).2 h)
        · exact colEquiv.injective (Subtype.ext h)
      have hterm : ∀ j : Fin D, A r j = (basicShannonCoeff (idx r) (φ j) : ℝ) := fun j ↦ by
        dsimp only [A, φ]
        rw [Matrix.updateCol_apply]
        split_ifs with hj <;> rfl
      calc
        ∑ j : Fin D, A r j ^ 2 =
            ∑ j : Fin D, (basicShannonCoeff (idx r) (φ j) : ℝ) ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hterm j]
        _ = ∑ S ∈ Finset.univ.image φ, (basicShannonCoeff (idx r) S : ℝ) ^ 2 :=
          (Finset.sum_image (s := Finset.univ)
            (f := fun S ↦ (basicShannonCoeff (idx r) S : ℝ) ^ 2)
            fun j₁ _ j₂ _ h ↦ hφ_inj h).symm
        _ ≤ ∑ S : Finset N, (basicShannonCoeff (idx r) S : ℝ) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ sq_nonneg _)
        _ ≤ 4 := sum_sq_basicShannonCoeff_le_four (idx r)
    have hrow_sqrt : ∀ r : Fin D, Real.sqrt (∑ j : Fin D, A r j ^ 2) ≤ 2 := fun r ↦ by
      calc
        Real.sqrt (∑ j : Fin D, A r j ^ 2) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (hrow_sq r)
        _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hprod_le : ∏ r : Fin D, Real.sqrt (∑ j : Fin D, A r j ^ 2) ≤ (2 : ℝ) ^ D := by
      calc
        ∏ r : Fin D, Real.sqrt (∑ j : Fin D, A r j ^ 2) ≤ ∏ _r : Fin D, (2 : ℝ) :=
          Finset.prod_le_prod₀ (fun r _ ↦ Real.sqrt_nonneg _) fun r _ ↦ hrow_sqrt r
        _ = (2 : ℝ) ^ D := by rw [Finset.prod_const, Finset.card_fin]
    exact hdiv_le.trans (hhad.trans hprod_le)

/-- Every extremal ray generator `e` of `polymatroidCone N` with `0 < e {a}` satisfies
`singletonRatio e a < 2 ^ (2 ^ |N|)`. -/
theorem singletonRatio_lt_two_pow_of_isExtremalRayGen
    {N : Type*} [Fintype N] [DecidableEq N] {e : Finset N → ℝ} {a : N}
    (he : (polymatroidCone N).IsExtremalRayGen e) (ha : 0 < e {a}) :
    singletonRatio e a < (2 : ℝ) ^ (2 ^ Fintype.card N) := by
  have hle := singletonRatio_le_two_pow_sub_one_of_isExtremalRayGen he ha
  have hpow_pos : 1 ≤ 2 ^ Fintype.card N := Nat.one_le_pow _ _ (by norm_num)
  have hlt : (2 : ℝ) ^ (2 ^ Fintype.card N - 1) < (2 : ℝ) ^ (2 ^ Fintype.card N) :=
    pow_lt_pow_right₀ (by norm_num) (Nat.sub_lt hpow_pos Nat.one_pos)
  exact hle.trans_lt hlt

/-- Every `a`-reduced polymatroid `f` with `0 < f {a}` satisfies
`singletonRatio f a ≤ 2 ^ (2 ^ |N| - 1)`. -/
theorem singletonRatio_le_two_pow_sub_one_of_isReduced
    {N : Type*} [Fintype N] [DecidableEq N] {f : Finset N → ℝ} {a : N}
    (hf : IsReduced f a) (ha : 0 < f {a}) :
    singletonRatio f a ≤ (2 : ℝ) ^ (2 ^ Fintype.card N - 1) := by
  obtain ⟨s, hs_gen, hs_hull⟩ := exists_finset_extremalRayGen_polymatroidCone N
  obtain ⟨e, hes, hea, hle⟩ := exists_extremalRayGen_singletonRatio_ge hs_gen hs_hull hf ha
  exact hle.trans (singletonRatio_le_two_pow_sub_one_of_isExtremalRayGen (hs_gen e hes) hea)

/-- Every `a`-reduced polymatroid `f` with `0 < f {a}` satisfies
`singletonRatio f a < 2 ^ (2 ^ |N|)`. -/
theorem singletonRatio_lt_two_pow_of_isReduced
    {N : Type*} [Fintype N] [DecidableEq N] {f : Finset N → ℝ} {a : N}
    (hf : IsReduced f a) (ha : 0 < f {a}) :
    singletonRatio f a < (2 : ℝ) ^ (2 ^ Fintype.card N) := by
  obtain ⟨s, hs_gen, hs_hull⟩ := exists_finset_extremalRayGen_polymatroidCone N
  obtain ⟨e, hes, hea, hle⟩ := exists_extremalRayGen_singletonRatio_ge hs_gen hs_hull hf ha
  exact hle.trans_lt (singletonRatio_lt_two_pow_of_isExtremalRayGen (hs_gen e hes) hea)

end ExtremalBound

/-! ### 2. Maximum attainment and upper bound for `lambdaRatio` -/

section LambdaUpperBound

/-- On a ground set of size `n ≥ 1`, `lambdaRatio n` is actually a maximum and is attained by an
extremal ray generator `e` of `polymatroidCone (Fin n)` with `0 < e {a}`. -/
theorem lambdaRatio_eq_max_extremalRayGen {n : ℕ} (hn : 1 ≤ n) :
    ∃ (e : Finset (Fin n) → ℝ) (a : Fin n),
      (polymatroidCone (Fin n)).IsExtremalRayGen e ∧ 0 < e {a} ∧
        lambdaRatio n = singletonRatio e a := by
  let a : Fin n := ⟨0, hn⟩
  obtain ⟨s, hs_gen, hs_hull⟩ := exists_finset_extremalRayGen_polymatroidCone (Fin n)
  let s_pos : Finset (Finset (Fin n) → ℝ) := s.filter (fun e ↦ 0 < e {a})
  have hs_pos_ne : s_pos.Nonempty := by
    obtain ⟨e, hes, hea, _⟩ := exists_extremalRayGen_singletonRatio_ge hs_gen hs_hull
      (isReduced_singletonIndicator a) (by simp)
    exact ⟨e, Finset.mem_filter.mpr ⟨hes, hea⟩⟩
  obtain ⟨e₀, he₀_mem, he₀_max⟩ :=
    Finset.exists_max_image s_pos (fun e ↦ singletonRatio e a) hs_pos_ne
  have he₀_gen : (polymatroidCone (Fin n)).IsExtremalRayGen e₀ :=
    hs_gen e₀ (Finset.mem_filter.mp he₀_mem).1
  have he₀_pos : 0 < e₀ {a} := (Finset.mem_filter.mp he₀_mem).2
  have he₀_red : IsReduced e₀ a := isReduced_of_isExtremalRayGen he₀_gen he₀_pos
  refine ⟨e₀, a, he₀_gen, he₀_pos, le_antisymm ?_ ?_⟩
  · rw [lambdaRatio_eq_sSup_of_card_eq (Fintype.card_fin n) a]
    refine csSup_le ⟨singletonRatio e₀ a, mem_lambdaRatioSet_iff.mpr ⟨e₀, he₀_red, he₀_pos, rfl⟩⟩
      ?_
    rintro r hr
    obtain ⟨f, hf, ha, rfl⟩ := mem_lambdaRatioSet_iff.mp hr
    obtain ⟨e, hes, hea, hle⟩ := exists_extremalRayGen_singletonRatio_ge hs_gen hs_hull hf ha
    exact hle.trans (he₀_max e (Finset.mem_filter.mpr ⟨hes, hea⟩))
  · exact singletonRatio_le_lambdaRatio (Fintype.card_fin n) he₀_red he₀_pos

/-- On a ground set of size `n ≥ 1`, `lambdaRatio n` is attained as a maximum by an `a`-reduced
polymatroid rank function. -/
theorem lambdaRatio_eq_max_extremal {n : ℕ} (hn : 1 ≤ n) :
    ∃ (f : Finset (Fin n) → ℝ) (a : Fin n),
      IsReduced f a ∧ 0 < f {a} ∧ lambdaRatio n = singletonRatio f a := by
  obtain ⟨e, a, he_gen, he_pos, h_eq⟩ := lambdaRatio_eq_max_extremalRayGen hn
  exact ⟨e, a, isReduced_of_isExtremalRayGen he_gen he_pos, he_pos, h_eq⟩

/-- On the empty ground set, `lambdaRatio 0 = 0`. -/
theorem lambdaRatio_zero : lambdaRatio 0 = 0 := by
  rw [lambdaRatio_def]
  have h_empty : { r : ℝ | ∃ (f : Finset (Fin 0) → ℝ) (a : Fin 0),
      IsReduced f a ∧ 0 < f {a} ∧ r = singletonRatio f a } = ∅ := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, a, _⟩
    exact Fin.elim0 a
  rw [h_empty, Real.sSup_empty]

/-- For every `n ≥ 1`, `lambdaRatio n ≤ 2 ^ (2 ^ n - 1)`. -/
theorem lambdaRatio_le_two_pow_sub_one {n : ℕ} (hn : 1 ≤ n) :
    lambdaRatio n ≤ (2 : ℝ) ^ (2 ^ n - 1) := by
  obtain ⟨e, a, he_gen, he_pos, h_eq⟩ := lambdaRatio_eq_max_extremalRayGen hn
  rw [h_eq]
  simpa only [Fintype.card_fin] using
    singletonRatio_le_two_pow_sub_one_of_isExtremalRayGen he_gen he_pos

/-- For every `n : ℕ`, `lambdaRatio n < 2 ^ (2 ^ n)`. -/
theorem lambdaRatio_lt_two_pow_two_pow (n : ℕ) :
    lambdaRatio n < (2 : ℝ) ^ (2 ^ n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [lambdaRatio_zero]
    norm_num
  · obtain ⟨e, a, he_gen, he_pos, h_eq⟩ := lambdaRatio_eq_max_extremalRayGen hn
    rw [h_eq]
    simpa only [Fintype.card_fin] using
      singletonRatio_lt_two_pow_of_isExtremalRayGen he_gen he_pos

end LambdaUpperBound

end Papers.arxiv_2604_23634

end
