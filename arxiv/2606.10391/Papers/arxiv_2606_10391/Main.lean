module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Zhu, "On a Conjecture of D. B.
   Shapiro", arXiv:2606.10391, https://arxiv.org/abs/2606.10391. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_10391/README.md.
-/

public import Papers.arxiv_2606_10391.YiuUniqueness

/-!
# Proof of Shapiro's Conjecture and Submatrix Obstructions

This module formalizes Section 4 (Theorem 1 and Corollary 1) and Section 5 (submatrix restriction
and `[12, 12, 26]_ℤ` extension theorems) of Jun Zhu's *On a Conjecture of D. B. Shapiro*
(`arXiv:2606.10391`):

- **Theorem 1** (`not_isRestriction_of_isIntComposition_ten_sixteen`): the normed bilinear map of
  any `[10, 10, 16]_ℤ` composition formula is not a restriction of any normed bilinear map of size
  `[h, m, m]_ℝ`.
- **Corollary 1 / Shapiro's Conjecture** (`not_isRestriction_hurwitzRadonFormula` and
  `not_isRestriction_hurwitzRadonIntFormula`): no `[10, 10, 16]_ℤ` composition formula is a
  restriction of any `[ρ(m), m, m]_ℝ` or `[ρ(m), m, m]_ℤ` Hurwitz–Radon formula.
- **Section 5 submatrix theorems**:
  - `IsRestriction.trans`: transitivity of subspace restriction `IsRestriction`.
  - `isRestriction_intBilinOfFinMatrix_submatrix`: the normed bilinear map of any injective
    submatrix of a consistently signed intercalate matrix is a restriction of the ambient formula.
  - `not_exists_ten_sixteen_submatrix_of_isIntComposition_square` and
    `not_exists_ten_sixteen_submatrix_of_hurwitzRadon`: no consistently signed intercalate matrix of
    an `[h, m, m]_ℤ` (in particular Hurwitz–Radon) formula has a `10 × 10` submatrix with `≤ 16`
    colors.
  - `smithYiuTwelveTwentySixMatrix`, `smithYiuTwelveTwentySixSign`,
    `isIntComposition_smithYiuTwelveTwentySix`, `not_isRestriction_smithYiuTwelveTwentySix`:
    an explicit `[12, 12, 26]_ℤ` composition formula extending Yiu's `[10, 10, 16]_ℤ` matrix that
    cannot be a restriction of any `[h, m, m]_ℝ` or Hurwitz–Radon formula.
- **Joint non-vacuity witnesses**: `exists_hurwitzRadonFormula_four` (`[ρ(4), 4, 4]_ℤ` / `ℝ`) and
  `exists_hurwitzRadonFormula_thirtyTwo` (`[ρ(32), 32, 32]_ℤ` / `ℝ` with `ρ(32) = 10 ≥ 10` and
  `32 ≥ 16`, jointly inhabiting Corollary 1 and `not_exists_ten_sixteen_submatrix_of_hurwitzRadon`).

## Main declarations

- `Papers.arxiv_2606_10391.yiuBilin_not_isRestriction_of_square`: `yiuBilin` is not a restriction
  of any `[h, m, m]_ℝ` normed bilinear map.
- `Papers.arxiv_2606_10391.not_isRestriction_of_isIntComposition_ten_sixteen`: **Theorem 1**.
- `Papers.arxiv_2606_10391.IsHurwitzRadonFormula`,
  `Papers.arxiv_2606_10391.IsHurwitzRadonIntFormula`: `[ρ(m), m, m]_ℝ` and `[ρ(m), m, m]_ℤ`
  Hurwitz–Radon formulas.
- `Papers.arxiv_2606_10391.not_isRestriction_hurwitzRadonFormula`,
  `Papers.arxiv_2606_10391.not_isRestriction_hurwitzRadonIntFormula`: **Corollary 1** (Shapiro's
  Conjecture).
- `Papers.arxiv_2606_10391.IsRestriction.trans`,
  `Papers.arxiv_2606_10391.isRestriction_intBilinOfFinMatrix_submatrix`,
  `Papers.arxiv_2606_10391.not_exists_ten_sixteen_submatrix_of_hurwitzRadon`,
  `Papers.arxiv_2606_10391.not_isRestriction_smithYiuTwelveTwentySix`: Section 5 submatrix and
  `[12, 12, 26]_ℤ` extension theorems.

## Source correspondence

- `On_a_Conjecture_of_Shapiro.tex`:
  - Section 2, line 124: `IsHurwitzRadonFormula`, `IsHurwitzRadonIntFormula`.
  - Section 4, lines 257–328 (Theorem 1): `yiuBilin_not_isRestriction_of_square`,
    `not_isRestriction_of_isIntComposition_ten_sixteen`.
  - Section 4, lines 331–335 (Corollary 1): `not_isRestriction_hurwitzRadonFormula`,
    `not_isRestriction_hurwitzRadonIntFormula`.
  - Section 5, lines 344–352: `isRestriction_intBilinOfFinMatrix_submatrix`,
    `not_exists_ten_sixteen_submatrix_of_isIntComposition_square`,
    `not_exists_ten_sixteen_submatrix_of_hurwitzRadon`,
    `smithYiuTwelveTwentySixMatrix`, `not_isRestriction_smithYiuTwelveTwentySix`.

## Formalization Notes

See `README.md#formalization-notes` (and `Papers/arxiv_2606_10391/Errata.lean`) for the
intermediate sign flips in lines 313–320 (`z₉, …, z₁₆`, printed as if computed from `+c x₁₀ y₁₁`
rather than `-c x₁₀ y₁₁`); the contradiction `c = 0` follows directly from the opposite signs
`-c x₈ y₁₁` vs `+c x₈ y₁₁` in `z₁₄` (or similarly in `z₁₃`, `z₁₅`, or `z₁₆`) deduced from `z₃` and
`z₄`.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2606_10391

/-! ### Theorem 1: No `[10, 10, 16]_ℤ` formula restricts an `[h, m, m]_ℝ` formula -/

section Theorem1

/-- Helper deducing the unique coordinate and coefficient sign in an `[h, m, m]_ℝ` extension `F`
of `yiuBilin` whenever a prefix term `x_{i₀} y_{j₀}` (`i₀, j₀ < 10`) and a new-column term
`x_{i₁} y_{j_ext}` (`i₁ < 10`, `10 ≤ j_ext`) appear together in `z_{k₀}`. -/
private lemma propagate_yiu_col {h m : ℕ}
    {hr : 10 ≤ h} {hs : 10 ≤ m} {hn : 16 ≤ m}
    {F : EuclideanSpace ℝ (Fin h) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin m)}
    (hF : IsNormedBilinearMap F)
    (hres : ∀ x y, F (padZeros hr x) (padZeros hs y) = padZeros hn (yiuBilin x y))
    (i₀ i₁ j₀ : Fin 10) (k₀ k₁ : Fin 16) (j_ext : Fin m)
    (hj_ext : 10 ≤ j_ext.val)
    (hk₀ : Matrix.yiuIntercalateMatrix i₀ j₀ = k₀)
    (hk₁ : Matrix.yiuIntercalateMatrix i₁ j₀ = k₁)
    {c : ℝ} (hc_ne : c ≠ 0)
    (h_appear_ext : bilinCoeff F (Fin.castLE hr i₁) j_ext (Fin.castLE hn k₀) = c) :
    bilinCoeff F (Fin.castLE hr i₀) j_ext (Fin.castLE hn k₁) =
      -((Matrix.yiuIntercalateSign i₀ j₀ : ℝ) * (Matrix.yiuIntercalateSign i₁ j₀ : ℝ)) * c := by
  let i := Fin.castLE hr i₀
  let i' := Fin.castLE hr i₁
  let j := Fin.castLE hs j₀
  let k := Fin.castLE hn k₀
  let k_target := Fin.castLE hn k₁
  have hi : i.val < 10 := i₀.isLt
  have hi' : i'.val < 10 := i₁.isLt
  have hj : j.val < 10 := j₀.isLt
  have hcoeff_ij : bilinCoeff F i j k = (Matrix.yiuIntercalateSign i₀ j₀ : ℝ) := by
    rw [bilinCoeff_of_restricts_prefix_int hres i hi j hj k]
    simp only [k, Fin.val_castLE, k₀.isLt, ↓reduceDIte]
    have hb : (yiuIntBilin (Pi.single i₀ 1) (Pi.single j₀ 1) k₀ : ℝ) =
        bilinCoeff yiuBilin i₀ j₀ k₀ := by
      rw [bilinCoeff_def, yiuBilin_apply, realOfIntBilin_stdBasis]
    change (yiuIntBilin (Pi.single i₀ 1) (Pi.single j₀ 1) k₀ : ℝ) = _
    rw [hb, bilinCoeff_yiuBilin]
    simp [hk₀]
  have hcoeff_i'j : bilinCoeff F i' j k_target = (Matrix.yiuIntercalateSign i₁ j₀ : ℝ) := by
    rw [bilinCoeff_of_restricts_prefix_int hres i' hi' j hj k_target]
    simp only [k_target, Fin.val_castLE, k₁.isLt, ↓reduceDIte]
    have hb : (yiuIntBilin (Pi.single i₁ 1) (Pi.single j₀ 1) k₁ : ℝ) =
        bilinCoeff yiuBilin i₁ j₀ k₁ := by
      rw [bilinCoeff_def, yiuBilin_apply, realOfIntBilin_stdBasis]
    change (yiuIntBilin (Pi.single i₁ 1) (Pi.single j₀ 1) k₁ : ℝ) = _
    rw [hb, bilinCoeff_yiuBilin]
    simp [hk₁]
  have hs0_pm := Matrix.isConsistentlySigned_yiuIntercalateMatrix.pm_one i₀ j₀
  have hs1_pm := Matrix.isConsistentlySigned_yiuIntercalateMatrix.pm_one i₁ j₀
  have h1 : Appears F i j k := by
    rw [appears_iff, hcoeff_ij]
    rcases hs0_pm with h | h <;> simp [h]
  have h2 : Appears F i' j_ext k := by
    rw [appears_iff, h_appear_ext]
    exact hc_ne
  have hneq : (i, j) ≠ (i', j_ext) := by
    intro heq
    have hjeq : j.val = j_ext.val := congrArg (fun p ↦ p.2.val) heq
    omega
  obtain ⟨⟨k', ⟨hk'_ij', hk'_i'j⟩, _⟩, hprod_all⟩ :=
    lemma2_two isIntComposition_yiuIntBilin hF hres hi hj hneq (Or.inl hi') h1 h2
  have hprod := hprod_all k' hk'_ij' hk'_i'j
  have hap_target : Appears F i' j k_target := by
    rw [appears_iff, hcoeff_i'j]
    rcases hs1_pm with h | h <;> simp [h]
  have hk'_eq : k' = k_target :=
    lemma2_one_unique isIntComposition_yiuIntBilin hres hi' hj hk'_i'j hap_target
  subst hk'_eq
  rw [hcoeff_ij, h_appear_ext, hcoeff_i'j] at hprod
  have hs1_sq : (Matrix.yiuIntercalateSign i₁ j₀ : ℝ) ^ 2 = 1 := by
    rcases hs1_pm with h | h <;> rw [h] <;> norm_num
  calc
    bilinCoeff F i j_ext k_target
        = (Matrix.yiuIntercalateSign i₁ j₀ : ℝ) ^ 2 * bilinCoeff F i j_ext k_target := by
          rw [hs1_sq, one_mul]
    _ = (Matrix.yiuIntercalateSign i₁ j₀ : ℝ) *
          (bilinCoeff F i j_ext k_target * (Matrix.yiuIntercalateSign i₁ j₀ : ℝ)) := by ring
    _ = (Matrix.yiuIntercalateSign i₁ j₀ : ℝ) *
          (-((Matrix.yiuIntercalateSign i₀ j₀ : ℝ) * c)) := by
          congr 1
          linarith
    _ = -((Matrix.yiuIntercalateSign i₀ j₀ : ℝ) *
          (Matrix.yiuIntercalateSign i₁ j₀ : ℝ)) * c := by ring

private lemma yiuRow8_ne_two : ∀ j₀ : Fin 10, Matrix.yiuIntercalateMatrix 8 j₀ ≠ 2 := by
  decide

/-- Yiu's `[10, 10, 16]_ℝ` bilinear map `yiuBilin` is not a restriction of any normed bilinear map
`F : ℝ^h × ℝ^m → ℝ^m` of size `[h, m, m]_ℝ`. -/
theorem yiuBilin_not_isRestriction_of_square {h m : ℕ}
    {F : EuclideanSpace ℝ (Fin h) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin m)}
    (hF : IsNormedBilinearMap F) :
    ¬ IsRestriction yiuBilin F := by
  intro hres0
  obtain ⟨hr, hs, hn, F', hFF', hres⟩ := exists_formulaEquiv_restricts_prefix hres0
  have hF' : IsNormedBilinearMap F' := (hFF'.isNormedBilinearMap_iff).mp hF
  -- By Lemma 2(3), z_3 (0-indexed: k = 2) contains a term x_9 y_{j_ext} (0-indexed: i = 8):
  let k₃ : Fin m := Fin.castLE hn (2 : Fin 16)
  let i₉ : Fin h := Fin.castLE hr (8 : Fin 10)
  obtain ⟨j_ext, hj_appear⟩ := lemma2_three hF' k₃ i₉
  -- For j < 10, x_9 y_j does not appear in z_3, so j_ext ≥ 10:
  have hj_ge : 10 ≤ j_ext.val := by
    by_contra hj_lt
    have hj10 : j_ext.val < 10 := Nat.lt_of_not_ge hj_lt
    have hcoeff := bilinCoeff_of_restricts_prefix_int hres i₉ (by simp [i₉]) j_ext hj10 k₃
    simp only [k₃, Fin.val_castLE, show (2 : Fin 16).val < 16 by decide, ↓reduceDIte] at hcoeff
    let j₀ : Fin 10 := ⟨j_ext.val, hj10⟩
    have hb : ((yiuIntBilin (Pi.single 8 1) (Pi.single j₀ 1) 2 : ℤ) : ℝ) =
        bilinCoeff yiuBilin 8 j₀ 2 := by
      rw [bilinCoeff_def, yiuBilin_apply, realOfIntBilin_stdBasis]
    have hzero : bilinCoeff yiuBilin 8 j₀ 2 = 0 := by
      rw [bilinCoeff_yiuBilin]
      simp [yiuRow8_ne_two j₀]
    have hj0 : bilinCoeff F' i₉ j_ext k₃ = 0 := by
      rw [hcoeff]
      simpa [i₉, j₀] using hb.trans hzero
    exact hj_appear hj0
  set c : ℝ := bilinCoeff F' i₉ j_ext k₃
  have hc_ne : c ≠ 0 := hj_appear
  -- First table (paper lines 281–290): from `+c x_9 y_{j_ext}` in `z_3` (`k = 2`),
  -- deduce `+c x_1 y_{j_ext}` in `z_{11}` (`k = 10`, via `j₀ = 2`) and
  -- `-c x_8 y_{j_ext}` in `z_{14}` (`k = 13`, via `j₀ = 5`):
  have hz11_pos : bilinCoeff F' (Fin.castLE hr 0) j_ext (Fin.castLE hn 10) = c := by
    have h := propagate_yiu_col hF' hres 0 8 2 2 10 j_ext hj_ge (by decide) (by decide) hc_ne rfl
    have hs0 : Matrix.yiuIntercalateSign 0 2 = 1 := by decide
    have hs1 : Matrix.yiuIntercalateSign 8 2 = -1 := by decide
    rw [hs0, hs1] at h
    push_cast at h
    linarith
  have hz14_neg : bilinCoeff F' (Fin.castLE hr 7) j_ext (Fin.castLE hn 13) = -c := by
    have h := propagate_yiu_col hF' hres 7 8 5 2 13 j_ext hj_ge (by decide) (by decide) hc_ne rfl
    have hs0 : Matrix.yiuIntercalateSign 7 5 = -1 := by decide
    have hs1 : Matrix.yiuIntercalateSign 8 5 = -1 := by decide
    rw [hs0, hs1] at h
    push_cast at h
    linarith
  -- Second table (paper line 301): from `+c x_1 y_{j_ext}` in `z_{11}` (`k = 10`),
  -- deduce `-c x_{10} y_{j_ext}` in `z_4` (`k = 3`, via `j₀ = 3`):
  have hz4_neg : bilinCoeff F' (Fin.castLE hr 9) j_ext (Fin.castLE hn 3) = -c := by
    have h := propagate_yiu_col hF' hres 9 0 3 10 3 j_ext hj_ge (by decide) (by decide) hc_ne
      hz11_pos
    have hs0 : Matrix.yiuIntercalateSign 9 3 = 1 := by decide
    have hs1 : Matrix.yiuIntercalateSign 0 3 = 1 := by decide
    rw [hs0, hs1] at h
    push_cast at h
    linarith
  -- Third table: from `-c x_{10} y_{j_ext}` in `z_4` (`k = 3`), pairing with `-x_8 y_5`
  -- (`i₀ = 7, j₀ = 4` in `z_4`) and `-x_{10} y_5` (`i₁ = 9, j₀ = 4` in `z_{14}`, `k = 13`)
  -- forces `+c x_8 y_{j_ext}` in `z_{14}` (`k = 13`):
  have hz14_pos : bilinCoeff F' (Fin.castLE hr 7) j_ext (Fin.castLE hn 13) = c := by
    have h := propagate_yiu_col hF' hres 7 9 4 3 13 j_ext hj_ge (by decide) (by decide)
      (neg_ne_zero.mpr hc_ne) hz4_neg
    have hs0 : Matrix.yiuIntercalateSign 7 4 = -1 := by decide
    have hs1 : Matrix.yiuIntercalateSign 9 4 = -1 := by decide
    rw [hs0, hs1] at h
    push_cast at h
    linarith
  -- Opposite signs `-c = c` in `z_{14}` force `c = 0`, contradicting `c ≠ 0`:
  have hc0 : c = 0 := by linarith
  exact hc_ne hc0

/-- **Theorem 1** (`arXiv:2606.10391`, Section 4): the normed bilinear map of any `[10, 10, 16]_ℤ`
composition formula is not a restriction of any normed bilinear map of size `[h, m, m]_ℝ`. -/
theorem not_isRestriction_of_isIntComposition_ten_sixteen {h m : ℕ}
    {B : (Fin 10 → ℤ) →ₗ[ℤ] (Fin 10 → ℤ) →ₗ[ℤ] (Fin 16 → ℤ)}
    (hB : IsIntComposition B)
    {F : EuclideanSpace ℝ (Fin h) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin m)}
    (hF : IsNormedBilinearMap F) :
    ¬ IsRestriction (realOfIntBilin B) F := by
  intro hres
  have hequiv : FormulaEquiv yiuBilin (realOfIntBilin B) :=
    (formulaEquiv_yiuBilin_of_isIntComposition hB).symm
  exact yiuBilin_not_isRestriction_of_square hF (hres.formulaEquiv_left hequiv)

end Theorem1

/-! ### Corollary 1: Shapiro's Conjecture for Hurwitz–Radon formulas -/

section Corollary1

/-- A bilinear map `F : ℝ^{ρ(m)} × ℝ^m → ℝ^m` is a *Hurwitz–Radon formula* (`[ρ(m), m, m]_ℝ`,
Section 2, line 124) if it is a normed bilinear map with first dimension `TauCeti.radonHurwitz m`.
-/
def IsHurwitzRadonFormula {m : ℕ}
    (F : EuclideanSpace ℝ (Fin (TauCeti.radonHurwitz m)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) : Prop :=
  IsNormedBilinearMap F

/-- Definitional unfolding of `IsHurwitzRadonFormula`. -/
theorem isHurwitzRadonFormula_def {m : ℕ}
    (F : EuclideanSpace ℝ (Fin (TauCeti.radonHurwitz m)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) :
    IsHurwitzRadonFormula F = IsNormedBilinearMap F := rfl

/-- An integer bilinear map `B : ℤ^{ρ(m)} × ℤ^m → ℤ^m` is an *integer Hurwitz–Radon formula*
(`[ρ(m), m, m]_ℤ`, Section 4, line 331) if it is an integer composition formula. -/
def IsHurwitzRadonIntFormula {m : ℕ}
    (B : (Fin (TauCeti.radonHurwitz m) → ℤ) →ₗ[ℤ] (Fin m → ℤ) →ₗ[ℤ] (Fin m → ℤ)) : Prop :=
  IsIntComposition B

/-- Definitional unfolding of `IsHurwitzRadonIntFormula`. -/
theorem isHurwitzRadonIntFormula_def {m : ℕ}
    (B : (Fin (TauCeti.radonHurwitz m) → ℤ) →ₗ[ℤ] (Fin m → ℤ) →ₗ[ℤ] (Fin m → ℤ)) :
    IsHurwitzRadonIntFormula B = IsIntComposition B := rfl

/-- **Corollary 1 / Shapiro's Conjecture** (`arXiv:2606.10391`, Section 4, lines 333–335):
no `[10, 10, 16]_ℤ` composition formula is a restriction of any `[ρ(m), m, m]_ℝ` Hurwitz–Radon
formula. -/
theorem not_isRestriction_hurwitzRadonFormula {m : ℕ}
    {B : (Fin 10 → ℤ) →ₗ[ℤ] (Fin 10 → ℤ) →ₗ[ℤ] (Fin 16 → ℤ)}
    (hB : IsIntComposition B)
    {F : EuclideanSpace ℝ (Fin (TauCeti.radonHurwitz m)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)}
    (hF : IsHurwitzRadonFormula F) :
    ¬ IsRestriction (realOfIntBilin B) F :=
  not_isRestriction_of_isIntComposition_ten_sixteen hB hF

/-- Integer version of **Corollary 1**: no `[10, 10, 16]_ℤ` composition formula is a restriction
of the real bilinear map of any `[ρ(m), m, m]_ℤ` Hurwitz–Radon formula. -/
theorem not_isRestriction_hurwitzRadonIntFormula {m : ℕ}
    {B : (Fin 10 → ℤ) →ₗ[ℤ] (Fin 10 → ℤ) →ₗ[ℤ] (Fin 16 → ℤ)}
    (hB : IsIntComposition B)
    {H : (Fin (TauCeti.radonHurwitz m) → ℤ) →ₗ[ℤ] (Fin m → ℤ) →ₗ[ℤ] (Fin m → ℤ)}
    (hH : IsHurwitzRadonIntFormula H) :
    ¬ IsRestriction (realOfIntBilin B) (realOfIntBilin H) :=
  not_isRestriction_of_isIntComposition_ten_sixteen hB hH

/-- Concrete non-vacuity witness for `IsHurwitzRadonIntFormula` and `IsHurwitzRadonFormula` at
`m = 4` (`ρ(4) = 4`), constructed from `Matrix.quaternionIntercalateMatrix`. -/
theorem exists_hurwitzRadonFormula_four :
    ∃ (H : (Fin (TauCeti.radonHurwitz 4) → ℤ) →ₗ[ℤ] (Fin 4 → ℤ) →ₗ[ℤ] (Fin 4 → ℤ)),
      IsHurwitzRadonIntFormula H ∧ IsHurwitzRadonFormula (realOfIntBilin H) := by
  have h4 : TauCeti.radonHurwitz 4 = 4 := TauCeti.radonHurwitz_four
  let e : Fin (TauCeti.radonHurwitz 4) ≃ Fin 4 := finCongr h4
  let M : Matrix (Fin (TauCeti.radonHurwitz 4)) (Fin 4) (Fin 4) :=
    Matrix.quaternionIntercalateMatrix.submatrix e id
  let ε : Fin (TauCeti.radonHurwitz 4) → Fin 4 → ℤ :=
    fun i j ↦ Matrix.quaternionIntercalateSign (e i) j
  have hI : M.IsIntercalate :=
    Matrix.isIntercalate_quaternionIntercalateMatrix.submatrix e.injective Function.injective_id
  have hε : M.IsConsistentlySigned ε :=
    Matrix.isConsistentlySigned_quaternionIntercalateMatrix.submatrix
      e.injective Function.injective_id
  have hcomp : IsIntComposition (intBilinOfFinMatrix M ε) :=
    isIntComposition_intBilinOfFinMatrix M ε hI hε
  exact ⟨intBilinOfFinMatrix M ε, hcomp, hcomp⟩

private def hrTenThirtyTwoPerm (i : Fin 10) (j : Fin 32) : Fin 32 :=
  let v := j.val
  let res :=
    match i.val with
    | 0 => v
    | 1 => v ^^^ 8
    | 2 => v ^^^ 24
    | 3 => v ^^^ 1
    | 4 => v ^^^ 2
    | 5 => v ^^^ 3
    | 6 => v ^^^ 4
    | 7 => v ^^^ 5
    | 8 => v ^^^ 6
    | _ => v ^^^ 7
  ⟨res, by fin_cases i <;> fin_cases j <;> decide⟩

private def hrTenThirtyTwoSign (i : Fin 10) (j : Fin 32) : ℤ :=
  let v := j.val
  let b4 := (v / 16) % 2
  let b3 := (v / 8) % 2
  let oct : Fin 8 := ⟨v % 8, Nat.mod_lt _ (by decide)⟩
  let s4 : ℤ := if b4 = 0 then 1 else -1
  let s3 : ℤ := if b3 = 0 then 1 else -1
  let ySign (r : Fin 10) : ℤ :=
    Matrix.yiuIntercalateSign r (Fin.castLE (by decide : 8 ≤ 10) oct)
  match i.val with
  | 0 => 1
  | 1 => s3
  | 2 => s4
  | 3 => s3 * ySign 1
  | 4 => s3 * ySign 2
  | 5 => s3 * ySign 3
  | 6 => s3 * ySign 4
  | 7 => s3 * ySign 5
  | 8 => s3 * ySign 6
  | _ => s3 * ySign 7

private def hrTenThirtyTwoMatrix : Matrix (Fin 10) (Fin 32) (Fin 32) :=
  Matrix.of hrTenThirtyTwoPerm

private def hrTenThirtyTwoIntercalateCheck : Bool :=
  ((List.finRange 10).all fun i ↦
    (List.finRange 32).all fun j₁ ↦
      (List.finRange 32).all fun j₂ ↦
        j₁ == j₂ || hrTenThirtyTwoPerm i j₁ != hrTenThirtyTwoPerm i j₂) &&
  ((List.finRange 32).all fun j ↦
    (List.finRange 10).all fun i₁ ↦
      (List.finRange 10).all fun i₂ ↦
        i₁ == i₂ || hrTenThirtyTwoPerm i₁ j != hrTenThirtyTwoPerm i₂ j) &&
  ((List.finRange 10).all fun i ↦
    (List.finRange 10).all fun i' ↦
      i.val ≥ i'.val ||
      ((List.finRange 32).all fun j ↦
        (List.finRange 32).all fun j' ↦
          j.val ≥ j'.val ||
          ((hrTenThirtyTwoPerm i j != hrTenThirtyTwoPerm i' j' ||
              (hrTenThirtyTwoPerm i j' == hrTenThirtyTwoPerm i' j &&
                hrTenThirtyTwoSign i j * hrTenThirtyTwoSign i j' *
                  hrTenThirtyTwoSign i' j * hrTenThirtyTwoSign i' j' == -1)) &&
           (hrTenThirtyTwoPerm i j' != hrTenThirtyTwoPerm i' j ||
              (hrTenThirtyTwoPerm i j == hrTenThirtyTwoPerm i' j' &&
                hrTenThirtyTwoSign i j * hrTenThirtyTwoSign i j' *
                  hrTenThirtyTwoSign i' j * hrTenThirtyTwoSign i' j' == -1))))) &&
  ((List.finRange 10).all fun i ↦
    (List.finRange 32).all fun j ↦
      hrTenThirtyTwoSign i j == 1 || hrTenThirtyTwoSign i j == -1)

private theorem hrTenThirtyTwoIntercalateCheck_true :
    hrTenThirtyTwoIntercalateCheck = true := by decide

private lemma isIntercalate_and_signed_hrTenThirtyTwo :
    hrTenThirtyTwoMatrix.IsIntercalate ∧
      hrTenThirtyTwoMatrix.IsConsistentlySigned hrTenThirtyTwoSign := by
  have hc := hrTenThirtyTwoIntercalateCheck_true
  simp only [hrTenThirtyTwoIntercalateCheck, Bool.and_eq_true, List.all_eq_true,
    List.mem_finRange, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq,
    forall_true_left] at hc
  rcases hc with ⟨⟨⟨hrow, hcol⟩, hrect⟩, hpm⟩
  have hI : hrTenThirtyTwoMatrix.IsIntercalate := by
    refine ⟨fun i j₁ j₂ h ↦ ?_, fun j i₁ i₂ h ↦ ?_, fun i j i' j' h ↦ ?_⟩
    · by_contra hne; exact (hrow i j₁ j₂).resolve_left hne h
    · by_contra hne; exact (hcol j i₁ i₂).resolve_left hne h
    · by_cases hii' : i = i'
      · subst hii'; exact h.symm
      · by_cases hjj' : j = j'
        · subst hjj'; exact h
        · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hii') with hi1 | hi2 <;>
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjj') with hj1 | hj2
          · exact ((((hrect i i').resolve_left (not_le_of_gt hi1) j j').resolve_left
              (not_le_of_gt hj1)).1.resolve_left (not_not.mpr h)).1
          · exact ((((hrect i i').resolve_left (not_le_of_gt hi1) j' j).resolve_left
              (not_le_of_gt hj2)).2.resolve_left (not_not.mpr h)).1
          · exact ((((hrect i' i).resolve_left (not_le_of_gt hi2) j j').resolve_left
              (not_le_of_gt hj1)).2.resolve_left (not_not.mpr h.symm)).1.symm
          · exact ((((hrect i' i).resolve_left (not_le_of_gt hi2) j' j).resolve_left
              (not_le_of_gt hj2)).1.resolve_left (not_not.mpr h.symm)).1.symm
  refine ⟨hI, hpm, fun i j i' j' hii' hjj' h ↦ ?_⟩
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hii') with hi1 | hi2 <;>
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjj') with hj1 | hj2
  · exact ((((hrect i i').resolve_left (not_le_of_gt hi1) j j').resolve_left
      (not_le_of_gt hj1)).1.resolve_left (not_not.mpr h)).2
  · have hp := ((((hrect i i').resolve_left (not_le_of_gt hi1) j' j).resolve_left
      (not_le_of_gt hj2)).2.resolve_left (not_not.mpr h)).2
    rw [← hp]; ring
  · have hp := ((((hrect i' i).resolve_left (not_le_of_gt hi2) j j').resolve_left
      (not_le_of_gt hj1)).2.resolve_left (not_not.mpr h.symm)).2
    rw [← hp]; ring
  · have hp := ((((hrect i' i).resolve_left (not_le_of_gt hi2) j' j).resolve_left
      (not_le_of_gt hj2)).1.resolve_left (not_not.mpr h.symm)).2
    rw [← hp]; ring

/-- Joint non-vacuity witness at `m = 32` (`TauCeti.radonHurwitz 32 = 10 ≥ 10`, `32 ≥ 16`):
constructs an explicit `[ρ(32), 32, 32]_ℤ` (`= [10, 32, 32]_ℤ`) Hurwitz–Radon consistently signed
intercalate matrix `(M, ε)`, its integer and real Hurwitz–Radon bilinear maps, and injective row
and column embeddings `e₁ : Fin 10 → Fin (TauCeti.radonHurwitz 32)` and `e₂ : Fin 10 → Fin 32`,
witnessing that Corollary 1 and `not_exists_ten_sixteen_submatrix_of_hurwitzRadon` are jointly
inhabited in the non-trivial dimension regime `10 ≤ ρ(m)` and `16 ≤ m`. -/
theorem exists_hurwitzRadonFormula_thirtyTwo :
    TauCeti.radonHurwitz 32 = 10 ∧
      ∃ (M : Matrix (Fin (TauCeti.radonHurwitz 32)) (Fin 32) (Fin 32))
        (ε : Fin (TauCeti.radonHurwitz 32) → Fin 32 → ℤ)
        (e₁ : Fin 10 → Fin (TauCeti.radonHurwitz 32))
        (e₂ : Fin 10 → Fin 32),
        M.IsIntercalate ∧ M.IsConsistentlySigned ε ∧
          Function.Injective e₁ ∧ Function.Injective e₂ ∧
          IsHurwitzRadonIntFormula (intBilinOfFinMatrix M ε) ∧
          IsHurwitzRadonFormula (realOfIntBilin (intBilinOfFinMatrix M ε)) := by
  have h32 : TauCeti.radonHurwitz 32 = 10 := by
    have h := radonHurwitz_of_two_pow_mul_odd (a := 1) (b := 1) (n₀ := 1) (by decide) odd_one
    norm_num at h
    exact h
  refine ⟨h32, ?_⟩
  let e : Fin (TauCeti.radonHurwitz 32) ≃ Fin 10 := finCongr h32
  let M : Matrix (Fin (TauCeti.radonHurwitz 32)) (Fin 32) (Fin 32) :=
    hrTenThirtyTwoMatrix.submatrix e id
  let ε : Fin (TauCeti.radonHurwitz 32) → Fin 32 → ℤ :=
    fun i j ↦ hrTenThirtyTwoSign (e i) j
  obtain ⟨hI₀, hε₀⟩ := isIntercalate_and_signed_hrTenThirtyTwo
  have hI : M.IsIntercalate := hI₀.submatrix e.injective Function.injective_id
  have hε : M.IsConsistentlySigned ε := hε₀.submatrix e.injective Function.injective_id
  have hcomp : IsIntComposition (intBilinOfFinMatrix M ε) :=
    isIntComposition_intBilinOfFinMatrix M ε hI hε
  exact ⟨M, ε, e.symm, Fin.castLE (by decide : 10 ≤ 32), hI, hε,
    e.symm.injective, Fin.castLE_injective _, hcomp, hcomp⟩

end Corollary1

/-! ### Section 5: Submatrix restrictions and `[12, 12, 26]_ℤ` extensions -/

section SubmatrixObstructions

/-- Canonical isometric equivalence `E ≃ₗᵢ[ℝ] LinearMap.range θ.toLinearMap` induced by any linear
isometry `θ : E →ₗᵢ[ℝ] F`. -/
private noncomputable def rangeEquivOfLinearIsometry {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ E] [NormedSpace ℝ F]
    (θ : E →ₗᵢ[ℝ] F) :
    E ≃ₗᵢ[ℝ] LinearMap.range θ.toLinearMap :=
  { LinearEquiv.ofInjective θ.toLinearMap (fun _ _ h ↦ θ.injective h) with
    norm_map' := fun x ↦ θ.norm_map x }

private lemma coe_rangeEquivOfLinearIsometry_apply {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ E] [NormedSpace ℝ F]
    (θ : E →ₗᵢ[ℝ] F) (x : E) :
    ((rangeEquivOfLinearIsometry θ x : LinearMap.range θ.toLinearMap) : F) = θ x :=
  LinearEquiv.ofInjective_apply θ.toLinearMap (h := fun _ _ h ↦ θ.injective h) x

/-- Transitivity of subspace restriction `IsRestriction`. -/
theorem IsRestriction.trans {r₁ s₁ n₁ r₂ s₂ n₂ r₃ s₃ n₃ : ℕ}
    {f₁ : EuclideanSpace ℝ (Fin r₁) →ₗ[ℝ] EuclideanSpace ℝ (Fin s₁) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n₁)}
    {f₂ : EuclideanSpace ℝ (Fin r₂) →ₗ[ℝ] EuclideanSpace ℝ (Fin s₂) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n₂)}
    {f₃ : EuclideanSpace ℝ (Fin r₃) →ₗ[ℝ] EuclideanSpace ℝ (Fin s₃) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n₃)}
    (h₁₂ : IsRestriction f₁ f₂) (h₂₃ : IsRestriction f₂ f₃) :
    IsRestriction f₁ f₃ := by
  rcases h₁₂ with ⟨X₁, Y₁, Z₁, α₁, β₁, γ₁, hcomm₁⟩
  rcases h₂₃ with ⟨X₂, Y₂, Z₂, α₂, β₂, γ₂, hcomm₂⟩
  let compLI : ∀ {d₁ d₂ d₃ : ℕ} {W₁ : Submodule ℝ (EuclideanSpace ℝ (Fin d₂))}
      {W₂ : Submodule ℝ (EuclideanSpace ℝ (Fin d₃))}
      (φ : EuclideanSpace ℝ (Fin d₁) ≃ₗᵢ[ℝ] W₁)
      (ψ : EuclideanSpace ℝ (Fin d₂) ≃ₗᵢ[ℝ] W₂),
      EuclideanSpace ℝ (Fin d₁) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d₃) :=
    fun {_ _ _ W₁ W₂} φ ψ ↦
      ((W₂.subtypeₗᵢ.comp ψ.toLinearIsometry).comp W₁.subtypeₗᵢ).comp φ.toLinearIsometry
  let θx := compLI α₁ α₂
  let θy := compLI β₁ β₂
  let θz := compLI γ₁ γ₂
  refine ⟨LinearMap.range θx.toLinearMap, LinearMap.range θy.toLinearMap,
    LinearMap.range θz.toLinearMap, rangeEquivOfLinearIsometry θx,
    rangeEquivOfLinearIsometry θy, rangeEquivOfLinearIsometry θz, fun x y ↦ ?_⟩
  simp only [coe_rangeEquivOfLinearIsometry_apply]
  change (γ₂ (γ₁ (f₁ x y) : EuclideanSpace ℝ (Fin n₂)) : EuclideanSpace ℝ (Fin n₃)) =
    f₃ (α₂ (α₁ x : EuclideanSpace ℝ (Fin r₂))) (β₂ (β₁ y : EuclideanSpace ℝ (Fin s₂)))
  rw [hcomm₁ x y, hcomm₂]

/-- Coordinate-selection linear isometry `ℝ^a →ₗᵢ[ℝ] ℝ^b` along an injective index map
`e : Fin a → Fin b`. -/
private noncomputable def embedCoords {a b : ℕ} {e : Fin a → Fin b} (he : Function.Injective e) :
    EuclideanSpace ℝ (Fin a) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin b) where
  toFun x := ∑ i : Fin a, x i • stdBasis b (e i)
  map_add' x y := by
    simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul]
  norm_map' x := by
    have hsq : ‖∑ i : Fin a, x i • stdBasis b (e i)‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right]
      have hterm : ∀ i : Fin a,
          (∑ j : Fin a, x i * (x j * ⟪stdBasis b (e i), stdBasis b (e j)⟫)) = (x i) ^ 2 := by
        intro i
        rw [Finset.sum_eq_single i]
        · rw [inner_stdBasis_same, mul_one, sq]
        · intro j _ hji
          rw [inner_stdBasis_ne (he.ne hji.symm), mul_zero, mul_zero]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      simp_rw [hterm]
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Real.norm_eq_abs, sq_abs]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma embedCoords_stdBasis {a b : ℕ} {e : Fin a → Fin b} (he : Function.Injective e)
    (i : Fin a) :
    embedCoords he (stdBasis a i) = stdBasis b (e i) := by
  change (∑ i₀ : Fin a, stdBasis a i i₀ • stdBasis b (e i₀)) = stdBasis b (e i)
  rw [Finset.sum_eq_single i]
  · simp
  · intro i₀ _ hi₀
    simp [stdBasis_apply, hi₀]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- **Section 5 Submatrix Restriction Lemma** (`arXiv:2606.10391`, lines 344–345): if `M` is an
`r' × s'` color matrix in `Fin n'` and a submatrix `M.submatrix e₁ e₂` along injective maps `e₁, e₂`
factors through an injective color map `π : Fin n → Fin n'`, then the normed bilinear map of the
submatrix `(M₀, ε₀)` is a restriction of the normed bilinear map of `(M, ε)`. -/
theorem isRestriction_intBilinOfFinMatrix_submatrix {r s n r' s' n' : ℕ}
    (M₀ : Matrix (Fin r) (Fin s) (Fin n)) (ε₀ : Fin r → Fin s → ℤ)
    (M : Matrix (Fin r') (Fin s') (Fin n')) (ε : Fin r' → Fin s' → ℤ)
    {e₁ : Fin r → Fin r'} (he₁ : Function.Injective e₁)
    {e₂ : Fin s → Fin s'} (he₂ : Function.Injective e₂)
    {π : Fin n → Fin n'} (hπ : Function.Injective π)
    (hM : ∀ i j, M (e₁ i) (e₂ j) = π (M₀ i j))
    (hε : ∀ i j, ε (e₁ i) (e₂ j) = ε₀ i j) :
    IsRestriction
      (realOfIntBilin (intBilinOfFinMatrix M₀ ε₀))
      (realOfIntBilin (intBilinOfFinMatrix M ε)) := by
  let α₀ := embedCoords he₁
  let β₀ := embedCoords he₂
  let γ₀ := embedCoords hπ
  refine ⟨LinearMap.range α₀.toLinearMap, LinearMap.range β₀.toLinearMap,
    LinearMap.range γ₀.toLinearMap, rangeEquivOfLinearIsometry α₀,
    rangeEquivOfLinearIsometry β₀, rangeEquivOfLinearIsometry γ₀,
    fun x y ↦ ?_⟩
  simp only [coe_rangeEquivOfLinearIsometry_apply]
  have hx : x = ∑ i : Fin r, x i • stdBasis r i := by
    ext i; simp [Finset.sum_apply, stdBasis_apply]
  have hy : y = ∑ j : Fin s, y j • stdBasis s j := by
    ext j; simp [Finset.sum_apply, stdBasis_apply]
  conv_lhs => rw [hx, hy]
  conv_rhs => rw [hx, hy]
  dsimp only [α₀, β₀, γ₀]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Finset.smul_sum,
    embedCoords_stdBasis, realOfIntBilin_intBilinOfFinMatrix_stdBasis, smul_smul, hM, hε]

/-- **Section 5 Submatrix Obstruction** (`arXiv:2606.10391`, lines 345–347): no consistently signed
intercalate matrix `M` of an `[h, m, m]_ℤ` formula contains a `10 × 10` submatrix with at most `16`
colors. -/
theorem not_exists_ten_sixteen_submatrix_of_isIntComposition_square {h m : ℕ}
    {M : Matrix (Fin h) (Fin m) (Fin m)} {ε : Fin h → Fin m → ℤ}
    (hI : M.IsIntercalate) (hε : M.IsConsistentlySigned ε)
    {e₁ : Fin 10 → Fin h} (he₁ : Function.Injective e₁)
    {e₂ : Fin 10 → Fin m} (he₂ : Function.Injective e₂) :
    ¬ (M.submatrix e₁ e₂).colorCount ≤ 16 := by
  intro hc
  have hsubI : (M.submatrix e₁ e₂).IsIntercalate := hI.submatrix he₁ he₂
  have hsubε : (M.submatrix e₁ e₂).IsConsistentlySigned (fun i j ↦ ε (e₁ i) (e₂ j)) :=
    hε.submatrix he₁ he₂
  obtain ⟨p, q, π, hπ, hMsub⟩ :=
    PaperLib.Matrix.yiu_intercalate_ten_sixteen_unique (M.submatrix e₁ e₂)
      (fun i j ↦ ε (e₁ i) (e₂ j)) hsubI hsubε hc
  let e₁' : Fin 10 → Fin h := e₁ ∘ p.symm
  let e₂' : Fin 10 → Fin m := e₂ ∘ q.symm
  have he₁' : Function.Injective e₁' := he₁.comp p.symm.injective
  have he₂' : Function.Injective e₂' := he₂.comp q.symm.injective
  let ε₀ : Fin 10 → Fin 10 → ℤ := fun i j ↦ ε (e₁' i) (e₂' j)
  have hM_eq : ∀ i j, M (e₁' i) (e₂' j) = π (Matrix.yiuIntercalateMatrix i j) := by
    intro i j
    have h0 := hMsub (p.symm i) (q.symm j)
    simpa [e₁', e₂'] using h0
  have hε₀_cons : Matrix.yiuIntercalateMatrix.IsConsistentlySigned ε₀ := by
    have h1 := hε.submatrix he₁' he₂'
    have h2 : (M.submatrix e₁' e₂') = Matrix.yiuIntercalateMatrix.map π :=
      Matrix.ext hM_eq
    rw [h2] at h1
    exact ⟨h1.pm_one, fun _ _ _ _ hi hj hm ↦ h1.rect_neg_one hi hj (congrArg π hm)⟩
  have hB₀ : IsIntComposition (intBilinOfFinMatrix Matrix.yiuIntercalateMatrix ε₀) :=
    isIntComposition_intBilinOfFinMatrix Matrix.yiuIntercalateMatrix ε₀
      Matrix.isIntercalate_yiuIntercalateMatrix hε₀_cons
  have hBM : IsIntComposition (intBilinOfFinMatrix M ε) :=
    isIntComposition_intBilinOfFinMatrix M ε hI hε
  have hres := isRestriction_intBilinOfFinMatrix_submatrix
    Matrix.yiuIntercalateMatrix ε₀ M ε he₁' he₂' hπ hM_eq (fun _ _ ↦ rfl)
  exact not_isRestriction_of_isIntComposition_ten_sixteen hB₀ hBM hres

/-- Specialization of `not_exists_ten_sixteen_submatrix_of_isIntComposition_square` to
`[ρ(m), m, m]_ℤ` Hurwitz–Radon matrices (Section 5, lines 346–347). -/
theorem not_exists_ten_sixteen_submatrix_of_hurwitzRadon {m : ℕ}
    {M : Matrix (Fin (TauCeti.radonHurwitz m)) (Fin m) (Fin m)}
    {ε : Fin (TauCeti.radonHurwitz m) → Fin m → ℤ}
    (hI : M.IsIntercalate) (hε : M.IsConsistentlySigned ε)
    {e₁ : Fin 10 → Fin (TauCeti.radonHurwitz m)} (he₁ : Function.Injective e₁)
    {e₂ : Fin 10 → Fin m} (he₂ : Function.Injective e₂) :
    ¬ (M.submatrix e₁ e₂).colorCount ≤ 16 :=
  not_exists_ten_sixteen_submatrix_of_isIntComposition_square hI hε he₁ he₂

/-! ### Explicit `[12, 12, 26]_ℤ` extension of `[10, 10, 16]_ℤ` (Section 5, lines 349–352) -/

/-- Explicit `12 × 12` intercalate matrix with `26` colors (`[12, 12, 26]_ℤ`, Section 5,
lines 350–352, cf. `[SmithYiu1992]`), defined by bitwise XOR on `{0..9, 16, 17}` so that its
upper-left `10 × 10` submatrix is `Matrix.yiuIntercalateMatrix`. -/
def smithYiuTwelveTwentySixMatrix : Matrix (Fin 12) (Fin 12) (Fin 26) :=
  Matrix.of fun i j ↦
    ⟨(if i.val < 10 then i.val else i.val + 6) ^^^
        (if j.val < 10 then j.val else j.val + 6),
      by fin_cases i <;> fin_cases j <;> decide⟩

@[simp]
theorem smithYiuTwelveTwentySixMatrix_val (i j : Fin 12) :
    (smithYiuTwelveTwentySixMatrix i j).val =
      (if i.val < 10 then i.val else i.val + 6) ^^^
        (if j.val < 10 then j.val else j.val + 6) := rfl

/-- Explicit consistent signing of `smithYiuTwelveTwentySixMatrix` extending
`Matrix.yiuIntercalateSign` on the upper-left `10 × 10` block. -/
def smithYiuTwelveTwentySixSign (i j : Fin 12) : ℤ :=
  if hi : i.val < 10 then
    if hj : j.val < 10 then
      Matrix.yiuIntercalateSign ⟨i.val, hi⟩ ⟨j.val, hj⟩
    else if j.val = 10 then
      match i.val with
      | 0 | 1 | 2 | 4 | 7 | 8 => -1
      | _ => 1
    else if i.val = 0 then -1 else 1
  else if i.val = 10 then
    match j.val with
    | 0 | 3 | 5 | 6 | 9 | 10 => -1
    | _ => 1
  else 1

private def twelveRectCheck : Bool :=
  (List.finRange 12).all fun i ↦
    (List.finRange 12).all fun i' ↦
      i.val ≥ i'.val ||
      ((List.finRange 12).all fun j ↦
        (List.finRange 12).all fun j' ↦
          j.val ≥ j'.val ||
          ((smithYiuTwelveTwentySixMatrix i j != smithYiuTwelveTwentySixMatrix i' j' ||
              smithYiuTwelveTwentySixSign i j * smithYiuTwelveTwentySixSign i j' *
                smithYiuTwelveTwentySixSign i' j * smithYiuTwelveTwentySixSign i' j' == -1) &&
           (smithYiuTwelveTwentySixMatrix i j' != smithYiuTwelveTwentySixMatrix i' j ||
              smithYiuTwelveTwentySixSign i j * smithYiuTwelveTwentySixSign i j' *
                smithYiuTwelveTwentySixSign i' j * smithYiuTwelveTwentySixSign i' j' == -1)))

private theorem twelveRectCheck_true : twelveRectCheck = true := by decide

private def twelvePmCheck : Bool :=
  (List.finRange 12).all fun i ↦ (List.finRange 12).all fun j ↦
    smithYiuTwelveTwentySixSign i j == 1 || smithYiuTwelveTwentySixSign i j == -1

private theorem twelvePmCheck_true : twelvePmCheck = true := by decide

/-- `smithYiuTwelveTwentySixMatrix` is an intercalate matrix. -/
theorem isIntercalate_smithYiuTwelveTwentySixMatrix :
    smithYiuTwelveTwentySixMatrix.IsIntercalate := by
  have hinj : ∀ i₁ i₂ : Fin 12,
      (if i₁.val < 10 then i₁.val else i₁.val + 6) =
        (if i₂.val < 10 then i₂.val else i₂.val + 6) → i₁ = i₂ := by
    intro i₁ i₂ h
    ext
    split_ifs at h <;> omega
  have xor_l : ∀ {a b c : ℕ}, a ^^^ b = a ^^^ c → b = c := fun {a _ _} h ↦ by
    have h' := congrArg (a ^^^ ·) h
    simpa [← Nat.xor_assoc] using h'
  have xor_r : ∀ {a b c : ℕ}, a ^^^ c = b ^^^ c → a = b := fun {_ _ c} h ↦ by
    have h' := congrArg (· ^^^ c) h
    simpa [Nat.xor_assoc] using h'
  refine ⟨fun i j₁ j₂ h ↦ ?_, fun j i₁ i₂ h ↦ ?_, fun i j i' j' h ↦ ?_⟩
  · have hv := congrArg Fin.val h
    rw [smithYiuTwelveTwentySixMatrix_val, smithYiuTwelveTwentySixMatrix_val] at hv
    exact hinj j₁ j₂ (xor_l hv)
  · have hv := congrArg Fin.val h
    rw [smithYiuTwelveTwentySixMatrix_val, smithYiuTwelveTwentySixMatrix_val] at hv
    exact hinj i₁ i₂ (xor_r hv)
  · have hv := congrArg Fin.val h
    rw [smithYiuTwelveTwentySixMatrix_val, smithYiuTwelveTwentySixMatrix_val] at hv
    refine Fin.ext ?_
    rw [smithYiuTwelveTwentySixMatrix_val, smithYiuTwelveTwentySixMatrix_val]
    set a := if i.val < 10 then i.val else i.val + 6
    set b := if j.val < 10 then j.val else j.val + 6
    set a' := if i'.val < 10 then i'.val else i'.val + 6
    set b' := if j'.val < 10 then j'.val else j'.val + 6
    calc
      a ^^^ b' = (a ^^^ b) ^^^ (b ^^^ b') := by
        rw [Nat.xor_assoc, ← Nat.xor_assoc b, Nat.xor_self, Nat.zero_xor]
      _ = (a' ^^^ b') ^^^ (b ^^^ b') := by rw [hv]
      _ = a' ^^^ b := by
        rw [Nat.xor_comm b b', Nat.xor_assoc, ← Nat.xor_assoc b', Nat.xor_self, Nat.zero_xor]

/-- `smithYiuTwelveTwentySixSign` is a consistent signing of `smithYiuTwelveTwentySixMatrix`. -/
theorem isConsistentlySigned_smithYiuTwelveTwentySixMatrix :
    smithYiuTwelveTwentySixMatrix.IsConsistentlySigned smithYiuTwelveTwentySixSign := by
  have hpm := twelvePmCheck_true
  simp only [twelvePmCheck, List.all_eq_true, List.mem_finRange, Bool.or_eq_true,
    beq_iff_eq, forall_true_left] at hpm
  have hr := twelveRectCheck_true
  simp only [twelveRectCheck, List.all_eq_true, List.mem_finRange, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq, forall_true_left] at hr
  refine ⟨hpm, fun i j i' j' hii' hjj' heq ↦ ?_⟩
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hii') with hi1 | hi2 <;>
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjj') with hj1 | hj2
  · have hc := ((hr i i').resolve_left (not_le_of_gt hi1) j j').resolve_left (not_le_of_gt hj1)
    exact hc.1.resolve_left (not_not.mpr heq)
  · have hc := ((hr i i').resolve_left (not_le_of_gt hi1) j' j).resolve_left (not_le_of_gt hj2)
    have hp := hc.2.resolve_left (not_not.mpr heq)
    rw [← hp]; ring
  · have hc := ((hr i' i).resolve_left (not_le_of_gt hi2) j j').resolve_left (not_le_of_gt hj1)
    have hp := hc.2.resolve_left (not_not.mpr heq.symm)
    rw [← hp]; ring
  · have hc := ((hr i' i).resolve_left (not_le_of_gt hi2) j' j).resolve_left (not_le_of_gt hj2)
    have hp := hc.1.resolve_left (not_not.mpr heq.symm)
    rw [← hp]; ring

/-- `smithYiuTwelveTwentySixMatrix` uses all `26` colors (`[12, 12, 26]_ℤ`). -/
theorem colorCount_smithYiuTwelveTwentySixMatrix :
    smithYiuTwelveTwentySixMatrix.colorCount = 26 := by
  have hcov : ((List.finRange 26).all fun k ↦
      (List.finRange 12).any fun i ↦
        (List.finRange 12).any fun j ↦
          smithYiuTwelveTwentySixMatrix i j == k) = true := by decide
  simp only [List.all_eq_true, List.any_eq_true, List.mem_finRange, beq_iff_eq, true_and,
    forall_true_left] at hcov
  rw [Matrix.colorCount_def]
  have himg : Finset.univ.image
      (fun p : Fin 12 × Fin 12 ↦ smithYiuTwelveTwentySixMatrix p.1 p.2) = Finset.univ := by
    refine Finset.eq_univ_iff_forall.mpr fun k ↦ ?_
    obtain ⟨i, j, hij⟩ := hcov k
    exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, hij⟩
  rw [himg, Finset.card_univ, Fintype.card_fin]

/-- The `[12, 12, 26]_ℤ` integer composition formula associated to
`smithYiuTwelveTwentySixMatrix` and `smithYiuTwelveTwentySixSign`. -/
def smithYiuTwelveTwentySixIntBilin : (Fin 12 → ℤ) →ₗ[ℤ] (Fin 12 → ℤ) →ₗ[ℤ] (Fin 26 → ℤ) :=
  intBilinOfFinMatrix smithYiuTwelveTwentySixMatrix smithYiuTwelveTwentySixSign

/-- `smithYiuTwelveTwentySixIntBilin` is a `[12, 12, 26]_ℤ` composition formula. -/
theorem isIntComposition_smithYiuTwelveTwentySix :
    IsIntComposition smithYiuTwelveTwentySixIntBilin :=
  isIntComposition_intBilinOfFinMatrix smithYiuTwelveTwentySixMatrix smithYiuTwelveTwentySixSign
    isIntercalate_smithYiuTwelveTwentySixMatrix
    isConsistentlySigned_smithYiuTwelveTwentySixMatrix

/-- **Section 5 `[12, 12, 26]_ℤ` Non-Restriction Theorem** (`arXiv:2606.10391`, lines 350–352):
the `[12, 12, 26]_ℤ` composition formula `smithYiuTwelveTwentySixIntBilin` contains `[10, 10, 16]_ℤ`
as its upper-left `10 × 10` submatrix, and therefore cannot be a restriction of any normed
bilinear map `F` of size `[h, m, m]_ℝ` (in particular, of any Hurwitz–Radon formula). -/
theorem not_isRestriction_smithYiuTwelveTwentySix {h m : ℕ}
    {F : EuclideanSpace ℝ (Fin h) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin m)}
    (hF : IsNormedBilinearMap F) :
    ¬ IsRestriction (realOfIntBilin smithYiuTwelveTwentySixIntBilin) F := by
  intro hres12
  have he₁ : Function.Injective (Fin.castLE (by decide : 10 ≤ 12)) :=
    Fin.castLE_injective _
  have hπ : Function.Injective (Fin.castLE (by decide : 16 ≤ 26)) :=
    Fin.castLE_injective _
  have hM : ∀ i j : Fin 10,
      smithYiuTwelveTwentySixMatrix (Fin.castLE (by decide) i) (Fin.castLE (by decide) j) =
        Fin.castLE (by decide) (Matrix.yiuIntercalateMatrix i j) := by
    decide
  have hε : ∀ i j : Fin 10,
      smithYiuTwelveTwentySixSign (Fin.castLE (by decide) i) (Fin.castLE (by decide) j) =
        Matrix.yiuIntercalateSign i j := by
    intro i j
    simp [smithYiuTwelveTwentySixSign, i.isLt, j.isLt]
  have hres10 : IsRestriction yiuBilin (realOfIntBilin smithYiuTwelveTwentySixIntBilin) :=
    isRestriction_intBilinOfFinMatrix_submatrix
      Matrix.yiuIntercalateMatrix Matrix.yiuIntercalateSign
      smithYiuTwelveTwentySixMatrix smithYiuTwelveTwentySixSign
      he₁ he₁ hπ hM hε
  exact yiuBilin_not_isRestriction_of_square hF (hres10.trans hres12)

end SubmatrixObstructions

end Papers.arxiv_2606_10391

end
