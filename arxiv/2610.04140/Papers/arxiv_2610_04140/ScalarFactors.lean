module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omatharv Bharat Vaidya, Ashwin Vinod,
   Pedram Akbarian, Aditya Sai Ellendula, Connor T. Jerzak, Nhat Ho, "ExpertMuon-Compass:
   Alignment-Guided Step Sizes for Mixture-of-Experts Training", arXiv:2610.04140 (v1),
   https://arxiv.org/abs/2610.04140. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_04140.Defs

/-!
# Scalar Factors and Normalization Properties for ExpertMuon-Compass

Properties of the cosine learning-rate schedule, alignment score range, equivalence between
clamped operational and literal capped-score family factors, row/radius bounds, norm and
direction identities, negative-alignment damping, and normalization perturbation bounds.

## Source correspondence

Formalizes `arXiv:2610.04140v1`:
* `Main_Chapters/04-experiments.tex`: Equation `eq:schedule`.
* `Main_Chapters/06-supplementary.tex`: Subsection `sec:properties`.
* `theory_supplement.tex`: Subsection `sec:cth-domain` (`eq:cth-cancel`) and Lemma
  `lem:cth-normalization` (`eq:cth-cpert`, `eq:cth-hpert`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_04140

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### 1. Schedule Properties -/

section Schedule

/-- At step `t = 1`, the cosine schedule multiplier equals `1`. -/
theorem cosineMultiplier_one (T : ℕ) : cosineMultiplier T 1 = 1 := by
  rw [cosineMultiplier_def]; simp

/-- At step `t = T` with `T ≥ 2`, the cosine schedule multiplier equals `0`. -/
theorem cosineMultiplier_last (T : ℕ) (hT : 2 ≤ T) : cosineMultiplier T T = 0 := by
  have hT1 : (T : ℝ) - 1 ≠ 0 := by have hT' : (2 : ℝ) ≤ T := Nat.cast_le.mpr hT; linarith
  rw [cosineMultiplier_def, mul_div_cancel_right₀ _ hT1, Real.cos_pi]; norm_num

/-- The cosine schedule multiplier is always nonnegative. -/
theorem cosineMultiplier_nonneg (T t : ℕ) : 0 ≤ cosineMultiplier T t := by
  rw [cosineMultiplier_def]
  linarith [Real.neg_one_le_cos (Real.pi * ((t : ℝ) - 1) / ((T : ℝ) - 1))]

/-- The cosine schedule multiplier is at most `1`. -/
theorem cosineMultiplier_le_one (T t : ℕ) : cosineMultiplier T t ≤ 1 := by
  rw [cosineMultiplier_def]
  linarith [Real.cos_le_one (Real.pi * ((t : ℝ) - 1) / ((T : ℝ) - 1))]

/-- At schedule multiplier `λ = 1`, each row factor equals the capped row score. -/
theorem rowFactor_one {m : ℕ} (b : Fin m → ℝ) (r : Fin m) :
    rowFactor 1 b r = cappedRowScore b r := by rw [rowFactor_def]; ring

/-- At schedule multiplier `λ = 0`, each row factor equals `1`. -/
theorem rowFactor_zero {m : ℕ} (b : Fin m → ℝ) (r : Fin m) :
    rowFactor 0 b r = 1 := by rw [rowFactor_def]; ring

end Schedule

/-! ### 2. Score Bounds and Equivalence of Clamped and Literal Factors -/

section ScoreBounds

/-- With positive cosine stabilization `ε_cos > 0`, `|cos_ε(x, y)| < 1`. -/
theorem abs_smoothedCosine_lt_one {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    {εCos : ℝ} (hε : 0 < εCos) (x y : E') : |smoothedCosine εCos x y| < 1 := by
  have hden : 0 < ‖x‖ * ‖y‖ + εCos := by positivity
  rw [smoothedCosine_def, abs_div, abs_of_pos hden, div_lt_one hden]
  exact lt_of_le_of_lt (abs_real_inner_le_norm x y) (lt_add_of_pos_right _ hε)

/-- Every expert alignment score is at least `ε_score`. -/
theorem epsScore_le_expertScore {m n : ℕ} (εCos εScore : ℝ)
    (O G : Matrix (Fin m) (Fin n) ℝ) : εScore ≤ expertScore εCos εScore O G := by
  rw [expertScore_def]; exact le_add_of_nonneg_left (le_max_right _ _)

/-- For `ε_cos > 0`, every expert alignment score is strictly below `1 + ε_score`. -/
theorem expertScore_lt_one_add {m n : ℕ} {εCos : ℝ} (hε : 0 < εCos) (εScore : ℝ)
    (O G : Matrix (Fin m) (Fin n) ℝ) : expertScore εCos εScore O G < 1 + εScore := by
  rw [expertScore_def]
  linarith [max_lt (abs_lt.mp (abs_smoothedCosine_lt_one hε O G)).2 zero_lt_one]

/-- Every row alignment score is at least `ε_score`. -/
theorem epsScore_le_rowScore {m n : ℕ} (εCos εScore : ℝ)
    (O G : Matrix (Fin m) (Fin n) ℝ) (r : Fin m) : εScore ≤ rowScore εCos εScore O G r := by
  rw [rowScore_def]; exact le_add_of_nonneg_left (le_max_right _ _)

/-- For `ε_cos > 0`, every row alignment score is strictly below `1 + ε_score`. -/
theorem rowScore_lt_one_add {m n : ℕ} {εCos : ℝ} (hε : 0 < εCos) (εScore : ℝ)
    (O G : Matrix (Fin m) (Fin n) ℝ) (r : Fin m) :
    rowScore εCos εScore O G r < 1 + εScore := by
  rw [rowScore_def]
  linarith [max_lt (abs_lt.mp (abs_smoothedCosine_lt_one hε (rowVec O r) (rowVec G r))).2
    zero_lt_one]

private lemma rowMean_eq_familyMean {m : ℕ} (b : Fin m → ℝ) : rowMean b = familyMean b := by
  rw [rowMean_def, familyMean_def, Fintype.card_fin]

private lemma le_familyMean {ι : Type*} [Fintype ι] [Nonempty ι] {f : ι → ℝ} {c : ℝ}
    (hf : ∀ j, c ≤ f j) : c ≤ familyMean f := by
  rw [familyMean_def, le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  exact (by simp [mul_comm] : c * (Fintype.card ι : ℝ) = ∑ _j : ι, c).trans_le
    (Finset.sum_le_sum fun j _ ↦ hf j)

private lemma familyMean_mono {ι : Type*} [Fintype ι] {f g : ι → ℝ}
    (hfg : ∀ j, f j ≤ g j) : familyMean f ≤ familyMean g := by
  rw [familyMean_def, familyMean_def]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ ↦ hfg j) (Nat.cast_nonneg _)

/-- Every family mean of positive scores is positive. -/
theorem familyMean_pos {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → ℝ}
    (ha : ∀ j, 0 < a j) : 0 < familyMean a := by
  rw [familyMean_def]; exact div_pos (Finset.sum_pos (fun j _ ↦ ha j) Finset.univ_nonempty)
    (Nat.cast_pos.mpr Fintype.card_pos)

/-- Every row mean of positive scores over a positive row count is positive. -/
theorem rowMean_pos {m : ℕ} (hm : 0 < m) {b : Fin m → ℝ} (hb : ∀ r, 0 < b r) : 0 < rowMean b := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  rw [rowMean_eq_familyMean]; exact familyMean_pos hb

/-- If every row score is at least `c`, then the row mean is at least `c`. -/
theorem le_rowMean {m : ℕ} (hm : 0 < m) {b : Fin m → ℝ} {c : ℝ} (hb : ∀ r, c ≤ b r) :
    c ≤ rowMean b := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  rw [rowMean_eq_familyMean]; exact le_familyMean hb

/-- If every expert score is positive, then every capped expert score is positive. -/
theorem cappedExpertScore_pos {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → ℝ}
    (ha : ∀ j, 0 < a j) (e : ι) : 0 < cappedExpertScore a e := by
  rw [cappedExpertScore_def]; exact lt_min (ha e) (familyMean_pos ha)

/-- If every expert score is positive, the capped family mean `μ` is strictly positive. -/
theorem cappedFamilyMean_pos {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → ℝ}
    (ha : ∀ j, 0 < a j) : 0 < cappedFamilyMean a := by
  rw [cappedFamilyMean_def]; exact familyMean_pos (cappedExpertScore_pos ha)

/-- If every expert score is at least `ε_score`, then `cappedFamilyMean a ≥ ε_score`. -/
theorem epsScore_le_cappedFamilyMean {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → ℝ}
    {εScore : ℝ} (ha : ∀ j, εScore ≤ a j) : εScore ≤ cappedFamilyMean a := by
  rw [cappedFamilyMean_def]
  exact le_familyMean fun j ↦ by rw [cappedExpertScore_def]; exact le_min (ha j) (le_familyMean ha)

private lemma cappedNormalizedScore_eq_div {ι : Type*} [Fintype ι] [Nonempty ι] {εScore : ℝ}
    (hε : 0 < εScore) {a : ι → ℝ} (ha : ∀ j, εScore ≤ a j) (j : ι) :
    cappedNormalizedScore εScore a j = cappedExpertScore a j / familyMean a := by
  have hge := le_familyMean ha; have hp := hε.trans_le hge
  rw [cappedNormalizedScore_def, normalizedExpertScore_def, max_eq_left hge,
    cappedExpertScore_def, ← div_self hp.ne', min_div_div_right hp.le, min_comm]

/-- Under `a_j ≥ ε_score > 0`, the capped family mean equals `ā * v̄`. -/
theorem cappedFamilyMean_eq_familyMean_mul {ι : Type*} [Fintype ι] [Nonempty ι] {εScore : ℝ}
    (hε : 0 < εScore) {a : ι → ℝ} (ha : ∀ j, εScore ≤ a j) :
    cappedFamilyMean a = familyMean a * familyMean (cappedNormalizedScore εScore a) := by
  have hp := (hε.trans_le (le_familyMean ha)).ne'
  rw [cappedFamilyMean_def, familyMean_def, familyMean_def (cappedNormalizedScore εScore a),
    ← mul_div_assoc, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
    rw [cappedNormalizedScore_eq_div hε ha j, mul_div_cancel₀ _ hp]

private lemma inv_card_le_familyMean_cappedNormalizedScore {ι : Type*} [Fintype ι] [Nonempty ι]
    {εScore : ℝ} (hε : 0 < εScore) {a : ι → ℝ} (ha : ∀ j, εScore ≤ a j) :
    1 / (Fintype.card ι : ℝ) ≤ familyMean (cappedNormalizedScore εScore a) := by
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hp : 0 < familyMean a := hε.trans_le (le_familyMean ha)
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : ι, familyMean a ≤ a j₀ := by
    by_contra! hlt
    have hsum := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := ι)) fun j _ ↦ hlt j
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm, ← div_lt_iff₀ hcard,
      ← familyMean_def] at hsum
    exact lt_irrefl _ hsum
  have hj₀_val : cappedNormalizedScore εScore a j₀ = 1 := by
    rw [cappedNormalizedScore_eq_div hε ha j₀, cappedExpertScore_def, min_eq_right hj₀,
      div_self hp.ne']
  rw [familyMean_def]
  refine div_le_div_of_nonneg_right (hj₀_val.symm.trans_le (Finset.single_le_sum (fun j _ ↦ by
    rw [cappedNormalizedScore_eq_div hε ha j]
    exact div_nonneg (cappedExpertScore_pos (fun k ↦ hε.trans_le (ha k)) j).le hp.le)
    (Finset.mem_univ j₀))) hcard.le

/-- Under `E * ε_score ≤ 1` and `a_j ≥ ε_score > 0`, the operational clamped family factor
equals the literal capped-score ratio `ǎ_e / μ`. -/
theorem familyFactor_eq_literal {ι : Type*} [Fintype ι] [Nonempty ι] {εScore : ℝ}
    (hε : 0 < εScore) (hE : (Fintype.card ι : ℝ) * εScore ≤ 1) {a : ι → ℝ}
    (ha : ∀ j, εScore ≤ a j) (e : ι) : familyFactor εScore a e = familyFactorLiteral a e := by
  have hv_ge : εScore ≤ familyMean (cappedNormalizedScore εScore a) :=
    le_trans ((le_div_iff₀' (Nat.cast_pos.mpr Fintype.card_pos)).mpr hE)
      (inv_card_le_familyMean_cappedNormalizedScore hε ha)
  rw [familyFactor_def, max_eq_left hv_ge, cappedNormalizedScore_eq_div hε ha e,
    div_div, ← cappedFamilyMean_eq_familyMean_mul hε ha, familyFactorLiteral_def]

/-- For `τ ≥ 0`, scaling `O` by `scalarRadius τ h O` equals the radial map `radiusMap τ h O`. -/
theorem scalarRadius_smul_eq_radiusMap {m n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (h : Fin m → ℝ) (O : Matrix (Fin m) (Fin n) ℝ) :
    scalarRadius τ h O • O = radiusMap τ h O := by
  rw [scalarRadius_def, radiusMap_def]
  by_cases hO : O = 0
  · simp [hO]
  · have hOn : 0 < ‖O‖ := norm_pos_iff.mpr hO; have hOsq : 0 < ‖O‖ ^ 2 := sq_pos_of_pos hOn
    have hmax : Real.sqrt (max (‖O‖ ^ 2) (τ ^ 2)) = max ‖O‖ τ := by
      rcases le_total ‖O‖ τ with hle | hle
      · rw [max_eq_right ((sq_le_sq₀ hOn.le hτ).mpr hle), Real.sqrt_sq hτ, max_eq_right hle]
      · rw [max_eq_left ((sq_le_sq₀ hτ hOn.le).mpr hle), Real.sqrt_sq hOn.le, max_eq_left hle]
    rw [ite_eq_left_iff.mpr (fun h' ↦ (h' hOsq).elim),
      ite_eq_right_iff.mpr (fun h' ↦ (hO h').elim), Real.sqrt_div
      (Finset.sum_nonneg fun r _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)),
      ← frobenius_norm_diagonal_mul h O, hmax]

end ScoreBounds

/-! ### 3. Properties of the Scalar Factors -/

section Properties

/-- Every literal family factor of positive scores is strictly positive. -/
theorem familyFactorLiteral_pos {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → ℝ}
    (ha : ∀ j, 0 < a j) (e : ι) : 0 < familyFactorLiteral a e := by
  rw [familyFactorLiteral_def]
  exact div_pos (cappedExpertScore_pos ha e) (cappedFamilyMean_pos ha)

/-- The family mean of literal family factors of positive scores is `1`. -/
theorem familyMean_familyFactorLiteral_eq_one {ι : Type*} [Fintype ι] [Nonempty ι]
    {a : ι → ℝ} (ha : ∀ j, 0 < a j) : familyMean (familyFactorLiteral a) = 1 := by
  rw [familyMean_def]
  simp_rw [familyFactorLiteral_def, ← Finset.sum_div, div_div, mul_comm (cappedFamilyMean a),
    ← div_div, ← familyMean_def, ← cappedFamilyMean_def]
  exact div_self (cappedFamilyMean_pos ha).ne'

/-- Every operational family factor of positive scores (`ε_score > 0`) is positive. -/
theorem familyFactor_pos {ι : Type*} [Fintype ι] {εScore : ℝ} (hε : 0 < εScore)
    {a : ι → ℝ} (ha : ∀ j, 0 < a j) (e : ι) : 0 < familyFactor εScore a e := by
  rw [familyFactor_def, cappedNormalizedScore_def, normalizedExpertScore_def]
  exact div_pos (lt_min one_pos (div_pos (ha e) (lt_of_lt_of_le hε (le_max_right _ _))))
    (lt_of_lt_of_le hε (le_max_right _ _))

/-- For a family with `E * ε_score ≤ 1` and `a_j ≥ ε_score > 0`, the operational family factors
have mean `1`. -/
theorem familyMean_familyFactor_eq_one {ι : Type*} [Fintype ι] [Nonempty ι] {εScore : ℝ}
    (hε : 0 < εScore) (hE : (Fintype.card ι : ℝ) * εScore ≤ 1) {a : ι → ℝ}
    (ha : ∀ j, εScore ≤ a j) : familyMean (familyFactor εScore a) = 1 := by
  rw [show familyFactor εScore a = familyFactorLiteral a from
    funext (familyFactor_eq_literal hε hE ha)]
  exact familyMean_familyFactorLiteral_eq_one fun j ↦ hε.trans_le (ha j)

/-- For positive row scores over `m > 0` rows, each capped row score is strictly positive. -/
theorem cappedRowScore_pos {m : ℕ} (hm : 0 < m) {b : Fin m → ℝ} (hb : ∀ r, 0 < b r)
    (r : Fin m) : 0 < cappedRowScore b r := by
  rw [cappedRowScore_def]; exact lt_min one_pos (div_pos (hb r) (rowMean_pos hm hb))

/-- Every capped row score is at most `1`. -/
theorem cappedRowScore_le_one {m : ℕ} (b : Fin m → ℝ) (r : Fin m) :
    cappedRowScore b r ≤ 1 := by rw [cappedRowScore_def]; exact min_le_left _ _

/-- For `λ ≤ 1`, each row factor is bounded below by the capped row score. -/
theorem cappedRowScore_le_rowFactor {m : ℕ} {lam : ℝ} (hlam : lam ≤ 1)
    (b : Fin m → ℝ) (r : Fin m) : cappedRowScore b r ≤ rowFactor lam b r := by
  rw [rowFactor_def]
  linarith [mul_nonneg (sub_nonneg.mpr hlam) (sub_nonneg.mpr (cappedRowScore_le_one b r))]

/-- For `λ ≥ 0` and positive row scores over `m > 0` rows, `1 - λ ≤ h_{er}`. -/
theorem one_sub_le_rowFactor {m : ℕ} (hm : 0 < m) {lam : ℝ} (hlam0 : 0 ≤ lam)
    {b : Fin m → ℝ} (hb : ∀ r, 0 < b r) (r : Fin m) : 1 - lam ≤ rowFactor lam b r := by
  rw [rowFactor_def]
  have hq : 0 ≤ cappedRowScore b r := (cappedRowScore_pos hm hb r).le
  linarith [mul_le_mul_of_nonneg_left (show (-1 : ℝ) ≤ cappedRowScore b r - 1 by linarith) hlam0]

/-- For `λ ≥ 0`, every row factor satisfies `h_{er} ≤ 1`. -/
theorem rowFactor_le_one {m : ℕ} {lam : ℝ} (hlam0 : 0 ≤ lam) (b : Fin m → ℝ) (r : Fin m) :
    rowFactor lam b r ≤ 1 := by
  rw [rowFactor_def]
  linarith [mul_nonpos_of_nonneg_of_nonpos hlam0 (sub_nonpos.mpr (cappedRowScore_le_one b r))]

/-- For `λ ≤ 1` and positive row scores over `m > 0` rows, every row factor is positive. -/
theorem rowFactor_pos {m : ℕ} (hm : 0 < m) {lam : ℝ} (hlam1 : lam ≤ 1)
    {b : Fin m → ℝ} (hb : ∀ r, 0 < b r) (r : Fin m) : 0 < rowFactor lam b r :=
  lt_of_lt_of_le (cappedRowScore_pos hm hb r) (cappedRowScore_le_rowFactor hlam1 b r)

/-- The scalar radius is always nonnegative. -/
theorem scalarRadius_nonneg {m n : ℕ} (τ : ℝ) (h : Fin m → ℝ)
    (O : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ scalarRadius τ h O := by
  rw [scalarRadius_def]; split_ifs <;> [exact Real.sqrt_nonneg _; exact zero_le_one]

/-- When `|h_r| ≤ 1` for every row `r`, the scalar radius is at most `1`. -/
theorem scalarRadius_le_one {m n : ℕ} {τ : ℝ} {h : Fin m → ℝ} (hh : ∀ r, |h r| ≤ 1)
    (O : Matrix (Fin m) (Fin n) ℝ) : scalarRadius τ h O ≤ 1 := by
  rw [scalarRadius_def]
  split_ifs with hOsq
  · rw [Real.sqrt_le_one, div_le_one (lt_max_of_lt_left hOsq)]
    have hle : ∑ r : Fin m, h r ^ 2 * ‖rowVec O r‖ ^ 2 ≤ ∑ r : Fin m, ‖rowVec O r‖ ^ 2 :=
      Finset.sum_le_sum fun r _ ↦
        mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [abs_le.mp (hh r)])
    rw [sum_norm_sq_rowVec_eq_frobenius_sq] at hle; exact hle.trans (le_max_left _ _)
  · exact le_rfl

/-- Above the floor `0 < ‖O‖` and `τ ≤ ‖O‖` (with `τ ≥ 0`, `λ ≤ 1`, and `1 - λ ≤ h_r`),
the scalar radius satisfies `1 - λ ≤ α`. -/
theorem one_sub_le_scalarRadius {m n : ℕ} {τ lam : ℝ} (hτ : 0 ≤ τ) (hlam : lam ≤ 1)
    {h : Fin m → ℝ} (hh : ∀ r, 1 - lam ≤ h r) {O : Matrix (Fin m) (Fin n) ℝ}
    (hO : 0 < ‖O‖) (hτO : τ ≤ ‖O‖) : 1 - lam ≤ scalarRadius τ h O := by
  have hOsq : 0 < ‖O‖ ^ 2 := sq_pos_of_pos hO; have h1lam : 0 ≤ 1 - lam := sub_nonneg.mpr hlam
  rw [scalarRadius_def, ite_eq_left_iff.mpr (fun h' ↦ (h' hOsq).elim),
    max_eq_left ((sq_le_sq₀ hτ (hτ.trans hτO)).mpr hτO)]
  refine (Real.sqrt_sq h1lam).symm.trans_le (Real.sqrt_le_sqrt ?_)
  rw [le_div_iff₀ hOsq, ← sum_norm_sq_rowVec_eq_frobenius_sq O, Finset.mul_sum]
  exact Finset.sum_le_sum fun r _ ↦
    mul_le_mul_of_nonneg_right ((sq_le_sq₀ h1lam (h1lam.trans (hh r))).mpr (hh r)) (sq_nonneg _)

/-- When `O` is above the floor (`0 ≤ τ ≤ ‖O‖`), `‖α O‖_F = ‖diag(h) O‖_F`. -/
theorem norm_scalarRadius_smul_eq_norm_diagonal_mul {m n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (h : Fin m → ℝ) {O : Matrix (Fin m) (Fin n) ℝ} (hτO : τ ≤ ‖O‖) :
    ‖scalarRadius τ h O • O‖ = ‖Matrix.diagonal h * O‖ := by
  by_cases hO : O = 0
  · simp [hO]
  · have hOnorm : 0 < ‖O‖ := norm_pos_iff.mpr hO
    rw [scalarRadius_smul_eq_radiusMap hτ h O, radiusMap_def,
      ite_eq_right_iff.mpr (fun h' ↦ (hO h').elim), max_eq_left hτO, norm_smul,
      Real.norm_of_nonneg (div_nonneg (norm_nonneg _) hOnorm.le), div_mul_cancel₀ _ hOnorm.ne']

/-- When `s > 0`, `c_e > 0`, `α_e > 0`, and `O_e ≠ 0`, the unit direction of `V_e` equals the
unit direction of `O_e`. -/
theorem compassUpdate_unit_dir_eq {ι : Type*} [Fintype ι] {m n : ℕ}
    {εCos εScore τ lam s : ℝ} (hs : 0 < s) {O G : ι → Matrix (Fin m) (Fin n) ℝ} {e : ι}
    (hc : 0 < familyFactor εScore (fun j ↦ expertScore εCos εScore (O j) (G j)) e)
    (hα : 0 < scalarRadius τ (rowFactor lam (rowScore εCos εScore (O e) (G e))) (O e))
    (hO : O e ≠ 0) :
    (1 / ‖compassUpdate εCos εScore τ lam s O G e‖) •
        compassUpdate εCos εScore τ lam s O G e = (1 / ‖O e‖) • O e := by
  rw [compassUpdate_def]
  set κ := s * familyFactor εScore (fun j ↦ expertScore εCos εScore (O j) (G j)) e *
    scalarRadius τ (rowFactor lam (rowScore εCos εScore (O e) (G e))) (O e)
  have hκ : 0 < κ := mul_pos (mul_pos hs hc) hα
  have hOnorm : 0 < ‖O e‖ := norm_pos_iff.mpr hO
  rw [norm_smul, Real.norm_of_nonneg hκ.le, smul_smul]; congr 1; field_simp [hκ.ne', hOnorm.ne']

/-- When `⟪O, G⟫_F ≤ 0` and `ε_cos ≥ 0`, the expert alignment score collapses to `ε_score`. -/
theorem expertScore_eq_of_inner_nonpos {m n : ℕ} {εCos εScore : ℝ} (hε : 0 ≤ εCos)
    {O G : Matrix (Fin m) (Fin n) ℝ} (hOG : ⟪O, G⟫_ℝ ≤ 0) :
    expertScore εCos εScore O G = εScore := by
  rw [expertScore_def, smoothedCosine_def,
    max_eq_right (div_nonpos_of_nonpos_of_nonneg hOG (by positivity)), zero_add]

/-- When `O_e` and `G_e` have nonpositive inner product, `c_e ≤ E * ε_score / ā`. -/
theorem familyFactor_le_of_inner_nonpos {ι : Type*} [Fintype ι] [Nonempty ι] {m n : ℕ}
    {εCos εScore : ℝ} (hεCos : 0 ≤ εCos) (hε : 0 < εScore)
    (hE : (Fintype.card ι : ℝ) * εScore ≤ 1)
    {O G : ι → Matrix (Fin m) (Fin n) ℝ} {e : ι} (hOG : ⟪O e, G e⟫_ℝ ≤ 0) :
    familyFactor εScore (fun j ↦ expertScore εCos εScore (O j) (G j)) e ≤
      (Fintype.card ι : ℝ) * εScore /
        familyMean (fun j ↦ expertScore εCos εScore (O j) (G j)) := by
  set a : ι → ℝ := fun j ↦ expertScore εCos εScore (O j) (G j)
  have ha (j) := epsScore_le_expertScore εCos εScore (O j) (G j)
  have hae : a e = εScore := expertScore_eq_of_inner_nonpos hεCos hOG
  have hmg := le_familyMean ha; have hmp := hε.trans_le hmg
  have hc : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hv := inv_card_le_familyMean_cappedNormalizedScore hε ha
  rw [familyFactor_def, max_eq_left (le_trans ((le_div_iff₀' hc).mpr hE) hv),
    cappedNormalizedScore_def, normalizedExpertScore_def, max_eq_left hmg,
    min_eq_right (by rw [hae, div_le_one hmp]; exact hmg), hae]
  simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using
    div_le_div_of_nonneg_left (div_nonneg hε.le hmp.le) (div_pos one_pos hc) hv

end Properties

/-! ### 4. Normalization Perturbation Bounds (`lem:cth-normalization`) -/

section Normalization

/-- If `|x - x'| ≤ δ` and `|y - y'| ≤ δ`, then `|min x y - min x' y'| ≤ δ`. -/
theorem abs_min_sub_min_le {x y x' y' δ : ℝ} (hx : |x - x'| ≤ δ) (hy : |y - y'| ≤ δ) :
    |min x y - min x' y'| ≤ δ := by
  rw [abs_sub_le_iff] at hx hy ⊢
  have h1 := min_le_min (by linarith [hx.1] : x ≤ x' + δ) (by linarith [hy.1] : y ≤ y' + δ)
  have h2 := min_le_min (by linarith [hx.2] : x' ≤ x + δ) (by linarith [hy.2] : y' ≤ y + δ)
  rw [min_add_add_right] at h1 h2; exact ⟨by linarith, by linarith⟩

/-- If `|x - x'| ≤ δ` and `|y - y'| ≤ δ`, then `|max x y - max x' y'| ≤ δ`. -/
theorem abs_max_sub_max_le {x y x' y' δ : ℝ} (hx : |x - x'| ≤ δ) (hy : |y - y'| ≤ δ) :
    |max x y - max x' y'| ≤ δ := by
  rw [abs_sub_le_iff] at hx hy ⊢
  have h1 := max_le_max (by linarith [hx.1] : x ≤ x' + δ) (by linarith [hy.1] : y ≤ y' + δ)
  have h2 := max_le_max (by linarith [hx.2] : x' ≤ x + δ) (by linarith [hy.2] : y' ≤ y + δ)
  rw [max_add_add_right] at h1 h2; exact ⟨by linarith, by linarith⟩

/-- If `|f j - f' j| ≤ δ` for every index `j`, then `|familyMean f - familyMean f'| ≤ δ`. -/
theorem abs_familyMean_sub_le {ι : Type*} [Fintype ι] [Nonempty ι] {f f' : ι → ℝ} {δ : ℝ}
    (hf : ∀ j, |f j - f' j| ≤ δ) : |familyMean f - familyMean f'| ≤ δ := by
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [familyMean_def, familyMean_def, ← sub_div, abs_div, abs_of_pos hcard, div_le_iff₀ hcard,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun j _ ↦ hf j).trans_eq (by simp [mul_comm]))

/-- If `|b r - b' r| ≤ δ` for every row `r`, then `|rowMean b - rowMean b'| ≤ δ`. -/
theorem abs_rowMean_sub_le {m : ℕ} (hm : 0 < m) {b b' : Fin m → ℝ} {δ : ℝ}
    (hb : ∀ r, |b r - b' r| ≤ δ) : |rowMean b - rowMean b'| ≤ δ := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  rw [rowMean_eq_familyMean, rowMean_eq_familyMean]; exact abs_familyMean_sub_le hb

/-- Pointwise perturbation of capped expert scores `|ǎ_e - ǎ'_e| ≤ δ_a`. -/
theorem abs_cappedExpertScore_sub_le {ι : Type*} [Fintype ι] [Nonempty ι] {a a' : ι → ℝ}
    {δa : ℝ} (ha : ∀ j, |a j - a' j| ≤ δa) (e : ι) :
    |cappedExpertScore a e - cappedExpertScore a' e| ≤ δa := by
  rw [cappedExpertScore_def, cappedExpertScore_def]
  exact abs_min_sub_min_le (ha e) (abs_familyMean_sub_le ha)

/-- Perturbation of the capped family mean `|μ - μ'| ≤ δ_a`. -/
theorem abs_cappedFamilyMean_sub_le {ι : Type*} [Fintype ι] [Nonempty ι] {a a' : ι → ℝ}
    {δa : ℝ} (ha : ∀ j, |a j - a' j| ≤ δa) :
    |cappedFamilyMean a - cappedFamilyMean a'| ≤ δa := by
  rw [cappedFamilyMean_def, cappedFamilyMean_def]
  exact abs_familyMean_sub_le (abs_cappedExpertScore_sub_le ha)

private lemma abs_div_sub_div_le {x y x' y' A δ : ℝ} (hy : 0 < y) (hy' : 0 < y')
    (hx' : 0 ≤ x') (hApos : 0 < A) (hAy : A ≤ y) (hx : |x - x'| ≤ δ) (hy_err : |y - y'| ≤ δ) :
    |x / y - x' / y'| ≤ (δ / A) * (1 + x' / y') := by
  have hδ := (abs_nonneg _).trans hx; have hy_err' : |y' - y| ≤ δ := by rwa [abs_sub_comm]
  rw [show x / y - x' / y' = (x - x') / y + (x' / y') * ((y' - y) / y) by
    field_simp [hy.ne', hy'.ne']; ring]
  have h1 : |(x - x') / y + (x' / y') * ((y' - y) / y)| ≤ δ / y + (x' / y') * (δ / y) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_of_pos hy, abs_mul, abs_of_nonneg (div_nonneg hx' hy'.le),
      abs_div, abs_of_pos hy]; gcongr
  exact (h1.trans_eq (by ring : δ / y + (x' / y') * (δ / y) = (δ / y) * (1 + x' / y'))).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hδ hApos hAy)
      (add_nonneg zero_le_one (div_nonneg hx' hy'.le)))

/-- Pointwise perturbation of literal family factors: `|c_e - c̃_e| ≤ (δ_a / A) (1 + c̃_e)`. -/
theorem abs_familyFactorLiteral_sub_le {ι : Type*} [Fintype ι] [Nonempty ι] {a a' : ι → ℝ}
    {δa : ℝ} (ha : ∀ j, 0 < a j) (ha' : ∀ j, 0 < a' j) (hδ : ∀ j, |a j - a' j| ≤ δa) (e : ι) :
    |familyFactorLiteral a e - familyFactorLiteral a' e| ≤
      (δa / min (cappedFamilyMean a) (cappedFamilyMean a')) * (1 + familyFactorLiteral a' e) := by
  have hμ := cappedFamilyMean_pos ha; have hμ' := cappedFamilyMean_pos ha'
  rw [familyFactorLiteral_def, familyFactorLiteral_def]
  exact abs_div_sub_div_le hμ hμ' (cappedExpertScore_pos ha' e).le (lt_min hμ hμ')
    (min_le_left _ _) (abs_cappedExpertScore_sub_le hδ e) (abs_cappedFamilyMean_sub_le hδ)

/-- Family mean perturbation of literal family factors: `E⁻¹ ∑_e |c_e - c̃_e| ≤ 2 δ_a / A`. -/
theorem familyMean_abs_familyFactorLiteral_sub_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {a a' : ι → ℝ} {δa : ℝ} (ha : ∀ j, 0 < a j) (ha' : ∀ j, 0 < a' j)
    (hδ : ∀ j, |a j - a' j| ≤ δa) :
    familyMean (fun e ↦ |familyFactorLiteral a e - familyFactorLiteral a' e|) ≤
      2 * δa / min (cappedFamilyMean a) (cappedFamilyMean a') := by
  set A := min (cappedFamilyMean a) (cappedFamilyMean a')
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hle := familyMean_mono fun e ↦ abs_familyFactorLiteral_sub_le ha ha' hδ e
  have hmean : familyMean (fun e ↦ (δa / A) * (1 + familyFactorLiteral a' e)) =
      (δa / A) * (1 + familyMean (familyFactorLiteral a')) := by
    rw [familyMean_def, familyMean_def, ← Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]; field_simp [hcard.ne']
  rw [hmean, familyMean_familyFactorLiteral_eq_one ha'] at hle; exact hle.trans_eq (by ring)

private lemma cappedRowScore_eq_min_div {m : ℕ} (hm : 0 < m) {b : Fin m → ℝ}
    (hb : ∀ r, 0 < b r) (r : Fin m) :
    cappedRowScore b r = min (b r) (rowMean b) / rowMean b := by
  have hν : 0 < rowMean b := rowMean_pos hm hb
  rw [cappedRowScore_def, ← div_self hν.ne', min_div_div_right hν.le, min_comm]

private lemma abs_cappedRowScore_sub_le_of_le {m : ℕ} (hm : 0 < m) {b b' : Fin m → ℝ}
    (hb : ∀ r, 0 < b r) (hb' : ∀ r, 0 < b' r) {δb B : ℝ}
    (hδ : ∀ r, |b r - b' r| ≤ δb) (hBpos : 0 < B) (hB : B ≤ rowMean b) (r : Fin m) :
    |cappedRowScore b r - cappedRowScore b' r| ≤ 2 * δb / B := by
  have hν := rowMean_pos hm hb; have hν' := rowMean_pos hm hb'
  have hδnn : 0 ≤ δb := (abs_nonneg _).trans (hδ ⟨0, hm⟩)
  have hdiv := abs_div_sub_div_le hν hν' (le_min (hb' r).le hν'.le) hBpos hB
    (abs_min_sub_min_le (hδ r) (abs_rowMean_sub_le hm hδ)) (abs_rowMean_sub_le hm hδ)
  have hq' := (cappedRowScore_eq_min_div hm hb' r).symm.trans_le (cappedRowScore_le_one b' r)
  have hmul : (δb / B) * (1 + min (b' r) (rowMean b') / rowMean b') ≤ (δb / B) * (1 + 1) :=
    mul_le_mul_of_nonneg_left (add_le_add_right hq' 1) (div_nonneg hδnn hBpos.le)
  rw [cappedRowScore_eq_min_div hm hb r, cappedRowScore_eq_min_div hm hb' r]
  exact hdiv.trans (hmul.trans_eq (by ring))

/-- Pointwise perturbation of capped row scores:
`|q_{er} - q̃_{er}| ≤ 2 δ_b / min (rowMean b) (rowMean b')`. -/
theorem abs_cappedRowScore_sub_le {m : ℕ} (hm : 0 < m) {b b' : Fin m → ℝ}
    (hb : ∀ r, 0 < b r) (hb' : ∀ r, 0 < b' r) {δb : ℝ}
    (hδ : ∀ r, |b r - b' r| ≤ δb) (r : Fin m) :
    |cappedRowScore b r - cappedRowScore b' r| ≤ 2 * δb / min (rowMean b) (rowMean b') :=
  abs_cappedRowScore_sub_le_of_le hm hb hb' hδ
    (lt_min (rowMean_pos hm hb) (rowMean_pos hm hb')) (min_le_left _ _) r

private lemma abs_rowFactor_sub_le_of_le {m : ℕ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)
    {b b' : Fin m → ℝ} (hb : ∀ r, 0 < b r) (hb' : ∀ r, 0 < b' r) {δb B : ℝ}
    (hδ : ∀ r, |b r - b' r| ≤ δb) (hBpos : 0 < B) (hB : B ≤ rowMean b) (r : Fin m) :
    |rowFactor lam b r - rowFactor lam b' r| ≤ 2 * lam * δb / B := by
  rw [rowFactor_def, rowFactor_def, show 1 + lam * (cappedRowScore b r - 1) -
      (1 + lam * (cappedRowScore b' r - 1)) = lam * (cappedRowScore b r - cappedRowScore b' r)
      by ring, abs_mul, abs_of_nonneg hlam]
  exact (mul_le_mul_of_nonneg_left
    (abs_cappedRowScore_sub_le_of_le hm hb hb' hδ hBpos hB r) hlam).trans_eq (by ring)

/-- Pointwise perturbation of row factors:
`|h_{er} - h̃_{er}| ≤ 2 λ δ_b / min (rowMean b) (rowMean b')`. -/
theorem abs_rowFactor_sub_le {m : ℕ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)
    {b b' : Fin m → ℝ} (hb : ∀ r, 0 < b r) (hb' : ∀ r, 0 < b' r) {δb : ℝ}
    (hδ : ∀ r, |b r - b' r| ≤ δb) (r : Fin m) :
    |rowFactor lam b r - rowFactor lam b' r| ≤
      2 * lam * δb / min (rowMean b) (rowMean b') :=
  abs_rowFactor_sub_le_of_le hm hlam hb hb' hδ
    (lt_min (rowMean_pos hm hb) (rowMean_pos hm hb')) (min_le_left _ _) r

private lemma norm_rowFactor_sub_le_of_le {m : ℕ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)
    {b b' : Fin m → ℝ} (hb : ∀ r, 0 < b r) (hb' : ∀ r, 0 < b' r) {δb B : ℝ}
    (hδ : ∀ r, |b r - b' r| ≤ δb) (hBpos : 0 < B) (hB : B ≤ rowMean b) :
    ‖rowFactor lam b - rowFactor lam b'‖ ≤ 2 * lam * δb / B := by
  rw [pi_norm_le_iff_of_nonneg (div_nonneg (mul_nonneg (mul_nonneg two_pos.le hlam)
    ((abs_nonneg _).trans (hδ ⟨0, hm⟩))) hBpos.le)]
  exact fun r ↦ by
    simpa [Real.norm_eq_abs] using abs_rowFactor_sub_le_of_le hm hlam hb hb' hδ hBpos hB r

/-- `L^∞` perturbation of row factor vectors:
`‖h_e - h̃_e‖_∞ ≤ 2 λ δ_b / min (rowMean b) (rowMean b')`. -/
theorem norm_rowFactor_sub_le {m : ℕ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)
    {b b' : Fin m → ℝ} (hb : ∀ r, 0 < b r) (hb' : ∀ r, 0 < b' r) {δb : ℝ}
    (hδ : ∀ r, |b r - b' r| ≤ δb) :
    ‖rowFactor lam b - rowFactor lam b'‖ ≤ 2 * lam * δb / min (rowMean b) (rowMean b') :=
  norm_rowFactor_sub_le_of_le hm hlam hb hb' hδ
    (lt_min (rowMean_pos hm hb) (rowMean_pos hm hb')) (min_le_left _ _)

/-- Combined normalization and perturbation bounds for arbitrary score arrays satisfying the
`ε_score` lower bound. -/
theorem lem_cth_normalization_of_bounds {ι : Type*} [Fintype ι] [Nonempty ι] {m : ℕ}
    (hm : 0 < m) {εScore lam δa δb : ℝ} (hε : 0 < εScore)
    (hE : (Fintype.card ι : ℝ) * εScore ≤ 1) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {a a' : ι → ℝ} (ha : ∀ e, εScore ≤ a e) (ha' : ∀ e, εScore ≤ a' e)
    {b b' : ι → Fin m → ℝ} (hb : ∀ e r, εScore ≤ b e r) (hb' : ∀ e r, εScore ≤ b' e r)
    (hδa : ∀ e, |a e - a' e| ≤ δa) (hδb : ∀ e r, |b e r - b' e r| ≤ δb) :
    let c := familyFactor εScore a; let c' := familyFactor εScore a'
    let q := fun e ↦ cappedRowScore (b e); let q' := fun e ↦ cappedRowScore (b' e)
    let h := fun e ↦ rowFactor lam (b e); let h' := fun e ↦ rowFactor lam (b' e)
    let A := min (cappedFamilyMean a) (cappedFamilyMean a')
    let B := Finset.univ.inf' Finset.univ_nonempty fun e ↦ min (rowMean (b e)) (rowMean (b' e))
    (familyMean c = 1 ∧ familyMean c' = 1) ∧ (∀ e, 0 < c e ∧ 0 < c' e) ∧
    (∀ e r, 0 < q e r ∧ q e r ≤ 1 ∧ 0 < q' e r ∧ q' e r ≤ 1) ∧
    (∀ e r, 0 < h e r ∧ h e r ≤ 1 ∧ 0 < h' e r ∧ h' e r ≤ 1) ∧
    (εScore ≤ A ∧ εScore ≤ B) ∧ (∀ e, |c e - c' e| ≤ (δa / A) * (1 + c' e)) ∧
    familyMean (fun e ↦ |c e - c' e|) ≤ 2 * δa / A ∧
    (∀ e r, |q e r - q' e r| ≤ 2 * δb / B) ∧ (∀ e r, |h e r - h' e r| ≤ 2 * lam * δb / B) ∧
    (∀ e, ‖h e - h' e‖ ≤ 2 * lam * δb / B) := by
  intro c c' q q' h h' A B
  have haP (e) := hε.trans_le (ha e); have haP' (e) := hε.trans_le (ha' e)
  have hbP (e r) := hε.trans_le (hb e r); have hbP' (e r) := hε.trans_le (hb' e r)
  have hA := le_min (epsScore_le_cappedFamilyMean ha) (epsScore_le_cappedFamilyMean ha')
  have hB : εScore ≤ B := Finset.le_inf' Finset.univ_nonempty _ fun e _ ↦
    le_min (le_rowMean hm (hb e)) (le_rowMean hm (hb' e))
  have hBp := hε.trans_le hB
  have hce (e) : c e = familyFactorLiteral a e := familyFactor_eq_literal hε hE ha e
  have hce' (e) : c' e = familyFactorLiteral a' e := familyFactor_eq_literal hε hE ha' e
  have hBl (e) : B ≤ rowMean (b e) :=
    (Finset.inf'_le (f := _) (Finset.mem_univ e)).trans (min_le_left _ _)
  refine ⟨⟨familyMean_familyFactor_eq_one hε hE ha, familyMean_familyFactor_eq_one hε hE ha'⟩,
    fun e ↦ ⟨familyFactor_pos hε haP e, familyFactor_pos hε haP' e⟩,
    fun e r ↦ ⟨cappedRowScore_pos hm (hbP e) r, cappedRowScore_le_one _ _,
      cappedRowScore_pos hm (hbP' e) r, cappedRowScore_le_one _ _⟩,
    fun e r ↦ ⟨rowFactor_pos hm hlam1 (hbP e) r, rowFactor_le_one hlam0 _ _,
      rowFactor_pos hm hlam1 (hbP' e) r, rowFactor_le_one hlam0 _ _⟩, ⟨hA, hB⟩,
    fun e ↦ by rw [hce e, hce' e]; exact abs_familyFactorLiteral_sub_le haP haP' hδa e, ?_,
    fun e r ↦ abs_cappedRowScore_sub_le_of_le hm (hbP e) (hbP' e) (hδb e) hBp (hBl e) r,
    fun e r ↦ abs_rowFactor_sub_le_of_le hm hlam0 (hbP e) (hbP' e) (hδb e) hBp (hBl e) r,
    fun e ↦ norm_rowFactor_sub_le_of_le hm hlam0 (hbP e) (hbP' e) (hδb e) hBp (hBl e)⟩
  simp_rw [hce, hce']; exact familyMean_abs_familyFactorLiteral_sub_le haP haP' hδa

/-- Normalization and perturbation bounds for two expert families `(O, G)` and `(O', G')` using
the exact supremum score discrepancies `δ_a` and `δ_b`. -/
theorem lem_cth_normalization {E m n : ℕ} (hEpos : 0 < E) (hm : 0 < m)
    {εCos εScore lam : ℝ} (hεCos : 0 < εCos) (hεScore : 0 < εScore)
    (hE : (E : ℝ) * εScore ≤ 1) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (O G O' G' : Fin E → Matrix (Fin m) (Fin n) ℝ) :
    let a : Fin E → ℝ := fun e ↦ expertScore εCos εScore (O e) (G e)
    let a' : Fin E → ℝ := fun e ↦ expertScore εCos εScore (O' e) (G' e)
    let b : Fin E → Fin m → ℝ := fun e r ↦ rowScore εCos εScore (O e) (G e) r
    let b' : Fin E → Fin m → ℝ := fun e r ↦ rowScore εCos εScore (O' e) (G' e) r
    let c := familyFactor εScore a; let c' := familyFactor εScore a'
    let q := fun e ↦ cappedRowScore (b e); let q' := fun e ↦ cappedRowScore (b' e)
    let h := fun e ↦ rowFactor lam (b e); let h' := fun e ↦ rowFactor lam (b' e)
    let δa : ℝ := Finset.univ.sup' ⟨⟨0, hEpos⟩, Finset.mem_univ _⟩ fun e ↦ |a e - a' e|
    let δb : ℝ := Finset.univ.sup' ⟨⟨0, hEpos⟩, Finset.mem_univ _⟩ fun e ↦
      Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun r ↦ |b e r - b' e r|
    let A := min (cappedFamilyMean a) (cappedFamilyMean a')
    let B := Finset.univ.inf' ⟨⟨0, hEpos⟩, Finset.mem_univ _⟩
      fun e ↦ min (rowMean (b e)) (rowMean (b' e))
    (familyMean c = 1 ∧ familyMean c' = 1) ∧ (∀ e, 0 < c e ∧ 0 < c' e) ∧
    (∀ e r, 0 < q e r ∧ q e r ≤ 1 ∧ 0 < q' e r ∧ q' e r ≤ 1) ∧
    (∀ e r, 0 < h e r ∧ h e r ≤ 1 ∧ 0 < h' e r ∧ h' e r ≤ 1) ∧
    (εScore ≤ A ∧ εScore ≤ B) ∧ (∀ e, |c e - c' e| ≤ (δa / A) * (1 + c' e)) ∧
    familyMean (fun e ↦ |c e - c' e|) ≤ 2 * δa / A ∧
    (∀ e r, |q e r - q' e r| ≤ 2 * δb / B) ∧ (∀ e r, |h e r - h' e r| ≤ 2 * lam * δb / B) ∧
    (∀ e, ‖h e - h' e‖ ≤ 2 * lam * δb / B) ∧
    (∀ e, a e < 1 + εScore ∧ a' e < 1 + εScore) := by
  have : Nonempty (Fin E) := Fin.pos_iff_nonempty.mp hEpos
  intro a a' b b' c c' q q' h h' δa δb A B
  have hδa (e) : |a e - a' e| ≤ δa :=
    Finset.le_sup' (f := fun j ↦ |a j - a' j|) (Finset.mem_univ e)
  have hδb (e r) : |b e r - b' e r| ≤ δb :=
    (Finset.le_sup' (f := fun r' ↦ |b e r' - b' e r'|) (Finset.mem_univ r)).trans
      (Finset.le_sup' (f := fun j ↦ Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
        fun r' ↦ |b j r' - b' j r'|) (Finset.mem_univ e))
  rcases lem_cth_normalization_of_bounds hm hεScore (by simpa using hE) hlam0 hlam1
    (fun e ↦ epsScore_le_expertScore _ _ _ _) (fun e ↦ epsScore_le_expertScore _ _ _ _)
    (fun e r ↦ epsScore_le_rowScore _ _ _ _ r) (fun e r ↦ epsScore_le_rowScore _ _ _ _ r)
    hδa hδb with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, fun e ↦
    ⟨expertScore_lt_one_add hεCos _ _ _, expertScore_lt_one_add hεCos _ _ _⟩⟩

end Normalization

end Papers.arxiv_2610_04140
