module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deniz Akkaya, Emre Can Yayla, Buse Şen,
   Mustafa Ç. Pınar, "Sparsity Regularized and Robust Mean Variance Portfolio Selection Under
   Ellipsoidal Uncertainty", arXiv:2609.11749, https://arxiv.org/abs/2609.11749. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_11749.Formulation

/-!
# Spectral Bounds, Standing Assumptions, Fenchel Duality, and Sharpe Ratios

This module formalizes the spectral eigenvalue bounds for positive-definite covariance matrices,
Assumptions 1 and 2 (`\label{assum:targetwealth}` and `\label{assump:feas}`), the Fenchel
quadratic maximization identity (Lemma 1 `\label{lem:Fenchel}`), and the subproblem Sharpe-ratio
monotonicity bounds (Remarks 2 and 3 `\label{rem:stillposdiag}` and `\label{rem:feasall}`) of
*Sparsity Regularized and Robust Mean Variance Portfolio Selection Under Ellipsoidal Uncertainty*
(`arXiv:2609.11749`).

## Main declarations

* `Papers.arxiv_2609_11749.minSingVal`, `Papers.arxiv_2609_11749.spectralNorm`: smallest
  and largest singular values `s_N(D)` and `s_1(D) = ‖D‖₂` of a positive-definite symmetric
  matrix `D`.
* `Papers.arxiv_2609_11749.minSingVal_mul_l2Sq_le_dotProduct`,
  `Papers.arxiv_2609_11749.dotProduct_le_spectralNorm_mul_l2Sq`: Rayleigh quotient bounds
  `s_N(D) ‖x‖₂² ≤ xᵀ D x ≤ ‖D‖₂ ‖x‖₂²`.
* `Papers.arxiv_2609_11749.TargetWealthAssumption`,
  `Papers.arxiv_2609_11749.FeasibilityAssumption`: standing Assumptions 1 and 2.
* `Papers.arxiv_2609_11749.sharpeRatio`, `Papers.arxiv_2609_11749.subproblemSharpeRatio`:
  maximal achievable Sharpe ratio `H = √(𝔯ᵀ D⁻¹ 𝔯)` and subproblem Sharpe ratio `H_ω`.
* `Papers.arxiv_2609_11749.fenchel_quad_max`: Lemma 1.
* `Papers.arxiv_2609_11749.subproblemSharpeRatio_ge_entry`,
  `Papers.arxiv_2609_11749.subproblemSharpeRatio_gt_gamma`,
  `Papers.arxiv_2609_11749.min_subproblemSharpeRatio_eq`: Remarks 2 and 3.

## Source correspondence

* Section 2 (line 151) and Section 3 (`\label{theory1}`, lines 231–306) of
  `main.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_11749

open Matrix Finset

section SpectralBounds

lemma l2NormSq_eq_sum_repr {N : ℕ} {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    (x : Fin N → ℝ) :
    ∑ i : Fin N, (x i) ^ 2 =
      ∑ i : Fin N, (hD.isHermitian.eigenvectorBasis.repr (WithLp.toLp 2 x) i) ^ 2 := by
  let b := hD.isHermitian.eigenvectorBasis
  let v : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 x
  have h1 : ∑ i : Fin N, (x i) ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [v, Real.norm_eq_abs, sq_abs]
  have h2 : ‖b.repr v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [b.repr.norm_map]
  have h3 : ‖b.repr v‖ ^ 2 = ∑ i : Fin N, (b.repr v i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  linarith

lemma quadraticForm_eq_sum_eigenvalues {N : ℕ} {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    (x : Fin N → ℝ) :
    dotProduct x (D *ᵥ x) =
      ∑ i : Fin N, hD.isHermitian.eigenvalues i *
        (hD.isHermitian.eigenvectorBasis.repr (WithLp.toLp 2 x) i) ^ 2 := by
  let b := hD.isHermitian.eigenvectorBasis
  let v : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 x
  have hinner : dotProduct x (D *ᵥ x) = inner ℝ v (Matrix.toEuclideanLin D v) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [v, star_trivial, dotProduct_comm]
  rw [hinner]
  have hv : v = ∑ i : Fin N, b.repr v i • b i := (b.sum_repr v).symm
  conv_lhs => rw [hv]
  simp only [map_sum, LinearMap.map_smul, sum_inner, inner_sum, inner_smul_left,
    starRingEnd_apply, star_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmul : Matrix.toEuclideanLin D (b i) = hD.isHermitian.eigenvalues i • b i := by
    ext j
    exact congrFun (hD.isHermitian.mulVec_eigenvectorBasis i) j
  rw [hmul]
  simp only [inner_smul_right]
  rw [Finset.sum_eq_single i]
  · rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i]
    ring
  · intro j _ hji
    rw [b.orthonormal.2 hji]
    ring
  · intro hi
    exact absurd (Finset.mem_univ i) hi

lemma sq_norm_le_l2Sq {N : ℕ} (x : Fin N → ℝ) : ‖x‖ ^ 2 ≤ ∑ i : Fin N, (x i) ^ 2 := by
  by_cases hN : N = 0
  · subst hN
    rw [Subsingleton.elim x 0]
    simp
  have : Nonempty (Fin N) := ⟨⟨0, Nat.pos_of_ne_zero hN⟩⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i ↦ |x i|) Finset.univ_nonempty
  have hnorm : ‖x‖ = |x i| := by
    refine le_antisymm ?_ (by simpa using norm_le_pi_norm x i)
    rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
    intro j
    simpa using hi j (Finset.mem_univ j)
  rw [hnorm, sq_abs]
  exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)

lemma l2Sq_le_card_mul_sq_norm {N : ℕ} (x : Fin N → ℝ) :
    ∑ i : Fin N, (x i) ^ 2 ≤ (N : ℝ) * ‖x‖ ^ 2 := by
  calc
    ∑ i : Fin N, (x i) ^ 2 ≤ ∑ _i : Fin N, ‖x‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← sq_abs]
      exact sq_le_sq.mpr (by simpa [abs_of_nonneg (norm_nonneg x)] using norm_le_pi_norm x i)
    _ = (N : ℝ) * ‖x‖ ^ 2 := by simp

variable {N : ℕ} [NeZero N]

/-- Smallest singular value `s_N(D)` of a positive-definite real symmetric matrix `D`, defined as
the last entry of the decreasing eigenvalue list `hD.isHermitian.eigenvalues₀`. -/
noncomputable def minSingVal {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef) : ℝ :=
  hD.isHermitian.eigenvalues₀
    ⟨N - 1, by rw [Fintype.card_fin]; exact Nat.sub_lt (NeZero.pos N) zero_lt_one⟩

/-- Spectral norm `‖D‖₂ = s_1(D)` of a positive-definite real symmetric matrix `D`, defined as
the first entry of the decreasing eigenvalue list `hD.isHermitian.eigenvalues₀`. -/
noncomputable def spectralNorm {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef) : ℝ :=
  hD.isHermitian.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact NeZero.pos N⟩

lemma minSingVal_pos {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef) : 0 < minSingVal hD := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))
  have heq : hD.isHermitian.eigenvalues
      (e ⟨N - 1, by rw [Fintype.card_fin]; exact Nat.sub_lt (NeZero.pos N) zero_lt_one⟩) =
      minSingVal hD := by
    simp [minSingVal, Matrix.IsHermitian.eigenvalues, e]
  rw [← heq]
  exact hD.eigenvalues_pos _

lemma spectralNorm_pos {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef) : 0 < spectralNorm hD := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))
  have heq : hD.isHermitian.eigenvalues
      (e ⟨0, by rw [Fintype.card_fin]; exact NeZero.pos N⟩) = spectralNorm hD := by
    simp [spectralNorm, Matrix.IsHermitian.eigenvalues, e]
  rw [← heq]
  exact hD.eigenvalues_pos _

lemma minSingVal_le_eigenvalues {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef) (i : Fin N) :
    minSingVal hD ≤ hD.isHermitian.eigenvalues i := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))
  have hi : hD.isHermitian.eigenvalues i = hD.isHermitian.eigenvalues₀ (e.symm i) := by
    simp [Matrix.IsHermitian.eigenvalues, e]
  rw [hi]
  apply hD.isHermitian.eigenvalues₀_antitone
  have hlt : (e.symm i : ℕ) < N := by
    simpa [Fintype.card_fin] using (e.symm i).isLt
  change (e.symm i : ℕ) ≤ N - 1
  omega

lemma eigenvalues_le_spectralNorm {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef) (i : Fin N) :
    hD.isHermitian.eigenvalues i ≤ spectralNorm hD := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))
  have hi : hD.isHermitian.eigenvalues i = hD.isHermitian.eigenvalues₀ (e.symm i) := by
    simp [Matrix.IsHermitian.eigenvalues, e]
  rw [hi]
  apply hD.isHermitian.eigenvalues₀_antitone
  exact Nat.zero_le _

/-- Lower Rayleigh-quotient bound `s_N(D) ‖x‖₂² ≤ xᵀ D x` for a positive-definite real symmetric
matrix `D` in dimension `N ≥ 1`. -/
theorem minSingVal_mul_l2Sq_le_dotProduct {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    (x : Fin N → ℝ) :
    minSingVal hD * (∑ i : Fin N, (x i) ^ 2) ≤ dotProduct x (D *ᵥ x) := by
  rw [quadraticForm_eq_sum_eigenvalues hD, l2NormSq_eq_sum_repr hD, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact mul_le_mul_of_nonneg_right (minSingVal_le_eigenvalues hD i) (sq_nonneg _)

/-- Upper Rayleigh-quotient bound `xᵀ D x ≤ ‖D‖₂ ‖x‖₂²` for a positive-definite real symmetric
matrix `D` in dimension `N ≥ 1`. -/
theorem dotProduct_le_spectralNorm_mul_l2Sq {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    (x : Fin N → ℝ) :
    dotProduct x (D *ᵥ x) ≤ spectralNorm hD * (∑ i : Fin N, (x i) ^ 2) := by
  rw [quadraticForm_eq_sum_eigenvalues hD, l2NormSq_eq_sum_repr hD, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact mul_le_mul_of_nonneg_right (eigenvalues_le_spectralNorm hD i) (sq_nonneg _)

end SpectralBounds

section AssumptionsAndSharpe

variable {N : ℕ}

/-- Target-wealth assumption asserting that the target return `r̄` strictly exceeds the risk-free
period return `r_c` (so `𝔯̄ = r̄ - r_c > 0`). -/
def TargetWealthAssumption (rBar rC : ℝ) : Prop :=
  rC < rBar

lemma TargetWealthAssumption.excessTarget_pos {rBar rC : ℝ} (h : TargetWealthAssumption rBar rC) :
    0 < excessTarget rBar rC := sub_pos.mpr h

/-- Individual-asset feasibility assumption: `γ > 0` and the excess return-to-volatility ratio
`|𝔯[i]| / √(D[i,i])` strictly exceeds `γ` for every asset `i`. -/
def FeasibilityAssumption (D : Matrix (Fin N) (Fin N) ℝ) (rC : ℝ) (rHat : Fin N → ℝ)
    (γ : ℝ) : Prop :=
  0 < γ ∧ ∀ i : Fin N, γ < |excessReturn rHat rC i| / Real.sqrt (D i i)

lemma FeasibilityAssumption.gamma_pos {D : Matrix (Fin N) (Fin N) ℝ} {rC : ℝ}
    {rHat : Fin N → ℝ} {γ : ℝ} (h : FeasibilityAssumption D rC rHat γ) : 0 < γ := h.1

lemma FeasibilityAssumption.gamma_mul_sqrt_lt {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    {rC : ℝ} {rHat : Fin N → ℝ} {γ : ℝ} (h : FeasibilityAssumption D rC rHat γ) (i : Fin N) :
    γ * Real.sqrt (D i i) < |excessReturn rHat rC i| := by
  have hsqrt : 0 < Real.sqrt (D i i) := Real.sqrt_pos.mpr (hD.diag_pos)
  exact (lt_div_iff₀ hsqrt).mp (h.2 i)

lemma FeasibilityAssumption.excessReturn_ne_zero {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    {rC : ℝ} {rHat : Fin N → ℝ} {γ : ℝ} (h : FeasibilityAssumption D rC rHat γ) (i : Fin N) :
    excessReturn rHat rC i ≠ 0 := by
  have hgt := h.gamma_mul_sqrt_lt hD i
  have hnn : 0 ≤ γ * Real.sqrt (D i i) := mul_nonneg h.1.le (Real.sqrt_nonneg _)
  exact abs_pos.mp (lt_of_le_of_lt hnn hgt)

/-- Inheritance of `FeasibilityAssumption` by every principal submatrix and subvector indexed by
`ω : Finset (Fin N)`. -/
theorem feasibilityAssumption_submat {D : Matrix (Fin N) (Fin N) ℝ} {rC : ℝ}
    {rHat : Fin N → ℝ} {γ : ℝ} (h : FeasibilityAssumption D rC rHat γ) (ω : Finset (Fin N)) :
    FeasibilityAssumption (submat ω D) rC (subvec ω rHat) γ := by
  refine ⟨h.1, fun k ↦ ?_⟩
  change γ < |excessReturn rHat rC (supportEmb ω k)| /
    Real.sqrt (D (supportEmb ω k) (supportEmb ω k))
  exact h.2 (supportEmb ω k)

/-- Maximal achievable Sharpe ratio `H := √(𝔯ᵀ D⁻¹ 𝔯)` in the market. -/
noncomputable def sharpeRatio (D : Matrix (Fin N) (Fin N) ℝ) (rC : ℝ) (rHat : Fin N → ℝ) : ℝ :=
  matNorm D⁻¹ (excessReturn rHat rC)

/-- Subproblem Sharpe ratio `H_ω := √(𝔯_ωᵀ D_ω⁻¹ 𝔯_ω)` restricted to support `ω`. -/
noncomputable def subproblemSharpeRatio (D : Matrix (Fin N) (Fin N) ℝ) (rC : ℝ)
    (rHat : Fin N → ℝ) (ω : Finset (Fin N)) : ℝ :=
  matNorm (submat ω D)⁻¹ (subvec ω (excessReturn rHat rC))

/-- Fenchel quadratic duality identity for a positive-definite matrix `D`:
`vᵀ D⁻¹ v = max_{u ∈ ℝ^N} {2 uᵀ v - uᵀ D u}`, uniquely attained at `u = D⁻¹ v`. -/
theorem fenchel_quad_max {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef) (v : Fin N → ℝ) :
    (∀ u : Fin N → ℝ, 2 * dotProduct u v - dotProduct u (D *ᵥ u) ≤ dotProduct v (D⁻¹ *ᵥ v)) ∧
      2 * dotProduct (D⁻¹ *ᵥ v) v - dotProduct (D⁻¹ *ᵥ v) (D *ᵥ (D⁻¹ *ᵥ v)) =
        dotProduct v (D⁻¹ *ᵥ v) := by
  have : Invertible D := hD.isUnit.invertible
  have hid : ∀ u : Fin N → ℝ,
      2 * dotProduct u v - dotProduct u (D *ᵥ u) =
        dotProduct v (D⁻¹ *ᵥ v) -
          dotProduct (u - D⁻¹ *ᵥ v) (D *ᵥ (u - D⁻¹ *ᵥ v)) := by
    intro u
    let w := u - D⁻¹ *ᵥ v
    have hdiff : u = w + D⁻¹ *ᵥ v := (sub_add_cancel u _).symm
    have h1 : dotProduct w (D *ᵥ (D⁻¹ *ᵥ v)) = dotProduct w v := by
      rw [Matrix.mulVec_mulVec, mul_inv_of_invertible, one_mulVec]
    have h2 : dotProduct (D⁻¹ *ᵥ v) (D *ᵥ (D⁻¹ *ᵥ v)) = dotProduct v (D⁻¹ *ᵥ v) := by
      rw [Matrix.mulVec_mulVec, mul_inv_of_invertible, one_mulVec, dotProduct_comm]
    calc
      2 * dotProduct u v - dotProduct u (D *ᵥ u)
        = 2 * dotProduct (w + D⁻¹ *ᵥ v) v -
            dotProduct (w + D⁻¹ *ᵥ v) (D *ᵥ (w + D⁻¹ *ᵥ v)) := by rw [← hdiff]
      _ = 2 * (dotProduct w v + dotProduct (D⁻¹ *ᵥ v) v) -
            (dotProduct w (D *ᵥ w) + 2 * dotProduct w (D *ᵥ (D⁻¹ *ᵥ v)) +
              dotProduct (D⁻¹ *ᵥ v) (D *ᵥ (D⁻¹ *ᵥ v))) := by
          rw [add_dotProduct, dotProduct_mulVec_expand hD]
      _ = dotProduct v (D⁻¹ *ᵥ v) - dotProduct w (D *ᵥ w) := by
          rw [h1, h2, dotProduct_comm (D⁻¹ *ᵥ v) v]
          ring
  refine ⟨fun u ↦ ?_, ?_⟩
  · rw [hid u]
    have hnn := hD.posSemidef.dotProduct_mulVec_nonneg (u - D⁻¹ *ᵥ v)
    rw [star_trivial] at hnn
    linarith
  · rw [hid (D⁻¹ *ᵥ v), sub_self, mulVec_zero, dotProduct_zero, sub_zero]

/-- Monotonicity lower bound on the subproblem Sharpe ratio: for any positive-definite `D` and
index `i ∈ ω`, `|𝔯[i]| / √(D[i,i]) ≤ H_ω`. -/
theorem subproblemSharpeRatio_ge_entry {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    (rC : ℝ) (rHat : Fin N → ℝ) {ω : Finset (Fin N)} {i : Fin N} (hi : i ∈ ω) :
    |excessReturn rHat rC i| / Real.sqrt (D i i) ≤ subproblemSharpeRatio D rC rHat ω := by
  obtain ⟨k, rfl⟩ := mem_range_supportEmb.mpr hi
  have hDω : (submat ω D).PosDef := posDef_submat hD ω
  have hdiag : 0 < submat ω D k k := hDω.diag_pos
  let v := subvec ω (excessReturn rHat rC)
  let t : ℝ := v k / submat ω D k k
  let u : Fin ω.card → ℝ := Pi.single k t
  have hfen := (fenchel_quad_max hDω v).1 u
  have hdot : dotProduct u v = t * v k := by
    classical
    simp [u, dotProduct, Pi.single_apply]
  have hquad : dotProduct u (submat ω D *ᵥ u) = t ^ 2 * submat ω D k k := by
    classical
    simp only [u, dotProduct, mulVec, Pi.single_apply, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  rw [hdot, hquad] at hfen
  have hval : 2 * (t * v k) - t ^ 2 * submat ω D k k = v k ^ 2 / submat ω D k k := by
    dsimp only [t]
    field_simp [hdiag.ne']
    ring
  rw [hval] at hfen
  have hsq : (|v k| / Real.sqrt (submat ω D k k)) ^ 2 ≤
      subproblemSharpeRatio D rC rHat ω ^ 2 := by
    rw [div_pow, sq_abs, Real.sq_sqrt hdiag.le, subproblemSharpeRatio,
      matNorm_sq (posDef_inv hDω)]
    exact hfen
  have hlhs : 0 ≤ |v k| / Real.sqrt (submat ω D k k) :=
    div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have hrhs : 0 ≤ subproblemSharpeRatio D rC rHat ω := matNorm_nonneg _ _
  have hcmp : |v k| / Real.sqrt (submat ω D k k) ≤ subproblemSharpeRatio D rC rHat ω := by
    nlinarith
  simpa [v, subvec_apply, submat_apply] using hcmp

/-- Strict subproblem Sharpe-ratio bound: for positive-definite `D` and `FeasibilityAssumption`,
`γ < H_ω` holds for every nonempty support `ω : Finset (Fin N)`. -/
theorem subproblemSharpeRatio_gt_gamma {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    {rC : ℝ} {rHat : Fin N → ℝ} {γ : ℝ} (hfeas : FeasibilityAssumption D rC rHat γ)
    {ω : Finset (Fin N)} (hω : ω.Nonempty) :
    γ < subproblemSharpeRatio D rC rHat ω := by
  obtain ⟨i, hi⟩ := hω
  exact lt_of_lt_of_le (hfeas.2 i) (subproblemSharpeRatio_ge_entry hD rC rHat hi)

lemma subproblemSharpeRatio_singleton {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    (rC : ℝ) (rHat : Fin N → ℝ) (i : Fin N) :
    subproblemSharpeRatio D rC rHat {i} = |excessReturn rHat rC i| / Real.sqrt (D i i) := by
  have hge := subproblemSharpeRatio_ge_entry hD rC rHat (Finset.mem_singleton_self i)
  have hD1 : (submat ({i} : Finset (Fin N)) D).PosDef := posDef_submat hD {i}
  have hdiag : 0 < D i i := hD.diag_pos
  let k0 : Fin ({i} : Finset (Fin N)).card := ⟨0, by simp⟩
  have hk0_eq : ∀ k : Fin ({i} : Finset (Fin N)).card, k = k0 := by
    intro k
    ext
    have hlt : (k : ℕ) < 1 := by simpa using k.isLt
    change (k : ℕ) = 0
    omega
  have hemb0 : supportEmb ({i} : Finset (Fin N)) k0 = i := by
    have hmem : supportEmb ({i} : Finset (Fin N)) k0 ∈ ({i} : Finset (Fin N)) :=
      mem_range_supportEmb.mp ⟨k0, rfl⟩
    exact Finset.mem_singleton.mp hmem
  let v := subvec ({i} : Finset (Fin N)) (excessReturn rHat rC)
  let u0 := (submat ({i} : Finset (Fin N)) D)⁻¹ *ᵥ v
  have hmax := (fenchel_quad_max hD1 v).2
  have hdot : dotProduct u0 v = u0 k0 * v k0 := by
    simp only [dotProduct]
    rw [Finset.sum_eq_single k0]
    · intro k _ hk
      exact absurd (hk0_eq k) hk
    · intro hk
      exact absurd (Finset.mem_univ k0) hk
  have hquad : dotProduct u0 (submat ({i} : Finset (Fin N)) D *ᵥ u0) =
      u0 k0 ^ 2 * D i i := by
    simp only [dotProduct, mulVec]
    rw [Finset.sum_eq_single k0, Finset.sum_eq_single k0]
    · simp only [submat_apply, hemb0]
      ring
    · intro k _ hk
      exact absurd (hk0_eq k) hk
    · intro hk
      exact absurd (Finset.mem_univ k0) hk
    · intro k _ hk
      exact absurd (hk0_eq k) hk
    · intro hk
      exact absurd (Finset.mem_univ k0) hk
  have hv0 : v k0 = excessReturn rHat rC i := by
    simp [v, subvec_apply, hemb0]
  have hbound : 2 * (u0 k0 * v k0) - u0 k0 ^ 2 * D i i ≤
      (|excessReturn rHat rC i| / Real.sqrt (D i i)) ^ 2 := by
    rw [div_pow, sq_abs, Real.sq_sqrt hdiag.le, hv0]
    have hsq : 0 ≤ (u0 k0 * D i i - excessReturn rHat rC i) ^ 2 := sq_nonneg _
    have hdiv : 0 ≤ (u0 k0 * D i i - excessReturn rHat rC i) ^ 2 / D i i :=
      div_nonneg hsq hdiag.le
    have hid : excessReturn rHat rC i ^ 2 / D i i -
        (2 * (u0 k0 * excessReturn rHat rC i) - u0 k0 ^ 2 * D i i) =
        (u0 k0 * D i i - excessReturn rHat rC i) ^ 2 / D i i := by
      field_simp [hdiag.ne']
      ring
    linarith
  have hle_sq : subproblemSharpeRatio D rC rHat {i} ^ 2 ≤
      (|excessReturn rHat rC i| / Real.sqrt (D i i)) ^ 2 := by
    rw [subproblemSharpeRatio, matNorm_sq (posDef_inv hD1), ← hmax, hdot, hquad]
    exact hbound
  have hlhs : 0 ≤ subproblemSharpeRatio D rC rHat {i} := matNorm_nonneg _ _
  have hrhs : 0 ≤ |excessReturn rHat rC i| / Real.sqrt (D i i) :=
    div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  nlinarith

/-- Singleton minimization of the subproblem Sharpe ratio: for positive-definite `D` in dimension
`N ≥ 1`, `min_{ω ≠ ∅} H_ω = min_i |𝔯[i]| / √(D[i,i])`. -/
theorem min_subproblemSharpeRatio_eq [NeZero N] {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    (rC : ℝ) (rHat : Fin N → ℝ) :
    Finset.inf' (Finset.univ.filter Finset.Nonempty)
      ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.univ_nonempty⟩⟩
      (subproblemSharpeRatio D rC rHat) =
      Finset.inf' Finset.univ Finset.univ_nonempty
        (fun i : Fin N ↦ |excessReturn rHat rC i| / Real.sqrt (D i i)) := by
  apply le_antisymm
  · rw [Finset.le_inf'_iff]
    intro i _
    rw [← subproblemSharpeRatio_singleton hD]
    exact Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.singleton_nonempty i⟩)
  · obtain ⟨ω, hω, hmin⟩ := Finset.exists_mem_eq_inf'
      (⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.univ_nonempty⟩⟩)
      (subproblemSharpeRatio D rC rHat)
    rw [hmin]
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hω).2
    exact le_trans (Finset.inf'_le _ (Finset.mem_univ i))
      (subproblemSharpeRatio_ge_entry hD rC rHat hi)

lemma subproblemSharpeRatio_le_sharpeRatio {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    (rC : ℝ) (rHat : Fin N → ℝ) (ω : Finset (Fin N)) :
    subproblemSharpeRatio D rC rHat ω ≤ sharpeRatio D rC rHat := by
  have hDω : (submat ω D).PosDef := posDef_submat hD ω
  have hsq : subproblemSharpeRatio D rC rHat ω ^ 2 ≤ sharpeRatio D rC rHat ^ 2 := by
    rw [subproblemSharpeRatio, sharpeRatio, matNorm_sq (posDef_inv hDω), matNorm_sq (posDef_inv hD),
      ← (fenchel_quad_max hDω (subvec ω (excessReturn rHat rC))).2]
    let u0 := (submat ω D)⁻¹ *ᵥ subvec ω (excessReturn rHat rC)
    calc
      2 * dotProduct u0 (subvec ω (excessReturn rHat rC)) -
          dotProduct u0 (submat ω D *ᵥ u0)
        = 2 * dotProduct (zeroPad ω u0) (excessReturn rHat rC) -
            dotProduct (zeroPad ω u0) (D *ᵥ zeroPad ω u0) := by
          rw [dotProduct_comm u0, dotProduct_subvec_zeroPad,
            dotProduct_comm (excessReturn rHat rC), dotProduct_submat_zeroPad]
      _ ≤ dotProduct (excessReturn rHat rC) (D⁻¹ *ᵥ excessReturn rHat rC) :=
          (fenchel_quad_max hD (excessReturn rHat rC)).1 (zeroPad ω u0)
  have hlhs : 0 ≤ subproblemSharpeRatio D rC rHat ω := matNorm_nonneg _ _
  have hrhs : 0 ≤ sharpeRatio D rC rHat := matNorm_nonneg _ _
  nlinarith

end AssumptionsAndSharpe

end Papers.arxiv_2609_11749
