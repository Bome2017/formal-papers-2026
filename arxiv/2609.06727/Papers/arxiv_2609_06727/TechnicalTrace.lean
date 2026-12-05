module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prabir Burman, Xiucai Ding, Robert H.
   Shumway, "Phase transitions and approximations of mean squared error for state-space models
   with fractional differencing", arXiv:2609.06727, https://arxiv.org/abs/2609.06727. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_06727.StochasticModel
public import Papers.arxiv_2609_06727.ToeplitzApprox
public import Papers.arxiv_2609_06727.TraceApprox

import PaperLib.Analysis.Matrix.NuclearNorm
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Uniform Finite-Sample Variance and Bias Spectral-Sum Approximations

This module proves Theorem A.1 of Burman, Ding, and
Shumway (`arXiv:2609.06727v1`), establishing uniform finite-sample spectral-sum approximations
(with constants independent of both `n` and `ν > 0`) for the expected conditional variance
`E‖μ̂ - μ̄‖₂²` and expected squared bias `E‖μ̄ - μ‖₂²` of the penalized fractional-difference
trend estimator under `AssumptionMain`, verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_06727.thm_maintechinicaltheorem_var`: uniform `O(1)` approximation
  `|E‖μ̂ - μ̄‖₂² - ∑_j (1 + ν s(x_j)^d)⁻² f(x_j)| ≤ C`.
- `Papers.arxiv_2609_06727.thm_maintechinicaltheorem_bias`: uniform `O(σ_γ² ν)` approximation
  `|E‖μ̄ - μ‖₂² - σ_γ² ν ∑_j (1 + ν s(x_j)^d)⁻² (ν s(x_j)^d)| ≤ C (σ_γ² ν)`.
- `Papers.arxiv_2609_06727.thm_maintechinicaltheorem`: combined statement of Theorem A.1.
- `Papers.arxiv_2609_06727.varAvg_sub_spectralSum_le` and
  `Papers.arxiv_2609_06727.biasSqAvg_sub_spectralSum_le`: normalized `O(n⁻¹)` and
  `O(σ_γ² ν / n)` spectral-sum approximations for `varAvg` and `biasSqAvg`.

## Source correspondence

Corresponds to `manu.tex` (`arXiv:2609.06727v1`):
- Appendix A.1, Theorem A.1 (`\label{thm_maintechinicaltheorem}`, lines 1334--1345):
  `\label{eq_varaincepart}` and `\label{eq_biaspart}`.
- Appendix B.2, Proof of Theorem A.1 (`\label{appendix_techinmain}`, lines 2091--2299).

## Formalization Notes

None in Theorem A.1; see `README.md#formalization-notes` for separate notes on Appendices A.3
and B.1.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_06727

open Finset MeasureTheory Matrix ProbabilityTheory
open scoped InnerProductSpace Matrix.Norms.L2Operator MatrixOrder Real

/-! ### 1. Nuclear-Norm Rank Inequality and Resolvent Contraction Bounds -/

private lemma norm_toEuclideanLin_le_l2_opNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ := by
  have heq : A.toEuclideanLin x = Matrix.toEuclideanCLM (𝕜 := ℝ) A x := rfl
  rw [heq, Matrix.cstar_norm_def]
  exact ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℝ) A) x

private lemma nuclearNorm_le_rank_mul_l2_opNorm {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    nuclearNorm X ≤ (X.rank : ℝ) * ‖X‖ := by
  rw [Matrix.nuclearNorm_eq_sum_singularValues, Matrix.rank_eq_finrank_range_toEuclideanLin]
  let r : ℕ := Module.finrank ℝ (LinearMap.range X.toEuclideanLin)
  let sLo : Finset (Fin (Fintype.card (Fin n))) :=
    Finset.univ.filter fun i : Fin (Fintype.card (Fin n)) ↦ (i : ℕ) < r
  let sHi : Finset (Fin (Fintype.card (Fin n))) :=
    Finset.univ.filter fun i : Fin (Fintype.card (Fin n)) ↦ r ≤ (i : ℕ)
  have hsplit : ∑ i : Fin (Fintype.card (Fin n)), X.toEuclideanLin.singularValues i =
      (∑ i ∈ sLo, X.toEuclideanLin.singularValues i) +
      (∑ i ∈ sHi, X.toEuclideanLin.singularValues i) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin (Fintype.card (Fin n)) ↦ (i : ℕ) < r)]
    congr 1; refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext i; simp [sHi, not_lt]
  have hHi_zero : ∑ i ∈ sHi, X.toEuclideanLin.singularValues i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hir : r ≤ (i : ℕ) := (Finset.mem_filter.mp hi).2
    by_contra hne
    have hpos : 0 < X.toEuclideanLin.singularValues i :=
      (LinearMap.singularValues_pos_iff_ne_zero X.toEuclideanLin i).mpr hne
    have hlt : (i : ℕ) < r :=
      (LinearMap.singularValues_pos_iff_lt_finrank_range X.toEuclideanLin).mp hpos
    omega
  have hLo_card : sLo.card ≤ r := by
    have hinj := Finset.card_le_card_of_injOn (s := sLo) (t := Finset.range r)
      (fun i : Fin (Fintype.card (Fin n)) ↦ (i : ℕ))
      (fun i hi ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr (Finset.mem_filter.mp hi).2))
      (fun _ _ _ _ h ↦ Fin.ext h)
    simpa [Finset.card_range] using hinj
  have hσ_le : ∀ i : ℕ, X.toEuclideanLin.singularValues i ≤ ‖X‖ :=
    LinearMap.singularValues_le_of_norm_apply_le (norm_nonneg X)
      (norm_toEuclideanLin_le_l2_opNorm X)
  rw [hsplit, hHi_zero, add_zero]
  calc ∑ i ∈ sLo, X.toEuclideanLin.singularValues i
      ≤ ∑ _i ∈ sLo, ‖X‖ := Finset.sum_le_sum fun i _ ↦ hσ_le i
    _ = (sLo.card : ℝ) * ‖X‖ := by simp
    _ ≤ (r : ℝ) * ‖X‖ := mul_le_mul_of_nonneg_right (by exact_mod_cast hLo_card) (norm_nonneg X)

private lemma nuclearNorm_le_card_mul_l2_opNorm {n : ℕ} (E : Matrix (Fin n) (Fin n) ℝ) :
    nuclearNorm E ≤ (n : ℝ) * ‖E‖ := by
  have hr : E.rank ≤ n := by simpa using Matrix.rank_le_card_height E
  calc nuclearNorm E ≤ (E.rank : ℝ) * ‖E‖ := nuclearNorm_le_rank_mul_l2_opNorm E
    _ ≤ (n : ℝ) * ‖E‖ := mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (norm_nonneg E)

private lemma abs_trace_symm_mul_le_opNorm_mul_nuclearNorm {n : ℕ}
    {B C : Matrix (Fin n) (Fin n) ℝ} (hB : Bᵀ = B) :
    |(B * C).trace| ≤ ‖B‖ * nuclearNorm C := by
  simpa only [hB] using Matrix.abs_trace_transpose_mul_le_opNorm_mul_nuclearNorm B C

private lemma l2_opNorm_one_add_gram_inv_le_one {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    {ν : ℝ} (hν : 0 ≤ ν) :
    ‖(1 + ν • (Mᵀ * M))⁻¹‖ ≤ 1 := by
  let G : Matrix (Fin n) (Fin n) ℝ := ν • (Mᵀ * M)
  let A : Matrix (Fin n) (Fin n) ℝ := 1 + G
  have hG_ps : G.PosSemidef := by
    simpa [G, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.posSemidef_conjTranspose_mul_self M).smul hν
  have hA_pd : A.PosDef := (Matrix.PosDef.one (n := Fin n) (R := ℝ)).add_posSemidef hG_ps
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  let u : EuclideanSpace ℝ (Fin n) := A⁻¹.toEuclideanLin x
  have hu_eq : Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ x = u := rfl
  rw [hu_eq, one_mul]
  have hAu : A.toEuclideanLin u = x := by
    have hmul : A * A⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hA_pd.isUnit)
    dsimp [u]
    change (Matrix.toLpLin 2 2 A) ((Matrix.toLpLin 2 2 A⁻¹) x) = x
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul 2 2 2 A A⁻¹, hmul, Matrix.toLpLin_one,
      LinearMap.id_apply]
  have hG_nn : 0 ≤ ⟪u, G.toEuclideanLin u⟫_ℝ := by
    have h1 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hG_ps).2 u.ofLp
    have h2 : ⟪u, G.toEuclideanLin u⟫_ℝ = dotProduct u.ofLp (G *ᵥ u.ofLp) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl
    simpa [h2] using h1
  have hAu_inner : ⟪u, A.toEuclideanLin u⟫_ℝ = ‖u‖ ^ 2 + ⟪u, G.toEuclideanLin u⟫_ℝ := by
    dsimp [A]
    rw [map_add, LinearMap.add_apply, Matrix.toLpLin_one, LinearMap.id_apply, inner_add_right,
      real_inner_self_eq_norm_sq]
  have hcs : ‖u‖ ^ 2 ≤ ‖u‖ * ‖x‖ := by
    calc ‖u‖ ^ 2 ≤ ‖u‖ ^ 2 + ⟪u, G.toEuclideanLin u⟫_ℝ := by linarith
      _ = ⟪u, A.toEuclideanLin u⟫_ℝ := hAu_inner.symm
      _ = ⟪u, x⟫_ℝ := by rw [hAu]
      _ ≤ |⟪u, x⟫_ℝ| := le_abs_self _
      _ ≤ ‖u‖ * ‖x‖ := abs_real_inner_le_norm u x
  by_cases hu0 : ‖u‖ = 0
  · rw [hu0]; exact norm_nonneg x
  · have hupos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
    nlinarith

private lemma l2_opNorm_hatMatrix_sq_le_one (n : ℕ) {ν : ℝ} (hν : 0 ≤ ν) (d : ℝ) :
    ‖(hatMatrix n ν d) ^ 2‖ ≤ 1 := by
  rw [sq]
  have h1 : ‖hatMatrix n ν d‖ ≤ 1 := by
    rw [hatMatrix_def]; exact l2_opNorm_one_add_gram_inv_le_one (Sbar n d) hν
  calc ‖hatMatrix n ν d * hatMatrix n ν d‖
      ≤ ‖hatMatrix n ν d‖ * ‖hatMatrix n ν d‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ 1 * 1 := mul_le_mul h1 h1 (norm_nonneg _) zero_le_one
    _ = 1 := mul_one 1

private lemma l2_opNorm_Smat_resolvent_sq_le_one (n : ℕ) {ν : ℝ} (hν : 0 ≤ ν) (d : ℝ) :
    ‖((1 + ν • ((Smat n d)ᵀ * Smat n d))⁻¹) ^ 2‖ ≤ 1 := by
  rw [sq]
  have h1 : ‖(1 + ν • ((Smat n d)ᵀ * Smat n d))⁻¹‖ ≤ 1 :=
    l2_opNorm_one_add_gram_inv_le_one (Smat n d) hν
  calc ‖(1 + ν • ((Smat n d)ᵀ * Smat n d))⁻¹ * (1 + ν • ((Smat n d)ᵀ * Smat n d))⁻¹‖
      ≤ ‖(1 + ν • ((Smat n d)ᵀ * Smat n d))⁻¹‖ * ‖(1 + ν • ((Smat n d)ᵀ * Smat n d))⁻¹‖ :=
        Matrix.l2_opNorm_mul _ _
    _ ≤ 1 * 1 := mul_le_mul h1 h1 (norm_nonneg _) zero_le_one
    _ = 1 := mul_one 1

/-! ### 2. Bias Resolvent Positivity and Eigenvalue Bound (`≤ 1`) -/

private lemma posSemidef_inv_sq_mul_gram {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    {ν : ℝ} (hν : 0 ≤ ν) :
    ((((1 + ν • (Mᵀ * M))⁻¹) ^ 2) * (ν • (Mᵀ * M))).PosSemidef := by
  let G : Matrix (Fin n) (Fin n) ℝ := ν • (Mᵀ * M)
  let X : Matrix (Fin n) (Fin n) ℝ := (1 + G)⁻¹
  have hG_ps : G.PosSemidef := by
    simpa [G, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.posSemidef_conjTranspose_mul_self M).smul hν
  have h1G_pd : (1 + G).PosDef := (Matrix.PosDef.one (n := Fin n) (R := ℝ)).add_posSemidef hG_ps
  have hX_sym : Xᴴ = X := h1G_pd.inv.isHermitian.eq
  have hcomm : X * G = G * X := by
    have hmulL : X * (1 + G) = 1 :=
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp h1G_pd.isUnit)
    have hmulR : (1 + G) * X = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h1G_pd.isUnit)
    rw [Matrix.mul_add, Matrix.mul_one] at hmulL
    rw [Matrix.add_mul, Matrix.one_mul] at hmulR
    ext i j
    have hL := congr_fun (congr_fun hmulL i) j
    have hR := congr_fun (congr_fun hmulR i) j
    simp only [Matrix.add_apply] at hL hR
    linarith
  have heq : (X ^ 2) * G = Xᴴ * G * X := by
    calc (X ^ 2) * G = X * (X * G) := by rw [sq, Matrix.mul_assoc]
      _ = X * (G * X) := by rw [hcomm]
      _ = Xᴴ * G * X := by rw [hX_sym, Matrix.mul_assoc]
  change ((X ^ 2) * G).PosSemidef
  rw [heq]
  exact hG_ps.conjTranspose_mul_mul_same X

private lemma eigenvalues₀_inv_sq_mul_gram_le_one {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    {ν : ℝ} (hν : 0 ≤ ν)
    (i : Fin (Fintype.card (Fin n))) :
    (posSemidef_inv_sq_mul_gram M hν).isHermitian.eigenvalues₀ i ≤ 1 := by
  let G : Matrix (Fin n) (Fin n) ℝ := ν • (Mᵀ * M)
  let X : Matrix (Fin n) (Fin n) ℝ := (1 + G)⁻¹
  let Q : Matrix (Fin n) (Fin n) ℝ := (X ^ 2) * G
  have hG_ps : G.PosSemidef := by
    simpa [G, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.posSemidef_conjTranspose_mul_self M).smul hν
  have h1G_pd : (1 + G).PosDef := (Matrix.PosDef.one (n := Fin n) (R := ℝ)).add_posSemidef hG_ps
  have hmulL : X * (1 + G) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp h1G_pd.isUnit)
  have hXG : X * G = 1 - X := by
    rw [Matrix.mul_add, Matrix.mul_one] at hmulL
    ext a b
    have h := congr_fun (congr_fun hmulL a) b
    simp only [Matrix.add_apply, Matrix.sub_apply] at h ⊢
    linarith
  have hQ_eq : Q = X - X ^ 2 := by
    dsimp [Q]; rw [sq, Matrix.mul_assoc, hXG, Matrix.mul_sub, Matrix.mul_one]
  have hQ_ps : Q.PosSemidef := posSemidef_inv_sq_mul_gram M hν
  have hQ_sym : Q.toEuclideanLin.IsSymmetric :=
    (Matrix.isSymmetric_toEuclideanLin_iff (A := Q)).mpr hQ_ps.isHermitian
  have hquad_le : ∀ z : EuclideanSpace ℝ (Fin n), ⟪z, Q.toEuclideanLin z⟫_ℝ ≤ ‖z‖ ^ 2 := fun z ↦ by
    have hX2_nn : 0 ≤ ⟪z, (X ^ 2).toEuclideanLin z⟫_ℝ := by
      have hX_sym : Xᴴ = X := h1G_pd.inv.isHermitian.eq
      have hps : (X ^ 2).PosSemidef := by
        have hsq : X ^ 2 = Xᴴ * X := by rw [sq, hX_sym]
        rw [hsq]
        exact Matrix.posSemidef_conjTranspose_mul_self X
      have h1 : 0 ≤ dotProduct z.ofLp ((X ^ 2) *ᵥ z.ofLp) :=
        by simpa using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hps).2 z.ofLp
      have h2 : ⟪z, (X ^ 2).toEuclideanLin z⟫_ℝ = dotProduct z.ofLp ((X ^ 2) *ᵥ z.ofLp) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl
      linarith
    have hX_le : ⟪z, X.toEuclideanLin z⟫_ℝ ≤ ‖z‖ ^ 2 := by
      have hnorm : ‖X.toEuclideanLin z‖ ≤ ‖z‖ := by
        have h1 := norm_toEuclideanLin_le_l2_opNorm X z
        have h2 : ‖X‖ ≤ 1 := l2_opNorm_one_add_gram_inv_le_one M hν
        nlinarith [norm_nonneg z]
      calc ⟪z, X.toEuclideanLin z⟫_ℝ
          ≤ |⟪z, X.toEuclideanLin z⟫_ℝ| := le_abs_self _
        _ ≤ ‖z‖ * ‖X.toEuclideanLin z‖ := abs_real_inner_le_norm z _
        _ ≤ ‖z‖ * ‖z‖ := mul_le_mul_of_nonneg_left hnorm (norm_nonneg z)
        _ = ‖z‖ ^ 2 := (sq ‖z‖).symm
    have hsub : ⟪z, Q.toEuclideanLin z⟫_ℝ =
        ⟪z, X.toEuclideanLin z⟫_ℝ - ⟪z, (X ^ 2).toEuclideanLin z⟫_ℝ := by
      rw [hQ_eq, map_sub, LinearMap.sub_apply, inner_sub_right]
    linarith
  obtain ⟨V, hV_dim, hV_ge⟩ :=
    hQ_sym.exists_submodule_forall_unit_eigenvalue_le_re_inner finrank_euclideanSpace i
  have hne_bot : V ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hV_dim
    omega
  obtain ⟨z₀, hz₀_mem, hz₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  let z : EuclideanSpace ℝ (Fin n) := (‖z₀‖)⁻¹ • z₀
  have hz_norm : ‖z‖ = 1 := by
    dsimp [z]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz₀_ne)]
  have h1 : hQ_ps.isHermitian.eigenvalues₀ i ≤ ⟪z, Q.toEuclideanLin z⟫_ℝ := by
    simpa only [Matrix.IsHermitian.eigenvalues₀, real_inner_comm, RCLike.re_to_real] using
      hV_ge z (V.smul_mem _ hz₀_mem) hz_norm
  have h2 := hquad_le z
  rw [hz_norm, one_pow] at h2
  exact h1.trans h2

/-! ### 3. Spectral Density Representation as `fourierEvenSymbol` -/

private lemma spectralDensity_eq_fourierEvenSymbol {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε : ℤ → Ω → ℝ} {d τ : ℝ} {γ : (n : ℕ) → Fin n → Ω → ℝ}
    {β : (n : ℕ) → Fin (Nat.ceil d) → Ω → ℝ} (hA : AssumptionMain P ε d τ γ β) :
    spectralDensity ε P = fourierEvenSymbol (autocovariance ε P) := by
  have hsum := summable_abs_autocovariance_of_assumptionMain hA
  funext ω
  rw [spectralDensity_def, fourierEvenSymbol_def]
  let g : ℤ → ℂ := fun h ↦
    (autocovariance ε P h : ℂ) * Complex.exp (Complex.I * (h : ℂ) * (ω : ℂ))
  have hg_eq : ∀ h : ℤ,
      g h = (autocovariance ε P h : ℂ) * Complex.exp ((((h : ℝ) * ω : ℝ) : ℂ) * Complex.I) :=
    fun h ↦ by dsimp only [g]; congr 2; push_cast; ring
  have hg_sum : Summable g := Summable.of_norm_bounded hsum fun h ↦ by
    rw [hg_eq h, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [show (∑' h : ℤ, (autocovariance ε P h : ℂ) *
      Complex.exp (Complex.I * (h : ℂ) * (ω : ℂ))).re = (∑' h : ℤ, g h).re from rfl,
    Complex.re_tsum hg_sum]
  exact tsum_congr fun h ↦ by rw [hg_eq h, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

private lemma spectralDensity_le_tsum_abs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε : ℤ → Ω → ℝ} {d τ : ℝ} {γ : (n : ℕ) → Fin n → Ω → ℝ}
    {β : (n : ℕ) → Fin (Nat.ceil d) → Ω → ℝ} (hA : AssumptionMain P ε d τ γ β) (u : ℝ) :
    |spectralDensity ε P u| ≤ ∑' h : ℤ, |autocovariance ε P h| := by
  have hsum := summable_abs_autocovariance_of_assumptionMain hA
  rw [spectralDensity_eq_fourierEvenSymbol hA, fourierEvenSymbol_def]
  have hnorm_sum : Summable fun h : ℤ ↦ ‖autocovariance ε P h * Real.cos ((h : ℝ) * u)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun h ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)) hsum
  calc |∑' h : ℤ, autocovariance ε P h * Real.cos ((h : ℝ) * u)|
      ≤ ∑' h : ℤ, ‖autocovariance ε P h * Real.cos ((h : ℝ) * u)‖ :=
        norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' h : ℤ, |autocovariance ε P h| :=
        Summable.tsum_le_tsum (fun h ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)) hnorm_sum hsum

/-! ### 4. Proof of Theorem A.1 -/

/-- Variance approximation of Theorem A.1:
under `AssumptionMain`, there exists a constant `C > 0` independent of `n` and `ν > 0` such that
`|E‖μ̂ - μ̄‖₂² - ∑_{j=1}^n (1 + ν s(x_j)^d)⁻² f(x_j)| ≤ C` for all `n ≥ 2` and `ν > 0`. -/
theorem thm_maintechinicaltheorem_var {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} {d τ : ℝ}
    {γ : (n : ℕ) → Fin n → Ω → ℝ} {β : (n : ℕ) → Fin (Nat.ceil d) → Ω → ℝ}
    (hA : AssumptionMain P ε d τ γ β) :
    ∃ C > 0, ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ ⦃ν : ℝ⦄, 0 < ν →
      |(∫ ω, ‖trendEst n ν d (obsVec ε (trendVec d γ β) n ω) -
            condMeanEst P (trendVec d γ β) (obsVec ε (trendVec d γ β)) n ν d ω‖ ^ 2 ∂P) -
          ∑ j : Fin n,
            (1 + ν * symbolS (gridPoint n j) ^ d)⁻¹ ^ 2 *
              spectralDensity ε P (gridPoint n j)| ≤ C := by
  have hd : 0 < d := (assumptionMain_iff.mp hA).1
  have hstat := (assumptionMain_iff.mp hA).2.2.1
  have hsum_mul := summable_abs_mul_autocovariance_of_assumptionMain hA
  have hbv := boundedVariationOn_spectralDensity_of_assumptionMain hA
  obtain ⟨C_quad, hC_quad_pos, hC_quad⟩ := thm_aux_trace_approx_quad hd hbv
  let Mf : ℝ := ∑' h : ℤ, |autocovariance ε P h|
  let Mmul : ℝ := ∑' h : ℤ, |(h : ℝ) * autocovariance ε P h|
  have hMf_nn : 0 ≤ Mf := tsum_nonneg fun _ ↦ abs_nonneg _
  have hMmul_nn : 0 ≤ Mmul := tsum_nonneg fun _ ↦ abs_nonneg _
  refine ⟨((4 * Nat.ceil d : ℕ) : ℝ) * Mf + 5 * Mmul + C_quad, by positivity,
    fun n hn ν hν ↦ ?_⟩
  rw [var_unnormalized_eq_trace hA hn hν.le]
  let f : ℝ → ℝ := spectralDensity ε P
  let H2 : Matrix (Fin n) (Fin n) ℝ := (hatMatrix n ν d) ^ 2
  let Bν : Matrix (Fin n) (Fin n) ℝ := ((1 + ν • ((Smat n d)ᵀ * Smat n d))⁻¹) ^ 2
  let Tn : Matrix (Fin n) (Fin n) ℝ := Matrix.realToeplitzSymbol n f
  let Rn : Matrix (Fin n) (Fin n) ℝ := sineQuadMatrix n f
  let Hn : Matrix (Fin n) (Fin n) ℝ := hankelSymbolMatrix n f
  let Wn : Matrix (Fin n) (Fin n) ℝ := Matrix.exchangeMatrix n ℝ
  let En : Matrix (Fin n) (Fin n) ℝ := Tn - Rn - Hn - Wn * Hn * Wn
  have hf_sym : f = fourierEvenSymbol (autocovariance ε P) :=
    spectralDensity_eq_fourierEvenSymbol hA
  have hTn_le : ‖Tn‖ ≤ Mf :=
    l2_opNorm_realToeplitzSymbol_le hMf_nn
      ((contDiff_one_spectralDensity_of_assumptionMain hA).continuous.intervalIntegrable _ _)
      fun u _ ↦ spectralDensity_le_tsum_abs hA u
  have hBν_norm : ‖Bν‖ ≤ 1 := l2_opNorm_Smat_resolvent_sq_le_one n hν.le d
  have hBν_sym : Bνᵀ = Bν := by
    dsimp [Bν]
    have h1 : ((1 + ν • ((Smat n d)ᵀ * Smat n d))⁻¹)ᵀ = (1 + ν • ((Smat n d)ᵀ * Smat n d))⁻¹ := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
        (posDef_one_add_smul_Smat_gram n hν.le d).inv.isHermitian
    rw [sq, Matrix.transpose_mul, h1]
  have hstep1 : |(H2 * Tn).trace - (Bν * Tn).trace| ≤ ((4 * Nat.ceil d : ℕ) : ℝ) * Mf := by
    have hTn_sym : Tnᵀ = Tn := (Matrix.isSymm_realToeplitzSymbol n f).eq
    have htr_sub : (H2 * Tn).trace - (Bν * Tn).trace = (Tnᵀ * (H2 - Bν)).trace := by
      rw [← Matrix.trace_sub, ← Matrix.sub_mul, Matrix.trace_mul_comm, hTn_sym]
    rw [htr_sub]
    have htr_le := Matrix.abs_trace_transpose_mul_le_opNorm_mul_nuclearNorm Tn (H2 - Bν)
    have hrk : (H2 - Bν).rank ≤ 2 * Nat.ceil d :=
      rank_hatMatrix_sq_sub_Smat_resolvent_sq_le n hν.le d
    have hnorm_diff : ‖H2 - Bν‖ ≤ 2 := by
      calc ‖H2 - Bν‖ ≤ ‖H2‖ + ‖Bν‖ := norm_sub_le H2 Bν
        _ ≤ 1 + 1 := add_le_add (l2_opNorm_hatMatrix_sq_le_one n hν.le d) hBν_norm
        _ = 2 := by norm_num
    have hnuc : nuclearNorm (H2 - Bν) ≤ ((4 * Nat.ceil d : ℕ) : ℝ) := by
      calc nuclearNorm (H2 - Bν)
          ≤ ((H2 - Bν).rank : ℝ) * ‖H2 - Bν‖ := nuclearNorm_le_rank_mul_l2_opNorm (H2 - Bν)
        _ ≤ ((2 * Nat.ceil d : ℕ) : ℝ) * 2 :=
            mul_le_mul (by exact_mod_cast hrk) hnorm_diff (norm_nonneg _) (by positivity)
        _ = ((4 * Nat.ceil d : ℕ) : ℝ) := by push_cast; ring
    calc |(Tnᵀ * (H2 - Bν)).trace|
        ≤ ‖Tn‖ * nuclearNorm (H2 - Bν) := htr_le
      _ ≤ Mf * ((4 * Nat.ceil d : ℕ) : ℝ) :=
          mul_le_mul hTn_le hnuc (Matrix.nuclearNorm_nonneg _) hMf_nn
      _ = ((4 * Nat.ceil d : ℕ) : ℝ) * Mf := mul_comm _ _
  have hHn_nuc : nuclearNorm Hn ≤ Mmul := by
    dsimp [Hn, Mmul]
    rw [hf_sym]
    exact nuclearNorm_hankelSymbolMatrix_le hstat.autocovariance_neg hsum_mul n
  have hWHW_nuc : nuclearNorm (Wn * Hn * Wn) ≤ Mmul := by
    dsimp [Wn]; rw [nuclearNorm_exchangeMatrix_conj]; exact hHn_nuc
  have hEn_tr : |(Bν * En).trace| ≤ 3 * Mmul := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    let tailSum : ℝ :=
      ∑' k : ℤ, if n < k.natAbs then |(k : ℝ) * autocovariance ε P k| else 0
    have htail_le_Mmul : tailSum ≤ Mmul := by
      have htail_sum :
          Summable fun k : ℤ ↦ if n < k.natAbs then |(k : ℝ) * autocovariance ε P k| else 0 :=
        Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
          (fun _ ↦ by split_ifs <;> [exact le_rfl; exact abs_nonneg _]) hsum_mul
      exact Summable.tsum_le_tsum
        (fun _ ↦ by split_ifs <;> [exact le_rfl; exact abs_nonneg _]) htail_sum hsum_mul
    have hsup_le : sSup (Set.image (fun u ↦
        |fourierEvenTrunc (autocovariance ε P) n u - fourierEvenSymbol (autocovariance ε P) u|)
        (Set.Icc (-Real.pi) Real.pi)) ≤ tailSum / (n : ℝ) := by
      refine csSup_le ⟨|fourierEvenTrunc (autocovariance ε P) n 0 -
          fourierEvenSymbol (autocovariance ε P) 0|,
        ⟨0, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩, rfl⟩⟩ ?_
      rintro _ ⟨u, _, rfl⟩
      rw [le_div_iff₀ hn_pos, mul_comm]
      exact fourierEvenTrunc_sub_symbol_tail_bound hsum_mul n u
    have hEn_norm : ‖En‖ ≤ 3 * (tailSum / (n : ℝ)) := by
      have hlem := lem_aux_toeplitz hstat.autocovariance_neg hsum_mul n
      have hEn_eq : En =
          Matrix.realToeplitzSymbol n (fourierEvenSymbol (autocovariance ε P)) -
            sineQuadMatrix n (fourierEvenSymbol (autocovariance ε P)) -
            hankelSymbolMatrix n (fourierEvenSymbol (autocovariance ε P)) -
            Matrix.exchangeMatrix n ℝ *
              hankelSymbolMatrix n (fourierEvenSymbol (autocovariance ε P)) *
              Matrix.exchangeMatrix n ℝ := by
        dsimp [En, Tn, Rn, Hn, Wn]; rw [hf_sym]
      rw [hEn_eq]
      exact hlem.trans (mul_le_mul_of_nonneg_left hsup_le (by norm_num))
    calc |(Bν * En).trace|
        ≤ ‖Bν‖ * nuclearNorm En := abs_trace_symm_mul_le_opNorm_mul_nuclearNorm hBν_sym
      _ ≤ 1 * ((n : ℝ) * ‖En‖) :=
          mul_le_mul hBν_norm (nuclearNorm_le_card_mul_l2_opNorm En)
            (Matrix.nuclearNorm_nonneg _) zero_le_one
      _ = (n : ℝ) * ‖En‖ := one_mul _
      _ ≤ (n : ℝ) * (3 * (tailSum / (n : ℝ))) := mul_le_mul_of_nonneg_left hEn_norm hn_pos.le
      _ = 3 * tailSum := by field_simp [hn_pos.ne']
      _ ≤ 3 * Mmul := mul_le_mul_of_nonneg_left htail_le_Mmul (by norm_num)
  have hstep2 : |(Bν * Tn).trace - (Bν * Rn).trace| ≤ 5 * Mmul := by
    have hTn_sub : Tn - Rn = Hn + Wn * Hn * Wn + En := by dsimp [En]; abel
    have htr_eq : (Bν * Tn).trace - (Bν * Rn).trace =
        (Bν * Hn).trace + (Bν * (Wn * Hn * Wn)).trace + (Bν * En).trace := by
      rw [← Matrix.trace_sub, ← Matrix.mul_sub, hTn_sub, Matrix.mul_add, Matrix.mul_add,
        Matrix.trace_add, Matrix.trace_add]
    rw [htr_eq]
    have h1 : |(Bν * Hn).trace| ≤ Mmul := by
      calc |(Bν * Hn).trace|
          ≤ ‖Bν‖ * nuclearNorm Hn := abs_trace_symm_mul_le_opNorm_mul_nuclearNorm hBν_sym
        _ ≤ 1 * Mmul := mul_le_mul hBν_norm hHn_nuc (Matrix.nuclearNorm_nonneg _) zero_le_one
        _ = Mmul := one_mul _
    have h2 : |(Bν * (Wn * Hn * Wn)).trace| ≤ Mmul := by
      calc |(Bν * (Wn * Hn * Wn)).trace|
          ≤ ‖Bν‖ * nuclearNorm (Wn * Hn * Wn) :=
            abs_trace_symm_mul_le_opNorm_mul_nuclearNorm hBν_sym
        _ ≤ 1 * Mmul := mul_le_mul hBν_norm hWHW_nuc (Matrix.nuclearNorm_nonneg _) zero_le_one
        _ = Mmul := one_mul _
    have htri1 := abs_add_le ((Bν * Hn).trace + (Bν * (Wn * Hn * Wn)).trace) (Bν * En).trace
    have htri2 := abs_add_le (Bν * Hn).trace (Bν * (Wn * Hn * Wn)).trace
    linarith
  have hstep3 : |(Bν * Rn).trace -
      ∑ j : Fin n, (1 + ν * symbolS (gridPoint n j) ^ d)⁻¹ ^ 2 * f (gridPoint n j)| ≤ C_quad := by
    have hsum_eq :
        (∑ j : Fin n, (1 + ν * symbolS (gridPoint n j) ^ d)⁻¹ ^ 2 * f (gridPoint n j)) =
          ∑ j : Fin n, f (gridPoint n j) / (1 + ν * symbolS (gridPoint n j) ^ d) ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by rw [inv_pow, div_eq_inv_mul]
    rw [hsum_eq]
    exact hC_quad n hν
  let S : ℝ := ∑ j : Fin n, (1 + ν * symbolS (gridPoint n j) ^ d)⁻¹ ^ 2 * f (gridPoint n j)
  change |(H2 * Tn).trace - S| ≤ ((4 * Nat.ceil d : ℕ) : ℝ) * Mf + 5 * Mmul + C_quad
  have htel : (H2 * Tn).trace - S =
      ((H2 * Tn).trace - (Bν * Tn).trace) +
        ((Bν * Tn).trace - (Bν * Rn).trace) +
        ((Bν * Rn).trace - S) := by ring
  rw [htel]
  have ht1 := abs_add_le
    (((H2 * Tn).trace - (Bν * Tn).trace) + ((Bν * Tn).trace - (Bν * Rn).trace))
    ((Bν * Rn).trace - S)
  have ht2 := abs_add_le
    ((H2 * Tn).trace - (Bν * Tn).trace) ((Bν * Tn).trace - (Bν * Rn).trace)
  linarith

/-- Bias approximation of Theorem A.1:
under `AssumptionMain`, there exists a constant `C > 0` independent of `n` and `ν > 0` such that
`|E‖μ̄ - μ‖₂² - σ_γ²(d, n) ν ∑_{j=1}^n (1 + ν s(x_j)^d)⁻² (ν s(x_j)^d)| ≤ C (σ_γ²(d, n) ν)`
for all `n ≥ 2` and `ν > 0`. -/
theorem thm_maintechinicaltheorem_bias {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} {d τ : ℝ}
    {γ : (n : ℕ) → Fin n → Ω → ℝ} {β : (n : ℕ) → Fin (Nat.ceil d) → Ω → ℝ}
    (hA : AssumptionMain P ε d τ γ β) :
    ∃ C > 0, ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ ⦃ν : ℝ⦄, 0 < ν →
      |(∫ ω, ‖condMeanEst P (trendVec d γ β) (obsVec ε (trendVec d γ β)) n ν d ω -
            trendVec d γ β n ω‖ ^ 2 ∂P) -
          sigmaGammaSq d τ n * ν *
            ∑ j : Fin n,
              (1 + ν * symbolS (gridPoint n j) ^ d)⁻¹ ^ 2 *
                (ν * symbolS (gridPoint n j) ^ d)| ≤
        C * (sigmaGammaSq d τ n * ν) := by
  have hd : 0 < d := (assumptionMain_iff.mp hA).1
  have hτ : 0 < τ := (assumptionMain_iff.mp hA).2.1
  obtain ⟨C_bias, hC_bias_pos, hC_bias⟩ := thm_aux_trace_approx_bias hd
  refine ⟨((3 * Nat.ceil d : ℕ) : ℝ) + C_bias, by positivity, fun n hn ν hν ↦ ?_⟩
  rw [bias_unnormalized_eq_trace hA hn hν.le]
  have hσ_pos : 0 < sigmaGammaSq d τ n := sigmaGammaSq_pos d hτ hn
  have hfac_pos : 0 < sigmaGammaSq d τ n * ν := mul_pos hσ_pos hν
  let A_bar : Matrix (Fin n) (Fin n) ℝ :=
    ((hatMatrix n ν d) ^ 2) * (ν • ((Sbar n d)ᵀ * Sbar n d))
  let A_full : Matrix (Fin n) (Fin n) ℝ :=
    (((1 + ν • ((Smat n d)ᵀ * Smat n d))⁻¹) ^ 2) * (ν • ((Smat n d)ᵀ * Smat n d))
  have hA_bar_ps : A_bar.PosSemidef := by
    dsimp [A_bar]; rw [hatMatrix_def]; exact posSemidef_inv_sq_mul_gram (Sbar n d) hν.le
  have hA_full_ps : A_full.PosSemidef := posSemidef_inv_sq_mul_gram (Smat n d) hν.le
  have hrk : (A_bar - A_full).rank ≤ 3 * Nat.ceil d := rank_bias_resolvent_diff_le n hν.le d
  have hstep1 : |A_bar.trace - A_full.trace| ≤ ((3 * Nat.ceil d : ℕ) : ℝ) := by
    have h := (lem_aux_trace_rank hA_bar_ps hA_full_ps hrk zero_le_one
      (fun i ↦ by
        dsimp [A_bar]
        simpa only [hatMatrix_def] using eigenvalues₀_inv_sq_mul_gram_le_one (Sbar n d) hν.le i)
      (eigenvalues₀_inv_sq_mul_gram_le_one (Smat n d) hν.le)).2
    simpa only [mul_one] using h
  let S : ℝ :=
    ∑ j : Fin n, (1 + ν * symbolS (gridPoint n j) ^ d)⁻¹ ^ 2 * (ν * symbolS (gridPoint n j) ^ d)
  have hstep2 : |A_full.trace - S| ≤ C_bias := by
    have hsum_eq : S = ∑ j : Fin n,
        (ν * symbolS (gridPoint n j) ^ d) / (1 + ν * symbolS (gridPoint n j) ^ d) ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by rw [inv_pow, div_eq_inv_mul]
    rw [hsum_eq]
    exact hC_bias n hν
  have hinner : |A_bar.trace - S| ≤ ((3 * Nat.ceil d : ℕ) : ℝ) + C_bias := by
    rw [show A_bar.trace - S = (A_bar.trace - A_full.trace) + (A_full.trace - S) by ring]
    exact (abs_add_le _ _).trans (add_le_add hstep1 hstep2)
  change |sigmaGammaSq d τ n * ν * A_bar.trace - sigmaGammaSq d τ n * ν * S| ≤
    (((3 * Nat.ceil d : ℕ) : ℝ) + C_bias) * (sigmaGammaSq d τ n * ν)
  rw [← mul_sub, abs_mul, abs_of_pos hfac_pos, mul_comm (sigmaGammaSq d τ n * ν)]
  exact mul_le_mul_of_nonneg_right hinner hfac_pos.le

/-- Combined statement of Theorem A.1:
uniform `O(1)` variance approximation and uniform `O(σ_γ² ν)` bias
approximation for all `n ≥ 2` and `ν > 0` under `AssumptionMain`. -/
theorem thm_maintechinicaltheorem {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} {d τ : ℝ}
    {γ : (n : ℕ) → Fin n → Ω → ℝ} {β : (n : ℕ) → Fin (Nat.ceil d) → Ω → ℝ}
    (hA : AssumptionMain P ε d τ γ β) :
    ∃ C > 0, ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ ⦃ν : ℝ⦄, 0 < ν →
      |(∫ ω, ‖trendEst n ν d (obsVec ε (trendVec d γ β) n ω) -
            condMeanEst P (trendVec d γ β) (obsVec ε (trendVec d γ β)) n ν d ω‖ ^ 2 ∂P) -
          ∑ j : Fin n,
            (1 + ν * symbolS (gridPoint n j) ^ d)⁻¹ ^ 2 *
              spectralDensity ε P (gridPoint n j)| ≤ C ∧
      |(∫ ω, ‖condMeanEst P (trendVec d γ β) (obsVec ε (trendVec d γ β)) n ν d ω -
            trendVec d γ β n ω‖ ^ 2 ∂P) -
          sigmaGammaSq d τ n * ν *
            ∑ j : Fin n,
              (1 + ν * symbolS (gridPoint n j) ^ d)⁻¹ ^ 2 *
                (ν * symbolS (gridPoint n j) ^ d)| ≤
        C * (sigmaGammaSq d τ n * ν) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := thm_maintechinicaltheorem_var hA
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := thm_maintechinicaltheorem_bias hA
  have hτ : 0 < τ := (assumptionMain_iff.mp hA).2.1
  refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁_pos, fun n hn ν hν ↦ ⟨?_, ?_⟩⟩
  · exact (hC₁ hn hν).trans (le_max_left C₁ C₂)
  · have hfac_nn : 0 ≤ sigmaGammaSq d τ n * ν :=
      mul_nonneg (sigmaGammaSq_pos d hτ hn).le hν.le
    exact (hC₂ hn hν).trans (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) hfac_nn)

/-- Normalized variance approximation (`varAvg`) immediately implied by Theorem A.1:
`|varAvg - (1 / n) ∑_j f(x_j) / (1 + ν s(x_j)^d)²| ≤ C / n` uniformly in `n ≥ 2` and `ν > 0`. -/
theorem varAvg_sub_spectralSum_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} {d τ : ℝ}
    {γ : (n : ℕ) → Fin n → Ω → ℝ} {β : (n : ℕ) → Fin (Nat.ceil d) → Ω → ℝ}
    (hA : AssumptionMain P ε d τ γ β) :
    ∃ C > 0, ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ ⦃ν : ℝ⦄, 0 < ν →
      |varAvg P (trendVec d γ β) (obsVec ε (trendVec d γ β)) n ν d -
          (1 / (n : ℝ)) * ∑ j : Fin n,
            spectralDensity ε P (gridPoint n j) /
              (1 + ν * symbolS (gridPoint n j) ^ d) ^ 2| ≤ C / (n : ℝ) := by
  obtain ⟨C, hC_pos, hC⟩ := thm_maintechinicaltheorem_var hA
  refine ⟨C, hC_pos, fun n hn ν hν ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum_eq :
      (∑ j : Fin n, spectralDensity ε P (gridPoint n j) /
          (1 + ν * symbolS (gridPoint n j) ^ d) ^ 2) =
        ∑ j : Fin n, (1 + ν * symbolS (gridPoint n j) ^ d)⁻¹ ^ 2 *
          spectralDensity ε P (gridPoint n j) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [inv_pow, div_eq_inv_mul]
  rw [varAvg_def, hsum_eq, one_div_mul_eq_div, ← sub_div, abs_div, abs_of_pos hn_pos]
  exact div_le_div_of_nonneg_right (hC hn hν) hn_pos.le

/-- Normalized squared-bias approximation (`biasSqAvg`) immediately implied by Theorem A.1:
`|biasSqAvg - (σ_γ² ν / n) ∑_j (ν s(x_j)^d) / (1 + ν s(x_j)^d)²| ≤ C (σ_γ² ν / n)` uniformly
in `n ≥ 2` and `ν > 0`. -/
theorem biasSqAvg_sub_spectralSum_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} {d τ : ℝ}
    {γ : (n : ℕ) → Fin n → Ω → ℝ} {β : (n : ℕ) → Fin (Nat.ceil d) → Ω → ℝ}
    (hA : AssumptionMain P ε d τ γ β) :
    ∃ C > 0, ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ ⦃ν : ℝ⦄, 0 < ν →
      |biasSqAvg P (trendVec d γ β) (obsVec ε (trendVec d γ β)) n ν d -
          (sigmaGammaSq d τ n * ν / (n : ℝ)) * ∑ j : Fin n,
            (ν * symbolS (gridPoint n j) ^ d) /
              (1 + ν * symbolS (gridPoint n j) ^ d) ^ 2| ≤
        C * (sigmaGammaSq d τ n * ν / (n : ℝ)) := by
  obtain ⟨C, hC_pos, hC⟩ := thm_maintechinicaltheorem_bias hA
  refine ⟨C, hC_pos, fun n hn ν hν ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum_eq :
      (∑ j : Fin n, (ν * symbolS (gridPoint n j) ^ d) /
          (1 + ν * symbolS (gridPoint n j) ^ d) ^ 2) =
        ∑ j : Fin n, (1 + ν * symbolS (gridPoint n j) ^ d)⁻¹ ^ 2 *
          (ν * symbolS (gridPoint n j) ^ d) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [inv_pow, div_eq_inv_mul]
  rw [biasSqAvg_def, hsum_eq, div_mul_eq_mul_div, ← sub_div, abs_div, abs_of_pos hn_pos,
    ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hC hn hν) hn_pos.le

end Papers.arxiv_2609_06727

end

end
