module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongru Li, Zeyan Zhuang, Zixin Wang,
   Hengtao He, Shenghui Song, Jun Zhang, Khaled B. Letaief, "Task-Oriented Precoding for Edge
   Inference over Large-Scale MIMO Systems", arXiv:2607.17877 (v1),
   https://arxiv.org/abs/2607.17877. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_17877.ResolventAsymptotic
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic
import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Analysis.Matrix.SkewHermitianSpectral
import PaperLib.Analysis.Matrix.Wirtinger
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Deterministic-Equivalent Stieltjes Measure Existence and Resolvent Concentration

Existence of the finite-size deterministic-equivalent probability measure `Fbar` on `[0, ∞)`
matching the Stieltjes transform `N_r⁻¹ Re Tr Θ(z)` for all `z < 0`, proved via block-diagonal
replication, Theorem 1, Nash–Poincaré concentration, Borel–Cantelli, and Prokhorov compactness,
together with spectral-measure and Stieltjes-fluctuation lemmas for Hongru Li et al.,
*Task-Oriented Precoding for Edge Inference over Large-Scale MIMO Systems*, `arXiv:2607.17877v1`,
formalized with standard Lean axioms.

## Main declarations

- `re_trace_resolventMat_eq_sum_eigenvalues`,
  `re_trace_resolventMat_eq_card_mul_integral_spectralMeasure`
- `variance_inv_card_mul_trace_resolventMat_le`
- `one_sub_mul_inv_card_trace_thetaReceive_le`, `prob_Ici_le_two_mul_one_sub_stieltjes`
- `tendsto_stieltjes_fluct_ae`
- `exists_detEquiv_stieltjes_measure`
-/

public section

namespace Papers.arxiv_2607_17877

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped BigOperators ComplexOrder ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator NNReal
  Polynomial Topology

/-- Local real normed-algebra instance on square complex matrices under the `ℓ²` operator norm. -/
local instance instResStieltjesMatrixNormedAlgebraReal (n : Type*) [Fintype n] [DecidableEq n] :
    NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal

/-! ### 1. Spectral-Measure Trace Identity and Poincaré Variance Bound -/

private lemma re_trace_le_card_mul_l2_opNorm' {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℂ) : B.trace.re ≤ (Fintype.card ι : ℝ) * ‖B‖ :=
  (Complex.re_le_norm B.trace).trans (Matrix.norm_trace_le_card_mul_l2_opNorm B)

private lemma hermitian_spectral_unitary_eq' {N_r : ℕ} {G : Matrix (Fin N_r) (Fin N_r) ℂ}
    (hG : G.IsHermitian) :
    G = (hG.eigenvectorUnitary : Matrix (Fin N_r) (Fin N_r) ℂ) *
      Matrix.diagonal (fun i ↦ (hG.eigenvalues i : ℂ)) *
      (hG.eigenvectorUnitary : Matrix (Fin N_r) (Fin N_r) ℂ)ᴴ := by
  have h := hG.spectral_theorem
  simp only [Unitary.conjStarAlgAut_apply, Function.comp_def] at h
  exact h

/-- Eigenvalue sum representation of `Re Tr Q(z)` for `z < 0`. -/
theorem re_trace_resolventMat_eq_sum_eigenvalues {N_r : ℕ} {ιt : Type*} [Fintype ιt]
    (Z : Matrix (Fin N_r) ιt ℂ) {z : ℝ} (hz : z < 0) :
    (resolventMat Z z).trace.re =
      ∑ i : Fin N_r, ((Matrix.posSemidef_self_mul_conjTranspose Z).isHermitian.eigenvalues i -
        z)⁻¹ := by
  set hG := Matrix.posSemidef_self_mul_conjTranspose Z
  let U : Matrix (Fin N_r) (Fin N_r) ℂ := hG.isHermitian.eigenvectorUnitary
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hG.isHermitian.eigenvectorUnitary.2
  have hUHU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hG.isHermitian.eigenvectorUnitary.2
  let d : Fin N_r → ℂ := fun i ↦ ((hG.isHermitian.eigenvalues i - z : ℝ) : ℂ)
  let dinv : Fin N_r → ℂ := fun i ↦ ((hG.isHermitian.eigenvalues i - z : ℝ) : ℂ)⁻¹
  have hd_ne : ∀ i, d i ≠ 0 := fun i ↦ by
    dsimp only [d]
    exact_mod_cast (show 0 < hG.isHermitian.eigenvalues i - z by
      linarith [hG.eigenvalues_nonneg i]).ne'
  have hmat : ((-z : ℝ) : ℂ) • (1 : Matrix (Fin N_r) (Fin N_r) ℂ) + Z * Zᴴ =
      U * Matrix.diagonal d * Uᴴ := by
    conv_lhs => rw [hermitian_spectral_unitary_eq' hG.isHermitian]
    have hdiag_const : Matrix.diagonal (fun _ : Fin N_r ↦ ((-z : ℝ) : ℂ)) =
        ((-z : ℝ) : ℂ) • (1 : Matrix (Fin N_r) (Fin N_r) ℂ) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    have h1 : ((-z : ℝ) : ℂ) • (1 : Matrix (Fin N_r) (Fin N_r) ℂ) =
        U * Matrix.diagonal (fun _ ↦ ((-z : ℝ) : ℂ)) * Uᴴ := by
      rw [hdiag_const, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
    have hdiag_add : Matrix.diagonal (fun _ ↦ ((-z : ℝ) : ℂ)) +
        Matrix.diagonal (fun i ↦ (hG.isHermitian.eigenvalues i : ℂ)) = Matrix.diagonal d := by
      ext i j; by_cases hij : i = j <;> simp [hij, d, sub_eq_add_neg, add_comm]
    rw [h1, ← Matrix.add_mul, ← Matrix.mul_add, hdiag_add]
  have hinv : resolventMat Z z = U * Matrix.diagonal dinv * Uᴴ := by
    rw [resolventMat_def, hmat]
    refine Matrix.inv_eq_right_inv ?_
    calc (U * Matrix.diagonal d * Uᴴ) * (U * Matrix.diagonal dinv * Uᴴ)
        = U * (Matrix.diagonal d * ((Uᴴ * U) * Matrix.diagonal dinv)) * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i ↦ d i * dinv i) * Uᴴ := by
          rw [hUHU, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
      _ = U * (1 : Matrix (Fin N_r) (Fin N_r) ℂ) * Uᴴ := by
          congr 2; rw [← Matrix.diagonal_one]; congr 1; ext i; exact mul_inv_cancel₀ (hd_ne i)
      _ = 1 := by rw [Matrix.mul_one, hUU]
  have htr : (resolventMat Z z).trace = ∑ i : Fin N_r, dinv i := by
    rw [hinv, Matrix.trace_mul_cycle, hUHU, Matrix.one_mul, Matrix.trace_diagonal]
  rw [htr, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [dinv, ← Complex.ofReal_inv, Complex.ofReal_re]

/-- Spectral-measure Stieltjes transform representation of `Re Tr Q(z)` for `z < 0`. -/
theorem re_trace_resolventMat_eq_card_mul_integral_spectralMeasure {N_r : ℕ} [NeZero N_r]
    {ιt : Type*} [Fintype ιt] (Z : Matrix (Fin N_r) ιt ℂ) {z : ℝ} (hz : z < 0) :
    (resolventMat Z z).trace.re = (N_r : ℝ) *
      ∫ x, (x - z)⁻¹ ∂(((Z * Zᴴ).spectralMeasure
        (Matrix.posSemidef_self_mul_conjTranspose Z).isHermitian : Measure ℝ)) := by
  rw [Matrix.integral_spectralMeasure, Fintype.card_fin, smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne N_r)), one_mul,
    re_trace_resolventMat_eq_sum_eigenvalues Z hz]

private lemma integrable_frobSq_sumFactorMatrix' {K : ℕ} {ιr ιt : Type*}
    [Fintype ιr] [Fintype ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ) :
    Integrable (fun X ↦ frobSq (sumFactorMatrix A X Atilde)) (stochGaussianMeasure L M) := by
  have hfun : (fun X ↦ frobSq (sumFactorMatrix A X Atilde)) =
      fun X ↦ ∑ i : ιr, ∑ j : ιt, ‖sumFactorMatrix A X Atilde i j‖ ^ 2 := by
    funext X; exact frobSq_eq_sum _
  rw [hfun]
  exact integrable_finset_sum_fun Finset.univ fun i _ ↦
    integrable_finset_sum_fun Finset.univ fun j _ ↦
      (memLp_sumFactorMatrix_entry A Atilde i j 2 (by simp)).norm.integrable_sq

private lemma l2_opNorm_sq_eq_conjTranspose_mul' {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (B : Matrix m n ℂ) : ‖B‖ ^ 2 = ‖Bᴴ * B‖ := by
  classical
  rw [← Matrix.l2_opNorm_conjTranspose B, ← l2_opNorm_mul_conjTranspose_self_eq',
    Matrix.conjTranspose_conjTranspose]

private lemma wirtingerDeriv_comp_clm' {E W₁ W₂ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup W₁] [NormedSpace ℂ W₁]
    [NormedAddCommGroup W₂] [NormedSpace ℂ W₂]
    (T : W₁ →L[ℂ] W₂) {f : E → W₁} {X : E} (hf : DifferentiableAt ℝ f X) (H : E) :
    TauCeti.wirtingerDeriv (fun Y ↦ T (f Y)) X H = T (TauCeti.wirtingerDeriv f X H) := by
  have hfd : HasFDerivAt (fun Y ↦ T (f Y)) ((T.restrictScalars ℝ).comp (fderiv ℝ f X)) X :=
    (T.restrictScalars ℝ).hasFDerivAt.comp X hf.hasFDerivAt
  rw [TauCeti.wirtingerDeriv_apply, TauCeti.wirtingerDeriv_apply, hfd.fderiv]
  simp [map_sub, map_smul]

private def matrixTraceCLM' (n : Type*) [Fintype n] [DecidableEq n] : Matrix n n ℂ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := Matrix.trace
      map_add' := Matrix.trace_add
      map_smul' := fun c B ↦ by simp [Matrix.trace_smul] }
    (Fintype.card n : ℝ) Matrix.norm_trace_le_card_mul_l2_opNorm

/-- **Poincaré variance bound for the normalized Stieltjes transform** `N_r⁻¹ Re Tr Q(z)`:
`Var(N_r⁻¹ Re Tr Q(z)) = O(N_r⁻² |z|⁻⁴)`. -/
theorem variance_inv_card_mul_trace_resolventMat_le {K : ℕ} {ιr ιt : Type*}
    [Fintype ιr] [DecidableEq ιr] [Fintype ιt] [DecidableEq ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ)
    {z : ℝ} (hz : z < 0) :
    variance (fun X ↦ (Fintype.card ιr : ℝ)⁻¹ *
        (resolventMat (sumFactorMatrix A X Atilde) z).trace.re)
        (stochGaussianMeasure L M) ≤
      2 * (Fintype.card ιr : ℝ)⁻¹ ^ 2 * (-z)⁻¹ ^ 4 *
        (∑ l : Fin K, (M l : ℝ)⁻¹ * ‖(Atilde l)ᴴ * Atilde l‖ * ‖A l * (A l)ᴴ‖) *
        ((Fintype.card ιr : ℝ) * ∑ l : Fin K,
          ((Fintype.card ιt : ℝ) / (M l : ℝ)) * ‖A l * (A l)ᴴ‖ * ‖(Atilde l)ᴴ * Atilde l‖) := by
  let μ := stochGaussianMeasure L M
  let v : Fin K → ℝ≥0 := fun k' ↦ ⟨(M k' : ℝ)⁻¹, inv_nonneg.mpr (Nat.cast_nonneg _)⟩
  let f : (∀ k, Matrix (Fin (L k)) (Fin (M k)) ℂ) → ℝ :=
    fun X ↦ (Fintype.card ιr : ℝ)⁻¹ * (resolventMat (sumFactorMatrix A X Atilde) z).trace.re
  have hmz : 0 < -z := neg_pos.mpr hz
  have hf_cd : ContDiff ℝ 1 f := by
    have hQ := contDiff_resolventMat_sumFactorMatrix A Atilde hz
    exact contDiff_const.mul (Complex.reCLM.contDiff.comp ((Matrix.traceCLM ιr).contDiff.comp hQ))
  have hf_memLp : MemLp f 2 μ := by
    have hmeas_f : AEStronglyMeasurable f μ := hf_cd.continuous.aestronglyMeasurable
    refine MemLp.of_bound hmeas_f (-z)⁻¹ (Eventually.of_forall fun X ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    have htr : |(resolventMat (sumFactorMatrix A X Atilde) z).trace.re| ≤
        (Fintype.card ιr : ℝ) * (-z)⁻¹ :=
      (Complex.abs_re_le_norm _).trans ((Matrix.norm_trace_le_card_mul_l2_opNorm _).trans
        (mul_le_mul_of_nonneg_left (l2_opNorm_resolventMat_le _ hz) (Nat.cast_nonneg _)))
    by_cases h0 : (Fintype.card ιr : ℝ) = 0
    · simp only [h0, inv_zero, zero_mul]
      exact inv_nonneg.mpr hmz.le
    · calc (Fintype.card ιr : ℝ)⁻¹ * |(resolventMat (sumFactorMatrix A X Atilde) z).trace.re|
          ≤ (Fintype.card ιr : ℝ)⁻¹ * ((Fintype.card ιr : ℝ) * (-z)⁻¹) :=
            mul_le_mul_of_nonneg_left htr (inv_nonneg.mpr (Nat.cast_nonneg _))
        _ = (-z)⁻¹ := by rw [← mul_assoc, inv_mul_cancel₀ h0, one_mul]
  let Lc : Matrix ιr ιr ℂ →L[ℂ] ℂ :=
    (((Fintype.card ιr : ℝ)⁻¹ : ℂ) • matrixTraceCLM' ιr)
  have hfun_c : (fun Y ↦ (f Y : ℂ)) = fun Y ↦ Lc (resolventMat (sumFactorMatrix A Y Atilde) z) := by
    funext Y
    have htr_real : ((resolventMat (sumFactorMatrix A Y Atilde) z).trace.re : ℂ) =
        (resolventMat (sumFactorMatrix A Y Atilde) z).trace := by
      have hH := (resolventMat_posDef (sumFactorMatrix A Y Atilde) hz).isHermitian
      have hconj : star (resolventMat (sumFactorMatrix A Y Atilde) z).trace =
          (resolventMat (sumFactorMatrix A Y Atilde) z).trace := by
        rw [← Matrix.trace_conjTranspose, hH.eq]
      exact Complex.conj_eq_iff_re.mp hconj
    simp only [f, Lc, Complex.ofReal_mul, smul_apply, matrixTraceCLM', LinearMap.mkContinuous_apply,
      LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, htr_real]
    push_cast; rfl
  have hderiv : ∀ l t m X,
      TauCeti.wirtingerDeriv (fun Y ↦ (f Y : ℂ)) X (Pi.single l (Matrix.single t m (1 : ℂ))) =
        -(((Fintype.card ιr : ℝ)⁻¹ : ℂ) *
          (Atilde l * (sumFactorMatrix A X Atilde)ᴴ *
            resolventMat (sumFactorMatrix A X Atilde) z *
            resolventMat (sumFactorMatrix A X Atilde) z * A l) m t) := fun l t m X ↦ by
    have hQd := ((contDiff_resolventMat_sumFactorMatrix A Atilde hz).differentiable one_ne_zero) X
    rw [hfun_c, wirtingerDeriv_comp_clm' Lc hQd, wirtingerDeriv_resolventMat_single A Atilde hz]
    simp only [Lc, smul_apply, matrixTraceCLM', LinearMap.mkContinuous_apply,
      LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, Matrix.trace_neg, mul_neg]
    congr 2
    set Q := resolventMat (sumFactorMatrix A X Atilde) z
    set Z := sumFactorMatrix A X Atilde
    have hcyc : (Q * (A l * Matrix.single t m (1 : ℂ) * Atilde l) * Zᴴ * Q).trace =
        (Atilde l * Zᴴ * Q * Q * A l * Matrix.single t m (1 : ℂ)).trace := by
      calc (Q * (A l * Matrix.single t m (1 : ℂ) * Atilde l) * Zᴴ * Q).trace
          = ((Q * A l * Matrix.single t m (1 : ℂ)) * (Atilde l * Zᴴ * Q)).trace := by
            simp only [Matrix.mul_assoc]
        _ = ((Atilde l * Zᴴ * Q) * (Q * A l * Matrix.single t m (1 : ℂ))).trace :=
            Matrix.trace_mul_comm _ _
        _ = (Atilde l * Zᴴ * Q * Q * A l * Matrix.single t m (1 : ℂ)).trace := by
            simp only [Matrix.mul_assoc]
    rw [hcyc, Matrix.trace_mul_single]
    simp only [MulOpposite.op_one, one_smul]
  have hpt : ∀ (l : Fin K) (X : ∀ k', Matrix (Fin (L k')) (Fin (M k')) ℂ),
      ∑ t : Fin (L l), ∑ m : Fin (M l),
        ‖TauCeti.wirtingerDeriv (fun Y ↦ (f Y : ℂ)) X
          (Pi.single l (Matrix.single t m 1))‖ ^ 2 ≤
        (Fintype.card ιr : ℝ)⁻¹ ^ 2 * (-z)⁻¹ ^ 4 *
          (‖(Atilde l)ᴴ * Atilde l‖ * ‖A l * (A l)ᴴ‖) *
          frobSq (sumFactorMatrix A X Atilde) := fun l X ↦ by
    let Z := sumFactorMatrix A X Atilde
    let Q := resolventMat Z z
    let B : Matrix (Fin (M l)) (Fin (L l)) ℂ := Atilde l * Zᴴ * Q * Q * A l
    have hsum_eq : ∑ t : Fin (L l), ∑ m : Fin (M l),
          ‖TauCeti.wirtingerDeriv (fun Y ↦ (f Y : ℂ)) X
            (Pi.single l (Matrix.single t m 1))‖ ^ 2 =
        (Fintype.card ιr : ℝ)⁻¹ ^ 2 * frobSq B := by
      have hterm : ∀ t m,
          ‖TauCeti.wirtingerDeriv (fun Y ↦ (f Y : ℂ)) X
            (Pi.single l (Matrix.single t m 1))‖ ^ 2 =
            (Fintype.card ιr : ℝ)⁻¹ ^ 2 * ‖B m t‖ ^ 2 := fun t m ↦ by
        rw [hderiv l t m X, norm_neg, norm_mul, ← Complex.ofReal_inv, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), mul_pow]
      simp_rw [hterm, ← Finset.mul_sum]; rw [Finset.sum_comm, ← frobSq_eq_sum]
    rw [hsum_eq]
    have hfac : B = Atilde l * Zᴴ * (Q * Q * A l) := by simp only [B, Matrix.mul_assoc]
    have hfrob' := hfac ▸ frobSq_mul_mul_le (Atilde l) Zᴴ (Q * Q * A l)
    rw [frobSq_conjTranspose] at hfrob'
    have hR : ‖Q * Q * A l‖ ≤ (-z)⁻¹ ^ 2 * ‖A l‖ := by
      calc ‖Q * Q * A l‖ ≤ ‖Q * Q‖ * ‖A l‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (‖Q‖ * ‖Q‖) * ‖A l‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
        _ ≤ ((-z)⁻¹ * (-z)⁻¹) * ‖A l‖ := mul_le_mul_of_nonneg_right
            (mul_le_mul (l2_opNorm_resolventMat_le Z hz) (l2_opNorm_resolventMat_le Z hz)
              (norm_nonneg _) (inv_nonneg.mpr hmz.le)) (norm_nonneg _)
        _ = (-z)⁻¹ ^ 2 * ‖A l‖ := by ring
    have hRsq : ‖Q * Q * A l‖ ^ 2 ≤ ((-z)⁻¹ ^ 2 * ‖A l‖) ^ 2 := by
      nlinarith [norm_nonneg (Q * Q * A l)]
    have hbd : frobSq B ≤ ((-z)⁻¹ ^ 4 * (‖(Atilde l)ᴴ * Atilde l‖ * ‖A l * (A l)ᴴ‖)) *
        frobSq Z := by
      calc frobSq B ≤ ‖Atilde l‖ ^ 2 * frobSq Z * ‖Q * Q * A l‖ ^ 2 := hfrob'
        _ ≤ ‖Atilde l‖ ^ 2 * frobSq Z * ((-z)⁻¹ ^ 2 * ‖A l‖) ^ 2 :=
            mul_le_mul_of_nonneg_left hRsq (mul_nonneg (sq_nonneg _) (frobSq_nonneg Z))
        _ = ((-z)⁻¹ ^ 4 * (‖Atilde l‖ ^ 2 * ‖A l‖ ^ 2)) * frobSq Z := by ring
        _ = ((-z)⁻¹ ^ 4 * (‖(Atilde l)ᴴ * Atilde l‖ * ‖A l * (A l)ᴴ‖)) * frobSq Z := by
            rw [l2_opNorm_sq_eq_conjTranspose_mul' (Atilde l),
              l2_opNorm_mul_conjTranspose_self_eq' (A l)]
    exact (mul_le_mul_of_nonneg_left hbd (sq_nonneg _)).trans_eq (by ring)
  have hfrob_int : Integrable (fun X ↦ frobSq (sumFactorMatrix A X Atilde)) μ :=
    integrable_frobSq_sumFactorMatrix' A Atilde
  have hd_memLp : ∀ l t m, MemLp (fun X ↦ TauCeti.wirtingerDeriv (fun Y ↦ (f Y : ℂ)) X
      (Pi.single l (Matrix.single t m (1 : ℂ)))) 2 μ := fun l t m ↦ by
    have hcont : Continuous (fun X ↦ TauCeti.wirtingerDeriv (fun Y ↦ (f Y : ℂ)) X
        (Pi.single l (Matrix.single t m (1 : ℂ)))) := by
      have hQ := (contDiff_resolventMat_sumFactorMatrix A Atilde hz).continuous
      have hZ : Continuous (fun X ↦ sumFactorMatrix A X Atilde) := by
        have hsum_eq : (fun X ↦ sumFactorMatrix A X Atilde) =
            fun X ↦ ∑ k : Fin K, A k * X k * Atilde k :=
          funext fun X ↦ sumFactorMatrix_def A X Atilde
        rw [hsum_eq]
        have hind : ∀ s : Finset (Fin K),
            Continuous (fun X : ∀ k, Matrix (Fin (L k)) (Fin (M k)) ℂ ↦
              ∑ k ∈ s, A k * X k * Atilde k) := by
          intro s
          induction s using Finset.induction with
          | empty => simpa using continuous_const
          | @insert a s ha ih =>
            have h' : (fun X : ∀ k, Matrix (Fin (L k)) (Fin (M k)) ℂ ↦
                ∑ k ∈ insert a s, A k * X k * Atilde k) =
                fun X ↦ (A a * X a * Atilde a) + ∑ k ∈ s, A k * X k * Atilde k :=
              funext fun X ↦ Finset.sum_insert ha
            rw [h']
            exact ((continuous_const.matrix_mul (continuous_apply a)).matrix_mul
              continuous_const).add ih
        exact hind Finset.univ
      have hZh : Continuous (fun X ↦ (sumFactorMatrix A X Atilde)ᴴ) :=
        continuous_pi fun i ↦ continuous_pi fun j ↦
          continuous_star.comp ((continuous_apply i).comp ((continuous_apply j).comp hZ))
      have hprod : Continuous (fun X ↦ Atilde l * (sumFactorMatrix A X Atilde)ᴴ *
          resolventMat (sumFactorMatrix A X Atilde) z *
          resolventMat (sumFactorMatrix A X Atilde) z * A l) :=
        (((continuous_const.matrix_mul hZh).matrix_mul hQ).matrix_mul hQ).matrix_mul
          continuous_const
      have hfun : (fun X ↦ TauCeti.wirtingerDeriv (fun Y ↦ (f Y : ℂ)) X
          (Pi.single l (Matrix.single t m (1 : ℂ)))) = fun X ↦
            -(((Fintype.card ιr : ℝ)⁻¹ : ℂ) *
              (Atilde l * (sumFactorMatrix A X Atilde)ᴴ *
                resolventMat (sumFactorMatrix A X Atilde) z *
                resolventMat (sumFactorMatrix A X Atilde) z * A l) m t) :=
        funext fun X ↦ hderiv l t m X
      rw [hfun]
      exact (continuous_const.mul ((continuous_apply t).comp ((continuous_apply m).comp hprod))).neg
    refine (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr ?_
    refine (hfrob_int.const_mul ((Fintype.card ιr : ℝ)⁻¹ ^ 2 * (-z)⁻¹ ^ 4 *
      (‖(Atilde l)ᴴ * Atilde l‖ * ‖A l * (A l)ᴴ‖))).mono'
        (hcont.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun X ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 : ‖TauCeti.wirtingerDeriv (fun Y ↦ (f Y : ℂ)) X
          (Pi.single l (Matrix.single t m (1 : ℂ)))‖ ^ 2 ≤
        ∑ m' : Fin (M l), ‖TauCeti.wirtingerDeriv (fun Y ↦ (f Y : ℂ)) X
          (Pi.single l (Matrix.single t m' (1 : ℂ)))‖ ^ 2 :=
      Finset.single_le_sum (f := fun m' ↦
        ‖TauCeti.wirtingerDeriv (fun Y ↦ (f Y : ℂ)) X
          (Pi.single l (Matrix.single t m' (1 : ℂ)))‖ ^ 2)
        (fun m' _ ↦ sq_nonneg _) (Finset.mem_univ m)
    have h2 : ∑ m' : Fin (M l), ‖TauCeti.wirtingerDeriv (fun Y ↦ (f Y : ℂ)) X
          (Pi.single l (Matrix.single t m' (1 : ℂ)))‖ ^ 2 ≤
        ∑ t' : Fin (L l), ∑ m' : Fin (M l), ‖TauCeti.wirtingerDeriv (fun Y ↦ (f Y : ℂ)) X
          (Pi.single l (Matrix.single t' m' (1 : ℂ)))‖ ^ 2 :=
      Finset.single_le_sum (f := fun t' ↦ ∑ m' : Fin (M l),
        ‖TauCeti.wirtingerDeriv (fun Y ↦ (f Y : ℂ)) X
          (Pi.single l (Matrix.single t' m' (1 : ℂ)))‖ ^ 2)
        (fun t' _ ↦ Finset.sum_nonneg fun m' _ ↦ sq_nonneg _) (Finset.mem_univ t)
    exact (h1.trans h2).trans (hpt l X)
  have hP := variance_le_complexGaussianMatrixPi L M v hf_cd
    (by rw [← stochGaussianMeasure_def]; exact hf_memLp)
    (fun l t m ↦ by rw [← stochGaussianMeasure_def]; exact hd_memLp l t m)
  rw [← stochGaussianMeasure_def] at hP
  have hsum_l : ∀ l : Fin K, ∑ t : Fin (L l), ∑ m : Fin (M l), ∫ X,
        ‖TauCeti.wirtingerDeriv (fun Y ↦ (f Y : ℂ)) X
          (Pi.single l (Matrix.single t m 1))‖ ^ 2 ∂μ ≤
      (Fintype.card ιr : ℝ)⁻¹ ^ 2 * (-z)⁻¹ ^ 4 * (‖(Atilde l)ᴴ * Atilde l‖ * ‖A l * (A l)ᴴ‖) *
        ∫ X, frobSq (sumFactorMatrix A X Atilde) ∂μ := fun l ↦ by
    have hsq_int : ∀ t m, Integrable (fun X ↦
        ‖TauCeti.wirtingerDeriv (fun Y ↦ (f Y : ℂ)) X
          (Pi.single l (Matrix.single t m 1))‖ ^ 2) μ := fun t m ↦
      (hd_memLp l t m).norm.integrable_sq
    have hsum_int : Integrable (fun X ↦ ∑ t : Fin (L l), ∑ m : Fin (M l),
        ‖TauCeti.wirtingerDeriv (fun Y ↦ (f Y : ℂ)) X
          (Pi.single l (Matrix.single t m 1))‖ ^ 2) μ :=
      integrable_finset_sum_fun Finset.univ fun t _ ↦
        integrable_finset_sum_fun Finset.univ fun m _ ↦ hsq_int t m
    have houter : ∑ t : Fin (L l), ∑ m : Fin (M l), ∫ X,
          ‖TauCeti.wirtingerDeriv (fun Y ↦ (f Y : ℂ)) X
            (Pi.single l (Matrix.single t m 1))‖ ^ 2 ∂μ =
        ∫ X, ∑ t : Fin (L l), ∑ m : Fin (M l),
          ‖TauCeti.wirtingerDeriv (fun Y ↦ (f Y : ℂ)) X
            (Pi.single l (Matrix.single t m 1))‖ ^ 2 ∂μ := by
      calc ∑ t : Fin (L l), ∑ m : Fin (M l), ∫ X,
            ‖TauCeti.wirtingerDeriv (fun Y ↦ (f Y : ℂ)) X
              (Pi.single l (Matrix.single t m 1))‖ ^ 2 ∂μ
          = ∑ t : Fin (L l), ∫ X, ∑ m : Fin (M l),
              ‖TauCeti.wirtingerDeriv (fun Y ↦ (f Y : ℂ)) X
                (Pi.single l (Matrix.single t m 1))‖ ^ 2 ∂μ :=
            Finset.sum_congr rfl fun t _ ↦
              (integral_finset_sum_fun Finset.univ fun m _ ↦ hsq_int t m).symm
        _ = ∫ X, ∑ t : Fin (L l), ∑ m : Fin (M l),
              ‖TauCeti.wirtingerDeriv (fun Y ↦ (f Y : ℂ)) X
                (Pi.single l (Matrix.single t m 1))‖ ^ 2 ∂μ :=
            (integral_finset_sum_fun Finset.univ fun t _ ↦
              integrable_finset_sum_fun Finset.univ fun m _ ↦ hsq_int t m).symm
    rw [houter, ← integral_const_mul]
    exact integral_mono hsum_int (hfrob_int.const_mul _) (hpt l)
  have h1 : variance f μ ≤ 2 * (Fintype.card ιr : ℝ)⁻¹ ^ 2 * (-z)⁻¹ ^ 4 *
      (∑ l : Fin K, (M l : ℝ)⁻¹ * ‖(Atilde l)ᴴ * Atilde l‖ * ‖A l * (A l)ᴴ‖) *
      ∫ X, frobSq (sumFactorMatrix A X Atilde) ∂μ := by
    refine hP.trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦
      mul_le_mul_of_nonneg_left (hsum_l l) (inv_nonneg.mpr (Nat.cast_nonneg _)))
        (by norm_num)).trans_eq ?_)
    have : ∑ l : Fin K, (M l : ℝ)⁻¹ * ((Fintype.card ιr : ℝ)⁻¹ ^ 2 * (-z)⁻¹ ^ 4 *
          (‖(Atilde l)ᴴ * Atilde l‖ * ‖A l * (A l)ᴴ‖) *
          ∫ X, frobSq (sumFactorMatrix A X Atilde) ∂μ) =
        ((Fintype.card ιr : ℝ)⁻¹ ^ 2 * (-z)⁻¹ ^ 4 *
          ∫ X, frobSq (sumFactorMatrix A X Atilde) ∂μ) *
          ∑ l : Fin K, (M l : ℝ)⁻¹ * ‖(Atilde l)ᴴ * Atilde l‖ * ‖A l * (A l)ᴴ‖ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [this]; ring
  have hc_nn : 0 ≤ 2 * (Fintype.card ιr : ℝ)⁻¹ ^ 2 * (-z)⁻¹ ^ 4 *
      ∑ l : Fin K, (M l : ℝ)⁻¹ * ‖(Atilde l)ᴴ * Atilde l‖ * ‖A l * (A l)ᴴ‖ :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
  exact h1.trans (mul_le_mul_of_nonneg_left (integral_frobSq_sumFactorMatrix_le A Atilde) hc_nn)

/-! ### 2. Tail Bounds and Almost-Sure Stieltjes Fluctuation Concentration -/

/-- Quantitative large-`|z|` bound `1 - M_val * N_r⁻¹ * Re Tr Θ(-M_val) ≤ Cr / M_val`. -/
theorem one_sub_mul_inv_card_trace_thetaReceive_le {K N_r : ℕ} [NeZero K] [NeZero N_r]
    {ιt : Type*} [Fintype ιt] [DecidableEq ιt] {M : Fin K → ℕ}
    {Ω : Fin K → Matrix (Fin N_r) (Fin N_r) ℂ} {Ωtilde : Fin K → Matrix ιt ιt ℂ}
    (hΩ : ∀ k, (Ω k).PosSemidef) (hΩ_tr : ∀ k, 0 < (Ω k).trace.re)
    (hΩt : ∀ k, (Ωtilde k).PosSemidef) (hΩt_tr : ∀ k, 0 < (Ωtilde k).trace.re)
    (hM : ∀ k, 0 < M k) {M_val : ℝ} (hMv : 0 < M_val) :
    1 - M_val * (N_r : ℝ)⁻¹ *
        (thetaReceive Ω (-M_val) (resolventDeltaTilde Ω Ωtilde M (-M_val))).trace.re ≤
      (∑ l : Fin K, ‖Ω l‖ * (M l : ℝ)⁻¹ * (Ωtilde l).trace.re) / M_val := by
  have hz : -M_val < 0 := neg_lt_zero.mpr hMv
  let δ := resolventDelta Ω Ωtilde M (-M_val)
  let δtilde := resolventDeltaTilde Ω Ωtilde M (-M_val)
  have hfp := isResolventFixedPoint_resolventDelta hΩ hΩ_tr hΩt hΩt_tr hM hz
  have hpos := ((isResolventFixedPoint_iff Ω Ωtilde M (-M_val) δ δtilde).mp hfp).1
  have hδt_le : ∀ k, δtilde k ≤ (M_val * (M k : ℝ))⁻¹ * (Ωtilde k).trace.re := fun k ↦ by
    have h := (fpStepTransmit_pos_and_le hΩt hΩt_tr hM hz (fun j ↦ (hpos j).1.le) k).2
    rw [neg_neg] at h
    rwa [← congrFun ((isResolventFixedPoint_iff Ω Ωtilde M (-M_val) δ δtilde).mp hfp).2.2 k] at h
  let D : Matrix (Fin N_r) (Fin N_r) ℂ := ∑ k : Fin K, (δtilde k : ℂ) • Ω k
  have hD_psd : D.PosSemidef := Matrix.posSemidef_sum Finset.univ fun k _ ↦
    (hΩ k).smul (Complex.nonneg_iff.mpr ⟨(hpos k).2.le, rfl⟩)
  have h1D_pd : (1 + D).PosDef := Matrix.PosDef.one.add_posSemidef hD_psd
  have hMΘ : (M_val : ℂ) • thetaReceive Ω (-M_val) δtilde = (1 + D)⁻¹ := by
    rw [thetaReceive_def, show -(-M_val)⁻¹ = M_val⁻¹ by ring, smul_smul]
    have : (M_val : ℂ) * ((M_val⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ hMv.ne', Complex.ofReal_one]
    rw [this, one_smul]
  have hsub_eq : (1 : Matrix (Fin N_r) (Fin N_r) ℂ) - (1 + D)⁻¹ = D * (1 + D)⁻¹ := by
    have hmul : (1 + D) * (1 + D)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h1D_pd.isUnit)
    calc (1 : Matrix (Fin N_r) (Fin N_r) ℂ) - (1 + D)⁻¹
        = (1 + D) * (1 + D)⁻¹ - (1 + D)⁻¹ := by rw [hmul]
      _ = D * (1 + D)⁻¹ := by rw [Matrix.add_mul, Matrix.one_mul, add_sub_cancel_left]
  have hinv_le_one : ((1 : Matrix (Fin N_r) (Fin N_r) ℂ) - (1 + D)⁻¹).PosSemidef := by
    have h1 : (1 : Matrix (Fin N_r) (Fin N_r) ℂ) ≤ 1 + D := by
      rw [Matrix.le_iff, add_sub_cancel_left]; exact hD_psd
    exact Matrix.le_iff.mp (by simpa only [inv_one] using Matrix.PosDef.one.inv_le_inv h1)
  have htr_le : (D * (1 + D)⁻¹).trace.re ≤ D.trace.re := by
    have hnn := hD_psd.re_trace_mul_nonneg hinv_le_one
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub] at hnn
    change 0 ≤ (D.trace - (D * (1 + D)⁻¹).trace).re at hnn
    rw [Complex.sub_re] at hnn
    linarith
  have hD_tr : D.trace.re ≤ (N_r : ℝ) *
      (∑ l : Fin K, ‖Ω l‖ * (M l : ℝ)⁻¹ * (Ωtilde l).trace.re) / M_val := by
    have hsum : D.trace.re = ∑ l : Fin K, δtilde l * (Ω l).trace.re := by
      dsimp only [D]
      rw [Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    rw [hsum, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    have hΩl : (Ω l).trace.re ≤ (N_r : ℝ) * ‖Ω l‖ := by
      simpa [Fintype.card_fin] using re_trace_le_card_mul_l2_opNorm' (Ω l)
    calc δtilde l * (Ω l).trace.re
        ≤ ((M_val * (M l : ℝ))⁻¹ * (Ωtilde l).trace.re) * ((N_r : ℝ) * ‖Ω l‖) :=
          mul_le_mul (hδt_le l) hΩl (hΩ_tr l).le (by have := (hΩt_tr l).le; positivity)
      _ = (N_r : ℝ) * (‖Ω l‖ * (M l : ℝ)⁻¹ * (Ωtilde l).trace.re) * M_val⁻¹ := by
          rw [mul_inv]; ring
  have hNr_pos : (0 : ℝ) < N_r := Nat.cast_pos.mpr (NeZero.pos N_r)
  have hlhs : (N_r : ℝ) - M_val * (thetaReceive Ω (-M_val) δtilde).trace.re =
      (D * (1 + D)⁻¹).trace.re := by
    have h1 : ((1 : Matrix (Fin N_r) (Fin N_r) ℂ) - (1 + D)⁻¹).trace.re =
        (N_r : ℝ) - M_val * (thetaReceive Ω (-M_val) δtilde).trace.re := by
      rw [← hMΘ, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, Matrix.trace_smul,
        smul_eq_mul, Complex.sub_re, Complex.natCast_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
    rw [← hsub_eq, h1]
  have hdiv := div_le_div_of_nonneg_right (hlhs ▸ htr_le.trans hD_tr) hNr_pos.le
  have h1 : ((N_r : ℝ) - M_val * (thetaReceive Ω (-M_val) δtilde).trace.re) / (N_r : ℝ) =
      1 - M_val * (N_r : ℝ)⁻¹ * (thetaReceive Ω (-M_val) δtilde).trace.re := by
    field_simp [hNr_pos.ne']
  have h2 : (N_r : ℝ) * (∑ l : Fin K, ‖Ω l‖ * (M l : ℝ)⁻¹ * (Ωtilde l).trace.re) / M_val /
      (N_r : ℝ) = (∑ l : Fin K, ‖Ω l‖ * (M l : ℝ)⁻¹ * (Ωtilde l).trace.re) / M_val := by
    field_simp [hNr_pos.ne']
  rwa [h1, h2] at hdiv

/-- Tail mass bound `μ([M_val, ∞)) ≤ 2 (1 - M_val ∫ (x + M_val)⁻¹ dμ)` for probability measures
supported on `[0, ∞)`. -/
theorem prob_Ici_le_two_mul_one_sub_stieltjes (μ : ProbabilityMeasure ℝ)
    (hsupp : ∀ᵐ x ∂(μ : Measure ℝ), 0 ≤ x) {M_val : ℝ} (hMv : 0 < M_val) :
    (μ : Measure ℝ).real (Set.Ici M_val) ≤
      2 * (1 - M_val * ∫ x, (x - (-M_val))⁻¹ ∂(μ : Measure ℝ)) := by
  have hint_ind : Integrable (Set.indicator (Set.Ici M_val) (fun _ ↦ (1 / 2 : ℝ)))
      (μ : Measure ℝ) :=
    (integrable_const _).indicator measurableSet_Ici
  have hint_st : Integrable (fun x : ℝ ↦ 1 - M_val * (x - (-M_val))⁻¹) (μ : Measure ℝ) := by
    have hbdd : ∀ᵐ x ∂(μ : Measure ℝ), ‖1 - M_val * (x - (-M_val))⁻¹‖ ≤ 1 := by
      filter_upwards [hsupp] with x hx
      rw [Real.norm_eq_abs, abs_le]
      have hpos : 0 < x + M_val := by linarith
      have h1 : 0 ≤ M_val * (x + M_val)⁻¹ := by positivity
      have h2 : M_val * (x + M_val)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one hpos]; linarith
      simp only [sub_neg_eq_add]; constructor <;> linarith
    have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ 1 - M_val * (x - (-M_val))⁻¹)
        (μ : Measure ℝ) :=
      (measurable_const.sub
        (measurable_const.mul ((measurable_id.sub measurable_const).inv))).aestronglyMeasurable
    exact Integrable.of_bound hmeas 1 hbdd
  have hle_ae : ∀ᵐ x ∂(μ : Measure ℝ),
      Set.indicator (Set.Ici M_val) (fun _ ↦ (1 / 2 : ℝ)) x ≤ 1 - M_val * (x - (-M_val))⁻¹ := by
    filter_upwards [hsupp] with x hx
    simp only [sub_neg_eq_add, Set.indicator_apply, Set.mem_Ici]
    split_ifs with hM
    · have hpos : 0 < x + M_val := by linarith
      have : M_val * (x + M_val)⁻¹ ≤ 1 / 2 := by
        rw [← div_eq_mul_inv, div_le_div_iff₀ hpos (by norm_num)]; linarith
      linarith
    · have hpos : 0 < x + M_val := by linarith
      have : M_val * (x + M_val)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one hpos]; linarith
      linarith
  have hint_le := integral_mono_ae hint_ind hint_st hle_ae
  rw [integral_indicator_const _ measurableSet_Ici, smul_eq_mul,
    integral_sub (integrable_const 1), integral_const, smul_eq_mul,
    probReal_univ, one_mul, integral_const_mul] at hint_le
  · linarith
  · have hsub := (integrable_const (1 : ℝ) (μ := (μ : Measure ℝ))).sub hint_st
    exact hsub.congr (Eventually.of_forall fun x ↦ by dsimp only [Pi.sub_apply]; ring)

/-- Almost-sure convergence of the centered Stieltjes transform fluctuations
`N_r⁻¹ Re Tr Q_n(q) - 𝔼[N_r⁻¹ Re Tr Q_n(q)] → 0` via Chebyshev and Borel–Cantelli. -/
theorem tendsto_stieltjes_fluct_ae {K : ℕ}
    (N_r N_t : ℕ → ℕ) [∀ n, NeZero (N_r n)] (L M : ℕ → Fin K → ℕ)
    (A : ∀ n k, Matrix (Fin (N_r n)) (Fin (L n k)) ℂ)
    (Atilde : ∀ n k, Matrix (Fin (M n k)) (Fin (N_t n)) ℂ)
    (hsum : Summable fun n ↦ ((N_r n : ℝ)⁻¹) ^ 2)
    {c_dim c_rt C_op : ℝ} (hc_dim : 0 < c_dim) (hc_rt : 0 < c_rt) (hC_op : 0 < C_op)
    (hEv_reg : ∀ᶠ n in atTop, 0 < N_r n ∧ 0 < N_t n ∧ (∀ k, 0 < M n k) ∧
      (∀ k, c_dim * (N_r n : ℝ) ≤ (M n k : ℝ)) ∧
      (N_t n : ℝ) ≤ c_rt⁻¹ * (N_r n : ℝ) ∧
      (∀ k, ‖A n k * (A n k)ᴴ‖ ≤ C_op) ∧
      (∀ k, ‖(Atilde n k)ᴴ * Atilde n k‖ ≤ C_op))
    (q : ℚ) (hq : q < 0) :
    ∀ᵐ ω ∂Measure.infinitePi (fun n ↦ stochGaussianMeasure (L n) (M n)),
      Tendsto (fun n ↦
        (N_r n : ℝ)⁻¹ *
          (resolventMat (sumFactorMatrix (A n) (ω n) (Atilde n)) (q : ℝ)).trace.re -
        ∫ X, (N_r n : ℝ)⁻¹ *
          (resolventMat (sumFactorMatrix (A n) X (Atilde n)) (q : ℝ)).trace.re
          ∂stochGaussianMeasure (L n) (M n)) atTop (𝓝 0) := by
  have hq' : (q : ℝ) < 0 := by exact_mod_cast hq
  let μn := fun n ↦ stochGaussianMeasure (L n) (M n)
  let μall := Measure.infinitePi μn
  let g := fun n X ↦ (N_r n : ℝ)⁻¹ *
    (resolventMat (sumFactorMatrix (A n) X (Atilde n)) (q : ℝ)).trace.re
  let B_S : ℝ := (K : ℝ) * C_op ^ 2 * c_dim⁻¹
  let B_E : ℝ := (K : ℝ) * C_op ^ 2 * c_rt⁻¹ * c_dim⁻¹
  have hvar_ev : ∀ᶠ n in atTop,
      variance (g n) (μn n) ≤ 2 * (-(q : ℝ))⁻¹ ^ 4 * B_S * B_E * ((N_r n : ℝ)⁻¹) ^ 2 := by
    filter_upwards [hEv_reg] with n ⟨hNr_pos, _, _, hM_lo, hNt_le, hOp_A, hOp_At⟩
    have hNr_r : (0 : ℝ) < N_r n := Nat.cast_pos.mpr hNr_pos
    have hMinv : ∀ k, (M n k : ℝ)⁻¹ ≤ c_dim⁻¹ * (N_r n : ℝ)⁻¹ := fun k ↦ by
      rw [← mul_inv]; exact inv_anti₀ (mul_pos hc_dim hNr_r) (hM_lo k)
    have hNt_div_M : ∀ k, (N_t n : ℝ) / (M n k : ℝ) ≤ c_rt⁻¹ * c_dim⁻¹ := fun k ↦ by
      rw [div_eq_mul_inv]
      calc (N_t n : ℝ) * (M n k : ℝ)⁻¹
          ≤ (c_rt⁻¹ * (N_r n : ℝ)) * (c_dim⁻¹ * (N_r n : ℝ)⁻¹) :=
            mul_le_mul hNt_le (hMinv k) (by positivity) (by positivity)
        _ = c_rt⁻¹ * c_dim⁻¹ := by
            rw [mul_assoc, mul_left_comm (N_r n : ℝ), mul_inv_cancel₀ hNr_r.ne', mul_one]
    have hS_le : ∑ l : Fin K, (M n l : ℝ)⁻¹ * ‖(Atilde n l)ᴴ * Atilde n l‖ *
          ‖A n l * (A n l)ᴴ‖ ≤ B_S * (N_r n : ℝ)⁻¹ := by
      calc _ ≤ ∑ _l : Fin K, (c_dim⁻¹ * (N_r n : ℝ)⁻¹) * C_op * C_op :=
            Finset.sum_le_sum fun l _ ↦ mul_le_mul (mul_le_mul (hMinv l) (hOp_At l)
              (norm_nonneg _) (by positivity)) (hOp_A l) (norm_nonneg _) (by positivity)
        _ = B_S * (N_r n : ℝ)⁻¹ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, B_S]
            ring
    have hE_le : (N_r n : ℝ) * ∑ l : Fin K,
          ((N_t n : ℝ) / (M n l : ℝ)) * ‖A n l * (A n l)ᴴ‖ * ‖(Atilde n l)ᴴ * Atilde n l‖ ≤
        B_E * (N_r n : ℝ) := by
      calc _ ≤ (N_r n : ℝ) * ∑ _l : Fin K, (c_rt⁻¹ * c_dim⁻¹) * C_op * C_op :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦
              mul_le_mul (mul_le_mul (hNt_div_M l) (hOp_A l) (norm_nonneg _) (by positivity))
                (hOp_At l) (norm_nonneg _) (by positivity)) hNr_r.le
        _ = B_E * (N_r n : ℝ) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, B_E]
            ring
    have hv := variance_inv_card_mul_trace_resolventMat_le (A n) (Atilde n) hq'
    simp only [Fintype.card_fin] at hv
    refine hv.trans ?_
    have hSE : (∑ l : Fin K, (M n l : ℝ)⁻¹ * ‖(Atilde n l)ᴴ * Atilde n l‖ *
          ‖A n l * (A n l)ᴴ‖) * ((N_r n : ℝ) * ∑ l : Fin K,
          ((N_t n : ℝ) / (M n l : ℝ)) * ‖A n l * (A n l)ᴴ‖ * ‖(Atilde n l)ᴴ * Atilde n l‖) ≤
        B_S * B_E := by
      have hnn_E : 0 ≤ (N_r n : ℝ) * ∑ l : Fin K,
          ((N_t n : ℝ) / (M n l : ℝ)) * ‖A n l * (A n l)ᴴ‖ * ‖(Atilde n l)ᴴ * Atilde n l‖ :=
        mul_nonneg hNr_r.le (Finset.sum_nonneg fun _ _ ↦ by positivity)
      calc _ ≤ (B_S * (N_r n : ℝ)⁻¹) * (B_E * (N_r n : ℝ)) :=
            mul_le_mul hS_le hE_le hnn_E (by positivity)
        _ = B_S * B_E := by
            rw [mul_assoc, mul_left_comm (N_r n : ℝ)⁻¹, inv_mul_cancel₀ hNr_r.ne', mul_one]
    calc 2 * (N_r n : ℝ)⁻¹ ^ 2 * (-(q : ℝ))⁻¹ ^ 4 * _ * _
        = 2 * (N_r n : ℝ)⁻¹ ^ 2 * (-(q : ℝ))⁻¹ ^ 4 * (_ * _) := by ring
      _ ≤ 2 * (N_r n : ℝ)⁻¹ ^ 2 * (-(q : ℝ))⁻¹ ^ 4 * (B_S * B_E) :=
          mul_le_mul_of_nonneg_left hSE (by positivity)
      _ = 2 * (-(q : ℝ))⁻¹ ^ 4 * B_S * B_E * ((N_r n : ℝ)⁻¹) ^ 2 := by ring
  have hae_m : ∀ m : ℕ, ∀ᵐ ω ∂μall,
      ∀ᶠ n in atTop, |g n (ω n) - ∫ X, g n X ∂μn n| < ((m + 1 : ℕ) : ℝ)⁻¹ := fun m ↦ by
    let ε : ℝ := ((m + 1 : ℕ) : ℝ)⁻¹
    have hε : 0 < ε := by positivity
    let s : ℕ → Set (∀ n, ∀ k, Matrix (Fin (L n k)) (Fin (M n k)) ℂ) :=
      fun n ↦ {ω | ε ≤ |g n (ω n) - ∫ X, g n X ∂μn n|}
    have hsum_s : ∑' n, μall (s n) ≠ ⊤ := by
      have hle_meas : ∀ n, μall (s n) ≤ ENNReal.ofReal (variance (g n) (μn n) / ε ^ 2) :=
        fun n ↦ by
          have hcont : Continuous (g n) :=
            continuous_const.mul (Complex.continuous_re.comp
              ((Matrix.traceCLM (Fin (N_r n))).continuous.comp
                (contDiff_resolventMat_sumFactorMatrix (A n) (Atilde n) hq').continuous))
          have hbnd : ∀ᵐ X ∂μn n, ‖g n X‖ ≤ (-(q : ℝ))⁻¹ :=
            Eventually.of_forall fun X ↦ by
              rw [Real.norm_eq_abs]; dsimp only [g]
              rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
              have hNr : (N_r n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (N_r n))
              have htr := (Complex.abs_re_le_norm _).trans
                ((Matrix.norm_trace_le_card_mul_l2_opNorm _).trans
                  (mul_le_mul_of_nonneg_left
                    (l2_opNorm_resolventMat_le (sumFactorMatrix (A n) X (Atilde n)) hq')
                    (Nat.cast_nonneg _)))
              rw [Fintype.card_fin] at htr
              calc (N_r n : ℝ)⁻¹ *
                    |(resolventMat (sumFactorMatrix (A n) X (Atilde n)) (q : ℝ)).trace.re|
                  ≤ (N_r n : ℝ)⁻¹ * ((N_r n : ℝ) * (-(q : ℝ))⁻¹) :=
                    mul_le_mul_of_nonneg_left htr (inv_nonneg.mpr (Nat.cast_nonneg _))
                _ = (-(q : ℝ))⁻¹ := by rw [← mul_assoc, inv_mul_cancel₀ hNr, one_mul]
          have hmem : MemLp (g n) 2 (μn n) :=
            MemLp.of_bound hcont.aestronglyMeasurable (-(q : ℝ))⁻¹ hbnd
          have hmeas_set : MeasurableSet {X | ε ≤ |g n X - ∫ Y, g n Y ∂μn n|} :=
            measurableSet_le measurable_const (hcont.sub continuous_const).abs.measurable
          have hpre : s n = (fun ω : ∀ n, ∀ k, Matrix (Fin (L n k)) (Fin (M n k)) ℂ ↦ ω n) ⁻¹'
              {X | ε ≤ |g n X - ∫ Y, g n Y ∂μn n|} := rfl
          have hmp := (measurePreserving_eval_infinitePi μn n).measure_preimage
            hmeas_set.nullMeasurableSet
          rw [hpre, hmp]
          exact meas_ge_le_variance_div_sq hmem hε
      have htail : Summable fun n ↦ variance (g n) (μn n) / ε ^ 2 := by
        have hdom : Summable fun n ↦ (2 * (-(q : ℝ))⁻¹ ^ 4 * B_S * B_E / ε ^ 2) *
            ((N_r n : ℝ)⁻¹) ^ 2 := hsum.mul_left _
        have hnn_var : ∀ n, 0 ≤ variance (g n) (μn n) / ε ^ 2 :=
          fun n ↦ div_nonneg (variance_nonneg _ _) (sq_nonneg _)
        obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hvar_ev
        refine (summable_nat_add_iff N₀).mp (Summable.of_nonneg_of_le
          (fun n ↦ hnn_var (n + N₀)) (fun n ↦ ?_)
          (hdom.comp_injective (add_left_injective N₀)))
        calc variance (g (n + N₀)) (μn (n + N₀)) / ε ^ 2
            ≤ (2 * (-(q : ℝ))⁻¹ ^ 4 * B_S * B_E * ((N_r (n + N₀) : ℝ)⁻¹) ^ 2) / ε ^ 2 :=
              div_le_div_of_nonneg_right (hN₀ (n + N₀) (Nat.le_add_left N₀ n)) (sq_nonneg _)
          _ = (2 * (-(q : ℝ))⁻¹ ^ 4 * B_S * B_E / ε ^ 2) * ((N_r (n + N₀) : ℝ)⁻¹) ^ 2 := by
              ring
      have hfin : ∑' n, ENNReal.ofReal (variance (g n) (μn n) / ε ^ 2) ≠ ⊤ :=
        htail.tsum_ofReal_ne_top
      exact ne_top_of_le_ne_top hfin (tsum_le_tsum hle_meas)
    have hbc := measure_limsup_atTop_eq_zero hsum_s
    rw [ae_iff]
    refine measure_mono_null (fun ω hω ↦ ?_) hbc
    simp only [Set.mem_ofPred_eq] at hω
    simp only [Filter.limsup_eq_iInf_iSup_of_nat, Set.iInf_eq_iInter, Set.iSup_eq_iUnion,
      Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq, s]
    intro N
    obtain ⟨n, hn, hnot⟩ := Filter.frequently_atTop.mp (Filter.not_eventually.mp hω) N
    exact ⟨n, hn, not_lt.mp hnot⟩
  filter_upwards [ae_all_iff.mpr hae_m] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  have hm' : ((m + 1 : ℕ) : ℝ)⁻¹ < ε := by simpa [one_div] using hm
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hω m)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]
  exact (hN n hn).trans hm'

/-! ### 3. Block-Diagonal Replication and Fixed-Point Invariance -/

private def blockRep (m' : ℕ) {p q : ℕ} (B : Matrix (Fin p) (Fin q) ℂ) :
    Matrix (Fin (m' * p)) (Fin (m' * q)) ℂ :=
  Matrix.of fun i j ↦
    if (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1 then
      B (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2
    else 0

private lemma blockRep_apply (m' : ℕ) {p q : ℕ} (B : Matrix (Fin p) (Fin q) ℂ)
    (a c : Fin m') (i : Fin p) (j : Fin q) :
    blockRep m' B (finProdFinEquiv (a, i)) (finProdFinEquiv (c, j)) =
      if a = c then B i j else 0 := by
  simp only [blockRep, Matrix.of_apply, Equiv.symm_apply_apply]

private lemma blockRep_mul (m' : ℕ) {p q r : ℕ} (B : Matrix (Fin p) (Fin q) ℂ)
    (C : Matrix (Fin q) (Fin r) ℂ) :
    blockRep m' B * blockRep m' C = blockRep m' (B * C) := by
  ext i j
  obtain ⟨⟨a, i₀⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨c, j₀⟩, rfl⟩ := finProdFinEquiv.surjective j
  rw [Matrix.mul_apply, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [blockRep_apply, mul_ite, ite_mul, zero_mul, mul_zero]
  rw [Finset.sum_eq_single a]
  · simp only [↓reduceIte]
    split_ifs with h
    · simp only [Matrix.mul_apply]
    · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · intro h; exact absurd (Finset.mem_univ a) h

private lemma blockRep_conjTranspose (m' : ℕ) {p q : ℕ} (B : Matrix (Fin p) (Fin q) ℂ) :
    (blockRep m' B)ᴴ = blockRep m' Bᴴ := by
  ext i j
  simp only [Matrix.conjTranspose_apply, blockRep, Matrix.of_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

private lemma blockRep_one (m' p : ℕ) :
    blockRep m' (1 : Matrix (Fin p) (Fin p) ℂ) = 1 := by
  ext i j
  simp only [blockRep, Matrix.of_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]
  · have hne : finProdFinEquiv.symm i ≠ finProdFinEquiv.symm j :=
      fun h ↦ hij (finProdFinEquiv.symm.injective h)
    by_cases h1 : (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1
    · have h2 : (finProdFinEquiv.symm i).2 ≠ (finProdFinEquiv.symm j).2 :=
        fun h2 ↦ hne (Prod.ext h1 h2)
      simp only [hij, ↓reduceIte, h1, h2]
    · simp only [hij, ↓reduceIte, h1]

private lemma blockRep_add (m' : ℕ) {p q : ℕ} (B C : Matrix (Fin p) (Fin q) ℂ) :
    blockRep m' (B + C) = blockRep m' B + blockRep m' C := by
  ext i j; simp only [blockRep, Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp

private lemma blockRep_smul (m' : ℕ) {p q : ℕ} (c : ℂ) (B : Matrix (Fin p) (Fin q) ℂ) :
    blockRep m' (c • B) = c • blockRep m' B := by
  ext i j; simp only [blockRep, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

private lemma blockRep_sum {ι : Type*} (s : Finset ι) (m' : ℕ) {p q : ℕ}
    (B : ι → Matrix (Fin p) (Fin q) ℂ) :
    blockRep m' (∑ k ∈ s, B k) = ∑ k ∈ s, blockRep m' (B k) := by
  ext i j
  simp only [blockRep, Matrix.of_apply, Matrix.sum_apply]
  split_ifs with h
  · rfl
  · simp

private lemma blockRep_inv_of_posDef (m' : ℕ) {p : ℕ} {B : Matrix (Fin p) (Fin p) ℂ}
    (hB : B.PosDef) : (blockRep m' B)⁻¹ = blockRep m' B⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [blockRep_mul, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hB.isUnit),
    blockRep_one]

private lemma trace_blockRep (m' : ℕ) {p : ℕ} (B : Matrix (Fin p) (Fin p) ℂ) :
    (blockRep m' B).trace = (m' : ℂ) * B.trace := by
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [blockRep_apply, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

private lemma trace_re_blockRep (m' : ℕ) {p : ℕ} (B : Matrix (Fin p) (Fin p) ℂ) :
    (blockRep m' B).trace.re = (m' : ℝ) * B.trace.re := by
  rw [trace_blockRep, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]

private lemma l2_opNorm_blockRep_le (m' : ℕ) {p q : ℕ} (B : Matrix (Fin p) (Fin q) ℂ) :
    ‖blockRep m' B‖ ≤ ‖B‖ := by
  rw [Matrix.l2_opNorm_def, LinearEquiv.trans_apply]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun v ↦ ?_
  have hsq : ‖((Matrix.toEuclideanLin (blockRep m' B)).toContinuousLinearMap) v‖ ^ 2 ≤
      (‖B‖ * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    let slice : Fin m' → EuclideanSpace ℂ (Fin q) :=
      fun a ↦ WithLp.toLp 2 (fun b : Fin q ↦ v (finProdFinEquiv (a, b)))
    have hcoord : ∀ (a : Fin m') (i : Fin p),
        (((Matrix.toEuclideanLin (blockRep m' B)).toContinuousLinearMap) v)
          (finProdFinEquiv (a, i)) =
        (((Matrix.toEuclideanLin B).toContinuousLinearMap) (slice a)) i := fun a i ↦ by
      simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct]
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      simp only [blockRep_apply, ite_mul, zero_mul]
      rw [Finset.sum_eq_single a]
      · simp [slice]
      · intro c _ hc; simp [Ne.symm hc]
      · intro h; exact absurd (Finset.mem_univ a) h
    have hblock : ∀ a : Fin m',
        ∑ i : Fin p, ‖(((Matrix.toEuclideanLin (blockRep m' B)).toContinuousLinearMap) v)
          (finProdFinEquiv (a, i))‖ ^ 2 ≤ ‖B‖ ^ 2 * ‖slice a‖ ^ 2 := fun a ↦ by
      simp_rw [hcoord a, ← EuclideanSpace.norm_sq_eq]
      have hle : ‖((Matrix.toEuclideanLin B).toContinuousLinearMap) (slice a)‖ ≤
          ‖B‖ * ‖slice a‖ := by
        simpa [Matrix.l2_opNorm_def] using
          ((Matrix.toEuclideanLin B).toContinuousLinearMap).le_opNorm (slice a)
      calc ‖((Matrix.toEuclideanLin B).toContinuousLinearMap) (slice a)‖ ^ 2
          ≤ (‖B‖ * ‖slice a‖) ^ 2 :=
            sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) |>.mpr hle
        _ = ‖B‖ ^ 2 * ‖slice a‖ ^ 2 := by ring
    calc ∑ a : Fin m', ∑ i : Fin p,
          ‖(((Matrix.toEuclideanLin (blockRep m' B)).toContinuousLinearMap) v)
            (finProdFinEquiv (a, i))‖ ^ 2
        ≤ ∑ a : Fin m', ‖B‖ ^ 2 * ‖slice a‖ ^ 2 := Finset.sum_le_sum fun a _ ↦ hblock a
      _ = ‖B‖ ^ 2 * ∑ a : Fin m', ‖slice a‖ ^ 2 := by rw [Finset.mul_sum]
      _ = ‖B‖ ^ 2 * ‖v‖ ^ 2 := by
          congr 1
          rw [EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [EuclideanSpace.norm_sq_eq]
      _ = (‖B‖ * ‖v‖) ^ 2 := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

private lemma thetaReceive_blockRep {K N_r : ℕ} (m' : ℕ)
    {Ω : Fin K → Matrix (Fin N_r) (Fin N_r) ℂ} (hΩ : ∀ k, (Ω k).PosSemidef)
    {z : ℝ} {δtilde : Fin K → ℝ} (hδ : ∀ k, 0 ≤ δtilde k) :
    thetaReceive (fun k ↦ blockRep m' (Ω k)) z δtilde =
      blockRep m' (thetaReceive Ω z δtilde) := by
  have hS : (1 + ∑ k : Fin K, (δtilde k : ℂ) • Ω k).PosDef :=
    Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_sum Finset.univ fun k _ ↦
      (hΩ k).smul (Complex.nonneg_iff.mpr ⟨hδ k, rfl⟩))
  rw [thetaReceive_def, thetaReceive_def, blockRep_smul, ← blockRep_inv_of_posDef m' hS,
    blockRep_add, blockRep_one, blockRep_sum]
  congr 3
  exact Finset.sum_congr rfl fun k _ ↦ (blockRep_smul m' (δtilde k : ℂ) (Ω k)).symm

private lemma thetaTransmit_blockRep {K N_t : ℕ} (m' : ℕ)
    {Ωtilde : Fin K → Matrix (Fin N_t) (Fin N_t) ℂ} (hΩt : ∀ k, (Ωtilde k).PosSemidef)
    {z : ℝ} {δ : Fin K → ℝ} (hδ : ∀ k, 0 ≤ δ k) :
    thetaTransmit (fun k ↦ blockRep m' (Ωtilde k)) z δ =
      blockRep m' (thetaTransmit Ωtilde z δ) := by
  have hS : (1 + ∑ k : Fin K, (δ k : ℂ) • Ωtilde k).PosDef :=
    Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_sum Finset.univ fun k _ ↦
      (hΩt k).smul (Complex.nonneg_iff.mpr ⟨hδ k, rfl⟩))
  rw [thetaTransmit_def, thetaTransmit_def, blockRep_smul, ← blockRep_inv_of_posDef m' hS,
    blockRep_add, blockRep_one, blockRep_sum]
  congr 3
  exact Finset.sum_congr rfl fun k _ ↦ (blockRep_smul m' (δ k : ℂ) (Ωtilde k)).symm

private lemma resolventDeltaTilde_blockRep {K N_r N_t : ℕ} [NeZero K]
    (m' : ℕ) (hm' : 0 < m') {L_dim : Fin K → ℕ} (M : Fin K → ℕ)
    (A : ∀ k, Matrix (Fin N_r) (Fin (L_dim k)) ℂ)
    (Atilde : ∀ k, Matrix (Fin (M k)) (Fin N_t) ℂ)
    (hM : ∀ k, 0 < M k)
    (hAtr : ∀ k, 0 < (A k * (A k)ᴴ).trace.re)
    (hAtildetr : ∀ k, 0 < ((Atilde k)ᴴ * Atilde k).trace.re)
    {z : ℝ} (hz : z < 0) :
    resolventDeltaTilde
      (fun k ↦ blockRep m' (A k) * (blockRep m' (A k))ᴴ)
      (fun k ↦ (blockRep m' (Atilde k))ᴴ * blockRep m' (Atilde k))
      (fun k ↦ m' * M k) z =
      resolventDeltaTilde (fun k ↦ A k * (A k)ᴴ)
        (fun k ↦ (Atilde k)ᴴ * Atilde k) M z := by
  let Ω := fun k ↦ A k * (A k)ᴴ
  let Ωtilde := fun k ↦ (Atilde k)ᴴ * Atilde k
  have hΩ : ∀ k, (Ω k).PosSemidef := fun k ↦ Matrix.posSemidef_self_mul_conjTranspose (A k)
  have hΩt : ∀ k, (Ωtilde k).PosSemidef :=
    fun k ↦ Matrix.posSemidef_conjTranspose_mul_self (Atilde k)
  have hΩ_rep : (fun k ↦ blockRep m' (A k) * (blockRep m' (A k))ᴴ) =
      fun k ↦ blockRep m' (Ω k) := funext fun k ↦ by
    rw [blockRep_conjTranspose, blockRep_mul]
  have hΩt_rep : (fun k ↦ (blockRep m' (Atilde k))ᴴ * blockRep m' (Atilde k)) =
      fun k ↦ blockRep m' (Ωtilde k) := funext fun k ↦ by
    rw [blockRep_conjTranspose, blockRep_mul]
  have hm'_r : (0 : ℝ) < m' := Nat.cast_pos.mpr hm'
  have hfp := isResolventFixedPoint_resolventDelta hΩ hAtr hΩt hAtildetr hM hz
  obtain ⟨hpos, hδ, hδt⟩ := (isResolventFixedPoint_iff Ω Ωtilde M z _ _).mp hfp
  have hfp_rep : IsResolventFixedPoint
      (fun k ↦ blockRep m' (A k) * (blockRep m' (A k))ᴴ)
      (fun k ↦ (blockRep m' (Atilde k))ᴴ * blockRep m' (Atilde k))
      (fun k ↦ m' * M k) z
      (resolventDelta Ω Ωtilde M z) (resolventDeltaTilde Ω Ωtilde M z) := by
    rw [isResolventFixedPoint_iff, hΩ_rep, hΩt_rep]
    refine ⟨hpos, ?_, ?_⟩
    · funext k
      rw [fpStepReceive_apply, thetaReceive_blockRep m' hΩ (fun j ↦ (hpos j).2.le),
        blockRep_mul, trace_re_blockRep, Nat.cast_mul, mul_inv, mul_comm (m' : ℝ)⁻¹,
        mul_assoc, inv_mul_cancel_left₀ hm'_r.ne', ← fpStepReceive_apply]
      exact congrFun hδ k
    · funext k
      rw [fpStepTransmit_apply, thetaTransmit_blockRep m' hΩt (fun j ↦ (hpos j).1.le),
        blockRep_mul, trace_re_blockRep, Nat.cast_mul, mul_inv, mul_comm (m' : ℝ)⁻¹,
        mul_assoc, inv_mul_cancel_left₀ hm'_r.ne', ← fpStepTransmit_apply]
      exact congrFun hδt k
  have htr_rep_A : ∀ k, 0 < (blockRep m' (A k) * (blockRep m' (A k))ᴴ).trace.re := fun k ↦ by
    rw [blockRep_conjTranspose, blockRep_mul, trace_re_blockRep]
    exact mul_pos hm'_r (hAtr k)
  have htr_rep_At : ∀ k, 0 < ((blockRep m' (Atilde k))ᴴ * blockRep m' (Atilde k)).trace.re :=
    fun k ↦ by
      rw [blockRep_conjTranspose, blockRep_mul, trace_re_blockRep]
      exact mul_pos hm'_r (hAtildetr k)
  exact (eq_resolventDelta_of_isResolventFixedPoint
    (fun k ↦ Matrix.posSemidef_self_mul_conjTranspose _) htr_rep_A
    (fun k ↦ Matrix.posSemidef_conjTranspose_mul_self _) htr_rep_At
    (fun k ↦ Nat.mul_pos hm' (hM k)) hz hfp_rep).2.symm

private lemma isResolventAsymptoticRegime_blockRep {K N_r N_t : ℕ} [NeZero K] [NeZero N_r]
    (L M : Fin K → ℕ)
    (A : ∀ k, Matrix (Fin N_r) (Fin (L k)) ℂ)
    (Atilde : ∀ k, Matrix (Fin (M k)) (Fin N_t) ℂ)
    (hNt : 0 < N_t) (hL : ∀ k, 0 < L k) (hM : ∀ k, 0 < M k)
    (hAtr : ∀ k, 0 < (A k * (A k)ᴴ).trace.re)
    (hAtildetr : ∀ k, 0 < ((Atilde k)ᴴ * Atilde k).trace.re) :
    IsResolventAsymptoticRegime
      (fun m ↦ (m + 1) * N_r) (fun m ↦ (m + 1) * N_t)
      (fun m k ↦ (m + 1) * L k) (fun m k ↦ (m + 1) * M k)
      (fun m k ↦ blockRep (m + 1) (A k))
      (fun m k ↦ blockRep (m + 1) (Atilde k)) := by
  have hNr_pos : 0 < N_r := NeZero.pos N_r
  have hNr_r : (0 : ℝ) < N_r := Nat.cast_pos.mpr hNr_pos
  have hNt_r : (0 : ℝ) < N_t := Nat.cast_pos.mpr hNt
  have hratio_L : ∀ (m : ℕ) (k : Fin K),
      (((m + 1) * L k : ℕ) : ℝ) / (((m + 1) * N_r : ℕ) : ℝ) = (L k : ℝ) / (N_r : ℝ) :=
    fun m k ↦ by
      have hm : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ hm]
  have hratio_M : ∀ (m : ℕ) (k : Fin K),
      (((m + 1) * M k : ℕ) : ℝ) / (((m + 1) * N_r : ℕ) : ℝ) = (M k : ℝ) / (N_r : ℝ) :=
    fun m k ↦ by
      have hm : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ hm]
  have hratio_rt : ∀ (m : ℕ),
      (((m + 1) * N_r : ℕ) : ℝ) / (((m + 1) * N_t : ℕ) : ℝ) = (N_r : ℝ) / (N_t : ℝ) :=
    fun m ↦ by
      have hm : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ hm]
  rw [isResolventAsymptoticRegime_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact tendsto_atTop_mono (fun m ↦ Nat.le_mul_of_pos_right (m + 1) hNr_pos)
      (tendsto_add_atTop_nat 1)
  · simp_rw [hratio_L, hratio_M]
    rw [liminf_const]
    exact (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦
      lt_min (ENNReal.ofReal_pos.mpr (div_pos (Nat.cast_pos.mpr (hL k)) hNr_r))
        (ENNReal.ofReal_pos.mpr (div_pos (Nat.cast_pos.mpr (hM k)) hNr_r))
  · simp_rw [hratio_L, hratio_M]
    rw [limsup_const]
    exact (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun k _ ↦
      max_lt ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  · simp_rw [hratio_rt]
    rw [liminf_const]
    exact ENNReal.ofReal_pos.mpr (div_pos hNr_r hNt_r)
  · simp_rw [hratio_rt]
    rw [limsup_const]
    exact ENNReal.ofReal_lt_top
  · let C : ℝ≥0∞ := Finset.univ.sup' Finset.univ_nonempty fun k ↦
      max (ENNReal.ofReal ‖A k * (A k)ᴴ‖) (ENNReal.ofReal ‖(Atilde k)ᴴ * Atilde k‖)
    have hC_lt : C < ⊤ := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun k _ ↦
      max_lt ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    refine lt_of_le_of_lt (limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun m ↦ ?_))
      hC_lt
    refine Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ ?_
    refine le_trans ?_ (Finset.le_sup' (f := fun k ↦
      max (ENNReal.ofReal ‖A k * (A k)ᴴ‖) (ENNReal.ofReal ‖(Atilde k)ᴴ * Atilde k‖))
      (Finset.mem_univ k))
    refine max_le_max ?_ ?_
    · rw [blockRep_conjTranspose, blockRep_mul]
      exact ENNReal.ofReal_le_ofReal (l2_opNorm_blockRep_le (m + 1) _)
    · rw [blockRep_conjTranspose, blockRep_mul]
      exact ENNReal.ofReal_le_ofReal (l2_opNorm_blockRep_le (m + 1) _)
  · have htr_eq_A : ∀ (m : ℕ) (k : Fin K),
        (blockRep (m + 1) (A k) * (blockRep (m + 1) (A k))ᴴ).trace.re /
          (((m + 1) * N_r : ℕ) : ℝ) = (A k * (A k)ᴴ).trace.re / (N_r : ℝ) := fun m k ↦ by
      have hm : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [blockRep_conjTranspose, blockRep_mul, trace_re_blockRep, Nat.cast_mul,
        mul_div_mul_left _ _ hm]
    have htr_eq_At : ∀ (m : ℕ) (k : Fin K),
        ((blockRep (m + 1) (Atilde k))ᴴ * blockRep (m + 1) (Atilde k)).trace.re /
          (((m + 1) * N_t : ℕ) : ℝ) = ((Atilde k)ᴴ * Atilde k).trace.re / (N_t : ℝ) := fun m k ↦ by
      have hm : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [blockRep_conjTranspose, blockRep_mul, trace_re_blockRep, Nat.cast_mul,
        mul_div_mul_left _ _ hm]
    simp_rw [htr_eq_A, htr_eq_At]
    rw [liminf_const]
    exact (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦
      lt_min (ENNReal.ofReal_pos.mpr (div_pos (hAtr k) hNr_r))
        (ENNReal.ofReal_pos.mpr (div_pos (hAtildetr k) hNt_r))

private lemma continuousAt_detStieltjes {K N_r N_t : ℕ} [NeZero K]
    (M : Fin K → ℕ)
    {Ω : Fin K → Matrix (Fin N_r) (Fin N_r) ℂ}
    {Ωtilde : Fin K → Matrix (Fin N_t) (Fin N_t) ℂ}
    (hΩ : ∀ k, (Ω k).PosSemidef) (hΩ_tr : ∀ k, 0 < (Ω k).trace.re)
    (hΩt : ∀ k, (Ωtilde k).PosSemidef) (hΩt_tr : ∀ k, 0 < (Ωtilde k).trace.re)
    (hM : ∀ k, 0 < M k) {z₀ : ℝ} (hz₀ : z₀ < 0) :
    ContinuousAt (fun z ↦ (N_r : ℝ)⁻¹ *
      (thetaReceive Ω z (resolventDeltaTilde Ω Ωtilde M z)).trace.re) z₀ := by
  have hpair := continuousAt_resolventDeltaPair hΩ hΩ_tr hΩt hΩt_tr hM hz₀
  have hδt_cont : ContinuousAt (fun z ↦ resolventDeltaTilde Ω Ωtilde M z) z₀ :=
    continuous_snd.continuousAt.comp hpair
  have hδt_pos : ∀ k, 0 ≤ resolventDeltaTilde Ω Ωtilde M z₀ k := fun k ↦
    (resolventDeltaTilde_pos hΩ hΩ_tr hΩt hΩt_tr hM hz₀ k).le
  have hS_cont : ContinuousAt (fun z ↦
      (1 : Matrix (Fin N_r) (Fin N_r) ℂ) +
        ∑ k : Fin K, ((resolventDeltaTilde Ω Ωtilde M z k : ℝ) : ℂ) • Ω k) z₀ := by
    have hsum_cont : ∀ s : Finset (Fin K), ContinuousAt (fun z ↦
        ∑ k ∈ s, ((resolventDeltaTilde Ω Ωtilde M z k : ℝ) : ℂ) • Ω k) z₀ := by
      intro s
      induction s using Finset.induction with
      | empty => simpa using continuousAt_const
      | @insert a s ha ih =>
        have hfun : (fun z ↦ ∑ k ∈ insert a s,
            ((resolventDeltaTilde Ω Ωtilde M z k : ℝ) : ℂ) • Ω k) =
            fun z ↦ ((resolventDeltaTilde Ω Ωtilde M z a : ℝ) : ℂ) • Ω a +
              ∑ k ∈ s, ((resolventDeltaTilde Ω Ωtilde M z k : ℝ) : ℂ) • Ω k :=
          funext fun z ↦ Finset.sum_insert ha
        rw [hfun]
        have ha_cont : ContinuousAt (fun z ↦
            ((resolventDeltaTilde Ω Ωtilde M z a : ℝ) : ℂ) • Ω a) z₀ :=
          (Complex.continuous_ofReal.continuousAt.comp
            ((continuous_apply a).continuousAt.comp hδt_cont)).smul continuousAt_const
        exact ha_cont.add ih
    exact continuousAt_const.add (hsum_cont Finset.univ)
  have hS_pd : ((1 : Matrix (Fin N_r) (Fin N_r) ℂ) +
      ∑ k : Fin K, ((resolventDeltaTilde Ω Ωtilde M z₀ k : ℝ) : ℂ) • Ω k).PosDef :=
    Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_sum Finset.univ fun k _ ↦
      (hΩ k).smul (Complex.nonneg_iff.mpr ⟨hδt_pos k, rfl⟩))
  obtain ⟨u, hu⟩ := hS_pd.isUnit
  have hinv_cont : ContinuousAt (Ring.inverse : Matrix (Fin N_r) (Fin N_r) ℂ → _)
      ((1 : Matrix (Fin N_r) (Fin N_r) ℂ) +
        ∑ k : Fin K, ((resolventDeltaTilde Ω Ωtilde M z₀ k : ℝ) : ℂ) • Ω k) := by
    rw [← hu]; exact (contDiffAt_ringInverse (n := 1) ℝ u).continuousAt
  have hΘ_eq : (fun z ↦ thetaReceive Ω z (resolventDeltaTilde Ω Ωtilde M z)) =
      fun z ↦ ((-z⁻¹ : ℝ) : ℂ) •
        Ring.inverse (1 + ∑ k : Fin K, ((resolventDeltaTilde Ω Ωtilde M z k : ℝ) : ℂ) • Ω k) := by
    funext z; rw [thetaReceive_def, ← Matrix.nonsing_inv_eq_ringInverse]
  have hΘ_cont : ContinuousAt (fun z ↦ thetaReceive Ω z (resolventDeltaTilde Ω Ωtilde M z)) z₀ := by
    rw [hΘ_eq]
    have hc : ContinuousAt (fun z : ℝ ↦ ((-z⁻¹ : ℝ) : ℂ)) z₀ :=
      Complex.continuous_ofReal.continuousAt.comp (continuousAt_id.inv₀ hz₀.ne).neg
    have hcomp : ContinuousAt (fun z ↦ Ring.inverse
        ((1 : Matrix (Fin N_r) (Fin N_r) ℂ) +
          ∑ k : Fin K, ((resolventDeltaTilde Ω Ωtilde M z k : ℝ) : ℂ) • Ω k)) z₀ :=
      ContinuousAt.comp (g := Ring.inverse) (f := fun z ↦ (1 : Matrix (Fin N_r) (Fin N_r) ℂ) +
        ∑ k : Fin K, ((resolventDeltaTilde Ω Ωtilde M z k : ℝ) : ℂ) • Ω k) hinv_cont hS_cont
    exact hc.smul hcomp
  exact continuousAt_const.mul
    (Complex.continuous_re.continuousAt.comp
      ((Matrix.traceCLM (Fin N_r)).continuous.continuousAt.comp hΘ_cont))

/-! ### 4. Existence of the Finite-Size Deterministic-Equivalent Stieltjes Measure -/

/-- **Existence of the finite-size deterministic-equivalent Stieltjes measure**: for any fixed
dimensions `(N_r, N_t, L, M)` and positive-trace factors `(A, Atilde)`, there exists a probability
measure `Fbar` on `ℝ` supported on `[0, ∞)` whose Stieltjes transform equals
`N_r⁻¹ Re Tr Θ(z)` for every `z < 0`. -/
theorem exists_detEquiv_stieltjes_measure {K N_r N_t : ℕ} [NeZero K] [NeZero N_r]
    (L M : Fin K → ℕ)
    (A : ∀ k, Matrix (Fin N_r) (Fin (L k)) ℂ)
    (Atilde : ∀ k, Matrix (Fin (M k)) (Fin N_t) ℂ)
    (hNt : 0 < N_t) (hL : ∀ k, 0 < L k) (hM : ∀ k, 0 < M k)
    (hAtr : ∀ k, 0 < (A k * (A k)ᴴ).trace.re)
    (hAtildetr : ∀ k, 0 < ((Atilde k)ᴴ * Atilde k).trace.re) :
    ∃ Fbar : ProbabilityMeasure ℝ,
      (∀ᵐ x ∂(Fbar : Measure ℝ), 0 ≤ x) ∧
      ∀ z < 0,
        (N_r : ℝ)⁻¹ * (thetaReceive (fun k ↦ A k * (A k)ᴴ) z
          (resolventDeltaTilde (fun k ↦ A k * (A k)ᴴ)
            (fun k ↦ (Atilde k)ᴴ * Atilde k) M z)).trace.re =
          ∫ x, (x - z)⁻¹ ∂(Fbar : Measure ℝ) := by
  let Ω := fun k ↦ A k * (A k)ᴴ
  let Ωtilde := fun k ↦ (Atilde k)ᴴ * Atilde k
  have hΩ : ∀ k, (Ω k).PosSemidef := fun k ↦ Matrix.posSemidef_self_mul_conjTranspose (A k)
  have hΩt : ∀ k, (Ωtilde k).PosSemidef :=
    fun k ↦ Matrix.posSemidef_conjTranspose_mul_self (Atilde k)
  let N_r_s : ℕ → ℕ := fun m ↦ (m + 1) * N_r
  let N_t_s : ℕ → ℕ := fun m ↦ (m + 1) * N_t
  let L_s : ℕ → Fin K → ℕ := fun m k ↦ (m + 1) * L k
  let M_s : ℕ → Fin K → ℕ := fun m k ↦ (m + 1) * M k
  let A_s : ∀ m k, Matrix (Fin (N_r_s m)) (Fin (L_s m k)) ℂ := fun m k ↦ blockRep (m + 1) (A k)
  let At_s : ∀ m k, Matrix (Fin (M_s m k)) (Fin (N_t_s m)) ℂ :=
    fun m k ↦ blockRep (m + 1) (Atilde k)
  have : ∀ m, NeZero (N_r_s m) := fun m ↦ ⟨Nat.mul_ne_zero (Nat.succ_ne_zero m) (NeZero.ne N_r)⟩
  let detSt : ℝ → ℝ := fun z ↦
    (N_r : ℝ)⁻¹ * (thetaReceive Ω z (resolventDeltaTilde Ω Ωtilde M z)).trace.re
  have hdetSt_rep : ∀ (m : ℕ) {z : ℝ} (_hz : z < 0),
      (N_r_s m : ℝ)⁻¹ * (thetaReceive (fun k ↦ A_s m k * (A_s m k)ᴴ) z
        (resolventDeltaTilde (fun k ↦ A_s m k * (A_s m k)ᴴ)
          (fun k ↦ (At_s m k)ᴴ * At_s m k) (M_s m) z)).trace.re = detSt z := fun m {z} hz ↦ by
    have hδt := resolventDeltaTilde_blockRep (m + 1) (Nat.succ_pos m) M A Atilde hM hAtr hAtildetr
      hz
    have hδt_nn : ∀ k, 0 ≤ resolventDeltaTilde Ω Ωtilde M z k := fun k ↦
      (resolventDeltaTilde_pos hΩ hAtr hΩt hAtildetr hM hz k).le
    have hΩ_eq : (fun k ↦ A_s m k * (A_s m k)ᴴ) = fun k ↦ blockRep (m + 1) (Ω k) :=
      funext fun k ↦ by dsimp only [A_s, Ω]; rw [blockRep_conjTranspose, blockRep_mul]
    have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    dsimp only [detSt, N_r_s]
    rw [hδt, hΩ_eq, thetaReceive_blockRep (m + 1) hΩ hδt_nn, trace_re_blockRep, Nat.cast_mul,
      mul_inv, mul_comm ((m + 1 : ℕ) : ℝ)⁻¹, mul_assoc, inv_mul_cancel_left₀ hm_ne]
  have hreg := isResolventAsymptoticRegime_blockRep L M A Atilde hNt hL hM hAtr hAtildetr
  have hsum : Summable fun m ↦ ((N_r_s m : ℝ)⁻¹) ^ 2 := by
    have h1 : Summable fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)⁻¹ ^ 2 := by
      have h0 : Summable fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2 :=
        Real.summable_one_div_nat_pow.mpr one_lt_two
      refine ((summable_nat_add_iff 1).mpr h0).congr fun m ↦ ?_
      simp [one_div, inv_pow]
    refine (h1.mul_left ((N_r : ℝ)⁻¹ ^ 2)).congr fun m ↦ ?_
    dsimp only [N_r_s]; rw [Nat.cast_mul, mul_inv, mul_pow]; ring
  have hR1 : limsup (fun m ↦ ENNReal.ofReal ‖(1 : Matrix (Fin (N_r_s m)) (Fin (N_r_s m)) ℂ)‖)
      atTop < ⊤ := by
    have hle : ∀ m, ENNReal.ofReal ‖(1 : Matrix (Fin (N_r_s m)) (Fin (N_r_s m)) ℂ)‖ ≤ 1 :=
      fun m ↦ by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal Matrix.l2_opNorm_one_le
    exact (limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall hle)).trans_lt
      ENNReal.one_lt_top
  obtain ⟨P, _, _, hunif⟩ := theorem_convergence_resolvent_uniform N_r_s N_t_s L_s M_s A_s At_s
    (fun m ↦ (1 : Matrix (Fin (N_r_s m)) (Fin (N_r_s m)) ℂ)) hreg hR1
  have hNr_pos : 0 < N_r := NeZero.pos N_r
  let c_dim : ℝ := Finset.univ.inf' Finset.univ_nonempty fun k ↦ (M k : ℝ) / (N_r : ℝ)
  have hc_dim : 0 < c_dim := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦
    div_pos (Nat.cast_pos.mpr (hM k)) (Nat.cast_pos.mpr hNr_pos)
  let c_rt : ℝ := (N_r : ℝ) / (N_t : ℝ)
  have hc_rt : 0 < c_rt := div_pos (Nat.cast_pos.mpr hNr_pos) (Nat.cast_pos.mpr hNt)
  let C_op : ℝ := (Finset.univ.sup' Finset.univ_nonempty fun k ↦
      max ‖Ω k‖ ‖Ωtilde k‖) + 1
  have hC_op : 0 < C_op := by
    have hnn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty fun k ↦ max ‖Ω k‖ ‖Ωtilde k‖ :=
      le_trans (le_max_of_le_left (norm_nonneg _))
        (Finset.le_sup' (f := fun k ↦ max ‖Ω k‖ ‖Ωtilde k‖) (Finset.mem_univ ⟨0, NeZero.pos K⟩))
    dsimp only [C_op]; linarith
  have hEv_reg : ∀ᶠ m in atTop, 0 < N_r_s m ∧ 0 < N_t_s m ∧ (∀ k, 0 < M_s m k) ∧
      (∀ k, c_dim * (N_r_s m : ℝ) ≤ (M_s m k : ℝ)) ∧
      (N_t_s m : ℝ) ≤ c_rt⁻¹ * (N_r_s m : ℝ) ∧
      (∀ k, ‖A_s m k * (A_s m k)ᴴ‖ ≤ C_op) ∧
      (∀ k, ‖(At_s m k)ᴴ * At_s m k‖ ≤ C_op) := Eventually.of_forall fun m ↦ by
    refine ⟨Nat.mul_pos (Nat.succ_pos m) hNr_pos, Nat.mul_pos (Nat.succ_pos m) hNt,
      fun k ↦ Nat.mul_pos (Nat.succ_pos m) (hM k), fun k ↦ ?_, ?_, fun k ↦ ?_, fun k ↦ ?_⟩
    · have hk : c_dim ≤ (M k : ℝ) / (N_r : ℝ) := Finset.inf'_le _ (Finset.mem_univ k)
      have hm_nn : (0 : ℝ) ≤ (m + 1 : ℕ) := Nat.cast_nonneg _
      have h1 : c_dim * (N_r : ℝ) ≤ (M k : ℝ) := (le_div_iff₀ (Nat.cast_pos.mpr hNr_pos)).mp hk
      dsimp only [N_r_s, M_s]; rw [Nat.cast_mul, Nat.cast_mul]; nlinarith
    · dsimp only [N_r_s, N_t_s, c_rt]
      rw [Nat.cast_mul, Nat.cast_mul, inv_div]
      have hNr_ne : (N_r : ℝ) ≠ 0 := (Nat.cast_pos.mpr hNr_pos).ne'
      field_simp [hNr_ne]
      exact le_rfl
    · dsimp only [A_s, C_op]
      rw [blockRep_conjTranspose, blockRep_mul]
      have hle := l2_opNorm_blockRep_le (m + 1) (Ω k)
      have hsup : ‖Ω k‖ ≤ Finset.univ.sup' Finset.univ_nonempty fun j ↦ max ‖Ω j‖ ‖Ωtilde j‖ :=
        (le_max_left ‖Ω k‖ ‖Ωtilde k‖).trans
          (Finset.le_sup' (f := fun j ↦ max ‖Ω j‖ ‖Ωtilde j‖) (Finset.mem_univ k))
      linarith
    · dsimp only [At_s, C_op]
      rw [blockRep_conjTranspose, blockRep_mul]
      have hle := l2_opNorm_blockRep_le (m + 1) (Ωtilde k)
      have hsup : ‖Ωtilde k‖ ≤ Finset.univ.sup' Finset.univ_nonempty fun j ↦
          max ‖Ω j‖ ‖Ωtilde j‖ :=
        (le_max_right ‖Ω k‖ ‖Ωtilde k‖).trans
          (Finset.le_sup' (f := fun j ↦ max ‖Ω j‖ ‖Ωtilde j‖) (Finset.mem_univ k))
      linarith
  have hae_rat : ∀ q : {q : ℚ // q < 0},
      ∀ᵐ ω ∂Measure.infinitePi (fun m ↦ stochGaussianMeasure (L_s m) (M_s m)),
        Tendsto (fun m ↦
          (N_r_s m : ℝ)⁻¹ *
            (resolventMat (sumFactorMatrix (A_s m) (ω m) (At_s m)) (q.1 : ℝ)).trace.re -
          detSt (q.1 : ℝ)) atTop (𝓝 0) := fun ⟨q, hq⟩ ↦ by
    have hq' : (q : ℝ) < 0 := by exact_mod_cast hq
    have hmean : Tendsto (fun m ↦
        (∫ X, (N_r_s m : ℝ)⁻¹ *
          (resolventMat (sumFactorMatrix (A_s m) X (At_s m)) (q : ℝ)).trace.re
          ∂stochGaussianMeasure (L_s m) (M_s m)) - detSt (q : ℝ)) atTop (𝓝 0) := by
      have hzero : Tendsto (fun m ↦ (P.eval (-(q : ℝ))⁻¹ / |(q : ℝ)| ^ 4) *
          ((N_r_s m : ℝ)⁻¹) ^ 2) atTop (𝓝 0) := by
        simpa using hsum.tendsto_atTop_zero.const_mul (P.eval (-(q : ℝ))⁻¹ / |(q : ℝ)| ^ 4)
      refine squeeze_zero_norm' ?_ hzero
      filter_upwards [hunif (q : ℝ) hq'] with m hm
      have hbd := hm (q : ℝ) le_rfl
      rw [Matrix.one_mul] at hbd
      have hint_Q : Integrable (fun X ↦ resolventMat (sumFactorMatrix (A_s m) X (At_s m)) (q : ℝ))
          (stochGaussianMeasure (L_s m) (M_s m)) :=
        Integrable.of_bound
          ((contDiff_resolventMat_sumFactorMatrix (A_s m)
            (At_s m) hq').continuous.aestronglyMeasurable)
          (-(q : ℝ))⁻¹ (Eventually.of_forall fun X ↦ l2_opNorm_resolventMat_le _ hq')
      have hcomm : (∫ X, (N_r_s m : ℝ)⁻¹ *
          (resolventMat (sumFactorMatrix (A_s m) X (At_s m)) (q : ℝ)).trace.re
          ∂stochGaussianMeasure (L_s m) (M_s m)) = (N_r_s m : ℝ)⁻¹ *
          ((∫ X, resolventMat (sumFactorMatrix (A_s m) X (At_s m)) (q : ℝ)
            ∂stochGaussianMeasure (L_s m) (M_s m)).trace).re := by
        rw [integral_const_mul]; congr 1
        simpa using (Complex.reCLM.comp (Matrix.traceCLM (Fin (N_r_s m)))).integral_comp_comm hint_Q
      rw [hcomm, ← hdetSt_rep m hq', ← mul_sub, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), ← Complex.sub_re, ← Matrix.trace_sub]
      calc (N_r_s m : ℝ)⁻¹ * |_|
          ≤ (N_r_s m : ℝ)⁻¹ * ‖_‖ :=
            mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _)
              (inv_nonneg.mpr (Nat.cast_nonneg _))
        _ ≤ (N_r_s m : ℝ)⁻¹ * (P.eval (-(q : ℝ))⁻¹ / ((N_r_s m : ℝ) * |(q : ℝ)| ^ 4)) :=
            mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr (Nat.cast_nonneg _))
        _ = P.eval (-(q : ℝ))⁻¹ / |(q : ℝ)| ^ 4 * ((N_r_s m : ℝ)⁻¹) ^ 2 := by
            rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring
    have hfluct := tendsto_stieltjes_fluct_ae N_r_s N_t_s L_s M_s A_s At_s hsum hc_dim hc_rt hC_op
      hEv_reg q hq
    filter_upwards [hfluct] with ω hω
    simpa [sub_add_sub_cancel] using hω.add hmean
  obtain ⟨ω₀, hω₀⟩ := (ae_all_iff.mpr hae_rat).exists
  let ν : ℕ → ProbabilityMeasure ℝ := fun m ↦
    (sumFactorMatrix (A_s m) (ω₀ m) (At_s m) *
      (sumFactorMatrix (A_s m) (ω₀ m) (At_s m))ᴴ).spectralMeasure
      (Matrix.posSemidef_self_mul_conjTranspose
        (sumFactorMatrix (A_s m) (ω₀ m) (At_s m))).isHermitian
  have hν_supp : ∀ m, ∀ᵐ x ∂(ν m : Measure ℝ), 0 ≤ x := fun m ↦
    (Matrix.posSemidef_self_mul_conjTranspose
      (sumFactorMatrix (A_s m) (ω₀ m) (At_s m))).ae_mem_Ici_spectralMeasure
  have hν_st : ∀ q : {q : ℚ // q < 0},
      Tendsto (fun m ↦ ∫ x, (x - (q.1 : ℝ))⁻¹ ∂(ν m : Measure ℝ))
        atTop (𝓝 (detSt (q.1 : ℝ))) := fun q ↦ by
    have hq' : (q.1 : ℝ) < 0 := by exact_mod_cast q.2
    have h1 := (hω₀ q).add_const (detSt (q.1 : ℝ))
    rw [zero_add] at h1
    refine h1.congr fun m ↦ ?_
    have heq := re_trace_resolventMat_eq_card_mul_integral_spectralMeasure
      (sumFactorMatrix (A_s m) (ω₀ m) (At_s m)) hq'
    have hNr_ne : (N_r_s m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (N_r_s m))
    dsimp only [ν]
    rw [sub_add_cancel, heq, ← mul_assoc, inv_mul_cancel₀ hNr_ne, one_mul]
  -- Tightness of `Set.range ν`
  have htight : IsTightMeasureSet
      {((μ : ProbabilityMeasure ℝ) : Measure ℝ) | μ ∈ Set.range ν} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    by_cases htop : ε = ⊤
    · subst htop; exact ⟨∅, isCompact_empty, fun _ _ ↦ le_top⟩
    let δ : ℝ := (min ε 1).toReal
    have hδ_pos : 0 < δ := ENNReal.toReal_pos (lt_min hε zero_lt_one).ne'
      ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne
    have hδ_le : ENNReal.ofReal δ ≤ ε := by
      dsimp only [δ]
      rw [ENNReal.ofReal_toReal ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne]
      exact min_le_left _ _
    let Cr : ℝ := ∑ l : Fin K, ‖Ω l‖ * (M l : ℝ)⁻¹ * (Ωtilde l).trace.re
    have hCr_nn : 0 ≤ Cr := Finset.sum_nonneg fun l _ ↦ by
      have := (hAtildetr l).le; positivity
    let R_nat : ℕ := Nat.ceil (2 * (Cr + 1) / δ) + 1
    let R : ℝ := (R_nat : ℝ)
    have hR_pos : 0 < R := by positivity
    let qR : {q : ℚ // q < 0} := ⟨-(R_nat : ℚ), by
      have : (0 : ℚ) < (R_nat : ℚ) := by positivity
      linarith⟩
    have hqR_val : (qR.1 : ℝ) = -R := by simp [qR, R]
    obtain ⟨m₀, hm₀⟩ := (Metric.tendsto_atTop.mp (hν_st qR)) (1 / R ^ 2) (by positivity)
    have htail_ge : ∀ m ≥ m₀, (ν m : Measure ℝ) (Set.Icc (0 : ℝ) R)ᶜ ≤ ε := fun m hm ↦ by
      have hdiff := hm₀ m hm
      rw [Real.dist_eq, hqR_val] at hdiff
      have h1 := prob_Ici_le_two_mul_one_sub_stieltjes (ν m) (hν_supp m) hR_pos
      have h2 := one_sub_mul_inv_card_trace_thetaReceive_le hΩ hAtr hΩt hAtildetr hM hR_pos
      have h3 : detSt (-R) - ∫ x, (x - (-R))⁻¹ ∂(ν m : Measure ℝ) ≤ 1 / R ^ 2 := by
        linarith [(abs_le.mp hdiff.le).1]
      have hRdiff : R * (detSt (-R) - ∫ x, (x - (-R))⁻¹ ∂(ν m : Measure ℝ)) ≤ 1 / R := by
        calc R * _ ≤ R * (1 / R ^ 2) := mul_le_mul_of_nonneg_left h3 hR_pos.le
          _ = 1 / R := by rw [sq, one_div, mul_inv, mul_comm R⁻¹, ← mul_assoc,
              mul_inv_cancel₀ hR_pos.ne', one_mul, one_div]
      have hreal_le : (ν m : Measure ℝ).real (Set.Ici R) ≤ δ := by
        have hstep : 1 - R * ∫ x, (x - (-R))⁻¹ ∂(ν m : Measure ℝ) ≤ (Cr + 1) / R := by
          have h2' : 1 - R * detSt (-R) ≤ Cr / R := by
            dsimp only [detSt, Cr]; rwa [← mul_assoc]
          linarith [show (Cr + 1) / R = Cr / R + 1 / R by ring]
        have hle1 : (ν m : Measure ℝ).real (Set.Ici R) ≤ 2 * (Cr + 1) / R :=
          (h1.trans (mul_le_mul_of_nonneg_left hstep (by norm_num))).trans_eq (by ring)
        have hR_ge : 2 * (Cr + 1) / δ ≤ R := by
          dsimp only [R, R_nat]; push_cast; linarith [Nat.le_ceil (2 * (Cr + 1) / δ)]
        have hle2 : 2 * (Cr + 1) / R ≤ δ := by
          rw [div_le_iff₀ hR_pos]
          have := (div_le_iff₀ hδ_pos).mp hR_ge
          linarith
        exact hle1.trans hle2
      have hsub : (Set.Icc (0 : ℝ) R)ᶜ ⊆ Set.Iio 0 ∪ Set.Ici R := by
        intro x hx
        simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hx
        rcases hx with hlt | hgt
        · exact Or.inl hlt
        · exact Or.inr hgt.le
      have hneg0 : (ν m : Measure ℝ) (Set.Iio 0) = 0 := by
        have h := ae_iff.mp (hν_supp m)
        simpa [Set.Iio, not_le] using h
      calc (ν m : Measure ℝ) (Set.Icc (0 : ℝ) R)ᶜ
          ≤ (ν m : Measure ℝ) (Set.Iio 0 ∪ Set.Ici R) := measure_mono hsub
        _ ≤ (ν m : Measure ℝ) (Set.Iio 0) + (ν m : Measure ℝ) (Set.Ici R) := measure_union_le _ _
        _ = (ν m : Measure ℝ) (Set.Ici R) := by rw [hneg0, zero_add]
        _ = ENNReal.ofReal ((ν m : Measure ℝ).real (Set.Ici R)) :=
            (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
        _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal hreal_le
        _ ≤ ε := hδ_le
    have hfin_k : ∀ j : Fin m₀, ∃ K_j : Set ℝ, IsCompact K_j ∧
        (ν j.1 : Measure ℝ) K_jᶜ ≤ ε := fun j ↦ by
      have ht := isTightMeasureSet_singleton (μ := (ν j.1 : Measure ℝ))
      obtain ⟨Kj, hKj, hle⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht ε hε
      exact ⟨Kj, hKj, hle _ (Set.mem_singleton _)⟩
    choose Kf hKf_comp hKf_le using hfin_k
    refine ⟨Set.Icc (0 : ℝ) R ∪ ⋃ j : Fin m₀, Kf j,
      isCompact_Icc.union (isCompact_iUnion hKf_comp), ?_⟩
    rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
    by_cases hm : m < m₀
    · refine (measure_mono (Set.compl_subset_compl.mpr ?_)).trans (hKf_le ⟨m, hm⟩)
      exact Set.subset_union_of_subset_right (Set.subset_iUnion Kf ⟨m, hm⟩) _
    · refine (measure_mono (Set.compl_subset_compl.mpr Set.subset_union_left)).trans ?_
      exact htail_ge m (Nat.le_of_not_lt hm)
  -- Extract a weakly convergent subsequence by Prokhorov's theorem
  have hcomp : IsCompact (closure (Set.range ν)) := isCompact_closure_of_isTightMeasureSet htight
  obtain ⟨Fbar, -, φ, hφ_mono, hφ_lim⟩ :=
    hcomp.tendsto_subseq (fun m ↦ subset_closure (Set.mem_range_self m))
  -- Support on `[0, ∞)` via Portmanteau on the open set `(-∞, 0)`
  have hFbar_supp : ∀ᵐ x ∂(Fbar : Measure ℝ), 0 ≤ x := by
    have hle := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hφ_lim
      (isOpen_Iio (a := (0 : ℝ)))
    have hzero : ∀ m, (ν (φ m) : Measure ℝ) (Set.Iio 0) = 0 := fun m ↦ by
      simpa [Set.Iio, not_le] using ae_iff.mp (hν_supp (φ m))
    simp only [Function.comp_apply] at hle
    simp_rw [hzero] at hle
    rw [liminf_const] at hle
    have hmeas0 : (Fbar : Measure ℝ) (Set.Iio 0) = 0 := le_antisymm hle bot_le
    rw [ae_iff]
    simpa [Set.Iio, not_le] using hmeas0
  -- Stieltjes transform matches `detSt` on negative rationals
  have hFbar_rat : ∀ q : {q : ℚ // q < 0},
      detSt (q.1 : ℝ) = ∫ x, (x - (q.1 : ℝ))⁻¹ ∂(Fbar : Measure ℝ) := fun q ↦ by
    have hq' : (q.1 : ℝ) < 0 := by exact_mod_cast q.2
    let gq : BoundedContinuousFunction ℝ ℝ :=
      BoundedContinuousFunction.mkOfBound
        ⟨fun x ↦ (max x 0 - (q.1 : ℝ))⁻¹,
          ((continuous_id.max continuous_const).sub continuous_const).inv₀ fun x ↦ by
            have : 0 ≤ max x 0 := le_max_right x 0
            dsimp only [Pi.sub_apply, id_eq]; linarith⟩
        (-(q.1 : ℝ))⁻¹ fun x y ↦ by
          have hbd : ∀ t : ℝ, 0 ≤ (max t 0 - (q.1 : ℝ))⁻¹ ∧
              (max t 0 - (q.1 : ℝ))⁻¹ ≤ (-(q.1 : ℝ))⁻¹ := fun t ↦
            ⟨inv_nonneg.mpr (by linarith [le_max_right t 0]),
              inv_anti₀ (neg_pos.mpr hq') (by linarith [le_max_right t 0])⟩
          rw [Real.dist_eq, abs_le]
          simp only [ContinuousMap.coe_mk]
          constructor <;> linarith [hbd x, hbd y]
    have hlim_sub : Tendsto (fun m ↦ ∫ x, gq x ∂(ν (φ m) : Measure ℝ)) atTop
        (𝓝 (∫ x, gq x ∂(Fbar : Measure ℝ))) :=
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hφ_lim) gq
    have hlim_det : Tendsto (fun m ↦ ∫ x, gq x ∂(ν (φ m) : Measure ℝ)) atTop
        (𝓝 (detSt (q.1 : ℝ))) := by
      refine ((hν_st q).comp hφ_mono.tendsto_atTop).congr fun m ↦ ?_
      refine integral_congr_ae ?_
      filter_upwards [hν_supp (φ m)] with x hx
      simp [gq, max_eq_left hx]
    have hEq := tendsto_nhds_unique hlim_det hlim_sub
    rw [hEq]
    refine integral_congr_ae ?_
    filter_upwards [hFbar_supp] with x hx
    simp [gq, max_eq_left hx]
  -- Extend from negative rationals to all `z < 0` by continuity and dominated convergence
  refine ⟨Fbar, hFbar_supp, fun z hz ↦ ?_⟩
  have hrat_seq : ∀ n : ℕ, ∃ q : ℚ, z - ((n + 1 : ℕ) : ℝ)⁻¹ < (q : ℝ) ∧ (q : ℝ) < z := fun n ↦
    exists_rat_btwn (sub_lt_self z (inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n))))
  choose q hq_lo hq_hi using hrat_seq
  have hq_neg : ∀ n, q n < 0 := fun n ↦ by
    exact_mod_cast (hq_hi n).trans hz
  have hq_tendsto : Tendsto (fun n ↦ (q n : ℝ)) atTop (𝓝 z) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun n : ℕ ↦ z - ((n + 1 : ℕ) : ℝ)⁻¹) (h := fun _ ↦ z) ?_ tendsto_const_nhds
      (fun n ↦ (hq_lo n).le) (fun n ↦ (hq_hi n).le)
    have hinv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa using tendsto_const_nhds.sub hinv
  have hlhs_lim : Tendsto (fun n ↦ detSt (q n : ℝ)) atTop (𝓝 (detSt z)) :=
    (continuousAt_detStieltjes M hΩ hAtr hΩt hAtildetr hM hz).tendsto.comp hq_tendsto
  have hrhs_lim : Tendsto (fun n ↦ ∫ x, (x - (q n : ℝ))⁻¹ ∂(Fbar : Measure ℝ)) atTop
      (𝓝 (∫ x, (x - z)⁻¹ ∂(Fbar : Measure ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (-z)⁻¹) ?_ (integrable_const _) ?_ ?_
    · intro n
      exact ((measurable_id.sub measurable_const).inv).aestronglyMeasurable
    · intro n
      filter_upwards [hFbar_supp] with x hx
      have hpos : 0 < x - (q n : ℝ) := by linarith [hq_hi n]
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
      exact inv_anti₀ (neg_pos.mpr hz) (by linarith [hq_hi n])
    · filter_upwards [hFbar_supp] with x hx
      have hne : x - z ≠ 0 := by linarith
      exact (tendsto_const_nhds.sub hq_tendsto).inv₀ hne
  have heq_seq : (fun n ↦ detSt (q n : ℝ)) = fun n ↦ ∫ x, (x - (q n : ℝ))⁻¹ ∂(Fbar : Measure ℝ) :=
    funext fun n ↦ hFbar_rat ⟨q n, hq_neg n⟩
  rw [heq_seq] at hlhs_lim
  exact tendsto_nhds_unique hlhs_lim hrhs_lim

end

end Papers.arxiv_2607_17877

end
