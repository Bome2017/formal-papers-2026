module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Morten Jakobsen, Jakob Seierstad Stokke,
   Kundan Kumar, Florin Adrian Radu, "Frequency Domain Biot--Allard Equations for Isotropic and
   Anisotropic Poroelastic Media: Two-field formulations and iterative splitting",
   arXiv:2609.07388, https://arxiv.org/abs/2609.07388. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Papers.arxiv_2609_07388.Defs

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.MeasureTheory.Function.Lp.Norm

/-! # Essential Supremum Multipliers and Weak Row-Divergence Product Rules

Essential-supremum Euclidean and Frobenius norms, bounded $L^\infty$ multiplication and contraction
operators on complex $L^2$ spaces, distributional product rules, and $H^1_0$ integration-by-parts
identities for matrix fields with $L^\infty$ weak row- or column-divergence (`HasWeakRowDivOn`) for
`arXiv:2609.07388` (`v2`), proved under standard Lean axioms.

## Main declarations
* `memLp_star_top`, `vecEuclidEssSup`, `matrixFrobEssSup`, `vecScalarMulL`, `vecDotL`,
  `matVecMulCouplingL`, `matDoubleContractL`: essential-supremum norms and bounded $L^\infty$
  operators on complex $L^2$ spaces.
* `sesqInner_weakRowDiv_h10`, `sesqInner_weakRowDiv_h10_of_isHermitian`,
  `sesqInner_weakColDiv_h10`: $H^1_0$ weak integration-by-parts identities for matrix fields with
  $L^\infty$ weak row- or column-divergence.
* `integral_weakRowDiv_mul_scalar_eq_neg`, `integral_weakColDiv_mul_vec_eq_neg`: distributional
  product-rule identities on $H^1(\Omega; \mathbb{C})$ and $H^1(\Omega; \mathbb{C}^d)$.

## Source correspondence
* Section 3.1 & Appendix D.1, Lemmas 6–7 (`lem: adjoint skew`): `sesqInner_weakRowDiv_h10`,
  `sesqInner_weakRowDiv_h10_of_isHermitian`, `sesqInner_weakColDiv_h10`.
* Appendix D.2, Lemmas 8–9 (`lem:A12-continuity`, `lem:A21-continuity`): `vecEuclidEssSup`,
  `matrixFrobEssSup`, `vecScalarMulL`, `vecDotL`, `matVecMulCouplingL`, `matDoubleContractL`,
  `integral_weakRowDiv_mul_scalar_eq_neg`, `integral_weakColDiv_mul_vec_eq_neg`.

## Formalization Notes
None. -/

public section
noncomputable section
namespace Papers.arxiv_2609_07388
open Bornology Filter MagneticSchrodinger MeasureTheory Metric Set TauCeti TauCeti.PDE
  TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace Topology

/-! ### 1. Essential Supremum Norms and Bounded `L^∞` Multiplication Operators -/
section EssSupAndMul
private theorem sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) {a : ι → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i) :
    (∑ i ∈ s, a i ^ 2) ≤ (∑ i ∈ s, a i) ^ 2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert j s hjs ih =>
    rw [Finset.sum_insert hjs, Finset.sum_insert hjs]
    nlinarith [ha j (Finset.mem_insert_self j s), Finset.sum_nonneg fun i hi ↦
      ha i (Finset.mem_insert_of_mem hi), ih fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)]
private theorem ae_norm_le_toReal_eLpNorm_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : MemLp f ∞ μ) : ∀ᵐ x ∂μ, ‖f x‖ ≤ (eLpNorm f ∞ μ).toReal := by
  have htop := eLpNorm_exponent_top hf.aestronglyMeasurable
  filter_upwards [eNorm_ae_le_eLpNormEssSup f μ] with x hx
  have h1 := ENNReal.toReal_mono (by rw [← htop]; exact hf.eLpNorm_lt_top.ne) hx
  rwa [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _), ← htop] at h1
private theorem ae_sum_norm_sq_le_essSup_sq {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {μ : Measure α} (f : α → ι → ℂ) (hf : ∀ i, MemLp (fun x ↦ f x i) ∞ μ) :
    ∀ᵐ x ∂μ, (∑ i : ι, ‖f x i‖ ^ 2) ≤
      (eLpNorm (fun x ↦ Real.sqrt (∑ i : ι, ‖f x i‖ ^ 2)) ∞ μ).toReal ^ 2 := by
  let G : α → ℝ := fun x ↦ Real.sqrt (∑ i : ι, ‖f x i‖ ^ 2)
  have hG_meas : AEStronglyMeasurable G μ := Real.continuous_sqrt.comp_aestronglyMeasurable
    ((Finset.aestronglyMeasurable_sum Finset.univ fun i _ ↦
      (hf i).aestronglyMeasurable.norm.pow 2).congr (Filter.Eventually.of_forall fun x ↦ by simp))
  have hG_ae : ∀ᵐ x ∂μ, ‖G x‖ ≤ ∑ i : ι, (eLpNorm (fun x ↦ f x i) ∞ μ).toReal := by
    filter_upwards [eventually_all.mpr fun i ↦ ae_norm_le_toReal_eLpNorm_top (hf i)] with x hx
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact (Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ norm_nonneg _,
      sum_sq_le_sq_sum Finset.univ fun _ _ ↦ norm_nonneg _⟩).trans
      (Finset.sum_le_sum fun i _ ↦ hx i)
  have hG_lt : eLpNormEssSup G μ < ⊤ := eLpNormEssSup_lt_top_of_ae_bound hG_ae
  have hG_top := eLpNorm_exponent_top hG_meas
  filter_upwards [eNorm_ae_le_eLpNormEssSup G μ] with x hx
  have h1 := ENNReal.toReal_mono hG_lt.ne hx
  rw [← ofReal_norm, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _), ← hG_top] at h1
  exact (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).symm.trans_le
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2)
/-- Pointwise complex conjugation preserves `MemLp · ∞`. -/
theorem memLp_star_top {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ}
    (hf : MemLp f ∞ μ) : MemLp (fun x ↦ star (f x)) ∞ μ :=
  RCLike.conjCLE.toContinuousLinearMap.comp_memLp' hf
private def piLpOfComponentsL {ι : Type*} {X Y : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℂ X] [SeminormedAddCommGroup Y] [NormedSpace ℂ Y] (T : ι → X →L[ℂ] Y) :
    X →L[ℂ] PiLp 2 (fun _ : ι ↦ Y) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι ↦ Y)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi T)
private def piLpProjComplexL {ι : Type*} {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℂ X] (i : ι) : PiLp 2 (fun _ : ι ↦ X) →L[ℂ] X :=
  (ContinuousLinearMap.proj i).comp
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι ↦ X)).toContinuousLinearMap
private theorem norm_sum_mul_sq_le {ι : Type*} (s : Finset ι) (a b : ι → ℂ) :
    ‖∑ i ∈ s, a i * b i‖ ^ 2 ≤ (∑ i ∈ s, ‖a i‖ ^ 2) * (∑ i ∈ s, ‖b i‖ ^ 2) :=
  (pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le s _).trans_eq
    (Finset.sum_congr rfl fun i _ ↦ norm_mul (a i) (b i))) 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq s (fun i ↦ ‖a i‖) (fun i ↦ ‖b i‖))

variable {d : ℕ} {Ω : Opens (Euclid d)}
/-- Essential-supremum Euclidean norm `‖g‖_{L^∞(Ω; ℂ^d)}` of a complex vector field on `Ω`. -/
def vecEuclidEssSup (Ω : Opens (Euclid d)) (g : Euclid d → Fin d → ℂ) : ℝ :=
  (eLpNorm (fun x ↦ Real.sqrt (∑ i : Fin d, ‖g x i‖ ^ 2)) ∞
    (volume.restrict (Ω : Set (Euclid d)))).toReal
theorem vecEuclidEssSup_def (Ω : Opens (Euclid d)) (g : Euclid d → Fin d → ℂ) :
    vecEuclidEssSup Ω g = (eLpNorm (fun x ↦ Real.sqrt (∑ i : Fin d, ‖g x i‖ ^ 2)) ∞
      (volume.restrict (Ω : Set (Euclid d)))).toReal := by rfl
/-- Nonnegativity of `vecEuclidEssSup`. -/
theorem vecEuclidEssSup_nonneg (Ω : Opens (Euclid d)) (g : Euclid d → Fin d → ℂ) :
    0 ≤ vecEuclidEssSup Ω g := ENNReal.toReal_nonneg
/-- Essential-supremum Frobenius norm `‖M‖_{L^∞(Ω; ℂ^{d×d})}` of a complex matrix field on `Ω`. -/
def matrixFrobEssSup (Ω : Opens (Euclid d)) (M : Euclid d → Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  (eLpNorm (fun x ↦ Real.sqrt (∑ i : Fin d, ∑ j : Fin d, ‖M x i j‖ ^ 2)) ∞
    (volume.restrict (Ω : Set (Euclid d)))).toReal
theorem matrixFrobEssSup_def (Ω : Opens (Euclid d)) (M : Euclid d → Matrix (Fin d) (Fin d) ℂ) :
    matrixFrobEssSup Ω M = (eLpNorm (fun x ↦ Real.sqrt (∑ i : Fin d, ∑ j : Fin d, ‖M x i j‖ ^ 2)) ∞
      (volume.restrict (Ω : Set (Euclid d)))).toReal := by rfl
/-- Nonnegativity of `matrixFrobEssSup`. -/
theorem matrixFrobEssSup_nonneg (Ω : Opens (Euclid d)) (M : Euclid d → Matrix (Fin d) (Fin d) ℂ) :
    0 ≤ matrixFrobEssSup Ω M := ENNReal.toReal_nonneg
/-- Pointwise matrix transposition preserves `matrixFrobEssSup`. -/
theorem matrixFrobEssSup_transpose (Ω : Opens (Euclid d))
    (M : Euclid d → Matrix (Fin d) (Fin d) ℂ) :
    matrixFrobEssSup Ω (fun x ↦ (M x).transpose) = matrixFrobEssSup Ω M := by
  rw [matrixFrobEssSup_def, matrixFrobEssSup_def]; congr 2; ext x; congr 1; exact Finset.sum_comm
private theorem ae_sum_norm_sq_le_matrixFrobEssSup_sq {M : Euclid d → Matrix (Fin d) (Fin d) ℂ}
    (hM : ∀ i j, MemLp (fun x ↦ M x i j) ∞ (volume.restrict (Ω : Set (Euclid d)))) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (Euclid d)),
      (∑ i : Fin d, ∑ j : Fin d, ‖M x i j‖ ^ 2) ≤ matrixFrobEssSup Ω M ^ 2 := by
  have hfeq : (fun x ↦ Real.sqrt (∑ p : Fin d × Fin d, ‖M x p.1 p.2‖ ^ 2)) =
      fun x ↦ Real.sqrt (∑ i : Fin d, ∑ j : Fin d, ‖M x i j‖ ^ 2) := by
    ext x; congr 1; exact Fintype.sum_prod_type _
  filter_upwards [ae_sum_norm_sq_le_essSup_sq (fun x (p : Fin d × Fin d) ↦ M x p.1 p.2)
    (fun p ↦ hM p.1 p.2)] with x hx
  rwa [hfeq, Fintype.sum_prod_type, ← matrixFrobEssSup_def] at hx
private theorem memLp_mul_l2_of_top {m : Euclid d → ℂ}
    (hm : MemLp m ∞ (volume.restrict (Ω : Set (Euclid d)))) (p : ComplexL2 Ω) :
    MemLp (fun x ↦ m x * p x) 2 (volume.restrict (Ω : Set (Euclid d))) := by
  simpa only [Pi.mul_def, mul_comm (p _)] using (Lp.memLp p).mul hm
private def mulComplexL2L {m : Euclid d → ℂ}
    (hm : MemLp m ∞ (volume.restrict (Ω : Set (Euclid d)))) : ComplexL2 Ω →L[ℂ] ComplexL2 Ω :=
  LinearMap.mkContinuous
    { toFun p := (memLp_mul_l2_of_top hm p).toLp (fun x ↦ m x * p x)
      map_add' p q := Lp.ext <| by
        filter_upwards [(memLp_mul_l2_of_top hm (p + q)).coeFn_toLp, Lp.coeFn_add p q,
          Lp.coeFn_add ((memLp_mul_l2_of_top hm p).toLp _) ((memLp_mul_l2_of_top hm q).toLp _),
          (memLp_mul_l2_of_top hm p).coeFn_toLp, (memLp_mul_l2_of_top hm q).coeFn_toLp]
          with x h1 h2 h3 hp hq; rw [h1, h3, Pi.add_apply, hp, hq, h2, Pi.add_apply, mul_add]
      map_smul' c p := Lp.ext <| by
        filter_upwards [(memLp_mul_l2_of_top hm (c • p)).coeFn_toLp, Lp.coeFn_smul c p,
          Lp.coeFn_smul c ((memLp_mul_l2_of_top hm p).toLp _),
          (memLp_mul_l2_of_top hm p).coeFn_toLp] with x h1 hcp h2 hp
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, smul_eq_mul, hp, hcp, Pi.smul_apply,
          smul_eq_mul, mul_left_comm] }
    (eLpNorm m ∞ (volume.restrict (Ω : Set (Euclid d)))).toReal fun p ↦ le_of_sq_le_sq (by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [(memLp_mul_l2_of_top hm p).norm_toLp_sq, mul_pow, ← Lp.integral_norm_sq_eq_norm_sq p,
        ← integral_const_mul]
      refine integral_mono_ae ((memLp_mul_l2_of_top hm p).norm.integrable_sq)
        (((Lp.memLp p).norm.integrable_sq).const_mul _) ?_
      filter_upwards [ae_norm_le_toReal_eLpNorm_top hm] with x hx; rw [norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hx 2) (sq_nonneg _))
      (mul_nonneg ENNReal.toReal_nonneg (norm_nonneg p))
private theorem mulComplexL2L_apply_ae {m : Euclid d → ℂ}
    (hm : MemLp m ∞ (volume.restrict (Ω : Set (Euclid d)))) (p : ComplexL2 Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (Euclid d)), mulComplexL2L hm p x = m x * p x :=
  (memLp_mul_l2_of_top hm p).coeFn_toLp
private theorem coeFn_finset_sum_lp2 {ι : Type*} (s : Finset ι) (f : ι → ComplexL2 Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (Euclid d)), (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume.restrict (Ω : Set (Euclid d)))] with x hx
    simpa only [Finset.sum_empty, Pi.zero_apply] using hx
  | insert j s hjs ih =>
    filter_upwards [Lp.coeFn_add (f j) (∑ i ∈ s, f i), ih] with x ha hs
    rw [Finset.sum_insert hjs, ha, Pi.add_apply, hs, Finset.sum_insert hjs]
private def fintypeDotL {ι : Type*} [Fintype ι] {g : Euclid d → ι → ℂ}
    (hg : ∀ i, MemLp (fun x ↦ g x i) ∞ (volume.restrict (Ω : Set (Euclid d)))) :
    PiLp 2 (fun _ : ι ↦ ComplexL2 Ω) →L[ℂ] ComplexL2 Ω :=
  ∑ i : ι, (mulComplexL2L (hg i)).comp (piLpProjComplexL i)
private theorem fintypeDotL_apply_ae {ι : Type*} [Fintype ι] {g : Euclid d → ι → ℂ}
    (hg : ∀ i, MemLp (fun x ↦ g x i) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (v : PiLp 2 (fun _ : ι ↦ ComplexL2 Ω)) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (Euclid d)), fintypeDotL hg v x = ∑ i : ι, g x i * v i x := by
  filter_upwards [coeFn_finset_sum_lp2 Finset.univ (fun i ↦ mulComplexL2L (hg i) (v i)),
    eventually_all.mpr fun i : ι ↦ mulComplexL2L_apply_ae (hg i) (v i)] with x hsum hi
  change (∑ i : ι, (mulComplexL2L (hg i)).comp (piLpProjComplexL i)) v x = _
  rw [FunLike.coe_sum, Finset.sum_apply]; exact hsum.trans (Finset.sum_congr rfl fun i _ ↦ hi i)
private theorem norm_fintypeDotL_le {ι : Type*} [Fintype ι] {g : Euclid d → ι → ℂ}
    (hg : ∀ i, MemLp (fun x ↦ g x i) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (v : PiLp 2 (fun _ : ι ↦ ComplexL2 Ω)) : ‖fintypeDotL hg v‖ ≤
      (eLpNorm (fun x ↦ Real.sqrt (∑ i : ι, ‖g x i‖ ^ 2)) ∞
        (volume.restrict (Ω : Set (Euclid d)))).toReal * ‖v‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg ENNReal.toReal_nonneg (norm_nonneg v))
  rw [← Lp.integral_norm_sq_eq_norm_sq, mul_pow, PiLp.norm_sq_eq_of_L2]
  simp_rw [← Lp.integral_norm_sq_eq_norm_sq]
  rw [← integral_finsetSum Finset.univ (fun i _ ↦ (Lp.memLp (v i)).norm.integrable_sq),
    ← integral_const_mul]
  refine integral_mono_ae ((Lp.memLp (fintypeDotL hg v)).norm.integrable_sq)
    ((integrable_finsetSum Finset.univ (fun i _ ↦ (Lp.memLp (v i)).norm.integrable_sq)).const_mul _)
    ?_
  filter_upwards [fintypeDotL_apply_ae hg v, ae_sum_norm_sq_le_essSup_sq g hg] with x hv hx
  rw [hv]; exact (norm_sum_mul_sq_le Finset.univ (g x) (fun i ↦ v i x)).trans
    (mul_le_mul_of_nonneg_right hx (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

section VecOps
variable {g : Euclid d → Fin d → ℂ}
  (hg : ∀ i, MemLp (fun x ↦ g x i) ∞ (volume.restrict (Ω : Set (Euclid d))))
/-- Bounded `ℂ`-linear vector-by-scalar multiplication `p ↦ g · p` for `g ∈ L^∞(Ω; ℂ^d)`. -/
def vecScalarMulL : ComplexL2 Ω →L[ℂ] ComplexL2Vec d Ω :=
  piLpOfComponentsL (fun i ↦ mulComplexL2L (hg i))
/-- Almost-everywhere evaluation of `vecScalarMulL`. -/
theorem vecScalarMulL_apply_ae (p : ComplexL2 Ω) (i : Fin d) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (Euclid d)), vecScalarMulL hg p i x = g x i * p x :=
  mulComplexL2L_apply_ae (hg i) p
/-- Pointwise norm bound `‖g · p‖_{L²} ≤ ‖g‖_{L^∞} ‖p‖_{L²}` for `vecScalarMulL`. -/
theorem norm_vecScalarMulL_le (p : ComplexL2 Ω) :
    ‖vecScalarMulL hg p‖ ≤ vecEuclidEssSup Ω g * ‖p‖ := by
  let μ := volume.restrict (Ω : Set (Euclid d))
  refine le_of_sq_le_sq ?_ (mul_nonneg (vecEuclidEssSup_nonneg Ω g) (norm_nonneg p))
  rw [PiLp.norm_sq_eq_of_L2]
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      Integrable (fun x ↦ ‖g x i‖ ^ 2 * ‖p x‖ ^ 2) μ := fun i _ ↦
    ((memLp_mul_l2_of_top (hg i) p).norm.integrable_sq).congr
      (Filter.Eventually.of_forall fun x ↦ by dsimp only; rw [norm_mul, mul_pow])
  have hsum : (∑ i : Fin d, ‖vecScalarMulL hg p i‖ ^ 2) =
      ∑ i : Fin d, ∫ x, ‖g x i‖ ^ 2 * ‖p x‖ ^ 2 ∂μ := Finset.sum_congr rfl fun i _ ↦ by
    rw [← Lp.integral_norm_sq_eq_norm_sq]; refine integral_congr_ae ?_
    filter_upwards [vecScalarMulL_apply_ae hg p i] with x hx; rw [hx, norm_mul, mul_pow]
  rw [hsum, ← integral_finsetSum Finset.univ hint, mul_pow, ← Lp.integral_norm_sq_eq_norm_sq p,
    ← integral_const_mul]
  refine integral_mono_ae (integrable_finsetSum Finset.univ hint)
    (((Lp.memLp p).norm.integrable_sq).const_mul _) ?_
  filter_upwards [ae_sum_norm_sq_le_essSup_sq g hg] with x hx
  rw [← Finset.sum_mul]; rw [← vecEuclidEssSup_def] at hx
  exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)
/-- Operator-norm bound `‖vecScalarMulL hg‖ ≤ vecEuclidEssSup Ω g`. -/
theorem opNorm_vecScalarMulL_le : ‖vecScalarMulL hg‖ ≤ vecEuclidEssSup Ω g :=
  ContinuousLinearMap.opNorm_le_bound _ (vecEuclidEssSup_nonneg Ω g) (norm_vecScalarMulL_le hg)
/-- Bounded `ℂ`-linear inner contraction `v ↦ g · v = ∑_i g_i v_i` for `g ∈ L^∞(Ω; ℂ^d)`. -/
def vecDotL : ComplexL2Vec d Ω →L[ℂ] ComplexL2 Ω := fintypeDotL hg
/-- Almost-everywhere evaluation of `vecDotL`. -/
theorem vecDotL_apply_ae (v : ComplexL2Vec d Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (Euclid d)), vecDotL hg v x = ∑ i : Fin d, g x i * v i x :=
  fintypeDotL_apply_ae hg v
/-- Pointwise norm bound `‖g · v‖_{L²} ≤ ‖g‖_{L^∞} ‖v‖_{L²}` for `vecDotL`. -/
theorem norm_vecDotL_le (v : ComplexL2Vec d Ω) : ‖vecDotL hg v‖ ≤ vecEuclidEssSup Ω g * ‖v‖ :=
  norm_fintypeDotL_le hg v
/-- Operator-norm bound `‖vecDotL hg‖ ≤ vecEuclidEssSup Ω g`. -/
theorem opNorm_vecDotL_le : ‖vecDotL hg‖ ≤ vecEuclidEssSup Ω g :=
  ContinuousLinearMap.opNorm_le_bound _ (vecEuclidEssSup_nonneg Ω g) (norm_vecDotL_le hg)
end VecOps

section MatOps
private def flattenL2MatL : ComplexL2Mat d Ω →L[ℂ] PiLp 2 (fun _ : Fin d × Fin d ↦ ComplexL2 Ω) :=
  piLpOfComponentsL fun p : Fin d × Fin d ↦ (piLpProjComplexL p.2).comp (piLpProjComplexL p.1)
private theorem norm_flattenL2MatL_le (G : ComplexL2Mat d Ω) : ‖flattenL2MatL G‖ ≤ ‖G‖ :=
  le_of_sq_le_sq (by
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, PiLp.norm_sq_eq_of_L2]
    exact le_of_eq (Finset.sum_congr rfl fun i _ ↦ (PiLp.norm_sq_eq_of_L2 _ (G i)).symm))
    (norm_nonneg G)
variable {M : Euclid d → Matrix (Fin d) (Fin d) ℂ}
  (hM : ∀ i j, MemLp (fun x ↦ M x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
/-- Bounded `ℂ`-linear matrix-vector multiplication `w ↦ M w` for `M ∈ L^∞(Ω; ℂ^{d×d})`. -/
def matVecMulCouplingL : ComplexL2Vec d Ω →L[ℂ] ComplexL2Vec d Ω :=
  piLpOfComponentsL fun i ↦ vecDotL (hM i)
@[simp] theorem matVecMulCouplingL_apply (w : ComplexL2Vec d Ω) (i : Fin d) :
    matVecMulCouplingL hM w i = vecDotL (hM i) w := by rfl
/-- Almost-everywhere evaluation of `matVecMulCouplingL`. -/
theorem matVecMulCouplingL_apply_ae (w : ComplexL2Vec d Ω) (i : Fin d) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (Euclid d)),
      matVecMulCouplingL hM w i x = ∑ j : Fin d, M x i j * w j x := vecDotL_apply_ae (hM i) w
/-- Pointwise norm bound `‖M w‖_{L²} ≤ ‖M‖_{L^∞} ‖w‖_{L²}` for `matVecMulCouplingL`. -/
theorem norm_matVecMulCouplingL_le (w : ComplexL2Vec d Ω) :
    ‖matVecMulCouplingL hM w‖ ≤ matrixFrobEssSup Ω M * ‖w‖ := by
  let μ := volume.restrict (Ω : Set (Euclid d))
  refine le_of_sq_le_sq ?_ (mul_nonneg (matrixFrobEssSup_nonneg Ω M) (norm_nonneg w))
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2]
  have hintL : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      Integrable (fun x ↦ ‖vecDotL (hM i) w x‖ ^ 2) μ :=
    fun i _ ↦ (Lp.memLp (vecDotL (hM i) w)).norm.integrable_sq
  have hintR : ∀ j ∈ (Finset.univ : Finset (Fin d)), Integrable (fun x ↦ ‖w j x‖ ^ 2) μ :=
    fun j _ ↦ (Lp.memLp (w j)).norm.integrable_sq
  simp_rw [matVecMulCouplingL_apply, ← Lp.integral_norm_sq_eq_norm_sq]
  rw [← integral_finsetSum Finset.univ hintL, ← integral_finsetSum Finset.univ hintR,
    ← integral_const_mul]
  refine integral_mono_ae (integrable_finsetSum Finset.univ hintL)
    ((integrable_finsetSum Finset.univ hintR).const_mul _) ?_
  filter_upwards [eventually_all.mpr fun i : Fin d ↦ vecDotL_apply_ae (hM i) w,
    ae_sum_norm_sq_le_matrixFrobEssSup_sq hM] with x hw hx
  refine (le_of_le_of_eq (Finset.sum_le_sum fun i _ ↦ ?_) (Finset.sum_mul _ _ _).symm).trans
    (mul_le_mul_of_nonneg_right hx (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  rw [hw i]; exact norm_sum_mul_sq_le Finset.univ (M x i) (fun j ↦ w j x)
/-- Operator-norm bound `‖matVecMulCouplingL hM‖ ≤ matrixFrobEssSup Ω M`. -/
theorem opNorm_matVecMulCouplingL_le : ‖matVecMulCouplingL hM‖ ≤ matrixFrobEssSup Ω M :=
  ContinuousLinearMap.opNorm_le_bound _ (matrixFrobEssSup_nonneg Ω M)
    (norm_matVecMulCouplingL_le hM)
/-- Bounded `ℂ`-linear Frobenius double contraction `G ↦ M : G` for `M ∈ L^∞(Ω; ℂ^{d×d})`. -/
def matDoubleContractL : ComplexL2Mat d Ω →L[ℂ] ComplexL2 Ω :=
  (fintypeDotL (fun p : Fin d × Fin d ↦ hM p.1 p.2)).comp flattenL2MatL
/-- Almost-everywhere evaluation of `matDoubleContractL`. -/
theorem matDoubleContractL_apply_ae (G : ComplexL2Mat d Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (Euclid d)),
      matDoubleContractL hM G x = ∑ i : Fin d, ∑ j : Fin d, M x i j * G i j x := by
  filter_upwards [fintypeDotL_apply_ae (fun p : Fin d × Fin d ↦ hM p.1 p.2) (flattenL2MatL G)]
    with x hx; exact hx.trans (Fintype.sum_prod_type _)
/-- Pointwise norm bound `‖M : G‖_{L²} ≤ ‖M‖_{L^∞} ‖G‖_{L²}` for `matDoubleContractL`. -/
theorem norm_matDoubleContractL_le (G : ComplexL2Mat d Ω) :
    ‖matDoubleContractL hM G‖ ≤ matrixFrobEssSup Ω M * ‖G‖ := by
  have h1 := norm_fintypeDotL_le (fun p : Fin d × Fin d ↦ hM p.1 p.2) (flattenL2MatL G)
  have h2 : (eLpNorm (fun x ↦ Real.sqrt (∑ p : Fin d × Fin d, ‖M x p.1 p.2‖ ^ 2)) ∞
      (volume.restrict (Ω : Set (Euclid d)))).toReal = matrixFrobEssSup Ω M := by
    rw [matrixFrobEssSup_def]; congr 3; ext x; congr 1; exact Fintype.sum_prod_type _
  rw [h2] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (norm_flattenL2MatL_le G) (matrixFrobEssSup_nonneg Ω M))
/-- Operator-norm bound `‖matDoubleContractL hM‖ ≤ matrixFrobEssSup Ω M`. -/
theorem opNorm_matDoubleContractL_le : ‖matDoubleContractL hM‖ ≤ matrixFrobEssSup Ω M :=
  ContinuousLinearMap.opNorm_le_bound _ (matrixFrobEssSup_nonneg Ω M)
    (norm_matDoubleContractL_le hM)
end MatOps
end EssSupAndMul

/-! ### 2. Weak Product Rule and `H¹₀` Integration by Parts for `HasWeakRowDivOn` -/
section WeakRowDivIBP
variable {d : ℕ} {Ω : Opens (Euclid d)}
private theorem ofRealW1p_ofTestFunction (φ : 𝓓(Ω, ℝ)) :
    ComplexW12.ofRealW1p (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      ComplexW12.ofTestFunction volume Ω φ := by
  have h := ComplexW12.ofRealW1p_re_add_I_smul_im (ComplexW12.ofTestFunction volume Ω φ)
  rwa [ComplexW12.re_ofTestFunction, ComplexW12.im_ofTestFunction, map_zero, smul_zero, add_zero]
    at h
private theorem integrableOn_linf_mul_l2 {m : Euclid d → ℂ}
    (hm : MemLp m ∞ (volume.restrict (Ω : Set (Euclid d)))) (f g : ComplexL2 Ω) :
    IntegrableOn (fun x ↦ m x * f x * g x) (Ω : Set (Euclid d)) volume :=
  memLp_one_iff_integrable.mp ((memLp_mul_l2_of_top hm f).mul (Lp.memLp g))
private theorem sesqInner_weakVecDiv_h10_test {m : Euclid d → Fin d → ℂ} {divm : Euclid d → ℂ}
    (hm : ∀ k, MemLp (fun x ↦ m x k) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hdivm : MemLp divm ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hdiv : ∀ φ : 𝓓(Ω, ℝ), ∫ x in (Ω : Set (Euclid d)),
      (∑ k : Fin d, m x k * (fderiv ℝ (φ : Euclid d → ℝ) x (EuclideanSpace.single k 1) : ℂ)) =
      -∫ x in (Ω : Set (Euclid d)), divm x * (φ x : ℂ)) (u : ComplexH10 Ω) (ψ : 𝓓(Ω, ℝ)) :
    sesqInner (mulComplexL2L hdivm (complexH10ToL2L u) +
        vecDotL hm (complexGradL (complexH10InclL u))) (complexH10ToL2L (ofRealTestFunctionH10 ψ)) =
      -sesqInner (complexH10ToL2L u) (vecDotL (fun k ↦ memLp_star_top (hm k))
        (complexGradL (ComplexW12.ofTestFunction volume Ω ψ))) := by
  let T1 : ComplexH1 Ω →L[ℂ] ComplexL2 Ω :=
    (mulComplexL2L hdivm).comp complexH1ToL2L + (vecDotL hm).comp complexGradL
  let qψ := complexH10ToL2L (ofRealTestFunctionH10 ψ)
  let uψ := ComplexW12.ofTestFunction volume Ω ψ
  let rψ := vecDotL (fun k ↦ memLp_star_top (hm k)) (complexGradL uψ)
  have hreal : ∀ w ∈ w1p0Submodule volume Ω 2, sesqInner (T1 (ComplexW12.ofRealW1p w)) qψ =
      -sesqInner (complexH1ToL2L (ComplexW12.ofRealW1p w)) rψ := fun w hw ↦ by
    have hs : IsClosed {v : W1p volume Ω 2 | sesqInner (T1 (ComplexW12.ofRealW1p v)) qψ =
        -sesqInner (complexH1ToL2L (ComplexW12.ofRealW1p v)) rψ} := by
      simp_rw [sesqInner_def]; exact isClosed_eq
        (continuous_const.inner (T1.continuous.comp ComplexW12.ofRealW1p.continuous))
        ((continuous_const.inner (complexH1ToL2L.continuous.comp
          ComplexW12.ofRealW1p.continuous)).neg)
    refine w1p0Submodule_subset_of_isClosed hs (fun φ ↦ ?_) hw
    change sesqInner (T1 _) qψ = -sesqInner (complexH1ToL2L _) rψ; rw [ofRealW1p_ofTestFunction φ]
    let uφ := ComplexW12.ofTestFunction volume Ω φ
    obtain ⟨Φ, hΦ⟩ := TestFunction.exists_coe_eq_smul_of_contDiffOn φ.contDiff.contDiffOn ψ
    have hΦ_apply (x : Euclid d) : (Φ : Euclid d → ℝ) x = φ x * ψ x := by
      simpa [smul_eq_mul] using congrFun hΦ x
    have hΦ_fderiv (k : Fin d) (x : Euclid d) :
        fderiv ℝ (Φ : Euclid d → ℝ) x (EuclideanSpace.single k 1) =
          φ x * fderiv ℝ (ψ : Euclid d → ℝ) x (EuclideanSpace.single k 1) +
            fderiv ℝ (φ : Euclid d → ℝ) x (EuclideanSpace.single k 1) * ψ x := by
      rw [funext hΦ_apply, fderiv_fun_mul (φ.contDiff.differentiable (by simp)).differentiableAt
        (ψ.contDiff.differentiable (by simp)).differentiableAt]; simp [mul_comm]
    have hφ_ae : ∀ᵐ x ∂volume.restrict (Ω : Set (Euclid d)), complexH1ToL2L uφ x = (φ x : ℂ) := by
      simpa only [complexH10ToL2L_apply, complexH10InclL_ofRealTestFunctionH10] using
        complexH10ToL2L_ofRealTestFunctionH10_ae φ
    have hψ_ae := complexH10ToL2L_ofRealTestFunctionH10_ae ψ
    have hintL : ∀ k ∈ (Finset.univ : Finset (Fin d)), IntegrableOn
        (fun x ↦ m x k * (fderiv ℝ (φ : Euclid d → ℝ) x (EuclideanSpace.single k 1) : ℂ) *
          (ψ x : ℂ)) (Ω : Set (Euclid d)) volume := fun k _ ↦
      (integrableOn_linf_mul_l2 (hm k) (complexGradL uφ k) qψ).congr_fun_ae (by
        filter_upwards [complexPartialDerivL_ofTestFunction_ae k φ, hψ_ae] with x hk hq
        rw [complexGradL_apply, hk, hq])
    have hintR : ∀ k ∈ (Finset.univ : Finset (Fin d)), IntegrableOn
        (fun x ↦ m x k * (φ x : ℂ) *
          (fderiv ℝ (ψ : Euclid d → ℝ) x (EuclideanSpace.single k 1) : ℂ))
        (Ω : Set (Euclid d)) volume := fun k _ ↦
      (integrableOn_linf_mul_l2 (hm k) (complexH1ToL2L uφ) (complexGradL uψ k)).congr_fun_ae (by
        filter_upwards [hφ_ae, complexPartialDerivL_ofTestFunction_ae k ψ] with x hp hk
        rw [hp, complexGradL_apply, hk])
    have hL : sesqInner (T1 uφ) qψ = (∫ x in (Ω : Set (Euclid d)), divm x * (Φ x : ℂ)) +
        ∑ k : Fin d, ∫ x in (Ω : Set (Euclid d)),
          m x k * (fderiv ℝ (φ : Euclid d → ℝ) x (EuclideanSpace.single k 1) : ℂ) * (ψ x : ℂ) := by
      change sesqInner (mulComplexL2L hdivm (complexH1ToL2L uφ) + vecDotL hm (complexGradL uφ))
        qψ = _
      rw [sesqInner_add_left, sesqInner_lp2_eq_integral, sesqInner_lp2_eq_integral]; congr 1
      · refine integral_congr_ae ?_
        filter_upwards [mulComplexL2L_apply_ae hdivm (complexH1ToL2L uφ), hφ_ae, hψ_ae]
          with x hm1 hp hq
        rw [hm1, hp, hq, Complex.star_def, Complex.conj_ofReal, hΦ_apply, Complex.ofReal_mul,
          mul_assoc]
      · rw [← integral_finsetSum Finset.univ hintL]; refine integral_congr_ae ?_
        filter_upwards [vecDotL_apply_ae hm (complexGradL uφ), hψ_ae,
          eventually_all.mpr fun k ↦ complexPartialDerivL_ofTestFunction_ae k φ] with x hv hq hdk
        rw [hv, hq, Complex.star_def, Complex.conj_ofReal, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [complexGradL_apply, hdk k]
    have hR : sesqInner (complexH1ToL2L uφ) rψ = ∑ k : Fin d, ∫ x in (Ω : Set (Euclid d)),
        m x k * (φ x : ℂ) * (fderiv ℝ (ψ : Euclid d → ℝ) x (EuclideanSpace.single k 1) : ℂ) := by
      rw [sesqInner_lp2_eq_integral, ← integral_finsetSum Finset.univ hintR]
      refine integral_congr_ae ?_
      filter_upwards [hφ_ae, vecDotL_apply_ae (fun k ↦ memLp_star_top (hm k)) (complexGradL uψ),
        eventually_all.mpr fun k ↦ complexPartialDerivL_ofTestFunction_ae k ψ] with x hp hv hdk
      rw [hp, hv, star_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [complexGradL_apply, hdk k, star_mul, star_star, Complex.star_def, Complex.conj_ofReal]
      ring
    have hdivΦ := hdiv Φ
    have heq : (fun x ↦ ∑ k : Fin d,
        m x k * (fderiv ℝ (Φ : Euclid d → ℝ) x (EuclideanSpace.single k 1) : ℂ)) =
        fun x ↦ (∑ k : Fin d, m x k * (φ x : ℂ) *
          (fderiv ℝ (ψ : Euclid d → ℝ) x (EuclideanSpace.single k 1) : ℂ)) +
          (∑ k : Fin d, m x k *
            (fderiv ℝ (φ : Euclid d → ℝ) x (EuclideanSpace.single k 1) : ℂ) * (ψ x : ℂ)) := by
      ext x; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hΦ_fderiv k x, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul]; ring
    rw [heq, integral_add (integrable_finsetSum Finset.univ hintR)
      (integrable_finsetSum Finset.univ hintL), integral_finsetSum Finset.univ hintR,
      integral_finsetSum Finset.univ hintL] at hdivΦ
    rw [hL, hR]; linear_combination hdivΦ
  have hu := (mem_complexH10Submodule_iff u.val).mp u.mem
  have hsplit : complexH10InclL u =
      ComplexW12.ofRealW1p u.val.re + Complex.I • ComplexW12.ofRealW1p u.val.im := by
    rw [complexH10InclL_apply]; exact (ComplexW12.ofRealW1p_re_add_I_smul_im u.val).symm
  rw [complexH10ToL2L_apply]
  change sesqInner (T1 (complexH10InclL u)) qψ = -sesqInner (complexH1ToL2L (complexH10InclL u)) rψ
  rw [hsplit, map_add, map_smul, sesqInner_add_left, sesqInner_smul_left, map_add, map_smul,
    sesqInner_add_left, sesqInner_smul_left, hreal u.val.re hu.1, hreal u.val.im hu.2]; ring
private theorem exists_h10_eq_on_tsupport (u : ComplexH1 Ω) (ψ : 𝓓(Ω, ℝ)) :
    ∃ u₀ : ComplexH10 Ω,
      (∀ᵐ x ∂volume.restrict (Ω : Set (Euclid d)), x ∈ tsupport (ψ : Euclid d → ℝ) →
        complexH10ToL2L u₀ x = complexH1ToL2L u x) ∧
      (∀ k : Fin d, ∀ᵐ x ∂volume.restrict (Ω : Set (Euclid d)), x ∈ tsupport (ψ : Euclid d → ℝ) →
        complexGradL (complexH10InclL u₀) k x = complexGradL u k x) := by
  obtain ⟨χ, M₀, hχ, _, hKχ, hχ_cpt, hχ_ts, hM₀, hχM, hgradχM⟩ :=
    ψ.hasCompactSupport.exists_contDiff_cutoff_with_bounds Ω.isOpen ψ.tsupport_subset
  have hχM' : ∀ x ∈ Ω, |χ x| ≤ M₀ := fun x _ ↦ hχM x
  have hgradχM' : ∀ x ∈ Ω, ‖∇ χ x‖ ≤ M₀ := fun x _ ↦ hgradχM x
  let ure := W1p.contDiffSMul χ hχ hM₀ hχM' hgradχM' u.re
  let uim := W1p.contDiffSMul χ hχ hM₀ hχM' hgradχM' u.im
  have hmem (w : W1p volume Ω 2) :
      ComplexW12.ofRealW1p (W1p.contDiffSMul χ hχ hM₀ hχM' hgradχM' w) ∈ complexH10Submodule Ω :=
    (mem_complexH10Submodule_iff _).mpr
      ⟨by rw [ComplexW12.re_ofRealW1p]
          exact W1p.contDiffSMul_mem_w1p0Submodule_of_hasCompactSupport (by simp) hχ hM₀ hχM'
            hgradχM' hχ_cpt hχ_ts w,
       by rw [ComplexW12.im_ofRealW1p]; exact (w1p0Submodule volume Ω 2).toSubmodule.zero_mem⟩
  let uχ_h1 : ComplexH1 Ω := ComplexW12.ofRealW1p ure + Complex.I • ComplexW12.ofRealW1p uim
  have huχ_re : uχ_h1.re = ure := by simp [uχ_h1, ComplexW12.re_add, ComplexW12.re_smul]
  have huχ_im : uχ_h1.im = uim := by simp [uχ_h1, ComplexW12.im_add, ComplexW12.im_smul]
  have hχ_one : ∀ x ∈ tsupport (ψ : Euclid d → ℝ), χ x = 1 ∧ ∇ χ x = 0 := fun x hx ↦ by
    have hnhds : χ =ᶠ[𝓝 x] (fun _ ↦ (1 : ℝ)) := Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨interior (χ ⁻¹' {1}), isOpen_interior.mem_nhds (hKχ hx), fun _ hy ↦ interior_subset hy⟩
    exact ⟨hnhds.eq_of_nhds, by rw [_root_.gradient, hnhds.fderiv_eq, fderiv_const_apply, map_zero]⟩
  refine ⟨⟨uχ_h1, add_mem (hmem u.re) ((complexH10Submodule Ω).smul_mem Complex.I (hmem u.im))⟩,
    ?_, fun k ↦ ?_⟩
  · filter_upwards [complexH1ToL2L_apply_ae uχ_h1, complexH1ToL2L_apply_ae u,
      W1p.value_contDiffSMul_ae hχ hM₀ hχM' hgradχM' u.re,
      W1p.value_contDiffSMul_ae hχ hM₀ hχM' hgradχM' u.im] with x h1 h2 hre him hxK
    rw [complexH10ToL2L_apply, complexH10InclL_apply, h1, h2, huχ_re, huχ_im, hre, him,
      (hχ_one x hxK).1]; simp
  · filter_upwards [complexPartialDerivL_apply_ae k uχ_h1, complexPartialDerivL_apply_ae k u,
      W1p.gradient_contDiffSMul_ae hχ hM₀ hχM' hgradχM' u.re,
      W1p.gradient_contDiffSMul_ae hχ hM₀ hχM' hgradχM' u.im] with x h1 h2 hre him hxK
    obtain ⟨hχ1, hgrad0⟩ := hχ_one x hxK
    rw [complexH10InclL_apply, complexGradL_apply, complexGradL_apply, h1, h2, huχ_re, huχ_im,
      hre, him, hχ1, hgrad0]; simp
private theorem sesqInner_weakVecDiv_h1_test {m : Euclid d → Fin d → ℂ} {divm : Euclid d → ℂ}
    (hm : ∀ k, MemLp (fun x ↦ m x k) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hdivm : MemLp divm ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hdiv : ∀ φ : 𝓓(Ω, ℝ), ∫ x in (Ω : Set (Euclid d)),
      (∑ k : Fin d, m x k * (fderiv ℝ (φ : Euclid d → ℝ) x (EuclideanSpace.single k 1) : ℂ)) =
      -∫ x in (Ω : Set (Euclid d)), divm x * (φ x : ℂ)) (u : ComplexH1 Ω) (ψ : 𝓓(Ω, ℝ)) :
    sesqInner (mulComplexL2L hdivm (complexH1ToL2L u) + vecDotL hm (complexGradL u))
      (complexH10ToL2L (ofRealTestFunctionH10 ψ)) = -sesqInner (complexH1ToL2L u)
        (vecDotL (fun k ↦ memLp_star_top (hm k))
          (complexGradL (ComplexW12.ofTestFunction volume Ω ψ))) := by
  obtain ⟨u₀, hval, hgrad⟩ := exists_h10_eq_on_tsupport u ψ
  have hL : sesqInner (mulComplexL2L hdivm (complexH10ToL2L u₀) +
      vecDotL hm (complexGradL (complexH10InclL u₀))) (complexH10ToL2L (ofRealTestFunctionH10 ψ)) =
      sesqInner (mulComplexL2L hdivm (complexH1ToL2L u) + vecDotL hm (complexGradL u))
      (complexH10ToL2L (ofRealTestFunctionH10 ψ)) := by
    rw [sesqInner_lp2_eq_integral, sesqInner_lp2_eq_integral]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add (mulComplexL2L hdivm (complexH10ToL2L u₀))
        (vecDotL hm (complexGradL (complexH10InclL u₀))),
      Lp.coeFn_add (mulComplexL2L hdivm (complexH1ToL2L u)) (vecDotL hm (complexGradL u)),
      mulComplexL2L_apply_ae hdivm (complexH10ToL2L u₀),
      mulComplexL2L_apply_ae hdivm (complexH1ToL2L u),
      vecDotL_apply_ae hm (complexGradL (complexH10InclL u₀)), vecDotL_apply_ae hm (complexGradL u),
      hval, eventually_all.mpr hgrad, complexH10ToL2L_ofRealTestFunctionH10_ae ψ]
      with x ha1 ha2 hm1 hm2 hv1 hv2 hv0 hgr hψx
    rw [ha1, ha2, Pi.add_apply, Pi.add_apply, hψx]
    by_cases hxK : x ∈ tsupport (ψ : Euclid d → ℝ)
    · rw [hm1, hm2, hv1, hv2, hv0 hxK]; congr 2
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hgr k hxK]
    · rw [image_eq_zero_of_notMem_tsupport hxK, Complex.ofReal_zero, star_zero, mul_zero, mul_zero]
  have hR : sesqInner (complexH10ToL2L u₀) (vecDotL (fun k ↦ memLp_star_top (hm k))
        (complexGradL (ComplexW12.ofTestFunction volume Ω ψ))) =
      sesqInner (complexH1ToL2L u) (vecDotL (fun k ↦ memLp_star_top (hm k))
        (complexGradL (ComplexW12.ofTestFunction volume Ω ψ))) := by
    rw [sesqInner_lp2_eq_integral, sesqInner_lp2_eq_integral]; refine integral_congr_ae ?_
    filter_upwards [hval, vecDotL_apply_ae (fun k ↦ memLp_star_top (hm k))
        (complexGradL (ComplexW12.ofTestFunction volume Ω ψ)),
      eventually_all.mpr fun k ↦ complexPartialDerivL_ofTestFunction_ae k ψ] with x hv0 hv hdψx
    rw [hv]
    by_cases hxK : x ∈ tsupport (ψ : Euclid d → ℝ)
    · rw [hv0 hxK]
    · have hf0 : fderiv ℝ (ψ : Euclid d → ℝ) x = 0 := by
        rw [(notMem_tsupport_iff_eventuallyEq.mp hxK).fderiv_eq]; exact fderiv_const_apply (0 : ℝ)
      have hs0 : ∑ k : Fin d, star (m x k) *
          complexGradL (ComplexW12.ofTestFunction volume Ω ψ) k x = 0 := Finset.sum_eq_zero
        fun k _ ↦ by rw [complexGradL_apply, hdψx k, hf0, zero_apply, Complex.ofReal_zero, mul_zero]
      rw [hs0, star_zero, mul_zero, mul_zero]
  rw [← hL, ← hR]; exact sesqInner_weakVecDiv_h10_test hm hdivm hdiv u₀ ψ
private theorem sesqInner_weakVecDiv_h1_h10 {m : Euclid d → Fin d → ℂ} {divm : Euclid d → ℂ}
    (hm : ∀ k, MemLp (fun x ↦ m x k) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hdivm : MemLp divm ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hdiv : ∀ φ : 𝓓(Ω, ℝ), ∫ x in (Ω : Set (Euclid d)),
      (∑ k : Fin d, m x k * (fderiv ℝ (φ : Euclid d → ℝ) x (EuclideanSpace.single k 1) : ℂ)) =
      -∫ x in (Ω : Set (Euclid d)), divm x * (φ x : ℂ)) (u : ComplexH1 Ω) (v : ComplexH10 Ω) :
    sesqInner (mulComplexL2L hdivm (complexH1ToL2L u) + vecDotL hm (complexGradL u))
      (complexH10ToL2L v) = -sesqInner (complexH1ToL2L u)
        (vecDotL (fun k ↦ memLp_star_top (hm k)) (complexGradL (complexH10InclL v))) := by
  let lhsVec := mulComplexL2L hdivm (complexH1ToL2L u) + vecDotL hm (complexGradL u)
  let R2 : ComplexH1 Ω →L[ℂ] ComplexL2 Ω :=
    (vecDotL (fun k ↦ memLp_star_top (hm k))).comp complexGradL
  have hreal : ∀ w ∈ w1p0Submodule volume Ω 2,
      sesqInner lhsVec (complexH1ToL2L (ComplexW12.ofRealW1p w)) =
        -sesqInner (complexH1ToL2L u) (R2 (ComplexW12.ofRealW1p w)) := fun w hw ↦ by
    have hs : IsClosed {y : W1p volume Ω 2 |
        sesqInner lhsVec (complexH1ToL2L (ComplexW12.ofRealW1p y)) =
          -sesqInner (complexH1ToL2L u) (R2 (ComplexW12.ofRealW1p y))} := by
      simp_rw [sesqInner_def]; exact isClosed_eq
        ((complexH1ToL2L.continuous.comp ComplexW12.ofRealW1p.continuous).inner continuous_const)
        (((R2.continuous.comp ComplexW12.ofRealW1p.continuous).inner continuous_const).neg)
    refine w1p0Submodule_subset_of_isClosed hs (fun ψ ↦ ?_) hw
    change sesqInner lhsVec (complexH1ToL2L _) = -sesqInner (complexH1ToL2L u) (R2 _)
    rw [ofRealW1p_ofTestFunction ψ]; have h := sesqInner_weakVecDiv_h1_test hm hdivm hdiv u ψ
    rwa [complexH10ToL2L_apply, complexH10InclL_ofRealTestFunctionH10] at h
  have hv := (mem_complexH10Submodule_iff v.val).mp v.mem
  have hsplit : complexH10InclL v =
      ComplexW12.ofRealW1p v.val.re + Complex.I • ComplexW12.ofRealW1p v.val.im := by
    rw [complexH10InclL_apply]; exact (ComplexW12.ofRealW1p_re_add_I_smul_im v.val).symm
  rw [complexH10ToL2L_apply]
  change sesqInner lhsVec (complexH1ToL2L (complexH10InclL v)) =
    -sesqInner (complexH1ToL2L u) (R2 (complexH10InclL v))
  rw [hsplit, map_add, map_smul, sesqInner_add_right, sesqInner_smul_right, map_add, map_smul,
    sesqInner_add_right, sesqInner_smul_right, hreal v.val.re hv.1, hreal v.val.im hv.2]; ring
private theorem integral_weakVecDiv_h1_eq_neg {m : Euclid d → Fin d → ℂ} {divm : Euclid d → ℂ}
    (hm : ∀ k, MemLp (fun x ↦ m x k) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hdivm : MemLp divm ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hdiv : ∀ φ : 𝓓(Ω, ℝ), ∫ x in (Ω : Set (Euclid d)),
      (∑ k : Fin d, m x k * (fderiv ℝ (φ : Euclid d → ℝ) x (EuclideanSpace.single k 1) : ℂ)) =
      -∫ x in (Ω : Set (Euclid d)), divm x * (φ x : ℂ)) (u : ComplexH1 Ω) (ψ : 𝓓(Ω, ℝ)) :
    ∫ x in (Ω : Set (Euclid d)),
        (mulComplexL2L hdivm (complexH1ToL2L u) + vecDotL hm (complexGradL u)) x * (ψ x : ℂ) =
      -∫ x in (Ω : Set (Euclid d)), (∑ k : Fin d, m x k * complexH1ToL2L u x *
        (fderiv ℝ (ψ : Euclid d → ℝ) x (EuclideanSpace.single k 1) : ℂ)) := by
  have h := sesqInner_weakVecDiv_h1_test hm hdivm hdiv u ψ
  rw [sesqInner_lp2_eq_integral, sesqInner_lp2_eq_integral] at h
  refine (integral_congr_ae ?_).symm.trans (h.trans (congrArg Neg.neg (integral_congr_ae ?_)))
  · filter_upwards [complexH10ToL2L_ofRealTestFunctionH10_ae ψ] with x hψ
    rw [hψ, Complex.star_def, Complex.conj_ofReal]
  · filter_upwards [vecDotL_apply_ae (fun k ↦ memLp_star_top (hm k))
        (complexGradL (ComplexW12.ofTestFunction volume Ω ψ)),
      eventually_all.mpr fun k ↦ complexPartialDerivL_ofTestFunction_ae k ψ] with x hv hdψ
    rw [hv, star_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [complexGradL_apply, hdψ k, star_mul, star_star, Complex.star_def, Complex.conj_ofReal]; ring

section RowDivThms
variable {M : Euclid d → Matrix (Fin d) (Fin d) ℂ} {g : Euclid d → Fin d → ℂ}
  (hM : ∀ i j, MemLp (fun x ↦ M x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
  (hg : ∀ i, MemLp (fun x ↦ g x i) ∞ (volume.restrict (Ω : Set (Euclid d))))
  (hdiv : HasWeakRowDivOn Ω M g)
include hdiv in
/-- Weak integration by parts on `H¹₀` for `M ∈ L^∞` with weak row-divergence `g ∈ L^∞`:
`⟨g p + M ∇p, w⟩ = -⟨p, conj(M) : ∇w⟩`. -/
theorem sesqInner_weakRowDiv_h10 (p : ComplexH10 Ω) (w : ComplexH10Vec d Ω) :
    sesqInner (vecScalarMulL hg (complexH10ToL2L p) +
        matVecMulCouplingL hM (complexGradL (complexH10InclL p))) (complexH10VecToL2L w) =
      -sesqInner (complexH10ToL2L p) (matDoubleContractL (M := fun x ↦ (M x).map star)
        (fun i j ↦ memLp_star_top (hM i j)) (complexVecGradL (complexH10VecInclL w))) := by
  rw [sesqInner_piLp]
  have hrow (i : Fin d) : sesqInner ((vecScalarMulL hg (complexH10ToL2L p) +
        matVecMulCouplingL hM (complexGradL (complexH10InclL p))) i) (complexH10VecToL2L w i) =
      -sesqInner (complexH10ToL2L p)
        (vecDotL (fun j ↦ memLp_star_top (hM i j)) (complexGradL (complexH10InclL (w i)))) := by
    rw [PiLp.add_apply, matVecMulCouplingL_apply, complexH10VecToL2L_apply, complexH10ToL2L_apply]
    exact sesqInner_weakVecDiv_h1_h10 (hM i) (hg i) (hasWeakRowDivOn_iff.mp hdiv i)
      (complexH10InclL p) (w i)
  simp_rw [hrow, Finset.sum_neg_distrib]; congr 1; rw [← sesqInner_sum_right]; congr 1
  refine Lp.ext ?_; filter_upwards [coeFn_finset_sum_lp2 Finset.univ
      (fun i ↦ vecDotL (fun j ↦ memLp_star_top (hM i j)) (complexGradL (complexH10InclL (w i)))),
    eventually_all.mpr fun i ↦ vecDotL_apply_ae (fun j ↦ memLp_star_top (hM i j))
      (complexGradL (complexH10InclL (w i))),
    matDoubleContractL_apply_ae (M := fun x ↦ (M x).map star) (fun i j ↦ memLp_star_top (hM i j))
      (complexVecGradL (complexH10VecInclL w))] with x hs hi hm
  rw [hs, hm]; exact Finset.sum_congr rfl fun i _ ↦ by
    rw [hi i]; exact Finset.sum_congr rfl fun j _ ↦ by
      simp [complexVecGradL_apply, complexH10VecInclL_apply]
include hdiv in
/-- Weak integration by parts on `H¹₀` for a.e. Hermitian `M ∈ L^∞` with weak row-divergence `g`:
`⟨g p + M ∇p, w⟩ = -⟨p, Mᵀ : ∇w⟩`. -/
theorem sesqInner_weakRowDiv_h10_of_isHermitian
    (hHerm : ∀ᵐ x ∂volume.restrict (Ω : Set (Euclid d)), (M x).IsHermitian)
    (p : ComplexH10 Ω) (w : ComplexH10Vec d Ω) :
    sesqInner (vecScalarMulL hg (complexH10ToL2L p) +
        matVecMulCouplingL hM (complexGradL (complexH10InclL p))) (complexH10VecToL2L w) =
      -sesqInner (complexH10ToL2L p) (matDoubleContractL (M := fun x ↦ (M x).transpose)
        (fun i j ↦ hM j i) (complexVecGradL (complexH10VecInclL w))) := by
  rw [sesqInner_weakRowDiv_h10 hM hg hdiv p w]; congr 2; refine Lp.ext ?_
  filter_upwards [matDoubleContractL_apply_ae (M := fun x ↦ (M x).map star)
      (fun i j ↦ memLp_star_top (hM i j)) (complexVecGradL (complexH10VecInclL w)),
    matDoubleContractL_apply_ae (M := fun x ↦ (M x).transpose) (fun i j ↦ hM j i)
      (complexVecGradL (complexH10VecInclL w)), hHerm] with x h1 h2 hh
  rw [h1, h2]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.map_apply, Matrix.transpose_apply,
    show star (M x i j) = M x j i from congrFun (congrFun hh j) i]
include hdiv in
/-- Distributional product rule on `ComplexH1 Ω` for `(∇ · M) p + M ∇p`. -/
theorem integral_weakRowDiv_mul_scalar_eq_neg (p : ComplexH1 Ω) (i : Fin d) (ψ : 𝓓(Ω, ℝ)) :
    ∫ x in (Ω : Set (Euclid d)),
        ((vecScalarMulL hg (complexH1ToL2L p) + matVecMulCouplingL hM (complexGradL p)) i x) *
          (ψ x : ℂ) = -∫ x in (Ω : Set (Euclid d)), (∑ j : Fin d, M x i j * complexH1ToL2L p x *
            (fderiv ℝ (ψ : Euclid d → ℝ) x (EuclideanSpace.single j 1) : ℂ)) :=
  integral_weakVecDiv_h1_eq_neg (hM i) (hg i) (hasWeakRowDivOn_iff.mp hdiv i) p ψ
end RowDivThms

private theorem complexH1VecToL2L_incl (w : ComplexH10Vec d Ω) :
    complexH1VecToL2L (complexH10VecInclL w) = complexH10VecToL2L w :=
  PiLp.ext fun i ↦ by simp [complexH10ToL2L_apply]

section ColDivThms
variable {M : Euclid d → Matrix (Fin d) (Fin d) ℂ} {colDivM : Euclid d → Fin d → ℂ}
  (hM : ∀ j k, MemLp (fun x ↦ M x j k) ∞ (volume.restrict (Ω : Set (Euclid d))))
  (hcol : ∀ j, MemLp (fun x ↦ colDivM x j) ∞ (volume.restrict (Ω : Set (Euclid d))))
  (hdivT : HasWeakRowDivOn Ω (fun x ↦ (M x).transpose) colDivM)
private theorem vecColDiv_eq_sum (v : ComplexH1Vec d Ω) :
    vecDotL hcol (complexH1VecToL2L v) +
        matDoubleContractL (M := fun x ↦ (M x).transpose) (fun j k ↦ hM k j) (complexVecGradL v) =
      ∑ j : Fin d, (mulComplexL2L (hcol j) (complexH1ToL2L (v j)) +
        vecDotL (fun k ↦ hM k j) (complexGradL (v j))) := Lp.ext <| by
  filter_upwards [Lp.coeFn_add (vecDotL hcol (complexH1VecToL2L v))
      (matDoubleContractL (M := fun x ↦ (M x).transpose) (fun j k ↦ hM k j) (complexVecGradL v)),
    vecDotL_apply_ae hcol (complexH1VecToL2L v),
    matDoubleContractL_apply_ae (M := fun x ↦ (M x).transpose) (fun j k ↦ hM k j)
      (complexVecGradL v),
    coeFn_finset_sum_lp2 Finset.univ (fun j ↦ mulComplexL2L (hcol j) (complexH1ToL2L (v j)) +
      vecDotL (fun k ↦ hM k j) (complexGradL (v j))),
    eventually_all.mpr fun j ↦ Lp.coeFn_add (mulComplexL2L (hcol j) (complexH1ToL2L (v j)))
      (vecDotL (fun k ↦ hM k j) (complexGradL (v j))),
    eventually_all.mpr fun j ↦ mulComplexL2L_apply_ae (hcol j) (complexH1ToL2L (v j)),
    eventually_all.mpr fun j ↦ vecDotL_apply_ae (fun k ↦ hM k j) (complexGradL (v j))]
    with x ha hv hm hs hja hjm hjv
  rw [ha, Pi.add_apply, hv, hm, hs, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hja j, Pi.add_apply, hjm j, hjv j, complexH1VecToL2L_apply]; congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by simp [complexVecGradL_apply, complexGradL_apply]
include hdivT in
/-- Dual weak integration by parts on `H¹₀`: `⟨p, (∇ · Mᵀ) · w + Mᵀ : ∇w⟩ = -⟨Mᴴ ∇p, w⟩`. -/
theorem sesqInner_weakColDiv_h10 (p : ComplexH10 Ω) (w : ComplexH10Vec d Ω) :
    sesqInner (complexH10ToL2L p) (vecDotL hcol (complexH10VecToL2L w) +
        matDoubleContractL (M := fun x ↦ (M x).transpose) (fun j k ↦ hM k j)
          (complexVecGradL (complexH10VecInclL w))) =
      -sesqInner (matVecMulCouplingL (M := fun x ↦ (M x).conjTranspose)
          (fun j k ↦ memLp_star_top (hM k j)) (complexGradL (complexH10InclL p)))
        (complexH10VecToL2L w) := by
  have hj (j : Fin d) :
      sesqInner (mulComplexL2L (hcol j) (complexH1ToL2L (complexH10VecInclL w j)) +
          vecDotL (fun k ↦ hM k j) (complexGradL (complexH10VecInclL w j))) (complexH10ToL2L p) =
        -sesqInner (complexH10VecToL2L w j) (matVecMulCouplingL (M := fun x ↦ (M x).conjTranspose)
          (fun j k ↦ memLp_star_top (hM k j)) (complexGradL (complexH10InclL p)) j) := by
    have hL := congrArg (fun u ↦ sesqInner (mulComplexL2L (hcol j) (complexH1ToL2L u) +
      vecDotL (fun k ↦ hM k j) (complexGradL u)) (complexH10ToL2L p)) (complexH10VecInclL_apply w j)
    have hR := congrArg (fun q ↦ -sesqInner q
      (vecDotL (fun k ↦ memLp_star_top (hM k j)) (complexGradL (complexH10InclL p))))
      ((complexH10ToL2L_apply (w j)).symm.trans (complexH10VecToL2L_apply w j).symm)
    exact hL.trans ((sesqInner_weakVecDiv_h1_h10 (fun k ↦ hM k j) (hcol j)
      (hasWeakRowDivOn_iff.mp hdivT j) (complexH10InclL (w j)) p).trans hR)
  have hmain : sesqInner (vecDotL hcol (complexH10VecToL2L w) +
        matDoubleContractL (M := fun x ↦ (M x).transpose) (fun j k ↦ hM k j)
          (complexVecGradL (complexH10VecInclL w))) (complexH10ToL2L p) =
      -sesqInner (complexH10VecToL2L w) (matVecMulCouplingL (M := fun x ↦ (M x).conjTranspose)
        (fun j k ↦ memLp_star_top (hM k j)) (complexGradL (complexH10InclL p))) := by
    rw [← complexH1VecToL2L_incl w, vecColDiv_eq_sum hM hcol (complexH10VecInclL w),
      complexH1VecToL2L_incl w, sesqInner_sum_left, sesqInner_piLp, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ hj j
  simpa only [conj_sesqInner, star_neg] using congrArg star hmain
include hdivT in
/-- Distributional product rule on `ComplexH1Vec d Ω` for `(∇ · Mᵀ) · v + Mᵀ : ∇v`. -/
theorem integral_weakColDiv_mul_vec_eq_neg (v : ComplexH1Vec d Ω) (ψ : 𝓓(Ω, ℝ)) :
    ∫ x in (Ω : Set (Euclid d)), (vecDotL hcol (complexH1VecToL2L v) +
        matDoubleContractL (M := fun x ↦ (M x).transpose) (fun j k ↦ hM k j)
          (complexVecGradL v)) x * (ψ x : ℂ) =
      -∫ x in (Ω : Set (Euclid d)), (∑ k : Fin d, ∑ j : Fin d, M x k j * complexH1VecToL2L v j x *
        (fderiv ℝ (ψ : Euclid d → ℝ) x (EuclideanSpace.single k 1) : ℂ)) := by
  let μ := volume.restrict (Ω : Set (Euclid d))
  let F : Fin d → ComplexL2 Ω := fun j ↦
    mulComplexL2L (hcol j) (complexH1ToL2L (v j)) + vecDotL (fun k ↦ hM k j) (complexGradL (v j))
  have hintL : ∀ j ∈ (Finset.univ : Finset (Fin d)), Integrable (fun x ↦ F j x * (ψ x : ℂ)) μ :=
    fun j _ ↦ (memLp_one_iff_integrable.mp
      ((Lp.memLp (F j)).mul (Lp.memLp (complexH10ToL2L (ofRealTestFunctionH10 ψ))))).congr (by
        filter_upwards [complexH10ToL2L_ofRealTestFunctionH10_ae ψ] with x hψ
        rw [Pi.mul_apply, hψ])
  have hintR : ∀ j ∈ (Finset.univ : Finset (Fin d)), Integrable
      (fun x ↦ ∑ k : Fin d, M x k j * complexH1ToL2L (v j) x *
        (fderiv ℝ (ψ : Euclid d → ℝ) x (EuclideanSpace.single k 1) : ℂ)) μ := fun j _ ↦
    integrable_finsetSum Finset.univ fun k _ ↦
      (integrableOn_linf_mul_l2 (hM k j) (complexH1ToL2L (v j))
        (complexGradL (ComplexW12.ofTestFunction volume Ω ψ) k)).congr_fun_ae (by
          filter_upwards [complexPartialDerivL_ofTestFunction_ae k ψ] with x hk
          rw [complexGradL_apply, hk])
  rw [vecColDiv_eq_sum hM hcol v]; change ∫ x, (∑ j, F j) x * (ψ x : ℂ) ∂μ = -∫ x, _ ∂μ
  have hL : (∫ x, (∑ j, F j) x * (ψ x : ℂ) ∂μ) = ∑ j : Fin d, ∫ x, F j x * (ψ x : ℂ) ∂μ := by
    rw [← integral_finsetSum Finset.univ hintL]; refine integral_congr_ae ?_
    filter_upwards [coeFn_finset_sum_lp2 Finset.univ F] with x hx; rw [hx, Finset.sum_mul]
  have hR : (∫ x, (∑ k : Fin d, ∑ j : Fin d, M x k j * complexH1VecToL2L v j x *
      (fderiv ℝ (ψ : Euclid d → ℝ) x (EuclideanSpace.single k 1) : ℂ)) ∂μ) =
      ∑ j : Fin d, ∫ x, (∑ k : Fin d, M x k j * complexH1ToL2L (v j) x *
        (fderiv ℝ (ψ : Euclid d → ℝ) x (EuclideanSpace.single k 1) : ℂ)) ∂μ := by
    rw [← integral_finsetSum Finset.univ hintR]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_); dsimp only
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
      rw [complexH1VecToL2L_apply]
  rw [hL, hR, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦
    integral_weakVecDiv_h1_eq_neg (fun k ↦ hM k j) (hcol j) (hasWeakRowDivOn_iff.mp hdivT j) (v j) ψ
end ColDivThms
end WeakRowDivIBP

end Papers.arxiv_2609_07388
end
