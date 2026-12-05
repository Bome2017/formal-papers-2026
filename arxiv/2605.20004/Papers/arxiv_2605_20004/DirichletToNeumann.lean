module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cătălin I. Cârstea, "A note on several
   inverse problems with generally random coefficients", arXiv:2605.20004,
   https://arxiv.org/abs/2605.20004. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticBoundarySystems.DirichletNeumann
public import Papers.arxiv_2605_20004.BoundaryAndExpectation
public import TauCeti.Analysis.PDE.DirichletProblem

import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

/-!
# Schrödinger and Conductivity Dirichlet-to-Neumann Maps, Alessandrini Identities, and Covariance

Harmonic lifts, Dirichlet-to-Neumann maps $\Lambda_q$ and $\Lambda_\gamma$, variational energy
minimization, Alessandrini's integral identities, quantitative $L^\infty(\Omega)$ stability bounds,
and real and complex random Dirichlet-to-Neumann covariance forms in Lean with standard axioms for
Cătălin I. Cârstea, *"A note on several inverse problems with generally random coefficients"*
(`arXiv:2605.20004`).

## Main declarations

* **Schrödinger energy, harmonic lift, and DN map**: `schrodingerEnergyFormL`,
  `schrodingerEnergyFormL_apply`, `schrodingerEnergyFormL_symm`, `exists_schrodingerCoerciveConst`,
  `isCoercive_schrodingerZeroTraceForm`, `schrodingerHarmonicLift`,
  `boundaryTraceL_schrodingerHarmonicLift`, `schrodingerHarmonicLift_weak_eq_zero`,
  `eq_schrodingerHarmonicLift_of_weak_eq_zero`, `norm_schrodingerHarmonicLift_le`,
  `schrodingerEnergyFormL_self_sub_harmonicLift_eq`, `schrodingerDN`,
  `schrodingerDN_apply_of_boundaryTraceL_eq`, `schrodingerDN_apply_eq_energy`, `schrodingerDN_symm`,
  `schrodingerDN_self_nonneg`, `schrodingerDN_self_le_of_boundaryTraceL_eq`,
  `schrodingerDN_sub_apply`, `abs_schrodingerDN_sub_apply_le`.
* **Conductivity energy, harmonic lift, and DN map**: `conductivityEnergyFormL`,
  `conductivityEnergyFormL_apply`, `conductivityEnergyFormL_symm`,
  `isCoercive_conductivityZeroTraceForm`, `conductivityHarmonicLift`,
  `boundaryTraceL_conductivityHarmonicLift`, `conductivityHarmonicLift_weak_eq_zero`,
  `eq_conductivityHarmonicLift_of_weak_eq_zero`, `norm_conductivityHarmonicLift_le`,
  `conductivityDN`, `conductivityDN_apply_of_boundaryTraceL_eq`, `conductivityDN_apply_eq_energy`,
  `conductivityDN_symm`, `conductivityDN_self_nonneg`, `conductivityDN_posSMul`,
  `conductivityDN_sub_apply`, `abs_conductivityDN_sub_apply_le`.
* **Random DN covariance forms**: `dnCovarianceReal`, `dnCovarianceComplex`,
  `dnCovarianceComplex_ofReal`, `dnCovarianceReal_symm`, `dnCovarianceComplex_conj_symm`,
  `dnCovarianceReal_self_nonneg`, `dnCovarianceComplex_self_re_nonneg`.

## Source correspondence

* `\label{sec:Schrodinger-setup}`: `schrodingerEnergyFormL`, `schrodingerHarmonicLift`,
  `schrodingerEnergyFormL_self_sub_harmonicLift_eq`, `schrodingerDN`,
  `schrodingerDN_apply_of_boundaryTraceL_eq`, `schrodingerDN_apply_eq_energy`, `schrodingerDN_symm`,
  `schrodingerDN_self_nonneg`, `schrodingerDN_self_le_of_boundaryTraceL_eq`.
* `\label{eq:Alessandrini-q}`: `schrodingerDN_sub_apply`, `abs_schrodingerDN_sub_apply_le`.
* `\label{eq:DN-covariance-definition}`: `dnCovarianceReal`, `dnCovarianceComplex`,
  `dnCovarianceComplex_ofReal`, `dnCovarianceReal_symm`, `dnCovarianceComplex_conj_symm`,
  `dnCovarianceReal_self_nonneg`, `dnCovarianceComplex_self_re_nonneg`.
* `\label{app:conductivity-DN-counterexamples}`: `conductivityEnergyFormL`,
  `conductivityHarmonicLift`, `conductivityDN`, `conductivityDN_apply_of_boundaryTraceL_eq`,
  `conductivityDN_apply_eq_energy`, `conductivityDN_symm`, `conductivityDN_self_nonneg`,
  `conductivityDN_posSMul`.
* `\label{eq:Alessandrini-gamma}`: `conductivityDN_sub_apply`, `abs_conductivityDN_sub_apply_le`.

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2605_20004

open Bornology ContinuousLinearMap Filter MeasureTheory Metric Set TopologicalSpace
open TauCeti TauCeti.PDE
open scoped Distributions ENNReal InnerProductSpace Matrix NNReal

local notation:max "DomField " n:max => EuclideanSpace ℝ (Fin n) → ℝ
local notation:max "IsBoundedDom " Ω:max => IsBounded (SetLike.coe Ω)
local notation:max "MemLpTopOn " Ω:max f:max => MemLp f ⊤ (volume.restrict ↑Ω)
local notation:max "AeGeOn " Ω:max c:max f:max => ∀ᵐ x ∂volume.restrict ↑Ω, c ≤ f x
local notation:max "AeNonnegOn " Ω:max f:max => ∀ᵐ x ∂volume.restrict ↑Ω, 0 ≤ f x
local notation:max "LinftyNormOn " Ω:max f:max => ENNReal.toReal (eLpNorm f ⊤ (volume.restrict ↑Ω))

private lemma ae_norm_le_of_memLp_top {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {f : α → E} (hf : MemLp f ⊤ μ) : ∀ᵐ x ∂μ, ‖f x‖ ≤ (eLpNorm f ⊤ μ).toReal := by
  have hlt : eLpNormEssSup f μ < ⊤ := by rwa [← eLpNorm_exponent_top hf.aestronglyMeasurable]
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with x hx
  have h1 := ENNReal.toReal_mono hlt.ne hx
  rwa [toReal_eNorm, ← eLpNorm_exponent_top hf.aestronglyMeasurable] at h1
private lemma smul_one_quad_le {n : ℕ} {r M : ℝ} (hr : ‖r‖ ≤ M)
    (eta xi : EuclideanSpace ℝ (Fin n)) :
    |dotProduct eta (Matrix.mulVec (r • (1 : Matrix (Fin n) (Fin n) ℝ)) xi)| ≤
      M * ‖eta‖ * ‖xi‖ := by
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, abs_mul]
  have hcs : |dotProduct eta xi| ≤ ‖eta‖ * ‖xi‖ := by
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using
      abs_real_inner_le_norm eta xi
  exact (mul_le_mul (by rwa [Real.norm_eq_abs] at hr) hcs (abs_nonneg _)
    ((norm_nonneg r).trans hr)).trans_eq (by ring)
private lemma memLp_isotropic_energyIntegrand {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {γ q : DomField n} (hγ : MemLpTopOn Ω γ) (hq : MemLpTopOn Ω q) :
    MemLp (fun x ↦ energyIntegrand (γ x • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 (q x)) ⊤
      (volume.restrict ↑Ω) := by
  let : NormedAddCommGroup
      ((ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) := inferInstance
  refine memLp_top_of_bound
    (aestronglyMeasurable_energyIntegrand (hγ.aestronglyMeasurable.smul_const _)
      aestronglyMeasurable_const hq.aestronglyMeasurable)
    (LinftyNormOn Ω γ + 0 + LinftyNormOn Ω q) ?_
  filter_upwards [ae_norm_le_of_memLp_top hγ, ae_norm_le_of_memLp_top hq] with _ hγx hqx
  exact opNorm_energyIntegrand_le_of_bounds ENNReal.toReal_nonneg (smul_one_quad_le hγx)
    (by simp) hqx
private lemma integrable_grad_dot_self {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (u : W1p volume Ω 2) :
    Integrable (fun x ↦ W1p.gradient u x ⬝ᵥ W1p.gradient u x) (volume.restrict ↑Ω) := by
  refine ((Lp.memLp (W1p.gradient u)).norm.integrable_sq).congr (Eventually.of_forall fun x ↦ ?_)
  have hi := (real_inner_self_eq_norm_sq (W1p.gradient u x)).symm
  rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hi
private lemma laplacian_coercive_w1p0 {n : ℕ} [NeZero n] {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {R : ℝ} (hball : (↑Ω : Set (EuclideanSpace ℝ (Fin n))) ⊆ Metric.ball 0 R)
    (w : W1p0 volume Ω 2) : (1 / ((2 * R) ^ 2 + 1)) * ‖w‖ ^ 2 ≤
      ∫ x in Ω, W1p.gradient (w : W1p volume Ω 2) x ⬝ᵥ W1p.gradient (w : W1p volume Ω 2) x := by
  let u : W1p volume Ω 2 := (w : W1p volume Ω 2)
  have hpoin : ‖W1p.value u‖ ≤ 2 * R * ‖W1p.gradient u‖ := by
    cases n with
    | zero => exact False.elim (‹NeZero 0›.out rfl)
    | succ d => exact W1p.norm_value_le_mul_norm_gradient_of_subset_ball hball w.2
  have hsq : ‖W1p.value u‖ ^ 2 ≤ (2 * R) ^ 2 * ‖W1p.gradient u‖ ^ 2 := by
    nlinarith [mul_self_le_mul_self (norm_nonneg (W1p.value u)) hpoin]
  have hnorm : ‖w‖ ^ 2 = ‖W1p.value u‖ ^ 2 + ‖W1p.gradient u‖ ^ 2 :=
    W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u
  have hden : 0 < (2 * R) ^ 2 + 1 := by positivity
  have hgrad_le : (1 / ((2 * R) ^ 2 + 1)) * ‖w‖ ^ 2 ≤ ‖W1p.gradient u‖ ^ 2 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hden, hnorm]; linarith
  refine hgrad_le.trans_eq ((W1p.integral_norm_gradient_sq_eq_norm_gradient_sq u).symm.trans ?_)
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  have hi := (real_inner_self_eq_norm_sq (W1p.gradient u x)).symm
  rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hi
private lemma isCoercive_zeroTraceForm_of_w1p0 {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {B : W1p volume Ω 2 →L[ℝ] W1p volume Ω 2 →L[ℝ] ℝ} {c : ℝ} (hc : 0 < c)
    (hcoer : ∀ w : W1p0 volume Ω 2, c * ‖w‖ ^ 2 ≤ B (w : W1p volume Ω 2) (w : W1p volume Ω 2)) :
    IsCoercive (zeroTraceForm B (boundaryTraceL Ω)) := by
  refine ⟨c, hc, fun u₀ ↦ ?_⟩
  have h := hcoer ⟨u₀.1, (boundaryTraceL_eq_zero_iff u₀.1).mp u₀.2⟩
  change c * ‖u₀‖ ^ 2 ≤ B u₀.1 u₀.1 at h; simpa only [zeroTraceForm_apply, sq, mul_assoc] using h
private lemma norm_harmonicLift_le_of_w1p0 {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {B : W1p volume Ω 2 →L[ℝ] W1p volume Ω 2 →L[ℝ] ℝ}
    (ha₀ : IsCoercive (zeroTraceForm B (boundaryTraceL Ω))) {M c : ℝ} (hB : ‖B‖ ≤ M) (hc : 0 < c)
    (hcoer : ∀ w : W1p0 volume Ω 2, c * ‖w‖ ^ 2 ≤ B (w : W1p volume Ω 2) (w : W1p volume Ω 2))
    (f : BoundaryTraceSpace Ω) :
    ‖ha₀.harmonicLift (boundaryTraceL_surjective Ω) f‖ ≤ (1 + M / c) * ‖f‖ := by
  have hker : ∀ z ∈ (boundaryTraceL Ω).ker, c * ‖z‖ ^ 2 ≤ B z z := fun z hz ↦
    hcoer ⟨z, (boundaryTraceL_eq_zero_iff z).mp hz⟩
  let K := 1 + ‖B‖ / c
  have hK : 0 < K := by positivity
  have hop : ‖ha₀.harmonicLift (boundaryTraceL_surjective Ω)‖ ≤ K :=
    opNorm_le_bound _ hK.le fun g ↦ le_of_forall_pos_le_add fun ε hε ↦ by
      obtain ⟨w, hwg, hw_norm⟩ := Submodule.Quotient.norm_mk_lt
        (M := W1p volume Ω 2) (S := (w1p0Submodule volume Ω 2).toSubmodule) g (div_pos hε hK)
      exact (ha₀.norm_harmonicLift_le (boundaryTraceL_surjective Ω) hc hker
        ((boundaryTraceL_apply w).trans hwg)).trans
        ((mul_le_mul_of_nonneg_left hw_norm.le hK.le).trans_eq (by field_simp))
  exact ((ha₀.harmonicLift (boundaryTraceL_surjective Ω)).le_opNorm f).trans
    ((mul_le_mul_of_nonneg_right hop (norm_nonneg f)).trans (by dsimp only [K]; gcongr))
private lemma dn_sub_apply_eq_energy_sub {E T : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
    {a₁ a₂ : E →L[ℝ] E →L[ℝ] ℝ} {γ : E →L[ℝ] T} (hγ : Function.Surjective γ)
    (ha₁ : IsCoercive (zeroTraceForm a₁ γ)) (ha₂ : IsCoercive (zeroTraceForm a₂ γ))
    (hsym₂ : ∀ u v : E, a₂ u v = a₂ v u) (f g : T) :
    (ha₁.dirichletToNeumann hγ - ha₂.dirichletToNeumann hγ) f g =
      a₁ (ha₁.harmonicLift hγ f) (ha₂.harmonicLift hγ g) -
        a₂ (ha₁.harmonicLift hγ f) (ha₂.harmonicLift hγ g) := by
  change ha₁.dirichletToNeumann hγ f g - ha₂.dirichletToNeumann hγ f g = _
  rw [ha₁.dirichletToNeumann_eq_of_trace_eq hγ f (ha₂.trace_harmonicLift hγ g),
    ha₂.dirichletToNeumann_symm hγ hsym₂ f g,
    ha₂.dirichletToNeumann_eq_of_trace_eq hγ g (ha₁.trace_harmonicLift hγ f), hsym₂]
private lemma dn_eq_smul_of_energy_smul {E T : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
    {a b : E →L[ℝ] E →L[ℝ] ℝ} {γ : E →L[ℝ] T} (hγ : Function.Surjective γ) {α : ℝ}
    (ha : IsCoercive (zeroTraceForm a γ)) (hb : IsCoercive (zeroTraceForm b γ))
    (hab : ∀ u v : E, b u v = α * a u v) :
    hb.dirichletToNeumann hγ = α • ha.dirichletToNeumann hγ := by
  have hlift : ∀ f : T, hb.harmonicLift hγ f = ha.harmonicLift hγ f := fun f ↦ by
    symm
    refine (hb.eq_harmonicLift_iff hγ).mpr ⟨ha.trace_harmonicLift hγ f,
      mem_harmonicSubspace_iff.mpr fun v₀ hv₀ ↦ ?_⟩
    rw [hab, ha.apply_harmonicLift_zeroTrace hγ f ⟨v₀, hv₀⟩, mul_zero]
  refine ContinuousLinearMap.ext fun f ↦ ContinuousLinearMap.ext fun g ↦ ?_
  change hb.dirichletToNeumann hγ f g = α * ha.dirichletToNeumann hγ f g
  rw [hb.dirichletToNeumann_eq_of_trace_eq hγ f (hb.trace_harmonicLift hγ g),
    ha.dirichletToNeumann_eq_of_trace_eq hγ f (ha.trace_harmonicLift hγ g), hlift f, hlift g, hab]

/-! ### 1. Schrödinger Energy Form, Harmonic Lift, DN Map, and Alessandrini's Identity -/

section SchrodingerEnergy
variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
private lemma memLp_schrodingerIntegrand {q : DomField n} (hq : MemLpTopOn Ω q) :
    MemLp (fun x ↦ energyIntegrand ((1 : Matrix (Fin n) (Fin n) ℝ)) 0 (q x)) ⊤
      (volume.restrict ↑Ω) := by
  simpa only [one_smul] using memLp_isotropic_energyIntegrand (memLp_top_const (1 : ℝ)) hq
/-- Bundled continuous bilinear Schrödinger energy form
$\mathcal{E}_q(u, v) = \int_\Omega (\nabla u \cdot \nabla v + q u v)\,dx$ on $W^{1,2}(\Omega)$. -/
def schrodingerEnergyFormL {q : DomField n} (hq : MemLpTopOn Ω q) :
    W1p volume Ω 2 →L[ℝ] W1p volume Ω 2 →L[ℝ] ℝ := energyFormH1L (memLp_schrodingerIntegrand hq)
@[simp, grind =]
theorem schrodingerEnergyFormL_apply {q : DomField n} (hq : MemLpTopOn Ω q)
    (u v : W1p volume Ω 2) : schrodingerEnergyFormL hq u v =
      ∫ x in Ω, (W1p.gradient v x ⬝ᵥ W1p.gradient u x + q x * W1p.value u x * W1p.value v x) := by
  rw [schrodingerEnergyFormL, energyFormH1L_apply, energyFormH1_def]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
    simp only [energyIntegrand_apply, matrixBilinearForm_apply, Matrix.one_mulVec, driftForm_apply,
      inner_zero_left, zero_mul, add_zero, massForm_apply, jetField_apply])
/-- Symmetry $\mathcal{E}_q(u, v) = \mathcal{E}_q(v, u)$ of `schrodingerEnergyFormL`. -/
theorem schrodingerEnergyFormL_symm {q : DomField n} (hq : MemLpTopOn Ω q)
    (u v : W1p volume Ω 2) : schrodingerEnergyFormL hq u v = schrodingerEnergyFormL hq v u := by
  rw [schrodingerEnergyFormL_apply, schrodingerEnergyFormL_apply]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; rw [dotProduct_comm]; ring)
private lemma norm_schrodingerEnergyFormL_le {q : DomField n} (hq : MemLpTopOn Ω q) :
    ‖schrodingerEnergyFormL hq‖ ≤ 1 + LinftyNormOn Ω q := by
  have ha : ∀ᵐ _ ∂volume.restrict (↑Ω : Set (EuclideanSpace ℝ (Fin n))),
      ∀ eta xi : EuclideanSpace ℝ (Fin n),
        |dotProduct eta (Matrix.mulVec (1 : Matrix (Fin n) (Fin n) ℝ) xi)| ≤
          1 * ‖eta‖ * ‖xi‖ := Eventually.of_forall fun _ eta xi ↦ by
    simpa only [one_smul] using smul_one_quad_le (r := (1 : ℝ)) (M := 1) (by norm_num) eta xi
  simpa only [schrodingerEnergyFormL, add_zero] using
    norm_energyFormH1L_le_of_bounds (memLp_schrodingerIntegrand hq) zero_le_one ha
      le_rfl ENNReal.toReal_nonneg (Eventually.of_forall fun _ ↦ by simp)
      (ae_norm_le_of_memLp_top hq)
private lemma integrable_schrodingerIntegrand {q : DomField n} (hq : MemLpTopOn Ω q)
    (u v : W1p volume Ω 2) : Integrable (fun x ↦ W1p.gradient v x ⬝ᵥ W1p.gradient u x +
      q x * W1p.value u x * W1p.value v x) (volume.restrict ↑Ω) :=
  (integrable_energyIntegrand_jetField (memLp_schrodingerIntegrand hq) u v).congr
    (Eventually.of_forall fun _ ↦ by
      simp only [energyIntegrand_apply, matrixBilinearForm_apply, Matrix.one_mulVec,
        driftForm_apply, inner_zero_left, zero_mul, add_zero, massForm_apply, jetField_apply])
private lemma schrodingerEnergyFormL_sub_eq {q₁ q₂ : DomField n} (hq₁ : MemLpTopOn Ω q₁)
    (hq₂ : MemLpTopOn Ω q₂) (u v : W1p volume Ω 2) :
    schrodingerEnergyFormL hq₁ u v - schrodingerEnergyFormL hq₂ u v =
      ∫ x in Ω, (q₁ x - q₂ x) * W1p.value u x * W1p.value v x := by
  rw [schrodingerEnergyFormL_apply, schrodingerEnergyFormL_apply,
    ← integral_sub (integrable_schrodingerIntegrand hq₁ u v)
      (integrable_schrodingerIntegrand hq₂ u v)]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; ring)
private lemma abs_integral_sub_mul_value_le {q₁ q₂ : DomField n} (hq₁ : MemLpTopOn Ω q₁)
    (hq₂ : MemLpTopOn Ω q₂) (u₁ u₂ : W1p volume Ω 2) :
    |∫ x in Ω, (q₁ x - q₂ x) * W1p.value u₁ x * W1p.value u₂ x| ≤
      LinftyNormOn Ω (q₁ - q₂) * ‖u₁‖ * ‖u₂‖ := by
  have heq : (∫ x in Ω, (q₁ x - q₂ x) * W1p.value u₁ x * W1p.value u₂ x) =
      ⟪mulL2 (hq₁.sub hq₂) (W1p.value u₁), W1p.value u₂⟫_ℝ :=
    (inner_mulL2_eq_integral (hq₁.sub hq₂) (W1p.value u₁) (W1p.value u₂)).symm
  rw [heq]
  have h1 := (abs_real_inner_le_norm (mulL2 (hq₁.sub hq₂) (W1p.value u₁)) (W1p.value u₂)).trans
    (mul_le_mul_of_nonneg_right
      (((mulL2 (hq₁.sub hq₂)).le_opNorm (W1p.value u₁)).trans
        (mul_le_mul_of_nonneg_right (norm_mulL2_le (hq₁.sub hq₂)) (norm_nonneg _)))
      (norm_nonneg _))
  have hM : 0 ≤ LinftyNormOn Ω (q₁ - q₂) := ENNReal.toReal_nonneg
  exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left (W1p.norm_value_le u₁) hM)
    (W1p.norm_value_le u₂) (norm_nonneg _) (mul_nonneg hM (norm_nonneg u₁)))
end SchrodingerEnergy

section SchrodingerDN
variable {n : ℕ} [NeZero n] {Ω : Opens (EuclideanSpace ℝ (Fin n))}
/-- Uniform coercivity constant $c_\Omega > 0$ on $W_0^{1,2}(\Omega)$ independent of $q \ge 0$. -/
theorem exists_schrodingerCoerciveConst (hΩ : IsBoundedDom Ω) :
    ∃ c > 0, ∀ {q : DomField n} (hq : MemLpTopOn Ω q), AeNonnegOn Ω q → ∀ w : W1p0 volume Ω 2,
      c * ‖w‖ ^ 2 ≤ schrodingerEnergyFormL hq (w : W1p volume Ω 2) (w : W1p volume Ω 2) := by
  obtain ⟨R, -, hball⟩ := hΩ.subset_ball_lt 0 0
  refine ⟨1 / ((2 * R) ^ 2 + 1), by positivity, fun {q} hq hq_nn w ↦ ?_⟩
  refine (laplacian_coercive_w1p0 hball w).trans ?_
  rw [schrodingerEnergyFormL_apply]
  refine integral_mono_ae (integrable_grad_dot_self (w : W1p volume Ω 2))
    (integrable_schrodingerIntegrand hq (w : W1p volume Ω 2) (w : W1p volume Ω 2)) ?_
  exact hq_nn.mono fun _ hqx ↦
    le_add_of_nonneg_right (by rw [mul_assoc]; exact mul_nonneg hqx (mul_self_nonneg _))
/-- Coercivity of the restricted Schrödinger energy form on `(boundaryTraceL Ω).ker`. -/
theorem isCoercive_schrodingerZeroTraceForm (hΩ : IsBoundedDom Ω) {q : DomField n}
    (hq : MemLpTopOn Ω q) (hq_nn : AeNonnegOn Ω q) :
    IsCoercive (zeroTraceForm (schrodingerEnergyFormL hq) (boundaryTraceL Ω)) := by
  obtain ⟨c, hc, hcoer⟩ := exists_schrodingerCoerciveConst hΩ
  exact isCoercive_zeroTraceForm_of_w1p0 hc (hcoer hq hq_nn)
/-- The unique $q$-Schrödinger harmonic lift $u_{q, f} \in W^{1,2}(\Omega)$ of $f$. -/
def schrodingerHarmonicLift (hΩ : IsBoundedDom Ω) {q : DomField n} (hq : MemLpTopOn Ω q)
    (hq_nn : AeNonnegOn Ω q) : BoundaryTraceSpace Ω →L[ℝ] W1p volume Ω 2 :=
  (isCoercive_schrodingerZeroTraceForm hΩ hq hq_nn).harmonicLift (boundaryTraceL_surjective Ω)
@[simp, grind =]
theorem boundaryTraceL_schrodingerHarmonicLift (hΩ : IsBoundedDom Ω) {q : DomField n}
    (hq : MemLpTopOn Ω q) (hq_nn : AeNonnegOn Ω q) (f : BoundaryTraceSpace Ω) :
    boundaryTraceL Ω (schrodingerHarmonicLift hΩ hq hq_nn f) = f :=
  (isCoercive_schrodingerZeroTraceForm hΩ hq hq_nn).trace_harmonicLift
    (boundaryTraceL_surjective Ω) f
/-- Weak PDE orthogonality $\mathcal{E}_q(u_{q, f}, v) = 0$ for all $v \in W_0^{1,2}(\Omega)$. -/
theorem schrodingerHarmonicLift_weak_eq_zero (hΩ : IsBoundedDom Ω) {q : DomField n}
    (hq : MemLpTopOn Ω q) (hq_nn : AeNonnegOn Ω q) (f : BoundaryTraceSpace Ω)
    (v : W1p0 volume Ω 2) :
    schrodingerEnergyFormL hq (schrodingerHarmonicLift hΩ hq hq_nn f) (v : W1p volume Ω 2) = 0 :=
  (isCoercive_schrodingerZeroTraceForm hΩ hq hq_nn).apply_harmonicLift_zeroTrace
    (boundaryTraceL_surjective Ω) f ⟨(v : W1p volume Ω 2), (boundaryTraceL_eq_zero_iff _).mpr v.2⟩
/-- Uniqueness characterization of `schrodingerHarmonicLift` by boundary trace and weak PDE. -/
theorem eq_schrodingerHarmonicLift_of_weak_eq_zero (hΩ : IsBoundedDom Ω) {q : DomField n}
    (hq : MemLpTopOn Ω q) (hq_nn : AeNonnegOn Ω q) {f : BoundaryTraceSpace Ω} {u : W1p volume Ω 2}
    (htr : boundaryTraceL Ω u = f)
    (hweak : ∀ v : W1p0 volume Ω 2, schrodingerEnergyFormL hq u (v : W1p volume Ω 2) = 0) :
    u = schrodingerHarmonicLift hΩ hq hq_nn f :=
  ((isCoercive_schrodingerZeroTraceForm hΩ hq hq_nn).eq_harmonicLift_iff
    (boundaryTraceL_surjective Ω)).mpr ⟨htr, mem_harmonicSubspace_iff.mpr fun v₀ hv₀ ↦
      hweak ⟨v₀, (boundaryTraceL_eq_zero_iff v₀).mp hv₀⟩⟩
/-- Uniform operator norm bound on `schrodingerHarmonicLift` via a domain constant $c_\Omega > 0$.
-/
theorem norm_schrodingerHarmonicLift_le (hΩ : IsBoundedDom Ω) :
    ∃ c > 0, ∀ {q : DomField n} (hq : MemLpTopOn Ω q) (hq_nn : AeNonnegOn Ω q)
      (f : BoundaryTraceSpace Ω),
      ‖schrodingerHarmonicLift hΩ hq hq_nn f‖ ≤ (1 + (1 + LinftyNormOn Ω q) / c) * ‖f‖ := by
  obtain ⟨c, hc, hcoer⟩ := exists_schrodingerCoerciveConst hΩ
  exact ⟨c, hc, fun hq hq_nn f ↦ norm_harmonicLift_le_of_w1p0
    (isCoercive_schrodingerZeroTraceForm hΩ hq hq_nn) (norm_schrodingerEnergyFormL_le hq) hc
    (hcoer hq hq_nn) f⟩
/-- **Variational energy defect identity**: $\mathcal{E}_q(w, w) - \mathcal{E}_q(u_{q, f}, u_{q, f})
= \mathcal{E}_q(w - u_{q, f}, w - u_{q, f})$ whenever $w|_{\partial\Omega} = f$. -/
theorem schrodingerEnergyFormL_self_sub_harmonicLift_eq (hΩ : IsBoundedDom Ω) {q : DomField n}
    (hq : MemLpTopOn Ω q) (hq_nn : AeNonnegOn Ω q) {f : BoundaryTraceSpace Ω} {w : W1p volume Ω 2}
    (hw : boundaryTraceL Ω w = f) : schrodingerEnergyFormL hq w w -
        schrodingerEnergyFormL hq (schrodingerHarmonicLift hΩ hq hq_nn f)
          (schrodingerHarmonicLift hΩ hq hq_nn f) =
      schrodingerEnergyFormL hq (w - schrodingerHarmonicLift hΩ hq hq_nn f)
        (w - schrodingerHarmonicLift hΩ hq hq_nn f) := by
  have hmem : w - schrodingerHarmonicLift hΩ hq hq_nn f ∈ W1p0 volume Ω 2 := by
    rw [ClosedSubmodule.mem_toSubmodule_iff, ← boundaryTraceL_eq_iff, hw,
      boundaryTraceL_schrodingerHarmonicLift]
  have huz := schrodingerHarmonicLift_weak_eq_zero hΩ hq hq_nn f ⟨_, hmem⟩
  have hzu := (schrodingerEnergyFormL_symm hq _ _).trans huz
  conv_lhs => rw [(add_sub_cancel (schrodingerHarmonicLift hΩ hq hq_nn f) w).symm]
  simp only [map_add, add_apply, huz, hzu]; ring
/-- **Schrödinger Dirichlet-to-Neumann map**
$\Lambda_q : H^{1/2}(\partial\Omega) \to H^{-1/2}(\partial\Omega)$. -/
def schrodingerDN (hΩ : IsBoundedDom Ω) {q : DomField n} (hq : MemLpTopOn Ω q)
    (hq_nn : AeNonnegOn Ω q) : BoundaryTraceSpace Ω →L[ℝ] StrongDual ℝ (BoundaryTraceSpace Ω) :=
  (isCoercive_schrodingerZeroTraceForm hΩ hq hq_nn).dirichletToNeumann (boundaryTraceL_surjective Ω)
/-- Weak evaluation of `schrodingerDN` against any $W^{1,2}(\Omega)$ extension of $g$. -/
theorem schrodingerDN_apply_of_boundaryTraceL_eq (hΩ : IsBoundedDom Ω) {q : DomField n}
    (hq : MemLpTopOn Ω q) (hq_nn : AeNonnegOn Ω q) (f : BoundaryTraceSpace Ω)
    {g : BoundaryTraceSpace Ω} {vg : W1p volume Ω 2} (hvg : boundaryTraceL Ω vg = g) :
    schrodingerDN hΩ hq hq_nn f g =
      schrodingerEnergyFormL hq (schrodingerHarmonicLift hΩ hq hq_nn f) vg :=
  (isCoercive_schrodingerZeroTraceForm hΩ hq hq_nn).dirichletToNeumann_eq_of_trace_eq
    (boundaryTraceL_surjective Ω) f hvg
@[simp, grind =]
theorem schrodingerDN_apply_eq_energy (hΩ : IsBoundedDom Ω) {q : DomField n} (hq : MemLpTopOn Ω q)
    (hq_nn : AeNonnegOn Ω q) (f g : BoundaryTraceSpace Ω) : schrodingerDN hΩ hq hq_nn f g =
      schrodingerEnergyFormL hq (schrodingerHarmonicLift hΩ hq hq_nn f)
        (schrodingerHarmonicLift hΩ hq hq_nn g) :=
  schrodingerDN_apply_of_boundaryTraceL_eq hΩ hq hq_nn f
    (boundaryTraceL_schrodingerHarmonicLift hΩ hq hq_nn g)
/-- Symmetry $\langle \Lambda_q f, g \rangle = \langle \Lambda_q g, f \rangle$. -/
theorem schrodingerDN_symm (hΩ : IsBoundedDom Ω) {q : DomField n} (hq : MemLpTopOn Ω q)
    (hq_nn : AeNonnegOn Ω q) (f g : BoundaryTraceSpace Ω) :
    schrodingerDN hΩ hq hq_nn f g = schrodingerDN hΩ hq hq_nn g f :=
  (isCoercive_schrodingerZeroTraceForm hΩ hq hq_nn).dirichletToNeumann_symm
    (boundaryTraceL_surjective Ω) (schrodingerEnergyFormL_symm hq) f g
/-- Nonnegativity $\langle \Lambda_q f, f \rangle \ge 0$ for $\mathrm{a.e.}$ nonnegative $q$. -/
theorem schrodingerDN_self_nonneg (hΩ : IsBoundedDom Ω) {q : DomField n} (hq : MemLpTopOn Ω q)
    (hq_nn : AeNonnegOn Ω q) (f : BoundaryTraceSpace Ω) : 0 ≤ schrodingerDN hΩ hq hq_nn f f :=
  (isCoercive_schrodingerZeroTraceForm hΩ hq hq_nn).dirichletToNeumann_self_nonneg
    (boundaryTraceL_surjective Ω) (fun u ↦ by
      rw [schrodingerEnergyFormL_apply]; refine integral_nonneg_of_ae (hq_nn.mono fun x hqx ↦ ?_)
      have hi := real_inner_self_nonneg (x := W1p.gradient u x)
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hi
      exact add_nonneg hi (by rw [mul_assoc]; exact mul_nonneg hqx (mul_self_nonneg _))) f
/-- **Thomson--Dirichlet minimization inequality**: $\langle \Lambda_q f, f \rangle \le
\mathcal{E}_q(w, w)$ whenever $w|_{\partial\Omega} = f$. -/
theorem schrodingerDN_self_le_of_boundaryTraceL_eq (hΩ : IsBoundedDom Ω) {q : DomField n}
    (hq : MemLpTopOn Ω q) (hq_nn : AeNonnegOn Ω q) {f : BoundaryTraceSpace Ω} {w : W1p volume Ω 2}
    (hw : boundaryTraceL Ω w = f) : schrodingerDN hΩ hq hq_nn f f ≤ schrodingerEnergyFormL hq w w :=
  (isCoercive_schrodingerZeroTraceForm hΩ hq hq_nn).dirichletToNeumann_self_le_of_trace_eq
    (boundaryTraceL_surjective Ω) (schrodingerEnergyFormL_symm hq) hw
/-- **Alessandrini's identity for Schrödinger potentials**:
$\langle (\Lambda_{q_1} - \Lambda_{q_2}) f, g \rangle =
\int_\Omega (q_1 - q_2) u_{q_1, f} u_{q_2, g}\,dx$. -/
theorem schrodingerDN_sub_apply (hΩ : IsBoundedDom Ω) {q₁ q₂ : DomField n} (hq₁ : MemLpTopOn Ω q₁)
    (hq₁_nn : AeNonnegOn Ω q₁) (hq₂ : MemLpTopOn Ω q₂) (hq₂_nn : AeNonnegOn Ω q₂)
    (f g : BoundaryTraceSpace Ω) : (schrodingerDN hΩ hq₁ hq₁_nn - schrodingerDN hΩ hq₂ hq₂_nn) f g =
      ∫ x in Ω, (q₁ x - q₂ x) * W1p.value (schrodingerHarmonicLift hΩ hq₁ hq₁_nn f) x *
        W1p.value (schrodingerHarmonicLift hΩ hq₂ hq₂_nn g) x :=
  (dn_sub_apply_eq_energy_sub (boundaryTraceL_surjective Ω)
    (isCoercive_schrodingerZeroTraceForm hΩ hq₁ hq₁_nn)
    (isCoercive_schrodingerZeroTraceForm hΩ hq₂ hq₂_nn)
    (schrodingerEnergyFormL_symm hq₂) f g).trans (schrodingerEnergyFormL_sub_eq hq₁ hq₂ _ _)
/-- Quantitative $L^\infty(\Omega)$ stability bound from Alessandrini's identity for $\Lambda_q$. -/
theorem abs_schrodingerDN_sub_apply_le (hΩ : IsBoundedDom Ω) {q₁ q₂ : DomField n}
    (hq₁ : MemLpTopOn Ω q₁) (hq₁_nn : AeNonnegOn Ω q₁) (hq₂ : MemLpTopOn Ω q₂)
    (hq₂_nn : AeNonnegOn Ω q₂) (f g : BoundaryTraceSpace Ω) :
    |(schrodingerDN hΩ hq₁ hq₁_nn - schrodingerDN hΩ hq₂ hq₂_nn) f g| ≤ LinftyNormOn Ω (q₁ - q₂) *
        ‖schrodingerHarmonicLift hΩ hq₁ hq₁_nn f‖ * ‖schrodingerHarmonicLift hΩ hq₂ hq₂_nn g‖ := by
  rw [schrodingerDN_sub_apply]; exact abs_integral_sub_mul_value_le hq₁ hq₂ _ _
end SchrodingerDN

/-! ### 2. Conductivity Energy Form, Harmonic Lift, DN Map, and Alessandrini's Identity -/

section ConductivityEnergy
variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
private lemma memLp_conductivityIntegrand {γ : DomField n} (hγ : MemLpTopOn Ω γ) :
    MemLp (fun x ↦ energyIntegrand (γ x • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0) ⊤
      (volume.restrict ↑Ω) := memLp_isotropic_energyIntegrand hγ (memLp_top_const (0 : ℝ))
/-- Bundled continuous bilinear conductivity energy form
$\mathcal{E}_\gamma(u, v) = \int_\Omega \gamma \nabla u \cdot \nabla v\,dx$ on $W^{1,2}(\Omega)$. -/
def conductivityEnergyFormL {γ : DomField n} (hγ : MemLpTopOn Ω γ) :
    W1p volume Ω 2 →L[ℝ] W1p volume Ω 2 →L[ℝ] ℝ := energyFormH1L (memLp_conductivityIntegrand hγ)
@[simp, grind =]
theorem conductivityEnergyFormL_apply {γ : DomField n} (hγ : MemLpTopOn Ω γ)
    (u v : W1p volume Ω 2) : conductivityEnergyFormL hγ u v =
      ∫ x in Ω, γ x * (W1p.gradient v x ⬝ᵥ W1p.gradient u x) := by
  rw [conductivityEnergyFormL, energyFormH1L_apply, energyFormH1_def]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
    simp only [energyIntegrand_apply, matrixBilinearForm_apply, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, driftForm_apply, inner_zero_left, zero_mul,
      massForm_apply, add_zero, jetField_apply])
/-- Symmetry $\mathcal{E}_\gamma(u, v) = \mathcal{E}_\gamma(v, u)$ of `conductivityEnergyFormL`. -/
theorem conductivityEnergyFormL_symm {γ : DomField n} (hγ : MemLpTopOn Ω γ)
    (u v : W1p volume Ω 2) : conductivityEnergyFormL hγ u v = conductivityEnergyFormL hγ v u := by
  rw [conductivityEnergyFormL_apply, conductivityEnergyFormL_apply]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; rw [dotProduct_comm])
private lemma norm_conductivityEnergyFormL_le {γ : DomField n} (hγ : MemLpTopOn Ω γ) :
    ‖conductivityEnergyFormL hγ‖ ≤ LinftyNormOn Ω γ := by
  simpa only [conductivityEnergyFormL, add_zero] using
    norm_energyFormH1L_le_of_bounds (memLp_conductivityIntegrand hγ) ENNReal.toReal_nonneg
      ((ae_norm_le_of_memLp_top hγ).mono fun _ hx ↦ smul_one_quad_le hx) le_rfl le_rfl
      (Eventually.of_forall fun _ ↦ by simp) (Eventually.of_forall fun _ ↦ by simp)
private lemma integrable_conductivityIntegrand {γ : DomField n} (hγ : MemLpTopOn Ω γ)
    (u v : W1p volume Ω 2) :
    Integrable (fun x ↦ γ x * (W1p.gradient v x ⬝ᵥ W1p.gradient u x)) (volume.restrict ↑Ω) :=
  (integrable_energyIntegrand_jetField (memLp_conductivityIntegrand hγ) u v).congr
    (Eventually.of_forall fun _ ↦ by
      simp only [energyIntegrand_apply, matrixBilinearForm_apply, Matrix.smul_mulVec,
        Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, driftForm_apply, inner_zero_left, zero_mul,
        massForm_apply, add_zero, jetField_apply])
private lemma conductivityEnergyFormL_sub_eq {γ₁ γ₂ : DomField n} (hγ₁ : MemLpTopOn Ω γ₁)
    (hγ₂ : MemLpTopOn Ω γ₂) (u v : W1p volume Ω 2) :
    conductivityEnergyFormL hγ₁ u v - conductivityEnergyFormL hγ₂ u v =
      ∫ x in Ω, (γ₁ x - γ₂ x) * (W1p.gradient u x ⬝ᵥ W1p.gradient v x) := by
  rw [conductivityEnergyFormL_apply, conductivityEnergyFormL_apply,
    ← integral_sub (integrable_conductivityIntegrand hγ₁ u v)
      (integrable_conductivityIntegrand hγ₂ u v)]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; rw [dotProduct_comm]; ring)
private lemma abs_integral_sub_mul_gradient_le {γ₁ γ₂ : DomField n} (hγ₁ : MemLpTopOn Ω γ₁)
    (hγ₂ : MemLpTopOn Ω γ₂) (u₁ u₂ : W1p volume Ω 2) :
    |∫ x in Ω, (γ₁ x - γ₂ x) * (W1p.gradient u₁ x ⬝ᵥ W1p.gradient u₂ x)| ≤
      LinftyNormOn Ω (γ₁ - γ₂) * ‖u₁‖ * ‖u₂‖ := by
  have heq : ∫ x in Ω, (γ₁ x - γ₂ x) * (W1p.gradient u₁ x ⬝ᵥ W1p.gradient u₂ x) =
      conductivityEnergyFormL (hγ₁.sub hγ₂) u₂ u₁ := by
    rw [conductivityEnergyFormL_apply]; exact integral_congr_ae (Eventually.of_forall fun _ ↦ rfl)
  rw [heq, ← Real.norm_eq_abs]
  exact (((conductivityEnergyFormL (hγ₁.sub hγ₂) u₂).le_opNorm u₁).trans
    (mul_le_mul_of_nonneg_right
      (((conductivityEnergyFormL (hγ₁.sub hγ₂)).le_opNorm u₂).trans
        (mul_le_mul_of_nonneg_right (norm_conductivityEnergyFormL_le (hγ₁.sub hγ₂))
          (norm_nonneg u₂))) (norm_nonneg u₁))).trans_eq (by ring)
end ConductivityEnergy

section ConductivityDN
variable {n : ℕ} [NeZero n] {Ω : Opens (EuclideanSpace ℝ (Fin n))}
private lemma exists_conductivityCoerciveConst (hΩ : IsBoundedDom Ω) :
    ∃ c > 0, ∀ {γ : DomField n} (hγ : MemLpTopOn Ω γ) {c₀ : ℝ}, 0 < c₀ → AeGeOn Ω c₀ γ →
      ∀ w : W1p0 volume Ω 2, (c₀ * c) * ‖w‖ ^ 2 ≤
        conductivityEnergyFormL hγ (w : W1p volume Ω 2) (w : W1p volume Ω 2) := by
  obtain ⟨R, -, hball⟩ := hΩ.subset_ball_lt 0 0
  refine ⟨1 / ((2 * R) ^ 2 + 1), by positivity, fun {γ} hγ {c₀} hc₀ hγ_lo w ↦ ?_⟩
  have hmono : c₀ * ∫ x in Ω, W1p.gradient (w : W1p volume Ω 2) x ⬝ᵥ
        W1p.gradient (w : W1p volume Ω 2) x ≤
      conductivityEnergyFormL hγ (w : W1p volume Ω 2) (w : W1p volume Ω 2) := by
    rw [← integral_const_mul, conductivityEnergyFormL_apply]
    refine integral_mono_ae ((integrable_grad_dot_self (w : W1p volume Ω 2)).const_mul c₀)
      (integrable_conductivityIntegrand hγ (w : W1p volume Ω 2) (w : W1p volume Ω 2)) ?_
    refine hγ_lo.mono fun x hγx ↦ mul_le_mul_of_nonneg_right hγx ?_
    have hi := real_inner_self_nonneg (x := W1p.gradient (w : W1p volume Ω 2) x)
    rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hi
  exact (by ring : (c₀ * (1 / ((2 * R) ^ 2 + 1))) * ‖w‖ ^ 2 =
    c₀ * ((1 / ((2 * R) ^ 2 + 1)) * ‖w‖ ^ 2)).trans_le
    ((mul_le_mul_of_nonneg_left (laplacian_coercive_w1p0 hball w) hc₀.le).trans hmono)
/-- Coercivity of the restricted conductivity energy form on `(boundaryTraceL Ω).ker`. -/
theorem isCoercive_conductivityZeroTraceForm (hΩ : IsBoundedDom Ω) {γ : DomField n}
    (hγ : MemLpTopOn Ω γ) {c₀ : ℝ} (hc₀ : 0 < c₀) (hγ_lo : AeGeOn Ω c₀ γ) :
    IsCoercive (zeroTraceForm (conductivityEnergyFormL hγ) (boundaryTraceL Ω)) := by
  obtain ⟨c, hc, hcoer⟩ := exists_conductivityCoerciveConst hΩ
  exact isCoercive_zeroTraceForm_of_w1p0 (mul_pos hc₀ hc) (hcoer hγ hc₀ hγ_lo)
/-- The unique $\gamma$-harmonic lift $u_{\gamma, f} \in W^{1,2}(\Omega)$ of $f$. -/
def conductivityHarmonicLift (hΩ : IsBoundedDom Ω) {γ : DomField n} (hγ : MemLpTopOn Ω γ)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hγ_lo : AeGeOn Ω c₀ γ) : BoundaryTraceSpace Ω →L[ℝ] W1p volume Ω 2 :=
  (isCoercive_conductivityZeroTraceForm hΩ hγ hc₀ hγ_lo).harmonicLift (boundaryTraceL_surjective Ω)
@[simp, grind =]
theorem boundaryTraceL_conductivityHarmonicLift (hΩ : IsBoundedDom Ω) {γ : DomField n}
    (hγ : MemLpTopOn Ω γ) {c₀ : ℝ} (hc₀ : 0 < c₀) (hγ_lo : AeGeOn Ω c₀ γ)
    (f : BoundaryTraceSpace Ω) :
    boundaryTraceL Ω (conductivityHarmonicLift hΩ hγ hc₀ hγ_lo f) = f :=
  (isCoercive_conductivityZeroTraceForm hΩ hγ hc₀ hγ_lo).trace_harmonicLift
    (boundaryTraceL_surjective Ω) f
/-- Weak PDE orthogonality $\mathcal{E}_\gamma(u_{\gamma, f}, v) = 0$ on $W_0^{1,2}(\Omega)$. -/
theorem conductivityHarmonicLift_weak_eq_zero (hΩ : IsBoundedDom Ω) {γ : DomField n}
    (hγ : MemLpTopOn Ω γ) {c₀ : ℝ} (hc₀ : 0 < c₀) (hγ_lo : AeGeOn Ω c₀ γ)
    (f : BoundaryTraceSpace Ω) (v : W1p0 volume Ω 2) :
    conductivityEnergyFormL hγ (conductivityHarmonicLift hΩ hγ hc₀ hγ_lo f)
      (v : W1p volume Ω 2) = 0 :=
  (isCoercive_conductivityZeroTraceForm hΩ hγ hc₀ hγ_lo).apply_harmonicLift_zeroTrace
    (boundaryTraceL_surjective Ω) f ⟨(v : W1p volume Ω 2), (boundaryTraceL_eq_zero_iff _).mpr v.2⟩
/-- Uniqueness characterization of `conductivityHarmonicLift` by boundary trace and weak PDE. -/
theorem eq_conductivityHarmonicLift_of_weak_eq_zero (hΩ : IsBoundedDom Ω) {γ : DomField n}
    (hγ : MemLpTopOn Ω γ) {c₀ : ℝ} (hc₀ : 0 < c₀) (hγ_lo : AeGeOn Ω c₀ γ)
    {f : BoundaryTraceSpace Ω} {u : W1p volume Ω 2} (htr : boundaryTraceL Ω u = f)
    (hweak : ∀ v : W1p0 volume Ω 2, conductivityEnergyFormL hγ u (v : W1p volume Ω 2) = 0) :
    u = conductivityHarmonicLift hΩ hγ hc₀ hγ_lo f :=
  ((isCoercive_conductivityZeroTraceForm hΩ hγ hc₀ hγ_lo).eq_harmonicLift_iff
    (boundaryTraceL_surjective Ω)).mpr ⟨htr, mem_harmonicSubspace_iff.mpr fun v₀ hv₀ ↦
      hweak ⟨v₀, (boundaryTraceL_eq_zero_iff v₀).mp hv₀⟩⟩
/-- Operator norm bound on `conductivityHarmonicLift` in terms of $\|\gamma\|_{L^\infty(\Omega)}$
and $c_0 > 0$. -/
theorem norm_conductivityHarmonicLift_le (hΩ : IsBoundedDom Ω) :
    ∃ c > 0, ∀ {γ : DomField n} (hγ : MemLpTopOn Ω γ) {c₀ : ℝ} (hc₀ : 0 < c₀)
      (hγ_lo : AeGeOn Ω c₀ γ) (f : BoundaryTraceSpace Ω),
      ‖conductivityHarmonicLift hΩ hγ hc₀ hγ_lo f‖ ≤ (1 + LinftyNormOn Ω γ / (c₀ * c)) * ‖f‖ := by
  obtain ⟨c, hc, hcoer⟩ := exists_conductivityCoerciveConst hΩ
  exact ⟨c, hc, fun {γ} hγ {c₀} hc₀ hγ_lo f ↦ norm_harmonicLift_le_of_w1p0
    (isCoercive_conductivityZeroTraceForm hΩ hγ hc₀ hγ_lo) (norm_conductivityEnergyFormL_le hγ)
    (mul_pos hc₀ hc) (hcoer hγ hc₀ hγ_lo) f⟩
/-- **Conductivity Dirichlet-to-Neumann map**
$\Lambda_\gamma : H^{1/2}(\partial\Omega) \to H^{-1/2}(\partial\Omega)$. -/
def conductivityDN (hΩ : IsBoundedDom Ω) {γ : DomField n} (hγ : MemLpTopOn Ω γ) {c₀ : ℝ}
    (hc₀ : 0 < c₀) (hγ_lo : AeGeOn Ω c₀ γ) :
    BoundaryTraceSpace Ω →L[ℝ] StrongDual ℝ (BoundaryTraceSpace Ω) :=
  (isCoercive_conductivityZeroTraceForm hΩ hγ hc₀ hγ_lo).dirichletToNeumann
    (boundaryTraceL_surjective Ω)
/-- Weak evaluation of `conductivityDN` against any $W^{1,2}(\Omega)$ extension of $g$. -/
theorem conductivityDN_apply_of_boundaryTraceL_eq (hΩ : IsBoundedDom Ω) {γ : DomField n}
    (hγ : MemLpTopOn Ω γ) {c₀ : ℝ} (hc₀ : 0 < c₀) (hγ_lo : AeGeOn Ω c₀ γ)
    (f : BoundaryTraceSpace Ω) {g : BoundaryTraceSpace Ω} {vg : W1p volume Ω 2}
    (hvg : boundaryTraceL Ω vg = g) : conductivityDN hΩ hγ hc₀ hγ_lo f g =
      conductivityEnergyFormL hγ (conductivityHarmonicLift hΩ hγ hc₀ hγ_lo f) vg :=
  (isCoercive_conductivityZeroTraceForm hΩ hγ hc₀ hγ_lo).dirichletToNeumann_eq_of_trace_eq
    (boundaryTraceL_surjective Ω) f hvg
@[simp, grind =]
theorem conductivityDN_apply_eq_energy (hΩ : IsBoundedDom Ω) {γ : DomField n} (hγ : MemLpTopOn Ω γ)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hγ_lo : AeGeOn Ω c₀ γ) (f g : BoundaryTraceSpace Ω) :
    conductivityDN hΩ hγ hc₀ hγ_lo f g =
      conductivityEnergyFormL hγ (conductivityHarmonicLift hΩ hγ hc₀ hγ_lo f)
        (conductivityHarmonicLift hΩ hγ hc₀ hγ_lo g) :=
  conductivityDN_apply_of_boundaryTraceL_eq hΩ hγ hc₀ hγ_lo f
    (boundaryTraceL_conductivityHarmonicLift hΩ hγ hc₀ hγ_lo g)
/-- Symmetry $\langle \Lambda_\gamma f, g \rangle = \langle \Lambda_\gamma g, f \rangle$. -/
theorem conductivityDN_symm (hΩ : IsBoundedDom Ω) {γ : DomField n} (hγ : MemLpTopOn Ω γ)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hγ_lo : AeGeOn Ω c₀ γ) (f g : BoundaryTraceSpace Ω) :
    conductivityDN hΩ hγ hc₀ hγ_lo f g = conductivityDN hΩ hγ hc₀ hγ_lo g f :=
  (isCoercive_conductivityZeroTraceForm hΩ hγ hc₀ hγ_lo).dirichletToNeumann_symm
    (boundaryTraceL_surjective Ω) (conductivityEnergyFormL_symm hγ) f g
/-- Nonnegativity $\langle \Lambda_\gamma f, f \rangle \ge 0$ for uniformly positive $\gamma$. -/
theorem conductivityDN_self_nonneg (hΩ : IsBoundedDom Ω) {γ : DomField n} (hγ : MemLpTopOn Ω γ)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hγ_lo : AeGeOn Ω c₀ γ) (f : BoundaryTraceSpace Ω) :
    0 ≤ conductivityDN hΩ hγ hc₀ hγ_lo f f :=
  (isCoercive_conductivityZeroTraceForm hΩ hγ hc₀ hγ_lo).dirichletToNeumann_self_nonneg
    (boundaryTraceL_surjective Ω) (fun u ↦ by
      rw [conductivityEnergyFormL_apply]; refine integral_nonneg_of_ae (hγ_lo.mono fun x hγx ↦ ?_)
      have hi := real_inner_self_nonneg (x := W1p.gradient u x)
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hi
      exact mul_nonneg (hc₀.le.trans hγx) hi) f
/-- Positive scalar homogeneity $\Lambda_{\alpha \gamma} = \alpha \Lambda_\gamma$ for
$\alpha > 0$. -/
theorem conductivityDN_posSMul (hΩ : IsBoundedDom Ω) {α : ℝ} (hα : 0 < α) {γ : DomField n}
    (hγ : MemLpTopOn Ω γ) (hαγ : MemLp (α • γ) ⊤ (volume.restrict ↑Ω)) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hγ_lo : AeGeOn Ω c₀ γ) (hαγ_lo : ∀ᵐ x ∂volume.restrict ↑Ω, α * c₀ ≤ (α • γ) x) :
    conductivityDN hΩ hαγ (mul_pos hα hc₀) hαγ_lo = α • conductivityDN hΩ hγ hc₀ hγ_lo :=
  dn_eq_smul_of_energy_smul (boundaryTraceL_surjective Ω)
    (isCoercive_conductivityZeroTraceForm hΩ hγ hc₀ hγ_lo)
    (isCoercive_conductivityZeroTraceForm hΩ hαγ (mul_pos hα hc₀) hαγ_lo) fun u v ↦ by
      rw [conductivityEnergyFormL_apply, conductivityEnergyFormL_apply, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
        dsimp only; simp only [Pi.smul_apply, smul_eq_mul, mul_assoc])
/-- **Alessandrini's identity for conductivities**:
$\langle (\Lambda_{\gamma_1} - \Lambda_{\gamma_2}) f, g \rangle =
\int_\Omega (\gamma_1 - \gamma_2) \nabla u_{\gamma_1, f} \cdot \nabla u_{\gamma_2, g}\,dx$. -/
theorem conductivityDN_sub_apply (hΩ : IsBoundedDom Ω) {γ₁ γ₂ : DomField n} (hγ₁ : MemLpTopOn Ω γ₁)
    {c₁ : ℝ} (hc₁ : 0 < c₁) (hγ₁_lo : AeGeOn Ω c₁ γ₁) (hγ₂ : MemLpTopOn Ω γ₂) {c₂ : ℝ}
    (hc₂ : 0 < c₂) (hγ₂_lo : AeGeOn Ω c₂ γ₂) (f g : BoundaryTraceSpace Ω) :
    (conductivityDN hΩ hγ₁ hc₁ hγ₁_lo - conductivityDN hΩ hγ₂ hc₂ hγ₂_lo) f g =
      ∫ x in Ω, (γ₁ x - γ₂ x) *
        (W1p.gradient (conductivityHarmonicLift hΩ hγ₁ hc₁ hγ₁_lo f) x ⬝ᵥ
          W1p.gradient (conductivityHarmonicLift hΩ hγ₂ hc₂ hγ₂_lo g) x) :=
  (dn_sub_apply_eq_energy_sub (boundaryTraceL_surjective Ω)
    (isCoercive_conductivityZeroTraceForm hΩ hγ₁ hc₁ hγ₁_lo)
    (isCoercive_conductivityZeroTraceForm hΩ hγ₂ hc₂ hγ₂_lo)
    (conductivityEnergyFormL_symm hγ₂) f g).trans (conductivityEnergyFormL_sub_eq hγ₁ hγ₂ _ _)
/-- Quantitative $L^\infty(\Omega)$ stability bound from Alessandrini's identity for
$\Lambda_\gamma$. -/
theorem abs_conductivityDN_sub_apply_le (hΩ : IsBoundedDom Ω) {γ₁ γ₂ : DomField n}
    (hγ₁ : MemLpTopOn Ω γ₁) {c₁ : ℝ} (hc₁ : 0 < c₁) (hγ₁_lo : AeGeOn Ω c₁ γ₁)
    (hγ₂ : MemLpTopOn Ω γ₂) {c₂ : ℝ} (hc₂ : 0 < c₂) (hγ₂_lo : AeGeOn Ω c₂ γ₂)
    (f g : BoundaryTraceSpace Ω) :
    |(conductivityDN hΩ hγ₁ hc₁ hγ₁_lo - conductivityDN hΩ hγ₂ hc₂ hγ₂_lo) f g| ≤
      LinftyNormOn Ω (γ₁ - γ₂) * ‖conductivityHarmonicLift hΩ hγ₁ hc₁ hγ₁_lo f‖ *
        ‖conductivityHarmonicLift hΩ hγ₂ hc₂ hγ₂_lo g‖ := by
  rw [conductivityDN_sub_apply]; exact abs_integral_sub_mul_gradient_le hγ₁ hγ₂ _ _
end ConductivityDN

/-! ### 3. Random Dirichlet-to-Neumann Covariance Forms -/

section DNCovariance
variable {𝒳 : Type*} [MeasurableSpace 𝒳] (μ : Measure 𝒳)
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
/-- **Real covariance form of a random operator family**:
$\mathrm{Cov}(\Lambda)(f, g; h, k) =
\mathbb{E}[\langle (\Lambda - \mathbb{E}\Lambda) f, g \rangle
\langle (\Lambda - \mathbb{E}\Lambda) h, k \rangle]$ when the pairings lie in $L^2(\mu)$. -/
def dnCovarianceReal {Λ : 𝒳 → X →L[ℝ] StrongDual ℝ X}
    (hΛ : HasWeakOpExpectation μ Λ) (f g h k : X) : ℝ :=
  ∫ ω, ((Λ ω - weakOpExpectation hΛ) f g) * ((Λ ω - weakOpExpectation hΛ) h k) ∂μ
/-- **Complex sesquilinear covariance form of a random operator family**:
$\mathrm{Cov}(\Lambda)(f, g; h, k) =
\mathbb{E}[\langle (\Lambda - \mathbb{E}\Lambda) f, g \rangle
\overline{\langle (\Lambda - \mathbb{E}\Lambda) h, k \rangle}]$ when in $L^2(\mu)$. -/
def dnCovarianceComplex {Λ : 𝒳 → X →L[ℝ] StrongDual ℝ X}
    (hΛ : HasWeakOpExpectation μ Λ) (f g h k : Complexification X) : ℂ :=
  ∫ ω, sesquilinearPairing (Λ ω - weakOpExpectation hΛ) f g *
    star (sesquilinearPairing (Λ ω - weakOpExpectation hΛ) h k) ∂μ
/-- `dnCovarianceComplex` restricts to `dnCovarianceReal` on real boundary data. -/
@[simp, grind =]
theorem dnCovarianceComplex_ofReal {Λ : 𝒳 → X →L[ℝ] StrongDual ℝ X}
    (hΛ : HasWeakOpExpectation μ Λ) (f g h k : X) :
    dnCovarianceComplex μ hΛ (Complexification.ofReal f) (Complexification.ofReal g)
      (Complexification.ofReal h) (Complexification.ofReal k) = dnCovarianceReal μ hΛ f g h k := by
  rw [dnCovarianceComplex, dnCovarianceReal, ← integral_complex_ofReal]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
    simp [sesquilinearPairing_ofReal, RCLike.star_def])
/-- Pair symmetry $\mathrm{Cov}(\Lambda)(f, g; h, k) = \mathrm{Cov}(\Lambda)(h, k; f, g)$. -/
theorem dnCovarianceReal_symm {Λ : 𝒳 → X →L[ℝ] StrongDual ℝ X}
    (hΛ : HasWeakOpExpectation μ Λ) (f g h k : X) :
    dnCovarianceReal μ hΛ f g h k = dnCovarianceReal μ hΛ h k f g := by
  simp only [dnCovarianceReal, mul_comm]
/-- Hermitian pair symmetry
$\mathrm{Cov}(\Lambda)(f, g; h, k) = \overline{\mathrm{Cov}(\Lambda)(h, k; f, g)}$. -/
theorem dnCovarianceComplex_conj_symm {Λ : 𝒳 → X →L[ℝ] StrongDual ℝ X}
    (hΛ : HasWeakOpExpectation μ Λ) (f g h k : Complexification X) :
    dnCovarianceComplex μ hΛ f g h k = star (dnCovarianceComplex μ hΛ h k f g) := by
  have hconj := integral_conj (μ := μ) (f := fun ω ↦
    sesquilinearPairing (Λ ω - weakOpExpectation hΛ) h k *
      star (sesquilinearPairing (Λ ω - weakOpExpectation hΛ) f g))
  simp_rw [← RCLike.star_def] at hconj
  rw [dnCovarianceComplex, dnCovarianceComplex, ← hconj]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [RCLike.star_def, mul_comm])
/-- Diagonal nonnegativity $\mathrm{Cov}(\Lambda)(f, g; f, g) \ge 0$ of `dnCovarianceReal` when
$\omega \mapsto \langle (\Lambda(\omega) - \mathbb{E}\Lambda) f, g \rangle$ belongs to $L^2(\mu)$.
-/
theorem dnCovarianceReal_self_nonneg {Λ : 𝒳 → X →L[ℝ] StrongDual ℝ X}
    (hΛ : HasWeakOpExpectation μ Λ) {f g : X}
    (hL2 : MemLp (fun ω ↦ (Λ ω - weakOpExpectation hΛ) f g) 2 μ) :
    0 ≤ dnCovarianceReal μ hΛ f g f g := by
  rw [dnCovarianceReal]
  exact (integral_nonneg fun _ ↦ sq_nonneg _).trans
    (integral_mono hL2.integrable_sq (hL2.integrable_mul hL2) fun _ ↦ (sq _).le)
/-- Diagonal nonnegativity $\mathrm{Re}\,\mathrm{Cov}(\Lambda)(f, g; f, g) \ge 0$ of
`dnCovarianceComplex` when
$\omega \mapsto \langle (\Lambda(\omega) - \mathbb{E}\Lambda) f, g \rangle$ belongs to $L^2(\mu)$.
-/
theorem dnCovarianceComplex_self_re_nonneg {Λ : 𝒳 → X →L[ℝ] StrongDual ℝ X}
    (hΛ : HasWeakOpExpectation μ Λ) {f g : Complexification X}
    (hL2 : MemLp (fun ω ↦ sesquilinearPairing (Λ ω - weakOpExpectation hΛ) f g) 2 μ) :
    0 ≤ (dnCovarianceComplex μ hΛ f g f g).re := by
  have heq : dnCovarianceComplex μ hΛ f g f g =
      ((∫ ω, ‖sesquilinearPairing (Λ ω - weakOpExpectation hΛ) f g‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [dnCovarianceComplex, ← integral_complex_ofReal]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
      simp only [RCLike.star_def, Complex.mul_conj', Complex.ofReal_pow])
  rw [heq, Complex.ofReal_re]
  exact (integral_nonneg fun _ ↦ sq_nonneg _).trans
    (integral_mono hL2.norm.integrable_sq hL2.norm.integrable_sq le_rfl)
end DNCovariance
end Papers.arxiv_2605_20004
