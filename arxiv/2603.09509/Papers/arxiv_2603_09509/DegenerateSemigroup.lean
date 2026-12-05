module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. E. Chorfi, A. Habbal, M. Jahid, L.
   Maniar, A. Ratnani, "Backward problem for a degenerate viscous Hamilton-Jacobi equation:
   stability and numerical identification", arXiv:2603.09509v1, https://arxiv.org/abs/2603.09509v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_09509.SolutionSpaces
public import TauCeti.Analysis.Semigroups.Generation.LumerPhillips
public import PaperLib.Analysis.SectorialCalculus.ParabolicSmoothing
public import PaperLib.Analysis.SectorialCalculus.Generation
public import PaperLib.Analysis.Semigroups.Duhamel
public import PaperLib.Analysis.Semigroups.HilbertComplexification
import PaperLib.Analysis.UnboundedOperator.Friedrichs
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Complexification
import TauCeti.Analysis.Semigroups.Generator.Uniqueness
import TauCeti.Analysis.Semigroups.CauchyProblem.Basic
import TauCeti.Analysis.PDE.Parabolic.Existence
import TauCeti.Analysis.PDE.Parabolic.EnergyEstimate
import PaperLib.Analysis.SectorialCalculus.AnalyticSemigroupEquiv
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Degenerate Operator, Analytic Semigroup, and Linear Well-Posedness

Formalizes the degenerate parabolic operator $(A, D(A))$ (`degenerateOp`) on $L^2_{1/a}(0,1)$
from Section 2.1 of `arXiv:2603.09509`, proves self-adjointness, m-dissipativity, generation of an
analytic $C_0$-semigroup (`thmg1`), positive-time smoothing into $H^2_{1/a}(0,1)$, weak and
$H^1$-regular well-posedness with energy estimates (`thmgenni`), semigroup representation of weak
solutions, and weak adjoint well-posedness (§4).
-/

public section

noncomputable section

namespace Papers.arxiv_2603_09509

open MeasureTheory Set Filter TopologicalSpace intervalIntegral
open scoped ENNReal Topology InnerProductSpace Distributions NNReal

/-! ### Unbounded degenerate operator $(A, D(A))$ -/

section DegenerateOperator

private def h2ToL2Equiv {a : ℝ → ℝ} (ha : IsDegenerateWeight a) :
    H2InvWeight a ≃ₗ[ℝ] LinearMap.range (H2InvWeight.toL2InvL (a := a)).toLinearMap :=
  LinearEquiv.ofInjective (H2InvWeight.toL2InvL (a := a)).toLinearMap
    (fun u v h ↦ H2InvWeight.toL2Inv_injective ha (by simpa using h))

/-- The unbounded degenerate parabolic operator $A u = a u_{xx}$ on $L^2_{1/a}(0,1)$ with domain
$D(A) = H^2_{1/a}(0,1)$. -/
def degenerateOp {a : ℝ → ℝ} (ha : IsDegenerateWeight a) :
    L2InvWeight a →ₗ.[ℝ] L2InvWeight a where
  domain := LinearMap.range (H2InvWeight.toL2InvL (a := a)).toLinearMap
  toFun :=
    (H2InvWeight.aSecondDerivL (a := a)).toLinearMap.comp (h2ToL2Equiv ha).symm.toLinearMap

/-- Canonical `H2InvWeight a` representative of `x : (degenerateOp ha).domain`. -/
def h2InvWeightOfMemDegenerateOpDomain {a : ℝ → ℝ} {ha : IsDegenerateWeight a}
    (x : (degenerateOp ha).domain) : H2InvWeight a :=
  (h2ToL2Equiv ha).symm ⟨x.1, x.2⟩

theorem degenerateOp_domain {a : ℝ → ℝ} (ha : IsDegenerateWeight a) :
    (degenerateOp ha).domain = LinearMap.range (H2InvWeight.toL2InvL (a := a)).toLinearMap := by
  unfold degenerateOp; rfl

theorem mem_degenerateOp_domain_iff {a : ℝ → ℝ} (ha : IsDegenerateWeight a)
    (f : L2InvWeight a) :
    f ∈ (degenerateOp ha).domain ↔ ∃ u : H2InvWeight a, u.toL2Inv = f := by
  rw [degenerateOp_domain, LinearMap.mem_range]
  simp only [ContinuousLinearMap.coe_coe, H2InvWeight.toL2InvL_apply]

@[simp]
theorem h2InvWeightOfMemDegenerateOpDomain_toL2Inv {a : ℝ → ℝ} {ha : IsDegenerateWeight a}
    (x : (degenerateOp ha).domain) :
    (h2InvWeightOfMemDegenerateOpDomain x).toL2Inv = (x : L2InvWeight a) := by
  have hx := (h2ToL2Equiv ha).apply_symm_apply ⟨x.1, x.2⟩
  have hx' : H2InvWeight.toL2InvL (h2InvWeightOfMemDegenerateOpDomain x) =
      (x : L2InvWeight a) := by
    exact congrArg Subtype.val hx
  rwa [H2InvWeight.toL2InvL_apply] at hx'

@[simp]
theorem h2InvWeightOfMemDegenerateOpDomain_mk {a : ℝ → ℝ} {ha : IsDegenerateWeight a}
    (u : H2InvWeight a) (hu : u.toL2Inv ∈ (degenerateOp ha).domain) :
    h2InvWeightOfMemDegenerateOpDomain (⟨u.toL2Inv, hu⟩ : (degenerateOp ha).domain) = u :=
  H2InvWeight.toL2Inv_injective ha (h2InvWeightOfMemDegenerateOpDomain_toL2Inv _)

theorem degenerateOp_apply_domain {a : ℝ → ℝ} {ha : IsDegenerateWeight a}
    (x : (degenerateOp ha).domain) :
    degenerateOp ha x = (h2InvWeightOfMemDegenerateOpDomain x).aSecondDeriv := by
  unfold degenerateOp h2InvWeightOfMemDegenerateOpDomain
  exact H2InvWeight.aSecondDerivL_apply _

@[simp]
theorem degenerateOp_apply {a : ℝ → ℝ} (ha : IsDegenerateWeight a) (u : H2InvWeight a)
    (hu : u.toL2Inv ∈ (degenerateOp ha).domain) :
    degenerateOp ha ⟨u.toL2Inv, hu⟩ = u.aSecondDeriv := by
  rw [degenerateOp_apply_domain, h2InvWeightOfMemDegenerateOpDomain_mk]

theorem degenerateOp_def {a : ℝ → ℝ} (ha : IsDegenerateWeight a) :
    (degenerateOp ha).domain = LinearMap.range (H2InvWeight.toL2InvL (a := a)).toLinearMap ∧
      ∀ x : (degenerateOp ha).domain,
        degenerateOp ha x = (h2InvWeightOfMemDegenerateOpDomain x).aSecondDeriv :=
  ⟨degenerateOp_domain ha, fun x ↦ degenerateOp_apply_domain x⟩

theorem H2InvWeight.toL2Inv_mem_degenerateOp_domain {a : ℝ → ℝ} (ha : IsDegenerateWeight a)
    (u : H2InvWeight a) : u.toL2Inv ∈ (degenerateOp ha).domain :=
  (mem_degenerateOp_domain_iff ha u.toL2Inv).mpr ⟨u, rfl⟩

theorem degenerateOp_dense_domain {a : ℝ → ℝ} (ha : IsDegenerateWeight a) :
    Dense ((degenerateOp ha).domain : Set (L2InvWeight a)) := by
  rw [degenerateOp_domain]
  have hrange :
      (LinearMap.range (H2InvWeight.toL2InvL (a := a)).toLinearMap : Set (L2InvWeight a)) =
        Set.range (H2InvWeight.toL2InvL (a := a)) := by
    ext f
    simp [SetLike.mem_coe, LinearMap.mem_range]
  rw [hrange]
  exact H2InvWeight.denseRange_toL2Inv ha

end DegenerateOperator

/-! ### Symmetry, m-dissipativity, self-adjointness, and analytic semigroup (`thmg1`) -/

section SemigroupGeneration

theorem degenerateOp_isFormalAdjoint {a : ℝ → ℝ} (ha : IsDegenerateWeight a) :
    (degenerateOp ha).IsFormalAdjoint (degenerateOp ha) := by
  intro x y
  let u := h2InvWeightOfMemDegenerateOpDomain x
  let v := h2InvWeightOfMemDegenerateOpDomain y
  have hx : (x : L2InvWeight a) = u.toH1Inv.toL2Inv :=
    (h2InvWeightOfMemDegenerateOpDomain_toL2Inv x).symm.trans u.toL2Inv_eq
  have hy : (y : L2InvWeight a) = v.toH1Inv.toL2Inv :=
    (h2InvWeightOfMemDegenerateOpDomain_toL2Inv y).symm.trans v.toL2Inv_eq
  have hux : degenerateOp ha x = u.aSecondDeriv := degenerateOp_apply_domain x
  have hvy : degenerateOp ha y = v.aSecondDeriv := degenerateOp_apply_domain y
  rw [hux, hvy, hx, hy,
    H2InvWeight.inner_aSecondDeriv_eq_neg_inner_deriv ha u v.toH1Inv,
    real_inner_comm v.aSecondDeriv u.toH1Inv.toL2Inv,
    H2InvWeight.inner_aSecondDeriv_eq_neg_inner_deriv ha v u.toH1Inv,
    ← u.deriv_eq, ← v.deriv_eq, real_inner_comm u.deriv v.deriv]

theorem degenerateOp_inner_self_le_zero {a : ℝ → ℝ} (ha : IsDegenerateWeight a)
    (x : (degenerateOp ha).domain) :
    ⟪degenerateOp ha x, (x : L2InvWeight a)⟫_ℝ ≤ 0 := by
  let u := h2InvWeightOfMemDegenerateOpDomain x
  have hx : (x : L2InvWeight a) = u.toL2Inv :=
    (h2InvWeightOfMemDegenerateOpDomain_toL2Inv x).symm
  have hux : degenerateOp ha x = u.aSecondDeriv := degenerateOp_apply_domain x
  rw [hux, hx, H2InvWeight.inner_aSecondDeriv_self_eq_neg_norm_deriv_sq ha]
  exact neg_nonpos.mpr (sq_nonneg _)

theorem degenerateOp_isDissipative {a : ℝ → ℝ} (ha : IsDegenerateWeight a) :
    TauCeti.Semigroups.IsDissipative (degenerateOp ha) := by
  rw [TauCeti.Semigroups.isDissipative_iff]
  intro lam hlam x
  by_cases hx0 : ‖(x : L2InvWeight a)‖ = 0
  · rw [hx0, mul_zero]
    exact norm_nonneg _
  · have hxpos : 0 < ‖(x : L2InvWeight a)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx0)
    have hinner : lam * ‖(x : L2InvWeight a)‖ ^ 2 ≤
        ⟪lam • (x : L2InvWeight a) - degenerateOp ha x, (x : L2InvWeight a)⟫_ℝ := by
      rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, conj_trivial]
      linarith [degenerateOp_inner_self_le_zero ha x]
    have hcs : ⟪lam • (x : L2InvWeight a) - degenerateOp ha x, (x : L2InvWeight a)⟫_ℝ ≤
        ‖lam • (x : L2InvWeight a) - degenerateOp ha x‖ * ‖(x : L2InvWeight a)‖ :=
      (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    have hsq : lam * ‖(x : L2InvWeight a)‖ * ‖(x : L2InvWeight a)‖ ≤
        ‖lam • (x : L2InvWeight a) - degenerateOp ha x‖ * ‖(x : L2InvWeight a)‖ := by
      nlinarith [hinner.trans hcs]
    exact le_of_mul_le_mul_right hsq hxpos

private theorem inner_deriv_ofTestFunction {a : ℝ → ℝ} (ha : IsDegenerateWeight a)
    (u : H1InvWeight a) (φ : 𝓓(omega01, ℝ)) :
    ⟪u.deriv, (H1InvWeight.ofTestFunction ha φ).deriv⟫_ℝ =
      ∫ x, lineDeriv ℝ (φ : ℝ → ℝ) x 1 • (u.deriv : ℝ → ℝ) x := by
  let dφ : 𝓓(omega01, ℝ) :=
    TestFunction.lineDerivCLM (n := (⊤ : ℕ∞)) (k := (⊤ : ℕ∞)) ℝ (1 : ℝ) φ
  have hdφ_eq : (dφ : ℝ → ℝ) = fun x ↦ lineDeriv ℝ (φ : ℝ → ℝ) x 1 := by
    funext x
    exact TestFunction.lineDerivCLM_apply_of_le le_top
  have hd_ae : ((H1InvWeight.ofTestFunction ha φ).deriv : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 1)]
      fun x ↦ lineDeriv ℝ (φ : ℝ → ℝ) x 1 := by
    rw [H1InvWeight.ofTestFunction_deriv, TauCeti.W1p.gradient_ofTestFunctionₗ]
    filter_upwards [TauCeti.gradientTestFunctionLp_apply_ae (mu := volume)
      (Omega := omega01) 2 φ] with x hx
    rw [hx, gradient_eq_deriv']
    simp
  rw [MeasureTheory.L2.inner_def, ← TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul]
  refine setIntegral_congr_ae measurableSet_Ioo ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hd_ae] with x hx hmem
  rw [hx hmem, real_inner_eq_re_inner, RCLike.re_to_real]
  simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]

private theorem inner_l2_ofTestFunction {a : ℝ → ℝ} (ha : IsDegenerateWeight a)
    (w : L2InvWeight a) (φ : 𝓓(omega01, ℝ)) :
    ⟪w, (H1InvWeight.ofTestFunction ha φ).toL2Inv⟫_ℝ =
      ∫ x, (φ : ℝ → ℝ) x • ((w : ℝ → ℝ) x / a x) := by
  rw [real_inner_comm, ha.inner_eq_integral, ← TauCeti.setIntegral_smul_eq_integral_smul]
  refine setIntegral_congr_ae measurableSet_Ioo ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp
    (H1InvWeight.ofTestFunction_toL2Inv_ae_volume ha φ)] with x hx hmem
  rw [hx hmem, smul_eq_mul, mul_div_assoc]

theorem degenerateOp_id_sub_surjective {a : ℝ → ℝ} (ha : IsDegenerateWeight a) :
    Function.Surjective fun x : (degenerateOp ha).domain ↦
      (x : L2InvWeight a) - degenerateOp ha x := by
  intro f
  have : CompleteSpace (H1InvWeight a) := H1InvWeight.completeSpace ha
  let ℓ : StrongDual ℝ (H1InvWeight a) := (innerSL ℝ f).comp H1InvWeight.toL2InvL
  let u₁ : H1InvWeight a := (InnerProductSpace.toDual ℝ (H1InvWeight a)).symm ℓ
  have hu₁ : ∀ v : H1InvWeight a, ⟪u₁, v⟫_ℝ = ⟪f, v.toL2Inv⟫_ℝ := fun v ↦ by
    have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := H1InvWeight a) (y := ℓ) (x := v)
    change ⟪u₁, v⟫_ℝ = ℓ v at h
    rw [h, ContinuousLinearMap.comp_apply, H1InvWeight.toL2InvL_apply]
    rfl
  let w : L2InvWeight a := u₁.toL2Inv - f
  have hw_deriv : ∀ v : H1InvWeight a, ⟪u₁.deriv, v.deriv⟫_ℝ = -⟪w, v.toL2Inv⟫_ℝ := fun v ↦ by
    have h1 := hu₁ v
    rw [H1InvWeight.inner_eq] at h1
    have h2 : ⟪w, v.toL2Inv⟫_ℝ = ⟪u₁.toL2Inv, v.toL2Inv⟫_ℝ - ⟪f, v.toL2Inv⟫_ℝ :=
      inner_sub_left u₁.toL2Inv f v.toL2Inv
    linarith
  have hweak : TauCeti.HasWeakLineDerivOn volume omega01 (u₁.deriv : ℝ → ℝ)
      (fun x ↦ (w : ℝ → ℝ) x / a x) 1 := by
    rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
    have hfin : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := ⟨by simp⟩
    have hloc1 : LocallyIntegrableOn (u₁.deriv : ℝ → ℝ) omega01 volume :=
      IntegrableOn.locallyIntegrableOn ((Lp.memLp u₁.deriv).integrable (by norm_num))
    have hloc2 : LocallyIntegrableOn (fun x ↦ (w : ℝ → ℝ) x / a x) omega01 volume :=
      ha.locallyIntegrableOn_div w
    refine ⟨inferInstance, hloc1, hloc2, fun φ ↦ ?_⟩
    rw [← inner_deriv_ofTestFunction ha u₁ φ, ← inner_l2_ofTestFunction ha w φ]
    exact hw_deriv (H1InvWeight.ofTestFunction ha φ)
  set u : H2InvWeight a := H2InvWeight.mk u₁ w hweak
  refine ⟨⟨u.toL2Inv, u.toL2Inv_mem_degenerateOp_domain ha⟩, ?_⟩
  dsimp only
  rw [degenerateOp_apply]
  simp only [u, H2InvWeight.toL2Inv_mk, H2InvWeight.aSecondDeriv_mk, w]
  abel

/-- $(A, D(A))$ is self-adjoint in $L^2_{1/a}(0,1)$ (`thmg1`). -/
theorem degenerateOp_isSelfAdjoint {a : ℝ → ℝ} (ha : IsDegenerateWeight a) :
    IsSelfAdjoint (degenerateOp ha) := by
  refine LinearPMap.isSelfAdjoint_of_surjective_sub_smul (degenerateOp_isFormalAdjoint ha)
    (μ := (1 : ℝ)) fun y ↦ ?_
  obtain ⟨x, hx⟩ := degenerateOp_id_sub_surjective ha (-y)
  refine ⟨x, ?_⟩
  dsimp only
  change degenerateOp ha x - (1 : ℝ) • (x : L2InvWeight a) = y
  rw [one_smul]
  have hx' : (x : L2InvWeight a) - degenerateOp ha x = -y := hx
  have hneg : degenerateOp ha x - (x : L2InvWeight a) =
      -((x : L2InvWeight a) - degenerateOp ha x) := by abel
  rw [hneg, hx', neg_neg]

/-- $(A, D(A))$ is m-dissipative in $L^2_{1/a}(0,1)$ (`thmg1`). -/
theorem degenerateOp_isMDissipative {a : ℝ → ℝ} (ha : IsDegenerateWeight a) :
    TauCeti.Semigroups.IsMDissipative (degenerateOp ha) :=
  (degenerateOp_isDissipative ha).isMDissipative one_pos (by
    intro y
    obtain ⟨x, hx⟩ := degenerateOp_id_sub_surjective ha y
    exact ⟨x, by dsimp only; rw [one_smul]; exact hx⟩)

/-- The contraction $C_0$-semigroup generated by $(A, D(A))$ on $L^2_{1/a}(0,1)$. -/
def degenerateSemigroup {a : ℝ → ℝ} (ha : IsDegenerateWeight a) :
    TauCeti.Semigroups.ContractionSemigroup (L2InvWeight a) :=
  (degenerateOp_isMDissipative ha).yosidaLimitSemigroup (degenerateOp_dense_domain ha)

theorem degenerateSemigroup_def {a : ℝ → ℝ} (ha : IsDegenerateWeight a) :
    degenerateSemigroup ha =
      (degenerateOp_isMDissipative ha).yosidaLimitSemigroup (degenerateOp_dense_domain ha) := by
  unfold degenerateSemigroup; rfl

@[simp]
theorem degenerateSemigroup_generator {a : ℝ → ℝ} (ha : IsDegenerateWeight a) :
    (degenerateSemigroup ha).toStronglyContinuousSemigroup.generator = degenerateOp ha :=
  (degenerateOp_isMDissipative ha).yosidaLimitSemigroup_generator (degenerateOp_dense_domain ha)

theorem degenerateSemigroup_unique {a : ℝ → ℝ} (ha : IsDegenerateWeight a)
    {S : TauCeti.Semigroups.ContractionSemigroup (L2InvWeight a)}
    (hgen : S.toStronglyContinuousSemigroup.generator = degenerateOp ha) :
    S = degenerateSemigroup ha :=
  TauCeti.Semigroups.ContractionSemigroup.eq_of_generator_eq
    (hgen.trans (degenerateSemigroup_generator ha).symm)

private theorem degenerateOp_complexifyL2_norm_le {a : ℝ → ℝ} (ha : IsDegenerateWeight a)
    {z : ℂ} (hz : 0 < z.re)
    (x : (degenerateOp ha).complexifyL2.domain) :
    ‖z‖ * ‖(x : WithLp 2 (TauCeti.Complexification (L2InvWeight a)))‖ ≤
      ‖z • (x : WithLp 2 (TauCeti.Complexification (L2InvWeight a))) -
        (degenerateOp ha).complexifyL2 x‖ := by
  let G := (degenerateOp ha).complexifyL2
  have hsym : G.IsFormalAdjoint G := (degenerateOp_isFormalAdjoint ha).complexifyL2
  have him : (⟪(x : WithLp 2 (TauCeti.Complexification (L2InvWeight a))), G x⟫_ℂ).im = 0 :=
    hsym.im_inner_self_apply x
  have hre_mem := ((degenerateOp ha).mem_complexifyL2_domain x.1).mp x.2
  have hre : (⟪(x : WithLp 2 (TauCeti.Complexification (L2InvWeight a))), G x⟫_ℂ).re ≤ 0 := by
    rw [WithLp.complexification_re_inner, LinearPMap.complexifyL2_apply_re,
      LinearPMap.complexifyL2_apply_im,
      real_inner_comm _ ((x : WithLp 2 (TauCeti.Complexification (L2InvWeight a))).ofLp.re),
      real_inner_comm _ ((x : WithLp 2 (TauCeti.Complexification (L2InvWeight a))).ofLp.im)]
    exact add_nonpos (degenerateOp_inner_self_le_zero ha ⟨x.1.ofLp.re, hre_mem.1⟩)
      (degenerateOp_inner_self_le_zero ha ⟨x.1.ofLp.im, hre_mem.2⟩)
  let r : ℝ := -(⟪(x : WithLp 2 (TauCeti.Complexification (L2InvWeight a))), G x⟫_ℂ).re
  have hr : 0 ≤ r := neg_nonneg.mpr hre
  have hinner_eq :
      ⟪(x : WithLp 2 (TauCeti.Complexification (L2InvWeight a))),
          z • (x : WithLp 2 (TauCeti.Complexification (L2InvWeight a))) - G x⟫_ℂ =
        ((z.re * ‖(x : WithLp 2 (TauCeti.Complexification (L2InvWeight a)))‖ ^ 2 + r : ℝ) : ℂ) +
          ((z.im * ‖(x : WithLp 2 (TauCeti.Complexification (L2InvWeight a)))‖ ^ 2 : ℝ) : ℂ) *
            Complex.I := by
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
    simp only [RCLike.ofReal_eq_complex_ofReal]
    rw [← Complex.ofReal_pow]
    apply Complex.ext
    · simp [r, -Complex.ofReal_pow]; ring
    · simp [him, -Complex.ofReal_pow]
  have hnorm_inner_sq :
      ‖z‖ ^ 2 * (‖(x : WithLp 2 (TauCeti.Complexification (L2InvWeight a)))‖ ^ 2) ^ 2 ≤
        ‖⟪(x : WithLp 2 (TauCeti.Complexification (L2InvWeight a))),
          z • (x : WithLp 2 (TauCeti.Complexification (L2InvWeight a))) - G x⟫_ℂ‖ ^ 2 := by
    rw [hinner_eq]
    simp [Complex.sq_norm, Complex.normSq_apply, -Complex.ofReal_pow]
    nlinarith [mul_nonneg hz.le hr, sq_nonneg r,
      sq_nonneg ‖(x : WithLp 2 (TauCeti.Complexification (L2InvWeight a)))‖]
  have hcs :
      ‖⟪(x : WithLp 2 (TauCeti.Complexification (L2InvWeight a))),
          z • (x : WithLp 2 (TauCeti.Complexification (L2InvWeight a))) - G x⟫_ℂ‖ ≤
        ‖(x : WithLp 2 (TauCeti.Complexification (L2InvWeight a)))‖ *
          ‖z • (x : WithLp 2 (TauCeti.Complexification (L2InvWeight a))) - G x‖ :=
    norm_inner_le_norm _ _
  by_cases hx0 : ‖(x : WithLp 2 (TauCeti.Complexification (L2InvWeight a)))‖ = 0
  · rw [hx0, mul_zero]; exact norm_nonneg _
  · have hxpos : 0 < ‖(x : WithLp 2 (TauCeti.Complexification (L2InvWeight a)))‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx0)
    have h1 : ‖z‖ * ‖(x : WithLp 2 (TauCeti.Complexification (L2InvWeight a)))‖ ^ 2 ≤
        ‖⟪(x : WithLp 2 (TauCeti.Complexification (L2InvWeight a))),
          z • (x : WithLp 2 (TauCeti.Complexification (L2InvWeight a))) - G x⟫_ℂ‖ := by
      refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp ?_
      rw [mul_pow]
      exact hnorm_inner_sq
    have h2 : ‖z‖ * ‖(x : WithLp 2 (TauCeti.Complexification (L2InvWeight a)))‖ *
          ‖(x : WithLp 2 (TauCeti.Complexification (L2InvWeight a)))‖ ≤
        ‖z • (x : WithLp 2 (TauCeti.Complexification (L2InvWeight a))) - G x‖ *
          ‖(x : WithLp 2 (TauCeti.Complexification (L2InvWeight a)))‖ := by
      nlinarith [h1.trans hcs]
    exact le_of_mul_le_mul_right h2 hxpos

/-- The $C_0$-semigroup generated by $(A, D(A))$ is analytic (`thmg1`). -/
theorem degenerateSemigroup_isAnalytic {a : ℝ → ℝ} (ha : IsDegenerateWeight a) :
    (degenerateSemigroup ha).toStronglyContinuousSemigroup.complexifyL2.IsAnalyticSemigroup
      (degenerateSemigroup ha).toStronglyContinuousSemigroup.isComplexLinear_complexifyL2 := by
  let S := (degenerateSemigroup ha).toStronglyContinuousSemigroup
  let G := (degenerateOp ha).complexifyL2
  have hdense : Dense (G.domain : Set (WithLp 2 (TauCeti.Complexification (L2InvWeight a)))) :=
    (LinearPMap.dense_domain_complexifyL2_iff (degenerateOp ha)).mpr (degenerateOp_dense_domain ha)
  have hsurj1 : Function.Surjective fun x : G.domain ↦
      (1 : ℂ) • (x : WithLp 2 (TauCeti.Complexification (L2InvWeight a))) - G x := by
    intro y
    obtain ⟨xr, hxr⟩ := degenerateOp_id_sub_surjective ha y.ofLp.re
    obtain ⟨xi, hxi⟩ := degenerateOp_id_sub_surjective ha y.ofLp.im
    let z : WithLp 2 (TauCeti.Complexification (L2InvWeight a)) := WithLp.toLp 2 ⟨xr.1, xi.1⟩
    have hz_mem : z ∈ G.domain :=
      ((degenerateOp ha).mem_complexifyL2_domain z).mpr ⟨xr.2, xi.2⟩
    refine ⟨⟨z, hz_mem⟩, ?_⟩
    dsimp only
    rw [one_smul]
    apply WithLp.ofLp_injective 2
    apply TauCeti.Complexification.ext
    · rw [WithLp.ofLp_sub, TauCeti.Complexification.sub_re, WithLp.ofLp_toLp,
        LinearPMap.complexifyL2_apply_re]
      exact hxr
    · rw [WithLp.ofLp_sub, TauCeti.Complexification.sub_im, WithLp.ofLp_toLp,
        LinearPMap.complexifyL2_apply_im]
      exact hxi
  have hres1 : (1 : ℂ) ∈ G.resolventSet :=
    LinearPMap.mem_resolventSet_of_surjective_of_norm_le hsurj1 one_pos (fun x ↦ by
      simpa using degenerateOp_complexifyL2_norm_le ha (z := (1 : ℂ)) (by simp) x)
  have hbound : ∃ M : ℝ, ∀ z : ℂ, z ∈ G.resolventSet → (0 : ℝ) < z.re →
      ‖z • G.resolvent z‖ ≤ M := by
    refine ⟨1, fun z hz hre ↦ ?_⟩
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr (fun h0 ↦ by simp [h0] at hre)
    have hR := LinearPMap.isResolventAt_resolvent hz
    have hnorm := hR.norm_le_inv hz_pos (degenerateOp_complexifyL2_norm_le ha hre)
    rw [norm_smul]
    calc ‖z‖ * ‖G.resolvent z‖ ≤ ‖z‖ * ‖z‖⁻¹ := mul_le_mul_of_nonneg_left hnorm hz_pos.le
      _ = 1 := mul_inv_cancel₀ hz_pos.ne'
  obtain ⟨S', hS', han, hgen⟩ := by
    open TauCeti.Semigroups.StronglyContinuousSemigroup in
    exact exists_stronglyContinuousSemigroup_isAnalyticSemigroup_of_mem_resolventSet_re_gt
      hdense le_rfl hres1 (by simp) hbound
  have hgen_real : S.complexifyL2.generator = S'.generator := by
    rw [TauCeti.Semigroups.StronglyContinuousSemigroup.complexifyL2_generator,
      degenerateSemigroup_generator]
    change G.restrictScalars ℝ = S'.generator
    rw [← hgen,
      ← TauCeti.Semigroups.StronglyContinuousSemigroup.complexGenerator_restrictScalars S' hS']
  have hSeq : S.complexifyL2 = S' :=
    TauCeti.Semigroups.StronglyContinuousSemigroup.eq_of_generator_eq hgen_real
  subst hSeq
  exact han

/-- Positive-time parabolic smoothing: for `t > 0`, `S(t) f ∈ D(A) = H^2_{1/a}(0,1)`. -/
theorem degenerateSemigroup_mem_h2InvWeight {a : ℝ → ℝ} (ha : IsDegenerateWeight a)
    {t : ℝ} (ht : 0 < t) (f : L2InvWeight a) :
    (degenerateSemigroup ha).toStronglyContinuousSemigroup.realOperator t f ∈
      (degenerateOp ha).domain := by
  let S := (degenerateSemigroup ha).toStronglyContinuousSemigroup
  obtain ⟨r, hr⟩ :=
    (TauCeti.Semigroups.StronglyContinuousSemigroup.isAnalyticSemigroup_iff
      S.complexifyL2 S.isComplexLinear_complexifyL2).mp (degenerateSemigroup_isAnalytic ha)
  have hmem := hr.realOperator_mem_complexDomain ht
    (WithLp.toLp 2 (TauCeti.Complexification.ofReal f))
  rw [S.complexifyL2.complexGenerator_expShift S.isComplexLinear_complexifyL2 r,
    LinearPMap.subScalar_domain,
    TauCeti.Semigroups.StronglyContinuousSemigroup.complexGenerator_complexifyL2,
    degenerateSemigroup_generator,
    TauCeti.Semigroups.StronglyContinuousSemigroup.expShift_realOperator_apply_of_nonneg
      _ r t ht.le,
    TauCeti.Semigroups.StronglyContinuousSemigroup.complexifyL2_realOperator,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.complexifyL2_toLp_ofReal]
    at hmem
  have hsmul : Real.exp (r * t) • (Real.exp (-(r * t)) •
      WithLp.toLp 2 (TauCeti.Complexification.ofReal (S.realOperator t f))) ∈
      (degenerateOp ha).complexifyL2.domain :=
    ((degenerateOp ha).complexifyL2.domain.restrictScalars ℝ).smul_mem (Real.exp (r * t)) hmem
  have hcancel : Real.exp (r * t) • (Real.exp (-(r * t)) •
      WithLp.toLp 2 (TauCeti.Complexification.ofReal (S.realOperator t f))) =
      WithLp.toLp 2 (TauCeti.Complexification.ofReal (S.realOperator t f)) := by
    rw [smul_smul, Real.exp_neg, mul_inv_cancel₀ (Real.exp_pos _).ne', one_smul]
  rw [hcancel, (degenerateOp ha).mem_complexifyL2_domain] at hsmul
  have hre := hsmul.1
  rwa [WithLp.ofLp_toLp, TauCeti.Complexification.ofReal_re] at hre

/-- Canonical `H2InvWeight a` element representing `S(t) f` for `t > 0`. -/
def degenerateSemigroupH2 {a : ℝ → ℝ} (ha : IsDegenerateWeight a) {t : ℝ} (ht : 0 < t)
    (f : L2InvWeight a) : H2InvWeight a :=
  h2InvWeightOfMemDegenerateOpDomain
    ⟨(degenerateSemigroup ha).toStronglyContinuousSemigroup.realOperator t f,
      degenerateSemigroup_mem_h2InvWeight ha ht f⟩

/-- Canonical `H1InvWeight a` element representing `S(t) f` for `t > 0`. -/
def degenerateSemigroupH1 {a : ℝ → ℝ} (ha : IsDegenerateWeight a) {t : ℝ} (ht : 0 < t)
    (f : L2InvWeight a) : H1InvWeight a :=
  (degenerateSemigroupH2 ha ht f).toH1Inv

theorem degenerateSemigroupH2_def {a : ℝ → ℝ} (ha : IsDegenerateWeight a) {t : ℝ} (ht : 0 < t)
    (f : L2InvWeight a) :
    degenerateSemigroupH2 ha ht f =
      h2InvWeightOfMemDegenerateOpDomain
        ⟨(degenerateSemigroup ha).toStronglyContinuousSemigroup.realOperator t f,
          degenerateSemigroup_mem_h2InvWeight ha ht f⟩ := by
  unfold degenerateSemigroupH2; rfl

theorem degenerateSemigroupH1_def {a : ℝ → ℝ} (ha : IsDegenerateWeight a) {t : ℝ} (ht : 0 < t)
    (f : L2InvWeight a) :
    degenerateSemigroupH1 ha ht f = (degenerateSemigroupH2 ha ht f).toH1Inv := by
  unfold degenerateSemigroupH1; rfl

@[simp]
theorem degenerateSemigroupH2_toL2Inv {a : ℝ → ℝ} (ha : IsDegenerateWeight a) {t : ℝ} (ht : 0 < t)
    (f : L2InvWeight a) :
    (degenerateSemigroupH2 ha ht f).toL2Inv =
      (degenerateSemigroup ha).toStronglyContinuousSemigroup.realOperator t f := by
  simp only [degenerateSemigroupH2_def, h2InvWeightOfMemDegenerateOpDomain_toL2Inv]

@[simp]
theorem degenerateSemigroupH1_toL2Inv {a : ℝ → ℝ} (ha : IsDegenerateWeight a) {t : ℝ} (ht : 0 < t)
    (f : L2InvWeight a) :
    (degenerateSemigroupH1 ha ht f).toL2Inv =
      (degenerateSemigroup ha).toStronglyContinuousSemigroup.realOperator t f := by
  rw [degenerateSemigroupH1_def, ← H2InvWeight.toL2Inv_eq, degenerateSemigroupH2_toL2Inv]

theorem degenerateSemigroup_aSecondDeriv_comm {a : ℝ → ℝ} (ha : IsDegenerateWeight a)
    {t : ℝ} (ht : 0 < t) (u : H2InvWeight a) :
    (degenerateSemigroupH2 ha ht u.toL2Inv).aSecondDeriv =
      (degenerateSemigroup ha).toStronglyContinuousSemigroup.realOperator t u.aSecondDeriv := by
  let S := (degenerateSemigroup ha).toStronglyContinuousSemigroup
  have hu_dom : u.toL2Inv ∈ S.domain := by
    rw [← S.generator_domain, degenerateSemigroup_generator]
    exact u.toL2Inv_mem_degenerateOp_domain ha
  have hcomm := S.realOperator_generator_map (s := t) ⟨u.toL2Inv, hu_dom⟩
  have h1 : (degenerateSemigroupH2 ha ht u.toL2Inv).aSecondDeriv =
      S.generator ⟨S.realOperator t u.toL2Inv,
        by rw [S.generator_domain]; exact S.realOperator_mem_domain hu_dom⟩ := by
    have hgen := degenerateSemigroup_generator ha
    have hmem : S.realOperator t u.toL2Inv ∈ (degenerateOp ha).domain :=
      degenerateSemigroup_mem_h2InvWeight ha ht u.toL2Inv
    change (h2InvWeightOfMemDegenerateOpDomain ⟨S.realOperator t u.toL2Inv, hmem⟩).aSecondDeriv = _
    rw [← degenerateOp_apply_domain ⟨S.realOperator t u.toL2Inv, hmem⟩]
    exact ((LinearPMap.ext_iff.mp hgen).2 (x := S.realOperator t u.toL2Inv)
      (hf := _) (hg := hmem)).symm
  have h2 : S.generator ⟨u.toL2Inv, by rw [S.generator_domain]; exact hu_dom⟩ = u.aSecondDeriv := by
    have hgen := degenerateSemigroup_generator ha
    have hmem := u.toL2Inv_mem_degenerateOp_domain ha
    exact ((LinearPMap.ext_iff.mp hgen).2 (x := u.toL2Inv)
      (hf := _) (hg := hmem)).trans (degenerateOp_apply ha u hmem)
  rw [h1]
  exact hcomm.trans (congrArg (S.realOperator t) h2)

/-- For every `t ≥ 0`, the semigroup operator `S(t)` is self-adjoint on $L^2_{1/a}(0,1)$. -/
theorem degenerateSemigroup_isSelfAdjoint {a : ℝ → ℝ} (ha : IsDegenerateWeight a)
    {t : ℝ} (ht : 0 ≤ t) :
    IsSelfAdjoint ((degenerateSemigroup ha).toStronglyContinuousSemigroup.realOperator t) := by
  let S := (degenerateSemigroup ha).toStronglyContinuousSemigroup
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  have hdom : ∀ x ∈ S.domain, ∀ y ∈ S.domain,
      ⟪S.realOperator t x, y⟫_ℝ = ⟪x, S.realOperator t y⟫_ℝ := by
    intro x hx y hy
    rcases ht.eq_or_lt with rfl | htpos
    · simp
    · let φ : ℝ → ℝ := fun s ↦ ⟪S.realOperator s x, S.realOperator (t - s) y⟫_ℝ
      have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivWithinAt φ 0 (Set.Icc (0 : ℝ) t) s := by
        intro s hs
        have hd1 : HasDerivWithinAt (fun r ↦ S.realOperator r x)
            (S.generator ⟨S.realOperator s x,
              by rw [S.generator_domain]; exact S.realOperator_mem_domain hx⟩)
            (Set.Icc 0 t) s :=
          (S.realOperator_hasDerivWithinAt_Ici ⟨x, hx⟩ hs.1).mono
            (fun r hr ↦ hr.1)
        have hd2_base : HasDerivWithinAt (fun u ↦ S.realOperator u y)
            (S.generator ⟨S.realOperator (t - s) y,
              by rw [S.generator_domain]; exact S.realOperator_mem_domain hy⟩)
            (Set.Ici 0) (t - s) :=
          S.realOperator_hasDerivWithinAt_Ici ⟨y, hy⟩ (sub_nonneg.mpr hs.2)
        have hsub_deriv : HasDerivWithinAt (fun r ↦ t - r) (-1) (Set.Icc 0 t) s := by
          simpa using ((hasDerivAt_id s).const_sub t).hasDerivWithinAt
        have hd2 : HasDerivWithinAt (fun r ↦ S.realOperator (t - r) y)
            (-S.generator ⟨S.realOperator (t - s) y,
              by rw [S.generator_domain]; exact S.realOperator_mem_domain hy⟩)
            (Set.Icc 0 t) s := by
          have hc := hd2_base.scomp s hsub_deriv (fun r hr ↦ Set.mem_Ici.mpr (sub_nonneg.mpr hr.2))
          simpa [Function.comp_def] using hc
        have hinner := hd1.inner ℝ hd2
        have hzero :
            ⟪S.realOperator s x,
                -S.generator ⟨S.realOperator (t - s) y,
                  by rw [S.generator_domain]; exact S.realOperator_mem_domain hy⟩⟫_ℝ +
              ⟪S.generator ⟨S.realOperator s x,
                  by rw [S.generator_domain]; exact S.realOperator_mem_domain hx⟩,
                S.realOperator (t - s) y⟫_ℝ = 0 := by
          have hmx : S.realOperator s x ∈ (degenerateOp ha).domain := by
            rw [← degenerateSemigroup_generator ha, S.generator_domain]
            exact S.realOperator_mem_domain hx
          have hmy : S.realOperator (t - s) y ∈ (degenerateOp ha).domain := by
            rw [← degenerateSemigroup_generator ha, S.generator_domain]
            exact S.realOperator_mem_domain hy
          have hgx : S.generator ⟨S.realOperator s x,
                by rw [S.generator_domain]; exact S.realOperator_mem_domain hx⟩ =
              degenerateOp ha ⟨S.realOperator s x, hmx⟩ :=
            (LinearPMap.ext_iff.mp (degenerateSemigroup_generator ha)).2
              (x := S.realOperator s x) (hf := _) (hg := hmx)
          have hgy : S.generator ⟨S.realOperator (t - s) y,
                by rw [S.generator_domain]; exact S.realOperator_mem_domain hy⟩ =
              degenerateOp ha ⟨S.realOperator (t - s) y, hmy⟩ :=
            (LinearPMap.ext_iff.mp (degenerateSemigroup_generator ha)).2
              (x := S.realOperator (t - s) y) (hf := _) (hg := hmy)
          rw [hgx, hgy, inner_neg_right,
            ← degenerateOp_isFormalAdjoint ha ⟨S.realOperator s x, hmx⟩
              ⟨S.realOperator (t - s) y, hmy⟩]
          ring
        rwa [hzero] at hinner
      have hcont : ContinuousOn φ (Set.Icc 0 t) :=
        fun s hs ↦ (hderiv s hs).continuousWithinAt
      have hconst := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht hcont
        (fun s hs ↦ ((hderiv s (Ioo_subset_Icc_self hs)).hasDerivAt
          (Icc_mem_nhds hs.1 hs.2)).hasDerivWithinAt)
        intervalIntegrable_const
      rw [intervalIntegral.integral_zero] at hconst
      have heq : φ t = φ 0 := eq_of_sub_eq_zero hconst.symm
      simpa only [φ, sub_self, sub_zero, S.realOperator_zero_apply] using heq
  have h1 : ∀ y ∈ S.domain, ∀ x : L2InvWeight a,
      ⟪S.realOperator t x, y⟫_ℝ = ⟪x, S.realOperator t y⟫_ℝ := by
    intro y hy x
    have hcont1 : Continuous fun z : L2InvWeight a ↦ ⟪S.realOperator t z, y⟫_ℝ :=
      ((S.realOperator t).continuous.inner continuous_const)
    have hcont2 : Continuous fun z : L2InvWeight a ↦ ⟪z, S.realOperator t y⟫_ℝ :=
      (continuous_id.inner continuous_const)
    exact (isClosed_eq hcont1 hcont2).closure_subset_iff.mpr (fun z hz ↦ hdom z hz y hy)
      (S.dense_domain x)
  intro x y
  have hcont1 : Continuous fun z : L2InvWeight a ↦ ⟪S.realOperator t x, z⟫_ℝ :=
    (continuous_const.inner continuous_id)
  have hcont2 : Continuous fun z : L2InvWeight a ↦ ⟪x, S.realOperator t z⟫_ℝ :=
    (continuous_const.inner (S.realOperator t).continuous)
  exact (isClosed_eq hcont1 hcont2).closure_subset_iff.mpr (fun z hz ↦ h1 z hz x)
    (S.dense_domain y)

end SemigroupGeneration

end Papers.arxiv_2603_09509
