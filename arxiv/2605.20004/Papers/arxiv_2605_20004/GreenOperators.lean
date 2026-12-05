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
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Papers.arxiv_2605_20004.BoundaryAndExpectation
public import Papers.arxiv_2605_20004.CoefficientClasses
public import TauCeti.Analysis.PDE.DirichletProblem
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.PDE.DirichletProblem.ContinuousDependence
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
/-!
# Dirichlet Green's Operators, Resolvent Expansions, and Averaged Green Rigidity

Deterministic and averaged Dirichlet Green's operators for Schrödinger potentials and isotropic
conductivities in Lean with standard axioms for Cătălin I. Cârstea, *"A note on several inverse
problems with generally random coefficients"* (`arXiv:2605.20004`).

## Main declarations

* `schrodingerGreenW1p0`, `schrodingerGreen`, `laplacianGreen`, `schrodingerGreen_sub_eq`,
  `schrodingerGreen_secondOrder_eq`, `schrodingerGreen_finiteExpansion_eq`,
  `schrodingerTestForcing`, `schrodingerGreen_testFunction`, `SmoothNonnegPotential.greenOp`:
  deterministic Schrödinger Green operators, resolvent identities, and test-function action.
* `hasWeakHilbertExpectation_schrodingerGreen`, `averagedSchrodingerGreen`,
  `averagedSchrodingerGreen_jensen_le`, `averagedSchrodingerGreen_eq_iff_ae_eq`: expected Green
  operator and operator Jensen rigidity.
* `conductivityGreenW1p0`, `conductivityGreen`, `SmoothPosConductivity.greenOp`,
  `SmoothPosConductivity.greenOp_posSMul`, `averagedConductivityGreen`,
  `averagedConductivityGreen_posSMul_eq_harmonicMean`: conductivity Green operators, scaling, and
  random scalar-multiple harmonic-mean identity.

## Source correspondence

* `\label{sec:Schrodinger-setup}`: `schrodingerGreenW1p0`, `schrodingerGreen`,
  `isSelfAdjoint_schrodingerGreen`, `inner_schrodingerGreen_self_pos`, `schrodingerGreen_injective`,
  `schrodingerTestForcing`, `schrodingerGreen_testFunction`, `SmoothNonnegPotential.greenOp`.
* `\label{prop:averaged-G-well-defined}`: `exists_schrodingerGreen_norm_bound`,
  `SmoothNonnegPotential.continuous_greenOp`, `hasWeakHilbertExpectation_schrodingerGreen`,
  `averagedSchrodingerGreen`, `isSelfAdjoint_averagedSchrodingerGreen`,
  `inner_averagedSchrodingerGreen_self_nonneg`.
* `\label{prop:Green-Jensen}`, `\label{eq:second-order-resolvent}`:
  `schrodingerGreen_secondOrder_eq`, `averagedSchrodingerGreen_jensen_le`,
  `averagedSchrodingerGreen_eq_iff_ae_eq`.
* `\label{eq:finite-resolvent-expansion}`: `laplacianGreen`, `schrodingerGreen_finiteExpansion_eq`.
* `\label{app:conductivity-DN-counterexamples}`: `conductivityGreenW1p0`, `conductivityGreen`,
  `isSelfAdjoint_conductivityGreen`, `conductivityGreen_injective`, `SmoothPosConductivity.greenOp`,
  `SmoothPosConductivity.greenOp_posSMul`.
* `\label{sec:conductivity-Green}`: `SmoothPosConductivity.continuous_greenOp`,
  `hasWeakHilbertExpectation_conductivityGreen`, `averagedConductivityGreen`,
  `isUniformlyBoundedConductivity_posSMul`, `harmonicMeanConductivity_posSMul_eq`,
  `averagedConductivityGreen_posSMul_eq_smul`, `averagedConductivityGreen_posSMul_eq_harmonicMean`.

## Formalization Notes

None.
-/
public section
noncomputable section
namespace Papers.arxiv_2605_20004
open Bornology ContinuousLinearMap Filter InnerProductSpace Laplacian
open Function (Injective)
open MeasureTheory Metric Set TopologicalSpace Topology TauCeti TauCeti.PDE
open scoped Distributions ENNReal Gradient InnerProductSpace Matrix NNReal
attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace
private local instance (priority := 2000) instNormedSpaceW1p0 {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} : NormedSpace ℝ (W1p0 volume Ω 2) :=
  W1p0.instInnerProductSpace.toNormedSpace
local notation:max "Euc " n:max => EuclideanSpace ℝ (Fin n)
local notation:max "Ωs " Ω:max => SetLike.coe Ω
local notation:max "cl " Ω:max => closure (SetLike.coe Ω)
local notation:max "Bd " Ω:max => IsBounded (SetLike.coe Ω)
local notation:max "νΩ " Ω:max => volume.restrict (SetLike.coe Ω)
local notation:max "H10 " Ω:max => W1p0 volume Ω 2
local notation:max "H1 " Ω:max => W1p volume Ω 2
local notation:max "CLM2 " Ω:max => L2Space Ω →L[ℝ] L2Space Ω
local notation:max "CLM10 " Ω:max => L2Space Ω →L[ℝ] W1p0 volume Ω 2
local notation:max "IdM " n:max => (1 : Matrix (Fin n) (Fin n) ℝ)
local notation:max "evAll " h:max => Eventually.of_forall h
local notation:max "SOC " Ω:max => SmoothOnClosure Ω
local notation:max "SNP " Ω:max => SmoothNonnegPotential Ω
local notation:max "SPC " Ω:max => SmoothPosConductivity Ω
local notation:max "UCNBP " hΩ:max μ:max q:max => IsUniformlyCNBoundedPotential hΩ μ q
local notation:max "UBC " hΩ:max μ:max γ:max => IsUniformlyBoundedConductivity hΩ μ γ
local notation:max "qMem " hΩ:max q:max =>
  SmoothNonnegPotential.memLp_top_eval_of_isBounded hΩ q volume
local notation:max "qNN " q:max => evAll (SmoothNonnegPotential.eval_nonneg q)
local notation:max "γMem " hΩ:max γ:max =>
  SmoothPosConductivity.memLp_top_eval_of_isBounded hΩ γ volume
local notation:max "mQ " hΩ:max hq:max => meanSmoothNonnegPotential hΩ hq
local notation:max "MemTop " Ω:max f:max => MemLp f ⊤ (νΩ Ω)
local notation:max "NNae " Ω:max q:max => ∀ᵐ x ∂νΩ Ω, 0 ≤ q x
local notation:max "PosAE " Ω:max γ:max => ∃ c₀ > (0 : ℝ), ∀ᵐ x ∂νΩ Ω, c₀ ≤ γ x
local notation:max "tLp " φ:max => testFunctionLp (mu := volume) 2 φ
/-! ### 1. Zero-Drift Elliptic Coercivity and Hilbert-Space Helpers -/
private lemma injective_of_inner_self_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {T : H →L[ℝ] H} (h0 : ∀ f, ⟪T f, f⟫_ℝ = 0 → f = 0) : Injective T :=
  fun f₁ f₂ h ↦ sub_eq_zero.mp <| h0 (f₁ - f₂) <| by rw [map_sub, h, sub_self, inner_zero_left]
private structure ZdPkg {n : ℕ} (Ω : Opens (Euc n)) (a : Euc n → Matrix (Fin n) (Fin n) ℝ)
    (c : Euc n → ℝ) (C : ℝ) : Prop where
  symm : ∀ᵐ x ∂νΩ Ω, (a x).IsSymm
  mem : MemTop Ω (fun x ↦ energyIntegrand (a x) ((0 : Euc n → Euc n) x) (c x))
  pos : 0 < C
  lo : ∀ w : H10 Ω, C * ‖w‖ ^ 2 ≤ energyFormH1 a 0 c (w : H1 Ω) (w : H1 Ω)
section ZdGreen
variable {n : ℕ} {Ω : Opens (Euc n)} {a : Euc n → Matrix (Fin n) (Fin n) ℝ} {c : Euc n → ℝ} {C : ℝ}
private lemma coe_sub_w1p0 (u₁ u₂ : H10 Ω) : ((u₁ - u₂ : H10 Ω) : H1 Ω) = (u₁ : H1 Ω) - u₂ :=
  Subtype.ext rfl
private lemma coe_smul_w1p0 (r : ℝ) (u : H10 Ω) : ((r • u : H10 Ω) : H1 Ω) = r • (u : H1 Ω) :=
  Subtype.ext rfl
private lemma spc_pos (γ : SPC Ω) : PosAE Ω γ.eval :=
  ⟨γ.exists_pos_lower.choose, γ.exists_pos_lower.choose_spec.1, γ.ae_lower_eval volume⟩
private lemma isFinite_νΩ (hΩ : Bd Ω) : IsFiniteMeasure (νΩ Ω) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.measure_lt_top⟩
private lemma isWeakSol_iff {b : Euc n → Euc n} {f : L2Space Ω} {u : H10 Ω} :
    IsWeakSolutionDirichlet a b c f u ↔
      ∀ v : H10 Ω, energyFormH1 a b c (u : H1 Ω) (v : H1 Ω) = dirichletForcing f v := by
  simp only [isWeakSolutionDirichlet_iff, dirichletForcing_apply_eq_setIntegral]
private lemma forcing_eq_inner (f : L2Space Ω) (v : H10 Ω) :
    dirichletForcing f v = ⟪f, W1p0.valueL v⟫_ℝ := by
  rw [dirichletForcing_apply, W1p0.valueL_apply (p := 2)]
private def dirichletForcingL (Ω : Opens (Euc n)) : L2Space Ω →L[ℝ] StrongDual ℝ (H10 Ω) :=
  LinearMap.mkContinuous
    { toFun := dirichletForcing (mu := volume) (Omega := Ω)
      map_add' := fun f₁ f₂ ↦ by
        ext v; simp [inner_add_left]
      map_smul' := fun r f ↦ by
        ext v; simp [inner_smul_left] } 1 fun f ↦
    (norm_dirichletForcing_le (ι := Fin n) (mu := volume) (Omega := Ω) f).trans_eq (one_mul _).symm
private lemma dirichletForcingL_apply (f : L2Space Ω) :
    dirichletForcingL Ω f = dirichletForcing f := rfl
private def ZdPkg.w1p0 (P : ZdPkg Ω a c C) : CLM10 Ω :=
  (isCoercive_energyFormH1L0 P.mem P.pos P.lo).solutionOfFunctional.comp (dirichletForcingL Ω)
private def ZdPkg.op (P : ZdPkg Ω a c C) : CLM2 Ω :=
  (W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)).comp P.w1p0
private lemma ZdPkg.sol (P : ZdPkg Ω a c C) (f : L2Space Ω) :
    IsWeakSolutionDirichlet a 0 c f (P.w1p0 f) :=
  isWeakSol_iff.mpr fun v ↦ by
    change energyFormH1 a 0 c
      (((isCoercive_energyFormH1L0 P.mem P.pos P.lo).solutionOfFunctional
        (dirichletForcing f) : H10 Ω) : H1 Ω) (v : H1 Ω) = dirichletForcing f v
    rw [← energyFormH1L0_apply P.mem]
    exact (isCoercive_energyFormH1L0 P.mem P.pos P.lo).apply_solutionOfFunctional_eq _ v
private lemma ZdPkg.eq_w1p0 (P : ZdPkg Ω a c C) {f : L2Space Ω} {u : H10 Ω}
    (hu : IsWeakSolutionDirichlet a 0 c f u) : u = P.w1p0 f := by
  change u = (isCoercive_energyFormH1L0 P.mem P.pos P.lo).solutionOfFunctional (dirichletForcing f)
  exact (isCoercive_energyFormH1L0 P.mem P.pos P.lo).eq_solutionOfFunctional fun v ↦
    (energyFormH1L0_apply P.mem u v).trans (hu.energyFormH1_eq_dirichletForcing v)
private lemma ZdPkg.inner_left (P : ZdPkg Ω a c C) (f g : L2Space Ω) : ⟪P.op f, g⟫_ℝ = ⟪f, P.op g⟫_ℝ
    := (real_inner_comm g (W1p0.valueL (p := 2) (P.w1p0 f))).trans <|
  (forcing_eq_inner g _).symm.trans <| ((P.sol g).energyFormH1_eq_dirichletForcing _).symm.trans <|
    (energyFormH1_comm_of_isSymm_ae P.symm _ _).trans <|
      ((P.sol f).energyFormH1_eq_dirichletForcing _).trans (forcing_eq_inner f _)
private lemma ZdPkg.self (P : ZdPkg Ω a c C) (f : L2Space Ω) :
    ⟪P.op f, f⟫_ℝ = energyFormH1 a 0 c (P.w1p0 f : H1 Ω) (P.w1p0 f : H1 Ω) :=
  (P.inner_left f f).trans <| (forcing_eq_inner f _).symm.trans
    ((P.sol f).energyFormH1_eq_dirichletForcing _).symm
private lemma ZdPkg.nonneg (P : ZdPkg Ω a c C) (f : L2Space Ω) : 0 ≤ ⟪P.op f, f⟫_ℝ :=
  ((isCoercive_energyFormH1L0 P.mem P.pos P.lo).apply_self_nonneg _).trans_eq <|
    (energyFormH1L0_apply P.mem _ _).trans (P.self f).symm
private lemma ZdPkg.eq_zero_iff (P : ZdPkg Ω a c C) (f : L2Space Ω) : ⟪P.op f, f⟫_ℝ = 0 ↔ f = 0 :=
  ⟨fun h0 ↦ by
    have hu0 : P.w1p0 f = 0 := norm_eq_zero.mp <| sq_eq_zero_iff.mp <| le_antisymm
      (nonpos_of_mul_nonpos_right ((P.lo _).trans_eq ((P.self f).symm.trans h0)) P.pos)
      (sq_nonneg _)
    have heq : (innerSL ℝ f : L2Space Ω → ℝ) ∘ W1p0.valueL (mu := volume) (Omega := Ω) (p := 2) =
        0 := funext fun v ↦
      (forcing_eq_inner f v).symm.trans <| ((P.sol f).energyFormH1_eq_dirichletForcing v).symm.trans
        <| by rw [hu0, Submodule.coe_zero, energyFormH1_zero_left]; rfl
    exact inner_self_eq_zero.mp <| congrFun ((W1p0.denseRange_valueL_two (mu := volume)
      (Omega := Ω)).equalizer (innerSL ℝ f).continuous continuous_const heq) f,
    fun hf ↦ by simp [hf]⟩
private lemma zdGreen_norm_bounds (hC : 0 < C)
    (hlo : ∀ w : H10 Ω, C * ‖w‖ ^ 2 ≤ energyFormH1 a 0 c (w : H1 Ω) (w : H1 Ω)) (S : CLM10 Ω)
    (hsol : ∀ f : L2Space Ω, IsWeakSolutionDirichlet a 0 c f (S f)) :
    ‖S‖ ≤ 1 / C ∧ ‖(W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)).comp S‖ ≤ 1 / C := by
  have hpt : ∀ f : L2Space Ω, ‖S f‖ ≤ (1 / C) * ‖f‖ := fun f ↦
    (norm_le_of_isWeakSolutionDirichlet hC hlo (hsol f)).trans_eq (one_div_mul_eq_div C ‖f‖).symm
  refine ⟨opNorm_le_bound _ (div_pos one_pos hC).le hpt, opNorm_le_bound _ (div_pos one_pos hC).le
    fun f ↦ (by rw [comp_apply, W1p0.valueL_apply (p := 2)] :
      ‖((W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)).comp S) f‖ =
        ‖W1p.value (S f : H1 Ω)‖).trans_le
        ((W1p.norm_value_le _).trans ((Submodule.norm_coe (S f)).trans_le (hpt f)))⟩
private def poincareConst (hΩ : Bd Ω) : ℝ := 2 * (hΩ.subset_ball_lt 0 (0 : Euc n)).choose
private lemma poincareDenom_pos (hΩ : Bd Ω) : 0 < poincareConst hΩ ^ 2 + 1 := by
  have hp : 0 < poincareConst hΩ := mul_pos two_pos (hΩ.subset_ball_lt 0 (0 : Euc n)).choose_spec.1
  positivity
private lemma ae_norm_le_eLpNorm {α : Euc n → ℝ} (hα : MemTop Ω α) :
    ∀ᵐ x ∂νΩ Ω, ‖α x‖ ≤ (eLpNorm α ⊤ (νΩ Ω)).toReal := by
  have htop : eLpNormEssSup α (νΩ Ω) ≠ ∞ := by
    simpa only [eLpNorm_exponent_top hα.aestronglyMeasurable] using hα.eLpNorm_ne_top
  exact (ae_le_eLpNormEssSup (f := α) (μ := νΩ Ω)).mono fun x hx ↦ by
    rw [← toReal_eNorm, eLpNorm_exponent_top hα.aestronglyMeasurable]
    exact (ENNReal.toReal_le_toReal eNorm_ne_top htop).2 hx
private lemma memLp_scalar_energy {α q : Euc n → ℝ} (hα : MemTop Ω α) (hq : MemTop Ω q) :
    MemTop Ω (fun x ↦ energyIntegrand (α x • IdM n) ((0 : Euc n → Euc n) x) (q x)) := by
  refine memLp_top_of_bound (aestronglyMeasurable_energyIntegrand
    (hα.aestronglyMeasurable.smul_const (IdM n)) (aestronglyMeasurable_const (b := (0 : Euc n)))
    hq.aestronglyMeasurable) ((eLpNorm α ⊤ (νΩ Ω)).toReal + 0 + (eLpNorm q ⊤ (νΩ Ω)).toReal) ?_
  filter_upwards [ae_norm_le_eLpNorm hα, ae_norm_le_eLpNorm hq] with x hαx hqx
  exact opNorm_energyIntegrand_le_of_bounds ENNReal.toReal_nonneg
    (abs_dotProduct_smul_one_mulVec_le_of_abs_le (by simpa [Real.norm_eq_abs] using hαx)) (by simp)
    hqx
private lemma memLp_schrod {q : Euc n → ℝ} (hq : MemTop Ω q) : MemTop Ω
    (fun x ↦ energyIntegrand ((fun _ : Euc n ↦ IdM n) x) ((0 : Euc n → Euc n) x) (q x)) := by
  simpa only [one_smul] using memLp_scalar_energy (memLp_top_const (1 : ℝ)) hq
private lemma memLp_cond {γ : Euc n → ℝ} (hγ : MemTop Ω γ) : MemTop Ω
    (fun x ↦ energyIntegrand (γ x • IdM n) ((0 : Euc n → Euc n) x) ((0 : Euc n → ℝ) x)) :=
  memLp_scalar_energy hγ MemLp.zero
private lemma continuous_of_cNorm_squeeze {α E : Type*} [TopologicalSpace α]
    [SeminormedAddCommGroup E] (toS : α → SOC Ω) (htoS : Continuous toS) (hΩ : Bd Ω) (F : α → E)
    (hb : ∀ a₀, ∃ K δ : ℝ, 0 < δ ∧ ∀ x, (toS x - toS a₀).cNorm hΩ 0 < δ →
      ‖F x - F a₀‖ ≤ K * (toS x - toS a₀).cNorm hΩ 0) : Continuous F := by
  rw [continuous_iff_continuousAt]; intro a₀; rcases hb a₀ with ⟨K, δ, hδ, hK⟩
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hc : Continuous fun x ↦ (toS x - toS a₀).cNorm hΩ 0 :=
    (SmoothOnClosure.continuous_cNorm hΩ 0).comp (htoS.sub continuous_const)
  have h0 : (0 : SOC Ω).cNorm hΩ 0 = 0 := by simpa using SmoothOnClosure.cNorm_smul hΩ 0 0 0
  exact squeeze_zero' (evAll fun _ ↦ norm_nonneg _)
    (((hc.tendsto a₀).eventually (gt_mem_nhds (by rwa [sub_self, h0]))).mono hK)
    (by simpa [sub_self, h0, mul_zero] using (hc.tendsto a₀).const_mul K)
end ZdGreen
section CoerciveNeZero
variable {n : ℕ} [NeZero n] {Ω : Opens (Euc n)}
private lemma zeroDrift_coercive_lower (hΩ : Bd Ω) {α q : Euc n → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hα : MemTop Ω α) (hα_lo : ∀ᵐ x ∂νΩ Ω, lam ≤ α x) (hq : MemTop Ω q) (hq_nn : NNae Ω q)
    (w : H10 Ω) : lam / (poincareConst hΩ ^ 2 + 1) * ‖w‖ ^ 2 ≤
      energyFormH1 (fun x ↦ α x • IdM n) 0 q (w : H1 Ω) (w : H1 Ω) := by
  have hp : ‖W1p.value (w : H1 Ω)‖ ≤ poincareConst hΩ * ‖W1p.gradient (w : H1 Ω)‖ := by
    cases n with
    | zero => exact False.elim (‹NeZero 0›.out rfl)
    | succ d =>
      exact W1p.norm_value_le_mul_norm_gradient_of_subset_ball
        (hΩ.subset_ball_lt 0 (0 : Euc (d + 1))).choose_spec.2 w.2
  have hlo : ∀ᵐ x ∂νΩ Ω, ∀ ξ : Euc n, lam * ‖ξ‖ ^ 2 ≤ ξ ⬝ᵥ ((α x • IdM n) *ᵥ ξ) :=
    hα_lo.mono fun _ hx ξ ↦
      ((mul_le_mul_of_nonneg_right hx (sq_nonneg ‖ξ‖)).trans_eq
        (TauCeti.PDE.toQuadraticForm'_smul_one _ ξ).symm).trans_eq
        (Matrix.toQuadraticForm'_apply _ ξ.ofLp)
  have key := integral_mul_norm_snd_sq_le_energyFormIntegral_zero_drift_self (μ := νΩ Ω)
    (a := fun x ↦ α x • IdM n) (c := q) (U := jetField (w : H1 Ω)) hlo hq_nn
    ((integrable_norm_jetField_snd_sq (w : H1 Ω)).const_mul lam)
    (integrable_energyIntegrand_jetField (memLp_scalar_energy hα hq) (w : H1 Ω) (w : H1 Ω))
  rw [energyFormIntegral_def, ← energyFormH1_def, integral_const_mul,
    integral_norm_jetField_snd_sq_eq_norm_gradient_sq (w : H1 Ω)] at key
  have hsq : ‖W1p.value (w : H1 Ω)‖ ^ 2 ≤ poincareConst hΩ ^ 2 * ‖W1p.gradient (w : H1 Ω)‖ ^ 2 := by
    nlinarith [mul_self_le_mul_self (norm_nonneg _) hp]
  have hwn : ‖w‖ ^ 2 = ‖W1p.value (w : H1 Ω)‖ ^ 2 + ‖W1p.gradient (w : H1 Ω)‖ ^ 2 := by
    rw [← Submodule.norm_coe w, W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
  refine le_trans ?_ key; rw [div_mul_eq_mul_div, div_le_iff₀ (poincareDenom_pos hΩ), hwn]
  nlinarith [hlam, hsq]
private lemma schrodPkg (hΩ : Bd Ω) {q : Euc n → ℝ} (hq : MemTop Ω q) (hq_nn : NNae Ω q) :
    ZdPkg Ω (fun _ ↦ 1) q (1 / (poincareConst hΩ ^ 2 + 1)) :=
  ⟨evAll fun _ ↦ Matrix.isSymm_one, memLp_schrod hq, div_pos one_pos (poincareDenom_pos hΩ),
    fun w ↦ by
      simpa only [one_smul] using zeroDrift_coercive_lower (α := fun _ ↦ (1 : ℝ)) hΩ one_pos
        (memLp_top_const (1 : ℝ)) (evAll fun _ ↦ le_rfl) hq hq_nn w⟩
private lemma condPkg (hΩ : Bd Ω) {γ : Euc n → ℝ} (hγ : MemTop Ω γ) (hγ_pos : PosAE Ω γ) :
    ZdPkg Ω (fun x ↦ γ x • IdM n) 0 (hγ_pos.choose / (poincareConst hΩ ^ 2 + 1)) :=
  ⟨evAll fun x ↦ Matrix.isSymm_one.smul (γ x), memLp_cond hγ,
    div_pos hγ_pos.choose_spec.1 (poincareDenom_pos hΩ), zeroDrift_coercive_lower hΩ
      hγ_pos.choose_spec.1 hγ hγ_pos.choose_spec.2 MemLp.zero (evAll fun _ ↦ le_rfl)⟩
end CoerciveNeZero
/-! ### 2. Deterministic Schrödinger Dirichlet Green's Operator and Resolvent Identities -/
/-- Canonical $L^2(\Omega)$ element representing $(-\Delta + q)\varphi$ on $C_c^\infty(\Omega)$. -/
def schrodingerTestForcing {n : ℕ} {Ω : Opens (Euc n)} {q : Euc n → ℝ} (hq : MemTop Ω q)
    (φ : 𝓓(Ω, ℝ)) : L2Space Ω :=
  tLp (-LineDeriv.laplacianCLM ℝ (Euc n) (𝓓(Ω, ℝ)) φ) + mulL2 hq (tLp φ)
theorem schrodingerTestForcing_def {n : ℕ} {Ω : Opens (Euc n)} {q : Euc n → ℝ}
    (hq : MemLp q ⊤ (volume.restrict (SetLike.coe Ω))) (φ : 𝓓(Ω, ℝ)) :
    schrodingerTestForcing hq φ =
      testFunctionLp (mu := volume) 2 (-LineDeriv.laplacianCLM ℝ (Euc n) (𝓓(Ω, ℝ)) φ) +
        mulL2 hq (testFunctionLp (mu := volume) 2 φ) := by rfl
section SchrodingerSingle
variable {n : ℕ} [NeZero n] {Ω : Opens (Euc n)} (hΩ : Bd Ω) {q : Euc n → ℝ} (hq : MemTop Ω q)
  (hq_nn : NNae Ω q)
/-- Schrödinger Dirichlet solution operator $(-\Delta_D + q)^{-1} : L^2(\Omega) \to W_0^{1,2}$. -/
def schrodingerGreenW1p0 (hΩ : Bd Ω) {q : Euc n → ℝ} (hq : MemTop Ω q) (hq_nn : NNae Ω q) : CLM10 Ω
    := (schrodPkg hΩ hq hq_nn).w1p0
/-- Schrödinger Dirichlet Green's operator $G_q = (-\Delta_D + q)^{-1}$ on $L^2(\Omega)$. -/
def schrodingerGreen (hΩ : Bd Ω) {q : Euc n → ℝ} (hq : MemTop Ω q) (hq_nn : NNae Ω q) : CLM2 Ω :=
  (schrodPkg hΩ hq hq_nn).op
local notation:max "sGW" => schrodingerGreenW1p0
local notation:max "sG" => schrodingerGreen
@[simp, grind =] theorem schrodingerGreen_apply (f : L2Space Ω) :
    sG hΩ hq hq_nn f = W1p0.valueL (sGW hΩ hq hq_nn f) := by rfl
theorem isWeakSolutionDirichlet_schrodingerGreenW1p0 (f : L2Space Ω) :
    IsWeakSolutionDirichlet (fun _ ↦ 1) 0 q f (sGW hΩ hq hq_nn f) := (schrodPkg hΩ hq hq_nn).sol f
theorem eq_schrodingerGreenW1p0_of_isWeakSolutionDirichlet {f : L2Space Ω} {u : H10 Ω}
    (hu : IsWeakSolutionDirichlet (fun _ ↦ 1) 0 q f u) : u = sGW hΩ hq hq_nn f :=
  (schrodPkg hΩ hq hq_nn).eq_w1p0 hu
theorem inner_schrodingerGreen_left (f g : L2Space Ω) :
    ⟪sG hΩ hq hq_nn f, g⟫_ℝ = ⟪f, sG hΩ hq hq_nn g⟫_ℝ := (schrodPkg hΩ hq hq_nn).inner_left f g
/-- $G_q$ is self-adjoint on $L^2(\Omega)$. -/
theorem isSelfAdjoint_schrodingerGreen : IsSelfAdjoint (sG hΩ hq hq_nn) :=
  LinearMap.IsSymmetric.isSelfAdjoint (inner_schrodingerGreen_left hΩ hq hq_nn)
theorem inner_schrodingerGreen_self_nonneg (f : L2Space Ω) : 0 ≤ ⟪sG hΩ hq hq_nn f, f⟫_ℝ :=
  (schrodPkg hΩ hq hq_nn).nonneg f
theorem inner_schrodingerGreen_self_eq_zero_iff (f : L2Space Ω) :
    ⟪sG hΩ hq hq_nn f, f⟫_ℝ = 0 ↔ f = 0 := (schrodPkg hΩ hq hq_nn).eq_zero_iff f
/-- Strict positivity $\langle G_q f, f \rangle > 0$ for every $f \ne 0$ in $L^2(\Omega)$. -/
theorem inner_schrodingerGreen_self_pos {f : L2Space Ω} (hf : f ≠ 0) :
    0 < ⟪sG hΩ hq hq_nn f, f⟫_ℝ := (inner_schrodingerGreen_self_nonneg hΩ hq hq_nn f).lt_of_ne'
  (mt (inner_schrodingerGreen_self_eq_zero_iff hΩ hq hq_nn f).mp hf)
/-- `schrodingerGreen` is injective on $L^2(\Omega)$. -/
theorem schrodingerGreen_injective : Injective (sG hΩ hq hq_nn) :=
  injective_of_inner_self_eq_zero fun f ↦ (inner_schrodingerGreen_self_eq_zero_iff hΩ hq hq_nn f).mp
theorem denseRange_schrodingerGreen : DenseRange (sG hΩ hq hq_nn) := by
  let T := sG hΩ hq hq_nn
  have hcoe : ((LinearMap.range (T : L2Space Ω →ₗ[ℝ] L2Space Ω)) : Set (L2Space Ω)) = range T := by
    rw [LinearMap.coe_range, ContinuousLinearMap.coe_coe]
  rw [DenseRange, ← hcoe, Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.topologicalClosure_eq_top_iff, LinearMap.IsSymmetric.orthogonal_range
      (inner_schrodingerGreen_left hΩ hq hq_nn), Submodule.eq_bot_iff]
  exact fun x hx ↦ schrodingerGreen_injective hΩ hq hq_nn (hx.trans (map_zero T).symm)
/-- Uniform operator-norm bound on $G_q$ depending only on $\Omega$ and independent of $q \ge 0$. -/
theorem exists_schrodingerGreen_norm_bound : ∃ C > 0, ∀ {q : Euc n → ℝ} (hq : MemTop Ω q)
    (hq_nn : NNae Ω q), ‖sGW hΩ hq hq_nn‖ ≤ C ∧ ‖sG hΩ hq hq_nn‖ ≤ C := by
  let P := poincareConst hΩ ^ 2 + 1; refine ⟨P, poincareDenom_pos hΩ, fun hq' hq_nn' ↦ ?_⟩
  have hb := zdGreen_norm_bounds (schrodPkg hΩ hq' hq_nn').pos (schrodPkg hΩ hq' hq_nn').lo
    (sGW hΩ hq' hq_nn') (isWeakSolutionDirichlet_schrodingerGreenW1p0 hΩ hq' hq_nn')
  exact ⟨hb.1.trans_eq (one_div_one_div P), hb.2.trans_eq (one_div_one_div P)⟩
/-- Free Dirichlet Laplacian Green's operator $G_0 = (-\Delta_D)^{-1}$ on $L^2(\Omega)$. -/
def laplacianGreen : CLM2 Ω := sG hΩ MemLp.zero (evAll fun _ ↦ le_rfl)
theorem laplacianGreen_def :
    laplacianGreen hΩ = sG hΩ MemLp.zero (Eventually.of_forall fun _ ↦ le_rfl) := by rfl
/-- Action of `schrodingerGreenW1p0` on $(-\Delta + q)\varphi$ for $\varphi \in C_c^\infty$. -/
theorem schrodingerGreenW1p0_testFunction (φ : 𝓓(Ω, ℝ)) : sGW hΩ hq hq_nn
    (schrodingerTestForcing hq φ) =
      ⟨W1p.ofTestFunctionₗ volume Ω 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩ := by
  symm; refine eq_schrodingerGreenW1p0_of_isWeakSolutionDirichlet hΩ hq hq_nn (isWeakSol_iff.mpr
    fun v ↦ ?_)
  let ψ : 𝓓(Ω, ℝ) := -LineDeriv.laplacianCLM ℝ (Euc n) (𝓓(Ω, ℝ)) φ
  have hibp := (W1p.hasWeakFDerivOn (v : H1 Ω)).integral_laplacian_smul_eq_neg_integral_inner φ
  have hL : (∫ x in Ωs Ω, Δ (⇑φ) x • W1p.value (v : H1 Ω) x) =
      ∫ x, Δ (⇑φ) x • W1p.value (v : H1 Ω) x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [← TestFunction.laplacianCLM_apply φ x,
        (LineDeriv.laplacianCLM ℝ (Euc n) (𝓓(Ω, ℝ)) φ).zero_on_compl hx,
        Pi.zero_apply, zero_smul]
  have hR : (∫ x in Ωs Ω, ⟪∇ (⇑φ) x, W1p.gradient (v : H1 Ω) x⟫_ℝ) =
      ∫ x, ⟪∇ (⇑φ) x, W1p.gradient (v : H1 Ω) x⟫_ℝ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [gradient_of_notMem_tsupport fun h ↦ hx (φ.tsupport_subset h), inner_zero_left]
  rw [← hL, ← hR] at hibp
  have hneg := congrArg Neg.neg hibp; rw [neg_neg, ← integral_neg] at hneg
  simp_rw [smul_eq_mul] at hneg
  have h1 : ⟪tLp ψ, W1p.value (v : H1 Ω)⟫_ℝ =
      ∫ x in Ωs Ω, ⟪∇ (φ : Euc n → ℝ) x, W1p.gradient (v : H1 Ω) x⟫_ℝ :=
    (L2.inner_def (tLp ψ) (W1p.value (v : H1 Ω))).trans <| (integral_congr_ae
      ((testFunctionLp_apply_ae (mu := volume) 2 ψ).mono fun x hx ↦ by
        simp only [ψ, RCLike.inner_apply, conj_trivial, hx, FunLike.coe_neg, Pi.neg_apply,
          TestFunction.laplacianCLM_apply]
        ring)).trans hneg
  have hg_int : Integrable (fun x ↦ ⟪∇ (φ : Euc n → ℝ) x, W1p.gradient (v : H1 Ω) x⟫_ℝ) (νΩ Ω) :=
    (L2.integrable_inner (gradientTestFunctionLp (mu := volume) 2 φ)
      (W1p.gradient (v : H1 Ω))).congr ((gradientTestFunctionLp_apply_ae (mu := volume) 2 φ).mono
        fun x hx ↦ by dsimp only; rw [hx])
  have hm_int : Integrable (fun x ↦ q x * tLp φ x * W1p.value (v : H1 Ω) x) (νΩ Ω) :=
    (L2.integrable_inner (mulL2 hq (tLp φ)) (W1p.value (v : H1 Ω))).congr
      ((coeFn_mulL2 hq (tLp φ)).mono fun x hx ↦ by
        dsimp only at hx ⊢; rw [RCLike.inner_apply, conj_trivial, hx, mul_comm])
  refine (energyFormH1_def _ _ _ _ _).trans <| (integral_congr_ae ?_).trans <|
    (integral_add hg_int hm_int).trans <| (congrArg₂ (· + ·) h1.symm
      (inner_mulL2_eq_integral hq (tLp φ) (W1p.value (v : H1 Ω))).symm).trans <|
        (inner_add_left _ _ _).symm.trans (dirichletForcing_apply _ v).symm
  exact (gradientTestFunctionLp_apply_ae (mu := volume) 2 φ).mono fun x hgφ ↦ by
    simp only [energyIntegrand_apply, jetField_apply, W1p.value_ofTestFunctionₗ,
      W1p.gradient_ofTestFunctionₗ, hgφ, driftForm_apply, massForm_apply,
      matrixBilinearForm_apply, Matrix.one_mulVec, Pi.zero_apply, WithLp.ofLp_zero,
      dotProduct_zero, zero_mul, add_zero, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
/-- Action of `schrodingerGreen` on $(-\Delta + q)\varphi$ in $L^2(\Omega)$. -/
theorem schrodingerGreen_testFunction (φ : 𝓓(Ω, ℝ)) :
    sG hΩ hq hq_nn (schrodingerTestForcing hq φ) = tLp φ := by
  rw [schrodingerGreen_apply, schrodingerGreenW1p0_testFunction, W1p0.valueL_apply (p := 2),
    W1p.value_ofTestFunctionₗ]
theorem schrodingerGreen_testFunction_ae (φ : 𝓓(Ω, ℝ)) :
    sG hΩ hq hq_nn (schrodingerTestForcing hq φ) =ᵐ[νΩ Ω] φ := by
  rw [schrodingerGreen_testFunction]; exact testFunctionLp_apply_ae (mu := volume) 2 φ
theorem laplacianGreen_testFunction (φ : 𝓓(Ω, ℝ)) :
    laplacianGreen hΩ (tLp (-LineDeriv.laplacianCLM ℝ (Euc n) (𝓓(Ω, ℝ)) φ)) = tLp φ := by
  have hz : schrodingerTestForcing (MemLp.zero : MemTop Ω 0) φ =
      tLp (-LineDeriv.laplacianCLM ℝ (Euc n) (𝓓(Ω, ℝ)) φ) := by
    rw [schrodingerTestForcing, mulL2_zero, zero_apply, add_zero]
  simpa only [laplacianGreen_def, hz] using
    schrodingerGreen_testFunction hΩ MemLp.zero (evAll fun _ ↦ le_rfl) φ
end SchrodingerSingle
section SchrodingerPair
variable {n : ℕ} [NeZero n] {Ω : Opens (Euc n)} (hΩ : Bd Ω) {q₁ q₂ : Euc n → ℝ}
  (hq₁ : MemTop Ω q₁) (hq₁_nn : NNae Ω q₁) (hq₂ : MemTop Ω q₂) (hq₂_nn : NNae Ω q₂)
local notation:max "sGW" => schrodingerGreenW1p0
local notation:max "sG" => schrodingerGreen
/-- **First resolvent identity** on $L^2(\Omega)$. -/
theorem schrodingerGreen_sub_eq (hq₁₂ : MemLp (q₁ - q₂) ⊤ (νΩ Ω) := hq₁.sub hq₂) :
    sG hΩ hq₁ hq₁_nn - sG hΩ hq₂ hq₂_nn =
      -(sG hΩ hq₁ hq₁_nn).comp ((mulL2 hq₁₂).comp (sG hΩ hq₂ hq₂_nn)) := by
  let S₁ := sGW hΩ hq₁ hq₁_nn; let S₂ := sGW hΩ hq₂ hq₂_nn
  have hw : S₁ - S₂ = -S₁.comp ((mulL2 hq₁₂).comp (sG hΩ hq₂ hq₂_nn)) := by
    refine ContinuousLinearMap.ext fun f ↦ ?_
    have hwf : S₂ f - S₁ f = S₁ (mulL2 hq₁₂ (sG hΩ hq₂ hq₂_nn f)) := by
      refine eq_schrodingerGreenW1p0_of_isWeakSolutionDirichlet hΩ hq₁ hq₁_nn (isWeakSol_iff.mpr
        fun v ↦ ?_)
      have hsub := (congrArg (energyFormH1 (fun _ ↦ 1) 0 q₁ · (v : H1 Ω))
        (coe_sub_w1p0 (S₂ f) (S₁ f))).trans
        (energyFormH1_sub_left (memLp_schrod hq₁) (S₂ f : H1 Ω) (v : H1 Ω) (S₁ f))
      have hu := ((isWeakSolutionDirichlet_schrodingerGreenW1p0 hΩ hq₁ hq₁_nn
        f).energyFormH1_eq_dirichletForcing v).trans ((isWeakSolutionDirichlet_schrodingerGreenW1p0
          hΩ hq₂ hq₂_nn f).energyFormH1_eq_dirichletForcing v).symm
      have hforc := (dirichletForcing_apply _ v).trans <|
        (congrArg (⟪mulL2 hq₁₂ ·, W1p.value (v : H1 Ω)⟫_ℝ) ((schrodingerGreen_apply hΩ hq₂ hq₂_nn
          f).trans (W1p0.valueL_apply (p := 2) _))).trans (inner_mulL2_eq_integral hq₁₂ _ _)
      have hint := (energyFormH1_def ((fun _ ↦ IdM n) - fun _ ↦ 1) (0 - 0) (q₁ - q₂) (S₂ f : H1 Ω)
        (v : H1 Ω)).trans <| (integral_congr_ae (evAll fun _ ↦ by
          simp only [S₂, energyIntegrand_apply, jetField_apply, massForm_apply,
            matrixBilinearForm_apply, sub_self, Matrix.zero_mulVec, dotProduct_zero,
            driftForm_apply, Pi.sub_apply, inner_zero_left, zero_mul, zero_add])).trans hforc.symm
      exact hsub.trans <| (congrArg (energyFormH1 (fun _ ↦ 1) 0 q₁ (S₂ f : H1 Ω) (v : H1 Ω) - ·)
        hu).trans <| (energyFormH1_sub (memLp_schrod hq₁) (memLp_schrod hq₂) _ _).symm.trans hint
    exact (sub_apply S₁ S₂ f).trans <| (neg_sub (S₂ f) (S₁ f)).symm.trans <| (congrArg Neg.neg
      hwf).trans (neg_apply (S₁.comp ((mulL2 hq₁₂).comp (sG hΩ hq₂ hq₂_nn))) f).symm
  rw [show sG hΩ hq₁ hq₁_nn - sG hΩ hq₂ hq₂_nn =
    (W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)).comp (S₁ - S₂) from (comp_sub _ S₁ S₂).symm]
  rw [hw, comp_neg, ← comp_assoc]; rfl
private lemma schrodingerGreen_sub_eq_symm (hq₁₂ : MemLp (q₁ - q₂) ⊤ (νΩ Ω) := hq₁.sub hq₂) :
    sG hΩ hq₁ hq₁_nn - sG hΩ hq₂ hq₂_nn =
      -(sG hΩ hq₂ hq₂_nn).comp ((mulL2 hq₁₂).comp (sG hΩ hq₁ hq₁_nn)) := by
  rw [← neg_sub (sG hΩ hq₂ hq₂_nn), schrodingerGreen_sub_eq hΩ hq₂ hq₂_nn hq₁ hq₁_nn (hq₂.sub hq₁),
    mulL2_sub hq₂ hq₁, ← neg_sub (mulL2 hq₁) (mulL2 hq₂), ← mulL2_sub hq₁ hq₂ hq₁₂]; simp
/-- **Second-order resolvent identity**. -/
theorem schrodingerGreen_secondOrder_eq (hK : MemLp (q₁ - q₂) ⊤ (νΩ Ω) := hq₁.sub hq₂) :
    sG hΩ hq₁ hq₁_nn = sG hΩ hq₂ hq₂_nn - (sG hΩ hq₂ hq₂_nn).comp ((mulL2 hK).comp (sG hΩ hq₂
      hq₂_nn)) + (sG hΩ hq₂ hq₂_nn).comp ((mulL2 hK).comp ((sG hΩ hq₁ hq₁_nn).comp
        ((mulL2 hK).comp (sG hΩ hq₂ hq₂_nn)))) := by
  set Gq := sG hΩ hq₁ hq₁_nn; set G0 := sG hΩ hq₂ hq₂_nn; set K := mulL2 hK
  have h1 : Gq = G0 - G0.comp (K.comp Gq) := (sub_eq_iff_eq_add'.mp
    (schrodingerGreen_sub_eq_symm hΩ hq₁ hq₁_nn hq₂ hq₂_nn hK)).trans (sub_eq_add_neg G0 _).symm
  have h2 : Gq = G0 - Gq.comp (K.comp G0) := (sub_eq_iff_eq_add'.mp
    (schrodingerGreen_sub_eq hΩ hq₁ hq₁_nn hq₂ hq₂_nn hK)).trans (sub_eq_add_neg G0 _).symm
  calc Gq = G0 - G0.comp (K.comp Gq) := h1
    _ = G0 - G0.comp (K.comp (G0 - Gq.comp (K.comp G0))) := by conv_lhs => rw [h2]
    _ = G0 - G0.comp (K.comp G0) + G0.comp (K.comp (Gq.comp (K.comp G0))) := by
        rw [comp_sub, comp_sub, sub_sub_eq_add_sub, add_sub_right_comm]
end SchrodingerPair
/-- **Finite resolvent expansion**. -/
theorem schrodingerGreen_finiteExpansion_eq {n : ℕ} [NeZero n] {Ω : Opens (Euc n)} (hΩ : Bd Ω)
    {q : Euc n → ℝ} (hq : MemTop Ω q) (hq_nn : NNae Ω q) (N : ℕ) :
    schrodingerGreen hΩ hq hq_nn = (∑ j ∈ Finset.range (N + 1),
      (-1 : ℝ) ^ j • (laplacianGreen hΩ).comp (((mulL2 hq).comp (laplacianGreen hΩ)) ^ j)) +
      (-1 : ℝ) ^ (N + 1) • ((laplacianGreen hΩ).comp ((((mulL2 hq).comp (laplacianGreen hΩ)) ^ N
        ).comp ((mulL2 hq).comp (schrodingerGreen hΩ hq hq_nn)))) := by
  set Gq := schrodingerGreen hΩ hq hq_nn; set G0 := laplacianGreen hΩ; set Q := mulL2 hq
  have hbase : Gq = G0 - G0 * (Q * Gq) := by
    have hsub := schrodingerGreen_sub_eq_symm hΩ hq hq_nn MemLp.zero (evAll fun _ ↦ le_rfl)
      (hq.sub MemLp.zero)
    rw [mulL2_congr_ae _ hq (evAll fun x ↦ sub_zero (q x))] at hsub
    exact (sub_eq_iff_eq_add'.mp (hsub : Gq - G0 = -(G0 * (Q * Gq)))).trans
      (sub_eq_add_neg G0 _).symm
  change Gq = (∑ j ∈ Finset.range (N + 1), (-1 : ℝ) ^ j • (G0 * (Q * G0) ^ j)) +
    (-1 : ℝ) ^ (N + 1) • (G0 * ((Q * G0) ^ N * (Q * Gq)))
  induction N with
  | zero => simpa only [Finset.range_one, Finset.sum_singleton, pow_zero, one_smul, mul_one,
      zero_add, pow_one, one_mul, neg_smul, ← sub_eq_add_neg] using hbase
  | succ N ih =>
    have hstep : G0 * ((Q * G0) ^ N * (Q * Gq)) =
        G0 * (Q * G0) ^ (N + 1) - G0 * ((Q * G0) ^ (N + 1) * (Q * Gq)) := by
      nth_rw 1 [hbase]; rw [mul_sub, mul_sub, mul_sub]; simp only [pow_succ, mul_assoc]
    rw [Finset.sum_range_succ, add_assoc]
    refine ih.trans (congrArg _ ?_)
    rw [hstep, smul_sub, pow_succ (-1 : ℝ) (N + 1), mul_neg_one, neg_smul, sub_eq_add_neg]
/-! ### 3. Smooth Nonnegative Potentials, Averaged Green's Operator, and Jensen Rigidity -/
namespace SmoothNonnegPotential
variable {n : ℕ} [NeZero n] {Ω : Opens (Euc n)}
/-- $L^2(\Omega)$ Dirichlet Green's operator $G_q$ of $q \in \mathcal{Q}_+^\infty(\Omega)$. -/
def greenOp (q : SNP Ω) (hΩ : Bd Ω) : CLM2 Ω := schrodingerGreen hΩ (qMem hΩ q) (qNN q)
theorem greenOp_def (q : SNP Ω) (hΩ : Bd Ω) :
    q.greenOp hΩ = schrodingerGreen hΩ (q.memLp_top_eval_of_isBounded hΩ volume)
      (Eventually.of_forall q.eval_nonneg) := by rfl
theorem greenOp_testFunction (q : SNP Ω) (hΩ : Bd Ω) (φ : 𝓓(Ω, ℝ)) :
    q.greenOp hΩ (schrodingerTestForcing (q.memLp_top_eval_of_isBounded hΩ volume) φ) =
      testFunctionLp (mu := volume) 2 φ := by
  rw [greenOp_def, schrodingerGreen_testFunction]
theorem isSelfAdjoint_greenOp (q : SNP Ω) (hΩ : Bd Ω) : IsSelfAdjoint (q.greenOp hΩ) :=
  isSelfAdjoint_schrodingerGreen hΩ _ _
theorem inner_greenOp_left (q : SNP Ω) (hΩ : Bd Ω) (f g : L2Space Ω) :
    ⟪q.greenOp hΩ f, g⟫_ℝ = ⟪f, q.greenOp hΩ g⟫_ℝ :=
  inner_schrodingerGreen_left hΩ _ _ f g
/-- Operator-norm continuity of $q \mapsto G_q$ on $\mathcal{Q}_+^\infty(\Omega)$. -/
theorem continuous_greenOp (hΩ : Bd Ω) : Continuous (fun q : SNP Ω ↦ q.greenOp hΩ) := by
  let C : ℝ := poincareConst hΩ ^ 2 + 1; have hC : 0 < C := poincareDenom_pos hΩ
  refine continuous_const.clm_comp <| continuous_of_cNorm_squeeze toSmooth continuous_toSmooth hΩ
    (fun q : SNP Ω ↦ schrodingerGreenW1p0 hΩ (qMem hΩ q) (qNN q)) fun q₀ ↦ ⟨C ^ 2, 1, one_pos,
      fun q _ ↦ ?_⟩
  let d : SOC Ω := q.toSmooth - q₀.toSmooth
  refine opNorm_le_bound _ (mul_nonneg (sq_nonneg C) (d.cNorm_nonneg hΩ 0)) fun f ↦ ?_
  exact (norm_sub_le_of_isWeakSolutionDirichlet (memLp_schrod (qMem hΩ q))
    (memLp_schrod (qMem hΩ q₀)) (C := 1 / C) (div_pos one_pos hC)
    (schrodPkg hΩ (qMem hΩ q) (qNN q)).lo (C' := 1 / C) (div_pos one_pos hC)
    (schrodPkg hΩ (qMem hΩ q₀) (qNN q₀)).lo (Lam := 0) le_rfl (evAll fun _ _ _ ↦ by simp)
    (beta := 0) le_rfl (evAll fun _ ↦ by simp) (gamma := d.cNorm hΩ 0) (d.cNorm_nonneg hΩ 0)
    ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ↦ by
      rw [show q.eval x - q₀.eval x = d ⟨x, subset_closure hx⟩ by
        simp [d, SmoothOnClosure.eval_of_mem _ hx], Real.norm_eq_abs]
      exact d.abs_apply_le_cNorm hΩ 0 _)
    (isWeakSolutionDirichlet_schrodingerGreenW1p0 hΩ (qMem hΩ q) (qNN q) f)
    (isWeakSolutionDirichlet_schrodingerGreenW1p0 hΩ (qMem hΩ q₀) (qNN q₀) f)).trans_eq
    (by field_simp; ring)
end SmoothNonnegPotential
section WeakExpHelpers
variable {n : ℕ} {Ω : Opens (Euc n)} {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳}
private lemma hasWeakExp_of_norm [IsFiniteMeasure μ] {G : 𝒳 → CLM2 Ω} (hG : Measurable G) {C : ℝ}
    (hb : ∀ᵐ ω ∂μ, ‖G ω‖ ≤ C) :
    (∀ f g : L2Space Ω, Integrable (fun ω ↦ ⟪G ω f, g⟫_ℝ) μ) ∧ HasWeakHilbertExpectation μ G := by
  have hint : ∀ f g : L2Space Ω, Integrable (fun ω ↦ ⟪G ω f, g⟫_ℝ) μ := fun f g ↦
    (integrable_const (C * (‖f‖ * ‖g‖))).mono' (((continuous_inner (E := L2Space Ω)).comp
      (((ContinuousLinearMap.apply ℝ (L2Space Ω) f).continuous).prodMk
        continuous_const)).measurable.comp hG).aestronglyMeasurable
      (hb.mono fun ω hω ↦ (norm_inner_le_norm _ _).trans <|
        ((mul_le_mul_of_nonneg_right ((G ω).le_opNorm f) (norm_nonneg g)).trans_eq
          (mul_assoc _ _ _)).trans (mul_le_mul_of_nonneg_right hω (by positivity)))
  exact ⟨hint, HasWeakHilbertExpectation.of_integrable_norm
    (fun f g ↦ (hint f g).aestronglyMeasurable) ((integrable_const C).mono'
      (continuous_norm.measurable.comp hG).aestronglyMeasurable
      (hb.mono fun ω hω ↦ (Real.norm_of_nonneg (norm_nonneg _)).trans_le hω))⟩
private lemma weakExp_inner_pos [IsProbabilityMeasure μ] {G : 𝒳 → CLM2 Ω}
    (hG : HasWeakHilbertExpectation μ G) (hint : ∀ f, Integrable (fun ω ↦ ⟪G ω f, f⟫_ℝ) μ)
    (hpos : ∀ ω {f : L2Space Ω}, f ≠ 0 → 0 < ⟪G ω f, f⟫_ℝ) {f : L2Space Ω} (hf : f ≠ 0) :
    0 < ⟪weakHilbertExpectation hG f, f⟫_ℝ := by
  rw [inner_weakHilbertExpectation]
  refine (integral_pos_iff_support_of_nonneg_ae (evAll fun ω ↦ (hpos ω hf).le) (hint f)).mpr ?_
  rw [show Function.support (fun ω ↦ ⟪G ω f, f⟫_ℝ) = Set.univ from
    Set.eq_univ_iff_forall.mpr fun ω ↦ (hpos ω hf).ne', measure_univ]
  exact one_pos
private lemma abs_eval_le_cNorm (hΩ : Bd Ω) (p : SOC Ω) (x : Euc n) :
    |p.eval x| ≤ p.cNorm hΩ 0 := by
  classical
  by_cases hx : x ∈ cl Ω
  · exact (p.eval_of_mem_closure hx) ▸ p.abs_apply_le_cNorm hΩ 0 ⟨x, hx⟩
  · rw [p.eval_of_notMem_closure hx, abs_zero]; exact p.cNorm_nonneg hΩ 0
private lemma measurable_uncurry_smoothEval (hΩ : Bd Ω) {q : 𝒳 → SOC Ω} (hq : Measurable q) :
    Measurable (fun ωx : 𝒳 × Euc n ↦ (q ωx.1).eval ωx.2) := by
  have := SmoothOnClosure.secondCountableTopology_of_isBounded hΩ
  have := isCompact_iff_compactSpace.mp hΩ.isCompact_closure
  let evCl : SOC Ω × cl Ω → ℝ := fun px ↦ px.1.toContinuousMap px.2
  have hev : Continuous evCl :=
    continuous_eval.comp (SmoothOnClosure.continuous_toContinuousMap.prodMap continuous_id)
  let S : Set (𝒳 × Euc n) := univ ×ˢ cl Ω
  refine measurable_of_restrict_of_restrict_compl (s := S)
    (MeasurableSet.univ.prod (isClosed_closure (s := Ωs Ω)).measurableSet) ?_ ?_
  · rw [show (S.domRestrict fun ωx : 𝒳 × Euc n ↦ (q ωx.1).eval ωx.2) = fun p : S ↦
      evCl (q p.1.1, ⟨p.1.2, p.2.2⟩) from funext fun p ↦ (q p.1.1).eval_of_mem_closure p.2.2]
    exact hev.measurable.comp ((hq.comp (measurable_fst.comp measurable_subtype_coe)).prodMk
      (Measurable.subtype_mk (measurable_snd.comp measurable_subtype_coe)))
  · rw [show (Sᶜ.domRestrict fun ωx : 𝒳 × Euc n ↦ (q ωx.1).eval ωx.2) = 0 from funext fun p ↦
      (q p.1.1).eval_of_notMem_closure fun hx ↦ p.2 ⟨trivial, hx⟩]; exact measurable_const
end WeakExpHelpers
section AveragedSchrodingerFinite
variable {n : ℕ} [NeZero n] {Ω : Opens (Euc n)} {𝒳 : Type*} [MeasurableSpace 𝒳]
private lemma schrod_weakExp_aux (μ : Measure 𝒳) [IsFiniteMeasure μ] (hΩ : Bd Ω) {q : 𝒳 → SNP Ω}
    (hq : Measurable q) : (∀ f g : L2Space Ω, Integrable (fun ω ↦ ⟪(q ω).greenOp hΩ f, g⟫_ℝ) μ) ∧
      HasWeakHilbertExpectation μ (fun ω ↦ (q ω).greenOp hΩ) :=
  let ⟨_, _, hb⟩ := exists_schrodingerGreen_norm_bound hΩ
  hasWeakExp_of_norm ((SmoothNonnegPotential.continuous_greenOp hΩ).measurable.comp hq)
    (evAll fun ω ↦ (hb (qMem hΩ (q ω)) (qNN (q ω))).2)
/-- Weak integrability of $G_{q(\omega)}$. -/
theorem hasWeakHilbertExpectation_schrodingerGreen (μ : Measure 𝒳) [IsFiniteMeasure μ] (hΩ : Bd Ω)
    {q : 𝒳 → SNP Ω} (hq : Measurable q) : HasWeakHilbertExpectation μ (fun ω ↦ (q ω).greenOp hΩ) :=
  (schrod_weakExp_aux μ hΩ hq).2
variable {μ : Measure 𝒳} [IsFiniteMeasure μ] (hΩ : Bd Ω) {q : 𝒳 → SNP Ω} (hq : UCNBP hΩ μ q)
/-- Weak expectation $\overline{G} = \mathbb{E} G_q$. -/
def averagedSchrodingerGreen (hΩ : Bd Ω) {q : 𝒳 → SNP Ω} (hq : UCNBP hΩ μ q) : CLM2 Ω :=
  weakHilbertExpectation (hasWeakHilbertExpectation_schrodingerGreen μ hΩ hq.1)
@[simp, grind =] theorem inner_averagedSchrodingerGreen (f g : L2Space Ω) :
    ⟪averagedSchrodingerGreen hΩ hq f, g⟫_ℝ = ∫ ω, ⟪(q ω).greenOp hΩ f, g⟫_ℝ ∂μ :=
  inner_weakHilbertExpectation (hasWeakHilbertExpectation_schrodingerGreen μ hΩ hq.1) f g
theorem inner_averagedSchrodingerGreen_left (f g : L2Space Ω) :
    ⟪averagedSchrodingerGreen hΩ hq f, g⟫_ℝ = ⟪f, averagedSchrodingerGreen hΩ hq g⟫_ℝ :=
  weakHilbertExpectation_symm (hasWeakHilbertExpectation_schrodingerGreen μ hΩ hq.1)
    (fun f' g' ↦ evAll fun ω ↦ inner_schrodingerGreen_left hΩ (qMem hΩ (q ω)) (qNN (q ω)) f' g') f g
/-- $\overline{G} = \mathbb{E} G_q$ is self-adjoint. -/
theorem isSelfAdjoint_averagedSchrodingerGreen : IsSelfAdjoint (averagedSchrodingerGreen hΩ hq) :=
  LinearMap.IsSymmetric.isSelfAdjoint (inner_averagedSchrodingerGreen_left hΩ hq)
/-- Positivity of $\overline{G} = \mathbb{E} G_q$. -/
theorem inner_averagedSchrodingerGreen_self_nonneg (f : L2Space Ω) :
    0 ≤ ⟪averagedSchrodingerGreen hΩ hq f, f⟫_ℝ :=
  weakHilbertExpectation_nonneg (hasWeakHilbertExpectation_schrodingerGreen μ hΩ hq.1)
    (evAll fun ω ↦ inner_schrodingerGreen_self_nonneg hΩ (qMem hΩ (q ω)) (qNN (q ω)) f)
end AveragedSchrodingerFinite
section AveragedSchrodingerProb
variable {n : ℕ} [NeZero n] {Ω : Opens (Euc n)} {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳}
  [IsProbabilityMeasure μ] (hΩ : Bd Ω) {q : 𝒳 → SNP Ω} (hq : UCNBP hΩ μ q)
private def potK (hΩ : Bd Ω) {q : 𝒳 → SNP Ω} (hq : UCNBP hΩ μ q) (ω : 𝒳) : CLM2 Ω :=
  mulL2 ((qMem hΩ (q ω)).sub (qMem hΩ (mQ hΩ hq)))
theorem inner_averagedSchrodingerGreen_self_pos {f : L2Space Ω} (hf : f ≠ 0) :
    0 < ⟪averagedSchrodingerGreen hΩ hq f, f⟫_ℝ :=
  weakExp_inner_pos (hasWeakHilbertExpectation_schrodingerGreen μ hΩ hq.1)
    (fun g ↦ (schrod_weakExp_aux μ hΩ hq.1).1 g g)
    (fun ω {_} hg ↦ inner_schrodingerGreen_self_pos hΩ (qMem hΩ (q ω)) (qNN (q ω)) hg) hf
theorem averagedSchrodingerGreen_injective : Injective (averagedSchrodingerGreen hΩ hq) :=
  injective_of_inner_self_eq_zero fun _ h0 ↦ by
    by_contra hne; exact (inner_averagedSchrodingerGreen_self_pos hΩ hq hne).ne' h0
private lemma inner_averaged_sub_mean_self (f : L2Space Ω) :
    Integrable (fun ω ↦ ⟪(q ω).greenOp hΩ (potK hΩ hq ω ((mQ hΩ hq).greenOp hΩ f)),
      potK hΩ hq ω ((mQ hΩ hq).greenOp hΩ f)⟫_ℝ) μ ∧
    ⟪averagedSchrodingerGreen hΩ hq f, f⟫_ℝ - ⟪(mQ hΩ hq).greenOp hΩ f, f⟫_ℝ =
      ∫ ω, ⟪(q ω).greenOp hΩ (potK hΩ hq ω ((mQ hΩ hq).greenOp hΩ f)),
        potK hΩ hq ω ((mQ hΩ hq).greenOp hΩ f)⟫_ℝ ∂μ := by
  have := isFinite_νΩ hΩ; set qBar := mQ hΩ hq; let u := qBar.greenOp hΩ f
  let hK (ω : 𝒳) : MemTop Ω ((q ω).eval - qBar.eval) := (qMem hΩ (q ω)).sub (qMem hΩ qBar)
  have hpt : ∀ ω, ⟪(q ω).greenOp hΩ (potK hΩ hq ω (qBar.greenOp hΩ f)),
      potK hΩ hq ω (qBar.greenOp hΩ f)⟫_ℝ =
      (⟪(q ω).greenOp hΩ f, f⟫_ℝ - ⟪qBar.greenOp hΩ f, f⟫_ℝ) + ⟪mulL2 (hK ω) u, u⟫_ℝ := fun ω ↦ by
    have h2 := congrArg (fun T : CLM2 Ω ↦ ⟪T f, f⟫_ℝ)
      (schrodingerGreen_secondOrder_eq hΩ (qMem hΩ (q ω)) (qNN (q ω)) (qMem hΩ qBar) (qNN qBar)
        (hK ω))
    simp only [add_apply, sub_apply, comp_apply, inner_add_left, inner_sub_left] at h2
    have hs1 : ⟪qBar.greenOp hΩ (mulL2 (hK ω) u), f⟫_ℝ = ⟪mulL2 (hK ω) u, u⟫_ℝ :=
      inner_schrodingerGreen_left hΩ (qMem hΩ qBar) (qNN qBar) (mulL2 (hK ω) u) f
    have hs2 : ⟪qBar.greenOp hΩ (mulL2 (hK ω) ((q ω).greenOp hΩ (mulL2 (hK ω) u))), f⟫_ℝ =
        ⟪(q ω).greenOp hΩ (mulL2 (hK ω) u), mulL2 (hK ω) u⟫_ℝ :=
      (inner_schrodingerGreen_left hΩ (qMem hΩ qBar) (qNN qBar)
        (mulL2 (hK ω) ((q ω).greenOp hΩ (mulL2 (hK ω) u))) f).trans (inner_mulL2_left (hK ω) _ _)
    change ⟪(q ω).greenOp hΩ f, f⟫_ℝ =
        ⟪qBar.greenOp hΩ f, f⟫_ℝ - ⟪qBar.greenOp hΩ (mulL2 (hK ω) u), f⟫_ℝ +
        ⟪qBar.greenOp hΩ (mulL2 (hK ω) ((q ω).greenOp hΩ (mulL2 (hK ω) u))), f⟫_ℝ at h2
    rw [hs1, hs2] at h2
    change ⟪(q ω).greenOp hΩ (mulL2 (hK ω) u), mulL2 (hK ω) u⟫_ℝ = _
    linarith [h2]
  let F : 𝒳 × Euc n → ℝ :=
    fun ωx ↦ ((q ωx.1).toSmooth.eval ωx.2 - qBar.toSmooth.eval ωx.2) * (u ωx.2 * u ωx.2)
  have hqm := measurable_uncurry_smoothEval hΩ hq.toSmooth.1
  have hFm : AEStronglyMeasurable F (μ.prod (νΩ Ω)) :=
    (hqm.sub (measurable_uncurry_smoothEval (𝒳 := 𝒳) hΩ
      (measurable_const : Measurable fun _ : 𝒳 ↦ qBar.toSmooth))).aestronglyMeasurable.mul
      (((Lp.memLp u).aestronglyMeasurable.mul (Lp.memLp u).aestronglyMeasurable).comp_snd)
  rcases hq.2 0 with ⟨C₀, hC₀⟩; let B : ℝ := max 0 C₀ + qBar.toSmooth.cNorm hΩ 0
  have hFi : Integrable F (μ.prod (νΩ Ω)) := ((integrable_const B).mul_prod
    ((Lp.memLp u).norm.integrable_mul (Lp.memLp u).norm)).mono' hFm <|
      ((Measure.quasiMeasurePreserving_fst (μ := μ) (ν := νΩ Ω)).tendsto_ae.eventually hC₀).mono
        fun ωx hω ↦ by
          simp only [F, Real.norm_eq_abs, abs_mul]
          exact mul_le_mul ((abs_sub _ _).trans (add_le_add ((abs_eval_le_cNorm hΩ (q ωx.1).toSmooth
            ωx.2).trans (hω.trans (le_max_right 0 C₀))) (abs_eval_le_cNorm hΩ qBar.toSmooth ωx.2)))
            le_rfl (by positivity) (add_nonneg (le_max_left 0 C₀) (qBar.toSmooth.cNorm_nonneg hΩ 0))
  have hrow : ∀ ω, ⟪mulL2 (hK ω) u, u⟫_ℝ = ∫ x, F (ω, x) ∂νΩ Ω := fun ω ↦
    (inner_mulL2_eq_integral _ u u).trans (integral_congr_ae (evAll fun _ ↦ by
      simp [F, SmoothNonnegPotential.eval_eq_toSmooth_eval, mul_assoc]))
  have h1_int : Integrable (fun ω ↦ ⟪mulL2 (hK ω) u, u⟫_ℝ) μ := by
    simpa only [hrow] using hFi.integral_prod_left
  have h1_zero : ∫ ω, ⟪mulL2 (hK ω) u, u⟫_ℝ ∂μ = 0 := by
    simp_rw [hrow]; rw [integral_integral_swap hFi]
    refine integral_eq_zero_of_ae (evAll fun x ↦ ?_)
    simp only [F, integral_mul_const, Pi.zero_apply]
    have hqi : Integrable (fun ω ↦ (q ω).toSmooth.eval x) μ := (integrable_const (max 0 C₀)).mono'
      (hqm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable <| hC₀.mono
        fun ω hω ↦ (Real.norm_eq_abs _).trans_le ((abs_eval_le_cNorm hΩ (q ω).toSmooth x).trans
          (hω.trans (le_max_right 0 C₀)))
    rw [integral_sub hqi (integrable_const _)]
    simp_rw [← SmoothNonnegPotential.eval_eq_toSmooth_eval]
    rw [← meanSmoothNonnegPotential_eval hΩ hq x, integral_const, probReal_univ, one_smul, sub_self,
      zero_mul]
  have h0_int : Integrable (fun ω ↦ ⟪(q ω).greenOp hΩ f, f⟫_ℝ - ⟪qBar.greenOp hΩ f, f⟫_ℝ) μ :=
    ((schrod_weakExp_aux μ hΩ hq.1).1 f f).sub (integrable_const ⟪qBar.greenOp hΩ f, f⟫_ℝ)
  refine ⟨(h0_int.add h1_int).congr (evAll fun ω ↦ (hpt ω).symm), ?_⟩
  simp_rw [hpt]; rw [integral_add h0_int h1_int, h1_zero, add_zero,
    integral_sub ((schrod_weakExp_aux μ hΩ hq.1).1 f f) (integrable_const _),
    integral_const, probReal_univ, one_smul, inner_averagedSchrodingerGreen]
/-- **Operator Jensen inequality**. -/
theorem averagedSchrodingerGreen_jensen_le (f : L2Space Ω) :
    ⟪(mQ hΩ hq).greenOp hΩ f, f⟫_ℝ ≤ ⟪averagedSchrodingerGreen hΩ hq f, f⟫_ℝ := by
  have hnn : 0 ≤ ∫ ω, ⟪(q ω).greenOp hΩ (potK hΩ hq ω ((mQ hΩ hq).greenOp hΩ f)),
      potK hΩ hq ω ((mQ hΩ hq).greenOp hΩ f)⟫_ℝ ∂μ :=
    integral_nonneg_of_ae (evAll fun ω ↦ (inner_schrodingerGreen_self_nonneg hΩ (qMem hΩ (q ω))
      (qNN (q ω)) (potK hΩ hq ω ((mQ hΩ hq).greenOp hΩ f)) : 0 ≤ ⟪(q ω).greenOp hΩ _, _⟫_ℝ))
  linarith [(inner_averaged_sub_mean_self hΩ hq f).2, hnn]
/-- **Operator equality rigidity**. -/
theorem averagedSchrodingerGreen_eq_iff_ae_eq :
    averagedSchrodingerGreen hΩ hq = (mQ hΩ hq).greenOp hΩ ↔ ∀ᵐ ω ∂μ, q ω = mQ hΩ hq := by
  set qBar := mQ hΩ hq; refine ⟨fun heq ↦ ?_, fun hae ↦ ?_⟩
  · have hzero_f : ∀ f : L2Space Ω, ∀ᵐ ω ∂μ, potK hΩ hq ω (qBar.greenOp hΩ f) = 0 := fun f ↦ by
      obtain ⟨hint, hform⟩ := inner_averaged_sub_mean_self hΩ hq f; rw [heq, sub_self] at hform
      exact ((integral_eq_zero_iff_of_nonneg_ae (evAll fun ω ↦ inner_schrodingerGreen_self_nonneg
        hΩ (qMem hΩ (q ω)) (qNN (q ω)) _) hint).mp hform.symm).mono fun ω ↦
          (inner_schrodingerGreen_self_eq_zero_iff hΩ _ _ _).mp
    have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩; have := isFinite_νΩ hΩ
    obtain ⟨d, hd⟩ := exists_dense_seq (L2Space Ω)
    have hdr := DenseRange.comp (denseRange_schrodingerGreen hΩ _ _) hd (qBar.greenOp hΩ).continuous
    filter_upwards [ae_all_iff.mpr fun m : ℕ ↦ hzero_f (d m)] with ω hω
    have hmul0 : potK hΩ hq ω = 0 := ContinuousLinearMap.ext fun g ↦
      congrFun (hdr.equalizer (potK hΩ hq ω).continuous continuous_const (funext hω)) g
    have h1 : MemLp (fun _ : Euc n ↦ (1 : ℝ)) 2 (νΩ Ω) := memLp_const 1
    have hval0 : potK hΩ hq ω (h1.toLp _) = 0 := by rw [hmul0, zero_apply]
    have hae_ev : (q ω).toSmooth.eval =ᵐ[νΩ Ω] qBar.toSmooth.eval := by
      dsimp only [potK] at hval0
      filter_upwards [coeFn_mulL2 ((qMem hΩ (q ω)).sub (qMem hΩ qBar)) (h1.toLp _),
        h1.coeFn_toLp, hval0 ▸ Lp.coeFn_zero ℝ 2 (νΩ Ω)] with x hx h1x h0x
      rw [hx, Pi.sub_apply, h1x, mul_one, Pi.zero_apply] at h0x
      simpa only [SmoothNonnegPotential.eval_eq_toSmooth_eval] using sub_eq_zero.mp h0x
    have heqOn := Measure.eqOn_open_of_ae_eq hae_ev Ω.isOpen
      ((q ω).toSmooth.continuousOn_eval.mono subset_closure)
      (qBar.toSmooth.continuousOn_eval.mono subset_closure)
    exact SmoothNonnegPotential.ext_of_eqOn_open fun x hx ↦ by
      simpa [SmoothOnClosure.eval_of_mem _ hx] using heqOn hx
  · let D := averagedSchrodingerGreen hΩ hq - qBar.greenOp hΩ
    have h0 : (D : L2Space Ω →ₗ[ℝ] L2Space Ω) = 0 := (LinearMap.IsSymmetric.sub
      (inner_averagedSchrodingerGreen_left hΩ hq)
      (inner_schrodingerGreen_left hΩ (qMem hΩ qBar) (qNN qBar))).inner_map_self_eq_zero.mp fun f ↦
        by
          simp only [LinearMap.sub_apply, ContinuousLinearMap.coe_coe, inner_sub_left,
            inner_averagedSchrodingerGreen]
          rw [integral_congr_ae (hae.mono fun _ hω ↦ congrArg (fun p : SNP Ω ↦ ⟪p.greenOp hΩ f,
            f⟫_ℝ) hω), integral_const, probReal_univ, one_smul]
          exact sub_eq_zero.mpr rfl
    exact ContinuousLinearMap.ext fun x ↦ sub_eq_zero.mp (DFunLike.congr_fun h0 x)
end AveragedSchrodingerProb
/-! ### 4. Conductivity Dirichlet Green's Operator, Scaling, and Scalar-Multiple Harmonic Mean -/
section ConductivityGreen
variable {n : ℕ} [NeZero n] {Ω : Opens (Euc n)} (hΩ : Bd Ω) {γ : Euc n → ℝ} (hγ : MemTop Ω γ)
  (hγ_pos : PosAE Ω γ)
/-- Conductivity Dirichlet solution operator $(-\nabla \cdot \gamma \nabla)_D^{-1}$. -/
def conductivityGreenW1p0 (hΩ : Bd Ω) {γ : Euc n → ℝ} (hγ : MemTop Ω γ) (hγ_pos : PosAE Ω γ) :
    CLM10 Ω := (condPkg hΩ hγ hγ_pos).w1p0
/-- Conductivity Dirichlet Green's operator $R_\gamma = (-\nabla \cdot \gamma \nabla)_D^{-1}$. -/
def conductivityGreen (hΩ : Bd Ω) {γ : Euc n → ℝ} (hγ : MemTop Ω γ) (hγ_pos : PosAE Ω γ) : CLM2 Ω :=
  (condPkg hΩ hγ hγ_pos).op
local notation:max "cGW" => conductivityGreenW1p0
local notation:max "cG" => conductivityGreen
@[simp, grind =] theorem conductivityGreen_apply (f : L2Space Ω) :
    cG hΩ hγ hγ_pos f = W1p0.valueL (cGW hΩ hγ hγ_pos f) := by rfl
theorem isWeakSolutionDirichlet_conductivityGreenW1p0 (f : L2Space Ω) :
    IsWeakSolutionDirichlet (fun x ↦ γ x • IdM n) 0 0 f (cGW hΩ hγ hγ_pos f) :=
  (condPkg hΩ hγ hγ_pos).sol f
theorem eq_conductivityGreenW1p0_of_isWeakSolutionDirichlet {f : L2Space Ω} {u : H10 Ω}
    (hu : IsWeakSolutionDirichlet (fun x ↦ γ x • IdM n) 0 0 f u) : u = cGW hΩ hγ hγ_pos f :=
  (condPkg hΩ hγ hγ_pos).eq_w1p0 hu
theorem inner_conductivityGreen_left (f g : L2Space Ω) :
    ⟪cG hΩ hγ hγ_pos f, g⟫_ℝ = ⟪f, cG hΩ hγ hγ_pos g⟫_ℝ := (condPkg hΩ hγ hγ_pos).inner_left f g
/-- $R_\gamma$ is self-adjoint on $L^2(\Omega)$. -/
theorem isSelfAdjoint_conductivityGreen : IsSelfAdjoint (cG hΩ hγ hγ_pos) :=
  LinearMap.IsSymmetric.isSelfAdjoint (inner_conductivityGreen_left hΩ hγ hγ_pos)
theorem inner_conductivityGreen_self_nonneg (f : L2Space Ω) : 0 ≤ ⟪cG hΩ hγ hγ_pos f, f⟫_ℝ :=
  (condPkg hΩ hγ hγ_pos).nonneg f
theorem inner_conductivityGreen_self_eq_zero_iff (f : L2Space Ω) :
    ⟪cG hΩ hγ hγ_pos f, f⟫_ℝ = 0 ↔ f = 0 := (condPkg hΩ hγ hγ_pos).eq_zero_iff f
/-- Injectivity of $R_\gamma$ on $L^2(\Omega)$. -/
theorem conductivityGreen_injective : Injective (cG hΩ hγ hγ_pos) :=
  injective_of_inner_self_eq_zero fun f ↦
    (inner_conductivityGreen_self_eq_zero_iff hΩ hγ hγ_pos f).mp
/-- Scaling homogeneity $R_{\alpha \gamma} = \alpha^{-1} R_\gamma$ on $L^2(\Omega)$. -/
theorem conductivityGreen_smul {α : ℝ} (hα : 0 < α)
    (hαγ : MemLp (fun x ↦ α * γ x) ⊤ (νΩ Ω))
    (hαγ_pos : ∃ c₀ > (0 : ℝ), ∀ᵐ x ∂νΩ Ω, c₀ ≤ α * γ x) :
    cG hΩ hαγ hαγ_pos = α⁻¹ • cG hΩ hγ hγ_pos := by
  have hw : cGW hΩ hαγ hαγ_pos = α⁻¹ • cGW hΩ hγ hγ_pos := by
    refine ContinuousLinearMap.ext fun f ↦ ?_; rw [smul_apply]; symm; let u := cGW hΩ hγ hγ_pos f
    refine eq_conductivityGreenW1p0_of_isWeakSolutionDirichlet hΩ hαγ hαγ_pos (isWeakSol_iff.mpr
      fun v ↦ ?_)
    have hsmul := (congrArg (energyFormH1 (fun x ↦ (α * γ x) • IdM n) 0 0 · (v : H1 Ω))
      (coe_smul_w1p0 α⁻¹ u)).trans (energyFormH1_smul_left _ 0 0 α⁻¹ (u : H1 Ω) (v : H1 Ω))
    have hsc : energyFormH1 (fun x ↦ (α * γ x) • IdM n) 0 0 (u : H1 Ω) (v : H1 Ω) =
        α * energyFormH1 (fun x ↦ γ x • IdM n) 0 0 (u : H1 Ω) (v : H1 Ω) := by
      rw [energyFormH1_def, energyFormH1_def, ← integral_const_mul]
      exact integral_congr_ae (evAll fun _ ↦ by simp [energyIntegrand_apply,
        matrixBilinearForm_apply, Matrix.smul_mulVec, smul_eq_mul, dotProduct_smul, mul_assoc])
    exact hsmul.trans <| ((congrArg (α⁻¹ * ·) hsc).trans (inv_mul_cancel_left₀ hα.ne' _)).trans
      ((isWeakSolutionDirichlet_conductivityGreenW1p0 hΩ hγ hγ_pos
        f).energyFormH1_eq_dirichletForcing v)
  change (W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)).comp (cGW hΩ hαγ hαγ_pos) =
    α⁻¹ • (W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)).comp (cGW hΩ hγ hγ_pos)
  rw [hw, comp_smul]
end ConductivityGreen
namespace SmoothPosConductivity
variable {n : ℕ} [NeZero n] {Ω : Opens (Euc n)}
/-- $L^2(\Omega)$ Dirichlet Green's operator $R_\gamma$ of $\gamma \in \mathcal{G}_+^\infty$. -/
def greenOp (γ : SPC Ω) (hΩ : Bd Ω) : CLM2 Ω :=
  conductivityGreen hΩ (γMem hΩ γ) (spc_pos γ)
theorem greenOp_eq_conductivityGreen (γ : SPC Ω) (hΩ : Bd Ω) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hlo : ∀ᵐ x ∂volume.restrict (SetLike.coe Ω), c₀ ≤ γ.eval x) :
    γ.greenOp hΩ =
      conductivityGreen hΩ (γ.memLp_top_eval_of_isBounded hΩ volume) ⟨c₀, hc₀, hlo⟩ := by rfl
theorem isSelfAdjoint_greenOp (γ : SPC Ω) (hΩ : Bd Ω) : IsSelfAdjoint (γ.greenOp hΩ) :=
  isSelfAdjoint_conductivityGreen hΩ _ _
theorem inner_greenOp_left (γ : SPC Ω) (hΩ : Bd Ω) (f g : L2Space Ω) :
    ⟪γ.greenOp hΩ f, g⟫_ℝ = ⟪f, γ.greenOp hΩ g⟫_ℝ :=
  inner_conductivityGreen_left hΩ _ _ f g
theorem inner_greenOp_self_nonneg (γ : SPC Ω) (hΩ : Bd Ω) (f : L2Space Ω) :
    0 ≤ ⟪γ.greenOp hΩ f, f⟫_ℝ := inner_conductivityGreen_self_nonneg hΩ _ _ f
theorem greenOp_injective (γ : SPC Ω) (hΩ : Bd Ω) : Injective (γ.greenOp hΩ) :=
  conductivityGreen_injective hΩ _ _
/-- Scaling identity $R_{\alpha \gamma} = \alpha^{-1} R_\gamma$ on $\mathcal{G}_+^\infty$. -/
@[simp, grind =] theorem greenOp_posSMul (γ : SPC Ω) (hΩ : Bd Ω) {α : ℝ} (hα : 0 < α) :
    (γ.posSMul hα).greenOp hΩ = α⁻¹ • γ.greenOp hΩ := by
  have hae : (fun x ↦ (α * γ.eval x) • IdM n) =ᵐ[νΩ Ω] fun x ↦ (γ.posSMul hα).eval x • IdM n :=
    (ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ↦ by simp [eval_of_mem _ hx]
  let hαγ : MemTop Ω (fun x ↦ α * γ.eval x) := (γ.memLp_top_eval_of_isBounded hΩ volume).const_mul α
  let hαγ_pos : PosAE Ω (fun x ↦ α * γ.eval x) := ⟨α * γ.exists_pos_lower.choose,
    mul_pos hα γ.exists_pos_lower.choose_spec.1,
    (γ.ae_lower_eval volume).mono fun x hx ↦ mul_le_mul_of_nonneg_left hx hα.le⟩
  have h1 : conductivityGreenW1p0 hΩ (γMem hΩ (γ.posSMul hα)) (spc_pos (γ.posSMul hα)) =
      conductivityGreenW1p0 hΩ hαγ hαγ_pos :=
    ContinuousLinearMap.ext fun f ↦ eq_conductivityGreenW1p0_of_isWeakSolutionDirichlet hΩ hαγ
      hαγ_pos (isWeakSol_iff.mpr fun v ↦ (energyFormH1_def _ _ _ _ _).trans <|
        (energyFormIntegral_def _ _ _ _ _ _).symm.trans <|
          (energyFormIntegral_congr_ae (n := Fin n) _ _ _ _ _ _ hae .rfl .rfl .rfl .rfl).trans <|
            (energyFormIntegral_def _ _ _ _ _ _).trans <| (energyFormH1_def _ _ _ _ _).symm.trans
              ((isWeakSolutionDirichlet_conductivityGreenW1p0 hΩ (γMem hΩ (γ.posSMul hα))
                (spc_pos (γ.posSMul hα)) f).energyFormH1_eq_dirichletForcing v))
  exact (congrArg (W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)).comp h1).trans
    (conductivityGreen_smul hΩ (γMem hΩ γ) (spc_pos γ) hα hαγ hαγ_pos)
/-- Operator-norm continuity of $\gamma \mapsto R_\gamma$ on $\mathcal{G}_+^\infty(\Omega)$. -/
theorem continuous_greenOp (hΩ : Bd Ω) : Continuous (fun γ : SPC Ω ↦ γ.greenOp hΩ) := by
  let P := poincareConst hΩ ^ 2 + 1; have hP : 0 < P := poincareDenom_pos hΩ
  refine continuous_const.clm_comp <| continuous_of_cNorm_squeeze toSmooth continuous_toSmooth hΩ
    (fun γ : SPC Ω ↦ conductivityGreenW1p0 hΩ (γMem hΩ γ) (spc_pos γ)) fun γ₀ ↦ ?_
  set c₀ := γ₀.exists_pos_lower.choose; have hc₀ : 0 < c₀ := γ₀.exists_pos_lower.choose_spec.1
  refine ⟨2 * P ^ 2 / c₀ ^ 2, c₀ / 2, half_pos hc₀, fun γ hγd ↦ ?_⟩
  let d : SOC Ω := γ.toSmooth - γ₀.toSmooth
  have hγ_lo : ∀ᵐ x ∂νΩ Ω, c₀ / 2 ≤ γ.eval x :=
    (ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ↦ by
      have habs : |γ ⟨x, subset_closure hx⟩ - γ₀ ⟨x, subset_closure hx⟩| ≤ d.cNorm hΩ 0 := by
        simpa [d] using d.abs_apply_le_cNorm hΩ 0 ⟨x, subset_closure hx⟩
      rw [eval_of_mem _ hx]; linarith [(abs_le.mp habs).1, γ₀.exists_pos_lower.choose_spec.2
        ⟨x, subset_closure hx⟩, hγd]
  refine opNorm_le_bound _ (mul_nonneg (by positivity) (d.cNorm_nonneg hΩ 0)) fun f ↦ ?_
  exact (norm_sub_le_of_isWeakSolutionDirichlet (memLp_cond (γMem hΩ γ)) (memLp_cond (γMem hΩ γ₀))
    (C := (c₀ / 2) / P) (div_pos (half_pos hc₀) hP)
    (zeroDrift_coercive_lower hΩ (half_pos hc₀) (γMem hΩ γ) hγ_lo MemLp.zero (evAll fun _ ↦ le_rfl))
    (C' := c₀ / P) (div_pos hc₀ hP) (zeroDrift_coercive_lower hΩ hc₀ (γMem hΩ γ₀)
      (γ₀.ae_lower_eval volume) MemLp.zero (evAll fun _ ↦ le_rfl))
    (Lam := d.cNorm hΩ 0) (d.cNorm_nonneg hΩ 0)
    ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx η ξ ↦ by
      rw [← sub_smul]; refine abs_dotProduct_smul_one_mulVec_le_of_abs_le ?_ η ξ
      simpa [d, eval_of_mem _ hx] using d.abs_apply_le_cNorm hΩ 0 ⟨x, subset_closure hx⟩)
    (beta := 0) le_rfl (evAll fun _ ↦ by simp) (gamma := 0) le_rfl (evAll fun _ ↦ by simp)
    (isWeakSolutionDirichlet_conductivityGreenW1p0 hΩ (γMem hΩ γ) (spc_pos γ) f)
    (isWeakSolutionDirichlet_conductivityGreenW1p0 hΩ (γMem hΩ γ₀) (spc_pos γ₀) f)).trans_eq
    (by field_simp; ring)
end SmoothPosConductivity
section AveragedConductivityFinite
variable {n : ℕ} [NeZero n] {Ω : Opens (Euc n)} {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳}
  [IsFiniteMeasure μ] (hΩ : Bd Ω) {γ : 𝒳 → SPC Ω}
private lemma cond_weakExp_aux (hγ : UBC hΩ μ γ) :
    (∀ f g : L2Space Ω, Integrable (fun ω ↦ ⟪(γ ω).greenOp hΩ f, g⟫_ℝ) μ) ∧
      HasWeakHilbertExpectation μ (fun ω ↦ (γ ω).greenOp hΩ) := by
  let P := poincareConst hΩ ^ 2 + 1; rcases hγ.2.2 with ⟨c₀, hc₀, hlo⟩
  refine hasWeakExp_of_norm (C := P / c₀)
    ((SmoothPosConductivity.continuous_greenOp hΩ).measurable.comp hγ.1) (hlo.mono fun ω hω ↦ ?_)
  have hlo' : ∀ᵐ x ∂νΩ Ω, c₀ ≤ (γ ω).eval x := (ae_restrict_mem Ω.isOpen.measurableSet).mono
    fun x hx ↦ by simpa [SmoothPosConductivity.eval_of_mem _ hx] using hω ⟨x, subset_closure hx⟩
  exact (zdGreen_norm_bounds (div_pos hc₀ (poincareDenom_pos hΩ))
    (zeroDrift_coercive_lower hΩ hc₀ (γMem hΩ (γ ω)) hlo' MemLp.zero (evAll fun _ ↦ le_rfl))
    (conductivityGreenW1p0 hΩ (γMem hΩ (γ ω)) (spc_pos (γ ω)))
    (isWeakSolutionDirichlet_conductivityGreenW1p0 hΩ (γMem hΩ (γ ω)) (spc_pos (γ ω)))).2.trans_eq
    (one_div_div c₀ P)
/-- Weak integrability of $R_{\gamma(\omega)}$. -/
theorem hasWeakHilbertExpectation_conductivityGreen (hγ : UBC hΩ μ γ) :
    HasWeakHilbertExpectation μ (fun ω ↦ (γ ω).greenOp hΩ) := (cond_weakExp_aux hΩ hγ).2
/-- Weak expectation $\overline{R} = \mathbb{E} R_\gamma$. -/
def averagedConductivityGreen (hΩ : Bd Ω) {γ : 𝒳 → SPC Ω} (hγ : UBC hΩ μ γ) : CLM2 Ω :=
  weakHilbertExpectation (hasWeakHilbertExpectation_conductivityGreen hΩ hγ)
@[simp, grind =] theorem inner_averagedConductivityGreen (hγ : UBC hΩ μ γ) (f g : L2Space Ω) :
    ⟪averagedConductivityGreen hΩ hγ f, g⟫_ℝ = ∫ ω, ⟪(γ ω).greenOp hΩ f, g⟫_ℝ ∂μ :=
  inner_weakHilbertExpectation (hasWeakHilbertExpectation_conductivityGreen hΩ hγ) f g
/-- Self-adjointness of $\overline{R} = \mathbb{E} R_\gamma$ on $L^2(\Omega)$. -/
theorem isSelfAdjoint_averagedConductivityGreen (hγ : UBC hΩ μ γ) :
    IsSelfAdjoint (averagedConductivityGreen hΩ hγ) :=
  LinearMap.IsSymmetric.isSelfAdjoint <|
    weakHilbertExpectation_symm (hasWeakHilbertExpectation_conductivityGreen hΩ hγ) fun f g ↦
      evAll fun ω ↦ inner_conductivityGreen_left hΩ (γMem hΩ (γ ω)) (spc_pos (γ ω)) f g
/-- Positivity of $\overline{R} = \mathbb{E} R_\gamma$ on $L^2(\Omega)$. -/
theorem inner_averagedConductivityGreen_self_nonneg (hγ : UBC hΩ μ γ) (f : L2Space Ω) :
    0 ≤ ⟪averagedConductivityGreen hΩ hγ f, f⟫_ℝ :=
  weakHilbertExpectation_nonneg (hasWeakHilbertExpectation_conductivityGreen hΩ hγ)
    (evAll fun ω ↦ (γ ω).inner_greenOp_self_nonneg hΩ f)
end AveragedConductivityFinite
/-- Injectivity of $\overline{R} = \mathbb{E} R_\gamma$ on a probability space. -/
theorem averagedConductivityGreen_injective {n : ℕ} [NeZero n] {Ω : Opens (Euc n)} {𝒳 : Type*}
    [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ] (hΩ : Bd Ω) {γ : 𝒳 → SPC Ω}
    (hγ : UBC hΩ μ γ) : Injective (averagedConductivityGreen hΩ hγ) :=
  injective_of_inner_self_eq_zero fun _ h0 ↦ by
    by_contra hne; exact (weakExp_inner_pos (hasWeakHilbertExpectation_conductivityGreen hΩ hγ)
      (fun g ↦ (cond_weakExp_aux hΩ hγ).1 g g) (fun ω {_} hg ↦ ((γ ω).inner_greenOp_self_nonneg hΩ
        _).lt_of_ne' (mt (inner_conductivityGreen_self_eq_zero_iff hΩ _ _ _).mp hg)) hne).ne' h0
section ScalarMultipleConductivity
variable {n : ℕ} {Ω : Opens (Euc n)} {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳}
  (hΩ : Bd Ω) (γ₀ : SPC Ω) {α : 𝒳 → ℝ}
/-- A bounded random positive scalar multiple satisfies `IsUniformlyBoundedConductivity`. -/
theorem isUniformlyBoundedConductivity_posSMul (hα_meas : Measurable α) (hα_pos : ∀ ω, 0 < α ω)
    (hα_lo : ∃ a₀ > (0 : ℝ), ∀ᵐ ω ∂μ, a₀ ≤ α ω) (hα_hi : ∃ A₀ : ℝ, ∀ᵐ ω ∂μ, α ω ≤ A₀) :
    UBC hΩ μ (fun ω ↦ γ₀.posSMul (hα_pos ω)) := by
  have hto : ∀ ω, (γ₀.posSMul (hα_pos ω)).toSmooth = α ω • γ₀.toSmooth := fun ω ↦
    SmoothOnClosure.ext fun x ↦ SmoothPosConductivity.posSMul_apply (hα_pos ω) γ₀ x
  have hm : Measurable (fun ω ↦ γ₀.posSMul (hα_pos ω)) :=
    (SmoothPosConductivity.isOpenEmbedding_toSmooth_of_isBounded
      hΩ).measurableEmbedding.measurable_comp_iff.mp <|
      (show (SmoothPosConductivity.toSmooth ∘ fun ω ↦ γ₀.posSMul (hα_pos ω)) =
        (fun r : ℝ ↦ r • γ₀.toSmooth) ∘ α from funext hto) ▸
        (continuous_id.smul continuous_const).measurable.comp hα_meas
  rcases hα_lo with ⟨a₀, ha₀, hlo⟩; rcases hα_hi with ⟨A₀, hhi⟩
  rcases γ₀.exists_pos_lower with ⟨c₀, hc₀, hγ₀⟩
  refine ⟨hm, fun N ↦ ⟨max 0 A₀ * γ₀.toSmooth.cNorm hΩ N, ?_⟩, a₀ * c₀, mul_pos ha₀ hc₀, ?_⟩
  · filter_upwards [hhi] with ω hω; rw [hto ω, SmoothOnClosure.cNorm_smul, abs_of_pos (hα_pos ω)]
    exact mul_le_mul_of_nonneg_right (hω.trans (le_max_right 0 A₀)) (γ₀.toSmooth.cNorm_nonneg hΩ N)
  · filter_upwards [hlo] with ω hω x; rw [SmoothPosConductivity.posSMul_apply]
    exact mul_le_mul hω (hγ₀ x) hc₀.le (ha₀.le.trans hω)
local notation:max "ubcSM" => isUniformlyBoundedConductivity_posSMul
theorem integral_inv_pos_of_ae_lower [IsProbabilityMeasure μ] (hα_meas : Measurable α)
    (hα_pos : ∀ ω, 0 < α ω) (hα_lo : ∃ a₀ > (0 : ℝ), ∀ᵐ ω ∂μ, a₀ ≤ α ω) :
    0 < ∫ ω, (α ω)⁻¹ ∂μ := by
  rcases hα_lo with ⟨a₀, ha₀, hlo⟩
  refine (integral_pos_iff_support_of_nonneg_ae (evAll fun ω ↦ inv_nonneg.mpr (hα_pos ω).le) <|
    (integrable_const a₀⁻¹).mono' hα_meas.inv.aestronglyMeasurable (hlo.mono fun ω hω ↦
      (Real.norm_of_nonneg (inv_nonneg.mpr (hα_pos ω).le)).trans_le (inv_anti₀ ha₀ hω))).mpr ?_
  rw [show Function.support (fun ω ↦ (α ω)⁻¹) = Set.univ from
    Set.eq_univ_iff_forall.mpr fun ω ↦ inv_ne_zero (hα_pos ω).ne', measure_univ]
  exact one_pos
/-- Harmonic mean of $\alpha(\omega)\gamma_0$ equals $(\mathbb{E}[\alpha^{-1}])^{-1}\gamma_0$. -/
theorem harmonicMeanConductivity_posSMul_eq [IsProbabilityMeasure μ] (hα_meas : Measurable α)
    (hα_pos : ∀ ω, 0 < α ω) (hα_lo : ∃ a₀ > (0 : ℝ), ∀ᵐ ω ∂μ, a₀ ≤ α ω)
    (hα_hi : ∃ A₀ : ℝ, ∀ᵐ ω ∂μ, α ω ≤ A₀) :
    harmonicMeanConductivity hΩ (ubcSM hΩ γ₀ hα_meas hα_pos hα_lo hα_hi) =
      γ₀.posSMul (inv_pos.mpr (integral_inv_pos_of_ae_lower hα_meas hα_pos hα_lo)) := by
  refine SmoothPosConductivity.ext fun x ↦ ?_
  rw [harmonicMeanConductivity_apply, SmoothPosConductivity.posSMul_apply]
  simp only [SmoothPosConductivity.posSMul_apply, mul_inv, integral_mul_const, inv_inv]
/-- **Random scalar scaling** $\mathbb{E} R_\gamma = \mathbb{E}[\alpha^{-1}] R_{\gamma_0}$. -/
theorem averagedConductivityGreen_posSMul_eq_smul [NeZero n] [IsProbabilityMeasure μ]
    (hα_meas : Measurable α) (hα_pos : ∀ ω, 0 < α ω)
    (hα_lo : ∃ a₀ > (0 : ℝ), ∀ᵐ ω ∂μ, a₀ ≤ α ω) (hα_hi : ∃ A₀ : ℝ, ∀ᵐ ω ∂μ, α ω ≤ A₀) :
    averagedConductivityGreen hΩ (ubcSM hΩ γ₀ hα_meas hα_pos hα_lo hα_hi) =
      (∫ ω, (α ω)⁻¹ ∂μ) • γ₀.greenOp hΩ :=
  ContinuousLinearMap.ext fun f ↦ ext_inner_right ℝ fun g ↦ by
    rw [inner_averagedConductivityGreen, smul_apply, inner_smul_left, RCLike.conj_to_real]
    simp_rw [γ₀.greenOp_posSMul hΩ (hα_pos _), smul_apply, inner_smul_left, RCLike.conj_to_real]
    exact integral_mul_const _ _
/-- **Harmonic-mean identity** $\mathbb{E} R_\gamma = R_{\gamma_h}$. -/
theorem averagedConductivityGreen_posSMul_eq_harmonicMean [NeZero n] [IsProbabilityMeasure μ]
    (hα_meas : Measurable α) (hα_pos : ∀ ω, 0 < α ω)
    (hα_lo : ∃ a₀ > (0 : ℝ), ∀ᵐ ω ∂μ, a₀ ≤ α ω) (hα_hi : ∃ A₀ : ℝ, ∀ᵐ ω ∂μ, α ω ≤ A₀) :
    averagedConductivityGreen hΩ (ubcSM hΩ γ₀ hα_meas hα_pos hα_lo hα_hi) =
      (harmonicMeanConductivity hΩ (ubcSM hΩ γ₀ hα_meas hα_pos hα_lo hα_hi)).greenOp hΩ := by
  rw [averagedConductivityGreen_posSMul_eq_smul hΩ γ₀ hα_meas hα_pos hα_lo hα_hi,
    harmonicMeanConductivity_posSMul_eq hΩ γ₀ hα_meas hα_pos hα_lo hα_hi,
    SmoothPosConductivity.greenOp_posSMul, inv_inv]
end ScalarMultipleConductivity
end Papers.arxiv_2605_20004
