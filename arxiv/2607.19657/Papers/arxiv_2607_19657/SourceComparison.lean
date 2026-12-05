module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Bosquez, Erick Pastén, Mauricio
   Cataldo, Norman Cruz, "On the geometrical and dynamical distinction between Unimodular and
   General Relativistic wormholes", arXiv:2607.19657 (v2), https://arxiv.org/abs/2607.19657.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.PseudoRiemannian.ContractedBianchi
public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import Papers.arxiv_2607_19657.ExoticMatterAndVacuum
public import Papers.arxiv_2607_19657.WormholeCurvature
public import Papers.arxiv_2607_19657.WormholeParameters
public import Papers.arxiv_2607_19657.WormholeSpacetime

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Endomorphism
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame

/-!
# UG versus GR Source Comparison, Strategies A, B, and C, and Effective Vacuum Profile

Section 3 of `arXiv:2607.19657v2` analyzes the dynamical distinction between unimodular gravity
(UG) and general relativity (GR):
1. **General 4D covariant equivalence**: contracted Bianchi identity `div_g G = 0`, equivalence of
   trace-free UG with `G + Λ_int g = κ T` where `Λ_int = (1/4)(R + κ tr_g T)`, non-conservation
   `κ div_g T = d Λ_int`, and conserved Strategy B total source `T_tot = T - (Λ_int / κ) g`.
2. **Wormhole current `J^r` and Strategy A**: closed form of `J^r(r)`, consistency
   `g^{rr} Λ'_int = κ J^r`, and vanishing criterion `J^r = 0 ↔ β = ξ / 2 ↔ β = β_A(α)`.
3. **Strategy B effective inhomogeneous vacuum fluid**: `ρ_Λ = -(Λ_int / κ)` on `(+,-,-,-)`,
   `p_Λ = -ρ_Λ = Λ_int / κ`, `ρ_tot, p_r^tot, p_t^tot`, `w_r^(eff), w_t^(eff)` (refutations and
   sharp repairs for `main.tex:451-466, 484`: `(-,+,+,+)` sign contradiction, missing `\frac`,
   and `-∫` sign), bridging to `wormholeMetric` / `sphericalEinstein`, and `ρ_Λ(r) - ρ_Λ(r₀)`.
4. **Strategy C direct GR ODE check**: solving the spherical GR equations with `b(r₀) = r₀` and
   barotropic EoS uniquely recovers `β = β_A(α)` and `b(r) = r (r / r₀)^{ξ_A}`.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold MeasureTheory TauCeti.Manifold
open scoped ContDiff Interval Manifold Topology

noncomputable section

namespace Papers.arxiv_2607_19657

/-! ### 1. General 4D Covariant UG vs GR Equivalence -/

section GeneralCovariantUG

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

section DefsNoT2

variable (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- Strategy B effective vacuum stress-energy tensor `T^(Λ) = -(Λ / κ) g`. -/
def lambdaStressEnergy (κ : ℝ) (Λ : M → ℝ) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ := (-(Λ x / κ)) • g x
theorem lambdaStressEnergy_def (κ : ℝ) (Λ : M → ℝ) :
    lambdaStressEnergy g κ Λ = fun x ↦ (-(Λ x / κ)) • g x := by rfl
@[simp] theorem lambdaStressEnergy_apply (κ : ℝ) (Λ : M → ℝ) (x : M) (u v : TangentSpace I x) :
    lambdaStressEnergy g κ Λ x u v = -(Λ x / κ) * g x u v := by simp [lambdaStressEnergy_def]
/-- Strategy B total stress-energy tensor `T_tot = T + T^(Λ)`. -/
def totalStressEnergy (κ : ℝ) (T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (Λ : M → ℝ) (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  T x + lambdaStressEnergy g κ Λ x
theorem totalStressEnergy_def (κ : ℝ)
    (T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (Λ : M → ℝ) :
    totalStressEnergy g κ T Λ = fun x ↦ T x + lambdaStressEnergy g κ Λ x := by rfl
@[simp] theorem totalStressEnergy_apply (κ : ℝ)
    (T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (Λ : M → ℝ) (x : M)
    (u v : TangentSpace I x) : totalStressEnergy g κ T Λ x u v = T x u v - (Λ x / κ) * g x u v := by
  simp [totalStressEnergy_def, sub_eq_add_neg]
variable [FiniteDimensional ℝ E]
/-- Trace-free part `T - (1/4)(tr_g T) g` of a continuous bilinear stress-energy field in 4D. -/
def traceFreeBilin (T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  T x - ((1 / 4 : ℝ) * (g x).toBilinForm.metricTrace (g.nondegenerate x) (T x).toBilinForm) • g x
theorem traceFreeBilin_def (T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    traceFreeBilin g T = fun x ↦ T x - ((1 / 4 : ℝ) *
      (g x).toBilinForm.metricTrace (g.nondegenerate x) (T x).toBilinForm) • g x := by rfl
@[simp] theorem traceFreeBilin_apply (T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (x : M) (u v : TangentSpace I x) : traceFreeBilin g T x u v = T x u v - (1 / 4 : ℝ) *
      (g x).toBilinForm.metricTrace (g.nondegenerate x) (T x).toBilinForm * g x u v := by
  simp [traceFreeBilin_def]
private theorem metricTrace_self_eq_four (hdim : Module.finrank ℝ E = 4) (x : M) :
    (g x).toBilinForm.metricTrace (g.nondegenerate x) (g x).toBilinForm = 4 := by
  rw [LinearMap.BilinForm.metricTrace_self,
    (tangentSpaceCastModel I x).toLinearEquiv.finrank_eq, hdim]; norm_num
theorem metricTrace_traceFreeBilin (hdim : Module.finrank ℝ E = 4)
    (T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (x : M) :
    (g x).toBilinForm.metricTrace (g.nondegenerate x) (traceFreeBilin g T x).toBilinForm = 0 := by
  have hbil : (traceFreeBilin g T x).toBilinForm = (T x).toBilinForm -
      ((1 / 4 : ℝ) * (g x).toBilinForm.metricTrace (g.nondegenerate x) (T x).toBilinForm) •
        (g x).toBilinForm := by ext u v; simp
  rw [hbil, LinearMap.BilinForm.metricTrace_sub, LinearMap.BilinForm.metricTrace_smul,
    metricTrace_self_eq_four g hdim x]; ring

end DefsNoT2

variable [FiniteDimensional ℝ E] [T2Space M]
variable (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- Einstein tensor `G = Ric - (1/2) R g` of a smooth nondegenerate metric `g`. -/
def einsteinTensor (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  (g.leviCivitaConnection.ricciTensor x).toContinuousBilinearMap -
    ((1 / 2 : ℝ) * g.scalarCurvature g.leviCivitaConnection x) • g x
theorem einsteinTensor_def : einsteinTensor g = fun x ↦
    (g.leviCivitaConnection.ricciTensor x).toContinuousBilinearMap -
      ((1 / 2 : ℝ) * g.scalarCurvature g.leviCivitaConnection x) • g x := by rfl
@[simp] theorem einsteinTensor_apply (x : M) (u v : TangentSpace I x) :
    einsteinTensor g x u v = g.leviCivitaConnection.ricciTensor x u v -
      (1 / 2 : ℝ) * g.scalarCurvature g.leviCivitaConnection x * g x u v := by
  simp [einsteinTensor_def]
/-- Trace-free Ricci tensor `Ric - (1/4) R g` in 4 dimensions. -/
def traceFreeRicci (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  (g.leviCivitaConnection.ricciTensor x).toContinuousBilinearMap -
    ((1 / 4 : ℝ) * g.scalarCurvature g.leviCivitaConnection x) • g x
theorem traceFreeRicci_def : traceFreeRicci g = fun x ↦
    (g.leviCivitaConnection.ricciTensor x).toContinuousBilinearMap -
      ((1 / 4 : ℝ) * g.scalarCurvature g.leviCivitaConnection x) • g x := by rfl
@[simp] theorem traceFreeRicci_apply (x : M) (u v : TangentSpace I x) :
    traceFreeRicci g x u v = g.leviCivitaConnection.ricciTensor x u v -
      (1 / 4 : ℝ) * g.scalarCurvature g.leviCivitaConnection x * g x u v := by
  simp [traceFreeRicci_def]
/-- Unimodular gravity (UG) trace-free equation `Ric - (1/4) R g = κ (T - (1/4)(tr T) g)`. -/
def IsTraceFreeUGSolution (κ : ℝ)
    (T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) : Prop :=
  ∀ (x : M) (u v : TangentSpace I x), traceFreeRicci g x u v = κ * traceFreeBilin g T x u v
theorem isTraceFreeUGSolution_def (κ : ℝ)
    (T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    IsTraceFreeUGSolution g κ T ↔ ∀ (x : M) (u v : TangentSpace I x),
      traceFreeRicci g x u v = κ * traceFreeBilin g T x u v := Iff.rfl
theorem isTraceFreeUGSolution_iff (κ : ℝ)
    (T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    IsTraceFreeUGSolution g κ T ↔ ∀ (x : M) (u v : TangentSpace I x),
      g.leviCivitaConnection.ricciTensor x u v -
          (1 / 4 : ℝ) * g.scalarCurvature g.leviCivitaConnection x * g x u v =
        κ * (T x u v - (1 / 4 : ℝ) *
          (g x).toBilinForm.metricTrace (g.nondegenerate x) (T x).toBilinForm * g x u v) := by
  simp [isTraceFreeUGSolution_def]
/-- Effective spacetime-dependent cosmological function `Λ_int(x) = (1/4)(R + κ tr_g T)`. -/
def lambdaInt (κ : ℝ) (T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (x : M) :
    ℝ := (1 / 4 : ℝ) * (g.scalarCurvature g.leviCivitaConnection x +
  κ * (g x).toBilinForm.metricTrace (g.nondegenerate x) (T x).toBilinForm)
theorem lambdaInt_def (κ : ℝ) (T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    lambdaInt g κ T = fun x ↦ (1 / 4 : ℝ) * (g.scalarCurvature g.leviCivitaConnection x +
      κ * (g x).toBilinForm.metricTrace (g.nondegenerate x) (T x).toBilinForm) := by rfl
@[simp] theorem lambdaInt_apply (κ : ℝ)
    (T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (x : M) :
    lambdaInt g κ T x = (1 / 4 : ℝ) * (g.scalarCurvature g.leviCivitaConnection x +
      κ * (g x).toBilinForm.metricTrace (g.nondegenerate x) (T x).toBilinForm) := by rfl
/-- Einstein field equations with cosmological function `Λ`: `G + Λ g = κ T`. -/
def IsGRWithCosmologicalConst (κ : ℝ) (Λ : M → ℝ)
    (T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) : Prop :=
  ∀ (x : M) (u v : TangentSpace I x), einsteinTensor g x u v + Λ x * g x u v = κ * T x u v
theorem isGRWithCosmologicalConst_iff (κ : ℝ) (Λ : M → ℝ)
    (T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    IsGRWithCosmologicalConst g κ Λ T ↔ ∀ (x : M) (u v : TangentSpace I x),
      einsteinTensor g x u v + Λ x * g x u v = κ * T x u v := Iff.rfl

private theorem metricTrace_ricci_sub_smul (hdim : Module.finrank ℝ E = 4) (x : M) (c : ℝ) :
    (g x).toBilinForm.metricTrace (g.nondegenerate x) (g.leviCivitaConnection.ricciTensor x -
        (c * g.scalarCurvature g.leviCivitaConnection x) • (g x).toBilinForm) =
      (1 - 4 * c) * g.scalarCurvature g.leviCivitaConnection x := by
  rw [LinearMap.BilinForm.metricTrace_sub, LinearMap.BilinForm.metricTrace_smul,
    ← g.scalarCurvature_def, metricTrace_self_eq_four g hdim x]; ring
theorem metricTrace_traceFreeRicci (hdim : Module.finrank ℝ E = 4) (x : M) :
    (g x).toBilinForm.metricTrace (g.nondegenerate x) (traceFreeRicci g x).toBilinForm = 0 := by
  have hbil : (traceFreeRicci g x).toBilinForm = g.leviCivitaConnection.ricciTensor x -
      ((1 / 4 : ℝ) * g.scalarCurvature g.leviCivitaConnection x) • (g x).toBilinForm := by
    ext u v; simp
  rw [hbil, metricTrace_ricci_sub_smul g hdim x (1 / 4)]; ring
theorem metricTrace_einsteinTensor (hdim : Module.finrank ℝ E = 4) (x : M) :
    (g x).toBilinForm.metricTrace (g.nondegenerate x) (einsteinTensor g x).toBilinForm =
      -g.scalarCurvature g.leviCivitaConnection x := by
  have hbil : (einsteinTensor g x).toBilinForm = g.leviCivitaConnection.ricciTensor x -
      ((1 / 2 : ℝ) * g.scalarCurvature g.leviCivitaConnection x) • (g x).toBilinForm := by
    ext u v; simp
  rw [hbil, metricTrace_ricci_sub_smul g hdim x (1 / 2)]; ring

omit [T2Space M] in
private theorem mdifferentiableAt_trace_clm {Q : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y}
    (hQ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E) y (Q y))) (x : M) :
    MDiffAt (fun y ↦ LinearMap.trace ℝ (TangentSpace I y) (Q y).toLinearMap) x := by
  classical
  let e := trivializationAt E (TangentSpace I) x; let b := Module.finBasis ℝ E
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x
  have hnear : (fun y ↦ LinearMap.trace ℝ (TangentSpace I y) (Q y).toLinearMap) =ᶠ[𝓝 x]
      fun y ↦ ∑ i, e.localFrameCoeff I b i y (Q y (e.localFrame b i y)) :=
    Filter.eventually_of_mem (e.open_baseSet.mem_nhds hx) fun y hy ↦
      trace_eq_sum_localFrameCoeff I b hy _
  have hcoeff (i) : MDiffAt (fun y ↦ e.localFrameCoeff I b i y (Q y (e.localFrame b i y))) x :=
    mdifferentiableAt_localFrameCoeff b hx (((hQ x).mdifferentiableAt (by simp)).clm_bundle_apply
      ((contMDiffAt_localFrame_of_mem (n := 1) e b i hx).mdifferentiableAt one_ne_zero)) i
  have hsum : MDiffAt (fun y ↦ ∑ i, e.localFrameCoeff I b i y (Q y (e.localFrame b i y))) x := by
    simpa only [Finset.sum_fn] using MDifferentiableAt.sum (t := Finset.univ) fun i _ ↦ hcoeff i
  exact hsum.congr_of_eventuallyEq hnear

private theorem mdifferentiableAt_scalarCurvature (x : M) :
    MDiffAt (g.scalarCurvature g.leviCivitaConnection) x := by
  rw [(funext g.trace_ricciOpCLM).symm]; exact mdifferentiableAt_trace_clm g.contMDiff_ricciOpCLM x

private theorem contMDiff_bilin_raise
    {T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hT : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) y (T y))) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] E) y
      (((g y).toBilinForm.metricOp (g.nondegenerate y) (T y).toBilinForm).toContinuousLinearMap))
    := by
  refine (TauCeti.Manifold.contMDiff_hom_iff _).2 fun σ hσ ↦ ?_
  have hcovec : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (T y (σ y))) :=
    (TauCeti.Manifold.contMDiff_hom_iff (W := Bundle.Trivial M ℝ) (fun y ↦ T y (σ y))).2
      fun τ hτ y ↦ contMDiffAt_totalSpace_iff.2 ⟨contMDiffAt_id, by
        simpa [Trivial.eq_trivialization] using
          (contMDiffAt_totalSpace_iff.mp ((hT y).clm_bundle_apply₂ (hσ y) (hτ y))).2⟩
  refine (g.contMDiff_sharp le_rfl hcovec).congr fun y ↦ congrArg (TotalSpace.mk' E y) ?_
  rw [← sub_eq_zero]; refine (g.nondegenerate y).1 _ fun v ↦ ?_
  simp [g.apply_sharp_apply, ContinuousLinearMap.toBilinForm_apply]

private theorem mdifferentiableAt_metricTrace
    {T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hT : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) y (T y))) (x : M) :
    MDiffAt (fun y ↦ (g y).toBilinForm.metricTrace (g.nondegenerate y) (T y).toBilinForm) x := by
  have hfun : (fun y ↦ (g y).toBilinForm.metricTrace (g.nondegenerate y) (T y).toBilinForm) =
      fun y ↦ LinearMap.trace ℝ (TangentSpace I y)
        (((g y).toBilinForm.metricOp (g.nondegenerate y) (T y).toBilinForm).toContinuousLinearMap
          : TangentSpace I y →L[ℝ] TangentSpace I y).toLinearMap := by
    funext y; rw [LinearMap.BilinForm.metricTrace_def]; rfl
  rw [hfun]; exact mdifferentiableAt_trace_clm (contMDiff_bilin_raise g hT) x

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem mdifferentiableAt_clm₂_pair
    {T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hT : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) y (T y)))
    (x : M) ⦃σ τ : Π y : M, TangentSpace I y⦄
    (hσ : MDiffAt (T% σ) x) (hτ : MDiffAt (T% τ) x) : MDiffAt (fun y ↦ T y (σ y) (τ y)) x :=
  ((mdifferentiableAt_totalSpace I _).mp
    (((hT x).mdifferentiableAt (by simp)).clm_bundle_apply₂ hσ hτ)).2

private theorem mdifferentiableAt_lambdaInt (κ : ℝ)
    {T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hT : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) y (T y))) (x : M) :
    MDiffAt (lambdaInt g κ T) x := by
  rw [lambdaInt_def]; exact mdifferentiableAt_const.mul
    ((mdifferentiableAt_scalarCurvature g x).add
      (mdifferentiableAt_const.mul (mdifferentiableAt_metricTrace g hT x)))

omit [T2Space M] in
private theorem divBilin_smul_add_smul (a b : ℝ)
    {B₁ B₂ : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {x : M}
    (hB₁ : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ B₁ y (σ y) (τ y)) x)
    (hB₂ : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ B₂ y (σ y) (τ y)) x) (v : TangentSpace I x) :
    g.divBilin g.leviCivitaConnection (fun y ↦ a • B₁ y + b • B₂ y) x v =
      a * g.divBilin g.leviCivitaConnection B₁ x v +
        b * g.divBilin g.leviCivitaConnection B₂ x v := by
  let cov := g.leviCivitaConnection; let bs := Module.finBasis ℝ (TangentSpace I x)
  have hcomb : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ (a • B₁ y + b • B₂ y) (σ y) (τ y)) x := fun _ _ hσ hτ ↦
    (mdifferentiableAt_const.mul (hB₁ hσ hτ)).add (mdifferentiableAt_const.mul (hB₂ hσ hτ))
  rw [g.divBilin_eq_sum_dualBasis cov _ x bs v, g.divBilin_eq_sum_dualBasis cov B₁ x bs v,
    g.divBilin_eq_sum_dualBasis cov B₂ x bs v, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [cov.derivBilinearTensor_apply_eq_extend hcomb, cov.derivBilinearTensor_apply_eq_extend hB₁,
    cov.derivBilinearTensor_apply_eq_extend hB₂]
  let f₁ : M → ℝ := fun y ↦ B₁ y (extend E (bs i) y) (extend E v y)
  let f₂ : M → ℝ := fun y ↦ B₂ y (extend E (bs i) y) (extend E v y)
  have hm₁ : MDiffAt (fun y ↦ (a • f₁) y) x := mdifferentiableAt_const.mul
    (hB₁ (mdifferentiableAt_extend I E (bs i)) (mdifferentiableAt_extend I E v))
  have hm₂ : MDiffAt (fun y ↦ (b • f₂) y) x := mdifferentiableAt_const.mul
    (hB₂ (mdifferentiableAt_extend I E (bs i)) (mdifferentiableAt_extend I E v))
  have hf : (fun y ↦ (a • B₁ y + b • B₂ y) (extend E (bs i) y) (extend E v y)) =
      fun y ↦ (a • f₁) y + (b • f₂) y := rfl
  rw [hf, mvfderiv_fun_add hm₁ hm₂, TauCeti.mvfderiv_const_smul_field,
    TauCeti.mvfderiv_const_smul_field]
  simp only [add_apply, smul_apply, smul_eq_mul]; ring

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem mdifferentiableAt_scalar_smul_metric {φ : M → ℝ} {x : M} (hφ : MDiffAt φ x) :
    ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ (φ y • g y) (σ y) (τ y)) x := fun _ _ hσ hτ ↦
  hφ.mul (g.mdifferentiableAt_apply hσ hτ)

omit [T2Space M] in
private theorem divBilin_scalar_smul_metric {φ : M → ℝ} {x : M} (hφ : MDiffAt φ x)
    (v : TangentSpace I x) :
    g.divBilin g.leviCivitaConnection (fun y ↦ φ y • g y) x v = mvfderiv I φ x v := by
  let cov := g.leviCivitaConnection; let b := Module.finBasis ℝ (TangentSpace I x)
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  have hpar := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.isParallelBilin
  have hterm (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
      cov.derivBilinearTensor (fun y ↦ φ y • g y) x (b i) v (d i) =
        g x (b i) v * mvfderiv I φ x (d i) := by
    rw [cov.derivBilinearTensor_apply_eq_extend (mdifferentiableAt_scalar_smul_metric g hφ)]
    have hf : (fun y ↦ (φ y • g y) (extend E (b i) y) (extend E v y)) =
        fun y ↦ φ y * g y (extend E (b i) y) (extend E v y) := rfl
    rw [hf, mvfderiv_fun_mul hφ (g.mdifferentiableAt_apply (mdifferentiableAt_extend I E (b i))
      (mdifferentiableAt_extend I E v))]
    have h0 := (isParallelBilin_iff _ _).1 hpar x (d i) (b i) v
    rw [cov.derivBilinearTensor_apply_eq_extend (fun _ _ hσ hτ ↦ g.mdifferentiableAt_apply hσ hτ)]
      at h0
    simp only [add_apply, smul_apply, smul_eq_mul, extend_apply_self] at h0 ⊢
    linear_combination (φ x) * h0
  rw [g.divBilin_eq_sum_dualBasis cov _ x b v]
  change ∑ i, cov.derivBilinearTensor (fun y ↦ φ y • g y) x (b i) v (d i) = mvfderiv I φ x v
  simp_rw [hterm, ← smul_eq_mul, ← map_smul, ← map_sum]
  have hrepr (i) : g x (b i) v = d.repr v i := by
    rw [LinearMap.BilinForm.dualBasis_repr_apply, ContinuousLinearMap.toBilinForm_apply,
      g.apply_comm]
  rw [show ∑ i, g x (b i) v • d i = v by simp_rw [hrepr]; exact d.sum_repr v]

private theorem mdifferentiableAt_einsteinTensor_apply (x : M)
    ⦃σ τ : Π y : M, TangentSpace I y⦄ (hσ : MDiffAt (T% σ) x) (hτ : MDiffAt (T% τ) x) :
    MDiffAt (fun y ↦ einsteinTensor g y (σ y) (τ y)) x := by
  simp only [einsteinTensor_apply]
  exact (g.leviCivitaConnection.mdifferentiableAt_ricciTensor_apply hσ hτ).sub
    ((mdifferentiableAt_const.mul (mdifferentiableAt_scalarCurvature g x)).mul
      (g.mdifferentiableAt_apply hσ hτ))

/-- Contracted Bianchi identity: the Einstein tensor is identically divergence-free (`div_g G = 0`).
-/
theorem divBilin_einsteinTensor_eq_zero (x : M) (v : TangentSpace I x) :
    g.divBilin g.leviCivitaConnection (einsteinTensor g) x v = 0 := by
  let cov := g.leviCivitaConnection
  have hR : MDiffAt (fun y ↦ (1 / 2 : ℝ) * g.scalarCurvature cov y) x :=
    mdifferentiableAt_const.mul (mdifferentiableAt_scalarCurvature g x)
  have heq : einsteinTensor g = fun y ↦ (1 : ℝ) • (cov.ricciTensor y).toContinuousBilinearMap +
      (-1 : ℝ) • (((1 / 2 : ℝ) * g.scalarCurvature cov y) • g y) := by
    funext y; ext u w; dsimp only [cov]; simp [einsteinTensor_apply, sub_eq_add_neg]
  rw [heq, divBilin_smul_add_smul g 1 (-1) (fun _ _ hσ hτ ↦
      cov.mdifferentiableAt_ricciTensor_apply hσ hτ) (mdifferentiableAt_scalar_smul_metric g hR) v,
    divBilin_scalar_smul_metric g hR v, show (fun y ↦ (1 / 2 : ℝ) * g.scalarCurvature cov y) =
      (1 / 2 : ℝ) • g.scalarCurvature cov from rfl,
    TauCeti.mvfderiv_const_smul_field, smul_apply, smul_eq_mul]
  linarith [g.two_mul_divBilin_ricciTensor_eq_mvfderiv_scalarCurvature x v]

/-- Covariant equivalence between the trace-free UG equations and GR with
`Λ_int = (1/4)(R + κ tr T)`. -/
theorem isTraceFreeUGSolution_iff_grWithLambdaInt (κ : ℝ)
    (T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    IsTraceFreeUGSolution g κ T ↔ IsGRWithCosmologicalConst g κ (lambdaInt g κ T) T := by
  simp only [isTraceFreeUGSolution_iff, isGRWithCosmologicalConst_iff, einsteinTensor_apply,
    lambdaInt_apply]
  constructor <;> intro h x u v <;> have h0 := h x u v <;> linarith

/-- In dimension `4`, any `Λ` with `G + Λ g = κ T` equals `Λ_int = (1/4)(R + κ tr T)`. -/
theorem eq_lambdaInt_of_isGRWithCosmologicalConst (hdim : Module.finrank ℝ E = 4) (κ : ℝ)
    (Λ : M → ℝ) (T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (hgr : IsGRWithCosmologicalConst g κ Λ T) (x : M) : Λ x = lambdaInt g κ T x := by
  have heq : (einsteinTensor g x).toBilinForm + Λ x • (g x).toBilinForm =
      κ • (T x).toBilinForm := by
    ext u v; simpa only [LinearMap.BilinForm.add_apply, LinearMap.smul_apply,
      ContinuousLinearMap.toBilinForm_apply, smul_eq_mul] using hgr x u v
  have htr := congrArg ((g x).toBilinForm.metricTrace (g.nondegenerate x)) heq
  rw [LinearMap.BilinForm.metricTrace_add, LinearMap.BilinForm.metricTrace_smul,
    LinearMap.BilinForm.metricTrace_smul, metricTrace_einsteinTensor g hdim x,
    metricTrace_self_eq_four g hdim x] at htr
  rw [lambdaInt_apply]; linarith

/-- Contracted Bianchi non-conservation (`Eqs. (23)`–`(25)`): `κ (div_g T)_x(v) = d(Λ_int)_x(v)`.
-/
theorem smul_divBilin_eq_mvfderiv_lambdaInt (κ : ℝ)
    {T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hsol : IsTraceFreeUGSolution g κ T) (hT : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) y (T y)))
    (x : M) (v : TangentSpace I x) :
    κ • g.divBilin g.leviCivitaConnection T x v = mvfderiv I (lambdaInt g κ T) x v := by
  have hgr := (isTraceFreeUGSolution_iff_grWithLambdaInt g κ T).1 hsol
  have heq : (fun y ↦ κ • T y + (0 : ℝ) • T y) =
      fun y ↦ (1 : ℝ) • einsteinTensor g y + (1 : ℝ) • (lambdaInt g κ T y • g y) := by
    funext y; ext u v'; simpa only [add_apply, smul_apply, smul_eq_mul, zero_mul, add_zero,
      one_mul] using (hgr y u v').symm
  have hL := mdifferentiableAt_lambdaInt g κ hT x
  have hdiv := congrArg (fun B ↦ g.divBilin g.leviCivitaConnection B x v) heq
  rw [divBilin_smul_add_smul g κ 0 (mdifferentiableAt_clm₂_pair hT x)
      (mdifferentiableAt_clm₂_pair hT x) v, zero_mul, add_zero,
    divBilin_smul_add_smul g 1 1 (mdifferentiableAt_einsteinTensor_apply g x)
      (mdifferentiableAt_scalar_smul_metric g hL) v,
    one_mul, one_mul, divBilin_einsteinTensor_eq_zero g x v, zero_add,
    divBilin_scalar_smul_metric g hL v] at hdiv; exact hdiv

/-- Pointwise equivalence between local energy-momentum conservation and `d Λ_int = 0`. -/
theorem divBilin_eq_zero_iff_mvfderiv_lambdaInt_eq_zero_at {κ : ℝ} (hκ : κ ≠ 0)
    {T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hsol : IsTraceFreeUGSolution g κ T) (hT : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) y (T y))) (x : M) :
    g.divBilin g.leviCivitaConnection T x = 0 ↔ mvfderiv I (lambdaInt g κ T) x = 0 := by
  constructor <;> intro h <;> ext v <;>
    have h0 := smul_divBilin_eq_mvfderiv_lambdaInt g κ hsol hT x v
  · rw [h, LinearMap.zero_apply, smul_zero] at h0; exact h0.symm
  · rw [h, zero_apply, smul_eq_zero] at h0; exact h0.resolve_left hκ

/-- Global equivalence between `div_g T = 0` and `d Λ_int = 0`. -/
theorem divBilin_eq_zero_iff_mvfderiv_lambdaInt_eq_zero {κ : ℝ} (hκ : κ ≠ 0)
    {T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hsol : IsTraceFreeUGSolution g κ T) (hT : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) y (T y))) :
    (∀ x : M, g.divBilin g.leviCivitaConnection T x = 0) ↔
      ∀ x : M, mvfderiv I (lambdaInt g κ T) x = 0 :=
  forall_congr' fun x ↦ divBilin_eq_zero_iff_mvfderiv_lambdaInt_eq_zero_at g hκ hsol hT x

/-- On a connected manifold, `div_g T = 0` forces `Λ_int` to be constant (`Eq. (25)`). -/
theorem lambdaInt_eq_of_divBilin_eq_zero [PreconnectedSpace M] {κ : ℝ} (hκ : κ ≠ 0)
    {T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hsol : IsTraceFreeUGSolution g κ T) (hT : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) y (T y)))
    (hdiv : ∀ x : M, g.divBilin g.leviCivitaConnection T x = 0) (x y : M) :
    lambdaInt g κ T x = lambdaInt g κ T y := by
  have hzero : ∀ z : M, mfderiv I 𝓘(ℝ) (lambdaInt g κ T) z = 0 := fun z ↦ by
    rw [← TauCeti.mvfderiv_eq_zero_iff]
    exact (divBilin_eq_zero_iff_mvfderiv_lambdaInt_eq_zero_at g hκ hsol hT z).1 (hdiv z)
  exact MDifferentiable.apply_eq_of_mfderiv_eq_zero
    (fun z ↦ mdifferentiableAt_lambdaInt g κ hT z) hzero x y

/-- Strategy B covariant equivalence (`Eq. (31)`): trace-free UG holds iff `G = κ T_tot`. -/
theorem isTraceFreeUGSolution_iff_einsteinTensor_eq_totalStressEnergy {κ : ℝ} (hκ : κ ≠ 0)
    (T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    IsTraceFreeUGSolution g κ T ↔ ∀ (x : M) (u v : TangentSpace I x),
      einsteinTensor g x u v = κ * totalStressEnergy g κ T (lambdaInt g κ T) x u v := by
  rw [isTraceFreeUGSolution_iff_grWithLambdaInt, isGRWithCosmologicalConst_iff]
  refine forall₃_congr fun x u v ↦ ?_
  rw [totalStressEnergy_apply, show κ * (T x u v - lambdaInt g κ T x / κ * g x u v) =
    κ * T x u v - lambdaInt g κ T x * g x u v by field_simp]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Strategy B total stress-energy conservation (`main.tex` Eq. `(32)`): `div_g T_tot = 0`. -/
theorem divBilin_totalStressEnergy_eq_zero {κ : ℝ} (hκ : κ ≠ 0)
    {T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hsol : IsTraceFreeUGSolution g κ T) (hT : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) y (T y)))
    (x : M) (v : TangentSpace I x) :
    g.divBilin g.leviCivitaConnection (totalStressEnergy g κ T (lambdaInt g κ T)) x v = 0 := by
  have hneg : (fun y ↦ -(lambdaInt g κ T y / κ)) = (-(1 / κ)) • lambdaInt g κ T :=
    funext fun y ↦ by change -(lambdaInt g κ T y / κ) = -(1 / κ) * lambdaInt g κ T y; ring
  have hL : MDiffAt (fun y ↦ -(lambdaInt g κ T y / κ)) x :=
    hneg ▸ mdifferentiableAt_const.mul (mdifferentiableAt_lambdaInt g κ hT x)
  have htot : totalStressEnergy g κ T (lambdaInt g κ T) =
      fun y ↦ (1 : ℝ) • T y + (1 : ℝ) • ((-(lambdaInt g κ T y / κ)) • g y) := by
    funext y; ext u w; simp [totalStressEnergy_def]
  rw [htot, divBilin_smul_add_smul g 1 1 (mdifferentiableAt_clm₂_pair hT x)
      (mdifferentiableAt_scalar_smul_metric g hL) v, one_mul, one_mul,
    divBilin_scalar_smul_metric g hL v, hneg, TauCeti.mvfderiv_const_smul_field, smul_apply,
    smul_eq_mul]
  have hbi := smul_divBilin_eq_mvfderiv_lambdaInt g κ hsol hT x v
  simp only [smul_eq_mul] at hbi; rw [← hbi]; field_simp; ring

end GeneralCovariantUG

/-! ### 2. Wormhole Non-Conservation Current `J^r` and Strategy A -/

section RadialCurrentAndStrategyA

/-- Radial current `J^r(r) = (1 - b/r)(α ρ' + (2/r) α (1 - β) ρ)` (`main.tex` Eq. `(26)`). -/
def radialCurrent (κ r₀ α β r : ℝ) : ℝ := radialMetricFactor r₀ (xi α β) r *
  (α * deriv (rho κ r₀ α β) r + (2 / r) * α * (1 - β) * rho κ r₀ α β r)
theorem radialCurrent_def (κ r₀ α β : ℝ) : radialCurrent κ r₀ α β = fun r ↦
    radialMetricFactor r₀ (xi α β) r *
      (α * deriv (rho κ r₀ α β) r + (2 / r) * α * (1 - β) * rho κ r₀ α β r) := by rfl
@[simp] theorem radialCurrent_apply (κ r₀ α β r : ℝ) : radialCurrent κ r₀ α β r =
    radialMetricFactor r₀ (xi α β) r *
      (α * deriv (rho κ r₀ α β) r + (2 / r) * α * (1 - β) * rho κ r₀ α β r) := by rfl

private theorem radialCurrent_bracket_eq {κ r₀ α β r : ℝ} (hfl : FlaringOutInequality α β)
    (hκ : κ ≠ 0) (hr₀ : 0 < r₀) (hr : 0 < r) :
    α * deriv (rho κ r₀ α β) r + (2 / r) * α * (1 - β) * rho κ r₀ α β r =
      (α * xi α β * (xi α β - 2 * β) / (κ * (α + 1))) * r₀ ^ (-xi α β) * r ^ (xi α β - 3) := by
  have hpow : r ^ (xi α β - 3) = r ^ (xi α β - 2) / r := by
    rw [show xi α β - 3 = (xi α β - 2) - 1 by ring, Real.rpow_sub_one hr.ne', div_eq_mul_inv]
  rw [(hasDerivAt_rho (r₀ := r₀) hfl hκ hr₀ hr).deriv,
    rho_eq_compact hκ hfl.alpha_add_one_ne_zero hfl.denom_ne_zero hr₀ hr, hpow]
  field_simp [hr.ne', hκ, hfl.alpha_add_one_ne_zero]; ring

/-- Compact power-law evaluation of `J^r(r)` (`main.tex` Eq. `(27)`). -/
theorem radialCurrent_eq_compact {κ r₀ α β r : ℝ} (hfl : FlaringOutInequality α β)
    (hκ : κ ≠ 0) (hr₀ : 0 < r₀) (hr : 0 < r) : radialCurrent κ r₀ α β r =
      (α * xi α β * (xi α β - 2 * β) / (κ * (α + 1))) * r₀ ^ (-xi α β) *
        (r ^ (xi α β - 3) - r₀ ^ (-xi α β) * r ^ (2 * xi α β - 3)) := by
  rw [radialCurrent_apply, radialCurrent_bracket_eq hfl hκ hr₀ hr, radialMetricFactor_def]
  have hmul : (r / r₀) ^ xi α β * r ^ (xi α β - 3) = r₀ ^ (-xi α β) * r ^ (2 * xi α β - 3) := by
    rw [Real.div_rpow hr.le hr₀.le, div_eq_mul_inv, ← Real.rpow_neg hr₀.le,
      mul_right_comm _ (r₀ ^ (-xi α β)), ← Real.rpow_add hr, mul_comm _ (r₀ ^ (-xi α β)),
      show xi α β + (xi α β - 3) = 2 * xi α β - 3 by ring]
  linear_combination -((α * xi α β * (xi α β - 2 * β) / (κ * (α + 1))) * r₀ ^ (-xi α β)) * hmul

/-- Consistency with radial non-conservation `g^{rr} Λ'_int = κ J^r` (`Eqs. (25)`, `(46)`). -/
theorem radialCurrent_eq_neg_f_mul_lambdaIntDeriv {κ Λinf r₀ α β r : ℝ}
    (hfl : FlaringOutInequality α β) (hκ : κ ≠ 0) (hr₀ : 0 < r₀) (hr : 0 < r) :
    -radialMetricFactor r₀ (xi α β) r * deriv (lambdaIntProfile Λinf r₀ α β) r =
      κ * radialCurrent κ r₀ α β r := by
  rw [(hasDerivAt_lambdaIntProfile_eq_neg_kappa_conservation (Λinf := Λinf) (r₀ := r₀)
    hfl hκ hr₀ hr).deriv, radialCurrent_apply]; ring

/-- Vanishing of `J^r` characterizes the Strategy A curve `β = ξ / 2` (`main.tex` Eq. `(28)`). -/
theorem radialCurrent_eq_zero_iff_beta_eq_xi_div_two {κ r₀ α β r : ℝ}
    (hfl : FlaringOutInequality α β) (hκ : 0 < κ) (hr₀ : 0 < r₀) (hr : r₀ < r) :
    radialCurrent κ r₀ α β r = 0 ↔ β = xi α β / 2 := by
  have hrpos : 0 < r := lt_trans hr₀ hr
  have hf_ne : radialMetricFactor r₀ (xi α β) r ≠ 0 := by
    rw [radialMetricFactor_def]
    linarith [Real.rpow_lt_one_of_one_lt_of_neg ((one_lt_div hr₀).2 hr) hfl.xi_neg]
  rw [radialCurrent_apply, radialCurrent_bracket_eq hfl hκ.ne' hr₀ hrpos, mul_eq_zero,
    or_iff_right_of_imp (fun h ↦ absurd h hf_ne)]
  simp only [mul_eq_zero, div_eq_zero_iff, hfl.alpha_ne_zero, hfl.xi_neg.ne,
    mul_ne_zero hκ.ne' hfl.alpha_add_one_ne_zero, (Real.rpow_pos_of_pos hr₀ _).ne',
    (Real.rpow_pos_of_pos hrpos _).ne', false_or, or_false, sub_eq_zero]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Vanishing of `J^r` characterizes `β = β_A(α) = -(1 + α) / (2α)` (`main.tex` Eq. `(37)`). -/
theorem radialCurrent_eq_zero_iff_betaA {κ r₀ α β r : ℝ}
    (hfl : FlaringOutInequality α β) (hκ : 0 < κ) (hr₀ : 0 < r₀) (hr : r₀ < r) :
    radialCurrent κ r₀ α β r = 0 ↔ β = betaA α := by
  rw [radialCurrent_eq_zero_iff_beta_eq_xi_div_two hfl hκ hr₀ hr]
  exact ⟨fun h ↦ (eq_xiA_and_betaA_of_beta_eq_xi_div_two hfl h).2.2,
    fun h ↦ by rw [h, xi_betaA hfl.alpha_ne_zero, betaA_eq_xiA_div_two hfl.alpha_ne_zero]⟩

/-- Along Strategy A (`α > 0`, `β = β_A(α)`), `J^r` vanishes identically. -/
theorem radialCurrent_betaA_eq_zero {κ r₀ α r : ℝ} (hα : 0 < α) (hκ : 0 < κ) (hr₀ : 0 < r₀)
    (hr : r₀ < r) : radialCurrent κ r₀ α (betaA α) r = 0 :=
  (radialCurrent_eq_zero_iff_betaA (flaringOutInequality_betaA hα) hκ hr₀ hr).2 rfl

/-- Exact Strategy A benchmark at `α = 1`, `β = -1`, `ξ = -2`. -/
theorem radialCurrent_one_neg_one_eq_zero {κ r₀ r : ℝ} (hκ : 0 < κ) (hr₀ : 0 < r₀) (hr : r₀ < r) :
    radialCurrent κ r₀ 1 (-1) r = 0 := by
  simpa only [betaA_one] using radialCurrent_betaA_eq_zero (κ := κ) zero_lt_one hκ hr₀ hr

end RadialCurrentAndStrategyA

/-! ### 3. Strategy B Effective Inhomogeneous Vacuum Fluid -/

section StrategyBFluid

/-- Effective vacuum energy density `ρ_Λ(r) = -Λ(r) / κ` on `(+,-,-,-)`
(repair of `main.tex:451`). -/
def rhoLambda (Λ : ℝ → ℝ) (κ r : ℝ) : ℝ := -(Λ r / κ)
theorem rhoLambda_def (Λ : ℝ → ℝ) (κ : ℝ) : rhoLambda Λ κ = fun r ↦ -(Λ r / κ) := by rfl
@[simp] theorem rhoLambda_apply (Λ : ℝ → ℝ) (κ r : ℝ) :
    rhoLambda Λ κ r = -(Λ r / κ) := by rfl
/-- Effective vacuum pressure `p_Λ(r) = -ρ_Λ(r) = Λ(r) / κ` (`main.tex:453`). -/
def pLambda (Λ : ℝ → ℝ) (κ r : ℝ) : ℝ := -rhoLambda Λ κ r
theorem pLambda_def (Λ : ℝ → ℝ) (κ : ℝ) : pLambda Λ κ = fun r ↦ -rhoLambda Λ κ r := by rfl
@[simp] theorem pLambda_apply (Λ : ℝ → ℝ) (κ r : ℝ) : pLambda Λ κ r = -rhoLambda Λ κ r := by rfl
/-- Strategy B total energy density `ρ_tot = ρ + ρ_Λ = ρ - Λ / κ` (`main.tex:458`). -/
def rhoTot (Λ : ℝ → ℝ) (κ r₀ α β r : ℝ) : ℝ := rho κ r₀ α β r + rhoLambda Λ κ r
theorem rhoTot_def (Λ : ℝ → ℝ) (κ r₀ α β : ℝ) :
    rhoTot Λ κ r₀ α β = fun r ↦ rho κ r₀ α β r + rhoLambda Λ κ r := by rfl
@[simp] theorem rhoTot_apply (Λ : ℝ → ℝ) (κ r₀ α β r : ℝ) :
    rhoTot Λ κ r₀ α β r = rho κ r₀ α β r + rhoLambda Λ κ r := by rfl
/-- Strategy B total radial pressure `p_r^tot = α ρ - ρ_Λ = α ρ + Λ / κ` (`main.tex:459`). -/
def prTot (Λ : ℝ → ℝ) (κ r₀ α β r : ℝ) : ℝ := pr κ r₀ α β r - rhoLambda Λ κ r
theorem prTot_def (Λ : ℝ → ℝ) (κ r₀ α β : ℝ) :
    prTot Λ κ r₀ α β = fun r ↦ pr κ r₀ α β r - rhoLambda Λ κ r := by rfl
@[simp] theorem prTot_apply (Λ : ℝ → ℝ) (κ r₀ α β r : ℝ) :
    prTot Λ κ r₀ α β r = pr κ r₀ α β r - rhoLambda Λ κ r := by rfl
/-- Strategy B total tangential pressure `p_t^tot = α β ρ - ρ_Λ = α β ρ + Λ / κ`
(`main.tex:460`). -/
def ptTot (Λ : ℝ → ℝ) (κ r₀ α β r : ℝ) : ℝ := pt κ r₀ α β r - rhoLambda Λ κ r
theorem ptTot_def (Λ : ℝ → ℝ) (κ r₀ α β : ℝ) :
    ptTot Λ κ r₀ α β = fun r ↦ pt κ r₀ α β r - rhoLambda Λ κ r := by rfl
@[simp] theorem ptTot_apply (Λ : ℝ → ℝ) (κ r₀ α β r : ℝ) :
    ptTot Λ κ r₀ α β r = pt κ r₀ α β r - rhoLambda Λ κ r := by rfl
/-- Effective radial EoS parameter `w_r^(eff) = p_r^tot / ρ_tot` (`main.tex:465`). -/
def wrEff (Λ : ℝ → ℝ) (κ r₀ α β r : ℝ) : ℝ := prTot Λ κ r₀ α β r / rhoTot Λ κ r₀ α β r
theorem wrEff_def (Λ : ℝ → ℝ) (κ r₀ α β : ℝ) :
    wrEff Λ κ r₀ α β = fun r ↦ prTot Λ κ r₀ α β r / rhoTot Λ κ r₀ α β r := by rfl
@[simp] theorem wrEff_apply (Λ : ℝ → ℝ) (κ r₀ α β r : ℝ) :
    wrEff Λ κ r₀ α β r = prTot Λ κ r₀ α β r / rhoTot Λ κ r₀ α β r := by rfl
/-- Effective tangential EoS `w_t^(eff) = p_t^tot / ρ_tot` (repair of `main.tex:466`). -/
def wtEff (Λ : ℝ → ℝ) (κ r₀ α β r : ℝ) : ℝ := ptTot Λ κ r₀ α β r / rhoTot Λ κ r₀ α β r
theorem wtEff_def (Λ : ℝ → ℝ) (κ r₀ α β : ℝ) :
    wtEff Λ κ r₀ α β = fun r ↦ ptTot Λ κ r₀ α β r / rhoTot Λ κ r₀ α β r := by rfl
@[simp] theorem wtEff_apply (Λ : ℝ → ℝ) (κ r₀ α β r : ℝ) :
    wtEff Λ κ r₀ α β r = ptTot Λ κ r₀ α β r / rhoTot Λ κ r₀ α β r := by rfl

private theorem rho_eq_scaled {κ r₀ α β r : ℝ} (hκ : κ ≠ 0)
    (hd : 1 + α * (2 * β - 1) ≠ 0) (hr₀ : 0 < r₀) (hr : 0 < r) :
    rho κ r₀ α β r =
      (2 / (κ * (1 + α * (2 * β - 1)))) * r₀ ^ (-2 : ℝ) * (r / r₀) ^ (xi α β - 2) := by
  have hexp : -4 * α * (β - 1) / (1 + (2 * β - 1) * α) = xi α β - 2 := (xi_sub_two_eq hd).symm
  have hr₀exp : r₀ ^ (-2 : ℝ) * r₀ ^ (-(xi α β - 2)) = r₀ ^ (-xi α β) := by
    rw [← Real.rpow_add hr₀]; congr 1; ring
  rw [rho_def, throatConst_eq_rpow_neg_xi, hexp, Real.div_rpow hr.le hr₀.le,
    div_eq_mul_inv _ (r₀ ^ _), ← Real.rpow_neg hr₀.le, ← hr₀exp]
  field_simp [hκ, hd]

theorem rhoTot_add_prTot {Λ : ℝ → ℝ} {κ r₀ α β r : ℝ} (hκ : κ ≠ 0)
    (hd : 1 + α * (2 * β - 1) ≠ 0) (hr₀ : 0 < r₀) (hr : 0 < r) :
    rhoTot Λ κ r₀ α β r + prTot Λ κ r₀ α β r = rho κ r₀ α β r + pr κ r₀ α β r := by
  rw [rhoTot_apply, prTot_apply, rhoLambda_apply]
  simpa [sub_neg_eq_add, sub_eq_add_neg] using rho_add_pr_strategyB_eq Λ hκ hd hr₀ hr

theorem wrEff_eq {Λ : ℝ → ℝ} {κ r₀ α β r : ℝ} (hκ : κ ≠ 0)
    (hd : 1 + α * (2 * β - 1) ≠ 0) (hr₀ : 0 < r₀) (hr : 0 < r)
    (htot : rhoTot Λ κ r₀ α β r ≠ 0) :
    wrEff Λ κ r₀ α β r =
      (α * rho κ r₀ α β r - rhoLambda Λ κ r) / (rho κ r₀ α β r + rhoLambda Λ κ r) := by
  have htot' : rho κ r₀ α β r + rhoLambda Λ κ r ≠ 0 := by
    simpa only [rhoTot_apply] using htot
  have hadd := rhoTot_add_prTot (Λ := Λ) hκ hd hr₀ hr
  apply add_right_cancel (b := (1 : ℝ))
  rw [wrEff_apply, div_add_one htot, div_add_one htot', add_comm (prTot Λ κ r₀ α β r), hadd,
    pr_def, rhoTot_apply]
  congr 1; ring

theorem wtEff_eq {Λ : ℝ → ℝ} {κ r₀ α β r : ℝ} (hκ : κ ≠ 0)
    (hd : 1 + α * (2 * β - 1) ≠ 0) (hr₀ : 0 < r₀) (hr : 0 < r)
    (htot : rhoTot Λ κ r₀ α β r ≠ 0) :
    wtEff Λ κ r₀ α β r =
      (α * β * rho κ r₀ α β r - rhoLambda Λ κ r) / (rho κ r₀ α β r + rhoLambda Λ κ r) := by
  have htot' : rho κ r₀ α β r + rhoLambda Λ κ r ≠ 0 := by
    simpa only [rhoTot_apply] using htot
  have hrho := rho_eq_scaled (κ := κ) (r₀ := r₀) (α := α) (β := β) (r := r) hκ hd hr₀ hr
  rw [wtEff_apply, rhoTot_apply, eq_div_iff htot', div_mul_cancel₀ _ htot', ptTot_apply,
    pt_def, hrho]

/-- Erratum counterexample (`main.tex:466`): omitting `\frac` renders
`(α β ρ - ρ_Λ)(ρ + ρ_Λ)`, disagreeing with `wtEff = p_t^tot / ρ_tot` at `(α, β) = (2, 0)`
under both the repaired `(+,-,-,-)` sign `ρ_Λ = -Λ / κ` and the paper's `(-,+,+,+)` sign
`+Λ / κ`. -/
theorem erratum_wtEff_missing_frac :
    let L := lambdaIntProfile 0 1 2 0
    ParamGreen 2 0 ∧
      rhoTot L 1 1 2 0 2 = -5 / 256 ∧
      rhoTot L 1 1 2 0 2 ≠ 0 ∧
      wtEff L 1 1 2 0 2 = -3 / 5 ∧
      (2 * 0 * rho 1 1 2 0 2 - rhoLambda L 1 2) *
          (rho 1 1 2 0 2 + rhoLambda L 1 2) ≠
        wtEff L 1 1 2 0 2 ∧
      rho 1 1 2 0 2 + L 2 / 1 = 1 / 256 ∧
      rho 1 1 2 0 2 + L 2 / 1 ≠ 0 ∧
      (2 * 0 * rho 1 1 2 0 2 - L 2 / 1) * (rho 1 1 2 0 2 + L 2 / 1) = -3 / 65536 ∧
      (2 * 0 * rho 1 1 2 0 2 - L 2 / 1) / (rho 1 1 2 0 2 + L 2 / 1) = -3 ∧
      (2 * 0 * rho 1 1 2 0 2 - L 2 / 1) * (rho 1 1 2 0 2 + L 2 / 1) ≠
        (2 * 0 * rho 1 1 2 0 2 - L 2 / 1) / (rho 1 1 2 0 2 + L 2 / 1) := by
  have hd : 1 + (2 : ℝ) * (2 * 0 - 1) ≠ 0 := by norm_num
  have hxi : xi 2 0 = -6 := by rw [xi_def]; norm_num
  have hrho : rho 1 1 2 0 2 = -1 / 128 := by
    rw [rho_eq_compact one_ne_zero (by norm_num : (2 : ℝ) + 1 ≠ 0) hd zero_lt_one
      (by norm_num : (0 : ℝ) < 2), hxi]
    norm_num [Real.rpow_neg]
  have hlam : lambdaIntProfile 0 1 2 0 2 = 3 / 256 := by
    rw [lambdaIntProfile_apply, hxi]; norm_num [Real.rpow_neg]
  have htot_val : rhoTot (lambdaIntProfile 0 1 2 0) 1 1 2 0 2 = -5 / 256 := by
    rw [rhoTot_apply, rhoLambda_apply, hrho, hlam]; norm_num
  have htot_ne : rhoTot (lambdaIntProfile 0 1 2 0) 1 1 2 0 2 ≠ 0 := by
    rw [htot_val]; norm_num
  have hwt : wtEff (lambdaIntProfile 0 1 2 0) 1 1 2 0 2 = -3 / 5 := by
    rw [wtEff_eq one_ne_zero hd zero_lt_one (by norm_num) htot_ne, rhoLambda_apply, hrho, hlam]
    norm_num
  refine ⟨by rw [paramGreen_iff, hxi]; norm_num, htot_val, htot_ne, hwt, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hwt, rhoLambda_apply, hrho, hlam]; norm_num
  · rw [hrho, hlam]; norm_num
  · rw [hrho, hlam]; norm_num
  · rw [hrho, hlam]; norm_num
  · rw [hrho, hlam]; norm_num
  · rw [hrho, hlam]; norm_num

/-- Integral form of `Λ_int(r)` (`main.tex:476-480`). -/
theorem lambdaIntProfile_eq_throat_sub_integral {κ Λinf r₀ α β r : ℝ}
    (hfl : FlaringOutInequality α β) (hκ : κ ≠ 0) (hr₀ : 0 < r₀) (hr : r₀ ≤ r) :
    lambdaIntProfile Λinf r₀ α β r = lambdaIntProfile Λinf r₀ α β r₀ -
      κ * ∫ s in r₀..r, (α * deriv (rho κ r₀ α β) s + (2 / s) * α * (1 - β) * rho κ r₀ α β s) :=
  by
  let g : ℝ → ℝ := fun s ↦
    -(κ * (α * deriv (rho κ r₀ α β) s + (2 / s) * α * (1 - β) * rho κ r₀ α β s))
  let g₀ : ℝ → ℝ := fun s ↦
    -(α * xi α β * (xi α β - 2 * β) / (α + 1)) * r₀ ^ (-xi α β) * s ^ (xi α β - 3)
  have hderiv : ∀ s ∈ Set.uIcc r₀ r, HasDerivAt (lambdaIntProfile Λinf r₀ α β) (g s) s := by
    intro s hs; rw [Set.uIcc_of_le hr] at hs
    simpa [g] using hasDerivAt_lambdaIntProfile_eq_neg_kappa_conservation
      (Λinf := Λinf) (r₀ := r₀) hfl hκ hr₀ (lt_of_lt_of_le hr₀ hs.1)
  have heq : Set.EqOn g g₀ (Set.Icc r₀ r) := fun s hs ↦ by
    have hs_pos : 0 < s := lt_of_lt_of_le hr₀ hs.1
    dsimp only [g, g₀]
    linarith [(hasDerivAt_lambdaIntProfile (Λinf := Λinf) (r₀ := r₀)
        hfl.alpha_add_one_ne_zero hfl.denom_ne_zero (by linarith [hfl.xi_neg]) hr₀ hs_pos).deriv,
      (hasDerivAt_lambdaIntProfile_eq_neg_kappa_conservation (Λinf := Λinf) (r₀ := r₀)
        hfl hκ hr₀ hs_pos).deriv]
  have hcont : ContinuousOn g₀ (Set.Icc r₀ r) := ContinuousOn.mul continuousOn_const
    (ContinuousOn.rpow_const continuousOn_id fun s hs ↦ Or.inl (lt_of_lt_of_le hr₀ hs.1).ne')
  have hint : IntervalIntegrable g volume r₀ r := IntervalIntegrable.congr (fun s hs ↦ by
    rw [Set.uIoc_of_le hr] at hs; exact (heq ⟨hs.1.le, hs.2⟩).symm)
    (hcont.intervalIntegrable_of_Icc hr)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hfun : g = fun s ↦ (-κ) * (α * deriv (rho κ r₀ α β) s +
      (2 / s) * α * (1 - β) * rho κ r₀ α β s) := funext fun s ↦ (neg_mul κ _).symm
  rw [hfun, intervalIntegral.integral_const_mul] at hftc; linarith

/-- Integral form of the effective vacuum density difference (repair of `main.tex:484`). -/
theorem rhoLambda_sub_throat_eq_integral {κ r₀ α β r : ℝ}
    (hfl : FlaringOutInequality α β) (hκ : κ ≠ 0) (hr₀ : 0 < r₀) (hr : r₀ ≤ r) :
    rhoLambda (lambdaIntProfile 0 r₀ α β) κ r - rhoLambda (lambdaIntProfile 0 r₀ α β) κ r₀ =
      ∫ s in r₀..r,
        (α * deriv (rho κ r₀ α β) s + (2 / s) * α * (1 - β) * rho κ r₀ α β s) := by
  rw [rhoLambda_apply, rhoLambda_apply,
    lambdaIntProfile_eq_throat_sub_integral (Λinf := 0) hfl hκ hr₀ hr]; field_simp; ring

private theorem wormholeMetric_tetradFrame {r₀ α β : ℝ} (hr₀ : 0 < r₀)
    (hfl : FlaringOutInequality α β) (x : wormholeChart r₀) (i j : Fin 4) :
    wormholeMetric hr₀ hfl x
        (tetradFrame (wormholeChart r₀) (radialMetricFactor r₀ (xi α β)) i x)
        (tetradFrame (wormholeChart r₀) (radialMetricFactor r₀ (xi α β)) j x) =
      if i = j then tetradEps i else 0 := by
  have hx : x.1 ∈ wormholeChart r₀ := x.2
  rw [mem_wormholeChart] at hx
  have hr : 0 < x.1 1 := hr₀.trans hx.1
  have hsin : Real.sin (x.1 2) ≠ 0 := (Real.sin_pos_of_mem_Ioo hx.2).ne'
  have hfpos : 0 < radialMetricFactor r₀ (xi α β) (x.1 1) := by
    rw [radialMetricFactor_def, sub_pos]
    simpa using Real.rpow_lt_rpow_of_neg zero_lt_one ((one_lt_div hr₀).mpr hx.1) hfl.xi_neg
  have hsq : Real.sqrt (radialMetricFactor r₀ (xi α β) (x.1 1)) *
      Real.sqrt (radialMetricFactor r₀ (xi α β) (x.1 1)) =
      radialMetricFactor r₀ (xi α β) (x.1 1) := Real.mul_self_sqrt hfpos.le
  have h11 : (radialMetricFactor r₀ (xi α β) (x.1 1))⁻¹ *
      Real.sqrt (radialMetricFactor r₀ (xi α β) (x.1 1)) *
      Real.sqrt (radialMetricFactor r₀ (xi α β) (x.1 1)) = 1 := by
    rw [mul_assoc, hsq, inv_mul_cancel₀ hfpos.ne']
  have h22 : x.1 1 ^ 2 * (x.1 1)⁻¹ * (x.1 1)⁻¹ = 1 := by field_simp [hr.ne']
  have h33 : x.1 1 ^ 2 * Real.sin (x.1 2) ^ 2 * ((Real.sin (x.1 2))⁻¹ * (x.1 1)⁻¹) *
      ((Real.sin (x.1 2))⁻¹ * (x.1 1)⁻¹) = 1 := by field_simp [hr.ne', hsin]
  rw [wormholeMetric_apply, ts4Equiv_tetradFrame, ts4Equiv_tetradFrame]
  fin_cases i <;> fin_cases j <;> simp [h11, h22, h33]

/-- The barotropic wormhole spacetime `wormholeMetric hr₀ hfl` solves the covariant trace-free
UG equation with its anisotropic fluid source on `wormholeChart r₀`. -/
theorem wormholeMetric_isTraceFreeUGSolution {r₀ κ α β : ℝ} (hr₀ : 0 < r₀) (hκ : κ ≠ 0)
    (hfl : FlaringOutInequality α β) :
    IsTraceFreeUGSolution (wormholeMetric hr₀ hfl) κ
      (anisotropicFluidStressEnergy (wormholeChart r₀) (radialMetricFactor r₀ (xi α β))
        (rho κ r₀ α β) (pr κ r₀ α β) (pt κ r₀ α β)) := by
  rw [isTraceFreeUGSolution_iff]
  intro x u v
  exact wormholeMetric_traceFreeEinstein hr₀ hκ hfl x u v

/-- On `wormholeChart r₀`, the covariant `lambdaInt` of `wormholeMetric hr₀ hfl` coincides with
`lambdaIntProfile 0 r₀ α β (x.1 1)`. -/
theorem lambdaInt_wormhole_eq_lambdaIntProfile {r₀ κ α β : ℝ} (hr₀ : 0 < r₀) (hκ : κ ≠ 0)
    (hfl : FlaringOutInequality α β) (x : wormholeChart r₀) :
    lambdaInt (wormholeMetric hr₀ hfl) κ
        (anisotropicFluidStressEnergy (wormholeChart r₀) (radialMetricFactor r₀ (xi α β))
          (rho κ r₀ α β) (pr κ r₀ α β) (pt κ r₀ α β)) x =
      lambdaIntProfile 0 r₀ α β (x.1 1) := by
  rw [lambdaInt_apply, wormholeMetric_lambdaInt hr₀ hκ hfl x, lambdaIntProfile_apply]
  have hmul : xi α β * (1 + α * (2 * β - 1)) = 2 * (α + 1) := by
    rw [xi_def]; exact div_mul_cancel₀ _ hfl.denom_ne_zero
  have hxi2 : xi α β - 2 ≠ 0 := by linarith [hfl.xi_neg]
  have hha : α + 1 ≠ 0 := hfl.alpha_add_one_ne_zero
  have hcoeff : -(α * xi α β + α + 1) / (α + 1) =
      -(α * xi α β * (xi α β - 2 * β) / ((α + 1) * (xi α β - 2))) := by
    field_simp [hha, hxi2]
    linear_combination -hmul
  rw [hcoeff]; ring

/-- Tetrad components of the Strategy B total stress-energy tensor `T_tot = T - (Λ / κ) g` on
`wormholeChart r₀` match `(ρ_tot, p_r^tot, p_t^tot, p_t^tot)` for `ρ_Λ = -Λ / κ`. -/
theorem totalStressEnergy_wormhole_tetradFrame {Λinf r₀ κ α β : ℝ} (hr₀ : 0 < r₀)
    (hκ : κ ≠ 0) (hfl : FlaringOutInequality α β) (x : wormholeChart r₀) (i j : Fin 4) :
    totalStressEnergy (wormholeMetric hr₀ hfl) κ
        (anisotropicFluidStressEnergy (wormholeChart r₀) (radialMetricFactor r₀ (xi α β))
          (rho κ r₀ α β) (pr κ r₀ α β) (pt κ r₀ α β))
        (fun y : wormholeChart r₀ ↦ lambdaIntProfile Λinf r₀ α β (y.1 1)) x
        (tetradFrame (wormholeChart r₀) (radialMetricFactor r₀ (xi α β)) i x)
        (tetradFrame (wormholeChart r₀) (radialMetricFactor r₀ (xi α β)) j x) =
      if i = j then
        ![rhoTot (lambdaIntProfile Λinf r₀ α β) κ r₀ α β (x.1 1),
          prTot (lambdaIntProfile Λinf r₀ α β) κ r₀ α β (x.1 1),
          ptTot (lambdaIntProfile Λinf r₀ α β) κ r₀ α β (x.1 1),
          ptTot (lambdaIntProfile Λinf r₀ α β) κ r₀ α β (x.1 1)] i
      else 0 := by
  have hU : ∀ y ∈ wormholeChart r₀,
      0 < y 1 ∧ y 2 ∈ Set.Ioo 0 Real.pi ∧ 0 < radialMetricFactor r₀ (xi α β) (y 1) := by
    intro y hy
    rw [mem_wormholeChart] at hy
    refine ⟨hr₀.trans hy.1, hy.2, ?_⟩
    rw [radialMetricFactor_def, sub_pos]
    simpa using Real.rpow_lt_rpow_of_neg zero_lt_one ((one_lt_div hr₀).mpr hy.1) hfl.xi_neg
  rw [totalStressEnergy_apply,
    anisotropicFluidStressEnergy_tetradFrame (wormholeChart r₀)
      (radialMetricFactor r₀ (xi α β)) (rho κ r₀ α β) (pr κ r₀ α β) (pt κ r₀ α β) hU x i j,
    wormholeMetric_tetradFrame hr₀ hfl x i j]
  by_cases hij : i = j
  · subst hij
    fin_cases i <;>
      simp [rhoTot_apply, prTot_apply, ptTot_apply, rhoLambda_apply, tetradEps_zero,
        tetradEps_one, tetradEps_two, tetradEps_three]
    field_simp [hκ]; ring
  · simp [hij]

/-- Refutation of the Strategy B `(-,+,+,+)` vacuum-density sign (`main.tex:451`) and `-∫` sign
(`main.tex:484`) on the `(+,-,-,-)` metric `wormholeMetric`: at `(α, β) = (1, -2)` (`ξ = -1`,
`r₀ = 1`, `κ = 1`, `Λ_∞ = 0`, `r = 2`), `G₀₀ = 0` and `T^{tot}_{00} = ρ_tot = 0`, whereas the
paper's `+Λ / κ` gives `-1 / 8 ≠ 0` and `-∫` gives `7 / 16 ≠ -7 / 16 = ρ_Λ(2) - ρ_Λ(1)`. -/
theorem erratum_strategyB_signature_sign :
    ∃ (hfl : FlaringOutInequality 1 (-2)) (x : wormholeChart 1),
      x.1 = 2 • basis4 1 + (Real.pi / 2) • basis4 2 ∧
      let g := wormholeMetric zero_lt_one hfl
      let T := anisotropicFluidStressEnergy (wormholeChart 1)
        (radialMetricFactor 1 (xi 1 (-2)))
        (rho 1 1 1 (-2)) (pr 1 1 1 (-2)) (pt 1 1 1 (-2))
      let e0 := tetradFrame (wormholeChart 1) (radialMetricFactor 1 (xi 1 (-2))) 0 x
      let L := lambdaIntProfile 0 1 1 (-2)
      let I := ∫ s in (1 : ℝ)..2,
        ((1 : ℝ) * deriv (rho 1 1 1 (-2)) s + (2 / s) * 1 * (1 - (-2)) * rho 1 1 1 (-2) s)
      sphericalEinstein g x e0 e0 = 0 ∧
        rhoTot L 1 1 1 (-2) 2 = 0 ∧
        totalStressEnergy g 1 T (fun y ↦ L (y.1 1)) x e0 e0 = 0 ∧
        totalStressEnergy g 1 T (lambdaInt g 1 T) x e0 e0 = 0 ∧
        rho 1 1 1 (-2) 2 + L 2 / 1 = -1 / 8 ∧
        rho 1 1 1 (-2) 2 + L 2 / 1 ≠ 0 ∧
        rhoLambda L 1 2 - rhoLambda L 1 1 = -7 / 16 ∧
        -I = 7 / 16 ∧
        rhoLambda L 1 2 - rhoLambda L 1 1 ≠ -I := by
  have hfl : FlaringOutInequality 1 (-2) := by rw [flaringOutInequality_def]; norm_num
  let x : wormholeChart 1 :=
    ⟨2 • basis4 1 + (Real.pi / 2) • basis4 2, by
      rw [mem_wormholeChart]
      exact ⟨by simp, ⟨by simp [Real.pi_pos], by simp; linarith [Real.pi_pos]⟩⟩⟩
  have hx1 : x.1 1 = 2 := by simp [x]
  have hxi : xi 1 (-2) = -1 := by rw [xi_def]; norm_num
  have hrho : rho 1 1 1 (-2) 2 = -1 / 16 := by
    rw [rho_eq_compact one_ne_zero hfl.alpha_add_one_ne_zero hfl.denom_ne_zero zero_lt_one
      (by norm_num), hxi]
    norm_num [Real.rpow_neg]
  have hL1 : lambdaIntProfile 0 1 1 (-2) 1 = -1 / 2 := by
    rw [lambdaIntProfile_apply, hxi]; norm_num [Real.rpow_neg]
  have hL2 : lambdaIntProfile 0 1 1 (-2) 2 = -1 / 16 := by
    rw [lambdaIntProfile_apply, hxi]; norm_num [Real.rpow_neg]
  have hG00 : sphericalEinstein (wormholeMetric zero_lt_one hfl) x
      (tetradFrame (wormholeChart 1) (radialMetricFactor 1 (xi 1 (-2))) 0 x)
      (tetradFrame (wormholeChart 1) (radialMetricFactor 1 (xi 1 (-2))) 0 x) = 0 := by
    rw [wormholeMetric_einsteinTensor_tetradFrame zero_lt_one hfl x 0 0]
    simp [hxi]
  have hrhoTot : rhoTot (lambdaIntProfile 0 1 1 (-2)) 1 1 1 (-2) 2 = 0 := by
    rw [rhoTot_apply, rhoLambda_apply, hrho, hL2]; norm_num
  have hTtot_prof : totalStressEnergy (wormholeMetric zero_lt_one hfl) 1
      (anisotropicFluidStressEnergy (wormholeChart 1) (radialMetricFactor 1 (xi 1 (-2)))
        (rho 1 1 1 (-2)) (pr 1 1 1 (-2)) (pt 1 1 1 (-2)))
      (fun y : wormholeChart 1 ↦ lambdaIntProfile 0 1 1 (-2) (y.1 1)) x
      (tetradFrame (wormholeChart 1) (radialMetricFactor 1 (xi 1 (-2))) 0 x)
      (tetradFrame (wormholeChart 1) (radialMetricFactor 1 (xi 1 (-2))) 0 x) = 0 := by
    rw [totalStressEnergy_wormhole_tetradFrame zero_lt_one one_ne_zero hfl x 0 0, hx1]
    simp only [↓reduceIte, Matrix.cons_val_zero]
    exact hrhoTot
  have hTtot_lam : totalStressEnergy (wormholeMetric zero_lt_one hfl) 1
      (anisotropicFluidStressEnergy (wormholeChart 1) (radialMetricFactor 1 (xi 1 (-2)))
        (rho 1 1 1 (-2)) (pr 1 1 1 (-2)) (pt 1 1 1 (-2)))
      (lambdaInt (wormholeMetric zero_lt_one hfl) 1
        (anisotropicFluidStressEnergy (wormholeChart 1) (radialMetricFactor 1 (xi 1 (-2)))
          (rho 1 1 1 (-2)) (pr 1 1 1 (-2)) (pt 1 1 1 (-2)))) x
      (tetradFrame (wormholeChart 1) (radialMetricFactor 1 (xi 1 (-2))) 0 x)
      (tetradFrame (wormholeChart 1) (radialMetricFactor 1 (xi 1 (-2))) 0 x) = 0 := by
    rw [totalStressEnergy_apply,
      lambdaInt_wormhole_eq_lambdaIntProfile zero_lt_one one_ne_zero hfl x]
    simpa only [totalStressEnergy_apply] using hTtot_prof
  have hdiff : rhoLambda (lambdaIntProfile 0 1 1 (-2)) 1 2 -
      rhoLambda (lambdaIntProfile 0 1 1 (-2)) 1 1 = -7 / 16 := by
    rw [rhoLambda_apply, rhoLambda_apply, hL1, hL2]; norm_num
  have hint : ∫ s in (1 : ℝ)..2, ((1 : ℝ) * deriv (rho 1 1 1 (-2)) s +
      (2 / s) * 1 * (1 - (-2)) * rho 1 1 1 (-2) s) = -7 / 16 := by
    rw [← rhoLambda_sub_throat_eq_integral hfl one_ne_zero zero_lt_one (by norm_num), hdiff]
  refine ⟨hfl, x, rfl, hG00, hrhoTot, hTtot_prof, hTtot_lam,
    by rw [hrho, hL2]; norm_num, by rw [hrho, hL2]; norm_num, hdiff,
    by rw [hint]; norm_num, by rw [hdiff, hint]; norm_num⟩

end StrategyBFluid

/-! ### 4. Strategy C: Direct GR ODE Consistency Check -/

section StrategyCDirectGR

/-- Direct spherical GR equations (`G_{tt} = κ ρ`, `G_{rr} = κ p_r / f`, `G_{θθ} = κ p_t r²`)
with `r₀ > 0`, regularity `ContinuousWithinAt b (Set.Ici r₀) r₀` and
`DifferentiableOn ℝ b (Set.Ioi r₀)`, throat condition `b(r₀) = r₀`, and barotropic EoS
`p_r = α ρ`, `p_t = α β ρ`. -/
def IsDirectGRBarotropicSolution (r₀ κ α β : ℝ) (b ρ : ℝ → ℝ) : Prop :=
  0 < r₀ ∧ ContinuousWithinAt b (Set.Ici r₀) r₀ ∧ DifferentiableOn ℝ b (Set.Ioi r₀) ∧
    b r₀ = r₀ ∧ ∀ r ∈ Set.Ioi r₀, deriv b r / r ^ 2 = κ * ρ r ∧
      -b r / r ^ 3 = κ * α * ρ r ∧ -(r * deriv b r - b r) / (2 * r ^ 3) = κ * α * β * ρ r
theorem isDirectGRBarotropicSolution_iff (r₀ κ α β : ℝ) (b ρ : ℝ → ℝ) :
    IsDirectGRBarotropicSolution r₀ κ α β b ρ ↔
      0 < r₀ ∧ ContinuousWithinAt b (Set.Ici r₀) r₀ ∧ DifferentiableOn ℝ b (Set.Ioi r₀) ∧
        b r₀ = r₀ ∧ ∀ r ∈ Set.Ioi r₀, deriv b r / r ^ 2 = κ * ρ r ∧
          -b r / r ^ 3 = κ * α * ρ r ∧ -(r * deriv b r - b r) / (2 * r ^ 3) = κ * α * β * ρ r :=
  Iff.rfl

/-- Radial GR equation forces `b'(r) = -b(r) / (α r)` (`main.tex` Eq. `(40)`). -/
theorem directGRBarotropicSolution_radial_ode {r₀ κ α β : ℝ} {b ρ : ℝ → ℝ}
    (hα : α ≠ 0) (hsol : IsDirectGRBarotropicSolution r₀ κ α β b ρ)
    {r : ℝ} (hr : r ∈ Set.Ioi r₀) : deriv b r = -b r / (α * r) := by
  obtain ⟨hr₀, _, _, _, heq⟩ := hsol
  obtain ⟨h1, h2, _⟩ := heq r hr
  have hrpos : 0 < r := lt_trans hr₀ hr
  have hmul : α * (deriv b r / r ^ 2) = -b r / r ^ 3 := by rw [h1]; linarith [h2]
  field_simp [hα, hrpos.ne'] at hmul ⊢; linarith

/-- Integrating `b'(r) = -b(r) / (α r)` with `b(r₀) = r₀` uniquely determines `b(r)`
(`main.tex` Eq. `(42)`). -/
theorem directGRBarotropicSolution_shapeFun_unique {r₀ κ α β : ℝ} {b ρ : ℝ → ℝ}
    (hα : α ≠ 0) (hsol : IsDirectGRBarotropicSolution r₀ κ α β b ρ)
    {r : ℝ} (hr : r ∈ Set.Ioi r₀) :
    b r = shapeFun r₀ (xiA α) r ∧ b r / r = (r / r₀) ^ (-(1 + α) / α) := by
  have ⟨hr₀, hb_cont, hb_diff, hb0, _⟩ := hsol
  let g : ℝ → ℝ := fun s ↦ s ^ (1 / α) * b s
  have hrpow_cont : ContinuousOn (fun s : ℝ ↦ s ^ (1 / α)) (Set.Icc r₀ r) :=
    ContinuousOn.rpow_const continuousOn_id fun s hs ↦ Or.inl (lt_of_lt_of_le hr₀ hs.1).ne'
  have hg_cont : ContinuousOn g (Set.Icc r₀ r) := hrpow_cont.mul fun s hs ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | hlt
    · exact hb_cont.mono Set.Icc_subset_Ici_self
    · exact (hb_diff.differentiableAt (isOpen_Ioi.mem_nhds hlt)).continuousAt.continuousWithinAt
  have hg_deriv : ∀ s ∈ Set.Ioo r₀ r, HasDerivAt g 0 s := fun s hs ↦ by
    have hs_pos : 0 < s := lt_trans hr₀ hs.1
    have hmul := (Real.hasDerivAt_rpow_const (p := 1 / α) (Or.inl hs_pos.ne')).mul
      (hb_diff.differentiableAt (isOpen_Ioi.mem_nhds hs.1)).hasDerivAt
    have hzero : 1 / α * s ^ (1 / α - 1) * b s + s ^ (1 / α) * deriv b s = 0 := by
      rw [Real.rpow_sub_one hs_pos.ne', div_eq_mul_inv,
        directGRBarotropicSolution_radial_ode hα hsol hs.1]
      field_simp [hα, hs_pos.ne']; ring
    rwa [hzero] at hmul
  obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) hr hg_cont hg_deriv
  have hgeq : g r = g r₀ := by
    linarith [(div_eq_zero_iff.1 hc.symm).resolve_right (sub_ne_zero.mpr hr.ne')]
  have hrpos : 0 < r := lt_trans hr₀ hr
  have hr_ne : r ^ (1 / α) ≠ 0 := (Real.rpow_pos_of_pos hrpos _).ne'
  have hr₀_ne : r₀ ^ (1 / α) ≠ 0 := (Real.rpow_pos_of_pos hr₀ _).ne'
  have hbr : b r = r₀ ^ (1 / α) * (r ^ (1 / α))⁻¹ * r₀ := by
    rw [show b r = (r ^ (1 / α))⁻¹ * g r by dsimp [g]; field_simp, hgeq]
    dsimp [g]; rw [hb0]; ring
  have hshape : shapeFun r₀ (xiA α) r = r₀ ^ (1 / α) * (r ^ (1 / α))⁻¹ * r₀ := by
    rw [shapeFun_def, xiA_apply, show -(1 + α) / α = (-1 : ℝ) + -(1 / α) by field_simp; ring,
      Real.rpow_add (div_pos hrpos hr₀), Real.rpow_neg_one, inv_div,
      Real.div_rpow hrpos.le hr₀.le, Real.rpow_neg hrpos.le, Real.rpow_neg hr₀.le]
    field_simp [hrpos.ne', hr₀.ne', hr_ne, hr₀_ne]
  have hbeq : b r = shapeFun r₀ (xiA α) r := hbr.trans hshape.symm
  exact ⟨hbeq, by rw [hbeq, shapeFun_div_self r₀ (xiA α) hrpos.ne', xiA_apply]⟩

/-- Tangential GR equation forces `2 α β + α + 1 = 0`, i.e. `β = β_A(α)` (`Eq. (41)`). -/
theorem directGRBarotropicSolution_eq_betaA {r₀ κ α β : ℝ} {b ρ : ℝ → ℝ}
    (hα : α ≠ 0) (hsol : IsDirectGRBarotropicSolution r₀ κ α β b ρ) :
    2 * α * β + α + 1 = 0 ∧ β = betaA α := by
  have ⟨hr₀, _, _, _, heq⟩ := hsol
  let r : ℝ := r₀ + 1
  have hr : r ∈ Set.Ioi r₀ := Set.mem_Ioi.2 (by dsimp [r]; linarith)
  have hrpos : 0 < r := lt_trans hr₀ hr
  have hbpos : 0 < b r := by
    rw [(directGRBarotropicSolution_shapeFun_unique hα hsol hr).1, shapeFun_def]
    exact mul_pos hrpos (Real.rpow_pos_of_pos (div_pos hrpos hr₀) _)
  obtain ⟨_, h2, h3⟩ := heq r hr
  rw [directGRBarotropicSolution_radial_ode hα hsol hr] at h3
  have h3' : -(r * (-b r / (α * r)) - b r) / (2 * r ^ 3) = β * (κ * α * ρ r) := by
    rwa [show κ * α * β * ρ r = β * (κ * α * ρ r) by ring] at h3
  rw [← h2] at h3'; field_simp [hα, hrpos.ne', hbpos.ne'] at h3'
  exact ⟨by linarith, by rw [betaA_apply]; field_simp; linarith⟩

/-- The Strategy A pair `(shapeFun r₀ (xiA α), rho κ r₀ α (betaA α))` solves the direct GR
system for every `r₀ > 0`, `κ ≠ 0`, `α ≠ 0`. -/
theorem shapeFun_rho_betaA_isDirectGRBarotropicSolution {r₀ κ α : ℝ}
    (hr₀ : 0 < r₀) (hκ : κ ≠ 0) (hα : α ≠ 0) : IsDirectGRBarotropicSolution r₀ κ α (betaA α)
      (shapeFun r₀ (xiA α)) (rho κ r₀ α (betaA α)) := by
  refine ⟨hr₀,
    (hasDerivAt_shapeFun (r₀ := r₀) (ξ := xiA α) hr₀ hr₀).continuousAt.continuousWithinAt,
    fun r hr ↦ (hasDerivAt_shapeFun (r₀ := r₀) (ξ := xiA α) hr₀
      (lt_trans hr₀ hr)).differentiableAt.differentiableWithinAt,
    by rw [shapeFun_def, div_self hr₀.ne', Real.one_rpow, mul_one], fun r hr ↦ ?_⟩
  have hrpos : 0 < r := lt_trans hr₀ hr
  have hder := (hasDerivAt_shapeFun (r₀ := r₀) (ξ := xiA α) hr₀ hrpos).deriv
  have hden : 1 + α * (2 * betaA α - 1) = -2 * α := by rw [betaA_apply]; field_simp; ring
  have hexp : -4 * α * (betaA α - 1) / (1 + (2 * betaA α - 1) * α) = xiA α - 2 := by
    rw [show 1 + (2 * betaA α - 1) * α = -2 * α by linarith, betaA_apply, xiA_apply]
    field_simp; ring
  have hrho : κ * rho κ r₀ α (betaA α) r = (-1 / α) * r₀ ^ (-xiA α) * r ^ (xiA α - 2) := by
    rw [rho_def, throatConst_eq_rpow_neg_xi, xi_betaA hα, hden, hexp]; field_simp [hκ, hα]
  have hrpow : (r / r₀) ^ xiA α = r₀ ^ (-xiA α) * r ^ xiA α := by
    rw [Real.div_rpow hrpos.le hr₀.le, div_eq_mul_inv, ← Real.rpow_neg hr₀.le]; ring
  have hrpow2 : r ^ xiA α / r ^ 2 = r ^ (xiA α - 2) := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_sub hrpos]; norm_num
  have hxi1 : xiA α + 1 = -1 / α := by rw [xiA_apply]; field_simp; ring
  have hb_eq : shapeFun r₀ (xiA α) r = r * r₀ ^ (-xiA α) * r ^ xiA α := by
    rw [shapeFun_def, hrpow]; ring
  refine ⟨by rw [hder, hxi1, hrpow, hrho, ← hrpow2]; ring, ?_, ?_⟩
  · rw [mul_right_comm κ α, hrho, hb_eq, show -(r * r₀ ^ (-xiA α) * r ^ xiA α) / r ^ 3 =
      -(r₀ ^ (-xiA α) * (r ^ xiA α / r ^ 2)) by field_simp [hrpos.ne'], hrpow2]; field_simp [hα]
  · rw [mul_right_comm (κ * α) (betaA α), mul_right_comm κ α, hrho, hder, hxi1, hrpow, hb_eq,
      betaA_apply, show -(r * (-1 / α * (r₀ ^ (-xiA α) * r ^ xiA α)) -
        r * r₀ ^ (-xiA α) * r ^ xiA α) / (2 * r ^ 3) =
        ((1 + α) / (2 * α)) * (r₀ ^ (-xiA α) * (r ^ xiA α / r ^ 2)) by
        field_simp [hα, hrpos.ne']; ring, hrpow2]; field_simp [hα]

/-- Concrete non-vacuity witness for `IsDirectGRBarotropicSolution` at
`(r₀, κ, α, β) = (1, 1, 1, -1)` (`ξ = -2`). -/
theorem isDirectGRBarotropicSolution_one :
    IsDirectGRBarotropicSolution 1 1 1 (-1) (shapeFun 1 (-2)) (rho 1 1 1 (-1)) := by
  simpa only [betaA_one, xiA_one] using
    shapeFun_rho_betaA_isDirectGRBarotropicSolution (r₀ := 1) (κ := 1) (α := 1)
      zero_lt_one one_ne_zero one_ne_zero

/-- Equivalence between direct GR barotropic solutions and Strategy A (`Eqs. (40)`–`(43)`). -/
theorem directGRBarotropicSolution_iff {r₀ κ α β : ℝ} {b ρ : ℝ → ℝ}
    (hr₀ : 0 < r₀) (hκ : 0 < κ) (hα : α ≠ 0) :
    IsDirectGRBarotropicSolution r₀ κ α β b ρ ↔ β = betaA α ∧ b r₀ = r₀ ∧
      ∀ r ∈ Set.Ioi r₀, b r = shapeFun r₀ (xiA α) r ∧ ρ r = rho κ r₀ α (betaA α) r := by
  have hstratA := shapeFun_rho_betaA_isDirectGRBarotropicSolution (κ := κ) hr₀ hκ.ne' hα
  constructor
  · intro hsol
    refine ⟨(directGRBarotropicSolution_eq_betaA hα hsol).2, hsol.2.2.2.1, fun r hr ↦ ?_⟩
    have heq : Set.EqOn b (shapeFun r₀ (xiA α)) (Set.Ioi r₀) := fun s hs ↦
      (directGRBarotropicSolution_shapeFun_unique hα hsol hs).1
    have h1 := (hsol.2.2.2.2 r hr).1
    rw [Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hr) heq),
      (hstratA.2.2.2.2 r hr).1] at h1
    exact ⟨heq hr, mul_left_cancel₀ hκ.ne' h1.symm⟩
  · rintro ⟨rfl, hb0, hrest⟩
    have heq_ici : Set.EqOn b (shapeFun r₀ (xiA α)) (Set.Ici r₀) := fun r hr ↦ by
      rcases eq_or_lt_of_le (Set.mem_Ici.mp hr) with rfl | hgt
      · exact hb0.trans hstratA.2.2.2.1.symm
      · exact (hrest r hgt).1
    have hb_cont : ContinuousWithinAt b (Set.Ici r₀) r₀ :=
      hstratA.2.1.congr heq_ici (heq_ici (Set.mem_Ici.mpr le_rfl))
    have hb_diff : DifferentiableOn ℝ b (Set.Ioi r₀) :=
      hstratA.2.2.1.congr fun r hr ↦ (hrest r hr).1
    refine ⟨hr₀, hb_cont, hb_diff, hb0, fun r hr ↦ ?_⟩
    obtain ⟨hb_eq, hρ_eq⟩ := hrest r hr
    rw [Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hr)
      fun s hs ↦ (hrest s hs).1), hb_eq, hρ_eq]
    exact hstratA.2.2.2.2 r hr

end StrategyCDirectGR

end Papers.arxiv_2607_19657
