module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. S. de Castro, "From gauge-covariant
   Noether invariants to electromagnetic velocity-dependent mechanics", arXiv:2610.38128 (v1),
   https://arxiv.org/abs/2610.38128. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_38128.StressEnergyConservation

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame

/-!
# Covariant Killing Currents and Conserved Hypersurface Charges (`arXiv:2610.38128v1`)

Formalization of Section 4 (Eq. (34)) of A. S. de Castro's
*"From gauge-covariant Noether invariants to electromagnetic velocity-dependent mechanics"*:

* Covariant Killing current `killingCurrent g T X`, divergence formula in terms of `divBilin T`
  and `lieDerivMetric`, and global boundaryless spacetime divergence vanishing.
* Minkowski flat Levi-Civita connection reduction and spacelike hypersurface charge conservation
  `d/dt Q_X[Σ_t] = 0` and `Q_X[Σ_{t₁}] = Q_X[Σ_{t₀}]` (Eq. (34)).
* Joint nontrivial witness for vacuum Maxwell stress-energy and nonzero conserved Killing charge.
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Function Manifold Module MeasureTheory Set TauCeti
  TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Topology

namespace Papers.arxiv_2610_38128

section LocalFrameHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
private theorem mdifferentiableAt_sum_section {ι : Type*} (s : Finset ι)
    {f : ι → (x : M) → TangentSpace I x} {x : M}
    (hf : ∀ i ∈ s, MDiffAt (T% (f i)) x) :
    MDiffAt (T% (fun y ↦ ∑ i ∈ s, f i y)) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (fun y : M ↦ TotalSpace.mk' E y (∑ i ∈ (∅ : Finset ι), f i y)) =
        Bundle.zeroSection E (TangentSpace I) := funext fun _ ↦ rfl
    rw [h0]
    exact (Bundle.contMDiff_zeroSection ℝ (TangentSpace I) (n := ∞) (IB := I)).mdifferentiableAt
      (by simp)
  | @insert a s ha ih =>
    have hfun : (fun y ↦ TotalSpace.mk' E y (∑ i ∈ insert a s, f i y)) =
        fun y ↦ TotalSpace.mk' E y (f a y + ∑ i ∈ s, f i y) :=
      funext fun y ↦ congrArg (TotalSpace.mk' E y) (Finset.sum_insert ha)
    rw [hfun]
    exact mdifferentiableAt_add_section (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem contMDiffOn_localFrameCoeff' (x : M) (i : Fin (Module.finrank ℝ E)) :
    let e := trivializationAt E (TangentSpace I) x
    let b := Module.finBasis ℝ E
    ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun z ↦ TangentSpace I z →L[ℝ] ℝ) y
        (e.localFrameCoeff I b i y).toContinuousLinearMap)
      e.baseSet := by
  intro e b
  let e' := trivializationAt ℝ (Bundle.Trivial M ℝ) x
  have he' : e'.baseSet = Set.univ := by simp [e', Bundle.Trivial.eq_trivialization]
  refine TauCeti.Manifold.contMDiffOn_hom_of_localFrame (J := I) (I := I) (n := ∞) b
    (e := e) (e' := e') (f := id) contMDiffOn_id (fun y hy ↦ ⟨hy, by simp [he']⟩) fun j ↦ ?_
  have hconst : ContMDiffOn I (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun y ↦ TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) y
        (if i = j then (1 : ℝ) else 0)) e.baseSet := by
    intro y _
    refine (contMDiffAt_totalSpace_iff.2 ⟨contMDiffAt_id, ?_⟩).contMDiffWithinAt
    change ContMDiffAt I 𝓘(ℝ) ∞ (fun _ ↦ if i = j then (1 : ℝ) else 0) y
    exact contMDiffAt_const
  refine hconst.congr fun y hy ↦ ?_
  apply congrArg (TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) y)
  change (e.localFrameCoeff I b i y).toContinuousLinearMap (e.localFrame b j (id y)) =
    if i = j then 1 else 0
  exact TauCeti.Manifold.localFrameCoeff_localFrame b hy i j

omit [FiniteDimensional ℝ E] in
private theorem eq_sum_dualBasis_smul
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x))
    (w : TangentSpace I x) :
    w = ∑ j, g x w (b j) • (g x).toBilinForm.dualBasis (g.nondegenerate x) b j := by
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  rw [← sub_eq_zero]
  refine (g.nondegenerate x).1 _ fun v ↦ ?_
  rw [← b.sum_repr v]
  simp only [map_sub, map_sum, map_smul, LinearMap.sub_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul]
  have hterm (k : Fin (Module.finrank ℝ E)) :
      g x w (b k) - ∑ j, g x w (b j) * g x (d j) (b k) = 0 := by
    have hdb (j : Fin (Module.finrank ℝ E)) : g x (d j) (b k) = if k = j then 1 else 0 :=
      LinearMap.BilinForm.apply_dualBasis_left (g.nondegenerate x) b j k
    simp only [hdb, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      sub_self]
  exact Finset.sum_eq_zero fun k _ ↦ by
    have hk := hterm k
    change (b.repr v) k * (g x w (b k) - ∑ j, g x w (b j) * g x (d j) (b k)) = 0
    rw [hk, mul_zero]

end LocalFrameHelpers

/-! ### 1. Killing Current and Covariant Conservation -/

section KillingCharge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- The **Killing current vector field** `J_X = T(X, ·)^♯`, uniquely characterized by
`g(J_X, v) = T(X, v)`. -/
def killingCurrent
    (T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (X : Π x : M, TangentSpace I x) (x : M) : TangentSpace I x :=
  g.sharp x (T x (X x))

theorem killingCurrent_def
    (T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (X : Π x : M, TangentSpace I x) (x : M) :
    killingCurrent g T X x = g.sharp x (T x (X x)) := by rfl

@[simp, grind =]
theorem apply_killingCurrent_apply
    (T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (X : Π x : M, TangentSpace I x) (x : M) (v : TangentSpace I x) :
    g x (killingCurrent g T X x) v = T x (X x) v := by
  rw [killingCurrent_def, g.apply_sharp_apply]
  rfl

private theorem mdifferentiableAt_killingCurrent
    {T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {X : Π x : M, TangentSpace I x} {x : M}
    (hT : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ T y (σ y) (τ y)) x)
    (hX : MDiffAt (T% X) x) :
    MDiffAt (T% (killingCurrent g T X)) x := by
  let e := trivializationAt E (TangentSpace I) x
  let b := Module.finBasis ℝ E
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x
  have hdual (i : Fin (Module.finrank ℝ E)) :
      MDiffAt (T% (fun y ↦ g.sharp y (e.localFrameCoeff I b i y).toContinuousLinearMap)) x :=
    ((g.contMDiffOn_sharp le_rfl (contMDiffOn_localFrameCoeff' x i)) x hx).contMDiffAt
      (e.open_baseSet.mem_nhds hx) |>.mdifferentiableAt (by simp)
  have hframe (i : Fin (Module.finrank ℝ E)) : MDiffAt (T% (e.localFrame b i)) x :=
    ((e.contMDiffOn_localFrame_baseSet ∞ b i x hx).contMDiffAt
      (e.open_baseSet.mem_nhds hx)).mdifferentiableAt (by simp)
  have hsum : MDiffAt (T% (fun y ↦ ∑ i, T y (X y) (e.localFrame b i y) •
      g.sharp y (e.localFrameCoeff I b i y).toContinuousLinearMap)) x :=
    mdifferentiableAt_sum_section Finset.univ fun i _ ↦
      (hT hX (hframe i)).smul_section (hdual i)
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  apply congrArg (TotalSpace.mk' E y)
  rw [← sub_eq_zero]
  refine (g.nondegenerate y).1 _ fun v ↦ ?_
  change g y (killingCurrent g T X y - ∑ i, T y (X y) (e.localFrame b i y) •
    g.sharp y (e.localFrameCoeff I b i y).toContinuousLinearMap) v = 0
  rw [map_sub, sub_apply, apply_killingCurrent_apply, map_sum, sum_apply]
  simp only [map_smul, smul_apply, smul_eq_mul, g.apply_sharp_apply]
  have hv := e.eq_sum_localFrameCoeff_smul (I := I) (b := b) (s := fun _ ↦ v) hy
  have hT_exp : T y (X y) v =
      ∑ i, T y (X y) (e.localFrame b i y) * e.localFrameCoeff I b i y v := by
    conv_lhs => rw [hv]
    simp only [map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hT_exp]
  simp only [LinearMap.coe_toContinuousLinearMap, sub_self]

/-- **Divergence of a Killing current**: for a symmetric differentiable `(0, 2)`-tensor `T` and
differentiable vector field `X`,
`div J_X = (div T)(X) + (1 / 2) tr_g((𝓛_X g) ∘_R T^♯)`. -/
theorem divVec_killingCurrent_eq
    {T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {X : Π x : M, TangentSpace I x} {x : M}
    (hTsym : ∀ y u v, T y u v = T y v u)
    (hT : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ T y (σ y) (τ y)) x)
    (hX : MDiffAt (T% X) x) :
    divVec g.leviCivitaConnection (killingCurrent g T X) x =
      g.divBilin g.leviCivitaConnection T x (X x) +
        (1 / 2 : ℝ) * (g x).toBilinForm.metricTrace (g.nondegenerate x)
          ((g.lieDerivMetric g.leviCivitaConnection X x).compRight
            ((g x).toBilinForm.metricOp (g.nondegenerate x) (T x).toBilinForm)) := by
  let cov := g.leviCivitaConnection
  have hcompat : g.IsMetricCompatible cov :=
    g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
  have hJ : MDiffAt (T% (killingCurrent g T X)) x := mdifferentiableAt_killingCurrent g hT hX
  have hcovJ (u v : TangentSpace I x) :
      g x (cov (killingCurrent g T X) x u) v =
        cov.derivBilinearTensor T x v (X x) u + T x (cov X x u) v := by
    let τ := FiberBundle.extend E v
    have hτ : MDiffAt (T% τ) x := FiberBundle.mdifferentiableAt_extend I E v
    have hm := hcompat.mvfderiv_eq hJ hτ u
    have hd := cov.derivBilinearTensor_apply hT hX hτ u
    have hcomm := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L u)
      (cov.derivBilinearTensor_apply_comm hTsym (X x) v)
    simp only [τ, FiberBundle.extend_apply_self, apply_killingCurrent_apply] at hm hd
    rw [← hcomm]
    linarith
  let b := Module.finBasis ℝ (TangentSpace I x)
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  let Top := (g x).toBilinForm.metricOp (g.nondegenerate x) (T x).toBilinForm
  have hTop_b (i : Fin (Module.finrank ℝ E)) : Top (b i) = ∑ j, T x (b i) (b j) • d j := by
    conv_lhs => rw [eq_sum_dualBasis_smul g x b (Top (b i))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change g x (Top (b i)) (b j) • d j = _
    rw [← ContinuousLinearMap.toBilinForm_apply, LinearMap.BilinForm.apply_metricOp_apply]
    rfl
  have hdivJ : divVec cov (killingCurrent g T X) x =
      g.divBilin cov T x (X x) + ∑ i, T x (cov X x (d i)) (b i) := by
    rw [divVec_def,
      ← LinearMap.BilinForm.metricTrace_compLeft (g x).toBilinForm (g.nondegenerate x),
      LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (g.nondegenerate x) _ b,
      g.divBilin_eq_sum_dualBasis cov T x b (X x), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact hcovJ (d i) (b i)
  have htr : (g x).toBilinForm.metricTrace (g.nondegenerate x)
        ((g.lieDerivMetric cov X x).compRight Top) =
      2 * ∑ i, T x (cov X x (d i)) (b i) := by
    rw [LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (g.nondegenerate x) _ b]
    have h1 : ∑ i, (g.lieDerivMetric cov X x) (d i) (Top (b i)) =
        ∑ i, ∑ j, T x (b i) (b j) * (g x (cov X x (d i)) (d j) + g x (d i) (cov X x (d j))) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hTop_b i, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, smul_eq_mul, g.lieDerivMetric_apply]
    have hTsum : ∑ i, T x (cov X x (d i)) (b i) =
        ∑ i, ∑ j, T x (b i) (b j) * g x (cov X x (d i)) (d j) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hT_op : T x (cov X x (d i)) (b i) = g x (cov X x (d i)) (Top (b i)) := by
        rw [g.apply_comm]
        change ((T x).toBilinForm (cov X x (d i))) (b i) =
          (g x).toBilinForm (Top (b i)) (cov X x (d i))
        rw [LinearMap.BilinForm.apply_metricOp_apply]
        exact hTsym x (cov X x (d i)) (b i)
      rw [hT_op, hTop_b i, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, smul_eq_mul]
    have hsym_sum : ∑ i, ∑ j, T x (b i) (b j) * g x (d i) (cov X x (d j)) =
        ∑ i, ∑ j, T x (b i) (b j) * g x (cov X x (d i)) (d j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hTsym x (b j) (b i), g.apply_comm]
    change ∑ i, (g.lieDerivMetric cov X x) (d i) (Top (b i)) = _
    rw [h1, hTsum]
    simp only [mul_add, Finset.sum_add_distrib, hsym_sum]
    ring
  rw [hdivJ, htr]
  ring

/-- **Conservation of the Killing current**: if `T` is symmetric and divergence-free and `X` is a
Killing vector field, then `div J_X = 0`. -/
theorem divVec_killingCurrent_eq_zero
    {T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {X : Π x : M, TangentSpace I x} {x : M}
    (hTsym : ∀ y u v, T y u v = T y v u)
    (hT : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ T y (σ y) (τ y)) x)
    (hX : MDiffAt (T% X) x)
    (hdiv : g.divBilin g.leviCivitaConnection T x = 0)
    (hKill : g.IsKillingField g.leviCivitaConnection X) :
    divVec g.leviCivitaConnection (killingCurrent g T X) x = 0 := by
  have hlie : g.lieDerivMetric g.leviCivitaConnection X x = 0 := by
    rw [ContMDiffNondegenerateMetric.isKillingField_iff_apply] at hKill
    ext u v
    simp [g.lieDerivMetric_apply, hKill x u v]
  rw [divVec_killingCurrent_eq g hTsym hT hX, hdiv, LinearMap.zero_apply, hlie]
  have h0 : (0 : LinearMap.BilinForm ℝ (TangentSpace I x)).compRight
      ((g x).toBilinForm.metricOp (g.nondegenerate x) (T x).toBilinForm) = 0 := by
    ext u v; rfl
  rw [h0, LinearMap.BilinForm.metricTrace_zero]
  ring

/-- Global divergence vanishing of a compactly supported `C¹` Killing current on a boundaryless
pseudo-Riemannian spacetime. -/
theorem integral_divVec_killingCurrent_eq_zero [MeasurableSpace M] [BorelSpace M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    (T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (X : Π x : M, TangentSpace I x)
    (hJ : ContMDiff I I.tangent 1 (T% (killingCurrent g T X)))
    (hc : HasCompactSupport (β := E) (killingCurrent g T X)) :
    ∫ x, divVec g.leviCivitaConnection (killingCurrent g T X) x ∂g.volume = 0 :=
  g.integral_divVec_eq_zero hJ hc

/-- Global divergence vanishing of a `C¹` Killing current on a compact boundaryless spacetime. -/
theorem integral_divVec_killingCurrent_eq_zero_of_compactSpace [MeasurableSpace M] [BorelSpace M]
    [I.Boundaryless] [T2Space M] [CompactSpace M]
    (T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (X : Π x : M, TangentSpace I x)
    (hJ : ContMDiff I I.tangent 1 (T% (killingCurrent g T X))) :
    ∫ x, divVec g.leviCivitaConnection (killingCurrent g T X) x ∂g.volume = 0 :=
  g.integral_divVec_eq_zero_of_compactSpace hJ

end KillingCharge

/-! ### 2. Minkowski Flat Connection and Hypersurface Charge Conservation -/

section MinkowskiCharge

private abbrev e4 (x : Euc4) (μ : Fin 4) : TangentSpace 𝓘(ℝ, Euc4) x :=
  (NormedSpace.fromTangentSpace x).symm (EuclideanSpace.basisFun (Fin 4) ℝ μ)

/-- The Levi-Civita connection of flat Minkowski spacetime `minkowski13Metric4` coincides with the
ordinary Fréchet derivative on differentiable vector fields. -/
theorem minkowski13Metric4_leviCivitaConnection_apply
    {V : Π x : Euc4, TangentSpace 𝓘(ℝ, Euc4) x} {x : Euc4}
    (hV : DifferentiableAt ℝ (fun y ↦ NormedSpace.fromTangentSpace y (V y)) x)
    (u : TangentSpace 𝓘(ℝ, Euc4) x) :
    NormedSpace.fromTangentSpace x (minkowski13Metric4.leviCivitaConnection V x u) =
      fderiv ℝ (fun y ↦ NormedSpace.fromTangentSpace y (V y)) x
        (NormedSpace.fromTangentSpace x u) := by
  let cov0 := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, Euc4) Euc4
  have hcompat0 : minkowski13Metric4.IsMetricCompatible cov0 := by
    rw [ContMDiffNondegenerateMetric.isMetricCompatible_def]
    intro y Y Z hY hZ v
    have hfY : DifferentiableAt ℝ Y y := mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hY
    have hfZ : DifferentiableAt ℝ Z y := mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hZ
    have hd := (minkowski13BilinCLM.isBoundedBilinearMap.hasFDerivAt (p := (Y y, Z y))).comp y
      (hfY.hasFDerivAt.prodMk hfZ.hasFDerivAt)
    have hY' := leviCivitaConnection_eq_fderiv_model_space (x := y) hfY v
    have hZ' := leviCivitaConnection_eq_fderiv_model_space (x := y) hfZ v
    have hfun : (fun z ↦ minkowski13Metric4 z (Y z) (Z z)) =
        (fun p : Euc4 × Euc4 ↦ minkowski13BilinCLM p.1 p.2) ∘ fun z ↦ (Y z, Z z) :=
      funext fun z ↦ minkowski13Metric4_apply z (Y z) (Z z)
    rw [mvfderiv_eq_fderiv, hfun, hd.fderiv, minkowski13Metric4_apply, minkowski13Metric4_apply]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      IsBoundedBilinearMap.deriv_apply]
    have h1 : NormedSpace.fromTangentSpace y (cov0 Y y v) =
        fderiv ℝ Y y (NormedSpace.fromTangentSpace y v) := hY'
    have h2 : NormedSpace.fromTangentSpace y (cov0 Z y v) =
        fderiv ℝ Z y (NormedSpace.fromTangentSpace y v) := hZ'
    change minkowski13BilinCLM (Y y) (fderiv ℝ Z y (NormedSpace.fromTangentSpace y v)) +
        minkowski13BilinCLM (fderiv ℝ Y y (NormedSpace.fromTangentSpace y v)) (Z y) =
      minkowski13BilinCLM (NormedSpace.fromTangentSpace y (cov0 Y y v))
          (NormedSpace.fromTangentSpace y (Z y)) +
        minkowski13BilinCLM (NormedSpace.fromTangentSpace y (Y y))
          (NormedSpace.fromTangentSpace y (cov0 Z y v))
    rw [h1, h2]
    change minkowski13BilinCLM (Y y) (fderiv ℝ Z y (NormedSpace.fromTangentSpace y v)) +
        minkowski13BilinCLM (fderiv ℝ Y y (NormedSpace.fromTangentSpace y v)) (Z y) =
      minkowski13BilinCLM (fderiv ℝ Y y (NormedSpace.fromTangentSpace y v)) (Z y) +
        minkowski13BilinCLM (Y y) (fderiv ℝ Z y (NormedSpace.fromTangentSpace y v))
    rw [add_comm]
  have hlc0 : minkowski13Metric4.IsLeviCivitaConnection cov0 :=
    ⟨hcompat0, torsion_leviCivitaConnection_eq_zero _⟩
  have hVm : MDifferentiableAt 𝓘(ℝ, Euc4) 𝓘(ℝ, Euc4).tangent
      (fun y ↦ TotalSpace.mk' Euc4 y (V y)) x :=
    mdifferentiableAt_vectorSpace_iff_differentiableAt.2 hV
  have huniq := minkowski13Metric4.isLeviCivitaConnection_leviCivitaConnection.uniqueness hlc0 hVm u
  rw [huniq]
  exact leviCivitaConnection_eq_fderiv_model_space (x := x) hV u

/-- Coordinate divergence formula on Minkowski spacetime: `div V = ∑ μ, ∂_μ V^μ`. -/
theorem divVec_minkowski13Metric4_eq_sum_fderiv
    {V : Π x : Euc4, TangentSpace 𝓘(ℝ, Euc4) x} {x : Euc4}
    (hV : DifferentiableAt ℝ (fun y ↦ NormedSpace.fromTangentSpace y (V y)) x) :
    divVec minkowski13Metric4.leviCivitaConnection V x =
      ∑ μ : Fin 4,
        (fderiv ℝ (fun y ↦ NormedSpace.fromTangentSpace y (V y)) x
          (EuclideanSpace.basisFun (Fin 4) ℝ μ)) μ := by
  let ε : Fin 4 → ℝ := ![1, -1, -1, -1]
  have hε : ∀ γ, ε γ ^ 2 = 1 := fun γ ↦ by fin_cases γ <;> norm_num [ε]
  let b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euc4) x) :=
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map
      (NormedSpace.fromTangentSpace x).symm.toLinearEquiv
  have hb : ∀ γ δ, minkowski13Metric4 x (b γ) (b δ) = if γ = δ then ε γ else 0 := fun γ δ ↦ by
    change minkowski13Metric4 x (e4 x γ) (e4 x δ) = if γ = δ then ε γ else 0
    rw [minkowski13Metric4_apply]
    simp only [e4, ContinuousLinearEquiv.apply_symm_apply]
    fin_cases γ <;> fin_cases δ <;>
      simp [minkowski13BilinCLM_apply, EuclideanSpace.basisFun_apply, ε]
  rw [divVec_eq_sum_pseudoOrthonormal minkowski13Metric4.leviCivitaConnection minkowski13Metric4
    V x b ε hε hb]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  change ε μ * minkowski13Metric4 x
      (minkowski13Metric4.leviCivitaConnection V x (e4 x μ)) (e4 x μ) = _
  rw [minkowski13Metric4_apply, minkowski13Metric4_leviCivitaConnection_apply hV (e4 x μ)]
  have hft : NormedSpace.fromTangentSpace x (e4 x μ) = EuclideanSpace.basisFun (Fin 4) ℝ μ :=
    ContinuousLinearEquiv.apply_symm_apply _ _
  rw [hft, minkowski13BilinCLM_apply]
  fin_cases μ <;> simp [ε, EuclideanSpace.basisFun_apply]

/-- Spacelike hypersurface Killing charge
`Q_X[Σ_t] = ∫_{ℝ³} J_X⁰(ct, r) d³r` on Minkowski spacetime. -/
def hypersurfaceCharge
    (T : (x : Euc4) → TangentSpace 𝓘(ℝ, Euc4) x →L[ℝ] TangentSpace 𝓘(ℝ, Euc4) x →L[ℝ] ℝ)
    (X : Π x : Euc4, TangentSpace 𝓘(ℝ, Euc4) x) (c t : ℝ) : ℝ :=
  ∫ r : Vec3, (NormedSpace.fromTangentSpace (spacetimePoint c t r)
    (killingCurrent minkowski13Metric4 T X (spacetimePoint c t r))) 0

theorem hypersurfaceCharge_def
    (T : (x : Euc4) → TangentSpace 𝓘(ℝ, Euc4) x →L[ℝ] TangentSpace 𝓘(ℝ, Euc4) x →L[ℝ] ℝ)
    (X : Π x : Euc4, TangentSpace 𝓘(ℝ, Euc4) x) (c t : ℝ) :
    hypersurfaceCharge T X c t =
      ∫ r : Vec3, (NormedSpace.fromTangentSpace (spacetimePoint c t r)
        (killingCurrent minkowski13Metric4 T X (spacetimePoint c t r))) 0 := by rfl

private lemma hasDerivAt_spacetimePoint (c t : ℝ) (r : Vec3) :
    HasDerivAt (fun s ↦ spacetimePoint c s r)
      (c • EuclideanSpace.basisFun (Fin 4) ℝ 0) t := by
  have heq : (fun s ↦ spacetimePoint c s r) =
      fun s ↦ spacetimePoint c 0 r + (c * s) • EuclideanSpace.basisFun (Fin 4) ℝ 0 := by
    funext s; ext μ
    fin_cases μ <;> simp [spacetimePoint_def, EuclideanSpace.basisFun_apply]
  rw [heq]
  have h1 : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
    simpa using (hasDerivAt_id t).const_mul c
  have h2 := (hasDerivAt_const t (spacetimePoint c 0 r)).add
    (h1.smul_const (EuclideanSpace.basisFun (Fin 4) ℝ 0))
  rw [zero_add] at h2
  exact h2

private lemma hasFDerivAt_spacetimePoint_space (c t : ℝ) (r : Vec3) :
    HasFDerivAt (fun r' : Vec3 ↦ spacetimePoint c t r')
      (LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ spacetimePoint c 0 v
          map_add' := fun u v ↦ by ext μ; fin_cases μ <;> simp [spacetimePoint_def]
          map_smul' := fun (a : ℝ) u ↦ by
            ext μ; fin_cases μ <;> simp [spacetimePoint_def] }) r := by
  let L : Vec3 →L[ℝ] Euc4 := LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ spacetimePoint c 0 v
      map_add' := fun u v ↦ by ext μ; fin_cases μ <;> simp [spacetimePoint_def]
      map_smul' := fun (a : ℝ) u ↦ by
        ext μ; fin_cases μ <;> simp [spacetimePoint_def] }
  have heq : (fun r' : Vec3 ↦ spacetimePoint c t r') =
      fun r' ↦ spacetimePoint c t 0 + L r' := by
    funext r'; ext μ
    fin_cases μ <;> simp [L, spacetimePoint_def]
  rw [heq]
  have h2 := (hasFDerivAt_const (spacetimePoint c t 0) r).add L.hasFDerivAt
  rw [zero_add] at h2
  exact h2

/-- **Time-derivative vanishing of the Minkowski hypersurface Killing charge**: if `J_X` is `C¹`,
divergence-free, and has uniform compact spatial support, then `d/dt Q_X[Σ_t] = 0`. -/
theorem hasDerivAt_hypersurfaceCharge_eq_zero
    (T : (x : Euc4) → TangentSpace 𝓘(ℝ, Euc4) x →L[ℝ] TangentSpace 𝓘(ℝ, Euc4) x →L[ℝ] ℝ)
    (X : Π x : Euc4, TangentSpace 𝓘(ℝ, Euc4) x) (c : ℝ)
    (hJ : ContDiff ℝ 1 (fun y : Euc4 ↦
      NormedSpace.fromTangentSpace y (killingCurrent minkowski13Metric4 T X y)))
    (hsupp : ∃ K : Set Vec3, IsCompact K ∧ ∀ s r, r ∉ K →
      killingCurrent minkowski13Metric4 T X (spacetimePoint c s r) = 0)
    (hdiv : ∀ x : Euc4,
      divVec minkowski13Metric4.leviCivitaConnection (killingCurrent minkowski13Metric4 T X) x = 0)
    (t : ℝ) :
    HasDerivAt (fun s ↦ hypersurfaceCharge T X c s) 0 t := by
  obtain ⟨K, hKcomp, hKsupp⟩ := hsupp
  let J : Euc4 → Euc4 := fun y ↦
    NormedSpace.fromTangentSpace y (killingCurrent minkowski13Metric4 T X y)
  have hJdiff : ∀ y, DifferentiableAt ℝ J y := fun y ↦ hJ.differentiable one_ne_zero y
  let F : ℝ → Vec3 → ℝ := fun s r ↦ J (spacetimePoint c s r) 0
  let F' : ℝ → Vec3 → ℝ := fun s r ↦
    c * (fderiv ℝ J (spacetimePoint c s r) (EuclideanSpace.basisFun (Fin 4) ℝ 0)) 0
  have hst_cont : Continuous (fun p : ℝ × Vec3 ↦ spacetimePoint c p.1 p.2) := by
    have heq : (fun p : ℝ × Vec3 ↦ spacetimePoint c p.1 p.2) =
        (EuclideanSpace.equiv (Fin 4) ℝ).symm ∘
          fun p : ℝ × Vec3 ↦ ![c * p.1, p.2 0, p.2 1, p.2 2] :=
      funext fun p ↦ spacetimePoint_def c p.1 p.2
    rw [heq]
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun μ ↦ ?_)
    fin_cases μ
    · exact continuous_const.mul continuous_fst
    · exact ((EuclideanSpace.proj (ι := Fin 3) (𝕜 := ℝ) 0).continuous).comp continuous_snd
    · exact ((EuclideanSpace.proj (ι := Fin 3) (𝕜 := ℝ) 1).continuous).comp continuous_snd
    · exact ((EuclideanSpace.proj (ι := Fin 3) (𝕜 := ℝ) 2).continuous).comp continuous_snd
  have hF_cont (s : ℝ) : Continuous (F s) :=
    ((EuclideanSpace.proj (ι := Fin 4) (𝕜 := ℝ) 0).continuous).comp
      (hJ.continuous.comp (hst_cont.comp (continuous_const.prodMk continuous_id)))
  have hF'_cont : Continuous (fun p : ℝ × Vec3 ↦ F' p.1 p.2) := by
    have hfd : Continuous (fun y : Euc4 ↦
        (fderiv ℝ J y (EuclideanSpace.basisFun (Fin 4) ℝ 0)) 0) :=
      ((EuclideanSpace.proj (ι := Fin 4) (𝕜 := ℝ) 0).continuous).comp
        ((ContinuousLinearMap.apply ℝ Euc4 (EuclideanSpace.basisFun (Fin 4) ℝ 0)).continuous.comp
          (hJ.continuous_fderiv one_ne_zero))
    exact continuous_const.mul (hfd.comp hst_cont)
  have hderiv (s : ℝ) (r : Vec3) : HasDerivAt (fun s' ↦ F s' r) (F' s r) s := by
    have h1 := ((hJdiff (spacetimePoint c s r)).hasFDerivAt).comp_hasDerivAt s
      (hasDerivAt_spacetimePoint c s r)
    have h2 := ((EuclideanSpace.proj (ι := Fin 4) (𝕜 := ℝ) 0).hasFDerivAt).comp_hasDerivAt s h1
    simp only [map_smul, smul_eq_mul] at h2
    exact h2
  have hF'_zero_off (s : ℝ) {r : Vec3} (hr : r ∉ K) : F' s r = 0 := by
    have hconst : (fun s' ↦ F s' r) = fun _ ↦ (0 : ℝ) := by
      funext s'
      simp [F, J, hKsupp s' r hr]
    have h0 : HasDerivAt (fun s' ↦ F s' r) 0 s := by
      rw [hconst]; exact hasDerivAt_const s 0
    exact (hderiv s r).unique h0
  have hF_zero_off (s : ℝ) {r : Vec3} (hr : r ∉ K) : F s r = 0 := by
    simp [F, J, hKsupp s r hr]
  have hF_int (s : ℝ) : Integrable (F s) volume :=
    (hF_cont s).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hKcomp fun r hr ↦
        by_contra fun hn ↦ hr (hF_zero_off s hn))
  let S : Set (ℝ × Vec3) := Metric.closedBall t 1 ×ˢ K
  have hScomp : IsCompact S := (isCompact_closedBall t 1).prod hKcomp
  obtain ⟨M, hM⟩ := hScomp.exists_bound_of_continuousOn hF'_cont.continuousOn
  let bound : Vec3 → ℝ := K.indicator (fun _ ↦ max M 0)
  have hbound_int : Integrable bound volume :=
    (integrableOn_const (hs := hKcomp.measure_lt_top.ne)).integrable_indicator
      hKcomp.measurableSet
  have hleib : HasDerivAt (fun s ↦ ∫ r : Vec3, F s r) (∫ r : Vec3, F' t r) t := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') (bound := bound)
      (Metric.ball_mem_nhds t zero_lt_one)
      (Eventually.of_forall fun s ↦ (hF_cont s).aestronglyMeasurable)
      (hF_int t)
      (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun r s hs ↦ ?_)
      hbound_int
      (Eventually.of_forall fun r s _ ↦ hderiv s r)).2
    dsimp only [bound]
    by_cases hr : r ∈ K
    · rw [Set.indicator_of_mem hr]
      exact (hM (s, r) ⟨Metric.ball_subset_closedBall hs, hr⟩).trans (le_max_left M 0)
    · rw [Set.indicator_of_notMem hr, hF'_zero_off s hr, norm_zero]
  have hint_zero : ∫ r : Vec3, F' t r = 0 := by
    let u (i : Fin 3) : Vec3 → ℝ := fun r ↦ J (spacetimePoint c t r) i.succ
    have hu_c1 (i : Fin 3) : ContDiff ℝ 1 (u i) := by
      have hst_c1 : ContDiff ℝ 1 (fun r : Vec3 ↦ spacetimePoint c t r) := by
        let L : Vec3 →L[ℝ] Euc4 := LinearMap.toContinuousLinearMap
          { toFun := fun v ↦ spacetimePoint c 0 v
            map_add' := fun a b ↦ by ext μ; fin_cases μ <;> simp [spacetimePoint_def]
            map_smul' := fun (a : ℝ) b ↦ by
              ext μ; fin_cases μ <;> simp [spacetimePoint_def] }
        have heq : (fun r : Vec3 ↦ spacetimePoint c t r) =
            fun r ↦ spacetimePoint c t 0 + L r := by
          funext r; ext μ; fin_cases μ <;> simp [L, spacetimePoint_def]
        rw [heq]
        exact contDiff_const.add L.contDiff
      exact ((EuclideanSpace.proj (ι := Fin 4) (𝕜 := ℝ) i.succ).contDiff).comp (hJ.comp hst_c1)
    have hu_supp (i : Fin 3) : HasCompactSupport (u i) :=
      HasCompactSupport.of_support_subset_isCompact hKcomp fun r hr ↦
        by_contra fun hn ↦ hr (by simp [u, J, hKsupp t r hn])
    have hu_deriv (i : Fin 3) (r : Vec3) :
        fderiv ℝ (u i) r (EuclideanSpace.basisFun (Fin 3) ℝ i) =
          (fderiv ℝ J (spacetimePoint c t r)
            (EuclideanSpace.basisFun (Fin 4) ℝ i.succ)) i.succ := by
      have h1 := ((hJdiff (spacetimePoint c t r)).hasFDerivAt).comp r
        (hasFDerivAt_spacetimePoint_space c t r)
      have h2 := ((EuclideanSpace.proj (ι := Fin 4) (𝕜 := ℝ) i.succ).hasFDerivAt).comp r h1
      have h2' : HasFDerivAt (u i) _ r := h2
      rw [h2'.fderiv]
      simp only [ContinuousLinearMap.comp_apply]
      have he : spacetimePoint c 0 (EuclideanSpace.basisFun (Fin 3) ℝ i) =
          EuclideanSpace.basisFun (Fin 4) ℝ i.succ := by
        ext μ; fin_cases i <;> fin_cases μ <;>
          simp [spacetimePoint_def, EuclideanSpace.basisFun_apply]
      change (fderiv ℝ J (spacetimePoint c t r)
        (spacetimePoint c 0 (EuclideanSpace.basisFun (Fin 3) ℝ i))) i.succ = _
      rw [he]
    have hF'_eq (r : Vec3) :
        F' t r = -c * ∑ i : Fin 3, fderiv ℝ (u i) r (EuclideanSpace.basisFun (Fin 3) ℝ i) := by
      have hd0 := hdiv (spacetimePoint c t r)
      rw [divVec_minkowski13Metric4_eq_sum_fderiv (hJdiff (spacetimePoint c t r)),
        Fin.sum_univ_succ] at hd0
      have h0 : (fderiv ℝ J (spacetimePoint c t r) (EuclideanSpace.basisFun (Fin 4) ℝ 0)) 0 =
          -∑ i : Fin 3,
            (fderiv ℝ J (spacetimePoint c t r) (EuclideanSpace.basisFun (Fin 4) ℝ i.succ))
              i.succ := by
        linarith
      simp only [F', h0, hu_deriv]
      ring
    have hterm_int (i : Fin 3) :
        Integrable (fun r : Vec3 ↦ fderiv ℝ (u i) r (EuclideanSpace.basisFun (Fin 3) ℝ i))
          volume := by
      have hcont : Continuous (fun r : Vec3 ↦
          fderiv ℝ (u i) r (EuclideanSpace.basisFun (Fin 3) ℝ i)) :=
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin 3) ℝ i)).continuous).comp
          ((hu_c1 i).continuous_fderiv one_ne_zero)
      have hcs : HasCompactSupport
          ((fun L : Vec3 →L[ℝ] ℝ ↦ L (EuclideanSpace.basisFun (Fin 3) ℝ i)) ∘ fderiv ℝ (u i)) :=
        ((hu_supp i).fderiv (𝕜 := ℝ)).comp_left (by simp)
      exact hcont.integrable_of_hasCompactSupport hcs
    simp_rw [hF'_eq, MeasureTheory.integral_const_mul, Fin.sum_univ_three]
    have hint12 : ∫ a : Vec3,
        (fderiv ℝ (u 1) a (EuclideanSpace.basisFun (Fin 3) ℝ 1) +
          fderiv ℝ (u 2) a (EuclideanSpace.basisFun (Fin 3) ℝ 2)) =
        (∫ a : Vec3, fderiv ℝ (u 1) a (EuclideanSpace.basisFun (Fin 3) ℝ 1)) +
          ∫ a : Vec3, fderiv ℝ (u 2) a (EuclideanSpace.basisFun (Fin 3) ℝ 2) :=
      MeasureTheory.integral_add (hterm_int 1) (hterm_int 2)
    have hint012 : ∫ a : Vec3,
        (fderiv ℝ (u 0) a (EuclideanSpace.basisFun (Fin 3) ℝ 0) +
          (fderiv ℝ (u 1) a (EuclideanSpace.basisFun (Fin 3) ℝ 1) +
            fderiv ℝ (u 2) a (EuclideanSpace.basisFun (Fin 3) ℝ 2))) =
        (∫ a : Vec3, fderiv ℝ (u 0) a (EuclideanSpace.basisFun (Fin 3) ℝ 0)) +
          ∫ a : Vec3, (fderiv ℝ (u 1) a (EuclideanSpace.basisFun (Fin 3) ℝ 1) +
            fderiv ℝ (u 2) a (EuclideanSpace.basisFun (Fin 3) ℝ 2)) :=
      MeasureTheory.integral_add (hterm_int 0) ((hterm_int 1).add (hterm_int 2))
    have hadd_assoc : ∫ a : Vec3,
        (fderiv ℝ (u 0) a (EuclideanSpace.basisFun (Fin 3) ℝ 0) +
          fderiv ℝ (u 1) a (EuclideanSpace.basisFun (Fin 3) ℝ 1) +
          fderiv ℝ (u 2) a (EuclideanSpace.basisFun (Fin 3) ℝ 2)) =
        ∫ a : Vec3,
          (fderiv ℝ (u 0) a (EuclideanSpace.basisFun (Fin 3) ℝ 0) +
            (fderiv ℝ (u 1) a (EuclideanSpace.basisFun (Fin 3) ℝ 1) +
              fderiv ℝ (u 2) a (EuclideanSpace.basisFun (Fin 3) ℝ 2))) :=
      MeasureTheory.integral_congr_ae (Eventually.of_forall fun a ↦ add_assoc _ _ _)
    rw [hadd_assoc, hint012, hint12]
    have h0 := TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport (μ := volume) (hu_c1 0)
      (hu_supp 0) (EuclideanSpace.basisFun (Fin 3) ℝ 0)
    have h1 := TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport (μ := volume) (hu_c1 1)
      (hu_supp 1) (EuclideanSpace.basisFun (Fin 3) ℝ 1)
    have h2 := TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport (μ := volume) (hu_c1 2)
      (hu_supp 2) (EuclideanSpace.basisFun (Fin 3) ℝ 2)
    rw [h0, h1, h2]
    ring
  simpa only [hypersurfaceCharge_def, hint_zero] using hleib

/-- **Global conservation of the Minkowski hypersurface Killing charge**:
`Q_X[Σ_{t₁}] = Q_X[Σ_{t₀}]` for all coordinate times `t₀, t₁ ∈ ℝ`. -/
theorem hypersurfaceCharge_const
    (T : (x : Euc4) → TangentSpace 𝓘(ℝ, Euc4) x →L[ℝ] TangentSpace 𝓘(ℝ, Euc4) x →L[ℝ] ℝ)
    (X : Π x : Euc4, TangentSpace 𝓘(ℝ, Euc4) x) (c : ℝ)
    (hJ : ContDiff ℝ 1 (fun y : Euc4 ↦
      NormedSpace.fromTangentSpace y (killingCurrent minkowski13Metric4 T X y)))
    (hsupp : ∃ K : Set Vec3, IsCompact K ∧ ∀ s r, r ∉ K →
      killingCurrent minkowski13Metric4 T X (spacetimePoint c s r) = 0)
    (hdiv : ∀ x : Euc4,
      divVec minkowski13Metric4.leviCivitaConnection (killingCurrent minkowski13Metric4 T X) x = 0)
    (t₀ t₁ : ℝ) :
    hypersurfaceCharge T X c t₁ = hypersurfaceCharge T X c t₀ := by
  have hd : ∀ t, HasDerivAt (fun s ↦ hypersurfaceCharge T X c s) 0 t :=
    hasDerivAt_hypersurfaceCharge_eq_zero T X c hJ hsupp hdiv
  exact is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt) (fun t ↦ (hd t).deriv) t₁ t₀

end MinkowskiCharge

/-! ### 3. Joint Nontrivial Witness -/

section Witness

private def witnessCrossedField2Form : SmoothForm 𝓘(ℝ, Euc4) Euc4 ℝ 2 :=
  let ω₀ : Euc4 [⋀^Fin 2]→L[ℝ] ℝ :=
    AlternatingMap.toContinuousAlternatingMap
      (LinearMap.IsAlt.toAlternatingMap (show (LinearMap.mk₂ ℝ
        (fun u v : Euc4 ↦ -(u 0 * v 1 - u 1 * v 0) + (u 3 * v 1 - u 1 * v 3))
        (fun _ _ _ ↦ by simp only [PiLp.add_apply]; ring)
        (fun _ _ _ ↦ by simp only [PiLp.smul_apply, smul_eq_mul]; ring)
        (fun _ _ _ ↦ by simp only [PiLp.add_apply]; ring)
        (fun _ _ _ ↦ by simp only [PiLp.smul_apply, smul_eq_mul]; ring)).IsAlt from fun u ↦ by
          change -(u 0 * u 1 - u 1 * u 0) + (u 3 * u 1 - u 1 * u 3) = 0; ring))
  SmoothForm.const ω₀

private lemma witnessCrossedField2Form_apply (x : Euc4) (u v : TangentSpace 𝓘(ℝ, Euc4) x) :
    witnessCrossedField2Form.1 x ![u, v] =
      -((NormedSpace.fromTangentSpace x u) 0 * (NormedSpace.fromTangentSpace x v) 1 -
          (NormedSpace.fromTangentSpace x u) 1 * (NormedSpace.fromTangentSpace x v) 0) +
        ((NormedSpace.fromTangentSpace x u) 3 * (NormedSpace.fromTangentSpace x v) 1 -
          (NormedSpace.fromTangentSpace x u) 1 * (NormedSpace.fromTangentSpace x v) 3) := by
  simp only [witnessCrossedField2Form, SmoothForm.const_apply,
    AlternatingMap.coe_toContinuousAlternatingMap, LinearMap.IsAlt.toAlternatingMap_apply]
  rfl

/-- **Joint nontrivial witness** on 4D Minkowski spacetime:
1. A nonzero smooth vacuum electromagnetic field `F` (uniform crossed `E = e₁`, `B = e₂`)
   satisfying `dF = 0`, `div F = 0`, `div T_em = 0`, symmetry, 4D tracelessness, strictly positive
   energy density `T_em(e₀, e₀) > 0`, and nonzero Poynting flux `T_em(e₀, e₃) ≠ 0`.
2. A smooth symmetric divergence-free stress-energy tensor `T_total` with compact spatial support
   and Killing time-translation `X = ∂₀` yielding a strictly positive, time-independent conserved
   hypersurface charge `Q_X[Σ_{t₁}] = Q_X[Σ_{t₀}] ≠ 0`. -/
theorem exists_emStressEnergy_witness :
    ∃ (F : SmoothForm 𝓘(ℝ, Euc4) Euc4 ℝ 2)
      (T_total : (x : Euc4) → TangentSpace 𝓘(ℝ, Euc4) x →L[ℝ] TangentSpace 𝓘(ℝ, Euc4) x →L[ℝ] ℝ)
      (X : Π x : Euc4, TangentSpace 𝓘(ℝ, Euc4) x),
      F ≠ 0 ∧
      mextDerivₗ 𝓘(ℝ, Euc4) 2 F = 0 ∧
      (∀ x, minkowski13Metric4.divBilin minkowski13Metric4.leviCivitaConnection
        (emFieldBilin F) x = 0) ∧
      (∀ x, minkowski13Metric4.divBilin minkowski13Metric4.leviCivitaConnection
        (emStressEnergy minkowski13Metric4 F 1) x = 0) ∧
      (∀ x, (minkowski13Metric4 x).toBilinForm.metricTrace (minkowski13Metric4.nondegenerate x)
        (emStressEnergy minkowski13Metric4 F 1 x).toBilinForm = 0) ∧
      (∀ x u v, emStressEnergy minkowski13Metric4 F 1 x u v =
        emStressEnergy minkowski13Metric4 F 1 x v u) ∧
      (∀ x, 0 < emStressEnergy minkowski13Metric4 F 1 x
        ((NormedSpace.fromTangentSpace x).symm (EuclideanSpace.basisFun (Fin 4) ℝ 0))
        ((NormedSpace.fromTangentSpace x).symm (EuclideanSpace.basisFun (Fin 4) ℝ 0))) ∧
      (∀ x, emStressEnergy minkowski13Metric4 F 1 x
        ((NormedSpace.fromTangentSpace x).symm (EuclideanSpace.basisFun (Fin 4) ℝ 0))
        ((NormedSpace.fromTangentSpace x).symm (EuclideanSpace.basisFun (Fin 4) ℝ 3)) ≠ 0) ∧
      (∀ x u v, T_total x u v = T_total x v u) ∧
      (∀ x, minkowski13Metric4.divBilin minkowski13Metric4.leviCivitaConnection T_total x = 0) ∧
      minkowski13Metric4.IsKillingField minkowski13Metric4.leviCivitaConnection X ∧
      (∀ t₀ t₁, hypersurfaceCharge T_total X 1 t₁ = hypersurfaceCharge T_total X 1 t₀) ∧
      (∀ t, hypersurfaceCharge T_total X 1 t ≠ 0) := by
  let e4 (x : Euc4) (μ : Fin 4) : TangentSpace 𝓘(ℝ, Euc4) x :=
    (NormedSpace.fromTangentSpace x).symm (EuclideanSpace.basisFun (Fin 4) ℝ μ)
  let F := witnessCrossedField2Form
  let Evec : Vec3 := EuclideanSpace.basisFun (Fin 3) ℝ 0
  let Bvec : Vec3 := EuclideanSpace.basisFun (Fin 3) ℝ 1
  have hE (x : Euc4) (i : Fin 3) :
      F.1 x ![e4 x 0, e4 x i.succ] = -Evec i / 1 := by
    rw [witnessCrossedField2Form_apply]
    fin_cases i <;> simp [e4, Evec, EuclideanSpace.basisFun_apply]
  have hB (x : Euc4) :
      Bvec 0 = F.1 x ![e4 x 2, e4 x 3] ∧
        Bvec 1 = F.1 x ![e4 x 3, e4 x 1] ∧
        Bvec 2 = F.1 x ![e4 x 1, e4 x 2] := by
    refine ⟨?_, ?_, ?_⟩ <;>
      rw [witnessCrossedField2Form_apply] <;>
      simp [e4, Bvec, EuclideanSpace.basisFun_apply]
  have hFne : F ≠ 0 := by
    intro h0
    have hval := hE 0 0
    rw [h0] at hval
    simp [Evec, EuclideanSpace.basisFun_apply] at hval
  have hdF : mextDerivₗ 𝓘(ℝ, Euc4) 2 F = 0 :=
    (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero F).mp (SmoothForm.isClosed_const _)
  have hdivF (x : Euc4) :
      minkowski13Metric4.divBilin minkowski13Metric4.leviCivitaConnection (emFieldBilin F) x =
        0 := by
    ext z
    let b := Module.finBasis ℝ (TangentSpace 𝓘(ℝ, Euc4) x)
    rw [minkowski13Metric4.divBilin_eq_sum_dualBasis _ _ x b z]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hFdiff : ∀ ⦃σ τ : Π y : Euc4, TangentSpace 𝓘(ℝ, Euc4) y⦄,
        MDifferentiableAt 𝓘(ℝ, Euc4) 𝓘(ℝ, Euc4).tangent
          (fun y ↦ TotalSpace.mk' Euc4 y (σ y)) x →
        MDifferentiableAt 𝓘(ℝ, Euc4) 𝓘(ℝ, Euc4).tangent
          (fun y ↦ TotalSpace.mk' Euc4 y (τ y)) x →
        MDifferentiableAt 𝓘(ℝ, Euc4) 𝓘(ℝ, ℝ)
          (fun y ↦ emFieldBilin F y (σ y) (τ y)) x := fun σ τ hσ hτ ↦ by
      have hfun : (fun y ↦ emFieldBilin F y (σ y) (τ y)) =
          fun y ↦ minkowski13Metric4 y (emFieldOp minkowski13Metric4 F y (σ y)) (τ y) :=
        funext fun y ↦ by rw [emFieldBilin_apply, apply_emFieldOp_apply]
      rw [hfun]
      exact minkowski13Metric4.mdifferentiableAt_apply
        (((contMDiff_emFieldOp minkowski13Metric4 F).mdifferentiableAt
          (by simp)).clm_bundle_apply hσ)
        hτ
    let S (v : Euc4) : Π y : Euc4, TangentSpace 𝓘(ℝ, Euc4) y :=
      fun y ↦ (NormedSpace.fromTangentSpace y).symm v
    have hS_diff (v : Euc4) :
        DifferentiableAt ℝ (fun y ↦ NormedSpace.fromTangentSpace y (S v y)) x := by
      have : (fun y : Euc4 ↦ NormedSpace.fromTangentSpace y (S v y)) = fun _ ↦ v := by
        funext y; simp [S]
      rw [this]; exact differentiableAt_const v
    have hS_mdiff (v : Euc4) :
        MDifferentiableAt 𝓘(ℝ, Euc4) 𝓘(ℝ, Euc4).tangent
          (fun y ↦ TotalSpace.mk' Euc4 y (S v y)) x :=
      mdifferentiableAt_vectorSpace_iff_differentiableAt.2 (hS_diff v)
    have hS_cov (v : Euc4) (u : TangentSpace 𝓘(ℝ, Euc4) x) :
        minkowski13Metric4.leviCivitaConnection (S v) x u = 0 := by
      apply (NormedSpace.fromTangentSpace x).injective
      rw [minkowski13Metric4_leviCivitaConnection_apply (hS_diff v) u, map_zero]
      have : (fun y : Euc4 ↦ NormedSpace.fromTangentSpace y (S v y)) = fun _ ↦ v := by
        funext y; simp [S]
      rw [this, fderiv_const_apply, zero_apply]
    let u₁ := NormedSpace.fromTangentSpace x (b i)
    let u₂ := NormedSpace.fromTangentSpace x z
    have hval := minkowski13Metric4.leviCivitaConnection.derivBilinearTensor_apply hFdiff
      (hS_mdiff u₁) (hS_mdiff u₂)
      ((minkowski13Metric4 x).toBilinForm.dualBasis (minkowski13Metric4.nondegenerate x) b i)
    have hconst_fn : (fun y ↦ emFieldBilin F y (S u₁ y) (S u₂ y)) =
        fun _ ↦ -(u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0) + (u₁ 3 * u₂ 1 - u₁ 1 * u₂ 3) := by
      funext y
      rw [emFieldBilin_apply, witnessCrossedField2Form_apply]
      simp [S]
    simp only [S, u₁, u₂, ContinuousLinearEquiv.symm_apply_apply] at hval
    rw [hval, hconst_fn, mvfderiv_const, hS_cov, hS_cov]
    simp only [zero_apply, map_zero, sub_zero]
  have hdivTem (x : Euc4) :
      minkowski13Metric4.divBilin minkowski13Metric4.leviCivitaConnection
        (emStressEnergy minkowski13Metric4 F 1) x = 0 :=
    divBilin_emStressEnergy_eq_zero minkowski13Metric4 1 F hdF x (hdivF x)
  have htrTem (x : Euc4) :
      (minkowski13Metric4 x).toBilinForm.metricTrace (minkowski13Metric4.nondegenerate x)
        (emStressEnergy minkowski13Metric4 F 1 x).toBilinForm = 0 :=
    metricTrace_emStressEnergy_eq_zero minkowski13Metric4 F 1
      (by rw [finrank_euclideanSpace, Fintype.card_fin]) x
  have hT00 (x : Euc4) : 0 < emStressEnergy minkowski13Metric4 F 1 x (e4 x 0) (e4 x 0) := by
    rw [emStressEnergy_minkowski_00 (ε₀ := 1) (c := 1) one_ne_zero one_ne_zero (by norm_num)
      F x Evec Bvec (hE x) (hB x)]
    have hEn : ‖Evec‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Evec, EuclideanSpace.basisFun_apply]
    have hBn : ‖Bvec‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Bvec, EuclideanSpace.basisFun_apply]
    rw [hEn, hBn]
    norm_num
  have hT03 (x : Euc4) : emStressEnergy minkowski13Metric4 F 1 x (e4 x 0) (e4 x 3) ≠ 0 := by
    have h := emStressEnergy_minkowski_0i (μ₀ := 1) (c := 1) one_ne_zero one_ne_zero
      F x Evec Bvec (hE x) (hB x) 2
    change emStressEnergy minkowski13Metric4 F 1 x (e4 x 0) (e4 x 3) =
      -(1 / (1 * 1)) * (cross3 Evec Bvec) 2 at h
    rw [h, cross3_apply]
    simp [Evec, Bvec, EuclideanSpace.basisFun_apply, WithLp.ofLp_toLp]
  -- Construct compactly spatially supported smooth static dust stress-energy `T_total`
  let bump : ContDiffBump (0 : Vec3) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let ρ : Vec3 → ℝ := fun r ↦ bump r
  let proj0 (x : Euc4) : TangentSpace 𝓘(ℝ, Euc4) x →L[ℝ] ℝ :=
    (EuclideanSpace.proj (ι := Fin 4) (𝕜 := ℝ) 0).comp
      (NormedSpace.fromTangentSpace x).toContinuousLinearMap
  let T_total (x : Euc4) :
      TangentSpace 𝓘(ℝ, Euc4) x →L[ℝ] TangentSpace 𝓘(ℝ, Euc4) x →L[ℝ] ℝ :=
    ρ (spatialVec x) • (proj0 x).smulRight (proj0 x)
  let X : Π x : Euc4, TangentSpace 𝓘(ℝ, Euc4) x := fun x ↦ e4 x 0
  have hT_symm (x : Euc4) (u v : TangentSpace 𝓘(ℝ, Euc4) x) : T_total x u v = T_total x v u := by
    simp only [T_total, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    ring
  have hT_diff (x : Euc4) : ∀ ⦃σ τ : Π y : Euc4, TangentSpace 𝓘(ℝ, Euc4) y⦄,
      MDifferentiableAt 𝓘(ℝ, Euc4) 𝓘(ℝ, Euc4).tangent
        (fun y ↦ TotalSpace.mk' Euc4 y (σ y)) x →
      MDifferentiableAt 𝓘(ℝ, Euc4) 𝓘(ℝ, Euc4).tangent
        (fun y ↦ TotalSpace.mk' Euc4 y (τ y)) x →
      MDifferentiableAt 𝓘(ℝ, Euc4) 𝓘(ℝ, ℝ)
        (fun y ↦ T_total y (σ y) (τ y)) x := fun σ τ hσ hτ ↦ by
    have hρx : DifferentiableAt ℝ (fun y : Euc4 ↦ ρ (spatialVec y)) x :=
      ((bump.contDiff (n := (⊤ : ℕ∞))).comp spatialVec.contDiff).differentiable (by simp) x
    have hfσ : DifferentiableAt ℝ (fun y ↦ (NormedSpace.fromTangentSpace y (σ y)) 0) x :=
      (EuclideanSpace.proj (ι := Fin 4) (𝕜 := ℝ) 0).differentiableAt.comp x
        (mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hσ)
    have hfτ : DifferentiableAt ℝ (fun y ↦ (NormedSpace.fromTangentSpace y (τ y)) 0) x :=
      (EuclideanSpace.proj (ι := Fin 4) (𝕜 := ℝ) 0).differentiableAt.comp x
        (mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hτ)
    have heq : (fun y ↦ T_total y (σ y) (τ y)) =
        fun y ↦ ρ (spatialVec y) * ((NormedSpace.fromTangentSpace y (σ y)) 0 *
          (NormedSpace.fromTangentSpace y (τ y)) 0) := by
      funext y
      simp only [T_total, proj0, smul_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, smul_eq_mul]
      rfl
    rw [heq]
    exact (hρx.mul (hfσ.mul hfτ)).mdifferentiableAt
  have hdivT (x : Euc4) :
      minkowski13Metric4.divBilin minkowski13Metric4.leviCivitaConnection T_total x = 0 := by
    ext z
    let ε : Fin 4 → ℝ := ![1, -1, -1, -1]
    have hε : ∀ γ, ε γ ^ 2 = 1 := fun γ ↦ by fin_cases γ <;> norm_num [ε]
    let b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euc4) x) :=
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map
        (NormedSpace.fromTangentSpace x).symm.toLinearEquiv
    have hb : ∀ γ δ, minkowski13Metric4 x (b γ) (b δ) = if γ = δ then ε γ else 0 := fun γ δ ↦ by
      change minkowski13Metric4 x (e4 x γ) (e4 x δ) = if γ = δ then ε γ else 0
      rw [minkowski13Metric4_apply]
      simp only [e4, ContinuousLinearEquiv.apply_symm_apply]
      fin_cases γ <;> fin_cases δ <;>
        simp [minkowski13BilinCLM_apply, EuclideanSpace.basisFun_apply, ε]
    rw [minkowski13Metric4.divBilin_eq_sum_pseudoOrthonormal _ _ x b ε hε hb z]
    refine Finset.sum_eq_zero fun μ _ ↦ ?_
    let S (v : Euc4) : Π y : Euc4, TangentSpace 𝓘(ℝ, Euc4) y :=
      fun y ↦ (NormedSpace.fromTangentSpace y).symm v
    have hS_diff (v : Euc4) :
        DifferentiableAt ℝ (fun y ↦ NormedSpace.fromTangentSpace y (S v y)) x := by
      have : (fun y : Euc4 ↦ NormedSpace.fromTangentSpace y (S v y)) = fun _ ↦ v := by
        funext y; simp [S]
      rw [this]; exact differentiableAt_const v
    have hS_mdiff (v : Euc4) :
        MDifferentiableAt 𝓘(ℝ, Euc4) 𝓘(ℝ, Euc4).tangent
          (fun y ↦ TotalSpace.mk' Euc4 y (S v y)) x :=
      mdifferentiableAt_vectorSpace_iff_differentiableAt.2 (hS_diff v)
    have hS_cov (v : Euc4) (u : TangentSpace 𝓘(ℝ, Euc4) x) :
        minkowski13Metric4.leviCivitaConnection (S v) x u = 0 := by
      apply (NormedSpace.fromTangentSpace x).injective
      rw [minkowski13Metric4_leviCivitaConnection_apply (hS_diff v) u, map_zero]
      have : (fun y : Euc4 ↦ NormedSpace.fromTangentSpace y (S v y)) = fun _ ↦ v := by
        funext y; simp [S]
      rw [this, fderiv_const_apply, zero_apply]
    let u₁ := EuclideanSpace.basisFun (Fin 4) ℝ μ
    let u₂ := NormedSpace.fromTangentSpace x z
    have hval := minkowski13Metric4.leviCivitaConnection.derivBilinearTensor_apply (hT_diff x)
      (hS_mdiff u₁) (hS_mdiff u₂) (e4 x μ)
    change ε μ * minkowski13Metric4.leviCivitaConnection.derivBilinearTensor T_total x
      (e4 x μ) z (e4 x μ) = 0
    have hS1 : S u₁ x = e4 x μ := rfl
    have hS2 : S u₂ x = z := ContinuousLinearEquiv.symm_apply_apply _ _
    rw [hS1, hS2, hS_cov u₁ (e4 x μ), hS_cov u₂ (e4 x μ)] at hval
    simp only [map_zero, zero_apply, sub_zero] at hval
    rw [hval]
    have hfn : (fun y ↦ T_total y (S u₁ y) (S u₂ y)) =
        fun y ↦ (u₁ 0 * u₂ 0) * ρ (spatialVec y) := by
      funext y
      simp only [T_total, proj0, S, smul_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply, smul_eq_mul]
      change ρ (spatialVec y) * (u₁ 0 * u₂ 0) = _; ring
    rw [hfn, mvfderiv_eq_fderiv]
    fin_cases μ
    · have h0 : fderiv ℝ (fun y ↦ (u₁ 0 * u₂ 0) * ρ (spatialVec y)) x
          (NormedSpace.fromTangentSpace x (e4 x 0)) = 0 := by
        have hcomp : HasFDerivAt (fun y ↦ (u₁ 0 * u₂ 0) * ρ (spatialVec y)) _ x :=
          (((bump.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp)
            (spatialVec x)).hasFDerivAt.comp x spatialVec.hasFDerivAt).const_mul (u₁ 0 * u₂ 0)
        rw [hcomp.fderiv]
        have hsp0 : spatialVec (NormedSpace.fromTangentSpace x (e4 x 0)) = 0 := by
          ext j; simp [e4, EuclideanSpace.basisFun_apply]
        simp [hsp0]
      change ε 0 * fderiv ℝ (fun y ↦ (u₁ 0 * u₂ 0) * ρ (spatialVec y)) x
        (NormedSpace.fromTangentSpace x (e4 x 0)) = 0
      rw [h0, mul_zero]
    · have hu0 : u₁ 0 = 0 := by simp [u₁, EuclideanSpace.basisFun_apply]
      simp [hu0]
    · have hu0 : u₁ 0 = 0 := by simp [u₁, EuclideanSpace.basisFun_apply]
      simp [hu0]
    · have hu0 : u₁ 0 = 0 := by simp [u₁, EuclideanSpace.basisFun_apply]
      simp [hu0]
  have hX_diff (x : Euc4) :
      DifferentiableAt ℝ (fun y ↦ NormedSpace.fromTangentSpace y (X y)) x := by
    have : (fun y : Euc4 ↦ NormedSpace.fromTangentSpace y (X y)) =
        fun _ ↦ EuclideanSpace.basisFun (Fin 4) ℝ 0 :=
      funext fun y ↦ ContinuousLinearEquiv.apply_symm_apply _ _
    rw [this]; exact differentiableAt_const _
  have hX_cov (x : Euc4) (u : TangentSpace 𝓘(ℝ, Euc4) x) :
      minkowski13Metric4.leviCivitaConnection X x u = 0 := by
    apply (NormedSpace.fromTangentSpace x).injective
    rw [minkowski13Metric4_leviCivitaConnection_apply (hX_diff x) u, map_zero]
    have : (fun y : Euc4 ↦ NormedSpace.fromTangentSpace y (X y)) =
        fun _ ↦ EuclideanSpace.basisFun (Fin 4) ℝ 0 :=
      funext fun y ↦ ContinuousLinearEquiv.apply_symm_apply _ _
    rw [this, fderiv_const_apply, zero_apply]
  have hKill : minkowski13Metric4.IsKillingField minkowski13Metric4.leviCivitaConnection X := by
    rw [ContMDiffNondegenerateMetric.isKillingField_iff_apply]
    intro x u v
    rw [hX_cov, hX_cov]
    simp
  have hJX (x : Euc4) : killingCurrent minkowski13Metric4 T_total X x =
      ρ (spatialVec x) • e4 x 0 := by
    rw [← sub_eq_zero]
    refine (minkowski13Metric4.nondegenerate x).1 _ fun v ↦ ?_
    change minkowski13Metric4 x (killingCurrent minkowski13Metric4 T_total X x -
      ρ (spatialVec x) • e4 x 0) v = 0
    rw [map_sub, sub_apply, apply_killingCurrent_apply, map_smul]
    simp only [T_total, proj0, X, e4, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, smul_eq_mul, minkowski13Metric4_apply,
      minkowski13BilinCLM_apply, EuclideanSpace.basisFun_apply]
    change ρ (spatialVec x) * (1 * (NormedSpace.fromTangentSpace x v) 0) -
      ρ (spatialVec x) * (1 * (NormedSpace.fromTangentSpace x v) 0 - 0 * _ - 0 * _ - 0 * _) = 0
    ring
  have hJX_c1 : ContDiff ℝ 1 (fun y : Euc4 ↦
      NormedSpace.fromTangentSpace y (killingCurrent minkowski13Metric4 T_total X y)) := by
    have heq : (fun y : Euc4 ↦
        NormedSpace.fromTangentSpace y (killingCurrent minkowski13Metric4 T_total X y)) =
        fun y ↦ ρ (spatialVec y) • EuclideanSpace.basisFun (Fin 4) ℝ 0 := by
      funext y; rw [hJX y, map_smul]; simp [e4]
    rw [heq]
    exact (((bump.contDiff (n := 1)).comp spatialVec.contDiff)).smul contDiff_const
  have hJX_supp : ∃ K : Set Vec3, IsCompact K ∧ ∀ s r, r ∉ K →
      killingCurrent minkowski13Metric4 T_total X (spacetimePoint 1 s r) = 0 := by
    refine ⟨Metric.closedBall (0 : Vec3) 2, isCompact_closedBall 0 2, fun s r hr ↦ ?_⟩
    rw [hJX, spatialVec_spacetimePoint]
    have h0 : ρ r = 0 := bump.zero_of_le_dist (le_of_lt (by
      simpa [Metric.mem_closedBall, dist_zero_right] using hr))
    rw [h0, zero_smul]
  have hdivJX (x : Euc4) :
      divVec minkowski13Metric4.leviCivitaConnection
        (killingCurrent minkowski13Metric4 T_total X) x = 0 :=
    divVec_killingCurrent_eq_zero minkowski13Metric4 hT_symm (hT_diff x)
      (mdifferentiableAt_vectorSpace_iff_differentiableAt.2 (hX_diff x)) (hdivT x) hKill
  have hQ_const (t₀ t₁ : ℝ) : hypersurfaceCharge T_total X 1 t₁ =
    hypersurfaceCharge T_total X 1 t₀ :=
    hypersurfaceCharge_const T_total X 1 hJX_c1 hJX_supp hdivJX t₀ t₁
  have hQ_pos (t : ℝ) : 0 < hypersurfaceCharge T_total X 1 t := by
    have hfn : (fun r : Vec3 ↦ (NormedSpace.fromTangentSpace (spacetimePoint 1 t r)
        (killingCurrent minkowski13Metric4 T_total X (spacetimePoint 1 t r))) 0) = ρ := by
      funext r
      rw [hJX, map_smul, spatialVec_spacetimePoint]
      simp [e4, EuclideanSpace.basisFun_apply]
    rw [hypersurfaceCharge_def, hfn]
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg (fun r ↦ bump.nonneg)
      (bump.continuous.integrable_of_hasCompactSupport bump.hasCompactSupport)]
    have hsub : Metric.ball (0 : Vec3) 1 ⊆ Function.support ρ := by
      intro r hr
      simp only [Function.mem_support, ρ]
      have h1 : bump r = 1 := bump.one_of_mem_closedBall (Metric.ball_subset_closedBall hr)
      linarith
    exact lt_of_lt_of_le (Metric.measure_ball_pos volume (0 : Vec3) zero_lt_one)
      (measure_mono hsub)
  exact ⟨F, T_total, X, hFne, hdF, hdivF, hdivTem, htrTem,
    emStressEnergy_symm minkowski13Metric4 F 1, hT00, hT03, hT_symm, hdivT, hKill,
    hQ_const, fun t ↦ (hQ_pos t).ne'⟩

end Witness

end Papers.arxiv_2610_38128

end
