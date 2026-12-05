module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydin, Rafael Lopez,
   "Curvatures of curves in $\mathbb{R}^{2}$ endowed with a canonical linear connection",
   arXiv:2606.26864, https://arxiv.org/abs/2606.26864. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2606_26864.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Geodesic Curvature of Plane Curves under Canonical Linear Connections

Formalization of Section 4 of Muhittin Evren Aydin and Rafael López,
*Curvatures of curves in $\mathbb{R}^{2}$ endowed with a canonical linear connection*
(`arXiv:2606.26864`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_26864.isCLGeodesicOn_iff` (Theorem 4.1): classification of
  $\nabla$-geodesics as straight lines parallel to $\mathbf{W}$ or curves satisfying
  $\kappa = m\langle \mathbf{W}, N\rangle$ for a metric connection ($m + n = 0$).
* `Papers.arxiv_2606_26864.example42Conn`, `example42Circle`,
  `example42_circle_isCLGeodesicOn` (Example 4.2): explicit circular geodesic for the metric
  connection with $\mathbf{W} = (1, 0)$ and $m(x, y) = -n(x, y) = -1/x$.
* `Papers.arxiv_2606_26864.frenetCurvature_quadratic_of_geodesicCurvature`,
  `discriminant_nonneg_of_geodesicCurvature`, `frenetCurvature_eq_of_geodesicCurvature`
  (Theorem 4.3): quadratic relation and discriminant bound relating $\kappa$ and
  $\kappa_g$.
* `Papers.arxiv_2606_26864.existsUnique_local_curve_with_geodesicCurvature`
  (Theorem 4.4): local existence and uniqueness of unit-speed curves with prescribed
  geodesic curvature $k(s) > 0$ and initial data $(p_0, \theta_0^*)$ for each sign branch
  $\varepsilon \in \{1, -1\}$.
* `Papers.arxiv_2606_26864.frenetCurvature_eq_of_const_geodesicCurvature`,
  `geodesicCurvature_eq_const_iff_of_leviCivita` (Corollary 4.5): constant
  geodesic curvature specialization and the Levi-Civita case ($m = n = 0$, where
  $\kappa_g = \sqrt{2}|\kappa|$).
* `Papers.arxiv_2606_26864.example46_i_angle_ode`, `v`, `example46Curve`,
  `example46_ii_curve_geodesicCurvature`, `vTanh`, `example46TanhCurve`,
  `example46_ii_repaired_geodesicCurvature` (Example 4.6): angle ODE and explicit curves with
  $\kappa_g = 1$.
* `Papers.arxiv_2606_26864.tangentialCurvature_eq_relAngle`,
  `geodesicCurvature_eq_relAngle` (Theorem 4.7): expressions for $\kappa_t$ and
  $\kappa_g$ in terms of the relative angle $\psi(s) = \theta(s) - \theta_0$.
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2606_26864

/-! ### Angle-Parametrized Unit Tangents -/

/-- Inner product between `dirVec θ₀` and `rot90 (dirVec θ)` is `-sin (θ - θ₀)`. -/
theorem inner_dirVec_rot90_dirVec (θ₀ θ : ℝ) :
    ⟪dirVec θ₀, rot90 (dirVec θ)⟫ = -Real.sin (θ - θ₀) := by
  simp only [dirVec_apply_zero, dirVec_apply_one, rot90_apply_zero, rot90_apply_one,
    inner_eq_coord, Real.sin_sub]
  ring

/-- Derivative of `t ↦ dirVec (θ t)` along a differentiable angle function `θ`. -/
theorem hasDerivAt_dirVec {θ : ℝ → ℝ} {s θ' : ℝ} (hθ : HasDerivAt θ θ' s) :
    HasDerivAt (fun t ↦ dirVec (θ t)) (θ' • rot90 (dirVec (θ s))) s := by
  have hcos : HasDerivAt (fun t ↦ Real.cos (θ t)) (-Real.sin (θ s) * θ') s :=
    (Real.hasDerivAt_cos (θ s)).comp s hθ
  have hsin : HasDerivAt (fun t ↦ Real.sin (θ t)) (Real.cos (θ s) * θ') s :=
    (Real.hasDerivAt_sin (θ s)).comp s hθ
  have hcomb : HasDerivAt (fun t ↦ (Real.cos (θ t)) • vec2 1 0 + (Real.sin (θ t)) • vec2 0 1)
      ((-Real.sin (θ s) * θ') • vec2 1 0 + (Real.cos (θ s) * θ') • vec2 0 1) s :=
    (hcos.smul_const (vec2 1 0)).add (hsin.smul_const (vec2 0 1))
  convert hcomb using 1
  · ext t i
    fin_cases i <;> simp
  · ext i
    fin_cases i <;> simp <;> ring

/-- For a curve whose unit tangent equals `dirVec (θ t)` on an open set `I`, the signed Frenet
curvature at `s ∈ I` equals `deriv θ s`. -/
theorem frenetCurvature_eq_deriv_angle {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {θ : ℝ → ℝ}
    {I : Set ℝ} (hI : IsOpen I) (hT : ∀ t ∈ I, unitTangent γ t = dirVec (θ t))
    {s : ℝ} (hs : s ∈ I) (hθ : DifferentiableAt ℝ θ s) :
    frenetCurvature γ s = deriv θ s := by
  have hev : unitTangent γ =ᶠ[nhds s] fun t ↦ dirVec (θ t) :=
    Filter.eventuallyEq_of_mem (hI.mem_nhds hs) hT
  have hdT : deriv (unitTangent γ) s = (deriv θ s) • rot90 (dirVec (θ s)) := by
    rw [hev.deriv_eq]
    exact (hasDerivAt_dirVec hθ.hasDerivAt).deriv
  have hN : unitNormal γ s = rot90 (dirVec (θ s)) := by
    rw [unitNormal_def, ← unitTangent_def, hT s hs]
  rw [frenetCurvature_def, hdT, hN, inner_smul_left, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq, norm_rot90, norm_dirVec, one_pow, mul_one]

/-- Integration of the Frenet curvature produces a $C^1$ tangent angle function along any $C^2$
unit-speed curve on an open symmetric interval `Set.Ioo (-δ) δ`. -/
private theorem exists_angle_of_isUnitSpeedOn {δ : ℝ} (hδ : 0 < δ)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ2 : ContDiffOn ℝ 2 γ (Set.Ioo (-δ) δ))
    (hspeed : IsUnitSpeedOn γ (Set.Ioo (-δ) δ))
    {θ₀_star : ℝ} (hT0 : unitTangent γ 0 = dirVec θ₀_star) :
    ∃ θ : ℝ → ℝ,
      θ 0 = θ₀_star ∧
      (∀ s ∈ Set.Ioo (-δ) δ, HasDerivAt θ (frenetCurvature γ s) s) ∧
      (∀ s ∈ Set.Ioo (-δ) δ, unitTangent γ s = dirVec (θ s)) := by
  let I := Set.Ioo (-δ) δ
  have hI : IsOpen I := isOpen_Ioo
  have h0I : (0 : ℝ) ∈ I := ⟨by linarith, hδ⟩
  have hT_c1 : ContDiffOn ℝ 1 (unitTangent γ) I := hγ2.deriv_of_isOpen hI (by norm_num)
  have hN_c1 : ContDiffOn ℝ 1 (unitNormal γ) I := rot90CLM.contDiff.comp_contDiffOn hT_c1
  have hdT_cont : ContinuousOn (deriv (unitTangent γ)) I :=
    (hT_c1.deriv_of_isOpen hI (m := 0) (by simp)).continuousOn
  have hκ_cont : ContinuousOn (frenetCurvature γ) I :=
    hdT_cont.inner hN_c1.continuousOn
  let θ : ℝ → ℝ := fun s ↦ θ₀_star + ∫ t in (0 : ℝ)..s, frenetCurvature γ t
  have hθ0 : θ 0 = θ₀_star := by simp [θ]
  have hθ_deriv : ∀ s ∈ I, HasDerivAt θ (frenetCurvature γ s) s := by
    intro s hs
    have huIcc : Set.uIcc (0 : ℝ) s ⊆ I :=
      (isPreconnected_Ioo.ordConnected).uIcc_subset h0I hs
    have hint : HasDerivAt (fun u ↦ ∫ t in (0 : ℝ)..u, frenetCurvature γ t)
        (frenetCurvature γ s) s :=
      intervalIntegral.integral_hasDerivAt_right
        ((hκ_cont.mono huIcc).intervalIntegrable)
        (hκ_cont.stronglyMeasurableAtFilter hI s hs)
        (hκ_cont.continuousAt (hI.mem_nhds hs))
    simpa [θ] using hint.const_add θ₀_star
  let c : ℝ → ℝ := fun s ↦ ⟪unitTangent γ s, dirVec (θ s)⟫
  have hc_deriv : ∀ s ∈ I, HasDerivAt c 0 s := by
    intro s hs
    have hT_diff : DifferentiableAt ℝ (unitTangent γ) s :=
      (hT_c1.differentiableOn one_ne_zero s hs).differentiableAt (hI.mem_nhds hs)
    have hd1 : HasDerivAt (unitTangent γ) (frenetCurvature γ s • unitNormal γ s) s := by
      rw [← deriv_unitTangent_eq_frenetCurvature_smul_unitNormal hI hγ2 hspeed hs]
      exact hT_diff.hasDerivAt
    have hd2 : HasDerivAt (fun t ↦ dirVec (θ t))
        (frenetCurvature γ s • rot90 (dirVec (θ s))) s :=
      hasDerivAt_dirVec (hθ_deriv s hs)
    let projCLM (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj i).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap
    have hd1i (i : Fin 2) :
        HasDerivAt (fun t ↦ unitTangent γ t i) ((frenetCurvature γ s • unitNormal γ s) i) s :=
      (projCLM i).hasFDerivAt.comp_hasDerivAt s hd1
    have hd2i (i : Fin 2) :
        HasDerivAt (fun t ↦ dirVec (θ t) i) ((frenetCurvature γ s • rot90 (dirVec (θ s))) i) s :=
      (projCLM i).hasFDerivAt.comp_hasDerivAt s hd2
    have hcd : HasDerivAt c
        ((frenetCurvature γ s • unitNormal γ s) 0 * dirVec (θ s) 0 +
          unitTangent γ s 0 * (frenetCurvature γ s • rot90 (dirVec (θ s))) 0 +
          ((frenetCurvature γ s • unitNormal γ s) 1 * dirVec (θ s) 1 +
            unitTangent γ s 1 * (frenetCurvature γ s • rot90 (dirVec (θ s))) 1)) s := by
      convert ((hd1i 0).mul (hd2i 0)).add ((hd1i 1).mul (hd2i 1)) using 1
      ext t
      exact inner_eq_coord (unitTangent γ t) (dirVec (θ t))
    have hzero :
        (frenetCurvature γ s • unitNormal γ s) 0 * dirVec (θ s) 0 +
          unitTangent γ s 0 * (frenetCurvature γ s • rot90 (dirVec (θ s))) 0 +
          ((frenetCurvature γ s • unitNormal γ s) 1 * dirVec (θ s) 1 +
            unitTangent γ s 1 * (frenetCurvature γ s • rot90 (dirVec (θ s))) 1) = 0 := by
      rw [unitNormal_def, ← unitTangent_def]
      simp only [PiLp.smul_apply, smul_eq_mul, rot90_apply_zero, rot90_apply_one]
      ring
    rwa [hzero] at hcd
  have hc_const : ∀ s ∈ I, c s = 1 := by
    intro s hs
    have heq : c s = c 0 :=
      (convex_Ioo (-δ) δ).is_const_of_fderivWithin_eq_zero
        (fun t ht ↦ (hc_deriv t ht).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          rw [(hc_deriv t ht).differentiableAt.fderivWithin (hI.uniqueDiffWithinAt ht),
            (hc_deriv t ht).hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_zero])
        hs h0I
    rw [heq]
    dsimp [c]
    rw [← unitTangent_def, hT0, hθ0, inner_dirVec_self]
  refine ⟨θ, hθ0, hθ_deriv, fun s hs ↦ ?_⟩
  have hcs : ⟪unitTangent γ s, dirVec (θ s)⟫ = 1 := hc_const s hs
  have hnorm_sub : ‖unitTangent γ s - dirVec (θ s)‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_unitTangent_self hspeed hs, inner_dirVec_self,
      real_inner_comm (unitTangent γ s) (dirVec (θ s)), hcs]
    ring
  have hnorm0 : ‖unitTangent γ s - dirVec (θ s)‖ = 0 := by
    nlinarith [norm_nonneg (unitTangent γ s - dirVec (θ s))]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-! ### Theorem 4.1: Classification of $\nabla$-Geodesics -/

/-- **Theorem 4.1**: Let `∇` be a `cl-connection` determined by `(W, m, n)`.
Under the metric/non-metric dichotomy (`m + n = 0` identically along `γ`, or
`{s ∈ I | (m + n)(γ(s)) ≠ 0}` dense), a $C^2$ unit-speed curve `γ` on a nonempty open connected
interval `I` is a `∇`-geodesic if and only if either:
1. `γ` is a straight line parallel to `W`: `γ(s) = (ε s) • W + w` with `ε ∈ {1, -1}`, or
2. `∇` is metric along `γ` (`(m + n)(γ(s)) = 0`) and `κ(s) = m(γ(s)) ⟪W, N(s)⟫`. -/
theorem isCLGeodesicOn_iff (conn : CLConnection)
    {I : Set ℝ} (hI : IsOpen I) (hIne : I.Nonempty) (hIconn : IsPreconnected I)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ2 : ContDiffOn ℝ 2 γ I) (hspeed : IsUnitSpeedOn γ I)
    (hdich : (∀ s ∈ I, (conn.m + conn.n) (γ s) = 0) ∨
      Dense {s ∈ I | (conn.m + conn.n) (γ s) ≠ 0}) :
    IsCLGeodesicOn conn γ I ↔
      (∃ (ε : ℝ) (w : EuclideanSpace ℝ (Fin 2)), (ε = 1 ∨ ε = -1) ∧
        ∀ s ∈ I, γ s = (ε * s) • conn.W + w) ∨
      ((∀ s ∈ I, (conn.m + conn.n) (γ s) = 0) ∧
        ∀ s ∈ I, frenetCurvature γ s = conn.m (γ s) * ⟪conn.W, unitNormal γ s⟫) := by
  constructor
  · intro hgeo
    have h12 : ∀ s ∈ I,
        frenetCurvature γ s + conn.n (γ s) * ⟪conn.W, unitNormal γ s⟫ = 0 ∧
          conn.m (γ s) * ⟪conn.W, unitNormal γ s⟫ - frenetCurvature γ s = 0 :=
      fun s hs ↦ (geodesicCurvature_eq_zero_iff conn γ s).mp (hgeo s hs)
    rcases hdich with hmetric | hdense
    · right
      refine ⟨hmetric, fun s hs ↦ ?_⟩
      linarith [(h12 s hs).2]
    · left
      let S : Set ℝ := {s ∈ I | (conn.m + conn.n) (γ s) ≠ 0}
      have hS_orth : ∀ s ∈ S, ⟪conn.W, unitNormal γ s⟫ = 0 := by
        intro s hs
        obtain ⟨h1, h2⟩ := h12 s hs.1
        have hsum : (conn.m (γ s) + conn.n (γ s)) * ⟪conn.W, unitNormal γ s⟫ = 0 := by
          linarith
        exact (mul_eq_zero.mp hsum).resolve_left hs.2
      have hT_c1 : ContDiffOn ℝ 1 (unitTangent γ) I := hγ2.deriv_of_isOpen hI (by norm_num)
      have hN_cont : ContinuousOn (unitNormal γ) I :=
        (rot90CLM.contDiff.comp_contDiffOn hT_c1).continuousOn
      have hφ_cont : ContinuousOn (fun s ↦ ⟪conn.W, unitNormal γ s⟫) I :=
        continuousOn_const.inner hN_cont
      have hI_orth : ∀ s ∈ I, ⟪conn.W, unitNormal γ s⟫ = 0 := by
        intro s hs
        have hcl : s ∈ closure S := by rw [hdense.closure_eq]; trivial
        have hlim : Filter.Tendsto (fun t ↦ ⟪conn.W, unitNormal γ t⟫)
            (nhdsWithin s I) (nhds ⟪conn.W, unitNormal γ s⟫) :=
          hφ_cont s hs
        rw [hI.nhdsWithin_eq hs] at hlim
        have hne : Filter.NeBot (nhds s ⊓ Filter.principal S) := mem_closure_iff_clusterPt.mp hcl
        have hlimS : Filter.Tendsto (fun t ↦ ⟪conn.W, unitNormal γ t⟫)
            (nhds s ⊓ Filter.principal S) (nhds ⟪conn.W, unitNormal γ s⟫) :=
          hlim.mono_left inf_le_left
        have hlim0 : Filter.Tendsto (fun t ↦ ⟪conn.W, unitNormal γ t⟫)
            (nhds s ⊓ Filter.principal S) (nhds 0) :=
          tendsto_const_nhds.congr'
            (Filter.eventuallyEq_of_mem (Filter.mem_inf_of_right (Filter.mem_principal_self S))
              fun _ ht ↦ (hS_orth _ ht).symm)
        exact tendsto_nhds_unique hlimS hlim0
      let α : ℝ → ℝ := fun s ↦ ⟪conn.W, unitTangent γ s⟫
      have hα_cont : ContinuousOn α I := continuousOn_const.inner hT_c1.continuousOn
      have hα_sq : ∀ s ∈ I, α s ^ 2 = 1 := by
        intro s hs
        have hpyth := inner_sq_add_inner_rot90_sq (hspeed s hs) conn.W
        change α s ^ 2 + ⟪conn.W, unitNormal γ s⟫ ^ 2 = ‖conn.W‖ ^ 2 at hpyth
        rw [hI_orth s hs, conn.hW] at hpyth
        linarith
      obtain ⟨s₀, hs₀⟩ := hIne
      have hα0_cases : α s₀ = 1 ∨ α s₀ = -1 := sq_eq_one_iff.mp (hα_sq s₀ hs₀)
      have hα_eq : ∀ s ∈ I, α s = α s₀ := by
        intro s hs
        have hαs_cases : α s = 1 ∨ α s = -1 := sq_eq_one_iff.mp (hα_sq s hs)
        by_contra hne
        rcases le_total (α s₀) (α s) with hle | hle
        · have hmid : (0 : ℝ) ∈ Set.Icc (α s₀) (α s) := by
            rcases hα0_cases with h0 | h0 <;> rcases hαs_cases with h1 | h1 <;>
              simp_all; linarith
          obtain ⟨t, htI, hαt⟩ := hIconn.intermediate_value hs₀ hs hα_cont hmid
          have ht_sq := hα_sq t htI
          rw [hαt] at ht_sq
          norm_num at ht_sq
        · have hmid : (0 : ℝ) ∈ Set.Icc (α s) (α s₀) := by
            rcases hα0_cases with h0 | h0 <;> rcases hαs_cases with h1 | h1 <;>
              simp_all; linarith
          obtain ⟨t, htI, hαt⟩ := hIconn.intermediate_value hs hs₀ hα_cont hmid
          have ht_sq := hα_sq t htI
          rw [hαt] at ht_sq
          norm_num at ht_sq
      refine ⟨α s₀, γ s₀ - (α s₀ * s₀) • conn.W, hα0_cases, fun s hs ↦ ?_⟩
      have hT_eq : ∀ t ∈ I, deriv γ t = α s₀ • conn.W := by
        intro t ht
        have hW : conn.W = α t • unitTangent γ t +
            ⟪conn.W, unitNormal γ t⟫ • unitNormal γ t :=
          vec_decomp_tangent_normal (hspeed t ht) conn.W
        rw [hI_orth t ht, zero_smul, add_zero, hα_eq t ht] at hW
        calc
          deriv γ t = unitTangent γ t := rfl
          _ = (1 : ℝ) • unitTangent γ t := (one_smul ℝ _).symm
          _ = (α s₀ ^ 2) • unitTangent γ t := by rw [hα_sq s₀ hs₀]
          _ = (α s₀ * α s₀) • unitTangent γ t := by rw [sq]
          _ = α s₀ • (α s₀ • unitTangent γ t) := mul_smul _ _ _
          _ = α s₀ • conn.W := by rw [← hW]
      let g : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ γ t - (α s₀ * t) • conn.W
      have hg_deriv : ∀ t ∈ I, HasDerivAt g 0 t := by
        intro t ht
        have hγ_diff : DifferentiableAt ℝ γ t :=
          (hγ2.differentiableOn (by norm_num) t ht).differentiableAt (hI.mem_nhds ht)
        have hlin : HasDerivAt (fun u : ℝ ↦ (α s₀ * u) • conn.W) (α s₀ • conn.W) t := by
          simpa using ((hasDerivAt_id t).const_mul (α s₀)).smul_const conn.W
        have hsub := hγ_diff.hasDerivAt.sub hlin
        rw [hT_eq t ht, sub_self] at hsub
        exact hsub
      have hg_eq : g s = g s₀ :=
        hIconn.ordConnected.convex.is_const_of_fderivWithin_eq_zero
          (fun t ht ↦ (hg_deriv t ht).differentiableAt.differentiableWithinAt)
          (fun t ht ↦ by
            rw [(hg_deriv t ht).differentiableAt.fderivWithin (hI.uniqueDiffWithinAt ht),
              (hg_deriv t ht).hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_zero])
          hs hs₀
      have hadd := congrArg (· + (α s₀ * s) • conn.W) hg_eq
      simp only [g, sub_add_cancel] at hadd
      rw [hadd]
      abel
  · rintro (⟨ε, w, _, hline⟩ | ⟨hmetric, hκ⟩) s hs
    · have hdγ : ∀ t ∈ I, deriv γ t = ε • conn.W := by
        intro t ht
        have hevt : γ =ᶠ[nhds t] fun u ↦ (ε * u) • conn.W + w :=
          Filter.eventuallyEq_of_mem (hI.mem_nhds ht) hline
        rw [hevt.deriv_eq]
        have hd1 := ((((hasDerivAt_id t).const_mul ε).smul_const conn.W).add_const w).deriv
        rwa [mul_one] at hd1
      have hdT : deriv (unitTangent γ) s = 0 := by
        have hevT : unitTangent γ =ᶠ[nhds s] fun _ ↦ ε • conn.W :=
          Filter.eventuallyEq_of_mem (hI.mem_nhds hs) hdγ
        rw [hevT.deriv_eq, deriv_const]
      have hκ0 : frenetCurvature γ s = 0 := by
        rw [frenetCurvature_def, hdT, inner_zero_left]
      have hN0 : ⟪conn.W, unitNormal γ s⟫ = 0 := by
        rw [unitNormal_def, hdγ s hs, rot90_smul, inner_smul_right,
          inner_self_rot90, mul_zero]
      rw [geodesicCurvature_eq_zero_iff, hκ0, hN0]
      simp
    · rw [geodesicCurvature_eq_zero_iff]
      have hn : conn.n (γ s) = -conn.m (γ s) := eq_neg_of_add_eq_zero_right (hmetric s hs)
      rw [hκ s hs, hn]
      constructor <;> ring

/-! ### Example 4.2: Circular Geodesic of a Metric Connection -/

/-- The metric `cl-connection` of Example 4.2 with $\mathbf{W} = (1, 0)$, $m(x, y) = -1/x$, and
$n(x, y) = 1/x$. -/
def example42Conn : CLConnection :=
  CLConnection.ofAngle 0 (fun p ↦ -(p 0)⁻¹) (fun p ↦ (p 0)⁻¹)

/-- The circle $\gamma(s) = 2(\cos(s/2), \sin(s/2))$ of Example 4.2. -/
def example42Circle (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (2 : ℝ) • dirVec (s / 2)

/-- **Example 4.2**: On $(-\pi, \pi)$, the circle $\gamma(s) = 2(\cos(s/2), \sin(s/2))$ has unit
speed and is a geodesic with respect to `example42Conn`. -/
theorem example42_circle_isCLGeodesicOn :
    IsUnitSpeedOn example42Circle (Set.Ioo (-Real.pi) Real.pi) ∧
      IsCLGeodesicOn example42Conn example42Circle (Set.Ioo (-Real.pi) Real.pi) := by
  have hd_half (s : ℝ) : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) s := by
    simpa using (hasDerivAt_id s).div_const (2 : ℝ)
  have hd_circle (s : ℝ) : HasDerivAt example42Circle (rot90 (dirVec (s / 2))) s := by
    have h1 := (hasDerivAt_dirVec (hd_half s)).const_smul (2 : ℝ)
    convert h1 using 1
    · rfl
    · rw [← smul_assoc, smul_eq_mul]
      norm_num
  have hderiv_circle (s : ℝ) : deriv example42Circle s = rot90 (dirVec (s / 2)) :=
    (hd_circle s).deriv
  have hspeed : IsUnitSpeedOn example42Circle (Set.Ioo (-Real.pi) Real.pi) := by
    intro s _
    rw [hderiv_circle s, norm_rot90, norm_dirVec]
  refine ⟨hspeed, ?_⟩
  have hc2 : ContDiffOn ℝ 2 example42Circle (Set.Ioo (-Real.pi) Real.pi) := by
    refine ContDiff.contDiffOn ?_
    have hhalf : ContDiff ℝ 2 (fun t : ℝ ↦ t / 2) := contDiff_id.div_const 2
    have hcd := (contDiff_const (c := (2 : ℝ))).smul (contDiff_vec2 (Real.contDiff_cos.comp hhalf)
      (Real.contDiff_sin.comp hhalf))
    convert hcd using 1
    ext t i
    fin_cases i <;> simp [example42Circle]
  rw [isCLGeodesicOn_iff example42Conn isOpen_Ioo ⟨0, by constructor <;> linarith [Real.pi_pos]⟩
    isPreconnected_Ioo hc2 hspeed (Or.inl fun s _ ↦ by simp [example42Conn])]
  right
  refine ⟨fun s _ ↦ by simp [example42Conn], fun s hs ↦ ?_⟩
  have hT_rot : unitTangent example42Circle = rot90CLM ∘ fun t ↦ dirVec (t / 2) := by
    funext t
    exact hderiv_circle t
  have hN : unitNormal example42Circle s = -dirVec (s / 2) := by
    rw [unitNormal_def, hderiv_circle s, rot90_rot90]
  have hdT : deriv (unitTangent example42Circle) s = -(1 / 2 : ℝ) • dirVec (s / 2) := by
    have h1 := rot90CLM.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_dirVec (hd_half s))
    rw [hT_rot, h1.deriv]
    ext i
    fin_cases i <;> simp
  have hκ : frenetCurvature example42Circle s = 1 / 2 := by
    rw [frenetCurvature_def, hdT, hN, inner_smul_left, inner_neg_right, RCLike.conj_to_real,
      inner_dirVec_self]
    ring
  have hcos_pos : 0 < Real.cos (s / 2) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith [hs.1, hs.2]
  have hx0 : example42Circle s 0 = 2 * Real.cos (s / 2) := by
    simp [example42Circle]
  have hW_inner : ⟪example42Conn.W, unitNormal example42Circle s⟫ = -Real.cos (s / 2) := by
    rw [hN, inner_neg_right]
    dsimp [example42Conn]
    rw [inner_dirVec_dirVec]
    simp
  rw [hκ, hW_inner]
  simp only [example42Conn, CLConnection.ofAngle_m, hx0]
  have hcos_ne : Real.cos (s / 2) ≠ 0 := ne_of_gt hcos_pos
  field_simp [hcos_ne]

/-! ### Theorem 4.3: Quadratic Relation for Frenet Curvature -/

/-- **Theorem 4.3 (1)** (`\label{t42}`, `\eqref{eq}`): If a curve has geodesic curvature
$\kappa_g(s) = k(s)$, then its Frenet curvature $\kappa(s)$ satisfies the quadratic equation
$2\kappa^2 - 2\langle\mathbf{W}, N\rangle(m - n)\kappa + (m^2 + n^2)\langle\mathbf{W}, N\rangle^2
- k(s)^2 = 0$. -/
theorem frenetCurvature_quadratic_of_geodesicCurvature
    (conn : CLConnection) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (k : ℝ → ℝ) (s : ℝ)
    (hk : geodesicCurvature conn γ s = k s) :
    2 * (frenetCurvature γ s) ^ 2 -
      2 * ⟪conn.W, unitNormal γ s⟫ * (conn.m (γ s) - conn.n (γ s)) * frenetCurvature γ s +
      (conn.m (γ s) ^ 2 + conn.n (γ s) ^ 2) * ⟪conn.W, unitNormal γ s⟫ ^ 2 -
      (k s) ^ 2 = 0 := by
  have hsq := geodesicCurvature_sq conn γ s
  rw [hk] at hsq
  linarith [show (frenetCurvature γ s + conn.n (γ s) * ⟪conn.W, unitNormal γ s⟫) ^ 2 +
    (conn.m (γ s) * ⟪conn.W, unitNormal γ s⟫ - frenetCurvature γ s) ^ 2 =
    2 * (frenetCurvature γ s) ^ 2 -
      2 * ⟪conn.W, unitNormal γ s⟫ * (conn.m (γ s) - conn.n (γ s)) * frenetCurvature γ s +
      (conn.m (γ s) ^ 2 + conn.n (γ s) ^ 2) * ⟪conn.W, unitNormal γ s⟫ ^ 2 by ring]

/-- **Theorem 4.3 (2)** (`\label{t42}`, `\eqref{ed}`): Non-negativity of the quadratic
discriminant: $\langle\mathbf{W}, N\rangle^2 (m + n)^2 \le 2 k(s)^2$. -/
theorem discriminant_nonneg_of_geodesicCurvature
    (conn : CLConnection) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (k : ℝ → ℝ) (s : ℝ)
    (hk : geodesicCurvature conn γ s = k s) :
    ⟪conn.W, unitNormal γ s⟫ ^ 2 * (conn.m (γ s) + conn.n (γ s)) ^ 2 ≤ 2 * (k s) ^ 2 := by
  have hquad := frenetCurvature_quadratic_of_geodesicCurvature conn γ k s hk
  have hsq : 0 ≤ (2 * frenetCurvature γ s -
      ⟪conn.W, unitNormal γ s⟫ * (conn.m (γ s) - conn.n (γ s))) ^ 2 := sq_nonneg _
  linarith [show (2 * frenetCurvature γ s -
      ⟪conn.W, unitNormal γ s⟫ * (conn.m (γ s) - conn.n (γ s))) ^ 2 =
    2 * (2 * (frenetCurvature γ s) ^ 2 -
      2 * ⟪conn.W, unitNormal γ s⟫ * (conn.m (γ s) - conn.n (γ s)) * frenetCurvature γ s +
      (conn.m (γ s) ^ 2 + conn.n (γ s) ^ 2) * ⟪conn.W, unitNormal γ s⟫ ^ 2) -
    ⟪conn.W, unitNormal γ s⟫ ^ 2 * (conn.m (γ s) + conn.n (γ s)) ^ 2 by ring]

/-- **Theorem 4.3 (3)** (`\label{t42}`, `\eqref{eq2}`): Explicit quadratic formula expressing
$\kappa(s)$ in terms of $k(s)$, $m$, $n$, and $\langle\mathbf{W}, N\rangle$. -/
theorem frenetCurvature_eq_of_geodesicCurvature
    (conn : CLConnection) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (k : ℝ → ℝ) (s : ℝ)
    (hk : geodesicCurvature conn γ s = k s) :
    frenetCurvature γ s =
      (⟪conn.W, unitNormal γ s⟫ * (conn.m (γ s) - conn.n (γ s)) +
        Real.sqrt (2 * (k s) ^ 2 -
          ⟪conn.W, unitNormal γ s⟫ ^ 2 * (conn.m (γ s) + conn.n (γ s)) ^ 2)) / 2 ∨
    frenetCurvature γ s =
      (⟪conn.W, unitNormal γ s⟫ * (conn.m (γ s) - conn.n (γ s)) -
        Real.sqrt (2 * (k s) ^ 2 -
          ⟪conn.W, unitNormal γ s⟫ ^ 2 * (conn.m (γ s) + conn.n (γ s)) ^ 2)) / 2 := by
  have hquad := frenetCurvature_quadratic_of_geodesicCurvature conn γ k s hk
  have hdisc := discriminant_nonneg_of_geodesicCurvature conn γ k s hk
  set D := 2 * (k s) ^ 2 - ⟪conn.W, unitNormal γ s⟫ ^ 2 * (conn.m (γ s) + conn.n (γ s)) ^ 2
  have hD : 0 ≤ D := sub_nonneg.mpr hdisc
  have hsq : (2 * frenetCurvature γ s -
      ⟪conn.W, unitNormal γ s⟫ * (conn.m (γ s) - conn.n (γ s))) ^ 2 = (Real.sqrt D) ^ 2 := by
    rw [Real.sq_sqrt hD]
    dsimp [D]
    rw [unitNormal_def] at hquad
    linarith [show (2 * frenetCurvature γ s -
        ⟪conn.W, rot90 (deriv γ s)⟫ * (conn.m (γ s) - conn.n (γ s))) ^ 2 =
      2 * (2 * (frenetCurvature γ s) ^ 2 -
        2 * ⟪conn.W, rot90 (deriv γ s)⟫ * (conn.m (γ s) - conn.n (γ s)) * frenetCurvature γ s +
        (conn.m (γ s) ^ 2 + conn.n (γ s) ^ 2) * ⟪conn.W, rot90 (deriv γ s)⟫ ^ 2) -
      ⟪conn.W, rot90 (deriv γ s)⟫ ^ 2 * (conn.m (γ s) + conn.n (γ s)) ^ 2 by ring]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hplus | hminus
  · left
    linarith
  · right
    linarith

/-! ### Theorem 4.4: Local Existence and Uniqueness with Prescribed $\kappa_g$ -/

/-- Discriminant function on the extended state `(s, x, y, θ) ∈ ℝ × ℝ × ℝ × ℝ`. -/
private def prescDisc (θ₀ : ℝ) (m n : EuclideanSpace ℝ (Fin 2) → ℝ) (k : ℝ → ℝ)
    (z : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  2 * (k z.1) ^ 2 -
    (Real.sin (z.2.2.2 - θ₀)) ^ 2 * (m (vec2 z.2.1 z.2.2.1) + n (vec2 z.2.1 z.2.2.1)) ^ 2

/-- Extended autonomous ODE vector field `(1, cos θ, sin θ, κ_ε(s, x, y, θ))` on
`ℝ × ℝ × ℝ × ℝ` for Theorem 4.4. -/
private def prescVF (θ₀ : ℝ) (m n : EuclideanSpace ℝ (Fin 2) → ℝ) (k : ℝ → ℝ) (ε : ℝ)
    (z : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (1, Real.cos z.2.2.2, Real.sin z.2.2.2,
    (-Real.sin (z.2.2.2 - θ₀) * (m (vec2 z.2.1 z.2.2.1) - n (vec2 z.2.1 z.2.2.1)) +
      ε * Real.sqrt (prescDisc θ₀ m n k z)) / 2)

private theorem contDiff_prescDisc {θ₀ : ℝ} {m n : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hm : ContDiff ℝ 1 m) (hn : ContDiff ℝ 1 n) {k : ℝ → ℝ} (hk : ContDiff ℝ 1 k) :
    ContDiff ℝ 1 (prescDisc θ₀ m n k) := by
  have hs : ContDiff ℝ 1 (fun z : ℝ × ℝ × ℝ × ℝ ↦ z.1) := contDiff_fst
  have hx : ContDiff ℝ 1 (fun z : ℝ × ℝ × ℝ × ℝ ↦ z.2.1) := contDiff_fst.comp contDiff_snd
  have hy : ContDiff ℝ 1 (fun z : ℝ × ℝ × ℝ × ℝ ↦ z.2.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have hθ : ContDiff ℝ 1 (fun z : ℝ × ℝ × ℝ × ℝ ↦ z.2.2.2) :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  have hp : ContDiff ℝ 1 (fun z : ℝ × ℝ × ℝ × ℝ ↦ vec2 z.2.1 z.2.2.1) := contDiff_vec2 hx hy
  have hsin : ContDiff ℝ 1 (fun z : ℝ × ℝ × ℝ × ℝ ↦ Real.sin (z.2.2.2 - θ₀)) :=
    Real.contDiff_sin.comp (hθ.sub contDiff_const)
  exact (contDiff_const.mul ((hk.comp hs).pow 2)).sub
    ((hsin.pow 2).mul (((hm.comp hp).add (hn.comp hp)).pow 2))

private theorem contDiffAt_prescVF {θ₀ : ℝ} {m n : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hm : ContDiff ℝ 1 m) (hn : ContDiff ℝ 1 n) {k : ℝ → ℝ} (hk : ContDiff ℝ 1 k) (ε : ℝ)
    {z : ℝ × ℝ × ℝ × ℝ} (hz : 0 < prescDisc θ₀ m n k z) :
    ContDiffAt ℝ 1 (prescVF θ₀ m n k ε) z := by
  have hx : ContDiff ℝ 1 (fun w : ℝ × ℝ × ℝ × ℝ ↦ w.2.1) := contDiff_fst.comp contDiff_snd
  have hy : ContDiff ℝ 1 (fun w : ℝ × ℝ × ℝ × ℝ ↦ w.2.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have hθ : ContDiff ℝ 1 (fun w : ℝ × ℝ × ℝ × ℝ ↦ w.2.2.2) :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  have hp : ContDiff ℝ 1 (fun w : ℝ × ℝ × ℝ × ℝ ↦ vec2 w.2.1 w.2.2.1) := contDiff_vec2 hx hy
  have hsin : ContDiff ℝ 1 (fun w : ℝ × ℝ × ℝ × ℝ ↦ Real.sin (w.2.2.2 - θ₀)) :=
    Real.contDiff_sin.comp (hθ.sub contDiff_const)
  have hsqrt : ContDiffAt ℝ 1 (fun w ↦ Real.sqrt (prescDisc θ₀ m n k w)) z :=
    ((contDiff_prescDisc hm hn hk).contDiffAt).sqrt (ne_of_gt hz)
  have h4 : ContDiffAt ℝ 1
      (fun w ↦ (-Real.sin (w.2.2.2 - θ₀) * (m (vec2 w.2.1 w.2.2.1) - n (vec2 w.2.1 w.2.2.1)) +
        ε * Real.sqrt (prescDisc θ₀ m n k w)) / 2) z :=
    (((hsin.neg.mul ((hm.comp hp).sub (hn.comp hp))).contDiffAt).add
      (contDiffAt_const.mul hsqrt)).div_const 2
  exact contDiffAt_const.prodMk ((Real.contDiff_cos.comp hθ).contDiffAt.prodMk
    ((Real.contDiff_sin.comp hθ).contDiffAt.prodMk h4))

/-- **Theorem 4.4** (`\label{t44}`, `\eqref{et}`, `\eqref{es0}`–`\eqref{es2}`): Given $C^1$
connection coefficients $m, n$, a $C^1$ positive function $k : \mathbb{R} \to \mathbb{R}^+$,
initial point $p_0 \in \mathbb{R}^2$, initial tangent angle $\theta_0^* \in \mathbb{R}$ satisfying
the strict discriminant inequality $2k(0)^2 > \sin^2(\theta_0^* - \theta_0)(m(p_0) + n(p_0))^2$,
and a branch sign $\varepsilon \in \{1, -1\}$, there exists $\delta > 0$ and a locally unique $C^2$
unit-speed curve $\gamma$ on $(-\delta, \delta)$ with $\gamma(0) = p_0$, $T(0) = (\cos\theta_0^*,
\sin\theta_0^*)$, $\varepsilon(\kappa(0) + \sin(\theta_0^* - \theta_0)(m(p_0) - n(p_0))/2) > 0$,
and geodesic curvature $\kappa_g(s) = k(s)$ for all $s \in (-\delta, \delta)$. -/
theorem existsUnique_local_curve_with_geodesicCurvature
    (θ₀ : ℝ) (m n : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hm : ContDiff ℝ 1 m) (hn : ContDiff ℝ 1 n)
    (k : ℝ → ℝ) (hk : ContDiff ℝ 1 k) (hk_pos : ∀ s, 0 < k s)
    (p₀ : EuclideanSpace ℝ (Fin 2)) (θ₀_star : ℝ)
    (ht : 2 * (k 0) ^ 2 >
      (Real.sin (θ₀_star - θ₀)) ^ 2 * (m p₀ + n p₀) ^ 2)
    (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    ∃ δ > 0, ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2),
      (ContDiffOn ℝ 2 γ (Set.Ioo (-δ) δ) ∧
        IsUnitSpeedOn γ (Set.Ioo (-δ) δ) ∧
        γ 0 = p₀ ∧
        unitTangent γ 0 = dirVec θ₀_star ∧
        ε * (frenetCurvature γ 0 +
          Real.sin (θ₀_star - θ₀) * (m p₀ - n p₀) / 2) > 0 ∧
        ∀ s ∈ Set.Ioo (-δ) δ,
          geodesicCurvature (CLConnection.ofAngle θ₀ m n) γ s = k s) ∧
      ∀ γ' : ℝ → EuclideanSpace ℝ (Fin 2),
        ContDiffOn ℝ 2 γ' (Set.Ioo (-δ) δ) →
        IsUnitSpeedOn γ' (Set.Ioo (-δ) δ) →
        γ' 0 = p₀ →
        unitTangent γ' 0 = dirVec θ₀_star →
        ε * (frenetCurvature γ' 0 +
          Real.sin (θ₀_star - θ₀) * (m p₀ - n p₀) / 2) > 0 →
        (∀ s ∈ Set.Ioo (-δ) δ,
          geodesicCurvature (CLConnection.ofAngle θ₀ m n) γ' s = k s) →
        Set.EqOn γ' γ (Set.Ioo (-δ) δ) := by
  let z₀ : ℝ × ℝ × ℝ × ℝ := (0, p₀ 0, p₀ 1, θ₀_star)
  have hz₀_disc : 0 < prescDisc θ₀ m n k z₀ := by
    dsimp [prescDisc, z₀]
    rw [vec2_eta]
    linarith
  have hvf_c1 : ContDiffAt ℝ 1 (prescVF θ₀ m n k ε) z₀ :=
    contDiffAt_prescVF hm hn hk ε hz₀_disc
  obtain ⟨δ₁, hδ₁, a₁, r₁, L₁, K₁, hr₁, hpl₁⟩ :=
    IsPicardLindelof.of_contDiffAt_one hvf_c1
  let U : Set (ℝ × ℝ × ℝ × ℝ) := {z | 0 < prescDisc θ₀ m n k z}
  have hU_open : IsOpen U := isOpen_lt continuous_const (contDiff_prescDisc hm hn hk).continuous
  obtain ⟨a₂, ha₂, ha₂U⟩ := Metric.mem_nhds_iff.mp (hU_open.mem_nhds hz₀_disc)
  have hr₁_le_a₁ : r₁ ≤ a₁ := by
    have hm_le := (hpl₁ 0).mul_max_le
    have hnonneg : (0 : ℝ) ≤ (L₁ : ℝ) * max ((0 + δ₁) - 0) (0 - (0 - δ₁)) :=
      mul_nonneg (NNReal.coe_nonneg _) (le_max_of_le_left (by linarith))
    exact NNReal.coe_le_coe.mp (by linarith)
  have ha'_pos : (0 : ℝ) < min (a₁ : ℝ) (a₂ / 2) :=
    lt_min (lt_of_lt_of_le (NNReal.coe_pos.mpr hr₁) (NNReal.coe_le_coe.mpr hr₁_le_a₁))
      (half_pos ha₂)
  let a' : NNReal := ⟨min (a₁ : ℝ) (a₂ / 2), le_of_lt ha'_pos⟩
  have ha'_le : a' ≤ a₁ := NNReal.coe_le_coe.mp (min_le_left _ _)
  let r' : NNReal := ⟨(a' : ℝ) / 2, by positivity⟩
  have hr'_lt : r' < a' := by exact_mod_cast half_lt_self ha'_pos
  obtain ⟨δ, hδ, hpl⟩ := (hpl₁ 0).exists_shrink_radius hδ₁ ha'_le hr'_lt
  obtain ⟨φ, hφ_fix⟩ := ODE.FunSpace.exists_isFixedPt_next hpl
    (Metric.mem_closedBall_self (NNReal.coe_nonneg _))
  let α : ℝ → ℝ × ℝ × ℝ × ℝ := φ.compProj
  have hα0 : α 0 = z₀ := by
    change φ.compProj (⟨0, ⟨by linarith, by linarith⟩⟩ : Set.Icc (0 - δ) (0 + δ)) = z₀
    rw [ODE.FunSpace.compProj_val, ← hφ_fix, ODE.FunSpace.next_apply₀]
  have hα_ball : ∀ t, α t ∈ Metric.closedBall z₀ a' :=
    fun t ↦ φ.compProj_mem_closedBall hpl.mul_max_le
  have hα_U : ∀ t, α t ∈ U := by
    intro t
    apply ha₂U
    exact lt_of_le_of_lt (hα_ball t)
      (lt_of_le_of_lt (min_le_right _ _) (half_lt_self ha₂))
  have hα_deriv : ∀ t ∈ Set.Icc (-δ) δ,
      HasDerivWithinAt α (prescVF θ₀ m n k ε (α t)) (Set.Icc (-δ) δ) t := by
    intro t ht
    have ht' : t ∈ Set.Icc (0 - δ) (0 + δ) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h0' : (0 : ℝ) ∈ Set.Icc (0 - δ) (0 + δ) := ⟨by linarith, by linarith⟩
    have hd := (ODE.hasDerivWithinAt_picard_Icc h0' hpl.continuousOn_uncurry
      φ.continuous_compProj.continuousOn (fun _ _ ↦ hα_ball _) z₀ ht').congr_of_mem (f₁ := α)
      (fun u hu ↦ by
        change φ.compProj u = _
        rw [ODE.FunSpace.compProj_of_mem hu, ← hφ_fix, ODE.FunSpace.next_apply, hφ_fix]) ht'
    convert hd using 2 <;> ring
  have hvf_c1_U : ContDiffOn ℝ 1 (Function.uncurry (fun _ : ℝ ↦ prescVF θ₀ m n k ε))
      (Set.Icc (-δ) δ ×ˢ U) := by
    have hproj : ContDiffOn ℝ 1 (fun p : ℝ × (ℝ × ℝ × ℝ × ℝ) ↦ p.2) (Set.Icc (-δ) δ ×ˢ U) :=
      contDiff_snd.contDiffOn
    have hvfU : ContDiffOn ℝ 1 (prescVF θ₀ m n k ε) U :=
      fun z hz ↦ (contDiffAt_prescVF hm hn hk ε hz).contDiffWithinAt
    exact hvfU.comp hproj (fun _ hp ↦ hp.2)
  have hα_c1 : ContDiffOn ℝ 1 α (Set.Icc (-δ) δ) :=
    ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt hvf_c1_U hα_deriv (fun t _ ↦ hα_U t)
  let I : Set ℝ := Set.Ioo (-δ) δ
  have hI : IsOpen I := isOpen_Ioo
  have h0I : (0 : ℝ) ∈ I := ⟨by linarith, hδ⟩
  have hI_sub : I ⊆ Set.Icc (-δ) δ := Set.Ioo_subset_Icc_self
  have hα_hasDeriv : ∀ s ∈ I, HasDerivAt α (prescVF θ₀ m n k ε (α s)) s :=
    fun s hs ↦ (hα_deriv s (hI_sub hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  have hα_fst : ∀ s ∈ I, (α s).1 = s := by
    intro s hs
    let d₁ : ℝ → ℝ := fun t ↦ (α t).1 - t
    have hd₁ : ∀ t ∈ I, HasDerivAt d₁ 0 t := by
      intro t ht
      have h1 : HasDerivAt (fun u ↦ (α u).1) 1 t :=
        (hα_hasDeriv t ht).fst
      have hd1' : HasDerivAt d₁ (1 - 1) t := h1.sub (hasDerivAt_id t)
      rwa [sub_self] at hd1'
    have heq : d₁ s = d₁ 0 :=
      (convex_Ioo (-δ) δ).is_const_of_fderivWithin_eq_zero
        (fun t ht ↦ (hd₁ t ht).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          rw [(hd₁ t ht).differentiableAt.fderivWithin (hI.uniqueDiffWithinAt ht),
            (hd₁ t ht).hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_zero])
        hs h0I
    have hd10 : d₁ 0 = 0 := by simp [d₁, hα0, z₀]
    linarith [show (α s).1 - s = 0 by linarith]
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ vec2 (α s).2.1 (α s).2.2.1
  let θ : ℝ → ℝ := fun s ↦ (α s).2.2.2
  have hγ_deriv : ∀ s ∈ I, HasDerivAt γ (dirVec (θ s)) s := by
    intro s hs
    have hx : HasDerivAt (fun t ↦ (α t).2.1) (Real.cos (θ s)) s :=
      (hα_hasDeriv s hs).snd.fst
    have hy : HasDerivAt (fun t ↦ (α t).2.2.1) (Real.sin (θ s)) s :=
      (hα_hasDeriv s hs).snd.snd.fst
    have hcomb := (hx.smul_const (vec2 1 0)).add (hy.smul_const (vec2 0 1))
    convert hcomb using 1
    · ext t i
      fin_cases i <;> simp [γ]
    · ext i
      fin_cases i <;> simp
  have hθ_deriv : ∀ s ∈ I, HasDerivAt θ
      ((-Real.sin (θ s - θ₀) * (m (γ s) - n (γ s)) +
        ε * Real.sqrt (prescDisc θ₀ m n k (α s))) / 2) s :=
    fun s hs ↦ (hα_hasDeriv s hs).snd.snd.snd
  have hθ_c1 : ContDiffOn ℝ 1 θ I :=
    (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffOn.comp
      (hα_c1.mono hI_sub) (fun _ _ ↦ Set.mem_univ _)
  have hγ_c2 : ContDiffOn ℝ 2 γ I := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen hI]
    refine ⟨fun s hs ↦ (hγ_deriv s hs).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    have h0 : ContDiffOn ℝ 1 (fun s ↦ (Real.cos (θ s)) • vec2 1 0) I :=
      (Real.contDiff_cos.comp_contDiffOn hθ_c1).smul contDiffOn_const
    have h1 : ContDiffOn ℝ 1 (fun s ↦ (Real.sin (θ s)) • vec2 0 1) I :=
      (Real.contDiff_sin.comp_contDiffOn hθ_c1).smul contDiffOn_const
    refine (h0.add h1).congr fun s hs ↦ ?_
    rw [(hγ_deriv s hs).deriv]
    ext i
    fin_cases i <;> simp
  have hγ_speed : IsUnitSpeedOn γ I := by
    intro s hs
    rw [(hγ_deriv s hs).deriv, norm_dirVec]
  have hγ0 : γ 0 = p₀ := by
    dsimp [γ]
    rw [hα0]
    exact vec2_eta p₀
  have hT0 : unitTangent γ 0 = dirVec θ₀_star := by
    rw [unitTangent_def, (hγ_deriv 0 h0I).deriv]
    congr 1
    dsimp [θ]
    rw [hα0]
  have hκ_eq : ∀ s ∈ I, frenetCurvature γ s =
      (-Real.sin (θ s - θ₀) * (m (γ s) - n (γ s)) +
        ε * Real.sqrt (prescDisc θ₀ m n k (α s))) / 2 := by
    intro s hs
    rw [frenetCurvature_eq_deriv_angle hI (fun t ht ↦ (hγ_deriv t ht).deriv) hs
      (hθ_deriv s hs).differentiableAt, (hθ_deriv s hs).deriv]
  have hbranch0 : ε * (frenetCurvature γ 0 +
      Real.sin (θ₀_star - θ₀) * (m p₀ - n p₀) / 2) > 0 := by
    rw [hκ_eq 0 h0I, hγ0]
    have hθ0 : θ 0 = θ₀_star := by dsimp [θ]; rw [hα0]
    rw [hθ0, hα0]
    have hε_sq : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
    have hsqrt_pos : 0 < Real.sqrt (prescDisc θ₀ m n k z₀) := Real.sqrt_pos.mpr hz₀_disc
    calc
      ε * ((-Real.sin (θ₀_star - θ₀) * (m p₀ - n p₀) +
          ε * Real.sqrt (prescDisc θ₀ m n k z₀)) / 2 +
          Real.sin (θ₀_star - θ₀) * (m p₀ - n p₀) / 2)
        = (ε * ε) * Real.sqrt (prescDisc θ₀ m n k z₀) / 2 := by ring
      _ = Real.sqrt (prescDisc θ₀ m n k z₀) / 2 := by rw [hε_sq, one_mul]
      _ > 0 := half_pos hsqrt_pos
  have hkg_eq : ∀ s ∈ I,
      geodesicCurvature (CLConnection.ofAngle θ₀ m n) γ s = k s := by
    intro s hs
    have hdisc_s : 0 ≤ prescDisc θ₀ m n k (α s) := le_of_lt (hα_U s)
    have hWN : ⟪(CLConnection.ofAngle θ₀ m n).W, unitNormal γ s⟫ = -Real.sin (θ s - θ₀) := by
      rw [CLConnection.ofAngle_W, unitNormal_def, (hγ_deriv s hs).deriv,
        inner_dirVec_rot90_dirVec]
    have hsq : (geodesicCurvature (CLConnection.ofAngle θ₀ m n) γ s) ^ 2 = (k s) ^ 2 := by
      rw [geodesicCurvature_sq, CLConnection.ofAngle_m, CLConnection.ofAngle_n, hWN, hκ_eq s hs]
      have hε_sq : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
      have hrem : (Real.sqrt (prescDisc θ₀ m n k (α s))) ^ 2 = prescDisc θ₀ m n k (α s) :=
        Real.sq_sqrt hdisc_s
      have hdisc_eval : prescDisc θ₀ m n k (α s) =
          2 * (k s) ^ 2 - (Real.sin (θ s - θ₀)) ^ 2 * (m (γ s) + n (γ s)) ^ 2 := by
        dsimp [prescDisc, θ, γ]
        rw [hα_fst s hs]
      calc
        ((-Real.sin (θ s - θ₀) * (m (γ s) - n (γ s)) +
            ε * Real.sqrt (prescDisc θ₀ m n k (α s))) / 2 +
            n (γ s) * -Real.sin (θ s - θ₀)) ^ 2 +
          (m (γ s) * -Real.sin (θ s - θ₀) -
            (-Real.sin (θ s - θ₀) * (m (γ s) - n (γ s)) +
            ε * Real.sqrt (prescDisc θ₀ m n k (α s))) / 2) ^ 2
          = ((Real.sin (θ s - θ₀)) ^ 2 * (m (γ s) + n (γ s)) ^ 2 +
              ε ^ 2 * (Real.sqrt (prescDisc θ₀ m n k (α s))) ^ 2) / 2 := by ring
        _ = ((Real.sin (θ s - θ₀)) ^ 2 * (m (γ s) + n (γ s)) ^ 2 +
              1 * (2 * (k s) ^ 2 - (Real.sin (θ s - θ₀)) ^ 2 * (m (γ s) + n (γ s)) ^ 2)) / 2 := by
            rw [hε_sq, hrem, hdisc_eval]
        _ = (k s) ^ 2 := by ring
    nlinarith [geodesicCurvature_nonneg (CLConnection.ofAngle θ₀ m n) γ s, hk_pos s]
  refine ⟨δ, hδ, γ, ⟨hγ_c2, hγ_speed, hγ0, hT0, hbranch0, hkg_eq⟩, ?_⟩
  intro γ' hγ'2 hγ'_speed hγ'0 hT'0 hbranch'0 hkg'
  obtain ⟨θ', hθ'0, hθ'_deriv, hT'_eq⟩ :=
    exists_angle_of_isUnitSpeedOn hδ hγ'2 hγ'_speed hT'0
  let α' : ℝ → ℝ × ℝ × ℝ × ℝ := fun s ↦ (s, γ' s 0, γ' s 1, θ' s)
  have hα'0 : α' 0 = z₀ := by
    simp [α', z₀, hγ'0, hθ'0]
  have hγ'_cont : ContinuousOn γ' I := (hγ'2.differentiableOn (by norm_num)).continuousOn
  have hθ'_cont : ContinuousOn θ' I :=
    fun s hs ↦ (hθ'_deriv s hs).continuousAt.continuousWithinAt
  have hα'_cont : ContinuousOn α' I :=
    continuousOn_id.prodMk ((contDiff_coord_zero.continuous.comp_continuousOn hγ'_cont).prodMk
      ((contDiff_coord_one.continuous.comp_continuousOn hγ'_cont).prodMk hθ'_cont))
  have hα_cont : ContinuousOn α I := (hα_c1.mono hI_sub).continuousOn
  have hT'_c1 : ContDiffOn ℝ 1 (unitTangent γ') I := hγ'2.deriv_of_isOpen hI (by norm_num)
  have hdT'_c0 : ContDiffOn ℝ 0 (deriv (unitTangent γ')) I :=
    hT'_c1.deriv_of_isOpen hI (by norm_num)
  have hκ'_cont : ContinuousOn (frenetCurvature γ') I :=
    hdT'_c0.continuousOn.inner (rot90CLM.contDiff.comp_contDiffOn hT'_c1).continuousOn
  let branchFn : ℝ → ℝ := fun s ↦
    ε * (frenetCurvature γ' s + Real.sin (θ' s - θ₀) * (m (γ' s) - n (γ' s)) / 2)
  have hbranch_cont : ContinuousOn branchFn I := by
    have hsin : ContinuousOn (fun s ↦ Real.sin (θ' s - θ₀)) I :=
      Real.continuous_sin.comp_continuousOn
        (hθ'_cont.sub (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ θ₀) I))
    have hmn : ContinuousOn (fun s ↦ (m (γ' s) - n (γ' s)) / 2) I :=
      ((hm.continuous.comp_continuousOn hγ'_cont).sub
        (hn.continuous.comp_continuousOn hγ'_cont)).div_const 2
    exact continuousOn_const.mul
      (hκ'_cont.add ((hsin.mul hmn).congr fun s _ ↦ mul_div_assoc _ _ _))
  let S : Set I := {t : I | α' t.1 = α t.1 ∧ 0 < branchFn t.1}
  have h0S : (⟨0, h0I⟩ : I) ∈ S := by
    refine ⟨hα'0.trans hα0.symm, ?_⟩
    dsimp [branchFn]
    rw [hθ'0, hγ'0]
    exact hbranch'0
  have hS_closed : IsClosed S := by
    rw [isClosed_iff_clusterPt]
    intro t₀ ht₀
    have ht₀_eq : α' t₀.1 = α t₀.1 := by
      have hcl_eq : IsClosed {t : I | α' t.1 = α t.1} :=
        isClosed_eq hα'_cont.domRestrict hα_cont.domRestrict
      exact hcl_eq.mem_of_nhdsWithin_neBot
        (ht₀.mono (Filter.principal_mono.mpr fun t ht ↦ ht.1))
    have ht₀_ge : 0 ≤ branchFn t₀.1 := by
      have hcl_ge : IsClosed {t : I | 0 ≤ branchFn t.1} :=
        isClosed_le continuous_const hbranch_cont.domRestrict
      exact hcl_ge.mem_of_nhdsWithin_neBot
        (ht₀.mono (Filter.principal_mono.mpr fun t ht ↦ le_of_lt ht.2))
    have hdisc_pos : 0 < prescDisc θ₀ m n k (α' t₀.1) := by
      rw [ht₀_eq]
      exact hα_U t₀.1
    have hWN' : ⟪(CLConnection.ofAngle θ₀ m n).W, unitNormal γ' t₀.1⟫ =
        -Real.sin (θ' t₀.1 - θ₀) := by
      rw [CLConnection.ofAngle_W, unitNormal_def, ← unitTangent_def,
        hT'_eq t₀.1 t₀.2, inner_dirVec_rot90_dirVec]
    have hdisc_eq' : 2 * (k t₀.1) ^ 2 -
        ⟪(CLConnection.ofAngle θ₀ m n).W, unitNormal γ' t₀.1⟫ ^ 2 *
          ((CLConnection.ofAngle θ₀ m n).m (γ' t₀.1) +
            (CLConnection.ofAngle θ₀ m n).n (γ' t₀.1)) ^ 2 =
        prescDisc θ₀ m n k (α' t₀.1) := by
      rw [hWN', CLConnection.ofAngle_m, CLConnection.ofAngle_n]
      dsimp [prescDisc, α']
      rw [vec2_eta]
      ring
    have hκ'_root := frenetCurvature_eq_of_geodesicCurvature
      (CLConnection.ofAngle θ₀ m n) γ' k t₀.1 (hkg' t₀.1 t₀.2)
    rw [hdisc_eq', CLConnection.ofAngle_m, CLConnection.ofAngle_n, hWN'] at hκ'_root
    have hbranch_ne : branchFn t₀.1 ≠ 0 := by
      dsimp [branchFn]
      have hε_ne : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
      have hsqrt_ne : Real.sqrt (prescDisc θ₀ m n k (α' t₀.1)) ≠ 0 :=
        ne_of_gt (Real.sqrt_pos.mpr hdisc_pos)
      rcases hκ'_root with hplus | hminus
      · rw [hplus]
        have hsimpl : ε * ((-Real.sin (θ' t₀.1 - θ₀) * (m (γ' t₀.1) - n (γ' t₀.1)) +
            Real.sqrt (prescDisc θ₀ m n k (α' t₀.1))) / 2 +
            Real.sin (θ' t₀.1 - θ₀) * (m (γ' t₀.1) - n (γ' t₀.1)) / 2) =
            ε * Real.sqrt (prescDisc θ₀ m n k (α' t₀.1)) / 2 := by ring
        rw [hsimpl]
        positivity
      · rw [hminus]
        have hsimpl : ε * ((-Real.sin (θ' t₀.1 - θ₀) * (m (γ' t₀.1) - n (γ' t₀.1)) -
            Real.sqrt (prescDisc θ₀ m n k (α' t₀.1))) / 2 +
            Real.sin (θ' t₀.1 - θ₀) * (m (γ' t₀.1) - n (γ' t₀.1)) / 2) =
            -(ε * Real.sqrt (prescDisc θ₀ m n k (α' t₀.1)) / 2) := by ring
        rw [hsimpl]
        exact neg_ne_zero.mpr (by positivity)
    exact ⟨ht₀_eq, lt_of_le_of_ne ht₀_ge hbranch_ne.symm⟩
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro t₀ ht₀
    have ht₀_U : α' t₀.1 ∈ U := by rw [ht₀.1]; exact hα_U t₀.1
    obtain ⟨K_loc, V_loc, hV_nhds, hlip_loc⟩ :=
      (contDiffAt_prescVF hm hn hk ε ht₀_U).exists_lipschitzOnWith
    obtain ⟨η₁, hη₁, hη₁_sub⟩ := Metric.mem_nhds_iff.mp hV_nhds
    have h_ev_I : ∀ᶠ t in nhds t₀.1, t ∈ I := hI.mem_nhds t₀.2
    have h_ev_ball' : ∀ᶠ t in nhds t₀.1, α' t ∈ Metric.ball (α' t₀.1) η₁ :=
      (hα'_cont.continuousAt (hI.mem_nhds t₀.2)).preimage_mem_nhds (Metric.ball_mem_nhds _ hη₁)
    have h_ev_ball : ∀ᶠ t in nhds t₀.1, α t ∈ Metric.ball (α' t₀.1) η₁ := by
      have hcont0 : ContinuousAt α t₀.1 := hα_cont.continuousAt (hI.mem_nhds t₀.2)
      have hmem0 : Metric.ball (α' t₀.1) η₁ ∈ nhds (α t₀.1) := by
        rw [← ht₀.1]
        exact Metric.ball_mem_nhds _ hη₁
      exact hcont0.preimage_mem_nhds hmem0
    have h_ev_branch : ∀ᶠ t in nhds t₀.1, 0 < branchFn t :=
      (hbranch_cont.continuousAt (hI.mem_nhds t₀.2)).preimage_mem_nhds (Ioi_mem_nhds ht₀.2)
    have h_ev_all := h_ev_I.and (h_ev_ball'.and (h_ev_ball.and h_ev_branch))
    obtain ⟨η, hη, hη_prop⟩ := Metric.mem_nhds_iff.mp h_ev_all
    rw [Metric.nhds_basis_ball.mem_iff]
    refine ⟨η, hη, fun t ht_ball ↦ ?_⟩
    have ht_prop : ∀ u ∈ Set.Ioo (t₀.1 - η) (t₀.1 + η),
        u ∈ I ∧ α' u ∈ Metric.ball (α' t₀.1) η₁ ∧
        α u ∈ Metric.ball (α' t₀.1) η₁ ∧ 0 < branchFn u := by
      intro u hu
      apply hη_prop
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hu.1, hu.2]
    have ht_mem_J : t.1 ∈ Set.Ioo (t₀.1 - η) (t₀.1 + η) := by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt] at ht_ball
      constructor <;> linarith [ht_ball.1, ht_ball.2]
    have ht₀_mem_J : t₀.1 ∈ Set.Ioo (t₀.1 - η) (t₀.1 + η) := ⟨by linarith, by linarith⟩
    have hα'_hasDeriv : ∀ u ∈ Set.Ioo (t₀.1 - η) (t₀.1 + η),
        HasDerivAt α' (prescVF θ₀ m n k ε (α' u)) u := by
      intro u hu
      obtain ⟨huI, _, _, hubranch⟩ := ht_prop u hu
      have hWN' : ⟪(CLConnection.ofAngle θ₀ m n).W, unitNormal γ' u⟫ =
          -Real.sin (θ' u - θ₀) := by
        rw [CLConnection.ofAngle_W, unitNormal_def, ← unitTangent_def,
          hT'_eq u huI, inner_dirVec_rot90_dirVec]
      have hdisc_eq' : 2 * (k u) ^ 2 -
          ⟪(CLConnection.ofAngle θ₀ m n).W, unitNormal γ' u⟫ ^ 2 *
            ((CLConnection.ofAngle θ₀ m n).m (γ' u) +
              (CLConnection.ofAngle θ₀ m n).n (γ' u)) ^ 2 =
          prescDisc θ₀ m n k (α' u) := by
        rw [hWN', CLConnection.ofAngle_m, CLConnection.ofAngle_n]
        dsimp [prescDisc, α']
        rw [vec2_eta]
        ring
      have hκ'_root := frenetCurvature_eq_of_geodesicCurvature
        (CLConnection.ofAngle θ₀ m n) γ' k u (hkg' u huI)
      rw [hdisc_eq', CLConnection.ofAngle_m, CLConnection.ofAngle_n, hWN'] at hκ'_root
      have hκ'_branch : frenetCurvature γ' u =
          (-Real.sin (θ' u - θ₀) * (m (γ' u) - n (γ' u)) +
            ε * Real.sqrt (prescDisc θ₀ m n k (α' u))) / 2 := by
        rcases hε with rfl | rfl
        · rcases hκ'_root with hplus | hminus
          · simpa using hplus
          · exfalso
            dsimp [branchFn] at hubranch
            rw [hminus] at hubranch
            have hneg : 1 * ((-Real.sin (θ' u - θ₀) * (m (γ' u) - n (γ' u)) -
                Real.sqrt (prescDisc θ₀ m n k (α' u))) / 2 +
                Real.sin (θ' u - θ₀) * (m (γ' u) - n (γ' u)) / 2) ≤ 0 := by
              have hsq_nonneg : 0 ≤ Real.sqrt (prescDisc θ₀ m n k (α' u)) := Real.sqrt_nonneg _
              linarith
            linarith
        · rcases hκ'_root with hplus | hminus
          · exfalso
            dsimp [branchFn] at hubranch
            rw [hplus] at hubranch
            have hneg : -1 * ((-Real.sin (θ' u - θ₀) * (m (γ' u) - n (γ' u)) +
                Real.sqrt (prescDisc θ₀ m n k (α' u))) / 2 +
                Real.sin (θ' u - θ₀) * (m (γ' u) - n (γ' u)) / 2) ≤ 0 := by
              have hsq_nonneg : 0 ≤ Real.sqrt (prescDisc θ₀ m n k (α' u)) := Real.sqrt_nonneg _
              linarith
            linarith
          · simpa [sub_eq_add_neg, neg_mul] using hminus
      have h1 : HasDerivAt (fun w : ℝ ↦ w) 1 u := hasDerivAt_id u
      have hdγ' : HasDerivAt γ' (dirVec (θ' u)) u := by
        have h := ((hγ'2.differentiableOn (by norm_num) u huI).differentiableAt
          (hI.mem_nhds huI)).hasDerivAt
        rwa [← unitTangent_def, hT'_eq u huI] at h
      have hcoord : ∀ i : Fin 2, HasDerivAt (fun w ↦ γ' w i) (dirVec (θ' u) i) u := by
        intro i
        let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
          (ContinuousLinearMap.proj i).comp
            (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap
        exact L.hasFDerivAt.comp_hasDerivAt u hdγ'
      have h2 : HasDerivAt (fun w ↦ γ' w 0) (Real.cos (θ' u)) u := by
        simpa [dirVec_apply_zero] using hcoord 0
      have h3 : HasDerivAt (fun w ↦ γ' w 1) (Real.sin (θ' u)) u := by
        simpa [dirVec_apply_one] using hcoord 1
      have h4 : HasDerivAt θ'
          ((-Real.sin (θ' u - θ₀) * (m (γ' u) - n (γ' u)) +
            ε * Real.sqrt (prescDisc θ₀ m n k (α' u))) / 2) u := by
        rw [← hκ'_branch]
        exact hθ'_deriv u huI
      have hprod : HasDerivAt α'
          (1, Real.cos (θ' u), Real.sin (θ' u),
            (-Real.sin (θ' u - θ₀) * (m (γ' u) - n (γ' u)) +
              ε * Real.sqrt (prescDisc θ₀ m n k (α' u))) / 2) u :=
        h1.prodMk (h2.prodMk (h3.prodMk h4))
      have hvf_eq : (1, Real.cos (θ' u), Real.sin (θ' u),
          (-Real.sin (θ' u - θ₀) * (m (γ' u) - n (γ' u)) +
            ε * Real.sqrt (prescDisc θ₀ m n k (α' u))) / 2) =
          prescVF θ₀ m n k ε (α' u) := by
        dsimp [prescVF, α']
        rw [vec2_eta]
      rwa [hvf_eq] at hprod
    have hα_eq_α' : Set.EqOn α' α (Set.Ioo (t₀.1 - η) (t₀.1 + η)) :=
      ODE_solution_unique_of_mem_Ioo
        (fun _ _ ↦ hlip_loc) ht₀_mem_J
        (fun u hu ↦ ⟨hα'_hasDeriv u hu, hη₁_sub (ht_prop u hu).2.1⟩)
        (fun u hu ↦ ⟨hα_hasDeriv u (ht_prop u hu).1, hη₁_sub (ht_prop u hu).2.2.1⟩)
        ht₀.1
    exact ⟨hα_eq_α' ht_mem_J, (ht_prop t.1 ht_mem_J).2.2.2⟩
  have hconn_I : ConnectedSpace I :=
    Subtype.connectedSpace (isConnected_Ioo (by linarith))
  have hclopen : IsClopen S := ⟨hS_closed, hS_open⟩
  have hS_univ : S = Set.univ := hclopen.eq_univ ⟨⟨0, h0I⟩, h0S⟩
  intro s hs
  have hmem : (⟨s, hs⟩ : I) ∈ S := by rw [hS_univ]; trivial
  have heq_s : α' s = α s := hmem.1
  have h0_eq : γ' s 0 = (α s).2.1 := congrArg (fun w ↦ w.2.1) heq_s
  have h1_eq : γ' s 1 = (α s).2.2.1 := congrArg (fun w ↦ w.2.2.1) heq_s
  rw [← vec2_eta (γ' s), h0_eq, h1_eq]

/-! ### Corollary 4.5: Constant Geodesic Curvature -/

/-- **Corollary 4.5 (1)**: When a curve has constant geodesic curvature
$\kappa_g(s) = c$, its Frenet curvature satisfies
$\kappa(s) = \frac{\langle\mathbf{W}, N\rangle(m - n) \pm
\sqrt{2c^2 - \langle\mathbf{W}, N\rangle^2(m + n)^2}}{2}$. -/
theorem frenetCurvature_eq_of_const_geodesicCurvature
    (conn : CLConnection) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (c : ℝ) (s : ℝ)
    (hc : geodesicCurvature conn γ s = c) :
    frenetCurvature γ s =
      (⟪conn.W, unitNormal γ s⟫ * (conn.m (γ s) - conn.n (γ s)) +
        Real.sqrt (2 * c ^ 2 -
          ⟪conn.W, unitNormal γ s⟫ ^ 2 * (conn.m (γ s) + conn.n (γ s)) ^ 2)) / 2 ∨
    frenetCurvature γ s =
      (⟪conn.W, unitNormal γ s⟫ * (conn.m (γ s) - conn.n (γ s)) -
        Real.sqrt (2 * c ^ 2 -
          ⟪conn.W, unitNormal γ s⟫ ^ 2 * (conn.m (γ s) + conn.n (γ s)) ^ 2)) / 2 :=
  frenetCurvature_eq_of_geodesicCurvature conn γ (fun _ ↦ c) s hc

/-- **Corollary 4.5 (2)**: When `∇` coincides with the Levi-Civita
connection ($m = n = 0$), Definition 1.2(2) gives $\kappa_g = \sqrt{2}|\kappa|$, so for $c > 0$,
$\kappa_g(s) = c \iff \kappa(s) = \pm c / \sqrt{2}$. -/
theorem geodesicCurvature_eq_const_iff_of_leviCivita
    (conn : CLConnection) (hm : conn.m = 0) (hn : conn.n = 0)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) {c : ℝ} (hc_pos : 0 < c) (s : ℝ) :
    geodesicCurvature conn γ s = c ↔
      frenetCurvature γ s = c / Real.sqrt 2 ∨
        frenetCurvature γ s = -(c / Real.sqrt 2) := by
  have hkg : geodesicCurvature conn γ s = Real.sqrt (2 * (frenetCurvature γ s) ^ 2) := by
    rw [geodesicCurvature_def, hm, hn]
    simp only [Pi.zero_apply, zero_mul, add_zero, zero_sub, even_two, Even.neg_pow]
    ring_nf
  rw [hkg]
  have hsqrt2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  constructor
  · intro h
    have hsq : 2 * (frenetCurvature γ s) ^ 2 = c ^ 2 := by
      have h1 := congrArg (fun x : ℝ ↦ x ^ 2) h
      rwa [Real.sq_sqrt (by positivity)] at h1
    have hsq2 : (frenetCurvature γ s) ^ 2 = (c / Real.sqrt 2) ^ 2 := by
      rw [div_pow, hsqrt2_sq]
      linarith
    exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq2
  · intro h
    have hsq : 2 * (frenetCurvature γ s) ^ 2 = c ^ 2 := by
      rcases h with h1 | h1
      · rw [h1, div_pow, hsqrt2_sq]; ring
      · rw [h1, neg_sq, div_pow, hsqrt2_sq]; ring
    rw [hsq, Real.sqrt_sq (le_of_lt hc_pos)]

/-! ### Example 4.6: Curves with Constant Geodesic Curvature $\kappa_g = 1$ -/

/-- **Example 4.6 (i)**: For $\mathbf{W} = (1, 0)$ and $m = n = \frac{1}{2}$, the condition
$\kappa_g(s) = 1$ along a curve with unit tangent $T(t) = (\cos\theta(t), \sin\theta(t))$ is
equivalent to $\theta'(s) = \pm \frac{\sqrt{2 - \sin^2\theta(s)}}{2}$, or in separated form
$\frac{\theta'(s)}{\sqrt{1 - \frac{1}{2}\sin^2\theta(s)}} = \pm \frac{1}{\sqrt{2}}$. -/
theorem example46_i_angle_ode
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (θ : ℝ → ℝ) {I : Set ℝ}
    (hI : IsOpen I) (hT : ∀ t ∈ I, unitTangent γ t = dirVec (θ t))
    {s : ℝ} (hs : s ∈ I) (hθ : DifferentiableAt ℝ θ s) :
    let conn := CLConnection.ofAngle 0 (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 2)
    (geodesicCurvature conn γ s = 1 ↔
      deriv θ s = Real.sqrt (2 - Real.sin (θ s) ^ 2) / 2 ∨
        deriv θ s = -Real.sqrt (2 - Real.sin (θ s) ^ 2) / 2) ∧
    (geodesicCurvature conn γ s = 1 →
      deriv θ s / Real.sqrt (1 - (1 / 2) * Real.sin (θ s) ^ 2) = 1 / Real.sqrt 2 ∨
        deriv θ s / Real.sqrt (1 - (1 / 2) * Real.sin (θ s) ^ 2) = -1 / Real.sqrt 2) := by
  dsimp only
  set conn := CLConnection.ofAngle 0 (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 2)
  have hκ : frenetCurvature γ s = deriv θ s :=
    frenetCurvature_eq_deriv_angle hI hT hs hθ
  have hWN : ⟪conn.W, unitNormal γ s⟫ = -Real.sin (θ s) := by
    rw [CLConnection.ofAngle_W, unitNormal_def, ← unitTangent_def, hT s hs,
      inner_dirVec_rot90_dirVec, sub_zero]
  have hsin_le : Real.sin (θ s) ^ 2 ≤ 1 := Real.sin_sq_le_one (θ s)
  have hdisc1 : 0 ≤ 2 - Real.sin (θ s) ^ 2 := by linarith
  have hdisc2 : 0 < 1 - (1 / 2) * Real.sin (θ s) ^ 2 := by linarith
  have hiff : geodesicCurvature conn γ s = 1 ↔
      deriv θ s = Real.sqrt (2 - Real.sin (θ s) ^ 2) / 2 ∨
        deriv θ s = -Real.sqrt (2 - Real.sin (θ s) ^ 2) / 2 := by
    rw [geodesicCurvature_def, CLConnection.ofAngle_m, CLConnection.ofAngle_n, hκ, hWN]
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) zero_le_one, one_pow]
    have hsq_eq : (2 * deriv θ s) ^ 2 = (Real.sqrt (2 - Real.sin (θ s) ^ 2)) ^ 2 ↔
        (deriv θ s + (1 / 2) * -Real.sin (θ s)) ^ 2 +
          ((1 / 2) * -Real.sin (θ s) - deriv θ s) ^ 2 = 1 := by
      rw [Real.sq_sqrt hdisc1]
      constructor <;> intro h <;> linarith
    rw [← hsq_eq, sq_eq_sq_iff_eq_or_eq_neg]
    constructor
    · rintro (h | h)
      · left; linarith
      · right; linarith
    · rintro (h | h)
      · left; linarith
      · right; linarith
  refine ⟨hiff, fun hkg1 ↦ ?_⟩
  have hsqrt_rel : Real.sqrt (2 - Real.sin (θ s) ^ 2) =
      Real.sqrt 2 * Real.sqrt (1 - (1 / 2) * Real.sin (θ s) ^ 2) := by
    rw [← Real.sqrt_mul (by norm_num)]
    congr 1
    ring
  have hdenom_ne : Real.sqrt (1 - (1 / 2) * Real.sin (θ s) ^ 2) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hdisc2)
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := by positivity
  have hsqrt2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hdiv2 : Real.sqrt 2 / 2 = 1 / Real.sqrt 2 := by
    rw [div_eq_div_iff (by norm_num) hsqrt2_ne, one_mul, ← sq, hsqrt2_sq]
  have hcalc : (Real.sqrt 2 * Real.sqrt (1 - (1 / 2) * Real.sin (θ s) ^ 2)) / 2 /
      Real.sqrt (1 - (1 / 2) * Real.sin (θ s) ^ 2) = 1 / Real.sqrt 2 := by
    rw [div_right_comm, mul_div_cancel_right₀ _ hdenom_ne, hdiv2]
  rcases hiff.mp hkg1 with hplus | hminus
  · left
    rw [hplus, hsqrt_rel, hcalc]
  · right
    rw [hminus, hsqrt_rel, neg_div, neg_div, hcalc, neg_div]

/-- Auxiliary function $v(u) = \sqrt{2} + \tan\left(\frac{\sqrt{2}}{4} u\right)$ of
Example 4.6(ii) (`\eqref{kg=1}`). -/
def v (u : ℝ) : ℝ :=
  Real.sqrt 2 + Real.tan (Real.sqrt 2 / 4 * u)

/-- Explicit curve $\gamma(s)$ of Example 4.6(ii) (`\eqref{kg=1}`). With the tangent substitution
$v = \sqrt{2} + \tan(\frac{\sqrt{2}}{4}u)$, its geodesic curvature with respect to
$\mathbf{W} = (1, 0)$, $m = 1$, $n = -1$ is $(3 + v(s)^2) / (1 + v(s)^2) = 1 + 2 / (1 + v(s)^2)$
(taking the value $5/3$ at $s = 0$). -/
def example46Curve (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  vec2
    (∫ u in (0 : ℝ)..s, (1 - v u ^ 2) / (1 + v u ^ 2))
    (∫ u in (0 : ℝ)..s, 2 * v u / (1 + v u ^ 2))

/-- **Example 4.6 (ii)** (`\eqref{kg=1}`): On $(-\sqrt{2}\pi, \sqrt{2}\pi)$, `example46Curve` is
$C^2$, unit-speed, and has exact geodesic curvature $(3 + v(s)^2) / (1 + v(s)^2)$ (in particular
$5/3 \ne 1$ at $s = 0$). -/
theorem example46_ii_curve_geodesicCurvature :
    let I := Set.Ioo (-Real.sqrt 2 * Real.pi) (Real.sqrt 2 * Real.pi)
    let conn := CLConnection.ofAngle 0 (fun _ ↦ 1) (fun _ ↦ -1)
    ContDiffOn ℝ 2 example46Curve I ∧
      IsUnitSpeedOn example46Curve I ∧
      (∀ s ∈ I, geodesicCurvature conn example46Curve s = (3 + v s ^ 2) / (1 + v s ^ 2)) ∧
      geodesicCurvature conn example46Curve 0 = 5 / 3 := by
  dsimp only
  let I := Set.Ioo (-Real.sqrt 2 * Real.pi) (Real.sqrt 2 * Real.pi)
  let conn := CLConnection.ofAngle 0 (fun _ ↦ 1) (fun _ ↦ -1)
  have hI : IsOpen I := isOpen_Ioo
  have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h0I : (0 : ℝ) ∈ I := ⟨by nlinarith [Real.pi_pos], by positivity⟩
  have hcos_pos : ∀ u ∈ I, 0 < Real.cos (Real.sqrt 2 / 4 * u) := by
    intro u hu
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · have h1 : -Real.sqrt 2 * Real.pi < u := hu.1
      nlinarith [Real.pi_pos]
    · have h2 : u < Real.sqrt 2 * Real.pi := hu.2
      nlinarith [Real.pi_pos]
  have hv_c1 : ContDiffOn ℝ 1 v I := by
    intro u hu
    have hlin : ContDiffAt ℝ 1 (fun t : ℝ ↦ Real.sqrt 2 / 4 * t) u :=
      (contDiff_const.mul contDiff_id).contDiffAt
    have htan : ContDiffAt ℝ 1 (fun t : ℝ ↦ Real.tan (Real.sqrt 2 / 4 * t)) u := by
      have hrew : (fun t : ℝ ↦ Real.tan (Real.sqrt 2 / 4 * t)) =
          fun t ↦ Real.sin (Real.sqrt 2 / 4 * t) / Real.cos (Real.sqrt 2 / 4 * t) := by
        ext t; exact Real.tan_eq_sin_div_cos _
      rw [hrew]
      exact (Real.contDiff_sin.contDiffAt.comp u hlin).div
        (Real.contDiff_cos.contDiffAt.comp u hlin) (ne_of_gt (hcos_pos u hu))
    exact (contDiffAt_const.add htan).contDiffWithinAt
  have hv_deriv : ∀ u ∈ I,
      HasDerivAt v ((Real.sqrt 2 / 4) * (1 + Real.tan (Real.sqrt 2 / 4 * u) ^ 2)) u := by
    intro u hu
    have hlin : HasDerivAt (fun t : ℝ ↦ Real.sqrt 2 / 4 * t) (Real.sqrt 2 / 4) u := by
      simpa using (hasDerivAt_id u).const_mul (Real.sqrt 2 / 4)
    have hcos_ne : Real.cos (Real.sqrt 2 / 4 * u) ≠ 0 := ne_of_gt (hcos_pos u hu)
    have htan_deriv : HasDerivAt (fun t : ℝ ↦ Real.tan (Real.sqrt 2 / 4 * t))
        ((Real.sqrt 2 / 4) * (1 + Real.tan (Real.sqrt 2 / 4 * u) ^ 2)) u := by
      have hdiv := ((Real.hasDerivAt_sin (Real.sqrt 2 / 4 * u)).comp u hlin).div
        ((Real.hasDerivAt_cos (Real.sqrt 2 / 4 * u)).comp u hlin) hcos_ne
      convert hdiv using 1
      · ext t
        exact Real.tan_eq_sin_div_cos _
      · dsimp only [Function.comp_apply]
        rw [Real.tan_eq_sin_div_cos, div_pow, one_add_div (pow_ne_zero 2 hcos_ne)]
        field_simp [hcos_ne]
        congr 1
        ring
    exact htan_deriv.const_add (Real.sqrt 2)
  let f₁ : ℝ → ℝ := fun u ↦ (1 - v u ^ 2) / (1 + v u ^ 2)
  let f₂ : ℝ → ℝ := fun u ↦ 2 * v u / (1 + v u ^ 2)
  have hdenom_ne : ∀ u : ℝ, 1 + v u ^ 2 ≠ 0 := fun u ↦ by positivity
  have hf₁_c1 : ContDiffOn ℝ 1 f₁ I :=
    (contDiffOn_const.sub (hv_c1.pow 2)).div
      (contDiffOn_const.add (hv_c1.pow 2)) (fun u _ ↦ hdenom_ne u)
  have hf₂_c1 : ContDiffOn ℝ 1 f₂ I :=
    (contDiffOn_const.mul hv_c1).div
      (contDiffOn_const.add (hv_c1.pow 2)) (fun u _ ↦ hdenom_ne u)
  have hf₁_cont : ContinuousOn f₁ I := hf₁_c1.continuousOn
  have hf₂_cont : ContinuousOn f₂ I := hf₂_c1.continuousOn
  have hγ_deriv : ∀ s ∈ I, HasDerivAt example46Curve (vec2 (f₁ s) (f₂ s)) s := by
    intro s hs
    have huIcc : Set.uIcc (0 : ℝ) s ⊆ I :=
      (isPreconnected_Ioo.ordConnected).uIcc_subset h0I hs
    have hd1 : HasDerivAt (fun t ↦ ∫ u in (0 : ℝ)..t, f₁ u) (f₁ s) s :=
      intervalIntegral.integral_hasDerivAt_right
        ((hf₁_cont.mono huIcc).intervalIntegrable)
        (hf₁_cont.stronglyMeasurableAtFilter hI s hs)
        (hf₁_cont.continuousAt (hI.mem_nhds hs))
    have hd2 : HasDerivAt (fun t ↦ ∫ u in (0 : ℝ)..t, f₂ u) (f₂ s) s :=
      intervalIntegral.integral_hasDerivAt_right
        ((hf₂_cont.mono huIcc).intervalIntegrable)
        (hf₂_cont.stronglyMeasurableAtFilter hI s hs)
        (hf₂_cont.continuousAt (hI.mem_nhds hs))
    have hcomb := (hd1.smul_const (vec2 1 0)).add (hd2.smul_const (vec2 0 1))
    convert hcomb using 1
    · ext t i; fin_cases i <;> simp [example46Curve, f₁, f₂]
    · ext i; fin_cases i <;> simp
  have hγ_c2 : ContDiffOn ℝ 2 example46Curve I := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen hI]
    refine ⟨fun s hs ↦ (hγ_deriv s hs).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    have h0 : ContDiffOn ℝ 1 (fun a ↦ (f₁ a) • vec2 1 0) I := hf₁_c1.smul contDiffOn_const
    have h1 : ContDiffOn ℝ 1 (fun a ↦ (f₂ a) • vec2 0 1) I := hf₂_c1.smul contDiffOn_const
    refine (h0.add h1).congr fun s hs ↦ ?_
    rw [(hγ_deriv s hs).deriv]; ext i; fin_cases i <;> simp
  have hspeed : IsUnitSpeedOn example46Curve I := by
    intro s hs
    rw [(hγ_deriv s hs).deriv, norm_eq_one_iff_coord]
    simp only [vec2_apply_zero, vec2_apply_one, f₁, f₂]
    have hd := hdenom_ne s; field_simp [hd]; ring
  have hkg_all : ∀ s ∈ I,
      geodesicCurvature conn example46Curve s = (3 + v s ^ 2) / (1 + v s ^ 2) := by
    intro s hs
    have hvs := hv_deriv s hs
    have hden_d : HasDerivAt (fun u ↦ 1 + v u ^ 2)
        (0 + 2 * v s * ((Real.sqrt 2 / 4) * (1 + Real.tan (Real.sqrt 2 / 4 * s) ^ 2))) s := by
      convert (hasDerivAt_const s (1 : ℝ)).add (hvs.pow 2) using 1; norm_num
    have hf₁_deriv : HasDerivAt f₁
        ((-4 * v s / (1 + v s ^ 2) ^ 2) *
          ((Real.sqrt 2 / 4) * (1 + Real.tan (Real.sqrt 2 / 4 * s) ^ 2))) s := by
      have hnum : HasDerivAt (fun u ↦ 1 - v u ^ 2)
          (0 - 2 * v s * ((Real.sqrt 2 / 4) * (1 + Real.tan (Real.sqrt 2 / 4 * s) ^ 2))) s := by
        convert (hasDerivAt_const s (1 : ℝ)).sub (hvs.pow 2) using 1; norm_num
      convert hnum.div hden_d (hdenom_ne s) using 1
      have hd := hdenom_ne s; field_simp [hd]; ring
    have hf₂_deriv : HasDerivAt f₂
        ((2 * (1 - v s ^ 2) / (1 + v s ^ 2) ^ 2) *
          ((Real.sqrt 2 / 4) * (1 + Real.tan (Real.sqrt 2 / 4 * s) ^ 2))) s := by
      convert (hvs.const_mul 2).div hden_d (hdenom_ne s) using 1
      have hd := hdenom_ne s; field_simp [hd]; ring
    have hdT : deriv (unitTangent example46Curve) s =
        vec2
          ((-4 * v s / (1 + v s ^ 2) ^ 2) *
            ((Real.sqrt 2 / 4) * (1 + Real.tan (Real.sqrt 2 / 4 * s) ^ 2)))
          ((2 * (1 - v s ^ 2) / (1 + v s ^ 2) ^ 2) *
            ((Real.sqrt 2 / 4) * (1 + Real.tan (Real.sqrt 2 / 4 * s) ^ 2))) := by
      have hev : unitTangent example46Curve =ᶠ[nhds s] fun t ↦ vec2 (f₁ t) (f₂ t) :=
        Filter.eventuallyEq_of_mem (hI.mem_nhds hs) (fun t ht ↦ (hγ_deriv t ht).deriv)
      rw [hev.deriv_eq]
      have hcomb := (hf₁_deriv.smul_const (vec2 1 0)).add (hf₂_deriv.smul_const (vec2 0 1))
      have hfun : ((fun y ↦ f₁ y • vec2 1 0) + fun y ↦ f₂ y • vec2 0 1) =
          fun t ↦ vec2 (f₁ t) (f₂ t) := by
        ext t i
        fin_cases i <;> simp
      rw [hfun] at hcomb
      rw [hcomb.deriv]
      ext i
      fin_cases i <;> simp
    have hN : unitNormal example46Curve s = vec2 (-f₂ s) (f₁ s) := by
      rw [unitNormal_def, (hγ_deriv s hs).deriv, rot90_vec2]
    have hκ : frenetCurvature example46Curve s =
        Real.sqrt 2 / 2 - f₂ s + Real.sqrt 2 / (1 + v s ^ 2) := by
      rw [frenetCurvature_def, hdT, hN, inner_vec2]
      dsimp [f₁, f₂]
      have hd := hdenom_ne s
      have htan_eq : Real.tan (Real.sqrt 2 / 4 * s) = v s - Real.sqrt 2 := by
        dsimp [v]; ring
      rw [htan_eq]
      field_simp [hd]
      ring_nf
      rw [show (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 by
        rw [pow_succ, Real.sq_sqrt (by norm_num)]]
      rw [show (Real.sqrt 2) ^ 2 = 2 from Real.sq_sqrt (by norm_num)]
      ring
    have hWN : ⟪conn.W, unitNormal example46Curve s⟫ = -f₂ s := by
      rw [CLConnection.ofAngle_W, hN, inner_eq_coord]
      simp only [dirVec_apply_zero, dirVec_apply_one, vec2_apply_zero, vec2_apply_one,
        Real.cos_zero, Real.sin_zero]
      ring
    rw [geodesicCurvature_def, CLConnection.ofAngle_m, CLConnection.ofAngle_n, hκ, hWN]
    have hsum_sq :
        (Real.sqrt 2 / 2 - f₂ s + Real.sqrt 2 / (1 + v s ^ 2) + -1 * -f₂ s) ^ 2 +
        (1 * -f₂ s - (Real.sqrt 2 / 2 - f₂ s + Real.sqrt 2 / (1 + v s ^ 2))) ^ 2 =
        ((3 + v s ^ 2) / (1 + v s ^ 2)) ^ 2 := by
      have hd := hdenom_ne s
      field_simp [hd]
      ring_nf
      rw [show (Real.sqrt 2) ^ 2 = 2 from Real.sq_sqrt (by norm_num)]
      ring
    rw [hsum_sq, Real.sqrt_sq (by positivity)]
  refine ⟨hγ_c2, hspeed, hkg_all, ?_⟩
  rw [hkg_all 0 h0I]
  have hv0 : v 0 = Real.sqrt 2 := by simp [v]
  rw [hv0, show (Real.sqrt 2) ^ 2 = 2 from Real.sq_sqrt (by norm_num)]
  norm_num

/-- Hyperbolic tangent parameter $v_{\tanh}(u) = \sqrt{2} - \tanh\left(\frac{\sqrt{2}}{4} u\right)$
solving the separated ODE $2v' = \frac{\sqrt{2}}{2}((v - \sqrt{2})^2 - 1)$ for Example 4.6(ii). -/
def vTanh (u : ℝ) : ℝ :=
  Real.sqrt 2 - Real.tanh (Real.sqrt 2 / 4 * u)

/-- Repaired global unit-speed curve of Example 4.6(ii) having constant geodesic curvature
$\kappa_g(s) = 1$ on all of $\mathbb{R}$ with respect to $\mathbf{W} = (1, 0)$, $m = 1$,
$n = -1$. -/
def example46TanhCurve (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  vec2
    (∫ u in (0 : ℝ)..s, (1 - vTanh u ^ 2) / (1 + vTanh u ^ 2))
    (∫ u in (0 : ℝ)..s, 2 * vTanh u / (1 + vTanh u ^ 2))

/-- **Example 4.6 (ii) (repaired global curve)**: On all of $\mathbb{R}$, `example46TanhCurve`
is $C^2$, unit-speed, and satisfies $\kappa_g(s) = 1$ for $\mathbf{W} = (1, 0)$, $m = 1$,
$n = -1$. -/
theorem example46_ii_repaired_geodesicCurvature :
    let conn := CLConnection.ofAngle 0 (fun _ ↦ 1) (fun _ ↦ -1)
    ContDiff ℝ 2 example46TanhCurve ∧
      IsUnitSpeedOn example46TanhCurve Set.univ ∧
      ∀ s : ℝ, geodesicCurvature conn example46TanhCurve s = 1 := by
  dsimp only
  let conn := CLConnection.ofAngle 0 (fun _ ↦ 1) (fun _ ↦ -1)
  have hsqrt2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hcosh_ne : ∀ x : ℝ, Real.cosh x ≠ 0 := fun x ↦ ne_of_gt (Real.cosh_pos x)
  have hv_c1 : ContDiff ℝ 1 vTanh := by
    have hlin : ContDiff ℝ 1 (fun t : ℝ ↦ Real.sqrt 2 / 4 * t) := contDiff_const.mul contDiff_id
    have htanh : ContDiff ℝ 1 (fun t : ℝ ↦ Real.tanh (Real.sqrt 2 / 4 * t)) := by
      have hrew : (fun t : ℝ ↦ Real.tanh (Real.sqrt 2 / 4 * t)) =
          fun t ↦ Real.sinh (Real.sqrt 2 / 4 * t) / Real.cosh (Real.sqrt 2 / 4 * t) := by
        ext t; exact Real.tanh_eq_sinh_div_cosh _
      rw [hrew]
      exact (Real.contDiff_sinh.comp hlin).div (Real.contDiff_cosh.comp hlin)
        (fun t ↦ hcosh_ne _)
    exact contDiff_const.sub htanh
  have hv_deriv : ∀ u : ℝ,
      HasDerivAt vTanh (-(Real.sqrt 2 / 4) * (1 - Real.tanh (Real.sqrt 2 / 4 * u) ^ 2)) u := by
    intro u
    have hlin : HasDerivAt (fun t : ℝ ↦ Real.sqrt 2 / 4 * t) (Real.sqrt 2 / 4) u :=
      ((hasDerivAt_id u).const_mul (Real.sqrt 2 / 4)).congr_deriv (mul_one _)
    have hc_ne : Real.cosh (Real.sqrt 2 / 4 * u) ≠ 0 := hcosh_ne _
    have htanh_deriv : HasDerivAt (fun t : ℝ ↦ Real.tanh (Real.sqrt 2 / 4 * t))
        ((Real.sqrt 2 / 4) * (1 - Real.tanh (Real.sqrt 2 / 4 * u) ^ 2)) u := by
      have hdiv := ((Real.hasDerivAt_sinh (Real.sqrt 2 / 4 * u)).comp u hlin).div
        ((Real.hasDerivAt_cosh (Real.sqrt 2 / 4 * u)).comp u hlin) hc_ne
      convert hdiv using 1
      · ext t
        exact Real.tanh_eq_sinh_div_cosh _
      · dsimp only [Function.comp_apply]
        rw [Real.tanh_eq_sinh_div_cosh, div_pow, one_sub_div (pow_ne_zero 2 hc_ne)]
        field_simp [hc_ne]
    have hsub := (hasDerivAt_const u (Real.sqrt 2)).sub htanh_deriv
    convert hsub using 1
    · ext t
      simp [vTanh]
    · ring
  let f₁ : ℝ → ℝ := fun u ↦ (1 - vTanh u ^ 2) / (1 + vTanh u ^ 2)
  let f₂ : ℝ → ℝ := fun u ↦ 2 * vTanh u / (1 + vTanh u ^ 2)
  have hdenom_ne : ∀ u : ℝ, 1 + vTanh u ^ 2 ≠ 0 := fun u ↦ by positivity
  have hf₁_c1 : ContDiff ℝ 1 f₁ :=
    (contDiff_const.sub (hv_c1.pow 2)).div
      (contDiff_const.add (hv_c1.pow 2)) hdenom_ne
  have hf₂_c1 : ContDiff ℝ 1 f₂ :=
    (contDiff_const.mul hv_c1).div
      (contDiff_const.add (hv_c1.pow 2)) hdenom_ne
  have hγ_deriv : ∀ s : ℝ, HasDerivAt example46TanhCurve (vec2 (f₁ s) (f₂ s)) s := by
    intro s
    have hd1 : HasDerivAt (fun t ↦ ∫ u in (0 : ℝ)..t, f₁ u) (f₁ s) s :=
      intervalIntegral.integral_hasDerivAt_right
        (hf₁_c1.continuous.intervalIntegrable _ _)
        (hf₁_c1.continuous.stronglyMeasurableAtFilter _ _)
        hf₁_c1.continuous.continuousAt
    have hd2 : HasDerivAt (fun t ↦ ∫ u in (0 : ℝ)..t, f₂ u) (f₂ s) s :=
      intervalIntegral.integral_hasDerivAt_right
        (hf₂_c1.continuous.intervalIntegrable _ _)
        (hf₂_c1.continuous.stronglyMeasurableAtFilter _ _)
        hf₂_c1.continuous.continuousAt
    have hcomb := (hd1.smul_const (vec2 1 0)).add (hd2.smul_const (vec2 0 1))
    convert hcomb using 1
    · ext t i; fin_cases i <;> simp [example46TanhCurve, f₁, f₂]
    · ext i; fin_cases i <;> simp
  have hγ_c2 : ContDiff ℝ 2 example46TanhCurve := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by rfl, contDiff_succ_iff_deriv]
    refine ⟨fun s ↦ (hγ_deriv s).differentiableAt, by simp, ?_⟩
    have hderiv_eq : deriv example46TanhCurve = fun s ↦ vec2 (f₁ s) (f₂ s) := by
      funext s; exact (hγ_deriv s).deriv
    rw [hderiv_eq]
    exact contDiff_vec2 hf₁_c1 hf₂_c1
  have hspeed : IsUnitSpeedOn example46TanhCurve Set.univ := by
    intro s _
    rw [(hγ_deriv s).deriv, norm_eq_one_iff_coord]
    simp only [vec2_apply_zero, vec2_apply_one, f₁, f₂]
    have hd := hdenom_ne s; field_simp [hd]; ring
  refine ⟨hγ_c2, hspeed, fun s ↦ ?_⟩
  have hvs := hv_deriv s
  have hden_d : HasDerivAt (fun u ↦ 1 + vTanh u ^ 2)
      (0 + 2 * vTanh s * (-(Real.sqrt 2 / 4) * (1 - Real.tanh (Real.sqrt 2 / 4 * s) ^ 2))) s := by
    convert (hasDerivAt_const s (1 : ℝ)).add (hvs.pow 2) using 1; norm_num
  have hf₁_deriv : HasDerivAt f₁
      ((-4 * vTanh s / (1 + vTanh s ^ 2) ^ 2) *
        (-(Real.sqrt 2 / 4) * (1 - Real.tanh (Real.sqrt 2 / 4 * s) ^ 2))) s := by
    have hnum : HasDerivAt (fun u ↦ 1 - vTanh u ^ 2)
        (0 - 2 * vTanh s * (-(Real.sqrt 2 / 4) * (1 - Real.tanh (Real.sqrt 2 / 4 * s) ^ 2))) s := by
      convert (hasDerivAt_const s (1 : ℝ)).sub (hvs.pow 2) using 1; norm_num
    convert hnum.div hden_d (hdenom_ne s) using 1
    have hd := hdenom_ne s; field_simp [hd]; ring
  have hf₂_deriv : HasDerivAt f₂
      ((2 * (1 - vTanh s ^ 2) / (1 + vTanh s ^ 2) ^ 2) *
        (-(Real.sqrt 2 / 4) * (1 - Real.tanh (Real.sqrt 2 / 4 * s) ^ 2))) s := by
    convert (hvs.const_mul 2).div hden_d (hdenom_ne s) using 1
    have hd := hdenom_ne s; field_simp [hd]; ring
  have hdT : deriv (unitTangent example46TanhCurve) s =
      vec2
        ((-4 * vTanh s / (1 + vTanh s ^ 2) ^ 2) *
          (-(Real.sqrt 2 / 4) * (1 - Real.tanh (Real.sqrt 2 / 4 * s) ^ 2)))
        ((2 * (1 - vTanh s ^ 2) / (1 + vTanh s ^ 2) ^ 2) *
          (-(Real.sqrt 2 / 4) * (1 - Real.tanh (Real.sqrt 2 / 4 * s) ^ 2))) := by
    have hT_eq : unitTangent example46TanhCurve = fun t ↦ vec2 (f₁ t) (f₂ t) := by
      funext t
      exact (hγ_deriv t).deriv
    rw [hT_eq]
    have hcomb := (hf₁_deriv.smul_const (vec2 1 0)).add (hf₂_deriv.smul_const (vec2 0 1))
    have hfun : ((fun y ↦ f₁ y • vec2 1 0) + fun y ↦ f₂ y • vec2 0 1) =
        fun t ↦ vec2 (f₁ t) (f₂ t) := by
      ext t i
      fin_cases i <;> simp
    rw [hfun] at hcomb
    rw [hcomb.deriv]
    ext i
    fin_cases i <;> simp
  have hN : unitNormal example46TanhCurve s = vec2 (-f₂ s) (f₁ s) := by
    rw [unitNormal_def, (hγ_deriv s).deriv, rot90_vec2]
  have hκ : frenetCurvature example46TanhCurve s = Real.sqrt 2 / 2 - f₂ s := by
    rw [frenetCurvature_def, hdT, hN, inner_vec2]
    dsimp [f₁, f₂]
    have hd := hdenom_ne s
    have htanh_eq : Real.tanh (Real.sqrt 2 / 4 * s) = Real.sqrt 2 - vTanh s := by
      dsimp [vTanh]; ring
    rw [htanh_eq]
    field_simp [hd]
    ring_nf
    rw [show (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 by
      rw [pow_succ, Real.sq_sqrt (by norm_num)]]
    rw [show (Real.sqrt 2) ^ 2 = 2 from Real.sq_sqrt (by norm_num)]
    ring
  have hWN : ⟪conn.W, unitNormal example46TanhCurve s⟫ = -f₂ s := by
    rw [CLConnection.ofAngle_W, hN, inner_eq_coord]
    simp only [dirVec_apply_zero, dirVec_apply_one, vec2_apply_zero, vec2_apply_one,
      Real.cos_zero, Real.sin_zero]
    ring
  rw [geodesicCurvature_def, CLConnection.ofAngle_m, CLConnection.ofAngle_n, hκ, hWN]
  have hsum_sq : (Real.sqrt 2 / 2 - f₂ s + -1 * -f₂ s) ^ 2 +
      (1 * -f₂ s - (Real.sqrt 2 / 2 - f₂ s)) ^ 2 = 1 := by
    calc
      (Real.sqrt 2 / 2 - f₂ s + -1 * -f₂ s) ^ 2 +
          (1 * -f₂ s - (Real.sqrt 2 / 2 - f₂ s)) ^ 2
        = (Real.sqrt 2 * Real.sqrt 2) / 2 := by ring
      _ = 2 / 2 := by rw [hsqrt2_sq]
      _ = 1 := by norm_num
  rw [hsum_sq, Real.sqrt_one]

/-! ### Theorem 4.7: Curvatures via the Relative Angle Function -/

/-- **Theorem 4.7 (1)** (`\label{t46}`, `\eqref{k1}`): With $\mathbf{W} = (\cos\theta_0,
\sin\theta_0)$ and $T(s) = (\cos\theta(s), \sin\theta(s))$, the tangential curvature is
$\kappa_t(s) = (m(\gamma(s)) + n(\gamma(s)))\cos(\theta(s) - \theta_0)$. -/
theorem tangentialCurvature_eq_relAngle
    (θ₀ : ℝ) (m n : EuclideanSpace ℝ (Fin 2) → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (θ : ℝ → ℝ) (s : ℝ)
    (hT : unitTangent γ s = dirVec (θ s)) :
    tangentialCurvature (CLConnection.ofAngle θ₀ m n) γ s =
      (m (γ s) + n (γ s)) * Real.cos (θ s - θ₀) := by
  rw [tangentialCurvature_def, CLConnection.ofAngle_W, CLConnection.ofAngle_m,
    CLConnection.ofAngle_n, hT, inner_dirVec_dirVec]

/-- **Theorem 4.7 (2)** (`\label{t46}`, `\eqref{k2}`): In terms of the relative angle
$\psi(s) = \theta(s) - \theta_0$, the geodesic curvature is
$\kappa_g(s) = \sqrt{(\psi'(s) - n(\gamma(s))\sin\psi(s))^2 +
(\psi'(s) + m(\gamma(s))\sin\psi(s))^2}$. -/
theorem geodesicCurvature_eq_relAngle
    (θ₀ : ℝ) (m n : EuclideanSpace ℝ (Fin 2) → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (θ : ℝ → ℝ) {I : Set ℝ}
    (hI : IsOpen I) (hT : ∀ t ∈ I, unitTangent γ t = dirVec (θ t))
    {s : ℝ} (hs : s ∈ I) (hθ : DifferentiableAt ℝ θ s) :
    geodesicCurvature (CLConnection.ofAngle θ₀ m n) γ s =
      Real.sqrt ((deriv (fun t ↦ θ t - θ₀) s - n (γ s) * Real.sin (θ s - θ₀)) ^ 2 +
        (deriv (fun t ↦ θ t - θ₀) s + m (γ s) * Real.sin (θ s - θ₀)) ^ 2) := by
  have hψ_deriv : deriv (fun t ↦ θ t - θ₀) s = deriv θ s :=
    (hθ.hasDerivAt.sub_const θ₀).deriv
  have hκ : frenetCurvature γ s = deriv (fun t ↦ θ t - θ₀) s := by
    rw [hψ_deriv, frenetCurvature_eq_deriv_angle hI hT hs hθ]
  have hWN : ⟪(CLConnection.ofAngle θ₀ m n).W, unitNormal γ s⟫ = -Real.sin (θ s - θ₀) := by
    rw [CLConnection.ofAngle_W, unitNormal_def, ← unitTangent_def, hT s hs,
      inner_dirVec_rot90_dirVec]
  rw [geodesicCurvature_def, CLConnection.ofAngle_m, CLConnection.ofAngle_n, hκ, hWN]
  congr 1
  ring

end Papers.arxiv_2606_26864

end
