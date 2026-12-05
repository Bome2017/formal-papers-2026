module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Zelazo, Louis Theran, "Combinatorial
   Admissibility in Control-Affine Networks", arXiv:2603.17129v2,
   https://arxiv.org/abs/2603.17129. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_17129.LocalConvergence

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Forward Invariance of Edge-Lyapunov Sublevel Sets

Formalization and sharp repair of the `\Omega_\rho` forward-invariance claims following Lemma 1
(`\label{lem:realize_edge_flow}`, `main.tex`, lines 580–594,
`arXiv:2603.17129v2`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

* `ControlAffineNetwork.sublevelEdgeSet`, `sublevelEdgeSet_forwardInvariant_of_closure_subset`:
  `\Omega_\rho` definition and forward invariance under `\overline{\Omega_\rho} \subseteq \Omega`.
* `exists_sublevelEdgeSet_closure_subset_of_isCompact`,
  `exists_forwardInvariant_sublevelEdgeSet_of_isCompact`: compact-`\mathcal{A}` forward-invariant
  sublevel neighborhood `\Omega_{0,\rho}` with `\overline{\Omega_{0,\rho}} \subseteq \Omega_0`.
* `forwardInvarianceCounterexampleNetwork`, `forwardInvariance_noncompact_counterexample`:
  non-compact `\mathcal{A}` counterexample refuting both `\overline{\Omega_\rho} \subseteq \Omega`
  and forward invariance for every `\rho > 0`.
* `exists_forwardInvariant_sublevelEdgeSet_witness`: non-degenerate compact-`\mathcal{A}` witness.
-/

public section
namespace Papers.arxiv_2603_17129
open scoped InnerProductSpace Matrix
namespace ControlAffineNetwork
section SublevelSets
variable {V E : Type*} [Fintype V] {n p : V → ℕ} {d : ℕ} {G : SimpleGraph V}

/-- Sublevel set `\Omega_\rho := \Omega \cap F^{-1}(\{z \mid V_e(z) \le \rho\})`. -/
noncomputable def sublevelEdgeSet [Fintype E] (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (Ω : Set (EuclideanSpace ℝ (StateCoord n))) (ρ : ℝ) :
    Set (EuclideanSpace ℝ (StateCoord n)) := {x ∈ Ω | edgeLyapunov (net.edgeMap orient x) ≤ ρ}
theorem sublevelEdgeSet_def [Fintype E] (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (Ω : Set (EuclideanSpace ℝ (StateCoord n))) (ρ : ℝ) :
    net.sublevelEdgeSet orient Ω ρ = {x ∈ Ω | edgeLyapunov (net.edgeMap orient x) ≤ ρ} := by rfl
@[simp, grind =] theorem mem_sublevelEdgeSet_iff [Fintype E] (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (Ω : Set (EuclideanSpace ℝ (StateCoord n))) (ρ : ℝ)
    (x : EuclideanSpace ℝ (StateCoord n)) :
    x ∈ net.sublevelEdgeSet orient Ω ρ ↔ x ∈ Ω ∧ edgeLyapunov (net.edgeMap orient x) ≤ ρ := by rfl
theorem sublevelEdgeSet_subset [Fintype E] (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (Ω : Set (EuclideanSpace ℝ (StateCoord n))) (ρ : ℝ) :
    net.sublevelEdgeSet orient Ω ρ ⊆ Ω := fun _ hx ↦ hx.1
theorem agreementManifold_subset_sublevelEdgeSet [Fintype E] (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) {Ω : Set (EuclideanSpace ℝ (StateCoord n))} {ρ : ℝ}
    (hA : net.agreementManifold orient ⊆ Ω) (hρ : 0 ≤ ρ) :
    net.agreementManifold orient ⊆ net.sublevelEdgeSet orient Ω ρ := fun x hx ↦
  ⟨hA hx, by rw [(net.mem_agreementManifold_iff orient x).mp hx, edgeLyapunov_apply, norm_zero, sq,
    mul_zero, mul_zero]; exact hρ⟩
theorem sublevelEdgeSet_zero_eq_agreementManifold [Fintype E] (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) {Ω : Set (EuclideanSpace ℝ (StateCoord n))}
    (hA : net.agreementManifold orient ⊆ Ω) :
    net.sublevelEdgeSet orient Ω 0 = net.agreementManifold orient := by
  ext x; rw [mem_sublevelEdgeSet_iff, mem_agreementManifold_iff]
  refine ⟨fun ⟨_, hle⟩ ↦ (edgeLyapunov_eq_zero_iff _).mp (le_antisymm hle (edgeLyapunov_nonneg _)),
    fun hx ↦ ⟨hA ((net.mem_agreementManifold_iff orient x).mpr hx),
      by rw [hx, edgeLyapunov_apply, norm_zero, sq, mul_zero, mul_zero]⟩⟩

/-- **Forward invariance under `\overline{\Omega_\rho} \subseteq \Omega`**: if `\Omega` is open,
the network has differentiable outputs and is exactly admissible on `\Omega`, and
`\overline{\Omega_\rho} \subseteq \Omega`, then every continuous closed-loop trajectory initialized
in `\Omega_\rho` remains in `\Omega_\rho` for all `t \ge t_0`. -/
theorem sublevelEdgeSet_forwardInvariant_of_closure_subset [Fintype E]
    (net : ControlAffineNetwork V n p d) (orient : GraphOrientation G E)
    {Ω : Set (EuclideanSpace ℝ (StateCoord n))} {ρ : ℝ}
    (hΩ : IsOpen Ω) (hdiff : ∀ y ∈ Ω, net.DifferentiableOutputAt y)
    (hadm : net.IsExactlyAdmissibleOn orient Ω)
    (hcl : closure (net.sublevelEdgeSet orient Ω ρ) ⊆ Ω)
    {x : ℝ → EuclideanSpace ℝ (StateCoord n)} {t₀ : ℝ}
    (hcont : ContinuousOn x (Set.Ici t₀)) (hx₀ : x t₀ ∈ net.sublevelEdgeSet orient Ω ρ)
    (htraj : net.IsTrajectoryOn x (fun t ↦ net.modelController orient (x t))
      {t ∈ Set.Ici t₀ | x t ∈ Ω}) :
    ∀ t ∈ Set.Ici t₀, x t ∈ net.sublevelEdgeSet orient Ω ρ := by
  have hmemΩ : ∀ t ∈ Set.Ici t₀, x t ∈ Ω := by
    by_contra hnot; push Not at hnot
    let B : Set ℝ := {t ∈ Set.Ici t₀ | x t ∉ Ω}
    have hBne : B.Nonempty := hnot; have hBbd : BddBelow B := ⟨t₀, fun _ ht ↦ ht.1⟩
    let T := sInf B; have ht₀T_le : t₀ ≤ T := le_csInf hBne fun _ ht ↦ ht.1
    have hstrict (u : ℝ) (hu : t₀ ≤ u) (hxu : x u ∈ Ω) (hlb : ∀ t ∈ B, u ≤ t) : u < T := by
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp <|
        (hcont u hu).preimage_mem_nhdsWithin (hΩ.mem_nhds hxu)
      have hge : u + δ ≤ T := le_csInf hBne fun t ht ↦ by
        by_contra hlt; push Not at hlt
        exact ht.2 (hball ⟨by rw [Metric.mem_ball, Real.dist_eq,
          abs_of_nonneg (sub_nonneg.mpr (hlb t ht))]; linarith, ht.1⟩)
      linarith
    have ht₀T_lt : t₀ < T := hstrict t₀ le_rfl hx₀.1 fun _ ht ↦ ht.1
    have hIcoΩ : ∀ t ∈ Set.Ico t₀ T, x t ∈ Ω := fun t ⟨ht0, htT⟩ ↦ by
      by_contra hnotΩ; exact (not_le_of_gt htT) (csInf_le hBbd ⟨ht0, hnotΩ⟩)
    have hderiv : ∀ s ∈ Set.Ico t₀ T,
        HasDerivAt (fun u ↦ edgeLyapunov (net.edgeMap orient (x u)))
          (-‖euclidLin (net.edgeOrthProjector orient (x s)) (net.edgeMap orient (x s))‖ ^ 2) s :=
      fun s hs ↦ net.hasDerivAt_edgeLyapunov_modelController_general orient htraj
        ⟨hs.1, hIcoΩ s hs⟩ (hdiff (x s) (hIcoΩ s hs)) (hadm (x s) (hIcoΩ s hs))
    have hanti : AntitoneOn (fun u ↦ edgeLyapunov (net.edgeMap orient (x u))) (Set.Ico t₀ T) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico t₀ T)
        (fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt)
        (fun s hs ↦ (hderiv s (interior_subset hs)).hasDerivWithinAt)
        (fun _ _ ↦ neg_nonpos.mpr (sq_nonneg _))
    have hIcoSub : ∀ t ∈ Set.Ico t₀ T, x t ∈ net.sublevelEdgeSet orient Ω ρ := fun t ht ↦
      ⟨hIcoΩ t ht, (hanti ⟨le_rfl, ht₀T_lt⟩ ht ht.1).trans hx₀.2⟩
    have hxTΩ : x T ∈ Ω := hcl <| by
      have hne : (nhdsWithin T (Set.Ico t₀ T)).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico ht₀T_lt.ne]; exact ⟨ht₀T_le, le_rfl⟩
      exact mem_closure_of_tendsto ((hcont T ht₀T_le).mono Set.Ico_subset_Ici_self)
        (eventually_nhdsWithin_of_forall hIcoSub)
    exact (lt_irrefl T) (hstrict T ht₀T_le hxTΩ fun _ ht ↦ csInf_le hBbd ht)
  have hanti : AntitoneOn (fun u ↦ edgeLyapunov (net.edgeMap orient (x u))) (Set.Ici t₀) :=
    net.edgeLyapunov_antitoneOn_of_admissible orient (fun t ht ↦ htraj t ⟨ht, hmemΩ t ht⟩)
      (fun t ht ↦ hdiff (x t) (hmemΩ t ht)) (fun t ht ↦ hadm (x t) (hmemΩ t ht))
  exact fun t ht ↦ ⟨hmemΩ t ht, (hanti Set.self_mem_Ici ht ht).trans hx₀.2⟩

/-- When `\mathcal{A}` is compact inside an open set `\Omega` and `F` is continuous, there exist
a precompact open `\Omega_0` with `\mathcal{A} \subseteq \Omega_0`, `\overline{\Omega_0} \subseteq
\Omega`, and `\rho > 0` such that `\overline{\Omega_{0,\rho}} \subseteq \Omega_0`. -/
theorem exists_sublevelEdgeSet_closure_subset_of_isCompact [Fintype E]
    (net : ControlAffineNetwork V n p d) (orient : GraphOrientation G E)
    (hF : Continuous (net.edgeMap orient)) {Ω : Set (EuclideanSpace ℝ (StateCoord n))}
    (hΩ : IsOpen Ω) (hAΩ : net.agreementManifold orient ⊆ Ω)
    (hcomp : IsCompact (net.agreementManifold orient)) :
    ∃ (Ω₀ : Set (EuclideanSpace ℝ (StateCoord n))) (ρ : ℝ),
      IsOpen Ω₀ ∧ net.agreementManifold orient ⊆ Ω₀ ∧ closure Ω₀ ⊆ Ω ∧
        IsCompact (closure Ω₀) ∧ 0 < ρ ∧ closure (net.sublevelEdgeSet orient Ω₀ ρ) ⊆ Ω₀ := by
  obtain ⟨δ, hδ, hthick⟩ := hcomp.exists_thickening_subset_open hΩ hAΩ
  let Ω₀ := Metric.thickening (δ / 2) (net.agreementManifold orient)
  have hΩ₀_open : IsOpen Ω₀ := Metric.isOpen_thickening
  have hAΩ₀ : net.agreementManifold orient ⊆ Ω₀ := Metric.self_subset_thickening (by positivity) _
  have hclΩ₀_sub : closure Ω₀ ⊆ Ω := fun y hy ↦ by
    obtain ⟨z, hz, hdyz⟩ := Metric.mem_closure_iff.mp hy (δ / 2) (by positivity)
    obtain ⟨a, ha, hdza⟩ := Metric.mem_thickening_iff.mp hz
    exact hthick (Metric.mem_thickening_iff.mpr ⟨a, ha, by linarith [dist_triangle y z a]⟩)
  have hclΩ₀_comp : IsCompact (closure Ω₀) := by
    obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (StateCoord n))
    refine (isCompact_closedBall 0 (R + δ / 2)).of_isClosed_subset isClosed_closure
      (closure_minimal (fun z hz ↦ ?_) Metric.isClosed_closedBall)
    obtain ⟨a, ha, hdza⟩ := Metric.mem_thickening_iff.mp hz
    rw [Metric.mem_closedBall]; linarith [Metric.mem_closedBall.mp (hR ha), dist_triangle z a 0]
  let g : EuclideanSpace ℝ (StateCoord n) → ℝ := fun x ↦ edgeLyapunov (net.edgeMap orient x)
  have hg : Continuous g := continuous_const.mul (hF.norm.pow 2)
  have hK_comp : IsCompact (frontier Ω₀) :=
    hclΩ₀_comp.of_isClosed_subset isClosed_frontier frontier_subset_closure
  by_cases hKne : (frontier Ω₀).Nonempty
  · obtain ⟨xmin, hxmin, hmin⟩ := hK_comp.exists_isMinOn hKne hg.continuousOn
    have hxmin_pos : 0 < g xmin := by
      have hnotΩ₀ : xmin ∉ Ω₀ := by
        have hmem : xmin ∈ closure Ω₀ \ interior Ω₀ := hxmin
        rw [hΩ₀_open.interior_eq] at hmem; exact hmem.2
      exact lt_of_le_of_ne (edgeLyapunov_nonneg _) (Ne.symm (mt (edgeLyapunov_eq_zero_iff _).mp
        fun h0 ↦ hnotΩ₀ (hAΩ₀ ((net.mem_agreementManifold_iff orient xmin).mpr h0))))
    refine ⟨Ω₀, g xmin / 2, hΩ₀_open, hAΩ₀, hclΩ₀_sub, hclΩ₀_comp, by positivity, fun y hy ↦ ?_⟩
    have hy_cl : y ∈ closure Ω₀ := closure_mono (net.sublevelEdgeSet_subset orient Ω₀ _) hy
    have hy_le : g y ≤ g xmin / 2 := (isClosed_le hg continuous_const).closure_subset_iff.mpr
      (fun z hz ↦ ((net.mem_sublevelEdgeSet_iff orient Ω₀ _ z).mp hz).2) hy
    by_contra hy_not
    have hge : g xmin ≤ g y := hmin ⟨hy_cl, by rwa [hΩ₀_open.interior_eq]⟩; linarith
  · refine ⟨Ω₀, 1, hΩ₀_open, hAΩ₀, hclΩ₀_sub, hclΩ₀_comp, one_pos, fun y hy ↦ by_contra fun hn ↦
      hKne ⟨y, ⟨closure_mono (net.sublevelEdgeSet_subset orient Ω₀ _) hy,
        by rwa [hΩ₀_open.interior_eq]⟩⟩⟩

/-- **Forward-invariant sublevel neighborhood for compact `\mathcal{A}`**: under analyticity,
a constant-rank admissible neighborhood `\Omega`, and compactness of `\mathcal{A}`, there exist
open `\Omega_0` (`\mathcal{A} \subseteq \Omega_0`, `\overline{\Omega_0} \subseteq \Omega`) and
`\rho > 0` such that `\Omega_{0,\rho}` is a forward-invariant neighborhood of `\mathcal{A}` with
`\overline{\Omega_{0,\rho}} \subseteq \Omega_0`. -/
theorem exists_forwardInvariant_sublevelEdgeSet_of_isCompact [Fintype E]
    (net : ControlAffineNetwork V n p d) (orient : GraphOrientation G E)
    (hnet : net.IsAnalytic) {Ω : Set (EuclideanSpace ℝ (StateCoord n))}
    (hcr : net.HasConstantRankNeighborhood orient Ω) (hadm : net.IsExactlyAdmissibleOn orient Ω)
    (hcomp : IsCompact (net.agreementManifold orient)) :
    ∃ (Ω₀ : Set (EuclideanSpace ℝ (StateCoord n))) (ρ : ℝ),
      IsOpen Ω₀ ∧ net.agreementManifold orient ⊆ Ω₀ ∧ closure Ω₀ ⊆ Ω ∧
        IsCompact (closure Ω₀) ∧ 0 < ρ ∧
        (∀ x ∈ net.agreementManifold orient, net.sublevelEdgeSet orient Ω₀ ρ ∈ nhds x) ∧
        closure (net.sublevelEdgeSet orient Ω₀ ρ) ⊆ Ω₀ ∧
        ∀ {x : ℝ → EuclideanSpace ℝ (StateCoord n)} {t₀ : ℝ},
          ContinuousOn x (Set.Ici t₀) → x t₀ ∈ net.sublevelEdgeSet orient Ω₀ ρ →
          net.IsTrajectoryOn x (fun t ↦ net.modelController orient (x t))
            {t ∈ Set.Ici t₀ | x t ∈ Ω₀} →
          ∀ t ∈ Set.Ici t₀, x t ∈ net.sublevelEdgeSet orient Ω₀ ρ := by
  have hF : Continuous (net.edgeMap orient) := (hnet.analyticOnNhd_edgeMap orient).continuous
  obtain ⟨Ω₀, ρ, hΩ₀, hAΩ₀, hclΩ₀, hcl_comp, hρ, hcl_sub⟩ :=
    net.exists_sublevelEdgeSet_closure_subset_of_isCompact orient hF hcr.1 hcr.2.1 hcomp
  refine ⟨Ω₀, ρ, hΩ₀, hAΩ₀, hclΩ₀, hcl_comp, hρ, fun x hx ↦ Filter.mem_of_superset
    ((hΩ₀.inter (isOpen_lt (continuous_const.mul (hF.norm.pow 2)) continuous_const)).mem_nhds
      ⟨hAΩ₀ hx, by
        change edgeLyapunov (net.edgeMap orient x) < ρ
        rw [(net.mem_agreementManifold_iff orient x).mp hx, edgeLyapunov_apply, norm_zero, sq,
          mul_zero, mul_zero]; exact hρ⟩)
    fun _ ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂.le⟩, hcl_sub, fun hcont hx₀ htraj ↦
      net.sublevelEdgeSet_forwardInvariant_of_closure_subset orient hΩ₀
        (fun y _ ↦ hnet.differentiableOutputAt y)
        (fun y hy ↦ hadm y (hclΩ₀ (subset_closure hy))) hcl_sub hcont hx₀ htraj⟩
end SublevelSets

section CounterexampleAndWitness

private theorem hasDerivAt_constLp1 {f : ℝ → ℝ} {f' t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun τ ↦ (WithLp.toLp 2 fun _ : Fin 1 ↦ f τ : EuclideanSpace ℝ (Fin 1)))
      (WithLp.toLp 2 fun _ : Fin 1 ↦ f') t := by
  convert h.smul_const (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)) using 1 <;> (ext k; simp)
private theorem twoAgent_modelController_of_min {d : ℕ}
    {net : ControlAffineNetwork (Fin 2) (fun _ ↦ 1) (fun _ ↦ 1) d}
    {x : EuclideanSpace ℝ (StateCoord (fun _ : Fin 2 ↦ 1))}
    {u : EuclideanSpace ℝ (InputCoord (fun _ : Fin 2 ↦ 1))}
    (hadm : net.IsExactlyAdmissibleAt remark3CounterexampleOrientation x)
    (hu_feas : net.IsFeasibleLift remark3CounterexampleOrientation x u)
    (hsq : ∀ w, net.IsFeasibleLift remark3CounterexampleOrientation x w → ‖u‖ ^ 2 ≤ ‖w‖ ^ 2) :
    net.modelController remark3CounterexampleOrientation x = u := by
  symm; rw [← net.norm_modelController_eq_iff_of_isFeasibleLift _ hu_feas]
  refine le_antisymm ?_ (net.norm_modelController_le_of_isFeasibleLift _ hu_feas)
  have hle := hsq _ (net.isFeasibleLift_modelController_of_isExactlyAdmissibleAt _ hadm)
  nlinarith [norm_nonneg u, norm_nonneg (net.modelController remark3CounterexampleOrientation x)]
private theorem twoAgent_liftMatrix_eq_of_one {d : ℕ}
    (net : ControlAffineNetwork (Fin 2) (fun _ ↦ 1) (fun _ ↦ 1) d)
    (hin : ∀ i xi, net.inputMat i xi = 1) (y : EuclideanSpace ℝ (StateCoord (fun _ : Fin 2 ↦ 1))) :
    net.liftMatrix remark3CounterexampleOrientation y =
      net.edgeJacobian remark3CounterexampleOrientation y := by
  rw [liftMatrix_def, show net.stackedInputMat y = 1 by
    ext ⟨i, r⟩ ⟨j, c⟩
    fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases c <;> simp [hin], Matrix.mul_one]
private theorem twoAgent_continuous {f₀ f₁ : ℝ → ℝ} (h₀ : Continuous f₀) (h₁ : Continuous f₁) :
    Continuous (fun t ↦ (WithLp.toLp 2 fun ik : StateCoord (fun _ : Fin 2 ↦ 1) ↦
      if ik.1 = 0 then f₀ t else f₁ t)) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : StateCoord (fun _ : Fin 2 ↦ 1) ↦ ℝ)
  rw [e.toHomeomorph.isInducing.continuous_iff, continuous_pi_iff]
  rintro ⟨i, k⟩; obtain rfl := Fin.eq_zero k
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;> [exact h₀; exact h₁]
private theorem twoAgent_tendsto {α : Type*} {l : Filter α} {f₀ f₁ : α → ℝ} {a₀ a₁ : ℝ}
    (h₀ : Filter.Tendsto f₀ l (nhds a₀)) (h₁ : Filter.Tendsto f₁ l (nhds a₁)) :
    Filter.Tendsto (fun t ↦ (WithLp.toLp 2 fun ik : StateCoord (fun _ : Fin 2 ↦ 1) ↦
      if ik.1 = 0 then f₀ t else f₁ t)) l
      (nhds (WithLp.toLp 2 fun ik : StateCoord (fun _ : Fin 2 ↦ 1) ↦
        if ik.1 = 0 then a₀ else a₁)) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : StateCoord (fun _ : Fin 2 ↦ 1) ↦ ℝ)
  rw [e.toHomeomorph.isInducing.tendsto_nhds_iff, tendsto_pi_nhds]
  rintro ⟨i, k⟩; obtain rfl := Fin.eq_zero k
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;> [exact h₀; exact h₁]

/-- **Counterexample network for non-compact `\mathcal{A}` forward invariance**: 2-agent
real-analytic network on `Fin 2` (`0 - 1`, `d = 1`) with `f_i = 1`, `G_i = 1`, `h_i(x_i) = x_i`. -/
noncomputable def forwardInvarianceCounterexampleNetwork :
    ControlAffineNetwork (Fin 2) (fun _ ↦ 1) (fun _ ↦ 1) 1 where
  drift _ _ := WithLp.toLp 2 fun _ ↦ 1; inputMat _ _ := 1; outputMap _ xi := xi
theorem forwardInvarianceCounterexampleNetwork_def :
    forwardInvarianceCounterexampleNetwork =
      { drift := fun _ _ ↦ WithLp.toLp 2 fun _ ↦ 1
        inputMat := fun _ _ ↦ 1, outputMap := fun _ xi ↦ xi } := by rfl
@[simp, grind =] theorem forwardInvarianceCounterexampleNetwork_drift (i : Fin 2)
    (xi : EuclideanSpace ℝ (Fin 1)) :
    forwardInvarianceCounterexampleNetwork.drift i xi = WithLp.toLp 2 fun _ ↦ 1 := by rfl
@[simp, grind =] theorem forwardInvarianceCounterexampleNetwork_inputMat (i : Fin 2)
    (xi : EuclideanSpace ℝ (Fin 1)) :
    forwardInvarianceCounterexampleNetwork.inputMat i xi = 1 := by rfl
@[simp, grind =] theorem forwardInvarianceCounterexampleNetwork_outputMap (i : Fin 2)
    (xi : EuclideanSpace ℝ (Fin 1)) :
    forwardInvarianceCounterexampleNetwork.outputMap i xi = xi := by rfl

private theorem forwardInvarianceCounterexample_setup :
    let net := forwardInvarianceCounterexampleNetwork
    let orient := remark3CounterexampleOrientation
    net.IsAnalytic ∧ (∀ y, (net.edgeJacobian orient y).rank = 1) ∧
      (∀ y, net.IsExactlyAdmissibleAt orient y) ∧
      (∀ y, net.modelController orient y = WithLp.toLp 2 fun ik : InputCoord (fun _ : Fin 2 ↦ 1) ↦
        if ik.1 = 0 then (y ⟨1, 0⟩ - y ⟨0, 0⟩) / 2 else -(y ⟨1, 0⟩ - y ⟨0, 0⟩) / 2) := by
  let net := forwardInvarianceCounterexampleNetwork; let orient := remark3CounterexampleOrientation
  have hAn : net.IsAnalytic := (ControlAffineNetwork.isAnalytic_iff_entrywise net).mpr
    ⟨fun _ ↦ analyticOnNhd_const, fun _ _ _ ↦ analyticOnNhd_const,
     fun _ ↦ (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))).analyticOnNhd Set.univ⟩
  have hJ_vec (y v : EuclideanSpace ℝ (StateCoord (fun _ : Fin 2 ↦ 1))) :
      euclidLin (net.edgeJacobian orient y) v ((), 0) = -v ⟨0, 0⟩ + v ⟨1, 0⟩ := by
    have hf : ∀ i : Fin 2, fderiv ℝ (net.outputMap i) (agentState y i) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := fun _ ↦
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))).hasFDerivAt.fderiv
    have hsrc : orient.incidenceMatrix 0 () = -1 := orient.incidenceMatrix_src ()
    have htgt : orient.incidenceMatrix 1 () = 1 := orient.incidenceMatrix_tgt ()
    rw [net.edgeJacobian_eq_mul orient (hAn.differentiableOutputAt y)]
    simp only [euclidLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sigma, Fin.sum_univ_two,
      Fin.sum_univ_one, Matrix.mul_apply, Fintype.sum_prod_type,
      GraphOrientation.edgeDisagreementMat_apply, hsrc, htgt]
    simp [agentOutputJacobian_apply, hf]
  have htop (y) : net.edgeTangentSubspace orient y = ⊤ := eq_top_iff.mpr fun w _ ↦ by
    let v : EuclideanSpace ℝ (StateCoord (fun _ : Fin 2 ↦ 1)) :=
      WithLp.toLp 2 fun ik ↦ if ik.1 = 0 then 0 else w ((), 0)
    refine ⟨v, ?_⟩; ext ⟨e, k⟩; obtain rfl : e = () := rfl; obtain rfl := Fin.eq_zero k
    rw [hJ_vec y v]; simp [v]
  have hrk (y) : (net.edgeJacobian orient y).rank = 1 := by
    rw [rank_eq_finrank_range_euclidLin, ← edgeTangentSubspace_def, htop y, finrank_top]; simp
  have hAmat (y) := twoAgent_liftMatrix_eq_of_one net (fun _ _ ↦ rfl) y
  have hadmAll (y) : net.IsExactlyAdmissibleAt orient y :=
    (net.isExactlyAdmissibleAt_iff_rank_eq orient y).mpr (by rw [hAmat])
  refine ⟨hAn, hrk, hadmAll, fun y ↦ ?_⟩
  let u : EuclideanSpace ℝ (InputCoord (fun _ : Fin 2 ↦ 1)) := WithLp.toLp 2 fun ik ↦
    if ik.1 = 0 then (y ⟨1, 0⟩ - y ⟨0, 0⟩) / 2 else -(y ⟨1, 0⟩ - y ⟨0, 0⟩) / 2
  have hJf : euclidLin (net.edgeJacobian orient y) (net.stackedDrift y) = 0 := by
    ext ⟨e, k⟩; obtain rfl : e = () := rfl; obtain rfl := Fin.eq_zero k
    rw [hJ_vec y (net.stackedDrift y)]; simp [net]
  have hF : net.edgeMap orient y ((), 0) = y ⟨1, 0⟩ - y ⟨0, 0⟩ := by rw [edgeMap_apply]; rfl
  have hfeas (w : EuclideanSpace ℝ (InputCoord (fun _ : Fin 2 ↦ 1))) :
      net.IsFeasibleLift orient y w ↔ -w ⟨0, 0⟩ + w ⟨1, 0⟩ = -(y ⟨1, 0⟩ - y ⟨0, 0⟩) := by
    rw [isFeasibleLift_iff, liftRhs_def, desiredEdgeVelocity_def, hJf, sub_zero,
      (net.euclidLin_edgeOrthProjector_eq_self_iff orient y _).mpr (htop y ▸ Submodule.mem_top),
      hAmat]
    refine ⟨fun h ↦ by
      have h0 := congr_arg (fun z : EuclideanSpace ℝ (EdgeOutCoord Unit 1) ↦ z ((), 0)) h
      rw [hJ_vec y w, PiLp.neg_apply, hF] at h0; exact h0, fun h ↦ by
      ext ⟨e, k⟩; obtain rfl : e = () := rfl; obtain rfl := Fin.eq_zero k
      rw [hJ_vec y w, PiLp.neg_apply, hF]; exact h⟩
  exact twoAgent_modelController_of_min (hadmAll y) ((hfeas u).mpr (by simp [u]; ring))
    fun w hw ↦ by
      simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sigma, Fin.sum_univ_two,
        Fin.sum_univ_one, ↓reduceIte, one_ne_zero]
      nlinarith [congrArg (· ^ 2) ((hfeas w).mp hw), sq_nonneg (w ⟨0, 0⟩ + w ⟨1, 0⟩)]

/-- **Counterexample to the non-compact `\Omega_\rho` closure and forward-invariance claims**:
on `forwardInvarianceCounterexampleNetwork` with open neighborhood
`\Omega = \{x \mid |x_1 - x_0| < e^{-x_0^2}\}` of the non-compact agreement line `x_1 = x_0`,
for every `\rho > 0`, both `\overline{\Omega_\rho} \not\subseteq \Omega` and forward invariance
fail via a global closed-loop trajectory initialized in `\Omega_\rho` that exits `\Omega`. -/
theorem forwardInvariance_noncompact_counterexample :
    let net := forwardInvarianceCounterexampleNetwork
    let orient := remark3CounterexampleOrientation
    let Ω : Set (EuclideanSpace ℝ (StateCoord (fun _ : Fin 2 ↦ 1))) :=
      {x | |x ⟨1, 0⟩ - x ⟨0, 0⟩| < Real.exp (-(x ⟨0, 0⟩ ^ 2))}
    net.IsAnalytic ∧
      (0 : EuclideanSpace ℝ (StateCoord (fun _ : Fin 2 ↦ 1))) ∈ net.agreementManifold orient ∧
      net.HasConstantRankNeighborhood orient Ω ∧ net.IsExactlyAdmissibleOn orient Ω ∧
      ∀ ρ : ℝ, 0 < ρ → ¬ (closure (net.sublevelEdgeSet orient Ω ρ) ⊆ Ω) ∧
        ∃ x : ℝ → EuclideanSpace ℝ (StateCoord (fun _ : Fin 2 ↦ 1)),
          Continuous x ∧ net.IsTrajectoryOn x (fun t ↦ net.modelController orient (x t)) Set.univ ∧
          x 0 ∈ net.sublevelEdgeSet orient Ω ρ ∧
          ∃ t : ℝ, 0 < t ∧ x t ∉ Ω ∧ x t ∉ net.sublevelEdgeSet orient Ω ρ := by
  let net := forwardInvarianceCounterexampleNetwork; let orient := remark3CounterexampleOrientation
  let Ω : Set (EuclideanSpace ℝ (StateCoord (fun _ : Fin 2 ↦ 1))) :=
    {x | |x ⟨1, 0⟩ - x ⟨0, 0⟩| < Real.exp (-(x ⟨0, 0⟩ ^ 2))}
  obtain ⟨hAn, hrk, hadmAll, hmc⟩ := forwardInvarianceCounterexample_setup
  have hF (y : EuclideanSpace ℝ (StateCoord (fun _ : Fin 2 ↦ 1))) :
      net.edgeMap orient y ((), 0) = y ⟨1, 0⟩ - y ⟨0, 0⟩ := by rw [edgeMap_apply]; rfl
  have hVe (y : EuclideanSpace ℝ (StateCoord (fun _ : Fin 2 ↦ 1))) :
      edgeLyapunov (net.edgeMap orient y) = (1 / 2 : ℝ) * (y ⟨1, 0⟩ - y ⟨0, 0⟩) ^ 2 := by
    rw [edgeLyapunov_apply, EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type,
      Fintype.sum_unique, Fin.sum_univ_one, hF]
  have h0Mem : (0 : EuclideanSpace ℝ (StateCoord (fun _ : Fin 2 ↦ 1))) ∈
      net.agreementManifold orient := by
    rw [net.mem_agreementManifold_iff]; ext ⟨e, k⟩; obtain rfl : e = () := rfl
    obtain rfl := Fin.eq_zero k; rw [hF]; simp
  have hΩ_open : IsOpen Ω := isOpen_lt
    (((EuclideanSpace.proj (⟨1, 0⟩ : StateCoord (fun _ : Fin 2 ↦ 1))).continuous).sub
      (EuclideanSpace.proj (⟨0, 0⟩ : StateCoord (fun _ : Fin 2 ↦ 1))).continuous).abs
    (Real.continuous_exp.comp
      ((EuclideanSpace.proj (⟨0, 0⟩ : StateCoord (fun _ : Fin 2 ↦ 1))).continuous.pow 2).neg)
  have hAΩ : net.agreementManifold orient ⊆ Ω := fun y hy ↦ by
    have h0 : y ⟨1, 0⟩ - y ⟨0, 0⟩ = 0 := by
      rw [← hF y, (net.mem_agreementManifold_iff orient y).mp hy]; rfl
    change |y ⟨1, 0⟩ - y ⟨0, 0⟩| < Real.exp (-(y ⟨0, 0⟩ ^ 2)); rw [h0, abs_zero]
    exact Real.exp_pos _
  refine ⟨hAn, h0Mem, ⟨hΩ_open, hAΩ, 1, fun y _ ↦ hrk y⟩, fun y _ ↦ hadmAll y,
    fun ρ hρ ↦ ⟨?_, ?_⟩⟩
  · intro hcl
    let s : ℝ := 1 / ρ + 1
    have h1 : 1 / ρ < s := by dsimp only [s]; linarith
    have hs1 : 1 ≤ s := by dsimp only [s]; linarith [one_div_pos.mpr hρ]
    have hs_sq : 1 / ρ < s ^ 2 := by nlinarith
    have hexp_le : (1 / 2 : ℝ) * (Real.exp (-(s ^ 2))) ^ 2 ≤ ρ := by
      have hdiv : 1 / (2 * ρ) < 1 / ρ := by rw [div_lt_div_iff₀ (by positivity) hρ]; linarith
      have hbound : 1 / (2 * ρ) ≤ Real.exp (2 * s ^ 2) := by
        linarith [Real.add_one_le_exp (2 * s ^ 2), one_div_pos.mpr hρ]
      rw [show (Real.exp (-(s ^ 2))) ^ 2 = (Real.exp (2 * s ^ 2))⁻¹ by
        rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; push_cast; ring]
      linarith [(inv_le_comm₀ (Real.exp_pos _) (by positivity : (0 : ℝ) < 2 * ρ)).mpr
        (by simpa [one_div] using hbound)]
    let y : EuclideanSpace ℝ (StateCoord (fun _ : Fin 2 ↦ 1)) :=
      WithLp.toLp 2 fun ik ↦ if ik.1 = 0 then s else s + Real.exp (-(s ^ 2))
    let ySeq : ℕ → EuclideanSpace ℝ (StateCoord (fun _ : Fin 2 ↦ 1)) := fun k ↦ WithLp.toLp 2
      fun ik ↦ if ik.1 = 0 then s else s + (1 - 1 / ((k : ℝ) + 2)) * Real.exp (-(s ^ 2))
    have hySeq_mem (k : ℕ) : ySeq k ∈ net.sublevelEdgeSet orient Ω ρ := by
      have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hk_lt : 1 - 1 / ((k : ℝ) + 2) < 1 := by linarith [one_div_pos.mpr hk_pos]
      have hk_nn : 0 ≤ 1 - 1 / ((k : ℝ) + 2) := by
        linarith [(div_le_one hk_pos).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k] :
          (1 : ℝ) ≤ (k : ℝ) + 2)]
      have hd : ySeq k ⟨1, 0⟩ - ySeq k ⟨0, 0⟩ = (1 - 1 / ((k : ℝ) + 2)) * Real.exp (-(s ^ 2)) := by
        simp [ySeq]
      refine ⟨?_, ?_⟩
      · change |ySeq k ⟨1, 0⟩ - ySeq k ⟨0, 0⟩| < Real.exp (-(ySeq k ⟨0, 0⟩ ^ 2))
        rw [hd, abs_of_nonneg (mul_nonneg hk_nn (Real.exp_pos _).le)]
        simpa [ySeq] using mul_lt_of_lt_one_left (Real.exp_pos (-(s ^ 2))) hk_lt
      · rw [hVe, hd, mul_pow]
        have hsq : (1 - 1 / ((k : ℝ) + 2)) ^ 2 ≤ 1 := by nlinarith
        linarith [mul_le_of_le_one_left (sq_nonneg (Real.exp (-(s ^ 2)))) hsq]
    have h0 : Filter.Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 2)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
    have hy_lim : Filter.Tendsto ySeq Filter.atTop (nhds y) := twoAgent_tendsto tendsto_const_nhds
      (by simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub h0).mul
        (tendsto_const_nhds (x := Real.exp (-(s ^ 2))))).const_add s)
    have hyΩ : y ∈ Ω := hcl (mem_closure_of_tendsto hy_lim (Filter.Eventually.of_forall hySeq_mem))
    change |y ⟨1, 0⟩ - y ⟨0, 0⟩| < Real.exp (-(y ⟨0, 0⟩ ^ 2)) at hyΩ
    simp [y, abs_of_pos (Real.exp_pos _)] at hyΩ
  · let c : ℝ := min (1 / 2) ρ
    have hc_pos : 0 < c := lt_min (by norm_num) hρ
    have hc_half : c ≤ 1 / 2 := min_le_left _ _; have hc_ρ : c ≤ ρ := min_le_right _ _
    let x : ℝ → EuclideanSpace ℝ (StateCoord (fun _ : Fin 2 ↦ 1)) := fun t ↦ WithLp.toLp 2 fun ik ↦
      if ik.1 = 0 then t + (c / 2) * (1 - Real.exp (-t)) else t + (c / 2) * (1 + Real.exp (-t))
    have hx_diff (t : ℝ) : x t ⟨1, 0⟩ - x t ⟨0, 0⟩ = c * Real.exp (-t) := by simp [x]; ring
    have hx_traj : net.IsTrajectoryOn x (fun t ↦ net.modelController orient (x t)) Set.univ := by
      rw [isTrajectoryOn_iff_agent]; intro t _ i; rw [hmc (x t)]
      have hexp_d : HasDerivAt (fun τ ↦ Real.exp (-τ)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_neg t).exp
      have hd (sg : ℝ) : HasDerivAt (fun τ ↦ τ + (c / 2) * (1 + sg * Real.exp (-τ)))
          (1 - sg * (c / 2) * Real.exp (-t)) t := by
        convert (hasDerivAt_id t).add (((hasDerivAt_const t (1 : ℝ)).add
          (hexp_d.const_mul sg)).const_mul (c / 2)) using 1; · funext τ; simp
        · ring
      rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
      · convert hasDerivAt_constLp1 (hd (-1)) using 1
        · ext τ k; obtain rfl := Fin.eq_zero k; simp only [x, agentState_apply, ↓reduceIte]; ring
        · ext k; obtain rfl := Fin.eq_zero k; simp [net, hx_diff, agentInput_apply]; ring
      · convert hasDerivAt_constLp1 (hd 1) using 1
        · ext τ k; obtain rfl := Fin.eq_zero k; simp [x]
        · ext k; obtain rfl := Fin.eq_zero k; simp [net, hx_diff, agentInput_apply]; ring
    have hx0_mem : x 0 ∈ net.sublevelEdgeSet orient Ω ρ := by
      refine ⟨?_, by rw [hVe, hx_diff 0, neg_zero, Real.exp_zero, mul_one]; nlinarith⟩
      change |x 0 ⟨1, 0⟩ - x 0 ⟨0, 0⟩| < Real.exp (-(x 0 ⟨0, 0⟩ ^ 2))
      rw [hx_diff 0, neg_zero, Real.exp_zero, mul_one, abs_of_pos hc_pos]
      simp only [x, ↓reduceIte, neg_zero, Real.exp_zero, sub_self, mul_zero, add_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; linarith
    let T : ℝ := max 2 (1 / c + 1)
    have hT2 : 2 ≤ T := le_max_left _ _; have hTc : 1 / c + 1 ≤ T := le_max_right _ _
    have hxT_notΩ : x T ∉ Ω := by
      change ¬ (|x T ⟨1, 0⟩ - x T ⟨0, 0⟩| < Real.exp (-(x T ⟨0, 0⟩ ^ 2)))
      rw [hx_diff T, abs_of_pos (mul_pos hc_pos (Real.exp_pos _)), not_lt]
      have hx0_ge : T ≤ x T ⟨0, 0⟩ := by
        simp only [x, ↓reduceIte]; nlinarith [Real.exp_le_one_iff.mpr (show -T ≤ 0 by linarith)]
      have hexp1 : Real.exp (-(x T ⟨0, 0⟩ ^ 2)) ≤ Real.exp (-(T ^ 2)) :=
        Real.exp_le_exp.mpr (neg_le_neg (by nlinarith))
      have hexp2 : 1 / c < Real.exp (T ^ 2 - T) := by
        have hTquad : 1 / c < T ^ 2 - T := by nlinarith
        linarith [Real.add_one_le_exp (T ^ 2 - T)]
      have hmul := mul_lt_mul_of_pos_right hexp2 (mul_pos hc_pos (Real.exp_pos (-(T ^ 2))))
      rw [show (1 / c) * (c * Real.exp (-(T ^ 2))) = Real.exp (-(T ^ 2)) by
        field_simp [hc_pos.ne'], show Real.exp (T ^ 2 - T) * (c * Real.exp (-(T ^ 2))) =
        c * Real.exp (-T) by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring] at hmul
      linarith
    exact ⟨x, twoAgent_continuous (by fun_prop) (by fun_prop), hx_traj, hx0_mem, T, by linarith,
      hxT_notΩ, fun h ↦ hxT_notΩ h.1⟩

/-- **Non-degenerate witness for `exists_forwardInvariant_sublevelEdgeSet_of_isCompact`**:
2-agent real-analytic network (`f_i = 0`, `G_i = 1`, `h_0(s) = (s, 0)`, `h_1(s) = (0, s)`) with
compact `\mathcal{A} = \{0\}` and non-constant closed-loop trajectory `x(t) = (e^{-t}, e^{-t})`
remaining in the forward-invariant sublevel set `\Omega_{0,\rho}` and converging to `0`. -/
theorem exists_forwardInvariant_sublevelEdgeSet_witness :
    let net : ControlAffineNetwork (Fin 2) (fun _ ↦ 1) (fun _ ↦ 1) 2 :=
      { drift := fun _ _ ↦ 0, inputMat := fun _ _ ↦ 1
        outputMap := fun i xi ↦
          if i = 0 then WithLp.toLp 2 ![xi 0, 0] else WithLp.toLp 2 ![0, xi 0] }
    let orient := remark3CounterexampleOrientation
    let x : ℝ → EuclideanSpace ℝ (StateCoord (fun _ : Fin 2 ↦ 1)) := fun t ↦
      WithLp.toLp 2 fun _ ↦ Real.exp (-t)
    net.IsAnalytic ∧ net.HasConstantRankNeighborhood orient Set.univ ∧
      net.IsExactlyAdmissibleOn orient Set.univ ∧ net.agreementManifold orient = {0} ∧
      IsCompact (net.agreementManifold orient) ∧
      net.IsTrajectoryOn x (fun t ↦ net.modelController orient (x t)) Set.univ ∧
      (∃ Ω₀ ρ t₀, IsOpen Ω₀ ∧ net.agreementManifold orient ⊆ Ω₀ ∧ closure Ω₀ ⊆ Set.univ ∧ 0 < ρ ∧
        (∀ y ∈ net.agreementManifold orient, net.sublevelEdgeSet orient Ω₀ ρ ∈ nhds y) ∧
        closure (net.sublevelEdgeSet orient Ω₀ ρ) ⊆ Ω₀ ∧ x t₀ ∈ net.sublevelEdgeSet orient Ω₀ ρ ∧
        (∀ t ∈ Set.Ici t₀, x t ∈ net.sublevelEdgeSet orient Ω₀ ρ) ∧ x t₀ ≠ x (t₀ + 1)) ∧
      Filter.Tendsto x Filter.atTop (nhds 0) := by
  let net : ControlAffineNetwork (Fin 2) (fun _ ↦ 1) (fun _ ↦ 1) 2 :=
    { drift := fun _ _ ↦ 0, inputMat := fun _ _ ↦ 1
      outputMap := fun i xi ↦
        if i = 0 then WithLp.toLp 2 ![xi 0, 0] else WithLp.toLp 2 ![0, xi 0] }
  let orient := remark3CounterexampleOrientation
  let x : ℝ → EuclideanSpace ℝ (StateCoord (fun _ : Fin 2 ↦ 1)) :=
    fun t ↦ WithLp.toLp 2 fun _ ↦ Real.exp (-t)
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let L0 := p0.smulRight (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))
  let L1 := p0.smulRight (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2))
  have hout0 : net.outputMap 0 = L0 := by
    funext xi; ext k; rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1) with rfl | rfl <;>
      simp [net, L0, p0]
  have hout1 : net.outputMap 1 = L1 := by
    funext xi; ext k; rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1) with rfl | rfl <;>
      simp [net, L1, p0]
  have hAn : net.IsAnalytic := (ControlAffineNetwork.isAnalytic_iff_entrywise net).mpr
    ⟨fun _ ↦ analyticOnNhd_const, fun _ _ _ ↦ analyticOnNhd_const, fun i ↦ by
      rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
      · rw [hout0]; exact L0.analyticOnNhd Set.univ
      · rw [hout1]; exact L1.analyticOnNhd Set.univ⟩
  have hF (y : EuclideanSpace ℝ (StateCoord (fun _ : Fin 2 ↦ 1))) :
      net.edgeMap orient y ((), 0) = -y ⟨0, 0⟩ ∧ net.edgeMap orient y ((), 1) = y ⟨1, 0⟩ := by
    have hsrc : orient.src () = 0 := rfl; have htgt : orient.tgt () = 1 := rfl
    constructor <;> (rw [edgeMap_apply, htgt, hsrc]; simp [net])
  have hA_eq : net.agreementManifold orient = {0} := by
    ext y; rw [mem_agreementManifold_iff, Set.mem_singleton_iff]
    refine ⟨fun h0 ↦ ?_, fun h0 ↦ by
      subst h0; ext ⟨e, k⟩; obtain rfl : e = () := rfl
      rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1) with rfl | rfl
      · rw [(hF 0).1]; simp
      · rw [(hF 0).2]; rfl⟩
    have h00 := congr_arg (fun z : EuclideanSpace ℝ (EdgeOutCoord Unit 2) ↦ z ((), 0)) h0
    have h01 := congr_arg (fun z : EuclideanSpace ℝ (EdgeOutCoord Unit 2) ↦ z ((), 1)) h0
    rw [(hF y).1] at h00; rw [(hF y).2] at h01
    ext ⟨i, k⟩; obtain rfl := Fin.eq_zero k
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
    · simp only [PiLp.zero_apply] at h00 ⊢; linarith
    · exact h01
  have hJ (y v : EuclideanSpace ℝ (StateCoord (fun _ : Fin 2 ↦ 1))) :
      euclidLin (net.edgeJacobian orient y) v ((), 0) = -v ⟨0, 0⟩ ∧
      euclidLin (net.edgeJacobian orient y) v ((), 1) = v ⟨1, 0⟩ := by
    have hsrc : orient.incidenceMatrix 0 () = -1 := orient.incidenceMatrix_src ()
    have htgt : orient.incidenceMatrix 1 () = 1 := orient.incidenceMatrix_tgt ()
    have hf0 : fderiv ℝ (net.outputMap 0) (agentState y 0) = L0 := hout0 ▸ L0.hasFDerivAt.fderiv
    have hf1 : fderiv ℝ (net.outputMap 1) (agentState y 1) = L1 := hout1 ▸ L1.hasFDerivAt.fderiv
    rw [net.edgeJacobian_eq_mul orient (hAn.differentiableOutputAt y)]
    constructor <;>
    · simp only [euclidLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sigma, Fin.sum_univ_two,
        Fin.sum_univ_one, Matrix.mul_apply, Fintype.sum_prod_type,
        GraphOrientation.edgeDisagreementMat_apply, hsrc, htgt]
      simp [agentOutputJacobian_apply, hf0, hf1, L0, L1, p0]
  have htop (y) : net.edgeTangentSubspace orient y = ⊤ := eq_top_iff.mpr fun w _ ↦ by
    let v : EuclideanSpace ℝ (StateCoord (fun _ : Fin 2 ↦ 1)) :=
      WithLp.toLp 2 fun ik ↦ if ik.1 = 0 then -w ((), 0) else w ((), 1)
    refine ⟨v, ?_⟩; ext ⟨e, k⟩; obtain rfl : e = () := rfl
    rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1) with rfl | rfl <;>
      [rw [(hJ y v).1]; rw [(hJ y v).2]] <;> simp [v]
  have hCr : net.HasConstantRankNeighborhood orient Set.univ :=
    ⟨isOpen_univ, Set.subset_univ _, 2, fun y _ ↦ by
      rw [rank_eq_finrank_range_euclidLin, ← edgeTangentSubspace_def, htop y, finrank_top]; simp⟩
  have hAmat (y) := twoAgent_liftMatrix_eq_of_one net (fun _ _ ↦ rfl) y
  have hadm : net.IsExactlyAdmissibleOn orient Set.univ := fun y _ ↦
    (net.isExactlyAdmissibleAt_iff_rank_eq orient y).mpr (by rw [hAmat])
  have hmc (y) : net.modelController orient y = -y := by
    have hfeas (w : EuclideanSpace ℝ (InputCoord (fun _ : Fin 2 ↦ 1))) :
        net.IsFeasibleLift orient y w ↔ w = -y := by
      rw [isFeasibleLift_iff, liftRhs_def, desiredEdgeVelocity_def,
        show net.stackedDrift y = 0 by ext ⟨j, k⟩; simp [net], map_zero, sub_zero,
        (net.euclidLin_edgeOrthProjector_eq_self_iff orient y _).mpr (htop y ▸ Submodule.mem_top),
        hAmat]
      refine ⟨fun h ↦ ?_, fun h ↦ by
        subst h; ext ⟨e, k⟩; obtain rfl : e = () := rfl
        rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1) with rfl | rfl
        · rw [(hJ y (-y)).1, PiLp.neg_apply, PiLp.neg_apply, (hF y).1]
        · rw [(hJ y (-y)).2, PiLp.neg_apply, PiLp.neg_apply, (hF y).2]⟩
      have h0 := congr_arg (fun z : EuclideanSpace ℝ (EdgeOutCoord Unit 2) ↦ z ((), 0)) h
      have h1 := congr_arg (fun z : EuclideanSpace ℝ (EdgeOutCoord Unit 2) ↦ z ((), 1)) h
      rw [(hJ y w).1, PiLp.neg_apply, (hF y).1] at h0
      rw [(hJ y w).2, PiLp.neg_apply, (hF y).2] at h1
      ext ⟨i, k⟩; obtain rfl := Fin.eq_zero k
      rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
      · simp only [PiLp.neg_apply]; linarith
      · exact h1
    exact twoAgent_modelController_of_min (hadm y trivial) ((hfeas (-y)).mpr rfl)
      fun w hw ↦ by rw [(hfeas w).mp hw]
  have htraj : net.IsTrajectoryOn x (fun t ↦ net.modelController orient (x t)) Set.univ := by
    rw [isTrajectoryOn_iff_agent]; intro t _ i; rw [hmc (x t)]
    convert hasDerivAt_constLp1 (by simpa using (hasDerivAt_neg t).exp :
        HasDerivAt (fun τ ↦ Real.exp (-τ)) (-Real.exp (-t)) t) using 1
    · ext τ k; obtain rfl := Fin.eq_zero k; simp [x]
    · ext k; obtain rfl := Fin.eq_zero k; simp [net, x, agentInput_apply]
  have hlim : Filter.Tendsto x Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-t)) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot
    convert twoAgent_tendsto h0 h0 using 1
    · ext t ⟨i, k⟩; simp [x]
    · congr 1; ext ⟨i, k⟩; simp
  have hx_cont : Continuous x := by
    simpa [x] using twoAgent_continuous (f₀ := fun t : ℝ ↦ Real.exp (-t))
      (f₁ := fun t : ℝ ↦ Real.exp (-t)) (by fun_prop) (by fun_prop)
  obtain ⟨Ω₀, ρ, hΩ₀, hAΩ₀, hclΩ₀, _, hρ, hnhds, hcl_sub, hinv⟩ :=
    net.exists_forwardInvariant_sublevelEdgeSet_of_isCompact orient hAn hCr hadm
      (hA_eq ▸ isCompact_singleton)
  obtain ⟨t₀, ht₀⟩ := Filter.eventually_atTop.mp
    (hlim.eventually (hnhds 0 (hA_eq ▸ Set.mem_singleton 0)))
  have hne : x t₀ ≠ x (t₀ + 1) := fun h ↦ by
    have hval := congr_arg (fun v : EuclideanSpace ℝ (StateCoord (fun _ : Fin 2 ↦ 1)) ↦ v ⟨0, 0⟩) h
    simp only [x, Real.exp_eq_exp] at hval; linarith
  exact ⟨hAn, hCr, hadm, hA_eq, hA_eq ▸ isCompact_singleton, htraj,
    ⟨Ω₀, ρ, t₀, hΩ₀, hAΩ₀, hclΩ₀, hρ, hnhds, hcl_sub, ht₀ t₀ le_rfl,
      hinv hx_cont.continuousOn (ht₀ t₀ le_rfl) (fun t _ ↦ htraj t trivial), hne⟩, hlim⟩

end CounterexampleAndWitness
end ControlAffineNetwork
end Papers.arxiv_2603_17129
