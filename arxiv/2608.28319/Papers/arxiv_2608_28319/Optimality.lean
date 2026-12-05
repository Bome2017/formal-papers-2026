module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amos Uderzo, "First-order approximations of
   multifunctions defined implicitly by "split" feasibility problems with applications to
   optimization", arXiv:2608.28319, https://arxiv.org/abs/2608.28319. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_28319.Approximations
public import Papers.arxiv_2608_28319.SplitFeasibility
public import PaperLib.Optimization.VariationalAnalysis.RobinsonUrsescu
public import Mathlib.Analysis.Normed.Lp.lpSpace
import PaperLib.Analysis.Convex.FenchelRockafellar
import PaperLib.Optimization.VariationalAnalysis.VariationalPrinciple
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

/-!
# Optimality Conditions for Mathematical Programs with Split Feasibility Constraints

Formalization of Section 4 of Amos Uderzo's paper *"First-order approximations of multifunctions
defined implicitly by 'split' feasibility problems with applications to optimization"*
(`arXiv:2608.28319`), together with supporting counterexamples and non-vacuity witnesses:

1. **Problem `(MPSFC)` (`IsLocalSolMPSFC`)**: local solutions `(pBar, xBar)` to minimizing an
   objective `ϑ : P × X → ℝ` over `SetValuedMap.graph (solutionMap A C Q)`.
2. **Exact penalization necessary condition (`exactPenalization_localMin`)**: under standing
   assumptions `(a₁)`, dual regularity (`DRC`) with
   `ENNReal.ofReal c ≤ dualRegTau A C Q pBar xBar δ`, and local Lipschitz continuity of `ϑ` with
   constant `lϑ`, `(pBar, xBar)` is an unconstrained local minimizer of
   `(p, x) ↦ ϑ (p, x) + lam * meritFun A C Q p x` for every `lam ≥ c⁻¹ * lϑ` (proved directly via
   Ekeland's variational principle without requiring continuity of `p ↦ A p xBar`).
3. **Graphical necessary optimality condition (`graphicalOptCond_no_closure`,
   `graphicalOptCond`)**: for closed convex multifunctions `C, Q`, a surjective bounded linear
   operator `A : X →L[ℝ] Y`, and Robinson-type interior qualification
   `(0, 0) ∈ interior (graph C - graph (preimageComp A Q))`, every Fréchet upper subgradient
   `wStar ∈ frechetUpperSubdiff (fun z ↦ (ϑ z : EReal)) (pBar, xBar)` satisfies
   `-wStar ∈ polarCone (graph (graphicalDeriv C pBar xBar)) +
   adjointCLM (prodLiftOp A) '' polarCone (graph (graphicalDeriv Q pBar (A xBar)))` (and hence
   also lies in its norm closure).
4. **Repaired componentwise necessary optimality condition (`dualSplitSupport`,
   `componentwiseOptCond`)**: under the directional qualification conditions `(iv₁)` or `(iv₂)`,
   every `wStar = (uStar, vStar) ∈ frechetUpperSubdiff (fun z ↦ (ϑ z : EReal)) (pBar, xBar)`
   satisfies
   `-uStar ∈ TauCeti.subdifferential (evalPairing P) (-dualSplitSupport A C Q pBar xBar vStar) 0`.
5. **Counterexamples and non-vacuity witnesses**:
   - `counterexample_dconecalrule_norm_closure` on `ℓ¹(ℕ, ℝ)` showing norm closure fails in the
     polar preimage intersection formula in non-reflexive Banach spaces;
   - `counterexample_optcon2_primal_infconv` on `ℝ` showing the literal primal infimal
     convolution formula collapses to `⊥` with empty subdifferential whereas `componentwiseOptCond`
     holds;
   - `nonvacuity_mpsfc_witness` exhibiting a concrete 1D problem where all optimality conditions
     and `SatisfiesDRC` apply simultaneously with nontrivial `wStar ≠ 0`.

All declarations are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2608_28319

open Filter Metric Set Topology VariationalAnalysis
open scoped ENNReal NNReal Pointwise

public section

/-! ### 1. Local Solutions to `(MPSFC)` -/

/-- A pair `(pBar, xBar) : P × X` is a local solution to the mathematical program with split
feasibility constraints `(MPSFC)` if `(pBar, xBar) ∈ SetValuedMap.graph (solutionMap A C Q)`
and `(pBar, xBar)` is a local minimizer of `ϑ` on `SetValuedMap.graph (solutionMap A C Q)`. -/
@[expose] def IsLocalSolMPSFC {P X Y : Type*}
    [TopologicalSpace P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : P → (X →L[ℝ] Y)) (C : P → Set X) (Q : P → Set Y)
    (ϑ : P × X → ℝ) (pBar : P) (xBar : X) : Prop :=
  (pBar, xBar) ∈ SetValuedMap.graph (solutionMap A C Q) ∧
    IsLocalMinOn ϑ (SetValuedMap.graph (solutionMap A C Q)) (pBar, xBar)

/-- Definitional unfolding of `IsLocalSolMPSFC`. -/
theorem isLocalSolMPSFC_def {P X Y : Type*}
    [TopologicalSpace P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : P → (X →L[ℝ] Y)) (C : P → Set X) (Q : P → Set Y)
    (ϑ : P × X → ℝ) (pBar : P) (xBar : X) :
    IsLocalSolMPSFC A C Q ϑ pBar xBar =
      ((pBar, xBar) ∈ SetValuedMap.graph (solutionMap A C Q) ∧
        IsLocalMinOn ϑ (SetValuedMap.graph (solutionMap A C Q)) (pBar, xBar)) := rfl

/-- Logical characterization of `IsLocalSolMPSFC`. -/
@[simp, grind =]
theorem isLocalSolMPSFC_iff {P X Y : Type*}
    [TopologicalSpace P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : P → (X →L[ℝ] Y)} {C : P → Set X} {Q : P → Set Y}
    {ϑ : P × X → ℝ} {pBar : P} {xBar : X} :
    IsLocalSolMPSFC A C Q ϑ pBar xBar ↔
      (pBar, xBar) ∈ SetValuedMap.graph (solutionMap A C Q) ∧
        IsLocalMinOn ϑ (SetValuedMap.graph (solutionMap A C Q)) (pBar, xBar) := Iff.rfl

/-! ### 2. Exact Penalization Necessary Optimality Condition -/

private theorem convexOn_infDist_univ_opt {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hSne : S.Nonempty) (hS : Convex ℝ S) :
    ConvexOn ℝ Set.univ (fun z : E ↦ Metric.infDist z S) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  rw [smul_eq_mul, smul_eq_mul]
  have hle_uv : ∀ u ∈ S, ∀ v ∈ S,
      Metric.infDist (a • x + b • y) S ≤ a * dist x u + b * dist y v := fun u hu v hv ↦ by
    calc Metric.infDist (a • x + b • y) S
        ≤ dist (a • x + b • y) (a • u + b • v) :=
          Metric.infDist_le_dist_of_mem (hS hu hv ha hb hab)
      _ = ‖a • (x - u) + b • (y - v)‖ := by rw [dist_eq_norm]; congr 1; module
      _ ≤ ‖a • (x - u)‖ + ‖b • (y - v)‖ := norm_add_le _ _
      _ = a * dist x u + b * dist y v := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
            dist_eq_norm, dist_eq_norm]
  rcases hSne with ⟨s₀, hs₀⟩
  let _ : Nonempty S := ⟨⟨s₀, hs₀⟩⟩
  have h1 : ∀ u ∈ S, Metric.infDist (a • x + b • y) S - a * dist x u ≤
      b * Metric.infDist y S := fun u hu ↦ by
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have h0 : Metric.infDist (a • x + (0 : ℝ) • y) S ≤ a * dist x u := by
        simpa using hle_uv u hu s₀ hs₀
      linarith
    · rw [mul_comm b, ← div_le_iff₀ hb_pos, Metric.infDist_eq_iInf (x := y)]
      refine le_ciInf fun v ↦ ?_
      rw [div_le_iff₀ hb_pos]
      linarith [hle_uv u hu v.1 v.2, mul_comm b (dist y v.1)]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simpa using h1 s₀ hs₀
  · have h2 : (Metric.infDist (a • x + b • y) S - b * Metric.infDist y S) / a ≤
        Metric.infDist x S := by
      rw [Metric.infDist_eq_iInf (x := x)]
      refine le_ciInf fun u ↦ ?_
      rw [div_le_iff₀ ha_pos]
      linarith [h1 u.1 u.2, mul_comm a (dist x u.1)]
    rw [div_le_iff₀ ha_pos] at h2; linarith

private theorem subdiff_infDist_normal_and_norm_opt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hSne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    {z₀ : E} {ξ : StrongDual ℝ E}
    (hξ : ξ ∈ TauCeti.subdifferential (topDualPairing ℝ E).flip
      (fun z ↦ (Metric.infDist z S : EReal)) z₀) :
    ξ ∈ frechetNormalCone (closedThickening S (Metric.infDist z₀ S)) z₀ ∧
      ‖ξ‖ ≤ 1 ∧ (z₀ ∉ S → ‖ξ‖ = 1) := by
  have hsub : ∀ z : E, Metric.infDist z₀ S + ξ (z - z₀) ≤ Metric.infDist z S := fun z ↦ by
    have h1 := TauCeti.add_le_of_mem_subdifferential (topDualPairing ℝ E).flip
      (f := fun w ↦ (Metric.infDist w S : EReal)) hξ z
    rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h1; exact h1
  have hnormal : ξ ∈ frechetNormalCone (closedThickening S (Metric.infDist z₀ S)) z₀ := by
    rw [mem_frechetNormalCone_iff_of_convex
      (convex_closedThickening hSne hS_conv _) (mem_closedThickening_self S z₀)]
    intro y hy; rw [mem_closedThickening_iff] at hy; linarith [hsub y]
  have hnorm_le : ‖ξ‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound ξ zero_le_one fun v ↦ ?_
    rw [one_mul, Real.norm_eq_abs, abs_le]
    have hpos : ξ v ≤ ‖v‖ := by
      have h1 := hsub (z₀ + v); rw [add_sub_cancel_left] at h1
      have h2 : Metric.infDist (z₀ + v) S ≤ Metric.infDist z₀ S + dist (z₀ + v) z₀ :=
        Metric.infDist_le_infDist_add_dist
      rw [dist_eq_norm, add_sub_cancel_left] at h2; linarith
    have hneg : -‖v‖ ≤ ξ v := by
      have h1 := hsub (z₀ + (-v)); rw [add_sub_cancel_left, map_neg] at h1
      have h2 : Metric.infDist (z₀ + (-v)) S ≤ Metric.infDist z₀ S + dist (z₀ + (-v)) z₀ :=
        Metric.infDist_le_infDist_add_dist
      rw [dist_eq_norm, add_sub_cancel_left, norm_neg] at h2; linarith
    exact ⟨hneg, hpos⟩
  refine ⟨hnormal, hnorm_le, fun hz₀ ↦ le_antisymm hnorm_le ?_⟩
  have hd_pos : 0 < Metric.infDist z₀ S := (hS_closed.notMem_iff_infDist_pos hSne).mp hz₀
  have h6 : Metric.infDist z₀ S ≤ ‖ξ‖ * Metric.infDist z₀ S :=
    le_of_forall_pos_le_add fun ε' hε' ↦ by
      rcases (Metric.infDist_lt_iff hSne).mp (lt_add_of_pos_right _ hε') with ⟨y', hy'S, hydist'⟩
      have h1' := hsub y'; rw [Metric.infDist_zero_of_mem hy'S] at h1'
      have h2' : Metric.infDist z₀ S ≤ ξ (z₀ - y') := by
        have : ξ (z₀ - y') = -ξ (y' - z₀) := by rw [← map_neg, neg_sub]
        linarith
      have h3' : ξ (z₀ - y') ≤ ‖ξ‖ * ‖z₀ - y'‖ :=
        (Real.le_norm_self _).trans (ξ.le_opNorm (z₀ - y'))
      rw [← dist_eq_norm] at h3'
      have h4' : ‖ξ‖ * dist z₀ y' ≤ ‖ξ‖ * (Metric.infDist z₀ S + ε') :=
        mul_le_mul_of_nonneg_left hydist'.le (norm_nonneg ξ)
      nlinarith [norm_nonneg ξ, hε'.le]
  exact (le_mul_iff_one_le_left hd_pos).mp h6

private theorem convex_epigraph_coe_of_convexOn {E : Type*}
    [AddCommMonoid E] [Module ℝ E] {φ : E → ℝ}
    (hφ : ConvexOn ℝ Set.univ φ) :
    Convex ℝ {q : E × ℝ | (φ q.1 : EReal) ≤ q.2} := by
  rintro ⟨x₁, r₁⟩ hr₁ ⟨x₂, r₂⟩ hr₂ a b ha hb hab
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mem_ofPred_eq,
    EReal.coe_le_coe_iff] at hr₁ hr₂ ⊢
  have hcx := hφ.2 (mem_univ x₁) (mem_univ x₂) ha hb hab
  simp only [smul_eq_mul] at hcx
  nlinarith

private theorem ekeland_contradiction_opt {P X Y : Type*}
    [NormedAddCommGroup P] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : P → (X →L[ℝ] Y)} {C : P → Set X} {Q : P → Set Y}
    (hdata : IsSplitFeasibleData C Q)
    {pBar : P} {xBar : X} {δ : ℝ} {p : P} (hp : p ∈ Metric.ball pBar δ)
    {xHat : X} (hxHat_ball : xHat ∈ Metric.ball xBar δ)
    (hxHat_pos : 0 < meritFun A C Q p xHat) {γ : ℝ} (hγ_pos : 0 < γ)
    (hmin : ∀ z : X, z ≠ xHat →
      meritFun A C Q p xHat < meritFun A C Q p z + γ * dist z xHat) :
    dualRegTau A C Q pBar xBar δ ≤ ENNReal.ofReal γ := by
  let f : X → EReal := fun z ↦ (Metric.infDist z (C p) : EReal)
  let g : Y → EReal := fun w ↦ (Metric.infDist w (Q p) : EReal)
  let h : X → EReal := fun z ↦ ((γ * ‖z - xHat‖ : ℝ) : EReal)
  have hf_on := convexOn_infDist_univ_opt (hdata.1 p).1 (hdata.1 p).2.2
  have hg_on := convexOn_infDist_univ_opt (hdata.2 p).1 (hdata.2 p).2.2
  have hh_on : ConvexOn ℝ Set.univ (fun z : X ↦ γ * ‖z - xHat‖) := by
    refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hlin : (a • x₁ + b • x₂) - xHat = a • (x₁ - xHat) + b • (x₂ - xHat) := by
      have h1 : xHat = (a + b) • xHat := by rw [hab, one_smul]
      conv_lhs => rw [h1]
      module
    have htri : ‖(a • x₁ + b • x₂) - xHat‖ ≤ a * ‖x₁ - xHat‖ + b * ‖x₂ - xHat‖ := by
      rw [hlin]
      calc ‖a • (x₁ - xHat) + b • (x₂ - xHat)‖
          ≤ ‖a • (x₁ - xHat)‖ + ‖b • (x₂ - xHat)‖ := norm_add_le _ _
        _ = a * ‖x₁ - xHat‖ + b * ‖x₂ - xHat‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    nlinarith
  have hfg_on :
      ConvexOn ℝ Set.univ (fun z : X ↦ Metric.infDist z (C p) + Metric.infDist (A p z) (Q p)) := by
    refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
    have hcx := hf_on.2 (mem_univ x₁) (mem_univ x₂) ha hb hab
    have hcy := hg_on.2 (mem_univ (A p x₁)) (mem_univ (A p x₂)) ha hb hab
    dsimp only at hcx hcy ⊢
    rw [map_add, map_smul, map_smul]; simp only [smul_eq_mul] at hcx hcy ⊢; nlinarith
  have hf_conv : Convex ℝ {q : X × ℝ | f q.1 ≤ q.2} := convex_epigraph_coe_of_convexOn hf_on
  have hg_conv : Convex ℝ {q : Y × ℝ | g q.1 ≤ q.2} := convex_epigraph_coe_of_convexOn hg_on
  have hh_conv : Convex ℝ {q : X × ℝ | h q.1 ≤ q.2} := convex_epigraph_coe_of_convexOn hh_on
  have hfg_conv : Convex ℝ {q : X × ℝ | (f q.1 + g (A p q.1)) ≤ q.2} := by
    simpa only [f, g, ← EReal.coe_add] using convex_epigraph_coe_of_convexOn hfg_on
  have hlocmin : IsLocalMin (fun z ↦ (f z + g (A p z)) + h z) xHat := by
    refine Filter.Eventually.of_forall fun z ↦ ?_
    rcases eq_or_ne z xHat with rfl | hne
    · exact le_rfl
    · simp only [f, g, h, ← EReal.coe_add, EReal.coe_le_coe_iff,
        sub_self, norm_zero, mul_zero, add_zero]
      have hlt := hmin z hne
      simp only [dist_eq_norm, meritFun_apply, meritAQ_apply, meritC_apply] at hlt; linarith
  have h0_fsub := zero_mem_frechetSubdiff_of_isLocalMin
    (by simp [f, g, h, ← EReal.coe_add]) (by simp [f, g, h, ← EReal.coe_add]) hlocmin
  have htot_conv : Convex ℝ {q : X × ℝ | ((f q.1 + g (A p q.1)) + h q.1) ≤ q.2} := by
    have htot_on : ConvexOn ℝ Set.univ
        (fun z : X ↦ (Metric.infDist z (C p) + Metric.infDist (A p z) (Q p)) + γ * ‖z - xHat‖) :=
      hfg_on.add hh_on
    simpa only [f, g, h, ← EReal.coe_add] using convex_epigraph_coe_of_convexOn htot_on
  rw [frechetSubdiff_eq_subdifferential_of_convex_epigraph htot_conv] at h0_fsub
  have hqual1 : ∃ x₀ : X, f x₀ + g (A p x₀) ≠ ⊤ ∧ h x₀ ≠ ⊤ ∧
      ∃ M : ℝ, ∀ᶠ w in 𝓝 x₀, h w ≤ M := by
    refine ⟨xHat, by simp [f, g, ← EReal.coe_add], by simp [h], (1 : ℝ), ?_⟩
    have hcont : Continuous (fun w : X ↦ γ * ‖w - xHat‖) :=
      continuous_const.mul (continuous_id.sub continuous_const).norm
    refine (hcont.continuousAt.eventually
      (isOpen_Iio.mem_nhds (by simp : (fun w : X ↦ γ * ‖w - xHat‖) xHat < 1))).mono fun w hw ↦ ?_
    exact EReal.coe_le_coe_iff.2 hw.le
  have hsum1 := TauCeti.subdifferential_add_eq hfg_conv hh_conv
    (fun z ↦ by simp [f, g, ← EReal.coe_add]) (fun z ↦ EReal.coe_ne_bot _) hqual1 xHat
  change (0 : StrongDual ℝ X) ∈
    TauCeti.subdifferential (topDualPairing ℝ X).flip
      ((fun z ↦ f z + g (A p z)) + h) xHat at h0_fsub
  rw [hsum1] at h0_fsub
  rcases Set.mem_add.mp h0_fsub with ⟨ξ₁, hξ₁, ξ₂, hξ₂, hξ_sum⟩
  have hqual2 : ∃ x₀ : X, f x₀ ≠ ⊤ ∧ g (A p x₀) ≠ ⊤ ∧
      ∃ M : ℝ, ∀ᶠ w in 𝓝 (A p x₀), g w ≤ M := by
    refine ⟨xHat, by simp [f], by simp [g], Metric.infDist (A p xHat) (Q p) + 1, ?_⟩
    exact ((Metric.continuous_infDist_pt (Q p)).continuousAt.eventually
      (isOpen_Iio.mem_nhds (lt_add_one _))).mono fun w hw ↦ EReal.coe_le_coe_iff.2 hw.le
  rw [TauCeti.subdifferential_add_comp_eq (A p) hf_conv hg_conv
    (fun z ↦ EReal.coe_ne_bot _) (fun w ↦ EReal.coe_ne_bot _) hqual2 xHat] at hξ₁
  rcases Set.mem_add.mp hξ₁ with ⟨xStarC, hxStarC, _, ⟨yStar, hyStar, rfl⟩, rfl⟩
  have hξ₂_norm : ‖ξ₂‖ ≤ γ := by
    refine ContinuousLinearMap.opNorm_le_bound ξ₂ hγ_pos.le fun v ↦ ?_
    have hbound : ∀ w : X, ξ₂ w ≤ γ * ‖w‖ := fun w ↦ by
      have h1 := TauCeti.add_le_of_mem_subdifferential (topDualPairing ℝ X).flip
        (f := h) hξ₂ (xHat + w)
      simp only [h, sub_self, norm_zero, mul_zero, add_sub_cancel_left, EReal.coe_zero,
        zero_add, EReal.coe_le_coe_iff] at h1
      exact h1
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, hbound v⟩
    have hneg := hbound (-v); rw [map_neg, norm_neg] at hneg; linarith
  have hadj_norm : ‖adjointCLM (A p) yStar + xStarC‖ ≤ γ := by
    have heq : adjointCLM (A p) yStar + xStarC = -ξ₂ := by
      ext v
      have h0v : (xStarC + yStar.comp (A p) + ξ₂) v = (0 : StrongDual ℝ X) v := by rw [hξ_sum]
      simp only [add_apply, ContinuousLinearMap.comp_apply, zero_apply, neg_apply] at h0v ⊢
      change yStar (A p v) + xStarC v = -ξ₂ v; linarith
    rw [heq, norm_neg]; exact hξ₂_norm
  obtain ⟨hxC_cone, hxC_le, hxC_eq⟩ :=
    subdiff_infDist_normal_and_norm_opt (hdata.1 p).1 (hdata.1 p).2.1 (hdata.1 p).2.2 hxStarC
  obtain ⟨hyQ_cone, hyQ_le, hyQ_eq⟩ :=
    subdiff_infDist_normal_and_norm_opt (hdata.2 p).1 (hdata.2 p).2.1 (hdata.2 p).2.2 hyStar
  rcases lt_or_eq_of_le (meritAQ_nonneg A Q p xHat) with hAQ_pos | hAQ_zero
  · have hy_notMem : A p xHat ∉ Q p :=
      ((hdata.2 p).2.1.notMem_iff_infDist_pos (hdata.2 p).1).mpr hAQ_pos
    refine (dualRegTau_le_dualRegTauAQ A C Q pBar xBar δ).trans ?_
    refine (csInf_le (OrderBot.bddBelow _) ?_).trans (ENNReal.ofReal_le_ofReal hadj_norm)
    exact ⟨p, xHat, yStar, xStarC, hAQ_pos, hp, hxHat_ball, hyQ_cone,
      hyQ_eq hy_notMem, hxC_cone, hxC_le, rfl⟩
  · have hAQ_zero' : meritAQ A Q p xHat = 0 := hAQ_zero.symm
    have hC_pos : 0 < meritC C p xHat := by
      rw [meritFun_apply, hAQ_zero', zero_add] at hxHat_pos; exact hxHat_pos
    have hx_notMem : xHat ∉ C p :=
      ((hdata.1 p).2.1.notMem_iff_infDist_pos (hdata.1 p).1).mpr hC_pos
    have hyQ_cone0 : yStar ∈ frechetNormalCone (Q p) (A p xHat) := by
      rw [meritAQ_apply] at hAQ_zero'
      rwa [hAQ_zero', closedThickening_zero_of_isClosed (hdata.2 p).2.1 (hdata.2 p).1] at hyQ_cone
    refine (dualRegTau_le_dualRegTauC A C Q pBar xBar δ).trans ?_
    refine (csInf_le (OrderBot.bddBelow _) ?_).trans (ENNReal.ofReal_le_ofReal hadj_norm)
    exact ⟨p, xHat, yStar, xStarC, hAQ_zero', hC_pos, hp, hxHat_ball, hyQ_cone0,
      hyQ_le, hxC_cone, hxC_eq hx_notMem, rfl⟩

private theorem exists_sol_dist_le_of_meritFun_lt {P X Y : Type*}
    [NormedAddCommGroup P] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : P → (X →L[ℝ] Y)} {C : P → Set X} {Q : P → Set Y}
    (hdata : IsSplitFeasibleData C Q)
    {pBar : P} {xBar : X} {δ r c' : ℝ}
    (hr_δ : r ≤ δ / 4) (hc' : 0 < c')
    (hc'_lt : ENNReal.ofReal c' < dualRegTau A C Q pBar xBar δ)
    {p : P} {x : X} (hpx : (p, x) ∈ Metric.closedBall (pBar, xBar) (r / 2))
    (hpos : 0 < meritFun A C Q p x) (hlt : meritFun A C Q p x < c' * (r / 2)) :
    ∃ xHat ∈ solutionMap A C Q p, dist xHat x ≤ meritFun A C Q p x / c' := by
  let ρ : ℝ := meritFun A C Q p x / c'
  have hρ_pos : 0 < ρ := div_pos hpos hc'
  have hρ_lt : ρ < r / 2 := (div_lt_iff₀ hc').mpr (by linarith)
  have hcont_φ : Continuous (fun z ↦ meritFun A C Q p z) :=
    ((Metric.continuous_infDist_pt (Q p)).comp (A p).continuous).add
      (Metric.continuous_infDist_pt (C p))
  obtain ⟨xHat, _, hdist_xHat, hstrict, _⟩ := exists_ekeland_two_param
    hcont_φ.lowerSemicontinuous (fun z ↦ meritFun_nonneg A C Q p z)
    hpos hρ_pos (by rw [zero_add])
  have hdiv_eq : meritFun A C Q p x / ρ = c' := by
    dsimp only [ρ]
    rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hpos.ne']
  rw [hdiv_eq] at hstrict
  have hp_dist : dist p pBar ≤ r / 2 :=
    (le_max_left _ _).trans (Metric.mem_closedBall.mp hpx)
  have hx_dist : dist x xBar ≤ r / 2 :=
    (le_max_right _ _).trans (Metric.mem_closedBall.mp hpx)
  have hxHat_xBar : dist xHat xBar ≤ r := by
    calc dist xHat xBar ≤ dist xHat x + dist x xBar := dist_triangle _ _ _
      _ ≤ ρ + r / 2 := add_le_add hdist_xHat hx_dist
      _ ≤ r / 2 + r / 2 := add_le_add hρ_lt.le le_rfl
      _ = r := add_halves r
  have hp_ball : p ∈ Metric.ball pBar δ := by
    rw [Metric.mem_ball]; linarith
  have hxHat_ball : xHat ∈ Metric.ball xBar δ := by
    rw [Metric.mem_ball]; linarith
  have hxHat_zero : meritFun A C Q p xHat = 0 := by
    rcases eq_or_lt_of_le (meritFun_nonneg A C Q p xHat) with h0 | hxHat_pos
    · exact h0.symm
    · exfalso
      exact not_lt_of_ge
        (ekeland_contradiction_opt hdata hp_ball hxHat_ball hxHat_pos hc' hstrict) hc'_lt
  exact ⟨xHat, (mem_solutionMap_iff_meritFun_eq_zero hdata).mpr hxHat_zero, hdist_xHat⟩

/-- **Exact penalization necessary optimality condition (`pro:noptcond0`)**: if `(pBar, xBar)` is a
local solution to `(MPSFC)`, `IsSplitFeasibleData C Q` holds,
`ENNReal.ofReal c ≤ dualRegTau A C Q pBar xBar δ` with `δ > 0` and `c > 0`, and `ϑ` is locally
Lipschitz around `(pBar, xBar)` with constant `lϑ`, then `(pBar, xBar)` is an unconstrained local
minimizer of `(p, x) ↦ ϑ (p, x) + lam * meritFun A C Q p x` for every `lam ≥ c⁻¹ * lϑ`. -/
theorem exactPenalization_localMin {P X Y : Type*}
    [NormedAddCommGroup P] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : P → (X →L[ℝ] Y)} {C : P → Set X} {Q : P → Set Y}
    {ϑ : P × X → ℝ} {pBar : P} {xBar : X}
    (hdata : IsSplitFeasibleData C Q)
    (hsol : IsLocalSolMPSFC A C Q ϑ pBar xBar)
    {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c)
    (hc_le : ENNReal.ofReal c ≤ dualRegTau A C Q pBar xBar δ)
    {s : Set (P × X)} {lϑ : ℝ≥0}
    (hs : s ∈ 𝓝 (pBar, xBar)) (hLip : LipschitzOnWith lϑ ϑ s)
    {lam : ℝ} (hlam : c⁻¹ * (lϑ : ℝ) ≤ lam) :
    IsLocalMin (fun z : P × X ↦ ϑ z + lam * meritFun A C Q z.1 z.2) (pBar, xBar) := by
  have hxBar_sol : xBar ∈ solutionMap A C Q pBar := hsol.1
  have hmerit_zero : meritFun A C Q pBar xBar = 0 :=
    (mem_solutionMap_iff_meritFun_eq_zero hdata).mp hxBar_sol
  rcases Metric.nhdsWithin_basis_ball.eventually_iff.mp hsol.2 with ⟨r₁, hr₁_pos, hr₁⟩
  rcases Metric.nhds_basis_closedBall.mem_iff.mp hs with ⟨r₂, hr₂_pos, hr₂⟩
  let r : ℝ := min (min (r₁ / 2) r₂) (δ / 4)
  have hr_pos : 0 < r := lt_min (lt_min (half_pos hr₁_pos) hr₂_pos) (by linarith)
  have hr_δ : r ≤ δ / 4 := min_le_right _ _
  have hr_ball_s : Metric.closedBall (pBar, xBar) r ⊆ s :=
    (Metric.closedBall_subset_closedBall ((min_le_left _ _).trans (min_le_right _ _))).trans hr₂
  have hr_ball_min : ∀ z ∈ SetValuedMap.graph (solutionMap A C Q) ∩
      Metric.closedBall (pBar, xBar) r, ϑ (pBar, xBar) ≤ ϑ z := by
    intro z ⟨hz_graph, hz_cb⟩
    refine hr₁ ⟨?_, hz_graph⟩
    rw [Metric.mem_ball]
    calc dist z (pBar, xBar) ≤ r := Metric.mem_closedBall.mp hz_cb
      _ ≤ r₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
      _ < r₁ := half_lt_self hr₁_pos
  refine Filter.mem_of_superset (Metric.closedBall_mem_nhds (pBar, xBar) (half_pos hr_pos)) ?_
  rintro ⟨p, x⟩ hpx
  change ϑ (pBar, xBar) + lam * meritFun A C Q pBar xBar ≤ ϑ (p, x) + lam * meritFun A C Q p x
  rw [hmerit_zero, mul_zero, add_zero]
  have hpx_r : (p, x) ∈ Metric.closedBall (pBar, xBar) r :=
    Metric.closedBall_subset_closedBall (half_le_self hr_pos.le) hpx
  have hLip_px : ϑ (pBar, xBar) ≤ ϑ (p, x) + (lϑ : ℝ) * dist (p, x) (pBar, xBar) := by
    have hd := hLip.dist_le_mul (pBar, xBar) (hr_ball_s (Metric.mem_closedBall_self hr_pos.le))
      (p, x) (hr_ball_s hpx_r)
    rw [Real.dist_eq, dist_comm] at hd
    linarith [le_abs_self (ϑ (pBar, xBar) - ϑ (p, x))]
  rcases le_or_gt (c * (r / 2)) (meritFun A C Q p x) with hbig | hsmall
  · have hdist_le : dist (p, x) (pBar, xBar) ≤ c⁻¹ * meritFun A C Q p x := by
      calc dist (p, x) (pBar, xBar) ≤ r / 2 := Metric.mem_closedBall.mp hpx
        _ = c⁻¹ * (c * (r / 2)) := by field_simp [hc.ne']
        _ ≤ c⁻¹ * meritFun A C Q p x := mul_le_mul_of_nonneg_left hbig (inv_nonneg.mpr hc.le)
    have h1 : (lϑ : ℝ) * dist (p, x) (pBar, xBar) ≤
        (c⁻¹ * (lϑ : ℝ)) * meritFun A C Q p x := by
      calc (lϑ : ℝ) * dist (p, x) (pBar, xBar)
          ≤ (lϑ : ℝ) * (c⁻¹ * meritFun A C Q p x) :=
            mul_le_mul_of_nonneg_left hdist_le lϑ.coe_nonneg
        _ = (c⁻¹ * (lϑ : ℝ)) * meritFun A C Q p x := by ring
    have h2 : (c⁻¹ * (lϑ : ℝ)) * meritFun A C Q p x ≤ lam * meritFun A C Q p x :=
      mul_le_mul_of_nonneg_right hlam (meritFun_nonneg A C Q p x)
    linarith
  · rcases eq_or_lt_of_le (meritFun_nonneg A C Q p x) with h0 | hpos
    · have h0' : meritFun A C Q p x = 0 := h0.symm
      rw [h0', mul_zero, add_zero]
      exact hr_ball_min (p, x) ⟨(mem_solutionMap_iff_meritFun_eq_zero hdata).mpr h0', hpx_r⟩
    · have hhalf_pos : 0 < r / 2 := half_pos hr_pos
      let c₀ : ℝ := max (c / 2) (meritFun A C Q p x / (r / 2))
      have hc₀_pos : 0 < c₀ := lt_of_lt_of_le (half_pos hc) (le_max_left _ _)
      have hc₀_lt : c₀ < c := max_lt (half_lt_self hc) ((div_lt_iff₀ hhalf_pos).mpr hsmall)
      have hp_dist : dist p pBar ≤ r / 2 :=
        (le_max_left _ _).trans (Metric.mem_closedBall.mp hpx)
      have hx_dist : dist x xBar ≤ r / 2 :=
        (le_max_right _ _).trans (Metric.mem_closedBall.mp hpx)
      have happrox : ∀ k : ℕ, ϑ (pBar, xBar) ≤
          ϑ (p, x) + (lϑ : ℝ) * (meritFun A C Q p x / (c - (c - c₀) / ((k : ℝ) + 2))) := by
        intro k
        let ck : ℝ := c - (c - c₀) / ((k : ℝ) + 2)
        have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        have hstep_pos : 0 < (c - c₀) / ((k : ℝ) + 2) := div_pos (sub_pos.mpr hc₀_lt) hk_pos
        have hstep_lt : (c - c₀) / ((k : ℝ) + 2) < c - c₀ :=
          div_lt_self (sub_pos.mpr hc₀_lt) (by linarith)
        have hck_gt : c₀ < ck := by dsimp only [ck]; linarith
        have hck_pos : 0 < ck := hc₀_pos.trans hck_gt
        have hck_lt : ck < c := by dsimp only [ck]; linarith
        have hlt_ck : meritFun A C Q p x < ck * (r / 2) := by
          have hdiv1 : meritFun A C Q p x / (r / 2) < ck :=
            (le_max_right _ _).trans_lt hck_gt
          linarith [(div_lt_iff₀ hhalf_pos).mp hdiv1]
        have hlt_τ : ENNReal.ofReal ck < dualRegTau A C Q pBar xBar δ :=
          ((ENNReal.ofReal_lt_ofReal_iff hc).mpr hck_lt).trans_le hc_le
        obtain ⟨xHat, hxHat_sol, hdist_xHat⟩ := exists_sol_dist_le_of_meritFun_lt
          hdata hr_δ hck_pos hlt_τ hpx hpos hlt_ck
        have hdiv_lt : meritFun A C Q p x / ck < r / 2 :=
          (div_lt_iff₀ hck_pos).mpr (by linarith)
        have hxHat_xBar : dist xHat xBar ≤ r := by
          calc dist xHat xBar ≤ dist xHat x + dist x xBar := dist_triangle _ _ _
            _ ≤ meritFun A C Q p x / ck + r / 2 := add_le_add hdist_xHat hx_dist
            _ ≤ r / 2 + r / 2 := add_le_add hdiv_lt.le le_rfl
            _ = r := add_halves r
        have hpxHat_cb : (p, xHat) ∈ Metric.closedBall (pBar, xBar) r := by
          rw [Metric.mem_closedBall, Prod.dist_eq]
          exact max_le (hp_dist.trans (half_le_self hr_pos.le)) hxHat_xBar
        have hmin_xHat : ϑ (pBar, xBar) ≤ ϑ (p, xHat) :=
          hr_ball_min (p, xHat) ⟨hxHat_sol, hpxHat_cb⟩
        have hLip_xHat : ϑ (p, xHat) ≤ ϑ (p, x) + (lϑ : ℝ) * dist xHat x := by
          have hd := hLip.dist_le_mul (p, xHat) (hr_ball_s hpxHat_cb) (p, x) (hr_ball_s hpx_r)
          rw [Real.dist_eq, Prod.dist_eq, dist_self, max_eq_right dist_nonneg] at hd
          linarith [le_abs_self (ϑ (p, xHat) - ϑ (p, x))]
        have hmul_le : (lϑ : ℝ) * dist xHat x ≤
            (lϑ : ℝ) * (meritFun A C Q p x / ck) :=
          mul_le_mul_of_nonneg_left hdist_xHat lϑ.coe_nonneg
        linarith
      have hlim_ck : Tendsto (fun k : ℕ ↦ c - (c - c₀) / ((k : ℝ) + 2)) atTop (𝓝 c) := by
        have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) := by
          have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
            (tendsto_add_atTop_nat 1)
          exact h0.congr fun k ↦ by dsimp only [Function.comp_def]; push_cast; ring_nf
        have h2 : Tendsto (fun k : ℕ ↦ (c - c₀) / ((k : ℝ) + 2)) atTop (𝓝 ((c - c₀) * 0)) := by
          simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := c - c₀)).mul h1
        rw [mul_zero] at h2
        simpa using (tendsto_const_nhds (x := c)).sub h2
      have hlim_rhs : Tendsto (fun k : ℕ ↦
          ϑ (p, x) + (lϑ : ℝ) * (meritFun A C Q p x / (c - (c - c₀) / ((k : ℝ) + 2))))
          atTop (𝓝 (ϑ (p, x) + (lϑ : ℝ) * (meritFun A C Q p x / c))) :=
        (tendsto_const_nhds (x := ϑ (p, x))).add
          ((tendsto_const_nhds (x := (lϑ : ℝ))).mul
            ((tendsto_const_nhds (x := meritFun A C Q p x)).div hlim_ck hc.ne'))
      have hbound : ϑ (pBar, xBar) ≤ ϑ (p, x) + (lϑ : ℝ) * (meritFun A C Q p x / c) :=
        le_of_tendsto_of_tendsto tendsto_const_nhds hlim_rhs (Eventually.of_forall happrox)
      have hrewrite : (lϑ : ℝ) * (meritFun A C Q p x / c) =
          (c⁻¹ * (lϑ : ℝ)) * meritFun A C Q p x := by ring
      have hlam_mul : (c⁻¹ * (lϑ : ℝ)) * meritFun A C Q p x ≤ lam * meritFun A C Q p x :=
        mul_le_mul_of_nonneg_right hlam (meritFun_nonneg A C Q p x)
      linarith

/-- Finite-`τ` corollary of `exactPenalization_localMin`: when
`0 < dualRegTau A C Q pBar xBar δ < ⊤`, `(pBar, xBar)` is an unconstrained local minimizer of
`ϑ + lam * meritFun` for every `lam ≥ (dualRegTau A C Q pBar xBar δ).toReal⁻¹ * lϑ`. -/
theorem exactPenalization_localMin_of_lt_top {P X Y : Type*}
    [NormedAddCommGroup P] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : P → (X →L[ℝ] Y)} {C : P → Set X} {Q : P → Set Y}
    {ϑ : P × X → ℝ} {pBar : P} {xBar : X}
    (hdata : IsSplitFeasibleData C Q)
    (hsol : IsLocalSolMPSFC A C Q ϑ pBar xBar)
    {δ : ℝ} (hδ : 0 < δ)
    (hτ_pos : 0 < dualRegTau A C Q pBar xBar δ)
    (hτ_lt : dualRegTau A C Q pBar xBar δ < ⊤)
    {s : Set (P × X)} {lϑ : ℝ≥0}
    (hs : s ∈ 𝓝 (pBar, xBar)) (hLip : LipschitzOnWith lϑ ϑ s)
    {lam : ℝ} (hlam : (dualRegTau A C Q pBar xBar δ).toReal⁻¹ * (lϑ : ℝ) ≤ lam) :
    IsLocalMin (fun z : P × X ↦ ϑ z + lam * meritFun A C Q z.1 z.2) (pBar, xBar) :=
  exactPenalization_localMin hdata hsol hδ
    (ENNReal.toReal_pos hτ_pos.ne' hτ_lt.ne)
    (ENNReal.ofReal_toReal hτ_lt.ne).le hs hLip hlam

/-! ### 3. Graphical Necessary Optimality Condition -/

/-- Product lift operator `id_P × A : P × X →L[ℝ] P × Y` sending `(p, x)` to `(p, A x)`. -/
@[expose] def prodLiftOp {P X Y : Type*}
    [SeminormedAddCommGroup P] [NormedSpace ℝ P]
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : X →L[ℝ] Y) : (P × X) →L[ℝ] (P × Y) :=
  (ContinuousLinearMap.fst ℝ P X).prod (A.comp (ContinuousLinearMap.snd ℝ P X))

/-- Definitional unfolding of `prodLiftOp`. -/
theorem prodLiftOp_def {P X Y : Type*}
    [SeminormedAddCommGroup P] [NormedSpace ℝ P]
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : X →L[ℝ] Y) :
    prodLiftOp (P := P) A =
      (ContinuousLinearMap.fst ℝ P X).prod (A.comp (ContinuousLinearMap.snd ℝ P X)) := rfl

/-- Evaluating `prodLiftOp A` at `(p, x)` yields `(p, A x)`. -/
@[simp, grind =]
theorem prodLiftOp_apply {P X Y : Type*}
    [SeminormedAddCommGroup P] [NormedSpace ℝ P]
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : X →L[ℝ] Y) (p : P) (x : X) :
    prodLiftOp A (p, x) = (p, A x) := rfl

private theorem prodLiftOp_surjective {P X Y : Type*}
    [SeminormedAddCommGroup P] [NormedSpace ℝ P]
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : X →L[ℝ] Y} (hA : Function.Surjective A) :
    Function.Surjective (prodLiftOp (P := P) A) := fun ⟨p, y⟩ ↦ by
  rcases hA y with ⟨x, rfl⟩
  exact ⟨(p, x), rfl⟩

private theorem graph_preimageComp_eq_preimage {P X Y : Type*}
    [SeminormedAddCommGroup P] [NormedSpace ℝ P]
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : X →L[ℝ] Y) (Q : P → Set Y) :
    SetValuedMap.graph (preimageComp A Q) = (prodLiftOp A) ⁻¹' SetValuedMap.graph Q := by
  ext ⟨p, x⟩
  rfl

private theorem posTangentConeAt_preimageComp_eq {P X Y : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {A : X →L[ℝ] Y} {Q : P → Set Y} {pBar : P} {xBar : X}
    (hQ_closed : IsClosed (SetValuedMap.graph Q)) (hQ_conv : Convex ℝ (SetValuedMap.graph Q))
    (hA_surj : Function.Surjective A) (hmem : (pBar, A xBar) ∈ SetValuedMap.graph Q) :
    posTangentConeAt (SetValuedMap.graph (preimageComp A Q)) (pBar, xBar) =
      (prodLiftOp A) ⁻¹' posTangentConeAt (SetValuedMap.graph Q) (pBar, A xBar) := by
  let L : (P × X) →L[ℝ] (P × Y) := prodLiftOp A
  have huniv : Set.range L - SetValuedMap.graph Q = Set.univ := by
    refine Set.eq_univ_of_forall fun w ↦ ?_
    rcases prodLiftOp_surjective (P := P) hA_surj (w + (pBar, A xBar)) with ⟨z, hz⟩
    exact ⟨w + (pBar, A xBar), ⟨z, hz⟩, (pBar, A xBar), hmem, add_sub_cancel_right _ _⟩
  have hqual_Q : (0 : P × Y) ∈ interior (Set.range L - SetValuedMap.graph Q) := by
    rw [huniv, interior_univ]
    exact Set.mem_univ 0
  have hmem' : L (pBar, xBar) ∈ SetValuedMap.graph Q := by
    dsimp only [L]
    rw [prodLiftOp_apply]
    exact hmem
  have hpre := posTangentConeAt_preimage_eq_of_robinson L hQ_closed hQ_conv hmem' hqual_Q
  dsimp only [L] at hpre
  rw [prodLiftOp_apply] at hpre
  rw [graph_preimageComp_eq_preimage]
  exact hpre

private theorem graphicalDeriv_solutionMap_eq_of_const_surjective {P X Y : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {A : X →L[ℝ] Y} {C : P → Set X} {Q : P → Set Y}
    {pBar : P} {xBar : X}
    (hgraph : (pBar, xBar) ∈ SetValuedMap.graph (solutionMap (fun _ ↦ A) C Q))
    (hC_closed : IsClosed (SetValuedMap.graph C)) (hC_conv : Convex ℝ (SetValuedMap.graph C))
    (hQ_closed : IsClosed (SetValuedMap.graph Q)) (hQ_conv : Convex ℝ (SetValuedMap.graph Q))
    (hA_surj : Function.Surjective A)
    (hqual :
      (0 : P × X) ∈ interior (SetValuedMap.graph C - SetValuedMap.graph (preimageComp A Q))) :
    SetValuedMap.graph (graphicalDeriv (solutionMap (fun _ ↦ A) C Q) pBar xBar) =
      SetValuedMap.graph (graphicalDeriv C pBar xBar) ∩
        (prodLiftOp A) ⁻¹' SetValuedMap.graph (graphicalDeriv Q pBar (A xBar)) := by
  have hpreQ_closed : IsClosed (SetValuedMap.graph (preimageComp A Q)) := by
    rw [graph_preimageComp_eq_preimage]
    exact hQ_closed.preimage (prodLiftOp A).continuous
  have hpreQ_conv : Convex ℝ (SetValuedMap.graph (preimageComp A Q)) := by
    rw [graph_preimageComp_eq_preimage]
    exact hQ_conv.linear_preimage (prodLiftOp A).toLinearMap
  have hgraph_sol : SetValuedMap.graph (solutionMap (fun _ ↦ A) C Q) =
      SetValuedMap.graph C ∩ SetValuedMap.graph (preimageComp A Q) := by
    ext ⟨p, x⟩
    rfl
  have hgraph_inter : (pBar, xBar) ∈
      SetValuedMap.graph C ∩ SetValuedMap.graph (preimageComp A Q) := by
    rwa [← hgraph_sol]
  have htan_inter :
      posTangentConeAt (SetValuedMap.graph C ∩ SetValuedMap.graph (preimageComp A Q))
        (pBar, xBar) =
      posTangentConeAt (SetValuedMap.graph C) (pBar, xBar) ∩
        posTangentConeAt (SetValuedMap.graph (preimageComp A Q)) (pBar, xBar) :=
    posTangentConeAt_inter_eq_of_robinson (E := P × X)
      hC_closed hC_conv hpreQ_closed hpreQ_conv hgraph_inter hqual
  rw [graph_graphicalDeriv, hgraph_sol, htan_inter,
    posTangentConeAt_preimageComp_eq hQ_closed hQ_conv hA_surj hgraph.2]
  ext ⟨u, v⟩
  rfl

private theorem neg_mem_polarCone_graphicalDeriv_of_mem_frechetUpperSubdiff {P X Y : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : P → (X →L[ℝ] Y)} {C : P → Set X} {Q : P → Set Y}
    {ϑ : P × X → ℝ} {pBar : P} {xBar : X}
    (hsol : IsLocalSolMPSFC A C Q ϑ pBar xBar)
    {wStar : StrongDual ℝ (P × X)}
    (hwStar : wStar ∈ VariationalAnalysis.frechetUpperSubdiff
      (fun z ↦ (ϑ z : EReal)) (pBar, xBar)) :
    -wStar ∈ VariationalAnalysis.polarCone
      (SetValuedMap.graph (VariationalAnalysis.graphicalDeriv (solutionMap A C Q) pBar xBar)) := by
  obtain ⟨ς, hς0, hς_ge, hς_deriv⟩ := exists_hasFDerivAt_ge_of_mem_frechetUpperSubdiff hwStar
  have hς_min : IsLocalMinOn ς (SetValuedMap.graph (solutionMap A C Q)) (pBar, xBar) := by
    filter_upwards [hsol.2] with z hz
    calc ς (pBar, xBar) = ϑ (pBar, xBar) := hς0
      _ ≤ ϑ z := hz
      _ ≤ ς z := hς_ge z
  have hnorm : -wStar ∈
      frechetNormalCone (SetValuedMap.graph (solutionMap A C Q)) (pBar, xBar) :=
    neg_mem_frechetNormalCone_of_isLocalMinOn_hasFDerivAt hsol.1 hς_min hς_deriv
  rw [mem_polarCone_iff, graph_graphicalDeriv]
  intro uv huv
  exact apply_nonpos_of_mem_frechetNormalCone_of_mem_tangentConeAt hnorm huv

private theorem convex_posTangentConeAt_of_convex_opt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : Convex ℝ S) {x : E} (hx : x ∈ S) :
    Convex ℝ (posTangentConeAt S x) := by
  rw [posTangentConeAt_eq_closure_cone_of_convex hS hx]
  refine Convex.closure ?_
  rintro _ ⟨t₁, ht₁, y₁, hy₁, rfl⟩ _ ⟨t₂, ht₂, y₂, hy₂, rfl⟩ a b ha hb hab
  let T : ℝ := a * t₁ + b * t₂
  rcases eq_or_lt_of_le (add_nonneg (mul_nonneg ha ht₁) (mul_nonneg hb ht₂)) with hT0 | hT_pos
  · have h1 : a * t₁ = 0 := by nlinarith [mul_nonneg ha ht₁, mul_nonneg hb ht₂]
    have h2 : b * t₂ = 0 := by nlinarith [mul_nonneg ha ht₁, mul_nonneg hb ht₂]
    refine ⟨0, le_rfl, x, hx, ?_⟩
    simp only [smul_smul, h1, h2, zero_smul, add_zero]
  · refine ⟨T, hT_pos.le, ((a * t₁) / T) • y₁ + ((b * t₂) / T) • y₂,
      hS hy₁ hy₂ (div_nonneg (mul_nonneg ha ht₁) hT_pos.le)
        (div_nonneg (mul_nonneg hb ht₂) hT_pos.le)
        (by rw [← add_div, div_self hT_pos.ne']), ?_⟩
    calc a • (t₁ • (y₁ - x)) + b • (t₂ • (y₂ - x))
        = (a * t₁) • y₁ + (b * t₂) • y₂ - (a * t₁ + b * t₂) • x := by
          rw [smul_smul, smul_smul, smul_sub, smul_sub, add_smul]; abel
      _ = T • (((a * t₁) / T) • y₁ + ((b * t₂) / T) • y₂ - x) := by
          rw [smul_sub, smul_add, smul_smul, smul_smul,
            mul_div_cancel₀ _ hT_pos.ne', mul_div_cancel₀ _ hT_pos.ne']

private theorem polarCone_preimage_eq_image_adjointCLM_of_surjective {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {L : E →L[ℝ] F} (hL : Function.Surjective L)
    {H : Set F} (hH0 : (0 : F) ∈ H) :
    VariationalAnalysis.polarCone (L ⁻¹' H) =
      VariationalAnalysis.adjointCLM L '' VariationalAnalysis.polarCone H := by
  ext ξ
  simp only [mem_polarCone_iff, Set.mem_preimage, Set.mem_image]
  constructor
  · intro hξ
    have hker : ∀ v : E, L v = 0 → ξ v = 0 := by
      intro v hv
      have hpos : ξ v ≤ 0 := hξ v (by simp [hv, hH0])
      have hneg : ξ (-v) ≤ 0 := hξ (-v) (by simp [hv, hH0])
      rw [map_neg] at hneg
      linarith
    obtain ⟨η, rfl⟩ := (mem_range_adjointCLM_iff_ker_le hL).mpr hker
    refine ⟨η, fun w hw ↦ ?_, rfl⟩
    rcases hL w with ⟨v, rfl⟩
    exact hξ v hw
  · rintro ⟨η, hη, rfl⟩ v hv
    exact hη (L v) hv

/-- **Sharp graphical necessary optimality condition (`pro:noptcond1`, without closure)**: under the
hypotheses of `pro:noptcond1`, every element of `-frechetUpperSubdiff ϑ (pBar, xBar)` belongs
directly to `polarCone (graph (graphicalDeriv C pBar xBar)) +
adjointCLM (prodLiftOp A) '' polarCone (graph (graphicalDeriv Q pBar (A xBar)))`. -/
theorem graphicalOptCond_no_closure {P X Y : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {A : X →L[ℝ] Y} {C : P → Set X} {Q : P → Set Y}
    {ϑ : P × X → ℝ} {pBar : P} {xBar : X}
    (hsol : IsLocalSolMPSFC (fun _ ↦ A) C Q ϑ pBar xBar)
    (hC_closed : IsClosed (SetValuedMap.graph C)) (hC_conv : Convex ℝ (SetValuedMap.graph C))
    (hQ_closed : IsClosed (SetValuedMap.graph Q)) (hQ_conv : Convex ℝ (SetValuedMap.graph Q))
    (hA_surj : Function.Surjective A)
    (hqual :
      (0 : P × X) ∈ interior (SetValuedMap.graph C - SetValuedMap.graph (preimageComp A Q))) :
    -VariationalAnalysis.frechetUpperSubdiff (fun z ↦ (ϑ z : EReal)) (pBar, xBar) ⊆
      VariationalAnalysis.polarCone
          (SetValuedMap.graph (VariationalAnalysis.graphicalDeriv C pBar xBar)) +
        VariationalAnalysis.adjointCLM (prodLiftOp A) ''
          VariationalAnalysis.polarCone
            (SetValuedMap.graph (VariationalAnalysis.graphicalDeriv Q pBar (A xBar))) := by
  intro wNeg hwNeg
  rw [Set.mem_neg] at hwNeg
  set wStar : StrongDual ℝ (P × X) := -wNeg
  have hwStar : wStar ∈ VariationalAnalysis.frechetUpperSubdiff
      (fun z ↦ (ϑ z : EReal)) (pBar, xBar) := hwNeg
  have hwNeg_eq : wNeg = -wStar := (neg_neg wNeg).symm
  rw [hwNeg_eq]
  have hmem_polar := neg_mem_polarCone_graphicalDeriv_of_mem_frechetUpperSubdiff hsol hwStar
  rw [graphicalDeriv_solutionMap_eq_of_const_surjective hsol.1 hC_closed hC_conv hQ_closed hQ_conv
    hA_surj hqual] at hmem_polar
  let K₁ : Set (P × X) := SetValuedMap.graph (VariationalAnalysis.graphicalDeriv C pBar xBar)
  let K₂ : Set (P × X) :=
    (prodLiftOp A) ⁻¹' SetValuedMap.graph (VariationalAnalysis.graphicalDeriv Q pBar (A xBar))
  have hK₁_eq : K₁ = posTangentConeAt (SetValuedMap.graph C) (pBar, xBar) :=
    graph_graphicalDeriv C pBar xBar
  have hK₂_eq : K₂ = posTangentConeAt (SetValuedMap.graph (preimageComp A Q)) (pBar, xBar) := by
    dsimp only [K₂]
    rw [graph_graphicalDeriv, posTangentConeAt_preimageComp_eq hQ_closed hQ_conv hA_surj hsol.1.2]
  have hpreQ_conv : Convex ℝ (SetValuedMap.graph (preimageComp A Q)) := by
    rw [graph_preimageComp_eq_preimage]
    exact hQ_conv.linear_preimage (prodLiftOp A).toLinearMap
  have hqual_K : (0 : P × X) ∈ interior (K₁ - K₂) := by
    refine interior_mono ?_ hqual
    rintro _ ⟨a, haC, b, hbQ, rfl⟩
    refine ⟨a - (pBar, xBar), ?_, b - (pBar, xBar), ?_, by abel_nf⟩
    · rw [hK₁_eq]; exact sub_mem_posTangentConeAt_of_convex hC_conv hsol.1.1 haC
    · rw [hK₂_eq]; exact sub_mem_posTangentConeAt_of_convex hpreQ_conv hsol.1.2 hbQ
  have hpolar_inter := polarCone_inter_eq_add_of_robinson
    (hK₁_eq ▸ isClosed_posTangentConeAt _ _)
    (hK₁_eq ▸ convex_posTangentConeAt_of_convex_opt hC_conv hsol.1.1)
    (hK₁_eq ▸ zero_mem_posTangentConeAt_of_mem hsol.1.1)
    (fun c hc z hz ↦ by rw [hK₁_eq] at hz ⊢; exact smul_mem_posTangentConeAt hz hc)
    (hK₂_eq ▸ isClosed_posTangentConeAt _ _)
    (hK₂_eq ▸ convex_posTangentConeAt_of_convex_opt hpreQ_conv hsol.1.2)
    (hK₂_eq ▸ zero_mem_posTangentConeAt_of_mem hsol.1.2)
    (fun c hc z hz ↦ by rw [hK₂_eq] at hz ⊢; exact smul_mem_posTangentConeAt hz hc)
    hqual_K
  have hpolar_K₂ := polarCone_preimage_eq_image_adjointCLM_of_surjective
    (prodLiftOp_surjective (P := P) hA_surj)
    (show (0 : P × Y) ∈ SetValuedMap.graph (VariationalAnalysis.graphicalDeriv Q pBar (A xBar)) by
      rw [graph_graphicalDeriv]; exact zero_mem_posTangentConeAt_of_mem hsol.1.2)
  change -wStar ∈ VariationalAnalysis.polarCone (K₁ ∩ K₂) at hmem_polar
  rw [hpolar_inter, hpolar_K₂] at hmem_polar
  exact hmem_polar

/-- **Graphical necessary optimality condition (`pro:noptcond1`)**: under the hypotheses of
`pro:noptcond1`, `-frechetUpperSubdiff ϑ (pBar, xBar)` is contained in the norm closure of
`polarCone (graph (graphicalDeriv C pBar xBar)) +
adjointCLM (prodLiftOp A) '' polarCone (graph (graphicalDeriv Q pBar (A xBar)))`. -/
theorem graphicalOptCond {P X Y : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {A : X →L[ℝ] Y} {C : P → Set X} {Q : P → Set Y}
    {ϑ : P × X → ℝ} {pBar : P} {xBar : X}
    (hsol : IsLocalSolMPSFC (fun _ ↦ A) C Q ϑ pBar xBar)
    (hC_closed : IsClosed (SetValuedMap.graph C)) (hC_conv : Convex ℝ (SetValuedMap.graph C))
    (hQ_closed : IsClosed (SetValuedMap.graph Q)) (hQ_conv : Convex ℝ (SetValuedMap.graph Q))
    (hA_surj : Function.Surjective A)
    (hqual :
      (0 : P × X) ∈ interior (SetValuedMap.graph C - SetValuedMap.graph (preimageComp A Q))) :
    -VariationalAnalysis.frechetUpperSubdiff (fun z ↦ (ϑ z : EReal)) (pBar, xBar) ⊆
      closure (VariationalAnalysis.polarCone
          (SetValuedMap.graph (VariationalAnalysis.graphicalDeriv C pBar xBar)) +
        VariationalAnalysis.adjointCLM (prodLiftOp A) ''
          VariationalAnalysis.polarCone
            (SetValuedMap.graph (VariationalAnalysis.graphicalDeriv Q pBar (A xBar)))) :=
  (graphicalOptCond_no_closure hsol hC_closed hC_conv hQ_closed hQ_conv hA_surj hqual).trans
    subset_closure

/-! ### 4. Repaired Componentwise Necessary Optimality Condition -/

/-- The dual-space infimal convolution functional
`ψ_{v*}(u) := (σ_{-DC(pBar | xBar)(u)} □ σ_{-A⁻¹(DQ(pBar | A xBar)(u))})(v*)`
appearing in the repaired componentwise optimality condition for `(MPSFC)`. -/
@[expose] noncomputable def dualSplitSupport {P X Y : Type*}
    [AddCommGroup P] [Module ℝ P] [TopologicalSpace P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : X →L[ℝ] Y) (C : P → Set X) (Q : P → Set Y)
    (pBar : P) (xBar : X) (vStar : StrongDual ℝ X) (u : P) : EReal :=
  VariationalAnalysis.infConv
    (VariationalAnalysis.supportFun (VariationalAnalysis.evalPairing X)
      (-VariationalAnalysis.graphicalDeriv C pBar xBar u))
    (VariationalAnalysis.supportFun (VariationalAnalysis.evalPairing X)
      (-(A ⁻¹' VariationalAnalysis.graphicalDeriv Q pBar (A xBar) u)))
    vStar

/-- Definitional unfolding of `dualSplitSupport`. -/
theorem dualSplitSupport_def {P X Y : Type*}
    [AddCommGroup P] [Module ℝ P] [TopologicalSpace P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : X →L[ℝ] Y) (C : P → Set X) (Q : P → Set Y)
    (pBar : P) (xBar : X) (vStar : StrongDual ℝ X) :
    dualSplitSupport A C Q pBar xBar vStar = fun u ↦
      VariationalAnalysis.infConv
        (VariationalAnalysis.supportFun (VariationalAnalysis.evalPairing X)
          (-VariationalAnalysis.graphicalDeriv C pBar xBar u))
        (VariationalAnalysis.supportFun (VariationalAnalysis.evalPairing X)
          (-(A ⁻¹' VariationalAnalysis.graphicalDeriv Q pBar (A xBar) u)))
        vStar := rfl

/-- Pointwise evaluation formula for `dualSplitSupport`. -/
@[simp, grind =]
theorem dualSplitSupport_apply {P X Y : Type*}
    [AddCommGroup P] [Module ℝ P] [TopologicalSpace P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : X →L[ℝ] Y) (C : P → Set X) (Q : P → Set Y)
    (pBar : P) (xBar : X) (vStar : StrongDual ℝ X) (u : P) :
    dualSplitSupport A C Q pBar xBar vStar u =
      VariationalAnalysis.infConv
        (VariationalAnalysis.supportFun (VariationalAnalysis.evalPairing X)
          (-VariationalAnalysis.graphicalDeriv C pBar xBar u))
        (VariationalAnalysis.supportFun (VariationalAnalysis.evalPairing X)
          (-(A ⁻¹' VariationalAnalysis.graphicalDeriv Q pBar (A xBar) u)))
        vStar := rfl

private theorem convex_graphicalDeriv_apply_of_convex {P X : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : P → Set X} (hF : Convex ℝ (SetValuedMap.graph F))
    {pBar : P} {xBar : X} (hmem : (pBar, xBar) ∈ SetValuedMap.graph F) (u : P) :
    Convex ℝ (VariationalAnalysis.graphicalDeriv F pBar xBar u) := by
  have hcone : Convex ℝ (posTangentConeAt (SetValuedMap.graph F) (pBar, xBar)) :=
    convex_posTangentConeAt_of_convex_opt hF hmem
  rintro v₁ hv₁ v₂ hv₂ a b ha hb hab
  rw [mem_graphicalDeriv_iff] at hv₁ hv₂ ⊢
  have hlin : (u, a • v₁ + b • v₂) = a • (u, v₁) + b • (u, v₂) := by
    ext
    · simp only [Prod.fst_add, Prod.smul_fst]
      rw [← add_smul, hab, one_smul]
    · simp
  rw [hlin]
  exact hcone hv₁ hv₂ ha hb hab

private theorem isBounded_neg_set {E : Type*} [NormedAddCommGroup E]
    {S : Set E} (hS : Bornology.IsBounded S) : Bornology.IsBounded (-S) := by
  rw [isBounded_iff_forall_norm_le] at hS ⊢
  rcases hS with ⟨C, hC⟩
  refine ⟨C, fun x hx ↦ ?_⟩
  rw [Set.mem_neg] at hx
  simpa using hC (-x) hx

private theorem mem_interior_neg_set {E : Type*} [AddCommGroup E]
    [TopologicalSpace E] [IsTopologicalAddGroup E]
    {S : Set E} {x : E} (hx : x ∈ interior S) : -x ∈ interior (-S) := by
  have hopen : IsOpen (-interior S) := isOpen_interior.neg
  have hsub : -interior S ⊆ -S := Set.neg_subset_neg.mpr interior_subset
  exact interior_maximal hsub hopen (Set.neg_mem_neg.mpr hx)

private theorem neg_sub_set_eq {E : Type*} [AddCommGroup E] (A B : Set E) :
    (-A) - (-B) = -(A - B) := by
  ext x
  simp only [Set.mem_sub, Set.mem_neg]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨-a, ha, -b, hb, by abel⟩
  · rintro ⟨a, ha, b, hb, hab⟩
    refine ⟨-a, by simpa using ha, -b, by simpa using hb, ?_⟩
    calc -a - -b = -(a - b) := by abel
      _ = -(-x) := by rw [hab]
      _ = x := neg_neg x

private theorem neg_sub_neg_eq_swap {E : Type*} [AddCommGroup E] (A B : Set E) :
    (-B) - (-A) = A - B := by
  ext x
  simp only [Set.mem_sub, Set.mem_neg]
  exact ⟨fun ⟨a, ha, b, hb, hab⟩ ↦ ⟨-b, hb, -a, ha, by rw [← hab]; abel⟩,
    fun ⟨a, ha, b, hb, hab⟩ ↦ ⟨-b, by simpa using hb, -a, by simpa using ha, by rw [← hab]; abel⟩⟩

/-- **Repaired componentwise necessary optimality condition (`pro:noptcond2`)**: under the
hypotheses of `pro:noptcond1` together with directional qualification `(iv₁)` or `(iv₂)` for every
`u : P`, for every `wStar ∈ frechetUpperSubdiff (fun z ↦ (ϑ z : EReal)) (pBar, xBar)` with
components `uStar = wStar ∘ inl` and `vStar = wStar ∘ inr`,
`-uStar ∈ TauCeti.subdifferential (evalPairing P) (-dualSplitSupport A C Q pBar xBar vStar) 0`. -/
theorem componentwiseOptCond {P X Y : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {A : X →L[ℝ] Y} {C : P → Set X} {Q : P → Set Y}
    {ϑ : P × X → ℝ} {pBar : P} {xBar : X}
    (hsol : IsLocalSolMPSFC (fun _ ↦ A) C Q ϑ pBar xBar)
    (hC_closed : IsClosed (SetValuedMap.graph C)) (hC_conv : Convex ℝ (SetValuedMap.graph C))
    (hQ_closed : IsClosed (SetValuedMap.graph Q)) (hQ_conv : Convex ℝ (SetValuedMap.graph Q))
    (hA_surj : Function.Surjective A)
    (hqual : (0 : P × X) ∈ interior (SetValuedMap.graph C - SetValuedMap.graph (preimageComp A Q)))
    (hqual_u : ∀ u : P,
      (interior (VariationalAnalysis.graphicalDeriv C pBar xBar u) ∩
        (A ⁻¹' VariationalAnalysis.graphicalDeriv Q pBar (A xBar) u)).Nonempty ∨
      ((0 : X) ∈ interior (VariationalAnalysis.graphicalDeriv C pBar xBar u -
          A ⁻¹' VariationalAnalysis.graphicalDeriv Q pBar (A xBar) u) ∧
        (Bornology.IsBounded (VariationalAnalysis.graphicalDeriv C pBar xBar u) ∨
          Bornology.IsBounded (A ⁻¹' VariationalAnalysis.graphicalDeriv Q pBar (A xBar) u))))
    {wStar : StrongDual ℝ (P × X)}
    (hwStar : wStar ∈ VariationalAnalysis.frechetUpperSubdiff
      (fun z ↦ (ϑ z : EReal)) (pBar, xBar)) :
    -(wStar.comp (ContinuousLinearMap.inl ℝ P X)) ∈
      TauCeti.subdifferential (VariationalAnalysis.evalPairing P)
        (-dualSplitSupport A C Q pBar xBar (wStar.comp (ContinuousLinearMap.inr ℝ P X))) 0 := by
  let uStar : StrongDual ℝ P := wStar.comp (ContinuousLinearMap.inl ℝ P X)
  let vStar : StrongDual ℝ X := wStar.comp (ContinuousLinearMap.inr ℝ P X)
  let ψ : P → EReal := dualSplitSupport A C Q pBar xBar vStar
  have hmem_polar := neg_mem_polarCone_graphicalDeriv_of_mem_frechetUpperSubdiff hsol hwStar
  have hgraph_eq := graphicalDeriv_solutionMap_eq_of_const_surjective
    hsol.1 hC_closed hC_conv hQ_closed hQ_conv hA_surj hqual
  have h_le : ∀ u : P, ψ u ≤ (uStar u : EReal) := by
    intro u
    let D₁ : Set X := VariationalAnalysis.graphicalDeriv C pBar xBar u
    let D₂ : Set X := A ⁻¹' VariationalAnalysis.graphicalDeriv Q pBar (A xBar) u
    have hD_sol : VariationalAnalysis.graphicalDeriv (solutionMap (fun _ ↦ A) C Q) pBar xBar u =
        D₁ ∩ D₂ := by
      ext v
      exact (Set.ext_iff.mp hgraph_eq (u, v))
    have hD₁_closed : IsClosed (-D₁) :=
      (isClosed_graphicalDeriv C pBar xBar u).preimage continuous_neg
    have hD₁_conv : Convex ℝ (-D₁) :=
      (convex_graphicalDeriv_apply_of_convex hC_conv hsol.1.1 u).neg
    have hD₂_closed : IsClosed (-D₂) :=
      ((isClosed_graphicalDeriv Q pBar (A xBar) u).preimage A.continuous).preimage continuous_neg
    have hD₂_conv : Convex ℝ (-D₂) :=
      ((convex_graphicalDeriv_apply_of_convex hQ_conv hsol.1.2 u).linear_preimage A.toLinearMap).neg
    have hψ_eq : ψ u = VariationalAnalysis.supportFun
        (VariationalAnalysis.evalPairing X) ((-D₁) ∩ (-D₂)) vStar := by
      rcases hqual_u u with ⟨x₀, hx₀₁, hx₀₂⟩ | ⟨h0_int, hbdd⟩
      · refine (supportFun_inter_eq_infConv_strongDual hD₁_closed hD₁_conv hD₂_closed hD₂_conv
          (.inl ⟨-x₀, mem_interior_neg_set hx₀₁, Set.neg_mem_neg.mpr hx₀₂⟩) vStar).symm
      · have h0_neg : (0 : X) ∈ interior ((-D₁) - (-D₂)) := by
          rw [neg_sub_set_eq]; simpa using mem_interior_neg_set h0_int
        rcases hbdd with hbdd₁ | hbdd₂
        · have h0_swap : (0 : X) ∈ interior ((-D₂) - (-D₁)) := by
            rw [neg_sub_neg_eq_swap]; exact h0_int
          dsimp only [ψ]
          rw [Set.inter_comm, dualSplitSupport_apply, infConv_comm]
          exact (supportFun_inter_eq_infConv_strongDual hD₂_closed hD₂_conv hD₁_closed hD₁_conv
            (.inr ⟨h0_swap, isBounded_neg_set hbdd₁⟩) vStar).symm
        · exact (supportFun_inter_eq_infConv_strongDual hD₁_closed hD₁_conv hD₂_closed hD₂_conv
            (.inr ⟨h0_neg, isBounded_neg_set hbdd₂⟩) vStar).symm
    have hneg_inter : (-D₁) ∩ (-D₂) =
        -(VariationalAnalysis.graphicalDeriv (solutionMap (fun _ ↦ A) C Q) pBar xBar u) := by
      rw [hD_sol]; ext v; simp
    rw [hψ_eq, hneg_inter]
    refine (supportFun_le_iff (VariationalAnalysis.evalPairing X)).mpr fun w hw ↦ ?_
    rw [Set.mem_neg] at hw
    rw [evalPairing_apply, EReal.coe_le_coe_iff]
    have hnonpos := (mem_polarCone_iff.mp hmem_polar) (u, -w) hw
    have hdecomp : wStar (u, -w) = uStar u - vStar w := by
      have hp : ((u, -w) : P × X) =
          ContinuousLinearMap.inl ℝ P X u - ContinuousLinearMap.inr ℝ P X w := by ext <;> simp
      rw [hp, map_sub]; rfl
    simp only [neg_apply, hdecomp] at hnonpos
    linarith
  have hψ_zero : ψ 0 = 0 := by
    refine le_antisymm ?_ ?_
    · have h0 := h_le 0
      simp only [uStar, map_zero, EReal.coe_zero] at h0
      exact h0
    · dsimp only [ψ, dualSplitSupport]
      refine le_infConv_iff.mpr fun η ↦ ?_
      have h0C : (0 : X) ∈ -VariationalAnalysis.graphicalDeriv C pBar xBar 0 := by
        rw [Set.mem_neg, neg_zero]; exact zero_mem_graphicalDeriv_zero_of_mem_graph hsol.1.1
      have h0Q : (0 : X) ∈ -(A ⁻¹' VariationalAnalysis.graphicalDeriv Q pBar (A xBar) 0) := by
        rw [Set.mem_neg, neg_zero, Set.mem_preimage, map_zero]
        exact zero_mem_graphicalDeriv_zero_of_mem_graph hsol.1.2
      exact add_nonneg
        (by simpa using le_supportFun (VariationalAnalysis.evalPairing X) h0C η)
        (by simpa using le_supportFun (VariationalAnalysis.evalPairing X) h0Q (vStar - η))
  rw [TauCeti.mem_subdifferential_iff]
  have hnegψ0 : (-ψ) 0 = 0 := by change -(ψ 0) = 0; rw [hψ_zero, neg_zero]
  refine ⟨by rw [hnegψ0]; exact EReal.coe_ne_bot 0,
    by rw [hnegψ0]; exact EReal.coe_ne_top 0, fun u ↦ ?_⟩
  rw [hnegψ0, zero_add, sub_zero, evalPairing_apply]
  change ((-uStar u : ℝ) : EReal) ≤ -(ψ u)
  rw [EReal.coe_neg]
  exact EReal.neg_le_neg_iff.mpr (h_le u)

/-! ### 5. Counterexamples and Non-Vacuity Witnesses -/

private noncomputable def halfPowerSeq : lp (fun _ : ℕ ↦ ℝ) ⊤ :=
  lp.ofAntitone ℝ (c := fun n : ℕ ↦ ⟨(1 / 2 : ℝ) ^ n, by positivity⟩) fun _ _ hmn ↦
    Subtype.mk_le_mk.mpr (pow_le_pow_of_le_one (by positivity) (by norm_num) hmn)

private noncomputable def halfDiagOp :
    lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1 :=
  lp.diagonalCLM (p := 1) halfPowerSeq

private theorem halfDiagOp_apply (x : lp (fun _ : ℕ ↦ ℝ) 1) (n : ℕ) :
    halfDiagOp x n = (1 / 2 : ℝ) ^ n * x n := by
  simp only [halfDiagOp, lp.diagonalCLM_apply]
  exact congrArg (· * x n) (lp.ofAntitone_apply ℝ _ n)

private noncomputable def l1SumFunctional :
    StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ∑' n : ℕ, x n
      map_add' := fun x y ↦
        (lp.hasSum_norm_one x).summable.of_norm.tsum_add
          (lp.hasSum_norm_one y).summable.of_norm
      map_smul' := fun r x ↦ by
        simpa [smul_eq_mul] using (lp.hasSum_norm_one x).summable.of_norm.tsum_const_smul r }
    1
    fun x ↦ by
      rw [one_mul]
      exact (norm_tsum_le_tsum_norm (lp.hasSum_norm_one x).summable).trans_eq
        (lp.hasSum_norm_one x).tsum_eq

private theorem l1SumFunctional_single (n : ℕ) :
    l1SumFunctional (lp.single 1 n (1 : ℝ)) = 1 := by
  change (∑' m : ℕ, lp.single 1 n (1 : ℝ) m) = 1
  rw [tsum_eq_single n]
  · exact lp.single_apply_self (p := 1) (E := fun _ : ℕ ↦ ℝ) n (1 : ℝ)
  · intro m hm
    exact lp.single_apply_ne (p := 1) (E := fun _ : ℕ ↦ ℝ) n (1 : ℝ) hm

/-- **Erratum 1 counterexample (`eq:dconecalrule`)**: on `X = Y = ℓ¹(ℕ, ℝ)` with `K = Set.univ`,
`H = {0}`, and the bounded diagonal operator `(A x) n = 2⁻ⁿ x n`, both `K` and `H` are closed
convex cones containing `0`, `polarCone (K ∩ A ⁻¹' H) = Set.univ`, yet the norm closure
`closure (polarCone K + adjointCLM A '' polarCone H)` is strictly smaller than `Set.univ` (it
excludes the continuous summation functional `x ↦ ∑' n, x n`). -/
theorem counterexample_dconecalrule_norm_closure :
    ∃ (A : lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1)
      (K H : Set (lp (fun _ : ℕ ↦ ℝ) 1)),
      IsClosed K ∧ Convex ℝ K ∧ (0 ∈ K) ∧ (∀ c : ℝ, 0 ≤ c → ∀ x ∈ K, c • x ∈ K) ∧
      IsClosed H ∧ Convex ℝ H ∧ (0 ∈ H) ∧ (∀ c : ℝ, 0 ≤ c → ∀ y ∈ H, c • y ∈ H) ∧
      VariationalAnalysis.polarCone (K ∩ A ⁻¹' H) = Set.univ ∧
      closure (VariationalAnalysis.polarCone K +
        VariationalAnalysis.adjointCLM A '' VariationalAnalysis.polarCone H) ≠ Set.univ := by
  refine ⟨halfDiagOp, Set.univ, {0}, isClosed_univ, convex_univ, Set.mem_univ 0,
    fun _ _ _ _ ↦ Set.mem_univ _, isClosed_singleton, convex_singleton 0,
    Set.mem_singleton 0, fun c _ y hy ↦ by simp [Set.mem_singleton_iff.mp hy], ?_, ?_⟩
  · have hinter : (Set.univ : Set (lp (fun _ : ℕ ↦ ℝ) 1)) ∩ halfDiagOp ⁻¹' {0} = {0} := by
      ext x
      simp only [Set.univ_inter, Set.mem_preimage, Set.mem_singleton_iff]
      refine ⟨fun hx ↦ lp.ext (funext fun n ↦ ?_), fun hx ↦ by simp [hx]⟩
      have hn : halfDiagOp x n = 0 := by rw [hx]; rfl
      rw [halfDiagOp_apply] at hn
      exact (mul_eq_zero.mp hn).resolve_left (pow_ne_zero n (by norm_num))
    rw [hinter]
    ext ξ
    simp [mem_polarCone_iff]
  · intro huniv
    have hmem : l1SumFunctional ∈ closure (VariationalAnalysis.polarCone (Set.univ :
        Set (lp (fun _ : ℕ ↦ ℝ) 1)) +
        VariationalAnalysis.adjointCLM halfDiagOp ''
          VariationalAnalysis.polarCone ({0} : Set (lp (fun _ : ℕ ↦ ℝ) 1))) := by
      rw [huniv]
      exact Set.mem_univ _
    have hpolar_univ :
        VariationalAnalysis.polarCone (Set.univ : Set (lp (fun _ : ℕ ↦ ℝ) 1)) = {0} := by
      ext ξ
      simp only [mem_polarCone_iff, Set.mem_univ, forall_true_left, Set.mem_singleton_iff]
      refine ⟨fun h ↦ ContinuousLinearMap.ext fun x ↦ ?_, fun h x ↦ by simp [h]⟩
      have h1 := h x
      have h2 := h (-x)
      rw [map_neg] at h2
      change ξ x = 0
      linarith
    have hpolar_zero :
        VariationalAnalysis.polarCone ({0} : Set (lp (fun _ : ℕ ↦ ℝ) 1)) = Set.univ := by
      ext ξ
      simp [mem_polarCone_iff]
    rw [hpolar_univ, hpolar_zero, Set.image_univ, Set.singleton_add] at hmem
    obtain ⟨ζ, ⟨_, ⟨yStar, rfl⟩, hy⟩, hdist⟩ :=
      Metric.mem_closure_iff.mp hmem (1 / 2) (by norm_num)
    subst hy
    simp only [zero_add] at hdist
    rw [dist_eq_norm] at hdist
    have htendsto : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * ‖yStar‖) atTop (𝓝 (0 * ‖yStar‖)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const ‖yStar‖
    rw [zero_mul] at htendsto
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htendsto (1 / 2) (by norm_num)
    have hn := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hn
    let en : lp (fun _ : ℕ ↦ ℝ) 1 := lp.single 1 N (1 : ℝ)
    have hen_norm : ‖en‖ = 1 := by simp [en, lp.norm_single]
    have hadj_en : VariationalAnalysis.adjointCLM halfDiagOp yStar en =
        (1 / 2 : ℝ) ^ N * yStar en := by
      rw [adjointCLM_apply_apply]
      have hsingle : halfDiagOp en = (1 / 2 : ℝ) ^ N • en := by
        ext m
        change halfDiagOp en m = (1 / 2 : ℝ) ^ N * en m
        rw [halfDiagOp_apply]
        rcases eq_or_ne m N with rfl | hne
        · rfl
        · dsimp only [en]
          rw [lp.single_apply_ne (p := 1) (E := fun _ : ℕ ↦ ℝ) N (1 : ℝ) hne, mul_zero, mul_zero]
      rw [hsingle, map_smul, smul_eq_mul]
    have hdiff_le : |(l1SumFunctional - VariationalAnalysis.adjointCLM halfDiagOp yStar) en| ≤
        ‖l1SumFunctional - VariationalAnalysis.adjointCLM halfDiagOp yStar‖ := by
      simpa [hen_norm] using
        (l1SumFunctional - VariationalAnalysis.adjointCLM halfDiagOp yStar).le_opNorm en
    have hadj_abs : |(1 / 2 : ℝ) ^ N * yStar en| ≤ (1 / 2 : ℝ) ^ N * ‖yStar‖ := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (by simpa [hen_norm] using yStar.le_opNorm en) (by positivity)
    rw [sub_apply] at hdiff_le
    dsimp only [en] at hdiff_le hadj_en
    rw [l1SumFunctional_single, hadj_en] at hdiff_le
    have hlower : 1 - (1 / 2 : ℝ) ^ N * ‖yStar‖ ≤
        |1 - (1 / 2 : ℝ) ^ N * yStar (lp.single 1 N (1 : ℝ))| := by
      linarith [le_abs_self (1 - (1 / 2 : ℝ) ^ N * yStar (lp.single 1 N (1 : ℝ))),
        le_abs_self ((1 / 2 : ℝ) ^ N * yStar (lp.single 1 N (1 : ℝ)))]
    linarith

private theorem posTangentConeAt_cone_zero_eq {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hK0 : (0 : E) ∈ K) (hK_cone : ∀ c : ℝ, 0 ≤ c → ∀ z ∈ K, c • z ∈ K) :
    posTangentConeAt K 0 = K := by
  ext v
  refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · rcases mem_posTangentConeAt_iff_exists_seq_pos.mp hv with ⟨h, w, hh_pos, _, hw_lim, hmem⟩
    refine hK_closed.mem_of_tendsto hw_lim (Filter.Eventually.of_forall fun n ↦ ?_)
    have h1 := hK_cone (h n)⁻¹ (inv_nonneg.mpr (hh_pos n).le) (0 + h n • w n) (hmem n)
    rwa [zero_add, inv_smul_smul₀ (hh_pos n).ne'] at h1
  · simpa using sub_mem_posTangentConeAt_of_convex hK_conv hK0 hv

private theorem closed_convex_cone_Iic_graph (k : ℝ) :
    IsClosed (SetValuedMap.graph (fun p : ℝ ↦ Set.Iic (k * p))) ∧
      Convex ℝ (SetValuedMap.graph (fun p : ℝ ↦ Set.Iic (k * p))) ∧
      posTangentConeAt (SetValuedMap.graph (fun p : ℝ ↦ Set.Iic (k * p))) (0, 0) =
        SetValuedMap.graph (fun p : ℝ ↦ Set.Iic (k * p)) := by
  have hg : SetValuedMap.graph (fun p : ℝ ↦ Set.Iic (k * p)) =
      {z : ℝ × ℝ | z.2 ≤ k * z.1} := by ext ⟨p, x⟩; rfl
  have hcl : IsClosed (SetValuedMap.graph (fun p : ℝ ↦ Set.Iic (k * p))) := by
    rw [hg]; exact isClosed_le continuous_snd (continuous_const.mul continuous_fst)
  have hcv : Convex ℝ (SetValuedMap.graph (fun p : ℝ ↦ Set.Iic (k * p))) := by
    rw [hg]; rintro ⟨p₁, x₁⟩ h₁ ⟨p₂, x₂⟩ h₂ a b ha hb hab
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Set.mem_ofPred_eq] at h₁ h₂ ⊢
    nlinarith
  refine ⟨hcl, hcv, posTangentConeAt_cone_zero_eq hcl hcv (by simp) fun c hc z hz ↦ ?_⟩
  rw [hg] at hz ⊢; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Set.mem_ofPred_eq] at hz ⊢
  nlinarith

private theorem closed_convex_cone_Ici_graph (k : ℝ) :
    IsClosed (SetValuedMap.graph (fun p : ℝ ↦ Set.Ici (k * p))) ∧
      Convex ℝ (SetValuedMap.graph (fun p : ℝ ↦ Set.Ici (k * p))) ∧
      posTangentConeAt (SetValuedMap.graph (fun p : ℝ ↦ Set.Ici (k * p))) (0, 0) =
        SetValuedMap.graph (fun p : ℝ ↦ Set.Ici (k * p)) := by
  have hg : SetValuedMap.graph (fun p : ℝ ↦ Set.Ici (k * p)) =
      {z : ℝ × ℝ | k * z.1 ≤ z.2} := by ext ⟨p, x⟩; rfl
  have hcl : IsClosed (SetValuedMap.graph (fun p : ℝ ↦ Set.Ici (k * p))) := by
    rw [hg]; exact isClosed_le (continuous_const.mul continuous_fst) continuous_snd
  have hcv : Convex ℝ (SetValuedMap.graph (fun p : ℝ ↦ Set.Ici (k * p))) := by
    rw [hg]; rintro ⟨p₁, x₁⟩ h₁ ⟨p₂, x₂⟩ h₂ a b ha hb hab
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Set.mem_ofPred_eq] at h₁ h₂ ⊢
    nlinarith
  refine ⟨hcl, hcv, posTangentConeAt_cone_zero_eq hcl hcv (by simp) fun c hc z hz ↦ ?_⟩
  rw [hg] at hz ⊢; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Set.mem_ofPred_eq] at hz ⊢
  nlinarith

/-- **Erratum 2 counterexample (`pro:noptcond2`, Eq. (4.9))**: on `P = X = Y = ℝ` with
`A = ContinuousLinearMap.id ℝ ℝ`, `C(p) = (-∞, p]`, `Q(p) = (-∞, 2p]`, and `ϑ(p, x) = 2p - x`,
`(0, 0)` is a global (hence local) solution to `(MPSFC)`, all hypotheses `(i)`–`(iv₁)` of
`pro:noptcond2` hold, and `wStar = (2, -1) ∈ frechetUpperSubdiff ϑ (0, 0)`, yet the literal
primal infimal convolution over `u ∈ ℝ` collapses to `⊥` at `0` with empty subdifferential
(so `-uStar` is absent), whereas `componentwiseOptCond` holds. -/
theorem counterexample_optcon2_primal_infconv :
    let A : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let C : ℝ → Set ℝ := fun p ↦ Set.Iic p
    let Q : ℝ → Set ℝ := fun p ↦ Set.Iic (2 * p)
    let ϑ : ℝ × ℝ → ℝ := fun z ↦ 2 * z.1 - z.2
    let wStar : StrongDual ℝ (ℝ × ℝ) :=
      (2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ
    let uStar : StrongDual ℝ ℝ := wStar.comp (ContinuousLinearMap.inl ℝ ℝ ℝ)
    let vStar : StrongDual ℝ ℝ := wStar.comp (ContinuousLinearMap.inr ℝ ℝ ℝ)
    let literalPrimalInfConv : ℝ → EReal :=
      VariationalAnalysis.infConv
        (fun u : ℝ ↦ VariationalAnalysis.supportFun (VariationalAnalysis.evalPairing ℝ)
          (-VariationalAnalysis.graphicalDeriv C 0 0 u) vStar)
        (fun u : ℝ ↦ VariationalAnalysis.supportFun (VariationalAnalysis.evalPairing ℝ)
          (-VariationalAnalysis.graphicalDeriv Q 0 0 u) vStar)
    IsLocalSolMPSFC (fun _ ↦ A) C Q ϑ 0 0 ∧
      wStar ∈ VariationalAnalysis.frechetUpperSubdiff (fun z ↦ (ϑ z : EReal)) (0, 0) ∧
      literalPrimalInfConv 0 = ⊥ ∧
      -uStar ∉ TauCeti.subdifferential (VariationalAnalysis.evalPairing ℝ)
        (-literalPrimalInfConv) 0 ∧
      -uStar ∈ TauCeti.subdifferential (VariationalAnalysis.evalPairing ℝ)
        (-dualSplitSupport A C Q 0 0 vStar) 0 := by
  dsimp only
  let A : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  let C : ℝ → Set ℝ := fun p ↦ Set.Iic p
  let Q : ℝ → Set ℝ := fun p ↦ Set.Iic (2 * p)
  let ϑ : ℝ × ℝ → ℝ := fun z ↦ 2 * z.1 - z.2
  let wStar : StrongDual ℝ (ℝ × ℝ) :=
    (2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ
  let uStar : StrongDual ℝ ℝ := wStar.comp (ContinuousLinearMap.inl ℝ ℝ ℝ)
  let vStar : StrongDual ℝ ℝ := wStar.comp (ContinuousLinearMap.inr ℝ ℝ ℝ)
  let literalPrimalInfConv : ℝ → EReal :=
    VariationalAnalysis.infConv
      (fun u : ℝ ↦ VariationalAnalysis.supportFun (VariationalAnalysis.evalPairing ℝ)
        (-VariationalAnalysis.graphicalDeriv C 0 0 u) vStar)
      (fun u : ℝ ↦ VariationalAnalysis.supportFun (VariationalAnalysis.evalPairing ℝ)
        (-VariationalAnalysis.graphicalDeriv Q 0 0 u) vStar)
  have hsol : IsLocalSolMPSFC (fun _ ↦ A) C Q ϑ 0 0 := by
    refine ⟨⟨by simp [C], by simp [A, Q]⟩, eventually_nhdsWithin_of_forall ?_⟩
    rintro ⟨p, x⟩ ⟨hxC, hxQ⟩
    simp only [C, Q, A, ContinuousLinearMap.id_apply, Set.mem_Iic] at hxC hxQ
    change 2 * (0 : ℝ) - 0 ≤ 2 * p - x; linarith
  have hwStar : wStar ∈ VariationalAnalysis.frechetUpperSubdiff (fun z ↦ (ϑ z : EReal)) (0, 0) := by
    rw [mem_frechetUpperSubdiff_coe_iff]
    refine fun ε hε ↦ Filter.Eventually.of_forall fun z ↦ ?_
    change 2 * z.1 - z.2 ≤ (2 * (0 : ℝ) - 0) + (2 * (z.1 - 0) - (z.2 - 0)) + ε * ‖z - (0, 0)‖
    linarith [mul_nonneg hε.le (norm_nonneg (z - (0, 0)))]
  have hC_eq : C = fun p : ℝ ↦ Set.Iic (1 * p) := funext fun p ↦ by simp [C]
  obtain ⟨hC_closed, hC_conv, htanC⟩ := hC_eq ▸ closed_convex_cone_Iic_graph 1
  obtain ⟨hQ_closed, hQ_conv, htanQ⟩ := closed_convex_cone_Iic_graph 2
  have hqual :
      (0 : ℝ × ℝ) ∈ interior (SetValuedMap.graph C - SetValuedMap.graph (preimageComp A Q)) := by
    have huniv : SetValuedMap.graph C - SetValuedMap.graph (preimageComp A Q) = Set.univ := by
      refine Set.eq_univ_of_forall fun ⟨a, b⟩ ↦ ?_
      refine ⟨(a, min 0 (a - b) + b), ?_, (0, min 0 (a - b)), ?_, by ext <;> simp⟩
      · change min 0 (a - b) + b ≤ a; linarith [min_le_right (0 : ℝ) (a - b)]
      · change min 0 (a - b) ≤ 2 * (0 : ℝ); linarith [min_le_left (0 : ℝ) (a - b)]
    rw [huniv, interior_univ]; exact Set.mem_univ _
  have hgderC : ∀ u : ℝ, VariationalAnalysis.graphicalDeriv C 0 0 u = Set.Iic u := fun u ↦ by
    ext v; rw [mem_graphicalDeriv_iff, htanC]; rfl
  have hgderQ : ∀ u : ℝ, VariationalAnalysis.graphicalDeriv Q 0 0 u = Set.Iic (2 * u) := fun u ↦ by
    ext v; rw [mem_graphicalDeriv_iff, htanQ]; rfl
  have hqual_u : ∀ u : ℝ,
      (interior (VariationalAnalysis.graphicalDeriv C 0 0 u) ∩
        (A ⁻¹' VariationalAnalysis.graphicalDeriv Q 0 0 u)).Nonempty ∨
      ((0 : ℝ) ∈ interior (VariationalAnalysis.graphicalDeriv C 0 0 u -
          A ⁻¹' VariationalAnalysis.graphicalDeriv Q 0 0 u) ∧
        (Bornology.IsBounded (VariationalAnalysis.graphicalDeriv C 0 0 u) ∨
          Bornology.IsBounded (A ⁻¹' VariationalAnalysis.graphicalDeriv Q 0 0 u))) := fun u ↦ by
    left; rw [hgderC u, hgderQ u, interior_Iic]
    refine ⟨min (u - 1) (2 * u), ?_, min_le_right (u - 1) (2 * u)⟩
    change min (u - 1) (2 * u) < u; linarith [min_le_left (u - 1) (2 * u)]
  have hvStar_apply : ∀ v : ℝ, vStar v = -v := fun v ↦ by simp [vStar, wStar]
  have hsupp_Iic : ∀ r : ℝ, VariationalAnalysis.supportFun (VariationalAnalysis.evalPairing ℝ)
      (-Set.Iic r) vStar = (r : EReal) := fun r ↦ le_antisymm
    ((supportFun_le_iff (VariationalAnalysis.evalPairing ℝ)).mpr fun v hv ↦ by
      rw [Set.mem_neg, Set.mem_Iic] at hv
      rw [evalPairing_apply, hvStar_apply, EReal.coe_le_coe_iff]; linarith)
    (by simpa [hvStar_apply] using
      le_supportFun (VariationalAnalysis.evalPairing ℝ) (by simp : -r ∈ -Set.Iic r) vStar)
  have hsuppC : ∀ u : ℝ, VariationalAnalysis.supportFun (VariationalAnalysis.evalPairing ℝ)
      (-VariationalAnalysis.graphicalDeriv C 0 0 u) vStar = (u : EReal) := fun u ↦ by
    rw [hgderC u]; exact hsupp_Iic u
  have hsuppQ : ∀ u : ℝ, VariationalAnalysis.supportFun (VariationalAnalysis.evalPairing ℝ)
      (-VariationalAnalysis.graphicalDeriv Q 0 0 u) vStar = ((2 * u : ℝ) : EReal) := fun u ↦ by
    rw [hgderQ u]; exact hsupp_Iic (2 * u)
  have hbot : literalPrimalInfConv 0 = ⊥ := by
    dsimp only [literalPrimalInfConv]
    rw [infConv_apply]
    simp_rw [hsuppC, hsuppQ, zero_sub, ← EReal.coe_add]
    refine eq_bot_iff.mpr ?_
    by_contra hnot
    rw [not_le] at hnot
    have hle0 : (⨅ u : ℝ, ((u + 2 * -u : ℝ) : EReal)) ≤ (0 : EReal) :=
      (iInf_le (fun u : ℝ ↦ ((u + 2 * -u : ℝ) : EReal)) 0).trans_eq (by simp)
    have hne_top : (⨅ u : ℝ, ((u + 2 * -u : ℝ) : EReal)) ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top 0) hle0
    set r : ℝ := (⨅ u : ℝ, ((u + 2 * -u : ℝ) : EReal)).toReal
    have hr_eq : (r : EReal) = ⨅ u : ℝ, ((u + 2 * -u : ℝ) : EReal) :=
      EReal.coe_toReal hne_top hnot.ne'
    have hlt := iInf_le (fun u : ℝ ↦ ((u + 2 * -u : ℝ) : EReal)) (-(r - 1))
    rw [← hr_eq, EReal.coe_le_coe_iff] at hlt
    linarith
  have hnot_sub : -uStar ∉ TauCeti.subdifferential (VariationalAnalysis.evalPairing ℝ)
      (-literalPrimalInfConv) 0 := by
    have htop0 : (-literalPrimalInfConv) 0 = ⊤ := by
      change -(literalPrimalInfConv 0) = ⊤; rw [hbot]; rfl
    rw [TauCeti.subdifferential_eq_empty_of_eq_top _ htop0]
    exact Set.notMem_empty _
  refine ⟨hsol, hwStar, hbot, hnot_sub,
    componentwiseOptCond hsol hC_closed hC_conv hQ_closed hQ_conv Function.surjective_id
      hqual hqual_u hwStar⟩

private theorem infDist_add_one_Ici_le (a x : ℝ) :
    Metric.infDist (x + 1) (Set.Ici a) ≤ Metric.infDist x (Set.Ici a) := by
  let _ : Nonempty (Set.Ici a) := ⟨⟨a, le_rfl⟩⟩
  rw [Metric.infDist_eq_iInf (x := x + 1), Metric.infDist_eq_iInf (x := x)]
  refine le_ciInf fun y ↦ ?_
  have hy1 : y.1 + 1 ∈ Set.Ici a := by
    have : a ≤ y.1 := y.2; change a ≤ y.1 + 1; linarith
  exact (ciInf_le ⟨0, by rintro _ ⟨z, rfl⟩; exact dist_nonneg⟩ ⟨y.1 + 1, hy1⟩).trans_eq
    (dist_add_right x y.1 1)

private theorem normalCone_closedThickening_Ici_props
    {a x : ℝ} {ξ : StrongDual ℝ ℝ}
    (hcone :
      ξ ∈ frechetNormalCone (closedThickening (Set.Ici a) (Metric.infDist x (Set.Ici a))) x) :
    ξ 1 ≤ 0 ∧ (‖ξ‖ = 1 → ξ 1 = -1) := by
  have hx1_mem : x + 1 ∈ closedThickening (Set.Ici a) (Metric.infDist x (Set.Ici a)) := by
    rw [mem_closedThickening_iff]; exact infDist_add_one_Ici_le a x
  have hle0 : ξ 1 ≤ 0 := by
    simpa using (mem_frechetNormalCone_iff_of_convex
      (convex_closedThickening ⟨a, show a ∈ Set.Ici a from le_rfl⟩ (convex_Ici a) _)
      (mem_closedThickening_self _ _)).mp hcone (x + 1) hx1_mem
  refine ⟨hle0, fun hnorm ↦ ?_⟩
  have habs : |ξ 1| = 1 := le_antisymm
    (by simpa [hnorm] using ξ.le_opNorm (1 : ℝ))
    (hnorm.symm.trans_le (ContinuousLinearMap.opNorm_le_bound ξ (abs_nonneg _) fun t ↦ by
      have ht : ξ t = t * ξ 1 := by
        conv_lhs => rw [← mul_one t, ← smul_eq_mul]
        rw [map_smul, smul_eq_mul]
      rw [ht, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm]))
  rcases (abs_eq zero_le_one).mp habs with h1 | hneg1
  · linarith
  · exact hneg1

private theorem norm_ge_one_of_one_le_neg_one
    {yStar xStarC : StrongDual ℝ ℝ} (hsum : yStar 1 + xStarC 1 ≤ -1) :
    1 ≤ ‖adjointCLM (ContinuousLinearMap.id ℝ ℝ) yStar + xStarC‖ := by
  have hle := (adjointCLM (ContinuousLinearMap.id ℝ ℝ) yStar + xStarC).le_opNorm (1 : ℝ)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg zero_le_one, mul_one,
    abs_of_nonpos (by change yStar 1 + xStarC 1 ≤ 0; linarith)] at hle
  change -(yStar 1 + xStarC 1) ≤ _ at hle
  linarith

private theorem witness_dualRegTau_ge_one :
    ENNReal.ofReal 1 ≤
      dualRegTau (fun _ : ℝ ↦ ContinuousLinearMap.id ℝ ℝ)
        (fun p : ℝ ↦ Set.Ici p) (fun p : ℝ ↦ Set.Ici (2 * p)) 0 0 1 := by
  refine le_min (le_sInf ?_) (le_sInf ?_)
  · rintro q ⟨p, x, yStar, xStarC, _, _, _, hyQ_cone, hyQ_norm, hxC_cone, _, rfl⟩
    have hyQ_eq := (normalCone_closedThickening_Ici_props hyQ_cone).2 hyQ_norm
    have hxC_1 := (normalCone_closedThickening_Ici_props hxC_cone).1
    exact ENNReal.ofReal_le_ofReal (norm_ge_one_of_one_le_neg_one (by linarith))
  · rintro q ⟨p, x, yStar, xStarC, _, _, _, _, hyQ_cone, _, hxC_cone, hxC_norm, rfl⟩
    have hyQ_1 : yStar 1 ≤ 0 := by
      simpa using (mem_frechetNormalCone_iff_of_convex (convex_Ici (2 * p)) hyQ_cone.1).mp
        hyQ_cone (x + 1) (by have : 2 * p ≤ x := hyQ_cone.1; change 2 * p ≤ x + 1; linarith)
    have hxC_eq := (normalCone_closedThickening_Ici_props hxC_cone).2 hxC_norm
    exact ENNReal.ofReal_le_ofReal (norm_ge_one_of_one_le_neg_one (by linarith))

/-- **Non-vacuity witness for `(MPSFC)` optimality conditions**: on `P = X = Y = ℝ` with
`A = id`, `C(p) = [p, +∞)`, `Q(p) = [2p, +∞)`, and `ϑ(p, x) = x - p`, `(0, 0)` is a global
(hence local) solution to `(MPSFC)`, `SatisfiesDRC` holds with
`ENNReal.ofReal 1 ≤ dualRegTau ... 0 0 1`, `exactPenalization_localMin` holds with `lam = 2`, and
`graphicalOptCond_no_closure`, `graphicalOptCond`, and `componentwiseOptCond` all apply with
nontrivial `wStar ≠ 0`. -/
theorem nonvacuity_mpsfc_witness :
    let A : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let C : ℝ → Set ℝ := fun p ↦ Set.Ici p
    let Q : ℝ → Set ℝ := fun p ↦ Set.Ici (2 * p)
    let ϑ : ℝ × ℝ → ℝ := fun z ↦ z.2 - z.1
    let wStar : StrongDual ℝ (ℝ × ℝ) :=
      ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ
    IsSplitFeasibleData C Q ∧
      IsLocalSolMPSFC (fun _ ↦ A) C Q ϑ 0 0 ∧
      SatisfiesDRC (fun _ ↦ A) C Q 0 0 ∧
      IsLocalMin (fun z : ℝ × ℝ ↦ ϑ z + 2 * meritFun (fun _ ↦ A) C Q z.1 z.2) (0, 0) ∧
      wStar ≠ 0 ∧
      wStar ∈ VariationalAnalysis.frechetUpperSubdiff (fun z ↦ (ϑ z : EReal)) (0, 0) ∧
      -wStar ∈ VariationalAnalysis.polarCone
          (SetValuedMap.graph (VariationalAnalysis.graphicalDeriv C 0 0)) +
        VariationalAnalysis.adjointCLM (prodLiftOp A) ''
          VariationalAnalysis.polarCone
            (SetValuedMap.graph (VariationalAnalysis.graphicalDeriv Q 0 0)) ∧
      -(wStar.comp (ContinuousLinearMap.inl ℝ ℝ ℝ)) ∈
        TauCeti.subdifferential (VariationalAnalysis.evalPairing ℝ)
          (-dualSplitSupport A C Q 0 0 (wStar.comp (ContinuousLinearMap.inr ℝ ℝ ℝ))) 0 := by
  dsimp only
  let A : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  let C : ℝ → Set ℝ := fun p ↦ Set.Ici p
  let Q : ℝ → Set ℝ := fun p ↦ Set.Ici (2 * p)
  let ϑ : ℝ × ℝ → ℝ := fun z ↦ z.2 - z.1
  let wStar : StrongDual ℝ (ℝ × ℝ) :=
    ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ
  have hdata : IsSplitFeasibleData C Q :=
    ⟨fun p ↦ ⟨⟨p, le_rfl⟩, isClosed_Ici, convex_Ici p⟩,
      fun p ↦ ⟨⟨2 * p, le_rfl⟩, isClosed_Ici, convex_Ici (2 * p)⟩⟩
  have hsol : IsLocalSolMPSFC (fun _ ↦ A) C Q ϑ 0 0 := by
    refine ⟨⟨by simp [C], by simp [A, Q]⟩, eventually_nhdsWithin_of_forall ?_⟩
    rintro ⟨p, x⟩ ⟨hxC, hxQ⟩
    simp only [C, Q, A, ContinuousLinearMap.id_apply, Set.mem_Ici] at hxC hxQ
    change (0 : ℝ) - 0 ≤ x - p; linarith
  have hdrc : SatisfiesDRC (fun _ ↦ A) C Q 0 0 :=
    ⟨1, zero_lt_one, (ENNReal.ofReal_pos.mpr zero_lt_one).trans_le witness_dualRegTau_ge_one⟩
  have hLip : LipschitzOnWith 2 ϑ Set.univ := by
    refine LipschitzOnWith.of_dist_le_mul fun z₁ _ z₂ _ ↦ ?_
    have h1 : |z₁.1 - z₂.1| ≤ dist z₁ z₂ := by
      rw [Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _
    have h2 : |z₁.2 - z₂.2| ≤ dist z₁ z₂ := by
      rw [Prod.dist_eq, Real.dist_eq]; exact le_max_right _ _
    have habs : |(z₁.2 - z₁.1) - (z₂.2 - z₂.1)| ≤ |z₁.2 - z₂.2| + |z₁.1 - z₂.1| := by
      have heq : (z₁.2 - z₁.1) - (z₂.2 - z₂.1) = (z₁.2 - z₂.2) - (z₁.1 - z₂.1) := by ring
      rw [heq]; exact abs_sub _ _
    rw [Real.dist_eq]; change |(z₁.2 - z₁.1) - (z₂.2 - z₂.1)| ≤ ((2 : ℝ≥0) : ℝ) * dist z₁ z₂
    push_cast; linarith
  have hpen := exactPenalization_localMin hdata hsol zero_lt_one zero_lt_one
    witness_dualRegTau_ge_one Filter.univ_mem hLip (lam := 2) (by norm_num)
  have hwStar_ne : wStar ≠ 0 := by
    intro h0
    have h1 : wStar (0, 1) = (0 : StrongDual ℝ (ℝ × ℝ)) (0, 1) := by rw [h0]
    simp [wStar] at h1
  have hwStar_mem :
      wStar ∈ VariationalAnalysis.frechetUpperSubdiff (fun z ↦ (ϑ z : EReal)) (0, 0) := by
    rw [mem_frechetUpperSubdiff_coe_iff]
    refine fun ε hε ↦ Filter.Eventually.of_forall fun z ↦ ?_
    change z.2 - z.1 ≤ ((0 : ℝ) - 0) + ((z.2 - 0) - (z.1 - 0)) + ε * ‖z - (0, 0)‖
    linarith [mul_nonneg hε.le (norm_nonneg (z - (0, 0)))]
  have hC_eq : C = fun p : ℝ ↦ Set.Ici (1 * p) := funext fun p ↦ by simp [C]
  obtain ⟨hC_closed, hC_conv, htanC⟩ := hC_eq ▸ closed_convex_cone_Ici_graph 1
  obtain ⟨hQ_closed, hQ_conv, htanQ⟩ := closed_convex_cone_Ici_graph 2
  have hqual :
      (0 : ℝ × ℝ) ∈ interior (SetValuedMap.graph C - SetValuedMap.graph (preimageComp A Q)) := by
    have huniv : SetValuedMap.graph C - SetValuedMap.graph (preimageComp A Q) = Set.univ := by
      refine Set.eq_univ_of_forall fun ⟨a, b⟩ ↦ ?_
      refine ⟨(a, max a b), ?_, (0, max a b - b), ?_, by ext <;> simp⟩
      · exact le_max_left a b
      · change 2 * (0 : ℝ) ≤ max a b - b; linarith [le_max_right a b]
    rw [huniv, interior_univ]; exact Set.mem_univ _
  have hqual_u : ∀ u : ℝ,
      (interior (VariationalAnalysis.graphicalDeriv C 0 0 u) ∩
        (A ⁻¹' VariationalAnalysis.graphicalDeriv Q 0 0 u)).Nonempty ∨
      ((0 : ℝ) ∈ interior (VariationalAnalysis.graphicalDeriv C 0 0 u -
          A ⁻¹' VariationalAnalysis.graphicalDeriv Q 0 0 u) ∧
        (Bornology.IsBounded (VariationalAnalysis.graphicalDeriv C 0 0 u) ∨
          Bornology.IsBounded (A ⁻¹' VariationalAnalysis.graphicalDeriv Q 0 0 u))) := fun u ↦ by
    left
    have hgderC : VariationalAnalysis.graphicalDeriv C 0 0 u = Set.Ici u := by
      ext v; rw [mem_graphicalDeriv_iff, htanC]; rfl
    have hgderQ : VariationalAnalysis.graphicalDeriv Q 0 0 u = Set.Ici (2 * u) := by
      ext v; rw [mem_graphicalDeriv_iff, htanQ]; rfl
    rw [hgderC, hgderQ, interior_Ici]
    refine ⟨max (u + 1) (2 * u), ?_, le_max_right (u + 1) (2 * u)⟩
    change u < max (u + 1) (2 * u); linarith [le_max_left (u + 1) (2 * u)]
  have hopt1 : -wStar ∈ VariationalAnalysis.polarCone
      (SetValuedMap.graph (VariationalAnalysis.graphicalDeriv C 0 0)) +
    VariationalAnalysis.adjointCLM (prodLiftOp A) ''
      VariationalAnalysis.polarCone
        (SetValuedMap.graph (VariationalAnalysis.graphicalDeriv Q 0 0)) :=
    graphicalOptCond_no_closure hsol hC_closed hC_conv hQ_closed hQ_conv
      Function.surjective_id hqual (Set.neg_mem_neg.mpr hwStar_mem)
  exact ⟨hdata, hsol, hdrc, hpen, hwStar_ne, hwStar_mem, hopt1,
    componentwiseOptCond hsol hC_closed hC_conv hQ_closed hQ_conv
      Function.surjective_id hqual hqual_u hwStar_mem⟩

end

end Papers.arxiv_2608_28319
