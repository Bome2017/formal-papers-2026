module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Will Asness, Brendan Keith, Boyan Lazarov,
   Anton Malandii, Stan Uryasev, "Exponential Adaptive Smoothing and Importance Sampling for
   Optimization of the Conditional Value-at-Risk", arXiv:2606.11515,
   https://arxiv.org/abs/2606.11515. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Papers.arxiv_2606_11515.Defs
public import Papers.arxiv_2606_11515.BlockProximal

import PaperLib.Analysis.Convex.FenchelRockafellar
import Papers.arxiv_2606_11515.BregmanProximal
import Papers.arxiv_2606_11515.FermiDiracEpiCVaR

/-!
# Optimality Conditions, Block Size Requirement, and Boundary-Collapse Contrast

This module formalizes Section 2.5, Remark `rem:PD_block_sampling`, and the Section 5.2.1
boundary-collapse contrast from Will Asness, Brendan Keith, Boyan Lazarov, Anton Malandii, and
Stan Uryasev, *"Exponential Adaptive Smoothing and Importance Sampling for Optimization of the
Conditional Value-at-Risk"* (`arXiv:2606.11515`), using only standard Lean axioms:

- Differentiable and nonsmooth convex first-order optimality conditions for full and block
  subproblems (`thm:OptimalityConditions`, `cor:BlockOpt`);
- Triviality of size-one block updates (`block_size_one_trivial`, `rem:SizeofBlock`);
- Concrete witness (`quadratic_prox_hits_boundary_witness`) contrasting quadratic proximal
  boundary collapse against Fermi–Dirac interior preservation (`rem:PD_block_sampling`, Sec. 5.2.1).
-/

public section

namespace Papers.arxiv_2606_11515

open Filter Metric Set Topology
open scoped InnerProductSpace

/-! ### Section 4: Optimality Conditions (`thm:OptimalityConditions`, `cor:BlockOpt`,
`rem:SizeofBlock`) -/

private lemma neg_sum_grad_mem_normalCone_of_isMinOn {n d : ℕ}
    {X_set : Set (EuclideanSpace ℝ (Fin d))} (hX_conv : Convex ℝ X_set)
    {F : EuclideanSpace ℝ (Fin d) → Fin n → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d)}
    {xBar : EuclideanSpace ℝ (Fin d)} (hxBar : xBar ∈ X_set)
    (hgrad : ∀ i, HasGradientAt (fun x ↦ F x i) (gradF i) xBar)
    {q : EuclideanSpace ℝ (Fin n)}
    (hmin : IsMinOn (fun x ↦ discreteExpectation q (F x)) X_set xBar) :
    -(∑ i : Fin n, q i • gradF i) ∈ Optimization.normalCone X_set xBar := by
  rw [Optimization.mem_normalCone_iff]
  refine ⟨hxBar, fun y hy ↦ ?_⟩
  let g : EuclideanSpace ℝ (Fin d) := ∑ i : Fin n, q i • gradF i
  have hF_grad : HasGradientAt (fun x ↦ discreteExpectation q (F x)) g xBar := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hsum : HasFDerivAt (fun x ↦ ∑ i : Fin n, q i * F x i)
        (∑ i : Fin n, q i •
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradF i)) xBar :=
      HasFDerivAt.fun_sum fun i _ ↦ (hgrad i).hasFDerivAt.const_mul (q i)
    have heq : (∑ i : Fin n, q i •
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradF i)) =
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) g := by
      simp only [g, map_sum, map_smul]
    rw [heq] at hsum
    simpa only [discreteExpectation_def] using hsum
  have hline : HasDerivAt (fun t : ℝ ↦ xBar + t • (y - xBar)) (y - xBar) (0 : ℝ) := by
    simpa [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (y - xBar)).const_add xBar
  have hcomp : HasDerivAt (fun t : ℝ ↦ discreteExpectation q (F (xBar + t • (y - xBar))))
      ⟪g, y - xBar⟫_ℝ (0 : ℝ) := by
    have h0 : HasFDerivAt (fun x ↦ discreteExpectation q (F x))
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) g)
        (xBar + (0 : ℝ) • (y - xBar)) := by simpa using hF_grad.hasFDerivAt
    simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      h0.comp_hasDerivAt (0 : ℝ) hline
  have hslope : Tendsto (fun t : ℝ ↦
      slope (fun s ↦ discreteExpectation q (F (xBar + s • (y - xBar)))) 0 t)
      (𝓝[>] 0) (𝓝 ⟪g, y - xBar⟫_ℝ) :=
    (hasDerivAt_iff_tendsto_slope.mp hcomp).mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi (0 : ℝ)) fun _ ht ↦ (Set.mem_Ioi.mp ht).ne')
  have hnn : ∀ᶠ t : ℝ in 𝓝[>] 0,
      0 ≤ slope (fun s ↦ discreteExpectation q (F (xBar + s • (y - xBar)))) 0 t := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hmem : xBar + t • (y - xBar) ∈ X_set := by
      rw [show xBar + t • (y - xBar) = (1 - t) • xBar + t • y by
        rw [smul_sub, sub_smul, one_smul]; abel]
      exact hX_conv hxBar hy (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    rw [slope_def_field, sub_zero, zero_smul, add_zero]
    exact div_nonneg (sub_nonneg.mpr (hmin hmem)) ht.1.le
  have hge : 0 ≤ ⟪g, y - xBar⟫_ℝ := ge_of_tendsto hslope hnn
  rw [inner_neg_left]
  linarith

private lemma convex_epigraph_coe_of_convexOn {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ConvexOn ℝ Set.univ f) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | (f p.1 : EReal) ≤ (p.2 : EReal)} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
  change f (a • p₁.1 + b • p₂.1) ≤ a * p₁.2 + b * p₂.2
  have h := hf.2 (Set.mem_univ p₁.1) (Set.mem_univ p₂.1) ha hb hab
  simp only [smul_eq_mul] at h
  nlinarith

private lemma convex_epigraph_erealIndicator {d : ℕ} {X_set : Set (EuclideanSpace ℝ (Fin d))}
    (hX_conv : Convex ℝ X_set) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ |
      Optimization.erealIndicator X_set p.1 ≤ (p.2 : EReal)} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hp₁ hp₂ ⊢
  have h1 : p₁.1 ∈ X_set := by
    by_contra hnot
    rw [Optimization.erealIndicator_of_notMem hnot] at hp₁
    exact EReal.coe_ne_top p₁.2 (top_le_iff.mp hp₁)
  have h2 : p₂.1 ∈ X_set := by
    by_contra hnot
    rw [Optimization.erealIndicator_of_notMem hnot] at hp₂
    exact EReal.coe_ne_top p₂.2 (top_le_iff.mp hp₂)
  rw [Optimization.erealIndicator_of_mem h1] at hp₁
  rw [Optimization.erealIndicator_of_mem h2] at hp₂
  have h1' : (0 : ℝ) ≤ p₁.2 := by exact_mod_cast hp₁
  have h2' : (0 : ℝ) ≤ p₂.2 := by exact_mod_cast hp₂
  change Optimization.erealIndicator X_set (a • p₁.1 + b • p₂.1) ≤
    ((a * p₁.2 + b * p₂.2 : ℝ) : EReal)
  rw [Optimization.erealIndicator_of_mem (hX_conv h1 h2 ha hb hab)]
  exact_mod_cast (show (0 : ℝ) ≤ a * p₁.2 + b * p₂.2 by nlinarith)

private lemma subdifferential_innerₗ_finset_sum {n d : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i)) (hf_cont : ∀ i, Continuous (f i))
    (x : EuclideanSpace ℝ (Fin d)) (s : Finset (Fin n)) {v : EuclideanSpace ℝ (Fin d)}
    (hv : v ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
      (fun z ↦ ((∑ i ∈ s, f i z : ℝ) : EReal)) x) :
    ∃ w : Fin n → EuclideanSpace ℝ (Fin d),
      v = ∑ i ∈ s, w i ∧
      ∀ i ∈ s, w i ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
        (fun z ↦ (f i z : EReal)) x := by
  classical
  induction s using Finset.induction_on generalizing v with
  | empty =>
    have hv0 : v = 0 := by
      have hle := TauCeti.add_le_of_mem_subdifferential
        (innerₗ (EuclideanSpace ℝ (Fin d))) hv (x + v)
      simp only [Finset.sum_empty, EReal.coe_zero, zero_add, innerₗ_apply_apply,
        add_sub_cancel_left, real_inner_self_eq_norm_sq] at hle
      have hnorm : ‖v‖ ^ 2 ≤ 0 := by exact_mod_cast hle
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg v])
    exact ⟨0, by simp [hv0], fun _ hi ↦ (Finset.notMem_empty _ hi).elim⟩
  | @insert a s ha ih =>
    have hfn_eq : (fun z ↦ ((∑ i ∈ insert a s, f i z : ℝ) : EReal)) =
        (fun z ↦ (f a z : EReal)) + (fun z ↦ ((∑ i ∈ s, f i z : ℝ) : EReal)) := by
      ext z
      simp only [Finset.sum_insert ha, EReal.coe_add, Pi.add_apply]
    rw [hfn_eq] at hv
    have hs_conv : ConvexOn ℝ Set.univ (fun z ↦ ∑ i ∈ s, f i z) :=
      ⟨convex_univ, fun z₁ _ z₂ _ c₁ c₂ hc₁ hc₂ hsum ↦ by
        simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        simpa only [smul_eq_mul] using
          (hf_conv i).2 (Set.mem_univ z₁) (Set.mem_univ z₂) hc₁ hc₂ hsum⟩
    have hs_cont : Continuous (fun z ↦ ∑ i ∈ s, f i z) :=
      continuous_finsetSum s fun i _ ↦ hf_cont i
    have hqual : ∃ x₀ : EuclideanSpace ℝ (Fin d),
        (f a x₀ : EReal) ≠ ⊤ ∧ ((∑ i ∈ s, f i x₀ : ℝ) : EReal) ≠ ⊤ ∧
        ∃ M : ℝ, ∀ᶠ z in 𝓝 x₀, ((∑ i ∈ s, f i z : ℝ) : EReal) ≤ (M : EReal) := by
      refine ⟨x, EReal.coe_ne_top _, EReal.coe_ne_top _, (∑ i ∈ s, f i x) + 1, ?_⟩
      filter_upwards [(hs_cont.continuousAt.eventually (Iio_mem_nhds (by linarith :
        ∑ i ∈ s, f i x < (∑ i ∈ s, f i x) + 1)))] with z hz
      exact EReal.coe_le_coe_iff.mpr hz.le
    rw [TauCeti.subdifferential_innerₗ_add_eq
      (convex_epigraph_coe_of_convexOn (hf_conv a))
      (convex_epigraph_coe_of_convexOn hs_conv)
      (fun _ ↦ EReal.coe_ne_bot _) (fun _ ↦ EReal.coe_ne_bot _) hqual x] at hv
    obtain ⟨va, hva, vs, hvs, rfl⟩ := Set.mem_add.mp hv
    obtain ⟨w, hw_sum, hw_mem⟩ := ih hvs
    refine ⟨Function.update w a va, ?_, ?_⟩
    · rw [Finset.sum_insert ha, Function.update_self, hw_sum]
      congr 1
      exact Finset.sum_congr rfl fun i hi ↦
        (Function.update_of_ne (ne_of_mem_of_not_mem hi ha) _ _).symm
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | his
      · simpa only [Function.update_self] using hva
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem his ha)]
        exact hw_mem i his

private lemma exists_subgrad_normalCone_of_isMinOn_pos {n d : ℕ}
    {X_set : Set (EuclideanSpace ℝ (Fin d))} (hX_conv : Convex ℝ X_set)
    {F : EuclideanSpace ℝ (Fin d) → Fin n → ℝ}
    (hF_conv : ∀ i, ConvexOn ℝ Set.univ (fun x ↦ F x i))
    (hF_cont : ∀ i, Continuous (fun x ↦ F x i))
    {q : EuclideanSpace ℝ (Fin n)} (hq : ∀ i, 0 < q i)
    {xBar : EuclideanSpace ℝ (Fin d)} (hxBar : xBar ∈ X_set)
    (hmin : IsMinOn (fun x ↦ discreteExpectation q (F x)) X_set xBar) :
    ∃ gF : Fin n → EuclideanSpace ℝ (Fin d),
      (∀ i y, F xBar i + ⟪gF i, y - xBar⟫_ℝ ≤ F y i) ∧
      -(∑ i : Fin n, q i • gF i) ∈ Optimization.normalCone X_set xBar := by
  have h0_mem : (0 : EuclideanSpace ℝ (Fin d)) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
        (Optimization.erealIndicator X_set +
          fun z ↦ (discreteExpectation q (F z) : EReal)) xBar := by
    rw [← Optimization.erealSubdifferential_def, Optimization.mem_erealSubdifferential_iff]
    simp only [Pi.add_apply, Optimization.erealIndicator_of_mem hxBar, zero_add, inner_zero_left,
      EReal.coe_zero, add_zero]
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun y ↦ ?_⟩
    by_cases hy : y ∈ X_set
    · rw [Optimization.erealIndicator_of_mem hy, zero_add, EReal.coe_le_coe_iff]
      exact hmin hy
    · rw [Optimization.erealIndicator_of_notMem hy, EReal.top_add_coe]
      exact le_top
  have hsum_conv : ConvexOn ℝ Set.univ (fun z ↦ discreteExpectation q (F z)) :=
    ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ by
      simp only [discreteExpectation_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi := (hF_conv i).2 (Set.mem_univ z₁) (Set.mem_univ z₂) ha hb hab
      simp only [smul_eq_mul] at hi
      nlinarith [hq i]⟩
  have hsum_cont : Continuous (fun z ↦ discreteExpectation q (F z)) := by
    rw [show (fun z ↦ discreteExpectation q (F z)) = fun z ↦ ∑ i : Fin n, q i * F z i from
      funext fun z ↦ discreteExpectation_def q (F z)]
    exact continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul (hF_cont i)
  have hqual : ∃ x₀ : EuclideanSpace ℝ (Fin d),
      Optimization.erealIndicator X_set x₀ ≠ ⊤ ∧
      (discreteExpectation q (F x₀) : EReal) ≠ ⊤ ∧
      ∃ M : ℝ, ∀ᶠ z in 𝓝 x₀, (discreteExpectation q (F z) : EReal) ≤ (M : EReal) := by
    refine ⟨xBar, by rw [Optimization.erealIndicator_of_mem hxBar]; exact EReal.zero_ne_top,
      EReal.coe_ne_top _, discreteExpectation q (F xBar) + 1, ?_⟩
    filter_upwards [(hsum_cont.continuousAt.eventually (Iio_mem_nhds (by linarith :
      discreteExpectation q (F xBar) < discreteExpectation q (F xBar) + 1)))] with z hz
    exact EReal.coe_le_coe_iff.mpr hz.le
  rw [TauCeti.subdifferential_innerₗ_add_eq (convex_epigraph_erealIndicator hX_conv)
    (convex_epigraph_coe_of_convexOn hsum_conv) (Optimization.erealIndicator_ne_bot X_set)
    (fun _ ↦ EReal.coe_ne_bot _) hqual xBar] at h0_mem
  obtain ⟨u, hu, v, hv, huv⟩ := Set.mem_add.mp h0_mem
  have hu_nc : u ∈ Optimization.normalCone X_set xBar := by
    rw [← Optimization.erealSubdifferential_erealIndicator_eq_normalCone,
      Optimization.erealSubdifferential_def]
    exact hu
  have hv_sum : v ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
      (fun z ↦ ((∑ i ∈ Finset.univ, q i * F z i : ℝ) : EReal)) xBar := by
    simpa only [discreteExpectation_def] using hv
  obtain ⟨w, hw_eq, hw_mem⟩ := subdifferential_innerₗ_finset_sum
    (f := fun i z ↦ q i * F z i)
    (fun i ↦ (hF_conv i).smul (hq i).le) (fun i ↦ continuous_const.mul (hF_cont i))
    xBar Finset.univ hv_sum
  let gF : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ (q i)⁻¹ • w i
  refine ⟨gF, fun i y ↦ ?_, ?_⟩
  · have hle := TauCeti.add_le_of_mem_subdifferential
      (innerₗ (EuclideanSpace ℝ (Fin d))) (hw_mem i (Finset.mem_univ i)) y
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, innerₗ_apply_apply, real_inner_comm] at hle
    have hqi : 0 < q i := hq i
    have hinner : ⟪gF i, y - xBar⟫_ℝ = (q i)⁻¹ * ⟪w i, y - xBar⟫_ℝ := by
      simp only [gF, real_inner_smul_left]
    rw [hinner]
    have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hqi.le)
    rw [mul_add, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hqi.ne', one_mul, one_mul] at hmul
    exact hmul
  · have hsum_gF : ∑ i : Fin n, q i • gF i = v := by
      rw [hw_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [gF, smul_smul, mul_inv_cancel₀ (hq i).ne', one_smul]
    rw [hsum_gF, show -v = u from eq_neg_of_add_eq_zero_left huv |>.symm]
    exact hu_nc

/-- Differentiable first-order optimality conditions for the full Bregman CVaR subproblem
(`thm:OptimalityConditions`, `eq:OptimalityConditions`). -/
theorem optimalityConditions_differentiable {n d : ℕ} {p : Fin n → ℝ} {α γ : ℝ}
    (hp : IsPositiveProbVec p) (hα : α ∈ Set.Ioo 0 1) (hγ : 0 < γ)
    {r : EuclideanSpace ℝ (Fin n)} (hr : r ∈ cvarEnvelopeInt p α)
    {X_set : Set (EuclideanSpace ℝ (Fin d))} (hX_conv : Convex ℝ X_set)
    {F : EuclideanSpace ℝ (Fin d) → Fin n → ℝ}
    (hF_conv : ∀ i, ConvexOn ℝ X_set (fun x ↦ F x i))
    {xBar : EuclideanSpace ℝ (Fin d)} (hxBar : xBar ∈ X_set)
    (hxBar_min : IsMinOn (fun x ↦ bregmanCVaR p α γ r (F x)) X_set xBar)
    {tBar : ℝ} (htBar : ∑ i, qUpdateMap p α γ r F xBar tBar i = 1)
    {gradF : Fin n → EuclideanSpace ℝ (Fin d)}
    (hgrad : ∀ i, HasGradientAt (fun x ↦ F x i) (gradF i) xBar) :
    let qBar := qUpdateMap p α γ r F xBar tBar
    ∑ i : Fin n, qBar i = 1 ∧
    -(∑ i : Fin n, qBar i • gradF i) ∈ Optimization.normalCone X_set xBar := by
  intro qBar
  have hsaddle := bregmanStep_cvar_minimax_saddle hp hα hγ hr hX_conv hF_conv
    hxBar hxBar_min htBar
  exact ⟨htBar, neg_sum_grad_mem_normalCone_of_isMinOn hX_conv hxBar hgrad hsaddle.2.1⟩

/-- Nonsmooth convex first-order optimality conditions for the full Bregman CVaR subproblem
(`thm:OptimalityConditions`, `eq:OptimalityConditions`). -/
theorem optimalityConditions_convex {n d : ℕ} {p : Fin n → ℝ} {α γ : ℝ}
    (hp : IsPositiveProbVec p) (hα : α ∈ Set.Ioo 0 1) (hγ : 0 < γ)
    {r : EuclideanSpace ℝ (Fin n)} (hr : r ∈ cvarEnvelopeInt p α)
    {X_set : Set (EuclideanSpace ℝ (Fin d))} (hX_conv : Convex ℝ X_set)
    {F : EuclideanSpace ℝ (Fin d) → Fin n → ℝ}
    (hF_cont : ∀ i, Continuous (fun x ↦ F x i))
    (hF_conv : ∀ i, ConvexOn ℝ Set.univ (fun x ↦ F x i))
    {xBar : EuclideanSpace ℝ (Fin d)} (hxBar : xBar ∈ X_set)
    (hxBar_min : IsMinOn (fun x ↦ bregmanCVaR p α γ r (F x)) X_set xBar)
    {tBar : ℝ} (htBar : ∑ i, qUpdateMap p α γ r F xBar tBar i = 1) :
    let qBar := qUpdateMap p α γ r F xBar tBar
    ∑ i : Fin n, qBar i = 1 ∧
    ∃ gF : Fin n → EuclideanSpace ℝ (Fin d),
      (∀ i y, F xBar i + ⟪gF i, y - xBar⟫_ℝ ≤ F y i) ∧
      -(∑ i : Fin n, qBar i • gF i) ∈ Optimization.normalCone X_set xBar := by
  intro qBar
  have hsaddle := bregmanStep_cvar_minimax_saddle hp hα hγ hr hX_conv
    (fun i ↦ ⟨hX_conv, fun x _ y _ a b ha hb hab ↦
      (hF_conv i).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab⟩)
    hxBar hxBar_min htBar
  have hqBar_pos : ∀ i, 0 < qBar i := fun i ↦ (mem_cvarEnvelopeInt_iff.mp hsaddle.1).1 i |>.1
  exact ⟨htBar, exists_subgrad_normalCone_of_isMinOn_pos hX_conv hF_conv hF_cont hqBar_pos
    hxBar hsaddle.2.1⟩

/-- Differentiable first-order optimality conditions for the block Bregman CVaR subproblem
(`cor:BlockOpt`, `eq:OptimalityConditions_block`). -/
theorem blockOptimalityConditions_differentiable {n d : ℕ} {p : Fin n → ℝ} {α γ : ℝ}
    (hp : IsPositiveProbVec p) (hα : α ∈ Set.Ioo 0 1) (hγ : 0 < γ)
    {r : EuclideanSpace ℝ (Fin n)} (hr : r ∈ cvarEnvelopeInt p α)
    {B : Finset (Fin n)} (hB : B.Nonempty)
    {X_set : Set (EuclideanSpace ℝ (Fin d))} (hX_conv : Convex ℝ X_set)
    {F : EuclideanSpace ℝ (Fin d) → Fin n → ℝ}
    (hF_conv : ∀ i, ConvexOn ℝ X_set (fun x ↦ F x i))
    {xHat : EuclideanSpace ℝ (Fin d)} (hxHat : xHat ∈ X_set) {tHat : ℝ}
    (hmin_xt : ∀ x ∈ X_set, ∀ t : ℝ,
      blockSubproblemObj p α γ r B F xHat tHat ≤ blockSubproblemObj p α γ r B F x t)
    {gradF : Fin n → EuclideanSpace ℝ (Fin d)}
    (hgrad : ∀ i, HasGradientAt (fun x ↦ F x i) (gradF i) xHat) :
    let qHat := qBlockUpdateMap p α γ r B F xHat tHat
    ∑ i : Fin n, qHat i = 1 ∧
    -(∑ i : Fin n, qHat i • gradF i) ∈ Optimization.normalCone X_set xHat := by
  intro qHat
  have hblk := cor_blockBregmanStep hp hα hγ hr hB hX_conv hF_conv hxHat hmin_xt
  exact ⟨(mem_cvarEnvelopeInt_iff.mp hblk.1.1).2,
    neg_sum_grad_mem_normalCone_of_isMinOn hX_conv hxHat hgrad hblk.2.2.1⟩

/-- Nonsmooth convex first-order optimality conditions for the block Bregman CVaR subproblem
(`cor:BlockOpt`, `eq:OptimalityConditions_block`). -/
theorem blockOptimalityConditions_convex {n d : ℕ} {p : Fin n → ℝ} {α γ : ℝ}
    (hp : IsPositiveProbVec p) (hα : α ∈ Set.Ioo 0 1) (hγ : 0 < γ)
    {r : EuclideanSpace ℝ (Fin n)} (hr : r ∈ cvarEnvelopeInt p α)
    {B : Finset (Fin n)} (hB : B.Nonempty)
    {X_set : Set (EuclideanSpace ℝ (Fin d))} (hX_conv : Convex ℝ X_set)
    {F : EuclideanSpace ℝ (Fin d) → Fin n → ℝ}
    (hF_cont : ∀ i, Continuous (fun x ↦ F x i))
    (hF_conv : ∀ i, ConvexOn ℝ Set.univ (fun x ↦ F x i))
    {xHat : EuclideanSpace ℝ (Fin d)} (hxHat : xHat ∈ X_set) {tHat : ℝ}
    (hmin_xt : ∀ x ∈ X_set, ∀ t : ℝ,
      blockSubproblemObj p α γ r B F xHat tHat ≤ blockSubproblemObj p α γ r B F x t) :
    let qHat := qBlockUpdateMap p α γ r B F xHat tHat
    ∑ i : Fin n, qHat i = 1 ∧
    ∃ gF : Fin n → EuclideanSpace ℝ (Fin d),
      (∀ i y, F xHat i + ⟪gF i, y - xHat⟫_ℝ ≤ F y i) ∧
      -(∑ i : Fin n, qHat i • gF i) ∈ Optimization.normalCone X_set xHat := by
  intro qHat
  have hblk := cor_blockBregmanStep hp hα hγ hr hB hX_conv
    (fun i ↦ ⟨hX_conv, fun x _ y _ a b ha hb hab ↦
      (hF_conv i).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab⟩)
    hxHat hmin_xt
  have hqHat_pos : ∀ i, 0 < qHat i := fun i ↦ (mem_cvarEnvelopeInt_iff.mp hblk.1.1).1 i |>.1
  exact ⟨(mem_cvarEnvelopeInt_iff.mp hblk.1.1).2,
    exists_subgrad_normalCone_of_isMinOn_pos hX_conv hF_conv hF_cont hqHat_pos
      hxHat hblk.2.2.1⟩

/-- Triviality of block updates of size at most one (`rem:SizeofBlock`): when `B.card ≤ 1` and
`∑ i, r i = 1`, every point of `cvarBlockSlice p α r B` equals `r`, and any unit-sum block update
`qBlockUpdateMap p α γ r B F x t` equals `r`. -/
theorem block_size_one_trivial {n d : ℕ} {p : Fin n → ℝ} {α γ : ℝ}
    {r : EuclideanSpace ℝ (Fin n)} (hr : ∑ i : Fin n, r i = 1)
    {B : Finset (Fin n)} (hB : B.card ≤ 1)
    (F : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    (∀ q ∈ cvarBlockSlice p α r B, q = r) ∧
    (∑ i : Fin n, qBlockUpdateMap p α γ r B F x t i = 1 →
      qBlockUpdateMap p α γ r B F x t = r) := by
  have haux : ∀ q : EuclideanSpace ℝ (Fin n),
      ∑ i : Fin n, q i = 1 → (∀ i, i ∉ B → q i = r i) → q = r := by
    intro q hq_sum hq_out
    ext j
    by_cases hj : j ∈ B
    · have hB_eq : B = {j} := Finset.card_le_one.mp hB |> fun hsub ↦
        Finset.Subset.antisymm (fun i hi ↦ Finset.mem_singleton.mpr (hsub i hi j hj))
          (Finset.singleton_subset_iff.mpr hj)
      have h1 : q j + ∑ i ∈ Bᶜ, q i = 1 := by
        have := Finset.sum_add_sum_compl B (fun i ↦ q i)
        rw [show ∑ i ∈ B, q i = q j by rw [hB_eq, Finset.sum_singleton], hq_sum] at this
        exact this
      have h2 : r j + ∑ i ∈ Bᶜ, r i = 1 := by
        have := Finset.sum_add_sum_compl B (fun i ↦ r i)
        rw [show ∑ i ∈ B, r i = r j by rw [hB_eq, Finset.sum_singleton], hr] at this
        exact this
      have h3 : ∑ i ∈ Bᶜ, q i = ∑ i ∈ Bᶜ, r i :=
        Finset.sum_congr rfl fun i hi ↦ hq_out i (Finset.mem_compl.mp hi)
      linarith
    · exact hq_out j hj
  refine ⟨fun q hq ↦ haux q (mem_cvarEnvelope_iff.mp (mem_cvarBlockSlice_iff.mp hq).1).2
      (mem_cvarBlockSlice_iff.mp hq).2,
    fun hsum ↦ haux _ hsum fun i hi ↦ ?_⟩
  rw [qBlockUpdateMap_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hi]

/-! ### Section 5: Interior Preservation vs. Quadratic Prox Boundary Collapse
(`rem:PD_block_sampling`, Section 5.2.1 BPD) -/

/-- Concrete witness contrasting quadratic proximal boundary collapse against Fermi–Dirac interior
preservation (`rem:PD_block_sampling`, Section 5.2.1): on `n = 2`, `p = (1/2, 1/2)`, `α = 1/2`,
`r = (1/2, 1/2) ∈ cvarEnvelopeInt p α`, `γ = 2`, `X_set = {0}`, `F _ = ![1, 0]`, the unique
quadratic proximal minimizer on `cvarEnvelope p α` is `qQuad = (1, 0) ∉ cvarEnvelopeInt p α`
(with `qQuad 1 = 0`), whereas the Fermi–Dirac Bregman proximal minimizer `qBar` remains strictly
in `cvarEnvelopeInt p α`. -/
theorem quadratic_prox_hits_boundary_witness :
    let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let α : ℝ := 1 / 2
    let γ : ℝ := 2
    let r : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ 1 / 2)
    let X_set : Set (EuclideanSpace ℝ (Fin 1)) := {0}
    let F : EuclideanSpace ℝ (Fin 1) → Fin 2 → ℝ := fun _ ↦ ![1, 0]
    let qQuad : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    IsPositiveProbVec p ∧
    α ∈ Set.Ioo 0 1 ∧
    r ∈ cvarEnvelopeInt p α ∧
    qQuad ∈ cvarEnvelope p α ∧
    qQuad ∉ cvarEnvelopeInt p α ∧
    qQuad 1 = 0 ∧
    IsMinOn (fun q ↦ (γ : EReal) * dualObjective X_set F q +
        bregmanDivEReal Set.univ VariationalAnalysis.halfNormSq q r)
      (cvarEnvelope p α) qQuad ∧
    (∀ q ∈ cvarEnvelope p α,
      IsMinOn (fun z ↦ (γ : EReal) * dualObjective X_set F z +
        bregmanDivEReal Set.univ VariationalAnalysis.halfNormSq z r)
        (cvarEnvelope p α) q → q = qQuad) ∧
    ∃ tBar : ℝ,
      let qBar := qUpdateMap p α γ r F 0 tBar
      qBar ∈ cvarEnvelopeInt p α ∧
      IsMinOn (fun q ↦ (γ : EReal) * dualObjective X_set F q +
          bregmanDivEReal (cvarBox p α) (fermiDiracEReal p α) q r)
        (cvarEnvelope p α) qBar := by
  intro p α γ r X_set F qQuad
  have hp : IsPositiveProbVec p :=
    isPositiveProbVec_iff.mpr ⟨fun _ ↦ by norm_num, by norm_num [p]⟩
  have hα : α ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hγ : 0 < γ := by norm_num
  have hr : r ∈ cvarEnvelopeInt p α := probVec_mem_cvarEnvelopeInt hp hα
  have hqQuad_env : qQuad ∈ cvarEnvelope p α := by
    rw [mem_cvarEnvelope_iff]
    refine ⟨fun i ↦ ?_, by norm_num [qQuad, Fin.sum_univ_two]⟩
    fin_cases i <;> norm_num [qQuad, p, α]
  have hqQuad_notInt : qQuad ∉ cvarEnvelopeInt p α := by
    rw [mem_cvarEnvelopeInt_iff]
    intro h
    have h1 := (h.1 1).1
    norm_num [qQuad] at h1
  have hqQuad_zero : qQuad 1 = 0 := by norm_num [qQuad]
  have hobj_eval : ∀ q ∈ cvarEnvelope p α,
      (γ : EReal) * dualObjective X_set F q +
        bregmanDivEReal Set.univ VariationalAnalysis.halfNormSq q r =
      ((q 0 ^ 2 - 3 * q 0 + 1 / 4 : ℝ) : EReal) := by
    intro q hq
    have hq_sum : q 0 + q 1 = 1 := by
      simpa [Fin.sum_univ_two] using (mem_cvarEnvelope_iff.mp hq).2
    have hphi : dualObjective X_set F q = ((-q 0 : ℝ) : EReal) := by
      rw [dualObjective_eq_iSup_neg (mem_cvarEnvelope_iff.mp hq).2]
      simp only [X_set, iSup_singleton, discreteExpectation_apply, Fin.sum_univ_two, F,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero]
    rw [hphi, bregmanDivEReal_halfNormSq_eq, ← EReal.coe_mul, ← EReal.coe_add,
      EReal.coe_eq_coe_iff, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, r, γ]
    have hq1 : q 1 = 1 - q 0 := by linarith
    rw [hq1]
    ring
  have hqQuad_val : (γ : EReal) * dualObjective X_set F qQuad +
      bregmanDivEReal Set.univ VariationalAnalysis.halfNormSq qQuad r =
      (((-7 / 4 : ℝ) : ℝ) : EReal) := by
    rw [hobj_eval qQuad hqQuad_env]
    norm_num [qQuad]
  have hquad_min : IsMinOn (fun q ↦ (γ : EReal) * dualObjective X_set F q +
      bregmanDivEReal Set.univ VariationalAnalysis.halfNormSq q r)
      (cvarEnvelope p α) qQuad := by
    intro q hq
    dsimp only [Set.mem_ofPred_eq]
    rw [hqQuad_val, hobj_eval q hq, EReal.coe_le_coe_iff]
    have hq0_le : q 0 ≤ 1 := by
      have := ((mem_cvarEnvelope_iff.mp hq).1 0).2
      norm_num [p, α] at this
      exact this
    nlinarith
  have hquad_uniq : ∀ q ∈ cvarEnvelope p α,
      IsMinOn (fun z ↦ (γ : EReal) * dualObjective X_set F z +
        bregmanDivEReal Set.univ VariationalAnalysis.halfNormSq z r)
        (cvarEnvelope p α) q → q = qQuad := by
    intro q hq hmin_q
    have hle := hmin_q hqQuad_env
    dsimp only [Set.mem_ofPred_eq] at hle
    rw [hobj_eval q hq, hqQuad_val, EReal.coe_le_coe_iff] at hle
    have hq0_le : q 0 ≤ 1 := by
      have := ((mem_cvarEnvelope_iff.mp hq).1 0).2
      norm_num [p, α] at this
      exact this
    have hq0_eq : q 0 = 1 := by nlinarith
    have hq1_eq : q 1 = 0 := by
      have hq_sum : q 0 + q 1 = 1 := by
        simpa [Fin.sum_univ_two] using (mem_cvarEnvelope_iff.mp hq).2
      linarith
    ext i
    fin_cases i
    · simpa [qQuad] using hq0_eq
    · simpa [qQuad] using hq1_eq
  obtain ⟨tBar, htBar_sum, _⟩ :=
    existsUnique_sum_fermiDiracSigmoid_eq_one hp hα hγ r (F 0)
  have htBar_q : ∑ i, qUpdateMap p α γ r F 0 tBar i = 1 := by
    have hqeq : qUpdateMap p α γ r F 0 tBar =
        fermiDiracSigmoid p α
          (fermiDiracGrad p α r + γ • WithLp.toLp 2 (fun i ↦ F 0 i - tBar)) := by
      ext i
      simp [qUpdateMap_apply, fermiDiracSigmoid_apply]
    rw [hqeq]
    exact htBar_sum
  have hprox := lem_prox_cvar (F := F) hp hα hγ hr (convex_singleton (0 : EuclideanSpace ℝ (Fin 1)))
    (fun _ ↦ convexOn_const _ (convex_singleton _))
    (Set.mem_singleton (0 : EuclideanSpace ℝ (Fin 1)))
    (fun x hx ↦ by dsimp only [Set.mem_ofPred_eq]; rw [Set.mem_singleton_iff.mp hx]) htBar_q
  refine ⟨hp, hα, hr, hqQuad_env, hqQuad_notInt, hqQuad_zero, hquad_min, hquad_uniq,
    tBar, hprox.1, fun q hq ↦ hprox.2.2.2.1 (Set.mem_univ q)⟩

end Papers.arxiv_2606_11515

end
