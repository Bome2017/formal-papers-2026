module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacopo Borsotti, "The entry-exit function
   and nilpotent corrections in multidimensional slow-fast systems", arXiv:2610.15670,
   https://arxiv.org/abs/2610.15670. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Monotone.Defs
public import Mathlib.Topology.NhdsWithin
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.Ring
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Uniform $C^1$ Compact-Rectangle Bounds and Asymptotic Root Lemmas

Reusable real-analytic and asymptotic toolkit supporting the entry-exit and competing-mode
analysis of `arXiv:2610.15670`, formalized under standard Lean axioms.

## Main declarations

- `exists_pos_Icc_prod_subset_open`, `exists_pos_Icc_prod_zero_subset_open`:
  tube extraction of a padded compact rectangle `[a - δ, b + δ] × [-ε₀, ε₀]` inside an open
  neighborhood of `[a, b] × {0}`.
- `exists_pos_lower_bound_on_Icc_prod`:
  uniform positive lower bound on a padded compact rectangle for a continuous function positive
  along `[a, b] × {0}`.
- `contDiffOn_uncurry_div`, `exists_lipschitz_uncurry_on_Icc_prod`:
  $C^1$ stability under division and uniform sup/Lipschitz bounds on compact rectangles.
- `exists_deriv_eps_tendsto_uniform_on_Icc`, `tendstoUniformlyOn_integral_sub_zero_div_eps`,
  `tendsto_integral_sub_zero_div_eps`, `exists_integral_sub_zero_le_mul_eps`,
  `exists_integral_taylor_order_two`:
  uniform $\varepsilon$-differentiation, $\mathcal{O}(\varepsilon)$ parameter-integral
  perturbation, and second-order integral Taylor bounds.
- `existsUnique_zero_of_continuousOn_strictMonoOn`,
  `existsUnique_zero_of_continuousOn_strictAntiOn` (and `Ioo` variants):
  intermediate-value unique root existence on closed and open intervals.
- `tendsto_eps_mul_log_inv_nhdsGT_zero`, `tendsto_eps_mul_log_inv_sq_div_eps_nhdsGT_zero`,
  `isLittleO_eps_mul_log_inv_sq_div_eps`, `isBigO_eps_mul_log_inv_sq_div_eps`,
  `isLittleO_one_log_inv`, `isLittleO_id_eps_mul_log_inv`,
  `isLittleO_sq_div_eps_of_isBigO_eps_mul_log_inv`, `isBigO_sub_of_linear_plus_err`:
  $\varepsilon \log(1/\varepsilon)$ asymptotic estimates and linear-balance error extraction.

## Source correspondence

These analytic utilities underlie the regularity, integral expansion, unique exit/switching
root, and $\mathcal{O}(\varepsilon)$ remainder derivations in Sections 2 and 3 of
`arXiv:2610.15670`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2610_15670

public section

open Filter Topology

/-! ### Compact-rectangle tube lemma and positivity extraction -/

/-- Tube lemma on a closed interval `[a, b] × {0}` inside an open set `U ⊆ ℝ × ℝ`:
yields positive margins `δ > 0` and `ε₀ > 0` such that the padded closed rectangle
`[a - δ, b + δ] × [-ε₀, ε₀]` is contained in `U`. -/
theorem exists_pos_Icc_prod_subset_open {a b : ℝ} (hab : a ≤ b) {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hsub : Set.Icc a b ×ˢ {(0 : ℝ)} ⊆ U) :
    ∃ δ > 0, ∃ ε₀ > 0, Set.Icc (a - δ) (b + δ) ×ˢ Set.Icc (-ε₀) ε₀ ⊆ U := by
  obtain ⟨u, v, huo, hvo, hsu, htv, huv⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hU hsub
  obtain ⟨r₁, hr₁, hball₁⟩ :=
    Metric.mem_nhds_iff.mp (huo.mem_nhds (hsu (Set.left_mem_Icc.mpr hab)))
  obtain ⟨r₂, hr₂, hball₂⟩ :=
    Metric.mem_nhds_iff.mp (huo.mem_nhds (hsu (Set.right_mem_Icc.mpr hab)))
  obtain ⟨r₀, hr₀, hball₀⟩ :=
    Metric.mem_nhds_iff.mp (hvo.mem_nhds (htv (Set.mem_singleton (0 : ℝ))))
  refine ⟨min (r₁ / 2) (r₂ / 2), lt_min (half_pos hr₁) (half_pos hr₂), r₀ / 2, half_pos hr₀, ?_⟩
  intro p hp
  have hp1 : p.1 ∈ u := by
    rcases le_or_gt p.1 a with hpa | hpa
    · refine hball₁ (Metric.mem_ball.mpr ?_)
      rw [Real.dist_eq, abs_lt]
      have h1 : a - r₁ / 2 ≤ p.1 := le_trans (sub_le_sub_left (min_le_left _ _) a) hp.1.1
      constructor <;> linarith
    · rcases le_or_gt p.1 b with hpb | hpb
      · exact hsu ⟨hpa.le, hpb⟩
      · refine hball₂ (Metric.mem_ball.mpr ?_)
        rw [Real.dist_eq, abs_lt]
        have h2 : p.1 ≤ b + r₂ / 2 := le_trans hp.1.2 (add_le_add_right (min_le_right _ _) b)
        constructor <;> linarith
  have hp2 : p.2 ∈ v := by
    refine hball₀ (Metric.mem_ball.mpr ?_)
    rw [Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [hp.2.1, hp.2.2]
  exact huv ⟨hp1, hp2⟩

/-- Unpadded tube lemma on `[a, b] × {0}` inside an open set `U ⊆ ℝ × ℝ`, yielding `ε₀ > 0`
such that `[a, b] × [-ε₀, ε₀] ⊆ U`. -/
theorem exists_pos_Icc_prod_zero_subset_open {a b : ℝ} (hab : a ≤ b) {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hsub : Set.Icc a b ×ˢ {(0 : ℝ)} ⊆ U) :
    ∃ ε₀ > 0, Set.Icc a b ×ˢ Set.Icc (-ε₀) ε₀ ⊆ U := by
  obtain ⟨δ, hδ, ε₀, hε₀, hrect⟩ := exists_pos_Icc_prod_subset_open hab hU hsub
  refine ⟨ε₀, hε₀, Set.Subset.trans (Set.prod_mono ?_ Set.Subset.rfl) hrect⟩
  exact Set.Icc_subset_Icc (by linarith) (by linarith)

/-- Positivity extraction on a padded compact rectangle: if `g` is continuous on an open set `U`
containing `[a, b] × {0}` and `g y 0 > 0` for all `y ∈ [a, b]`, then there exist `δ > 0`, `ε₀ > 0`,
and `m > 0` such that `[a - δ, b + δ] × [-ε₀, ε₀] ⊆ U` and `m ≤ g y ε` on that rectangle. -/
theorem exists_pos_lower_bound_on_Icc_prod {a b : ℝ} (hab : a ≤ b) {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hsub : Set.Icc a b ×ˢ {(0 : ℝ)} ⊆ U)
    {g : ℝ → ℝ → ℝ} (hg : ContinuousOn (Function.uncurry g) U)
    (hg_pos : ∀ y ∈ Set.Icc a b, 0 < g y 0) :
    ∃ δ > 0, ∃ ε₀ > 0, ∃ m > 0,
      Set.Icc (a - δ) (b + δ) ×ˢ Set.Icc (-ε₀) ε₀ ⊆ U ∧
      ∀ y ∈ Set.Icc (a - δ) (b + δ), ∀ ε ∈ Set.Icc (-ε₀) ε₀, m ≤ g y ε := by
  let V : Set (ℝ × ℝ) := U ∩ Function.uncurry g ⁻¹' Set.Ioi 0
  have hV_open : IsOpen V := hg.isOpen_inter_preimage hU isOpen_Ioi
  have hV_sub : Set.Icc a b ×ˢ {(0 : ℝ)} ⊆ V := by
    intro p hp
    refine ⟨hsub hp, ?_⟩
    rw [Set.mem_preimage, Set.mem_Ioi, Function.uncurry_apply_pair]
    rcases hp with ⟨hy, hε⟩
    rw [Set.mem_singleton_iff] at hε
    rw [hε]
    exact hg_pos p.1 hy
  obtain ⟨δ, hδ, ε₀, hε₀, hrect⟩ := exists_pos_Icc_prod_subset_open hab hV_open hV_sub
  let K : Set (ℝ × ℝ) := Set.Icc (a - δ) (b + δ) ×ˢ Set.Icc (-ε₀) ε₀
  have hK_compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_ne : K.Nonempty := ⟨(a, 0), ⟨by linarith, by linarith⟩, ⟨by linarith, hε₀.le⟩⟩
  have hK_U : K ⊆ U := hrect.trans Set.inter_subset_left
  obtain ⟨pmin, hpmin_mem, hpmin⟩ :=
    hK_compact.exists_isMinOn hK_ne (hg.mono hK_U)
  have hm_pos : 0 < g pmin.1 pmin.2 := by
    have hmem : pmin ∈ Function.uncurry g ⁻¹' Set.Ioi 0 := (hrect hpmin_mem).2
    rw [Set.mem_preimage, Set.mem_Ioi, Function.uncurry_apply_pair] at hmem
    exact hmem
  refine ⟨δ, hδ, ε₀, hε₀, g pmin.1 pmin.2, hm_pos, hK_U, fun y hy ε hε ↦ ?_⟩
  exact hpmin (show (y, ε) ∈ K from ⟨hy, hε⟩)

/-! ### Uniform $C^1$ bounds, Lipschitz estimates, and parameter-integral asymptotics -/

/-- Quotient of two `C^1` functions on a subset `U ⊆ ℝ × ℝ` is `C^1` on any subset `V ⊆ U`
where the denominator is nonvanishing. -/
theorem contDiffOn_uncurry_div {f g : ℝ → ℝ → ℝ} {U V : Set (ℝ × ℝ)}
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) U)
    (hg : ContDiffOn ℝ 1 (Function.uncurry g) U)
    (hVU : V ⊆ U) (hg0 : ∀ p ∈ V, g p.1 p.2 ≠ 0) :
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ f p.1 p.2 / g p.1 p.2) V :=
  (hf.mono hVU).fun_div (hg.mono hVU) hg0

/-- Uniform sup and coordinatewise Lipschitz bounds for a `C^1` function on a compact rectangle
`[a, b] × [-ε₀, ε₀] ⊆ U`. -/
theorem exists_lipschitz_uncurry_on_Icc_prod {a b ε₀ : ℝ} (hab : a ≤ b) (hε₀ : 0 < ε₀)
    {U : Set (ℝ × ℝ)} (hsub : Set.Icc a b ×ˢ Set.Icc (-ε₀) ε₀ ⊆ U)
    {h : ℝ → ℝ → ℝ} (hh : ContDiffOn ℝ 1 (Function.uncurry h) U) :
    ∃ M ≥ 0, ∃ L_y ≥ 0, ∃ L_ε ≥ 0,
      (∀ y ∈ Set.Icc a b, ∀ ε ∈ Set.Icc (-ε₀) ε₀, |h y ε| ≤ M) ∧
      (∀ y₁ ∈ Set.Icc a b, ∀ y₂ ∈ Set.Icc a b, ∀ ε ∈ Set.Icc (-ε₀) ε₀,
        |h y₁ ε - h y₂ ε| ≤ L_y * |y₁ - y₂|) ∧
      (∀ y ∈ Set.Icc a b, ∀ ε₁ ∈ Set.Icc (-ε₀) ε₀, ∀ ε₂ ∈ Set.Icc (-ε₀) ε₀,
        |h y ε₁ - h y ε₂| ≤ L_ε * |ε₁ - ε₂|) := by
  let K : Set (ℝ × ℝ) := Set.Icc a b ×ˢ Set.Icc (-ε₀) ε₀
  have hK_compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_ne : K.Nonempty := ⟨(a, 0), Set.left_mem_Icc.mpr hab, ⟨by linarith, hε₀.le⟩⟩
  have hhK : ContDiffOn ℝ 1 (Function.uncurry h) K := hh.mono hsub
  obtain ⟨pM, -, hpM⟩ := hK_compact.exists_isMaxOn hK_ne hhK.continuousOn.norm
  let M : ℝ := ‖Function.uncurry h pM‖
  have hM0 : 0 ≤ M := norm_nonneg _
  have hM_bound : ∀ y ∈ Set.Icc a b, ∀ ε ∈ Set.Icc (-ε₀) ε₀, |h y ε| ≤ M := by
    intro y hy ε hε
    simpa [M, Real.norm_eq_abs] using hpM (show (y, ε) ∈ K from ⟨hy, hε⟩)
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · let φ : ℝ → ℝ := fun ε ↦ h a ε
    have hI_compact : IsCompact (Set.Icc (-ε₀) ε₀) := isCompact_Icc
    have hI_ne : (Set.Icc (-ε₀) ε₀).Nonempty := ⟨0, ⟨by linarith, hε₀.le⟩⟩
    have hI_uniq : UniqueDiffOn ℝ (Set.Icc (-ε₀) ε₀) := uniqueDiffOn_Icc (by linarith)
    have hφ_c1 : ContDiffOn ℝ 1 φ (Set.Icc (-ε₀) ε₀) := by
      refine hhK.comp (contDiffOn_const.prodMk contDiffOn_id) ?_
      intro ε hε
      exact ⟨Set.left_mem_Icc.mpr le_rfl, hε⟩
    have hφ_deriv_cont : ContinuousOn (derivWithin φ (Set.Icc (-ε₀) ε₀)) (Set.Icc (-ε₀) ε₀) :=
      hφ_c1.continuousOn_derivWithin hI_uniq le_rfl
    obtain ⟨εL, -, hεL⟩ := hI_compact.exists_isMaxOn hI_ne hφ_deriv_cont.norm
    let L_ε : ℝ := ‖derivWithin φ (Set.Icc (-ε₀) ε₀) εL‖
    refine ⟨M, hM0, 0, le_rfl, L_ε, norm_nonneg _, hM_bound, ?_, ?_⟩
    · intro y₁ hy₁ y₂ hy₂ ε _
      have hy1 : y₁ = a := le_antisymm hy₁.2 hy₁.1
      have hy2 : y₂ = a := le_antisymm hy₂.2 hy₂.1
      simp [hy1, hy2]
    · intro y hy ε₁ hε₁ ε₂ hε₂
      have hy_eq : y = a := le_antisymm hy.2 hy.1
      subst hy_eq
      have hdiff := hφ_c1.differentiableOn one_ne_zero
      have hbound : ∀ t ∈ Set.Icc (-ε₀) ε₀, ‖derivWithin φ (Set.Icc (-ε₀) ε₀) t‖ ≤ L_ε :=
        fun t ht ↦ hεL ht
      simpa [φ, Real.norm_eq_abs] using
        (convex_Icc (-ε₀) ε₀).norm_image_sub_le_of_norm_derivWithin_le hdiff hbound hε₂ hε₁
  · have hK_uniq : UniqueDiffOn ℝ K :=
      (uniqueDiffOn_Icc hab_lt).prod (uniqueDiffOn_Icc (by linarith))
    have hK_conv : Convex ℝ K := (convex_Icc a b).prod (convex_Icc (-ε₀) ε₀)
    have hfderiv_cont : ContinuousOn (fderivWithin ℝ (Function.uncurry h) K) K :=
      hhK.continuousOn_fderivWithin hK_uniq le_rfl
    obtain ⟨pL, -, hpL⟩ := hK_compact.exists_isMaxOn hK_ne hfderiv_cont.norm
    let L : ℝ := ‖fderivWithin ℝ (Function.uncurry h) K pL‖
    have hL0 : 0 ≤ L := norm_nonneg _
    have hdiff := hhK.differentiableOn one_ne_zero
    have hbound : ∀ p ∈ K, ‖fderivWithin ℝ (Function.uncurry h) K p‖ ≤ L := fun p hp ↦ hpL hp
    refine ⟨M, hM0, L, hL0, L, hL0, hM_bound, ?_, ?_⟩
    · intro y₁ hy₁ y₂ hy₂ ε hε
      have hmv := hK_conv.norm_image_sub_le_of_norm_fderivWithin_le hdiff hbound
        (show (y₂, ε) ∈ K from ⟨hy₂, hε⟩) (show (y₁, ε) ∈ K from ⟨hy₁, hε⟩)
      simpa [Prod.norm_def, Real.norm_eq_abs] using hmv
    · intro y hy ε₁ hε₁ ε₂ hε₂
      have hmv := hK_conv.norm_image_sub_le_of_norm_fderivWithin_le hdiff hbound
        (show (y, ε₂) ∈ K from ⟨hy, hε₂⟩) (show (y, ε₁) ∈ K from ⟨hy, hε₁⟩)
      simpa [Prod.norm_def, Real.norm_eq_abs] using hmv

/-- For a `C^1` function `h` on an open set `U ⊇ [a, b] × {0}`, the partial derivative
`y ↦ deriv (fun ε ↦ h y ε) 0` is continuous on `[a, b]`, and the difference quotient
`(h y ε - h y 0) / ε` converges to it uniformly on `[a, b]` as `ε → 0` (`ε ≠ 0`). -/
theorem exists_deriv_eps_tendsto_uniform_on_Icc {a b : ℝ} (hab : a ≤ b) {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hsub : Set.Icc a b ×ˢ {(0 : ℝ)} ⊆ U)
    {h : ℝ → ℝ → ℝ} (hh : ContDiffOn ℝ 1 (Function.uncurry h) U) :
    ContinuousOn (fun y ↦ deriv (fun ε ↦ h y ε) 0) (Set.Icc a b) ∧
      TendstoUniformlyOn (fun ε y ↦ (h y ε - h y 0) / ε)
        (fun y ↦ deriv (fun ε ↦ h y ε) 0) (𝓝[≠] 0) (Set.Icc a b) := by
  let G : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ (Function.uncurry h) p (0, 1)
  have hderiv_eq : ∀ p ∈ U, HasDerivAt (fun t ↦ h p.1 t) (G p) p.2 := by
    intro p hp
    have hfderiv : HasFDerivAt (Function.uncurry h) (fderiv ℝ (Function.uncurry h) p) p :=
      ((hh.contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ ↦ (p.1, t)) (0, 1) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    simpa [G, Function.comp_def] using hfderiv.comp_hasDerivAt p.2 hline
  have hdε_eq : ∀ y ∈ Set.Icc a b, deriv (fun ε ↦ h y ε) 0 = G (y, 0) := by
    intro y hy
    exact (hderiv_eq (y, 0) (hsub ⟨hy, Set.mem_singleton 0⟩)).deriv
  have hG_cont : ContinuousOn G U := by
    have hf_cont : ContinuousOn (fderiv ℝ (Function.uncurry h)) U :=
      hh.continuousOn_fderiv_of_isOpen hU le_rfl
    exact (ContinuousLinearMap.apply ℝ ℝ (0, 1)).continuous.comp_continuousOn hf_cont
  have hdε_cont : ContinuousOn (fun y ↦ deriv (fun ε ↦ h y ε) 0) (Set.Icc a b) := by
    have hcomp : ContinuousOn (fun y : ℝ ↦ G (y, 0)) (Set.Icc a b) :=
      hG_cont.comp (continuousOn_id.prodMk continuousOn_const)
        (fun y hy ↦ hsub ⟨hy, Set.mem_singleton 0⟩)
    exact hcomp.congr (fun y hy ↦ hdε_eq y hy)
  refine ⟨hdε_cont, ?_⟩
  obtain ⟨ε₀, hε₀, hrect⟩ := exists_pos_Icc_prod_zero_subset_open hab hU hsub
  let K : Set (ℝ × ℝ) := Set.Icc a b ×ˢ Set.Icc (-ε₀) ε₀
  have hG_uc : UniformContinuousOn G K :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous (hG_cont.mono hrect)
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  obtain ⟨r, hr_pos, hr⟩ := Metric.uniformContinuousOn_iff.mp hG_uc (η / 2) (half_pos hη)
  have hmem : Metric.ball (0 : ℝ) (min ε₀ r) \ {(0 : ℝ)} ∈ 𝓝[≠] (0 : ℝ) := by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    refine ⟨Metric.ball 0 (min ε₀ r), Metric.ball_mem_nhds 0 (lt_min hε₀ hr_pos), ?_⟩
    intro x hx
    exact ⟨hx.1, hx.2⟩
  refine Filter.mem_of_superset hmem fun ε hε y hy ↦ ?_
  have hε_ne : ε ≠ 0 := hε.2
  have hε_abs : |ε| < min ε₀ r := by simpa [Real.dist_eq, sub_zero] using Metric.mem_ball.mp hε.1
  have hε_le_ε₀ : |ε| ≤ ε₀ := (lt_of_lt_of_le hε_abs (min_le_left _ _)).le
  have hε_lt_r : |ε| < r := lt_of_lt_of_le hε_abs (min_le_right _ _)
  let φ : ℝ → ℝ := fun t ↦ h y t - G (y, 0) * t
  have hφ_deriv : ∀ t ∈ Set.uIcc 0 ε, HasDerivAt φ (G (y, t) - G (y, 0)) t := by
    intro t ht
    have ht_abs : |t| ≤ |ε| := by
      rcases le_or_gt 0 ε with h0ε | hε0
      · rw [Set.uIcc_of_le h0ε] at ht
        rw [abs_of_nonneg ht.1, abs_of_nonneg h0ε]
        exact ht.2
      · rw [Set.uIcc_of_ge hε0.le] at ht
        rw [abs_of_nonpos ht.2, abs_of_neg hε0]
        linarith [ht.1]
    have ht_rect : (y, t) ∈ K := by
      refine ⟨hy, ?_⟩
      rw [Set.mem_Icc]
      exact abs_le.mp (ht_abs.trans hε_le_ε₀)
    have h1 := hderiv_eq (y, t) (hrect ht_rect)
    have h2 : HasDerivAt (fun s : ℝ ↦ G (y, 0) * s) (G (y, 0)) t := by
      simpa using (hasDerivAt_id t).const_mul (G (y, 0))
    exact h1.sub h2
  have hφ_bound : ∀ t ∈ Set.uIcc 0 ε, ‖G (y, t) - G (y, 0)‖ ≤ η / 2 := by
    intro t ht
    have ht_abs : |t| ≤ |ε| := by
      rcases le_or_gt 0 ε with h0ε | hε0
      · rw [Set.uIcc_of_le h0ε] at ht
        rw [abs_of_nonneg ht.1, abs_of_nonneg h0ε]
        exact ht.2
      · rw [Set.uIcc_of_ge hε0.le] at ht
        rw [abs_of_nonpos ht.2, abs_of_neg hε0]
        linarith [ht.1]
    have ht_rect : (y, t) ∈ K := ⟨hy, abs_le.mp (ht_abs.trans hε_le_ε₀)⟩
    have hy0_rect : (y, (0 : ℝ)) ∈ K := ⟨hy, ⟨by linarith, hε₀.le⟩⟩
    have hdist : dist (y, t) (y, (0 : ℝ)) < r := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, max_eq_right (abs_nonneg t)]
      exact lt_of_le_of_lt ht_abs hε_lt_r
    exact (hr (y, t) ht_rect (y, 0) hy0_rect hdist).le
  have hmv : ‖φ ε - φ 0‖ ≤ (η / 2) * ‖ε - 0‖ :=
    (convex_uIcc 0 ε).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht ↦ (hφ_deriv t ht).hasDerivWithinAt) hφ_bound
      (Set.left_mem_uIcc) (Set.right_mem_uIcc)
  have hmv' : |(h y ε - h y 0) - G (y, 0) * ε| ≤ (η / 2) * |ε| := by
    have hsub_eq : φ ε - φ 0 = (h y ε - h y 0) - G (y, 0) * ε := by
      simp [φ]
      ring
    simpa [hsub_eq, Real.norm_eq_abs, sub_zero] using hmv
  have hdiv : |(h y ε - h y 0) / ε - G (y, 0)| ≤ η / 2 := by
    have hε_pos : 0 < |ε| := abs_pos.mpr hε_ne
    have halg :
        |(h y ε - h y 0) / ε - G (y, 0)| = |(h y ε - h y 0) - G (y, 0) * ε| / |ε| := by
      rw [← abs_div]
      congr 1
      field_simp [hε_ne]
    calc
      |(h y ε - h y 0) / ε - G (y, 0)|
          = |(h y ε - h y 0) - G (y, 0) * ε| / |ε| := halg
      _ ≤ ((η / 2) * |ε|) / |ε| := div_le_div_of_nonneg_right hmv' hε_pos.le
      _ = η / 2 := mul_div_cancel_right₀ _ hε_pos.ne'
  rw [hdε_eq y hy, Real.dist_eq, abs_sub_comm]
  exact lt_of_le_of_lt hdiv (half_lt_self hη)

/-- Uniform `O(ε)` perturbation estimate for parameter-dependent interval integrals
from slicewise continuity in `s` and uniform Lipschitz continuity in `ε`. -/
theorem exists_integral_sub_zero_le_mul_eps_of_slice {a b ε₀ L_ε : ℝ} (hab : a ≤ b)
    (hε₀ : 0 ≤ ε₀) {h : ℝ → ℝ → ℝ}
    (hc : ∀ ε ∈ Set.Icc (-ε₀) ε₀, ContinuousOn (fun s ↦ h s ε) (Set.Icc a b))
    (hlip : ∀ s ∈ Set.Icc a b, ∀ ε₁ ∈ Set.Icc (-ε₀) ε₀, ∀ ε₂ ∈ Set.Icc (-ε₀) ε₀,
      |h s ε₁ - h s ε₂| ≤ L_ε * |ε₁ - ε₂|)
    {y ε : ℝ} (hy : y ∈ Set.Icc a b) (hε : ε ∈ Set.Icc (-ε₀) ε₀) :
    |(∫ s in a..y, h s ε) - (∫ s in a..y, h s 0)| ≤ L_ε * (b - a) * |ε| := by
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-ε₀) ε₀ := ⟨by linarith, hε₀⟩
  have hay : a ≤ y := hy.1
  have hsub_ay : Set.Icc a y ⊆ Set.Icc a b := Set.Icc_subset_Icc_right hy.2
  have hiε : IntervalIntegrable (fun s ↦ h s ε) MeasureTheory.volume a y :=
    ((hc ε hε).mono hsub_ay).intervalIntegrable_of_Icc hay
  have hi0 : IntervalIntegrable (fun s ↦ h s 0) MeasureTheory.volume a y :=
    ((hc 0 h0_mem).mono hsub_ay).intervalIntegrable_of_Icc hay
  have hi_abs : IntervalIntegrable (fun s ↦ |h s ε - h s 0|) MeasureTheory.volume a y :=
    (hiε.sub hi0).abs
  have hi_const : IntervalIntegrable (fun _ : ℝ ↦ L_ε * |ε|) MeasureTheory.volume a y :=
    intervalIntegrable_const
  calc
    |(∫ s in a..y, h s ε) - (∫ s in a..y, h s 0)|
        = |∫ s in a..y, (h s ε - h s 0)| := by
          rw [← intervalIntegral.integral_sub hiε hi0]
    _ ≤ ∫ s in a..y, |h s ε - h s 0| :=
          intervalIntegral.abs_integral_le_integral_abs hay
    _ ≤ ∫ _ in a..y, L_ε * |ε| := by
          refine intervalIntegral.integral_mono_on hay hi_abs hi_const fun s hs ↦ ?_
          simpa only [sub_zero] using hlip s (hsub_ay hs) ε hε 0 h0_mem
    _ = (y - a) * (L_ε * |ε|) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ (b - a) * (L_ε * |ε|) := by
          have hnonneg : 0 ≤ L_ε * |ε| := by
            have h0 := hlip a (Set.left_mem_Icc.mpr hab) ε hε 0 h0_mem
            simpa only [sub_zero] using (abs_nonneg _).trans h0
          exact mul_le_mul_of_nonneg_right (sub_le_sub_right hy.2 a) hnonneg
    _ = L_ε * (b - a) * |ε| := by ring

/-- Uniform `O(ε)` perturbation estimate for parameter-dependent interval integrals on a
compact rectangle `[a, b] × [-ε₀, ε₀]`. -/
theorem exists_integral_sub_zero_le_mul_eps {a b ε₀ L_ε : ℝ} (hab : a ≤ b) (hε₀ : 0 ≤ ε₀)
    {h : ℝ → ℝ → ℝ}
    (hc : ContinuousOn (Function.uncurry h) (Set.Icc a b ×ˢ Set.Icc (-ε₀) ε₀))
    (hlip : ∀ s ∈ Set.Icc a b, ∀ ε₁ ∈ Set.Icc (-ε₀) ε₀, ∀ ε₂ ∈ Set.Icc (-ε₀) ε₀,
      |h s ε₁ - h s ε₂| ≤ L_ε * |ε₁ - ε₂|)
    {y ε : ℝ} (hy : y ∈ Set.Icc a b) (hε : ε ∈ Set.Icc (-ε₀) ε₀) :
    |(∫ s in a..y, h s ε) - (∫ s in a..y, h s 0)| ≤ L_ε * (b - a) * |ε| :=
  exists_integral_sub_zero_le_mul_eps_of_slice hab hε₀
    (fun _ hε' ↦ hc.comp (continuousOn_id.prodMk continuousOn_const) fun _ hs ↦ ⟨hs, hε'⟩)
    hlip hy hε

/-- Uniform convergence of parameter-integral difference quotients on `[a, b]` as `ε → 0`. -/
theorem tendstoUniformlyOn_integral_sub_zero_div_eps {a b ε₀ : ℝ} (hab : a ≤ b) (hε₀ : 0 < ε₀)
    {h : ℝ → ℝ → ℝ} {dεh : ℝ → ℝ}
    (hc : ContinuousOn (Function.uncurry h) (Set.Icc a b ×ˢ Set.Icc (-ε₀) ε₀))
    (hd : TendstoUniformlyOn (fun ε s ↦ (h s ε - h s 0) / ε) dεh (𝓝[≠] 0) (Set.Icc a b)) :
    TendstoUniformlyOn (fun ε y ↦ ((∫ s in a..y, h s ε) - (∫ s in a..y, h s 0)) / ε)
      (fun y ↦ ∫ s in a..y, dεh s) (𝓝[≠] 0) (Set.Icc a b) := by
  have hc_slice : ∀ ε ∈ Set.Icc (-ε₀) ε₀, ContinuousOn (fun s ↦ h s ε) (Set.Icc a b) :=
    fun _ hε' ↦ hc.comp (continuousOn_id.prodMk continuousOn_const) fun _ hs ↦ ⟨hs, hε'⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-ε₀) ε₀ := ⟨by linarith, hε₀.le⟩
  have hI_mem : Set.Icc (-ε₀) ε₀ \ {(0 : ℝ)} ∈ 𝓝[≠] (0 : ℝ) := by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    exact ⟨Set.Icc (-ε₀) ε₀, Icc_mem_nhds (by linarith) hε₀, fun _ hx ↦ ⟨hx.1, hx.2⟩⟩
  have hdε_cont : ContinuousOn dεh (Set.Icc a b) := by
    refine hd.continuousOn (Eventually.frequently (Filter.mem_of_superset hI_mem fun ε hε ↦ ?_))
    exact (((hc_slice ε hε.1).sub (hc_slice 0 h0_mem)).div_const ε)
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  let δ : ℝ := η / (b - a + 1)
  have hba1_pos : 0 < b - a + 1 := by linarith
  have hδ_pos : 0 < δ := div_pos hη hba1_pos
  have hud := (Metric.tendstoUniformlyOn_iff.mp hd) δ hδ_pos
  refine (hud.and hI_mem).mono fun ε hε y hy ↦ ?_
  rcases hε with ⟨hε_unif, hε_mem, _⟩
  have hay : a ≤ y := hy.1
  have hsub_ay : Set.Icc a y ⊆ Set.Icc a b := Set.Icc_subset_Icc_right hy.2
  have hiε : IntervalIntegrable (fun s ↦ h s ε) MeasureTheory.volume a y :=
    ((hc_slice ε hε_mem).mono hsub_ay).intervalIntegrable_of_Icc hay
  have hi0 : IntervalIntegrable (fun s ↦ h s 0) MeasureTheory.volume a y :=
    ((hc_slice 0 h0_mem).mono hsub_ay).intervalIntegrable_of_Icc hay
  have hiq : IntervalIntegrable (fun s ↦ (h s ε - h s 0) / ε) MeasureTheory.volume a y :=
    (hiε.sub hi0).div_const ε
  have hid : IntervalIntegrable dεh MeasureTheory.volume a y :=
    (hdε_cont.mono hsub_ay).intervalIntegrable_of_Icc hay
  have hidiff :
      IntervalIntegrable (fun s ↦ (h s ε - h s 0) / ε - dεh s) MeasureTheory.volume a y :=
    hiq.sub hid
  have hcomb :
      ((∫ s in a..y, h s ε) - (∫ s in a..y, h s 0)) / ε - ∫ s in a..y, dεh s =
        ∫ s in a..y, ((h s ε - h s 0) / ε - dεh s) := by
    rw [← intervalIntegral.integral_sub hiε hi0, ← intervalIntegral.integral_div,
      ← intervalIntegral.integral_sub hiq hid]
  have hbound :
      |((∫ s in a..y, h s ε) - (∫ s in a..y, h s 0)) / ε - ∫ s in a..y, dεh s| ≤
        (b - a) * δ := by
    calc
      |((∫ s in a..y, h s ε) - (∫ s in a..y, h s 0)) / ε - ∫ s in a..y, dεh s|
          = |∫ s in a..y, ((h s ε - h s 0) / ε - dεh s)| := by rw [hcomb]
      _ ≤ ∫ s in a..y, |(h s ε - h s 0) / ε - dεh s| :=
            intervalIntegral.abs_integral_le_integral_abs hay
      _ ≤ ∫ _ in a..y, δ := by
            refine intervalIntegral.integral_mono_on hay hidiff.abs intervalIntegrable_const
              fun s hs ↦ ?_
            have hs_dist := hε_unif s (hsub_ay hs)
            rw [Real.dist_eq, abs_sub_comm] at hs_dist
            exact hs_dist.le
      _ = (y - a) * δ := by rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ (b - a) * δ := mul_le_mul_of_nonneg_right (sub_le_sub_right hy.2 a) hδ_pos.le
  have hlt : (b - a) * δ < η := by
    dsimp [δ]
    rw [mul_div_assoc', div_lt_iff₀ hba1_pos]
    nlinarith
  rw [Real.dist_eq, abs_sub_comm]
  exact lt_of_le_of_lt hbound hlt

/-- Pointwise convergence of parameter-integral difference quotients for any `y ∈ [a, b]`
as `ε → 0` (`ε ≠ 0`). -/
theorem tendsto_integral_sub_zero_div_eps {a b ε₀ : ℝ} (hab : a ≤ b) (hε₀ : 0 < ε₀)
    {h : ℝ → ℝ → ℝ} {dεh : ℝ → ℝ}
    (hc : ContinuousOn (Function.uncurry h) (Set.Icc a b ×ˢ Set.Icc (-ε₀) ε₀))
    (hd : TendstoUniformlyOn (fun ε s ↦ (h s ε - h s 0) / ε) dεh (𝓝[≠] 0) (Set.Icc a b))
    {y : ℝ} (hy : y ∈ Set.Icc a b) :
    Tendsto (fun ε ↦ ((∫ s in a..y, h s ε) - (∫ s in a..y, h s 0)) / ε)
      (𝓝[≠] 0) (𝓝 (∫ s in a..y, dεh s)) :=
  (tendstoUniformlyOn_integral_sub_zero_div_eps hab hε₀ hc hd).tendsto_at hy

/-- Second-order Taylor remainder bound for an interval integral of a continuous function
satisfying `|h s - h s₀| ≤ L * |s - s₀|` on `[a, b]`: for all `s₀, y ∈ [a, b]`,
`|(∫ s in s₀..y, h s) - h s₀ * (y - s₀)| ≤ (L / 2) * (y - s₀) ^ 2`. -/
theorem exists_integral_taylor_order_two {a b s₀ L : ℝ} (hs₀ : s₀ ∈ Set.Icc a b)
    {h : ℝ → ℝ} (hc : ContinuousOn h (Set.Icc a b))
    (hlip : ∀ s ∈ Set.Icc a b, |h s - h s₀| ≤ L * |s - s₀|)
    {y : ℝ} (hy : y ∈ Set.Icc a b) :
    |(∫ s in s₀..y, h s) - h s₀ * (y - s₀)| ≤ (L / 2) * (y - s₀) ^ 2 := by
  rcases le_or_gt s₀ y with hsy | hys
  · have hsub : Set.Icc s₀ y ⊆ Set.Icc a b := Set.Icc_subset_Icc hs₀.1 hy.2
    have hih : IntervalIntegrable h MeasureTheory.volume s₀ y :=
      (hc.mono hsub).intervalIntegrable_of_Icc hsy
    have hi_const : IntervalIntegrable (fun _ : ℝ ↦ h s₀) MeasureTheory.volume s₀ y :=
      intervalIntegrable_const
    have hi_lin : IntervalIntegrable (fun s ↦ L * (s - s₀)) MeasureTheory.volume s₀ y :=
      ((continuous_const.mul (continuous_id.sub continuous_const)).continuousOn).intervalIntegrable
    have hprim : ∀ s ∈ Set.uIcc s₀ y,
        HasDerivAt (fun t ↦ (L / 2) * (t - s₀) ^ 2) (L * (s - s₀)) s := by
      intro s _
      have h1 : HasDerivAt (fun t : ℝ ↦ (t - s₀) ^ 2) (2 * (s - s₀) ^ 1 * 1) s := by
        simpa using! ((hasDerivAt_id s).sub_const s₀).fun_pow 2
      have h2 : HasDerivAt (fun t : ℝ ↦ (L / 2) * (t - s₀) ^ 2)
          ((L / 2) * (2 * (s - s₀) ^ 1 * 1)) s := h1.const_mul (L / 2)
      convert h2 using 1
      ring
    have hint_lin : ∫ s in s₀..y, L * (s - s₀) = (L / 2) * (y - s₀) ^ 2 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hi_lin]
      ring
    have hsub_int : (∫ s in s₀..y, h s) - h s₀ * (y - s₀) = ∫ s in s₀..y, (h s - h s₀) := by
      rw [intervalIntegral.integral_sub hih hi_const, intervalIntegral.integral_const, smul_eq_mul]
      ring
    calc
      |(∫ s in s₀..y, h s) - h s₀ * (y - s₀)|
          = |∫ s in s₀..y, (h s - h s₀)| := by rw [hsub_int]
      _ ≤ ∫ s in s₀..y, |h s - h s₀| :=
            intervalIntegral.abs_integral_le_integral_abs hsy
      _ ≤ ∫ s in s₀..y, L * (s - s₀) := by
            refine intervalIntegral.integral_mono_on hsy (hih.sub hi_const).abs hi_lin
              fun s hs ↦ ?_
            have hbound := hlip s (hsub hs)
            rwa [abs_of_nonneg (sub_nonneg.mpr hs.1)] at hbound
      _ = (L / 2) * (y - s₀) ^ 2 := hint_lin
  · have hsub : Set.Icc y s₀ ⊆ Set.Icc a b := Set.Icc_subset_Icc hy.1 hs₀.2
    have hih : IntervalIntegrable h MeasureTheory.volume y s₀ :=
      (hc.mono hsub).intervalIntegrable_of_Icc hys.le
    have hi_const : IntervalIntegrable (fun _ : ℝ ↦ h s₀) MeasureTheory.volume y s₀ :=
      intervalIntegrable_const
    have hi_lin : IntervalIntegrable (fun s ↦ L * (s₀ - s)) MeasureTheory.volume y s₀ :=
      ((continuous_const.mul (continuous_const.sub continuous_id)).continuousOn).intervalIntegrable
    have hprim : ∀ s ∈ Set.uIcc y s₀,
        HasDerivAt (fun t ↦ -(L / 2) * (s₀ - t) ^ 2) (L * (s₀ - s)) s := by
      intro s _
      have h1 : HasDerivAt (fun t : ℝ ↦ (s₀ - t) ^ 2) (2 * (s₀ - s) ^ 1 * (-1)) s := by
        simpa using! ((hasDerivAt_const s s₀).sub (hasDerivAt_id s)).fun_pow 2
      have h2 : HasDerivAt (fun t : ℝ ↦ -(L / 2) * (s₀ - t) ^ 2)
          (-(L / 2) * (2 * (s₀ - s) ^ 1 * (-1))) s := h1.const_mul (-(L / 2))
      convert h2 using 1
      ring
    have hint_lin : ∫ s in y..s₀, L * (s₀ - s) = (L / 2) * (y - s₀) ^ 2 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hi_lin]
      ring
    have hsymm :
        |(∫ s in s₀..y, h s) - h s₀ * (y - s₀)| = |(∫ s in y..s₀, h s) - h s₀ * (s₀ - y)| := by
      rw [intervalIntegral.integral_symm y s₀, ← abs_neg]
      congr 1
      ring
    have hsub_int : (∫ s in y..s₀, h s) - h s₀ * (s₀ - y) = ∫ s in y..s₀, (h s - h s₀) := by
      rw [intervalIntegral.integral_sub hih hi_const, intervalIntegral.integral_const, smul_eq_mul]
      ring
    calc
      |(∫ s in s₀..y, h s) - h s₀ * (y - s₀)|
          = |(∫ s in y..s₀, h s) - h s₀ * (s₀ - y)| := hsymm
      _ = |∫ s in y..s₀, (h s - h s₀)| := by rw [hsub_int]
      _ ≤ ∫ s in y..s₀, |h s - h s₀| :=
            intervalIntegral.abs_integral_le_integral_abs hys.le
      _ ≤ ∫ s in y..s₀, L * (s₀ - s) := by
            refine intervalIntegral.integral_mono_on hys.le (hih.sub hi_const).abs hi_lin
              fun s hs ↦ ?_
            have hbound := hlip s (hsub hs)
            rw [abs_of_nonpos (sub_nonpos.mpr hs.2), neg_sub] at hbound
            exact hbound
      _ = (L / 2) * (y - s₀) ^ 2 := hint_lin

/-! ### Unique-root and `ε log (1 / ε)` asymptotic tools -/

/-- Unique root in `(a, b)` for a continuous strictly increasing function on `[a, b]` with
`f a < 0 < f b`. -/
theorem existsUnique_zero_Ioo_of_continuousOn_strictMonoOn {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hc : ContinuousOn f (Set.Icc a b)) (hm : StrictMonoOn f (Set.Icc a b))
    (ha : f a < 0) (hb : 0 < f b) :
    ∃! y ∈ Set.Ioo a b, f y = 0 := by
  obtain ⟨y, hy_mem, hy_zero⟩ := intermediate_value_Icc hab.le hc ⟨ha.le, hb.le⟩
  have hy_lt_a : y ≠ a := fun h ↦ by subst h; linarith
  have hy_lt_b : y ≠ b := fun h ↦ by subst h; linarith
  have hy_Ioo : y ∈ Set.Ioo a b :=
    ⟨lt_of_le_of_ne hy_mem.1 hy_lt_a.symm, lt_of_le_of_ne hy_mem.2 hy_lt_b⟩
  refine ⟨y, ⟨hy_Ioo, hy_zero⟩, fun z ⟨hz_Ioo, hz_zero⟩ ↦ ?_⟩
  exact hm.injOn ⟨hz_Ioo.1.le, hz_Ioo.2.le⟩ hy_mem (hz_zero.trans hy_zero.symm)

/-- Unique root in `[a, b]` for a continuous strictly increasing function on `[a, b]` with
`f a < 0 < f b`. -/
theorem existsUnique_zero_of_continuousOn_strictMonoOn {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hc : ContinuousOn f (Set.Icc a b)) (hm : StrictMonoOn f (Set.Icc a b))
    (ha : f a < 0) (hb : 0 < f b) :
    ∃! y ∈ Set.Icc a b, f y = 0 := by
  obtain ⟨y, ⟨hy_Ioo, hy_zero⟩, _⟩ :=
    existsUnique_zero_Ioo_of_continuousOn_strictMonoOn hab hc hm ha hb
  have hy_Icc : y ∈ Set.Icc a b := ⟨hy_Ioo.1.le, hy_Ioo.2.le⟩
  refine ⟨y, ⟨hy_Icc, hy_zero⟩, fun z ⟨hz_Icc, hz_zero⟩ ↦ ?_⟩
  exact hm.injOn hz_Icc hy_Icc (hz_zero.trans hy_zero.symm)

/-- Unique root in `(a, b)` for a continuous strictly decreasing function on `[a, b]` with
`f a > 0 > f b`. -/
theorem existsUnique_zero_Ioo_of_continuousOn_strictAntiOn {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hc : ContinuousOn f (Set.Icc a b)) (hm : StrictAntiOn f (Set.Icc a b))
    (ha : 0 < f a) (hb : f b < 0) :
    ∃! y ∈ Set.Ioo a b, f y = 0 := by
  simpa only [Pi.neg_apply, neg_eq_zero] using
    existsUnique_zero_Ioo_of_continuousOn_strictMonoOn hab hc.neg hm.neg
      (neg_lt_zero.mpr ha) (neg_pos.mpr hb)

/-- Unique root in `[a, b]` for a continuous strictly decreasing function on `[a, b]` with
`f a > 0 > f b`. -/
theorem existsUnique_zero_of_continuousOn_strictAntiOn {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hc : ContinuousOn f (Set.Icc a b)) (hm : StrictAntiOn f (Set.Icc a b))
    (ha : 0 < f a) (hb : f b < 0) :
    ∃! y ∈ Set.Icc a b, f y = 0 := by
  simpa only [Pi.neg_apply, neg_eq_zero] using
    existsUnique_zero_of_continuousOn_strictMonoOn hab hc.neg hm.neg
      (neg_lt_zero.mpr ha) (neg_pos.mpr hb)

/-- As `ε → 0⁺`, `ε * log (1 / ε) → 0`. -/
theorem tendsto_eps_mul_log_inv_nhdsGT_zero :
    Tendsto (fun ε : ℝ ↦ ε * Real.log (1 / ε)) (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one).neg
  rw [neg_zero] at h
  refine h.congr' (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun ε _ ↦ ?_))
  dsimp only
  rw [Real.rpow_one, one_div, Real.log_inv]
  ring

/-- As `ε → 0⁺`, `(ε * log (1 / ε)) ^ 2 / ε → 0`. -/
theorem tendsto_eps_mul_log_inv_sq_div_eps_nhdsGT_zero :
    Tendsto (fun ε : ℝ ↦ (ε * Real.log (1 / ε)) ^ 2 / ε) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun ε : ℝ ↦ Real.log ε * ε ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_log_mul_rpow_nhdsGT_zero (by norm_num)
  have h2 : Tendsto (fun ε : ℝ ↦ (Real.log ε * ε ^ (1 / 2 : ℝ)) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using h1.pow 2
  refine h2.congr' (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun ε hε ↦ ?_))
  have hε_pos : 0 < ε := hε
  have hsq : (ε ^ (1 / 2 : ℝ)) ^ 2 = ε := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε_pos.le]
    norm_num
  dsimp only
  rw [one_div ε, Real.log_inv, mul_pow, mul_neg, neg_sq, mul_pow, hsq]
  field_simp [hε_pos.ne']

/-- As `ε → 0⁺`, `(ε * log (1 / ε)) ^ 2 / ε = o(1)`. -/
theorem isLittleO_eps_mul_log_inv_sq_div_eps :
    (fun ε : ℝ ↦ (ε * Real.log (1 / ε)) ^ 2 / ε) =o[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) :=
  (Asymptotics.isLittleO_one_iff ℝ).mpr tendsto_eps_mul_log_inv_sq_div_eps_nhdsGT_zero

/-- As `ε → 0⁺`, `(ε * log (1 / ε)) ^ 2 / ε = O(1)`. -/
theorem isBigO_eps_mul_log_inv_sq_div_eps :
    (fun ε : ℝ ↦ (ε * Real.log (1 / ε)) ^ 2 / ε) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) :=
  isLittleO_eps_mul_log_inv_sq_div_eps.isBigO

/-- As `ε → 0⁺`, `1 = o(log (1 / ε))`. -/
theorem isLittleO_one_log_inv :
    (fun _ : ℝ ↦ (1 : ℝ)) =o[𝓝[>] 0] (fun ε ↦ Real.log (1 / ε)) := by
  refine Asymptotics.IsLittleO.of_tendsto_div_atTop ?_
  have h : Tendsto (fun ε : ℝ ↦ -Real.log ε) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  simpa only [div_one, one_div, Real.log_inv] using h

/-- As `ε → 0⁺`, `ε = o(ε * log (1 / ε))`. -/
theorem isLittleO_id_eps_mul_log_inv :
    (fun ε : ℝ ↦ ε) =o[𝓝[>] 0] (fun ε ↦ ε * Real.log (1 / ε)) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have h1 := (Asymptotics.isLittleO_iff.mp isLittleO_one_log_inv) hc
  refine h1.mono fun ε hε ↦ ?_
  have hbound : 1 ≤ c * |Real.log (1 / ε)| := by
    simpa [Real.norm_eq_abs] using hε
  calc
    ‖ε‖ = |ε| := Real.norm_eq_abs ε
    _ = |ε| * 1 := (mul_one _).symm
    _ ≤ |ε| * (c * |Real.log (1 / ε)|) := mul_le_mul_of_nonneg_left hbound (abs_nonneg ε)
    _ = c * ‖ε * Real.log (1 / ε)‖ := by rw [Real.norm_eq_abs, abs_mul]; ring

/-- If `y ε - y₀ = O(ε * log (1 / ε))` as `ε → 0⁺`, then `(y ε - y₀) ^ 2 / ε = o(1)`. -/
theorem isLittleO_sq_div_eps_of_isBigO_eps_mul_log_inv {y : ℝ → ℝ} {y₀ : ℝ}
    (hy : (fun ε ↦ y ε - y₀) =O[𝓝[>] 0] (fun ε ↦ ε * Real.log (1 / ε))) :
    (fun ε ↦ (y ε - y₀) ^ 2 / ε) =o[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) := by
  have hsq : (fun ε ↦ (y ε - y₀) ^ 2) =O[𝓝[>] 0] (fun ε ↦ (ε * Real.log (1 / ε)) ^ 2) :=
    hy.pow 2
  have hdiv :
      (fun ε ↦ (y ε - y₀) ^ 2 / ε) =O[𝓝[>] 0] (fun ε ↦ (ε * Real.log (1 / ε)) ^ 2 / ε) := by
    rw [Asymptotics.isBigO_iff] at hsq ⊢
    obtain ⟨C, hC⟩ := hsq
    refine ⟨C, hC.mono fun ε hε ↦ ?_⟩
    simpa only [Real.norm_eq_abs, abs_div, mul_div_assoc] using
      div_le_div_of_nonneg_right hε (abs_nonneg ε)
  exact hdiv.trans_isLittleO isLittleO_eps_mul_log_inv_sq_div_eps

/-- Extracting the `O(ε)` remainder from an asymptotic linear balance
`a * (y ε - y₀) / ε + c * log (1 / ε) + R ε = 0` with `a ≠ 0` and `R = O(1)` as `ε → 0⁺`. -/
theorem isBigO_sub_of_linear_plus_err {y R : ℝ → ℝ} {a y₀ c : ℝ} (ha : a ≠ 0)
    (heq : ∀ᶠ ε in 𝓝[>] 0, a * (y ε - y₀) / ε + c * Real.log (1 / ε) + R ε = 0)
    (hR : R =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ))) :
    (fun ε ↦ y ε - (y₀ - (c / a) * ε * Real.log (1 / ε))) =O[𝓝[>] 0] id := by
  have hmem : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := eventually_mem_nhdsWithin
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hR
  rw [Asymptotics.isBigO_iff]
  refine ⟨C / |a|, (heq.and (hmem.and hC)).mono fun ε hε ↦ ?_⟩
  rcases hε with ⟨heq', hε_pos, hRC⟩
  have hε_ne : ε ≠ 0 := hε_pos.ne'
  have hmul : (a * (y ε - y₀) / ε + c * Real.log (1 / ε) + R ε) * (ε / a) = 0 := by
    rw [heq', zero_mul]
  have hexp : y ε - (y₀ - (c / a) * ε * Real.log (1 / ε)) = -(R ε / a) * ε := by
    have halg : y ε - (y₀ - (c / a) * ε * Real.log (1 / ε)) + (R ε / a) * ε = 0 := by
      calc
        y ε - (y₀ - (c / a) * ε * Real.log (1 / ε)) + (R ε / a) * ε
            = (a * (y ε - y₀) / ε + c * Real.log (1 / ε) + R ε) * (ε / a) := by
              field_simp [ha, hε_ne]
              ring
        _ = 0 := hmul
    linarith
  have hR_abs : |R ε| ≤ C := by
    simpa [Real.norm_eq_abs] using hRC
  rw [hexp, Real.norm_eq_abs, abs_mul, abs_neg, abs_div]
  change |R ε| / |a| * |ε| ≤ C / |a| * ‖ε‖
  rw [Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hR_abs (abs_nonneg a)) (abs_nonneg ε)

end

end Papers.arxiv_2610_15670
