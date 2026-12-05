module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Istrate, "On the Cauchy-Hamel
   Continuity of Real Functions", arXiv:2608.16942v2, https://arxiv.org/abs/2608.16942v2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Basic
public import Papers.arxiv_2608_16942.Constructions
public import Papers.arxiv_2608_16942.Defs
public import Papers.arxiv_2608_16942.Realization

import PaperLib.Analysis.Real.CauchyFunctional
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Instances.Irrational
import Mathlib.Topology.Instances.Rat

/-!
# Strict Separations, Non-Topologizability, and the Inclusion Diagram

This module formalizes the remaining separation theorem and non-topologizability corollary from
`s04_constructions.tex` (lines 595–647), together with the summary of regularity Tests #1–#2 and
Figure 1 (`s01_introduction.tex`), for Gabriel Istrate's paper *"On the Cauchy-Hamel Continuity of
Real Functions"* (`arXiv:2608.16942`):

1. **Strict separations (`s04_constructions.tex`, lines 595–637)**:
   `IsQContinuous` strictly contains `IsBilaterallyQContinuous`
   (`exists_isQContinuous_not_isBilaterallyQContinuous`), and `IsLocallyAlmostContinuous` strictly
   contains `IsTauQContinuous` (`dirichletFun`, `dirichletFun_isLocallyAlmostContinuous`,
   `dirichletFun_not_isTauQContinuous`, `exists_isLocallyAlmostContinuous_not_isTauQContinuous`).
2. **Non-topologizability (`s04_constructions.tex`, lines 639–646)**:
   neither `IsQContinuous` nor `IsBilaterallyQContinuous` coincides with continuity for any
   topology on `ℝ` (`not_exists_topology_iff_isQContinuous`,
   `not_exists_topology_iff_isBilaterallyQContinuous`).
3. **Overview of Table 1 and Figure 1 (`s01_introduction.tex`)**:
   Tests #1–#2 across all eight weak continuity notions (`all_candidates_pass_test1`,
   `all_candidates_pass_test2`) and the complete system of inclusions, strict separations, and
   incomparabilities (`qContinuity_inclusion_and_incomparability_diagram`).

## Main declarations

* `exists_isQContinuous_not_isBilaterallyQContinuous`.
* `dirichletFun`, `dirichletFun_isLocallyAlmostContinuous`, `dirichletFun_not_isTauQContinuous`,
  `exists_isLocallyAlmostContinuous_not_isTauQContinuous`.
* `not_exists_topology_iff_isQContinuous`,
  `not_exists_topology_iff_isBilaterallyQContinuous`.
* `continuous_isLocallyAlmostQuasicontinuous`, `addMonoidHom_isLocallyAlmostContinuous`,
  `addMonoidHom_isLocallyAlmostQuasicontinuous`, `all_candidates_pass_test1`,
  `all_candidates_pass_test2`, `qContinuity_inclusion_and_incomparability_diagram`.

## Source correspondence

* `s04_constructions.tex`:
  - Theorem (lines 595–637): `exists_isQContinuous_not_isBilaterallyQContinuous`,
    `dirichletFun`, `dirichletFun_isLocallyAlmostContinuous`, `dirichletFun_not_isTauQContinuous`,
    `exists_isLocallyAlmostContinuous_not_isTauQContinuous`.
  - Corollary (lines 639–646): `not_exists_topology_iff_isQContinuous`,
    `not_exists_topology_iff_isBilaterallyQContinuous`.
* `s01_introduction.tex`:
  - Table 1 (Tests #1–#2) & Figure 1 (`\label{fig-1}`): `all_candidates_pass_test1`,
    `all_candidates_pass_test2`, `qContinuity_inclusion_and_incomparability_diagram`.

-/

@[expose] public section

namespace Papers.arxiv_2608_16942

open Filter Function Metric Set TopologicalSpace
open scoped Topology

/-! ### 1. Strict Separations and Non-Topologizability (`s04_constructions.tex`) -/

section StrictSeparations

private lemma continuousOn_affine_ratSeg_addMonoidHom (K : ℝ →+ ℝ) {y z : ℝ} (hyz : y < z) :
    ∃ g : ℝ → ℝ, ContinuousOn g (Set.Icc y z) ∧ ∀ t ∈ ratSeg y z, g t = K t := by
  let g : ℝ → ℝ := fun t ↦ ((z - t) / (z - y)) * K y + ((t - y) / (z - y)) * K z
  refine ⟨g, ?_, fun t ht ↦ ?_⟩
  · have hc1 : Continuous fun t : ℝ ↦ (z - t) / (z - y) :=
      (continuous_const.sub continuous_id).div_const (z - y)
    have hc2 : Continuous fun t : ℝ ↦ (t - y) / (z - y) :=
      (continuous_id.sub continuous_const).div_const (z - y)
    exact ((hc1.mul continuous_const).add (hc2.mul continuous_const)).continuousOn
  · obtain ⟨q, _, _, rfl⟩ := ht
    have hzy : z - y ≠ 0 := (sub_pos.mpr hyz).ne'
    have h1 : (z - ((q : ℝ) * y + (1 - (q : ℝ)) * z)) / (z - y) = (q : ℝ) := by
      field_simp [hzy]; ring
    have h2 : (((q : ℝ) * y + (1 - (q : ℝ)) * z) - y) / (z - y) = 1 - (q : ℝ) := by
      field_simp [hzy]; ring
    have hm1 : K ((q : ℝ) * y) = (q : ℝ) * K y := Real.addMonoidHom_ratCast_mul K q y
    have hm2 : K ((1 - (q : ℝ)) * z) = (1 - (q : ℝ)) * K z := by
      simpa using Real.addMonoidHom_ratCast_mul K (1 - q) z
    dsimp [g]
    rw [h1, h2, map_add, hm1, hm2]

/-- **Strict separation between $\mathbb{Q}$-continuity and bilateral $\mathbb{Q}$-continuity**
(`s04_constructions.tex`, Theorem part (a)): there exists a $\mathbb{Q}$-continuous function
`f : ℝ → ℝ` that is not bilaterally $\mathbb{Q}$-continuous (indeed fails at `0`). -/
theorem exists_isQContinuous_not_isBilaterallyQContinuous :
    ∃ f : ℝ → ℝ, IsQContinuous f ∧ ¬ IsBilaterallyQContinuous f := by
  obtain ⟨K, hK1, hKsqrt⟩ := Real.exists_addMonoidHom_one_eq_zero_sqrt_two_eq_one
  let f : ℝ → ℝ := fun x ↦ if x ≤ 0 then 0 else K x
  have hf_eq_K_of_nonneg : ∀ {t : ℝ}, 0 ≤ t → f t = K t := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | hpos
    · simp [f, map_zero]
    · simp [f, hpos.not_ge]
  have hf_Q : IsQContinuous f := by
    intro x
    rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
    · refine ⟨⟨-x, neg_pos.mpr hx_neg, fun y z _ hyz hz ↦ ?_⟩,
        ⟨-x, neg_pos.mpr hx_neg, fun y z _ hyz hz ↦ ?_⟩⟩
      · refine ⟨fun _ ↦ 0, continuousOn_const, fun t ht ↦ ?_⟩
        have htle : t ≤ 0 := (ratSeg_subset_Icc hyz.le ht).2.trans (hz.trans hx_neg.le)
        simp [f, htle]
      · refine ⟨fun _ ↦ 0, continuousOn_const, fun t ht ↦ ?_⟩
        have htz : t ≤ z := (ratSeg_subset_Icc hyz.le ht).2
        have htle : t ≤ 0 := by linarith
        simp [f, htle]
    · refine ⟨⟨1, zero_lt_one, fun y z _ hyz hz ↦ ?_⟩,
        ⟨1, zero_lt_one, fun y z hy hyz _ ↦ ?_⟩⟩
      · refine ⟨fun _ ↦ 0, continuousOn_const, fun t ht ↦ ?_⟩
        have htle : t ≤ 0 := (ratSeg_subset_Icc hyz.le ht).2.trans hz
        simp [f, htle]
      · obtain ⟨g, hgc, hgeq⟩ := continuousOn_affine_ratSeg_addMonoidHom K hyz
        refine ⟨g, hgc, fun t ht ↦ ?_⟩
        have htnn : 0 ≤ t := hy.trans (ratSeg_subset_Icc hyz.le ht).1
        rw [hf_eq_K_of_nonneg htnn, hgeq t ht]
    · refine ⟨⟨x, hx_pos, fun y z hy hyz _ ↦ ?_⟩,
        ⟨x, hx_pos, fun y z hy hyz _ ↦ ?_⟩⟩
      · obtain ⟨g, hgc, hgeq⟩ := continuousOn_affine_ratSeg_addMonoidHom K hyz
        refine ⟨g, hgc, fun t ht ↦ ?_⟩
        have htnn : 0 ≤ t := by linarith [(ratSeg_subset_Icc hyz.le ht).1]
        rw [hf_eq_K_of_nonneg htnn, hgeq t ht]
      · obtain ⟨g, hgc, hgeq⟩ := continuousOn_affine_ratSeg_addMonoidHom K hyz
        refine ⟨g, hgc, fun t ht ↦ ?_⟩
        have htnn : 0 ≤ t := (hx_pos.le.trans hy).trans (ratSeg_subset_Icc hyz.le ht).1
        rw [hf_eq_K_of_nonneg htnn, hgeq t ht]
  refine ⟨f, hf_Q, fun hbil_all ↦ ?_⟩
  obtain ⟨ε, hε, hbil⟩ := hbil_all 0
  have hsqrt_pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_gt1 : (1 : ℝ) < √2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  obtain ⟨r, hr_pos, hr_lt⟩ := exists_rat_btwn (div_pos hε hsqrt_pos)
  have hr_pos' : (0 : ℝ) < r := hr_pos
  have hr_sqrt_lt : (r : ℝ) * √2 < ε := (lt_div_iff₀ hsqrt_pos).mp hr_lt
  have hle_left : 0 - ε ≤ -(r : ℝ) := by linarith [mul_lt_mul_of_pos_left hsqrt_gt1 hr_pos']
  have hlt_mid : -(r : ℝ) < (r : ℝ) * √2 := by linarith [mul_pos hr_pos' hsqrt_pos]
  have hle_right : (r : ℝ) * √2 ≤ 0 + ε := by linarith
  obtain ⟨g, hgc, hgeq⟩ := hbil (-(r : ℝ)) ((r : ℝ) * √2) hle_left hlt_mid hle_right
  let α₀ : ℝ := √2 / (1 + √2)
  have h1sqrt_pos : 0 < 1 + √2 := by linarith
  have hα₀_pos : 0 < α₀ := div_pos hsqrt_pos h1sqrt_pos
  have hα₀_lt : α₀ < 1 := (div_lt_one h1sqrt_pos).mpr (by linarith)
  let x_of : ℝ → ℝ := fun α ↦ α * (-(r : ℝ)) + (1 - α) * ((r : ℝ) * √2)
  have hx₀ : x_of α₀ = 0 := by
    dsimp [x_of, α₀]
    field_simp [h1sqrt_pos.ne']
    ring
  have hq_pair : ∀ n : ℕ, ∃ q : ℚ,
      max 0 (α₀ - 1 / ((n : ℝ) + 1)) < (q : ℝ) ∧ (q : ℝ) < α₀ := by
    intro n
    exact exists_rat_btwn (max_lt hα₀_pos (sub_lt_self α₀ (by positivity)))
  have hp_pair : ∀ n : ℕ, ∃ p : ℚ,
      α₀ < (p : ℝ) ∧ (p : ℝ) < min 1 (α₀ + 1 / ((n : ℝ) + 1)) := by
    intro n
    exact exists_rat_btwn (lt_min hα₀_lt (lt_add_of_pos_right α₀ (by positivity)))
  choose q hq_lo hq_hi using hq_pair
  choose p hp_lo hp_hi using hp_pair
  have hq_mem : ∀ n : ℕ, x_of (q n : ℝ) ∈ ratSeg (-(r : ℝ)) ((r : ℝ) * √2) := fun n ↦
    ⟨q n, Rat.cast_nonneg.mp ((le_max_left 0 _).trans (hq_lo n).le),
      Rat.cast_le.mp (show ((q n : ℝ) ≤ ((1 : ℚ) : ℝ)) by
        push_cast; exact (hq_hi n).le.trans hα₀_lt.le), rfl⟩
  have hp_mem : ∀ n : ℕ, x_of (p n : ℝ) ∈ ratSeg (-(r : ℝ)) ((r : ℝ) * √2) := fun n ↦
    ⟨p n, Rat.cast_nonneg.mp (hα₀_pos.le.trans (hp_lo n).le),
      Rat.cast_le.mp (show ((p n : ℝ) ≤ ((1 : ℚ) : ℝ)) by
        push_cast; exact (hp_hi n).le.trans (min_le_left _ _)), rfl⟩
  have hK_neg_r : K (-(r : ℝ)) = 0 := by
    have h1 : K ((-r : ℚ) : ℝ) = ((-r : ℚ) : ℝ) * K 1 := by
      simpa using Real.addMonoidHom_ratCast_mul K (-r) 1
    rw [hK1, mul_zero] at h1
    simpa using h1
  have hK_r_sqrt : K ((r : ℝ) * √2) = (r : ℝ) := by
    rw [Real.addMonoidHom_ratCast_mul K r √2, hKsqrt, mul_one]
  have hfq : ∀ n : ℕ, f (x_of (q n : ℝ)) = (1 - (q n : ℝ)) * (r : ℝ) := by
    intro n
    have hx_pos : 0 < x_of (q n : ℝ) := by
      have h1 : x_of (q n : ℝ) = (r : ℝ) * ((α₀ - (q n : ℝ)) * (1 + √2)) := by
        dsimp [x_of, α₀]
        field_simp [h1sqrt_pos.ne']
        ring
      rw [h1]
      exact mul_pos hr_pos' (mul_pos (sub_pos.mpr (hq_hi n)) h1sqrt_pos)
    dsimp [f]
    rw [ite_eq_right hx_pos.not_ge]
    dsimp [x_of]
    have hm1 : K ((q n : ℝ) * (-(r : ℝ))) = (q n : ℝ) * K (-(r : ℝ)) :=
      Real.addMonoidHom_ratCast_mul K (q n) (-(r : ℝ))
    have hm2 : K ((1 - (q n : ℝ)) * ((r : ℝ) * √2)) = (1 - (q n : ℝ)) * K ((r : ℝ) * √2) := by
      simpa using Real.addMonoidHom_ratCast_mul K (1 - q n) ((r : ℝ) * √2)
    rw [map_add, hm1, hm2, hK_neg_r, hK_r_sqrt, mul_zero, zero_add]
  have hfp : ∀ n : ℕ, f (x_of (p n : ℝ)) = 0 := by
    intro n
    have hx_neg : x_of (p n : ℝ) < 0 := by
      have h1 : x_of (p n : ℝ) = (r : ℝ) * ((α₀ - (p n : ℝ)) * (1 + √2)) := by
        dsimp [x_of, α₀]
        field_simp [h1sqrt_pos.ne']
        ring
      rw [h1]
      exact mul_neg_of_pos_of_neg hr_pos' (mul_neg_of_neg_of_pos (sub_neg.mpr (hp_lo n)) h1sqrt_pos)
    dsimp [f]
    rw [ite_eq_left hx_neg.le]
  have hq_tend : Tendsto (fun n ↦ (q n : ℝ)) atTop (𝓝 α₀) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    refine ⟨N, fun n hn ↦ ?_⟩
    have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
    have h2 : α₀ - 1 / ((n : ℝ) + 1) < (q n : ℝ) := lt_of_le_of_lt (le_max_right _ _) (hq_lo n)
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (hq_hi n)), neg_sub]
    exact (by linarith : α₀ - (q n : ℝ) < 1 / ((n : ℝ) + 1)).trans
      (h1.trans_lt (by simpa [one_div] using hN))
  have hp_tend : Tendsto (fun n ↦ (p n : ℝ)) atTop (𝓝 α₀) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    refine ⟨N, fun n hn ↦ ?_⟩
    have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
    have h2 : (p n : ℝ) < α₀ + 1 / ((n : ℝ) + 1) := lt_of_lt_of_le (hp_hi n) (min_le_right _ _)
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (hp_lo n))]
    exact (by linarith : (p n : ℝ) - α₀ < 1 / ((n : ℝ) + 1)).trans
      (h1.trans_lt (by simpa [one_div] using hN))
  have hxq_tend : Tendsto (fun n ↦ x_of (q n : ℝ)) atTop (𝓝 0) := by
    rw [← hx₀]
    exact ((hq_tend.mul tendsto_const_nhds).add
      ((tendsto_const_nhds.sub hq_tend).mul tendsto_const_nhds))
  have hxp_tend : Tendsto (fun n ↦ x_of (p n : ℝ)) atTop (𝓝 0) := by
    rw [← hx₀]
    exact ((hp_tend.mul tendsto_const_nhds).add
      ((tendsto_const_nhds.sub hp_tend).mul tendsto_const_nhds))
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-(r : ℝ)) ((r : ℝ) * √2) :=
    ⟨by linarith, by positivity⟩
  have hgc0 : ContinuousWithinAt g (Set.Icc (-(r : ℝ)) ((r : ℝ) * √2)) 0 := hgc 0 h0_mem
  have hgq_lim : Tendsto (fun n ↦ g (x_of (q n : ℝ))) atTop (𝓝 (g 0)) :=
    hgc0.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxq_tend
      (Filter.Eventually.of_forall fun n ↦ ratSeg_subset_Icc hlt_mid.le (hq_mem n)))
  have hgp_lim : Tendsto (fun n ↦ g (x_of (p n : ℝ))) atTop (𝓝 (g 0)) :=
    hgc0.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxp_tend
      (Filter.Eventually.of_forall fun n ↦ ratSeg_subset_Icc hlt_mid.le (hp_mem n)))
  have hgq_val : Tendsto (fun n ↦ g (x_of (q n : ℝ))) atTop (𝓝 ((1 - α₀) * (r : ℝ))) := by
    have hfun : (fun n ↦ g (x_of (q n : ℝ))) = fun n ↦ (1 - (q n : ℝ)) * (r : ℝ) :=
      funext fun n ↦ (hgeq _ (hq_mem n)).trans (hfq n)
    rw [hfun]
    exact (tendsto_const_nhds.sub hq_tend).mul tendsto_const_nhds
  have hgp_val : Tendsto (fun n ↦ g (x_of (p n : ℝ))) atTop (𝓝 0) := by
    have hfun : (fun n ↦ g (x_of (p n : ℝ))) = fun _ ↦ (0 : ℝ) :=
      funext fun n ↦ (hgeq _ (hp_mem n)).trans (hfp n)
    rw [hfun]
    exact tendsto_const_nhds
  have hg1 : g 0 = (1 - α₀) * (r : ℝ) := tendsto_nhds_unique hgq_lim hgq_val
  have hg2 : g 0 = 0 := tendsto_nhds_unique hgp_lim hgp_val
  have hpos_val : 0 < (1 - α₀) * (r : ℝ) := mul_pos (sub_pos.mpr hα₀_lt) hr_pos'
  linarith

/-- The Dirichlet function `1_ℚ : ℝ → ℝ`. -/
noncomputable def dirichletFun : ℝ → ℝ :=
  Set.indicator (Set.range ((↑) : ℚ → ℝ)) 1

theorem dirichletFun_def :
    dirichletFun = Set.indicator (Set.range ((↑) : ℚ → ℝ)) 1 := rfl

/-- The Dirichlet function is locally almost continuous. -/
theorem dirichletFun_isLocallyAlmostContinuous : IsLocallyAlmostContinuous dirichletFun := by
  intro x V hV
  by_cases hx : x ∈ Set.range ((↑) : ℚ → ℝ)
  · have hfx : dirichletFun x = 1 := by simp [dirichletFun, hx]
    have h1V : (1 : ℝ) ∈ V := hfx ▸ mem_of_mem_nhds hV
    have hsub : Set.range ((↑) : ℚ → ℝ) ⊆ dirichletFun ⁻¹' V := by
      intro y hy
      rw [Set.mem_preimage, dirichletFun, Set.indicator_of_mem hy]
      exact h1V
    have hcl_rat : closure (Set.range ((↑) : ℚ → ℝ)) = Set.univ :=
      Rat.denseRange_cast.closure_eq
    have hcl : closure (dirichletFun ⁻¹' V) = Set.univ :=
      Set.eq_univ_of_univ_subset (hcl_rat ▸ closure_mono hsub)
    rw [hcl, interior_univ]
    trivial
  · have hfx : dirichletFun x = 0 := by simp [dirichletFun, hx]
    have h0V : (0 : ℝ) ∈ V := hfx ▸ mem_of_mem_nhds hV
    have hsub : (Set.range ((↑) : ℚ → ℝ))ᶜ ⊆ dirichletFun ⁻¹' V := by
      intro y hy
      rw [Set.mem_preimage, dirichletFun, Set.indicator_of_notMem hy]
      exact h0V
    have hcompl_eq : (Set.range ((↑) : ℚ → ℝ))ᶜ = {z : ℝ | Irrational z} := by
      ext z
      rfl
    have hcl_irr : closure (Set.range ((↑) : ℚ → ℝ))ᶜ = Set.univ := by
      rw [hcompl_eq]
      exact dense_irrational.closure_eq
    have hcl : closure (dirichletFun ⁻¹' V) = Set.univ :=
      Set.eq_univ_of_univ_subset (hcl_irr ▸ closure_mono hsub)
    rw [hcl, interior_univ]
    trivial

/-- The Dirichlet function is not $\tau_{\mathbb{Q}}$-continuous. -/
theorem dirichletFun_not_isTauQContinuous : ¬ IsTauQContinuous dirichletFun := by
  intro htauQ
  have hopen : IsOpen[tauQ] (dirichletFun ⁻¹' Set.Ioi (1 / 2)) :=
    isTauQContinuous_iff_isOpen.mp htauQ (Set.Ioi (1 / 2)) isOpen_Ioi
  have h0_mem : (0 : ℝ) ∈ dirichletFun ⁻¹' Set.Ioi (1 / 2) := by
    have h0Q : (0 : ℝ) ∈ Set.range ((↑) : ℚ → ℝ) := ⟨0, by norm_num⟩
    simp [dirichletFun, h0Q]
    norm_num
  have hsqrt_ne : √2 ≠ 0 := by positivity
  obtain ⟨ε, hε, hdir⟩ := isOpen_tauQ_iff.mp hopen 0 h0_mem (√2) hsqrt_ne
  obtain ⟨q, hq0, hqε⟩ := exists_rat_btwn hε
  have hmem := hdir q hq0 hqε
  rw [Set.mem_preimage, Set.mem_Ioi, zero_add] at hmem
  by_cases hq_rat : (q : ℝ) * √2 ∈ Set.range ((↑) : ℚ → ℝ)
  · obtain ⟨r, hr⟩ := hq_rat
    apply irrational_sqrt_two
    refine ⟨r / q, ?_⟩
    have hq_ne : (q : ℝ) ≠ 0 := hq0.ne'
    push_cast
    rw [div_eq_iff hq_ne]
    linarith
  · simp [dirichletFun, hq_rat] at hmem
    norm_num at hmem

/-- **Strict separation between `LAC` and $\tau_{\mathbb{Q}}$-continuity**
(`s04_constructions.tex`, Theorem part (b)): there exists a locally almost continuous function
that is not $\tau_{\mathbb{Q}}$-continuous. -/
theorem exists_isLocallyAlmostContinuous_not_isTauQContinuous :
    ∃ f : ℝ → ℝ, IsLocallyAlmostContinuous f ∧ ¬ IsTauQContinuous f :=
  ⟨dirichletFun, dirichletFun_isLocallyAlmostContinuous, dirichletFun_not_isTauQContinuous⟩

/-- **Non-topologizability of $\mathbb{Q}$-continuity** (`s04_constructions.tex`, final Corollary):
there is no topology `τ` on `ℝ` whose continuous functions into Euclidean `ℝ` are precisely the
$\mathbb{Q}$-continuous functions. -/
theorem not_exists_topology_iff_isQContinuous :
    ¬ ∃ τ : TopologicalSpace ℝ,
      ∀ f : ℝ → ℝ, @Continuous ℝ ℝ τ UniformSpace.toTopologicalSpace f ↔ IsQContinuous f := by
  rintro ⟨τ, hτ⟩
  have hle_init : τ ≤ tauInitQ := by
    rw [tauInitQ_def]
    exact le_iInf fun f ↦ continuous_iff_le_induced.mp ((hτ f.1).mpr f.2)
  have hle_tauQ : τ ≤ tauQ := hle_init.trans_eq tauInitQ_eq_tauQ
  obtain ⟨f, hf_tauQ, hf_notQ⟩ := exists_isTauQContinuous_not_isQContinuousAt
  have hf_tau : @Continuous ℝ ℝ τ UniformSpace.toTopologicalSpace f :=
    continuous_le_dom hle_tauQ (isTauQContinuous_iff.mp hf_tauQ)
  exact hf_notQ 0 (((hτ f).mp hf_tau) 0)

/-- **Non-topologizability of bilateral $\mathbb{Q}$-continuity** (`s04_constructions.tex`, final
Corollary): there is no topology `τ` on `ℝ` whose continuous functions into Euclidean `ℝ` are
precisely the bilaterally $\mathbb{Q}$-continuous functions. -/
theorem not_exists_topology_iff_isBilaterallyQContinuous :
    ¬ ∃ τ : TopologicalSpace ℝ,
      ∀ f : ℝ → ℝ,
        @Continuous ℝ ℝ τ UniformSpace.toTopologicalSpace f ↔ IsBilaterallyQContinuous f := by
  rintro ⟨τ, hτ⟩
  have hle_init : τ ≤ tauInitBiQ := by
    rw [tauInitBiQ_def]
    exact le_iInf fun g ↦ continuous_iff_le_induced.mp ((hτ g.1).mpr g.2)
  have hle_tauQ : τ ≤ tauQ := hle_init.trans_eq tauInitBiQ_eq_tauQ
  obtain ⟨f, hf_tauQ, hf_notQ⟩ := exists_isTauQContinuous_not_isQContinuousAt
  have hf_tau : @Continuous ℝ ℝ τ UniformSpace.toTopologicalSpace f :=
    continuous_le_dom hle_tauQ (isTauQContinuous_iff.mp hf_tauQ)
  exact hf_notQ 0 ((((hτ f).mp hf_tau).isQContinuous) 0)

end StrictSeparations

/-! ### 2. Table 1 Regularity Tests and Figure 1 Inclusion Diagram (`s01_introduction.tex`) -/

section DiagramSummary

theorem continuous_isLocallyAlmostQuasicontinuous {f : ℝ → ℝ} (hf : Continuous f) :
    IsLocallyAlmostQuasicontinuous f :=
  (continuous_isLocallyAlmostContinuous hf).isLocallyAlmostQuasicontinuous

theorem addMonoidHom_isLocallyAlmostContinuous (H : ℝ →+ ℝ) :
    IsLocallyAlmostContinuous H :=
  (addMonoidHom_isTauQContinuous H).isLocallyAlmostContinuous

theorem addMonoidHom_isLocallyAlmostQuasicontinuous (H : ℝ →+ ℝ) :
    IsLocallyAlmostQuasicontinuous H :=
  (addMonoidHom_isLocallyAlmostContinuous H).isLocallyAlmostQuasicontinuous

/-- **Test #1 (`s01_introduction.tex`)**: every ordinary continuous function `f : ℝ → ℝ` satisfies
all eight weak continuity notions. -/
theorem all_candidates_pass_test1 {f : ℝ → ℝ} (hf : Continuous f) :
    IsBilaterallyQContinuous f ∧ IsQContinuous f ∧ IsTauQContinuous f ∧ IsTauHContinuous f ∧
      IsLocallyAlmostContinuous f ∧ IsLocallyAlmostQuasicontinuous f ∧ IsGraphContinuous f ∧
      (∀ x : ℝ, IsSymmetricAt f x) :=
  ⟨continuous_isBilaterallyQContinuous hf, continuous_isQContinuous hf,
    continuous_isTauQContinuous hf, continuous_isTauHContinuous hf,
    continuous_isLocallyAlmostContinuous hf, continuous_isLocallyAlmostQuasicontinuous hf,
    continuous_isGraphContinuous hf, fun _ ↦ continuousAt_isSymmetricAt hf.continuousAt⟩

/-- **Test #2 (`s01_introduction.tex`)**: every additive homomorphism `H : ℝ →+ ℝ` satisfies all
eight weak continuity notions. -/
theorem all_candidates_pass_test2 (H : ℝ →+ ℝ) :
    IsBilaterallyQContinuous H ∧ IsQContinuous H ∧ IsTauQContinuous H ∧ IsTauHContinuous H ∧
      IsLocallyAlmostContinuous H ∧ IsLocallyAlmostQuasicontinuous H ∧ IsGraphContinuous H ∧
      (∀ x : ℝ, IsSymmetricAt H x) :=
  ⟨addMonoidHom_isBilaterallyQContinuous H, addMonoidHom_isQContinuous H,
    addMonoidHom_isTauQContinuous H, addMonoidHom_isTauHContinuous H,
    addMonoidHom_isLocallyAlmostContinuous H, addMonoidHom_isLocallyAlmostQuasicontinuous H,
    addMonoidHom_isGraphContinuous H, fun x ↦ addMonoidHom_isSymmetricAt H x⟩

/-- **Figure 1 (`\label{fig-1}`, `s01_introduction.tex`)**: complete system of inclusions, strict
separations, and incomparabilities across the five surviving continuity classes:
- `C(ℝ) ⊊ C_{biℚ} ⊊ C_{ℚ} ⊊ C(τ_{ℚ}) ⊊ LAC`
- `C(ℝ) ⊊ C(τ_{H}) ⊊ C(τ_{ℚ})`
- `C(τ_{H})` is incomparable with both `C_{biℚ}` and `C_{ℚ}`. -/
theorem qContinuity_inclusion_and_incomparability_diagram :
    (∀ f : ℝ → ℝ, Continuous f → IsBilaterallyQContinuous f) ∧
    (∃ f : ℝ → ℝ, IsBilaterallyQContinuous f ∧ ¬ Continuous f) ∧
    (∀ f : ℝ → ℝ, IsBilaterallyQContinuous f → IsQContinuous f) ∧
    (∃ f : ℝ → ℝ, IsQContinuous f ∧ ¬ IsBilaterallyQContinuous f) ∧
    (∀ f : ℝ → ℝ, IsQContinuous f → IsTauQContinuous f) ∧
    (∃ f : ℝ → ℝ, IsTauQContinuous f ∧ ¬ IsQContinuous f) ∧
    (∀ f : ℝ → ℝ, IsTauQContinuous f → IsLocallyAlmostContinuous f) ∧
    (∃ f : ℝ → ℝ, IsLocallyAlmostContinuous f ∧ ¬ IsTauQContinuous f) ∧
    (∀ f : ℝ → ℝ, Continuous f → IsTauHContinuous f) ∧
    (∃ f : ℝ → ℝ, IsTauHContinuous f ∧ ¬ Continuous f) ∧
    (∀ f : ℝ → ℝ, IsTauHContinuous f → IsTauQContinuous f) ∧
    (∃ f : ℝ → ℝ, IsTauQContinuous f ∧ ¬ IsTauHContinuous f) ∧
    (∃ f : ℝ → ℝ, IsTauHContinuous f ∧ ¬ IsBilaterallyQContinuous f) ∧
    (∃ f : ℝ → ℝ, IsBilaterallyQContinuous f ∧ ¬ IsTauHContinuous f) ∧
    (∃ f : ℝ → ℝ, IsTauHContinuous f ∧ ¬ IsQContinuous f) ∧
    (∃ f : ℝ → ℝ, IsQContinuous f ∧ ¬ IsTauHContinuous f) := by
  obtain ⟨K, hK1, hKsqrt⟩ := Real.exists_addMonoidHom_one_eq_zero_sqrt_two_eq_one
  have hK_not_cont : ¬ Continuous K := by
    intro hc
    have h := (Real.dense_graph_and_not_continuousAt_and_not_aemeasurable_of_one_sqrt_two
      hK1 hKsqrt).2.1 0
    exact h hc.continuousAt
  obtain ⟨f_q_nbi, hq_nbi1, hq_nbi2⟩ := exists_isQContinuous_not_isBilaterallyQContinuous
  obtain ⟨f_tQ_nQ, htQ_nQ1, htQ_nQ2⟩ := exists_isTauQContinuous_not_isQContinuousAt
  obtain ⟨f_lac_ntQ, hlac_ntQ1, hlac_ntQ2⟩ := exists_isLocallyAlmostContinuous_not_isTauQContinuous
  obtain ⟨f_tH_nQ, htH_nQ1, htH_nQ2⟩ := exists_isTauHContinuous_not_isQContinuousAt
  obtain ⟨f_bi_ntH, hbi_ntH1, _, hbi_ntH2⟩ :=
    exists_isBilaterallyQContinuous_not_continuousAt_tauH_zero
  exact
    ⟨fun _ ↦ continuous_isBilaterallyQContinuous,
     ⟨K, addMonoidHom_isBilaterallyQContinuous K, hK_not_cont⟩,
     fun _ ↦ IsBilaterallyQContinuous.isQContinuous,
     ⟨f_q_nbi, hq_nbi1, hq_nbi2⟩,
     fun _ ↦ IsQContinuous.isTauQContinuous,
     ⟨f_tQ_nQ, htQ_nQ1, fun h ↦ htQ_nQ2 0 (h 0)⟩,
     fun _ ↦ IsTauQContinuous.isLocallyAlmostContinuous,
     ⟨f_lac_ntQ, hlac_ntQ1, hlac_ntQ2⟩,
     fun _ ↦ continuous_isTauHContinuous,
     ⟨K, addMonoidHom_isTauHContinuous K, hK_not_cont⟩,
     fun _ ↦ IsTauHContinuous.isTauQContinuous,
     ⟨f_bi_ntH, hbi_ntH1.isTauQContinuous, hbi_ntH2⟩,
     ⟨f_tH_nQ, htH_nQ1, fun h ↦ htH_nQ2 0 (h.isQContinuous 0)⟩,
     ⟨f_bi_ntH, hbi_ntH1, hbi_ntH2⟩,
     ⟨f_tH_nQ, htH_nQ1, fun h ↦ htH_nQ2 0 (h 0)⟩,
     ⟨f_bi_ntH, hbi_ntH1.isQContinuous, hbi_ntH2⟩⟩

end DiagramSummary

end Papers.arxiv_2608_16942

end
