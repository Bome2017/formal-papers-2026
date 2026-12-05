module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tudor Micu, Cornel Pintea, George C.
   Țurcaș, "High-level convexity for products of squared Euclidean distance functions",
   arXiv:2606.00316, https://arxiv.org/abs/2606.00316. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_00316.Defs

import PaperLib.Analysis.Calculus.SecondOrderTaylor
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Papers.arxiv_2606_00316.HighLevelCriterion
import Papers.arxiv_2606_00316.TwoCentre

/-!
# Exact Two-Centre Threshold, Sharpness, Truncation Levels, and Cassini Comparison

This module formalizes Sections 5 and 6 of `arXiv:2606.00316`:

* `Papers.arxiv_2606_00316.convexOn_truncFn_of_superlevel_subset_hessPosSet` and
  `Papers.arxiv_2606_00316.smallestConvexLevel_le_max_infVal_hMax`: if `f : ℝⁿ → ℝ` is `C²` and
  `f⁻¹([τ, ∞)) ⊆ Hess⁺(f)`, then the upper truncation `T_τ(f) = max τ f` is globally convex, so
  `scl(f) ≤ max (inf f) (h_max(f))`.
* `Papers.arxiv_2606_00316.hMax_twoCentreProd` and
  `Papers.arxiv_2606_00316.hMax_twoCentreProd_eq_norm_sub_pow_four_div_four`: for `p ≠ q` and
  `n ≥ 2`, `h_max(F_{p,q}) = 4 a⁴ = ‖p - q‖⁴ / 4`.
* `Papers.arxiv_2606_00316.convex_sublevel_twoCentreProd`: for every `λ > 4 a⁴`, the sublevel
  set `{x | F_{p,q}(x) ≤ λ}` is convex.
* `Papers.arxiv_2606_00316.not_convex_sublevel_twoCentreProd`: for `n ≥ 2` and every
  `0 ≤ λ < 4 a⁴`, the sublevel set `{x | F_{p,q}(x) ≤ λ}` is not convex.
* `Papers.arxiv_2606_00316.truncation_levels_twoCentreProd`: for `n ≥ 2`,
  `sql(F_{p,q}) = scl(F_{p,q}) = h_max(F_{p,q}) = ‖p - q‖⁴ / 4`.
* `Papers.arxiv_2606_00316.cassiniPoly` and
  `Papers.arxiv_2606_00316.twoCentreProd_planar_eq_cassiniPoly_add`: comparison in `ℝ²` between
  `F_{(-a,0),(a,0)}` and the classical Cassini polynomial `f_a(x, y) + a⁴`.

## Source correspondence

* Section 5, Theorem:
  `twoCentreProd_eq_four_norm_pow_four_of_twoCentreDisc_eq_zero`,
  `twoCentreProd_le_four_norm_halfDiffVec_pow_four_of_mem_hessPosCompl`,
  `exists_mem_hessPosCompl_twoCentreProd_eq`, `hMax_twoCentreProd`,
  `hMax_twoCentreProd_eq_norm_sub_pow_four_div_four`.
* Section 5, Corollary:
  `convex_sublevel_twoCentreProd`.
* Section 5, Theorem:
  `not_convex_sublevel_twoCentreProd`.
* Section 5, Corollary:
  `convexOn_truncFn_of_superlevel_subset_hessPosSet`,
  `smallestConvexLevel_le_max_infVal_hMax`, `infVal_twoCentreProd`,
  `truncation_levels_twoCentreProd`.
* Section 6 (`Cassini comparison and open problems`):
  `cassiniPoly`, `twoCentreProd_planar_eq_cassiniPoly_add`, `twoCentreProd_planar_origin`,
  `hMax_twoCentreProd_planar`.

## Formalization Notes

None.
-/

public section

open Filter Set Metric
open scoped EuclideanSpace InnerProductSpace Topology

namespace Papers.arxiv_2606_00316

section TruncationConvexity

variable {n : ℕ}

/-- **Convexity of high upper truncations**: if `f : ℝⁿ → ℝ` is `C²` and
`f⁻¹([τ, ∞)) ⊆ Hess⁺(f)`, then `T_τ(f) = max τ f` is convex on `ℝⁿ`. -/
theorem convexOn_truncFn_of_superlevel_subset_hessPosSet
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f) {τ : ℝ}
    (hsuper : f ⁻¹' Set.Ici τ ⊆ hessPosSet f) :
    ConvexOn ℝ Set.univ (truncFn τ f) := by
  classical
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [truncFn_apply, smul_eq_mul]
  by_cases hle : f (a • x + b • y) ≤ τ
  · rw [max_eq_left hle]
    have h1 : a * τ ≤ a * max τ (f x) := mul_le_mul_of_nonneg_left (le_max_left _ _) ha
    have h2 : b * τ ≤ b * max τ (f y) := mul_le_mul_of_nonneg_left (le_max_left _ _) hb
    have hsum : a * τ + b * τ = τ := by rw [← add_mul, hab, one_mul]
    linarith
  push Not at hle
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    simp [hb1]
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    simp [ha1]
  rcases eq_or_ne x y with rfl | hxy
  · rw [← add_smul, hab, one_smul, ← add_mul, hab, one_mul]
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ (1 - s) • x + s • y
  let φ : ℝ → ℝ := fun s ↦ f (γ s)
  have hγ_line : ∀ s : ℝ, γ s = x + s • (y - x) := fun s ↦ by
    dsimp [γ]
    module
  have hγ_b : γ b = a • x + b • y := by
    dsimp [γ]
    rw [show (1 - b : ℝ) = a by linarith]
  have hφ_b : τ < φ b := by
    dsimp [φ]
    rwa [hγ_b]
  have hφ_cont : Continuous φ :=
    hf.continuous.comp
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const))
  let S₁ : Set ℝ := {s ∈ Set.Icc (0 : ℝ) b | φ s ≤ τ}
  let S₂ : Set ℝ := {s ∈ Set.Icc b (1 : ℝ) | φ s ≤ τ}
  have hS₁_closed : IsClosed S₁ := isClosed_Icc.inter (isClosed_le hφ_cont continuous_const)
  have hS₂_closed : IsClosed S₂ := isClosed_Icc.inter (isClosed_le hφ_cont continuous_const)
  have hS₁_bdd : BddAbove S₁ := ⟨b, fun _ hs ↦ hs.1.2⟩
  have hS₂_bdd : BddBelow S₂ := ⟨b, fun _ hs ↦ hs.1.1⟩
  let s₁ : ℝ := if S₁.Nonempty then sSup S₁ else 0
  let s₂ : ℝ := if S₂.Nonempty then sInf S₂ else 1
  have hs₁_lt : s₁ < b := by
    by_cases hne : S₁.Nonempty
    · dsimp [s₁]
      rw [ite_eq_left hne]
      have hmem := hS₁_closed.csSup_mem hne hS₁_bdd
      have hne_b : sSup S₁ ≠ b := by
        intro heq
        have hle' : φ b ≤ τ := heq ▸ hmem.2
        linarith
      exact lt_of_le_of_ne hmem.1.2 hne_b
    · dsimp [s₁]
      rw [ite_eq_right hne]
      exact hb_pos
  have hs₁_nn : 0 ≤ s₁ := by
    by_cases hne : S₁.Nonempty
    · dsimp [s₁]
      rw [ite_eq_left hne]
      exact (hS₁_closed.csSup_mem hne hS₁_bdd).1.1
    · dsimp [s₁]
      rw [ite_eq_right hne]
  have hs₂_gt : b < s₂ := by
    by_cases hne : S₂.Nonempty
    · dsimp [s₂]
      rw [ite_eq_left hne]
      have hmem := hS₂_closed.csInf_mem hne hS₂_bdd
      have hne_b : sInf S₂ ≠ b := by
        intro heq
        have hle' : φ b ≤ τ := heq ▸ hmem.2
        linarith
      exact lt_of_le_of_ne hmem.1.1 hne_b.symm
    · dsimp [s₂]
      rw [ite_eq_right hne]
      linarith
  have hs₂_le : s₂ ≤ 1 := by
    by_cases hne : S₂.Nonempty
    · dsimp [s₂]
      rw [ite_eq_left hne]
      exact (hS₂_closed.csInf_mem hne hS₂_bdd).1.2
    · dsimp [s₂]
      rw [ite_eq_right hne]
  have hφ_ge_left : ∀ s ∈ Set.Icc s₁ b, τ ≤ φ s := fun s hs ↦ by
    by_cases hgt : s₁ < s
    · by_contra hlt
      push Not at hlt
      have hs_S₁ : s ∈ S₁ := ⟨⟨hs₁_nn.trans hs.1, hs.2⟩, hlt.le⟩
      have hle_sup : s ≤ sSup S₁ := le_csSup hS₁_bdd hs_S₁
      have hne : S₁.Nonempty := ⟨s, hs_S₁⟩
      have hs₁_eq : s₁ = sSup S₁ := by dsimp [s₁]; rw [ite_eq_left hne]
      linarith
    · have hs_eq : s = s₁ := le_antisymm (not_lt.mp hgt) hs.1
      subst hs_eq
      let seq : ℕ → ℝ := fun k ↦ s₁ + (b - s₁) / ((k : ℝ) + 2)
      have hseq_tend : Tendsto seq atTop (𝓝 s₁) := by
        have hdiv : Tendsto (fun k : ℕ ↦ (b - s₁) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
        simpa [seq] using tendsto_const_nhds.add hdiv
      have hseq_gt : ∀ k : ℕ, τ ≤ φ (seq k) := fun k ↦ by
        have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have hgap : 0 < b - s₁ := sub_pos.mpr hs₁_lt
        have hstep_pos : 0 < (b - s₁) / ((k : ℝ) + 2) := div_pos hgap hk_pos
        have hstep_le : (b - s₁) / ((k : ℝ) + 2) ≤ (b - s₁) / 2 :=
          div_le_div_of_nonneg_left hgap.le (by norm_num) hk_ge2
        have hs_gt' : s₁ < seq k := by dsimp [seq]; linarith
        have hs_le' : seq k ≤ b := by dsimp [seq]; linarith
        by_contra hlt'
        push Not at hlt'
        have hs_S₁ : seq k ∈ S₁ := ⟨⟨hs₁_nn.trans hs_gt'.le, hs_le'⟩, hlt'.le⟩
        have hle_sup : seq k ≤ sSup S₁ := le_csSup hS₁_bdd hs_S₁
        have hne : S₁.Nonempty := ⟨seq k, hs_S₁⟩
        have hs₁_eq : s₁ = sSup S₁ := by dsimp [s₁]; rw [ite_eq_left hne]
        linarith
      exact ge_of_tendsto (hφ_cont.continuousAt.tendsto.comp hseq_tend)
        (Filter.Eventually.of_forall hseq_gt)
  have hφ_ge_right : ∀ s ∈ Set.Icc b s₂, τ ≤ φ s := fun s hs ↦ by
    by_cases hlt : s < s₂
    · by_contra hlt'
      push Not at hlt'
      have hs_S₂ : s ∈ S₂ := ⟨⟨hs.1, hs.2.trans hs₂_le⟩, hlt'.le⟩
      have hinf_le : sInf S₂ ≤ s := csInf_le hS₂_bdd hs_S₂
      have hne : S₂.Nonempty := ⟨s, hs_S₂⟩
      have hs₂_eq : s₂ = sInf S₂ := by dsimp [s₂]; rw [ite_eq_left hne]
      linarith
    · have hs_eq : s = s₂ := le_antisymm hs.2 (not_lt.mp hlt)
      subst hs_eq
      let seq : ℕ → ℝ := fun k ↦ s₂ - (s₂ - b) / ((k : ℝ) + 2)
      have hseq_tend : Tendsto seq atTop (𝓝 s₂) := by
        have hdiv : Tendsto (fun k : ℕ ↦ (s₂ - b) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
        simpa [seq] using tendsto_const_nhds.sub hdiv
      have hseq_gt : ∀ k : ℕ, τ ≤ φ (seq k) := fun k ↦ by
        have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have hgap : 0 < s₂ - b := sub_pos.mpr hs₂_gt
        have hstep_pos : 0 < (s₂ - b) / ((k : ℝ) + 2) := div_pos hgap hk_pos
        have hstep_le : (s₂ - b) / ((k : ℝ) + 2) ≤ (s₂ - b) / 2 :=
          div_le_div_of_nonneg_left hgap.le (by norm_num) hk_ge2
        have hs_lt' : seq k < s₂ := by dsimp [seq]; linarith
        have hs_ge' : b ≤ seq k := by dsimp [seq]; linarith
        by_contra hlt'
        push Not at hlt'
        have hs_S₂ : seq k ∈ S₂ := ⟨⟨hs_ge', hs_lt'.le.trans hs₂_le⟩, hlt'.le⟩
        have hinf_le : sInf S₂ ≤ seq k := csInf_le hS₂_bdd hs_S₂
        have hne : S₂.Nonempty := ⟨seq k, hs_S₂⟩
        have hs₂_eq : s₂ = sInf S₂ := by dsimp [s₂]; rw [ite_eq_left hne]
        linarith
      exact ge_of_tendsto (hφ_cont.continuousAt.tendsto.comp hseq_tend)
        (Filter.Eventually.of_forall hseq_gt)
  have hφ_ge : ∀ s ∈ Set.Icc s₁ s₂, τ ≤ φ s := fun s hs ↦ by
    rcases le_total s b with hsb | hbs
    · exact hφ_ge_left s ⟨hs.1, hsb⟩
    · exact hφ_ge_right s ⟨hbs, hs.2⟩
  let f' : ℝ → ℝ := fun s ↦ fderiv ℝ f (x + s • (y - x)) (y - x)
  let f'' : ℝ → ℝ := fun s ↦ fderiv ℝ (fderiv ℝ f) (x + s • (y - x)) (y - x) (y - x)
  have hφ_line : φ = fun s ↦ f (x + s • (y - x)) := funext fun s ↦ by dsimp [φ]; rw [hγ_line s]
  have hf' : ∀ s ∈ Set.Ioo s₁ s₂, HasDerivWithinAt φ (f' s) (Set.Ioo s₁ s₂) s := fun s _ ↦ by
    rw [hφ_line]
    have hft : HasFDerivAt f (fderiv ℝ f (x + s • (y - x))) (x + s • (y - x)) :=
      ((hf.differentiable (by norm_num)).differentiableAt).hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) s := by
      simpa using ((hasDerivAt_id s).smul_const (y - x)).const_add x
    exact (hft.comp_hasDerivAt s hline).hasDerivWithinAt
  have hf'' : ∀ s ∈ Set.Ioo s₁ s₂, HasDerivWithinAt f' (f'' s) (Set.Ioo s₁ s₂) s := fun s _ ↦ by
    have hf2 : DifferentiableAt ℝ (fderiv ℝ f) (x + s • (y - x)) :=
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero).differentiableAt
    exact (ContDiff.hasDerivAt_fderiv_comp_line hf2).hasDerivWithinAt
  have hf''_nn : ∀ s ∈ Set.Ioo s₁ s₂, 0 ≤ f'' s := fun s hs ↦ by
    have hmem : γ s ∈ hessPosSet f :=
      hsuper (hφ_ge s ⟨hs.1.le, hs.2.le⟩)
    rw [mem_hessPosSet_iff_fderiv hf.contDiffAt] at hmem
    have hpos := hmem (y - x) (sub_ne_zero.mpr hxy.symm)
    rw [hγ_line s] at hpos
    exact hpos.le
  have hconv : ConvexOn ℝ (Set.Icc s₁ s₂) φ := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc s₁ s₂) hφ_cont.continuousOn
      (by simpa [interior_Icc] using hf') (by simpa [interior_Icc] using hf'')
      (by simpa [interior_Icc] using hf''_nn)
  have hs₁₂_lt : s₁ < s₂ := lt_trans hs₁_lt hs₂_gt
  have hs₁₂_pos : 0 < s₂ - s₁ := sub_pos.mpr hs₁₂_lt
  let α' : ℝ := (s₂ - b) / (s₂ - s₁)
  let β' : ℝ := (b - s₁) / (s₂ - s₁)
  have hα'_nn : 0 ≤ α' := div_nonneg (sub_nonneg.mpr hs₂_gt.le) hs₁₂_pos.le
  have hβ'_nn : 0 ≤ β' := div_nonneg (sub_nonneg.mpr hs₁_lt.le) hs₁₂_pos.le
  have hαβ' : α' + β' = 1 := by
    dsimp [α', β']
    field_simp [hs₁₂_pos.ne']
    ring
  have hb_combo : α' • s₁ + β' • s₂ = b := by
    dsimp [α', β']
    field_simp [hs₁₂_pos.ne']
    ring
  have hconv_b : φ b ≤ α' * φ s₁ + β' * φ s₂ := by
    have h := hconv.2 (left_mem_Icc.mpr hs₁₂_lt.le) (right_mem_Icc.mpr hs₁₂_lt.le)
      hα'_nn hβ'_nn hαβ'
    rw [hb_combo] at h
    simpa [smul_eq_mul] using h
  have hRHS_bound : α' * φ s₁ + β' * φ s₂ ≤ a * max τ (f x) + b * max τ (f y) := by
    by_cases h1 : S₁.Nonempty <;> by_cases h2 : S₂.Nonempty
    · have hs₁_mem := hS₁_closed.csSup_mem h1 hS₁_bdd
      have hs₂_mem := hS₂_closed.csInf_mem h2 hS₂_bdd
      have hφ1 : φ s₁ = τ :=
        le_antisymm (by dsimp [s₁]; rw [ite_eq_left h1]; exact hs₁_mem.2)
          (hφ_ge s₁ (left_mem_Icc.mpr hs₁₂_lt.le))
      have hφ2 : φ s₂ = τ :=
        le_antisymm (by dsimp [s₂]; rw [ite_eq_left h2]; exact hs₂_mem.2)
          (hφ_ge s₂ (right_mem_Icc.mpr hs₁₂_lt.le))
      have hle_τ : φ b ≤ τ := by
        calc φ b ≤ α' * φ s₁ + β' * φ s₂ := hconv_b
          _ = (α' + β') * τ := by rw [hφ1, hφ2]; ring
          _ = τ := by rw [hαβ', one_mul]
      linarith
    · have hs₁_mem := hS₁_closed.csSup_mem h1 hS₁_bdd
      have hφ1 : φ s₁ = τ :=
        le_antisymm (by dsimp [s₁]; rw [ite_eq_left h1]; exact hs₁_mem.2)
          (hφ_ge s₁ (left_mem_Icc.mpr hs₁₂_lt.le))
      have hs₂_eq : s₂ = 1 := by dsimp [s₂]; rw [ite_eq_right h2]
      have hφ2 : φ s₂ = f y := by
        rw [hs₂_eq]
        dsimp [φ, γ]
        simp
      have hfy_ge : τ ≤ f y := by
        rw [← hφ2]
        exact hφ_ge s₂ (right_mem_Icc.mpr hs₁₂_lt.le)
      have hmax_y : max τ (f y) = f y := max_eq_right hfy_ge
      have hmax_x : τ ≤ max τ (f x) := le_max_left τ (f x)
      have ha_eq : a = 1 - b := by linarith
      have h1s₁ : 0 < 1 - s₁ := by linarith
      have hdiff_nn : 0 ≤ (1 - b) * τ + b * f y - (α' * τ + β' * f y) := by
        have hident : (1 - b) * τ + b * f y - (α' * τ + β' * f y) =
            (s₁ * (1 - b) / (1 - s₁)) * (f y - τ) := by
          dsimp [α', β']
          rw [hs₂_eq]
          field_simp [h1s₁.ne']
          ring
        rw [hident]
        exact mul_nonneg (div_nonneg (mul_nonneg hs₁_nn (by linarith)) h1s₁.le)
          (sub_nonneg.mpr hfy_ge)
      have h1 : α' * φ s₁ + β' * φ s₂ ≤ (1 - b) * τ + b * f y := by
        rw [hφ1, hφ2]
        linarith
      have h2' : (1 - b) * τ + b * f y ≤ a * max τ (f x) + b * max τ (f y) := by
        rw [hmax_y, ← ha_eq]
        linarith [mul_le_mul_of_nonneg_left hmax_x ha]
      exact h1.trans h2'
    · have hs₂_mem := hS₂_closed.csInf_mem h2 hS₂_bdd
      have hφ2 : φ s₂ = τ :=
        le_antisymm (by dsimp [s₂]; rw [ite_eq_left h2]; exact hs₂_mem.2)
          (hφ_ge s₂ (right_mem_Icc.mpr hs₁₂_lt.le))
      have hs₁_eq : s₁ = 0 := by dsimp [s₁]; rw [ite_eq_right h1]
      have hφ1 : φ s₁ = f x := by
        rw [hs₁_eq]
        dsimp [φ, γ]
        simp
      have hfx_ge : τ ≤ f x := by
        rw [← hφ1]
        exact hφ_ge s₁ (left_mem_Icc.mpr hs₁₂_lt.le)
      have hmax_x : max τ (f x) = f x := max_eq_right hfx_ge
      have hmax_y : τ ≤ max τ (f y) := le_max_left τ (f y)
      have ha_eq : a = 1 - b := by linarith
      have hs₂_pos : 0 < s₂ := by linarith
      have hdiff_nn : 0 ≤ (1 - b) * f x + b * τ - (α' * f x + β' * τ) := by
        have hident : (1 - b) * f x + b * τ - (α' * f x + β' * τ) =
            (b * (1 - s₂) / s₂) * (f x - τ) := by
          dsimp [α', β']
          rw [hs₁_eq]
          field_simp [hs₂_pos.ne']
          ring
        rw [hident]
        exact mul_nonneg (div_nonneg (mul_nonneg hb (by linarith)) hs₂_pos.le)
          (sub_nonneg.mpr hfx_ge)
      have h1 : α' * φ s₁ + β' * φ s₂ ≤ (1 - b) * f x + b * τ := by
        rw [hφ1, hφ2]
        linarith
      have h2' : (1 - b) * f x + b * τ ≤ a * max τ (f x) + b * max τ (f y) := by
        rw [hmax_x, ← ha_eq]
        linarith [mul_le_mul_of_nonneg_left hmax_y hb]
      exact h1.trans h2'
    · have hs₁_eq : s₁ = 0 := by dsimp [s₁]; rw [ite_eq_right h1]
      have hs₂_eq : s₂ = 1 := by dsimp [s₂]; rw [ite_eq_right h2]
      have hφ1 : φ s₁ = f x := by rw [hs₁_eq]; dsimp [φ, γ]; simp
      have hφ2 : φ s₂ = f y := by rw [hs₂_eq]; dsimp [φ, γ]; simp
      have hα' : α' = a := by dsimp [α']; rw [hs₁_eq, hs₂_eq, sub_zero, div_one]; linarith
      have hβ' : β' = b := by dsimp [β']; rw [hs₁_eq, hs₂_eq, sub_zero, sub_zero, div_one]
      rw [hα', hβ', hφ1, hφ2]
      have hx_le : f x ≤ max τ (f x) := le_max_right _ _
      have hy_le : f y ≤ max τ (f y) := le_max_right _ _
      exact add_le_add (mul_le_mul_of_nonneg_left hx_le ha) (mul_le_mul_of_nonneg_left hy_le hb)
  have hmax_b : max τ (f (a • x + b • y)) = φ b := by
    rw [← hγ_b]
    exact max_eq_right hφ_b.le
  rw [hmax_b]
  exact hconv_b.trans hRHS_bound

/-- If `f : ℝⁿ → ℝ` is `C²`, then `scl(f) ≤ max (infVal f) (hMax f)`. -/
theorem smallestConvexLevel_le_max_infVal_hMax {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) :
    smallestConvexLevel f ≤ max (infVal f) (hMax f) := by
  by_cases htop : max (infVal f) (hMax f) = ⊤
  · rw [htop]
    exact le_top
  by_contra hlt
  push Not at hlt
  obtain ⟨t, ht1, ht2⟩ := EReal.exists_between_coe_real hlt
  have hinf : infVal f ≤ (t : EReal) := le_trans (le_max_left _ _) ht1.le
  have hhmax : hMax f < (t : EReal) := lt_of_le_of_lt (le_max_right _ _) ht1
  have hconv : ConvexOn ℝ Set.univ (truncFn t f) :=
    convexOn_truncFn_of_superlevel_subset_hessPosSet hf
      fun _ hx ↦ mem_hessPosSet_of_hMax_lt hhmax hx
  have hscl : smallestConvexLevel f ≤ (t : EReal) := by
    rw [smallestConvexLevel_def]
    exact sInf_le ⟨t, rfl, hinf, hconv⟩
  exact not_lt_of_ge hscl ht2

end TruncationConvexity

section TwoCentreThreshold

variable {n : ℕ}

private lemma exists_unit_orth_of_two_le (hn : 2 ≤ n) {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) :
    ∃ e : EuclideanSpace ℝ (Fin n), ‖e‖ = 1 ∧ ⟪e, u⟫_ℝ = 0 := by
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ {u}
  have hK_dim : Module.finrank ℝ K = 1 := finrank_span_singleton hu
  have hK_orth_add : Module.finrank ℝ K + Module.finrank ℝ Kᗮ =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := K.finrank_add_finrank_orthogonal
  have hK_orth_pos : 0 < Module.finrank ℝ Kᗮ := by
    rw [hK_dim, finrank_euclideanSpace_fin] at hK_orth_add
    omega
  have hK_orth_ne : Kᗮ ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hK_orth_pos
    exact lt_irrefl 0 hK_orth_pos
  obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK_orth_ne
  let e : EuclideanSpace ℝ (Fin n) := ‖w‖⁻¹ • w
  have hnw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  refine ⟨e, by simp [e, norm_smul, inv_mul_cancel₀ hnw_pos.ne'], ?_⟩
  have hwu : ⟪u, w⟫_ℝ = 0 := (Submodule.mem_orthogonal K w).mp hw_mem u
    (Submodule.subset_span (Set.mem_singleton u))
  rw [real_inner_comm] at hwu
  simp [e, inner_smul_left, hwu]

/-- Relationship `4 ‖(p - q)/2‖⁴ = ‖p - q‖⁴ / 4`. -/
theorem four_norm_halfDiffVec_pow_four_eq (p q : EuclideanSpace ℝ (Fin n)) :
    4 * ‖halfDiffVec p q‖ ^ 4 = ‖p - q‖ ^ 4 / 4 := by
  rw [halfDiffVec_def, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  ring

/-- For `n ≥ 2` and `p ≠ q`, `p` lies in `Hess⁺(F_{p,q})`. -/
theorem left_mem_hessPosSet_twoCentreProd (hn : 2 ≤ n) {p q : EuclideanSpace ℝ (Fin n)}
    (hpq : p ≠ q) :
    p ∈ hessPosSet (twoCentreProd p q) := by
  rw [mem_hessPosSet_twoCentreProd_iff hn hpq]
  have hpu : p - midpointVec p q = halfDiffVec p q := by
    rw [midpointVec_def, halfDiffVec_def]
    module
  have hu_pos : 0 < ‖halfDiffVec p q‖ := norm_pos_iff.mpr (halfDiffVec_ne_zero hpq)
  rw [hpu, twoCentreDisc_def, real_inner_self_eq_norm_sq]
  have hval : 3 * ‖halfDiffVec p q‖ ^ 4 + 4 * (‖halfDiffVec p q‖ ^ 2) ^ 2 -
      2 * ‖halfDiffVec p q‖ ^ 2 * ‖halfDiffVec p q‖ ^ 2 - ‖halfDiffVec p q‖ ^ 4 =
      4 * ‖halfDiffVec p q‖ ^ 4 := by
    ring
  rw [hval]
  positivity

/-- For `n ≥ 2` and `p ≠ q`, `q` lies in `Hess⁺(F_{p,q})`. -/
theorem right_mem_hessPosSet_twoCentreProd (hn : 2 ≤ n) {p q : EuclideanSpace ℝ (Fin n)}
    (hpq : p ≠ q) :
    q ∈ hessPosSet (twoCentreProd p q) := by
  rw [mem_hessPosSet_twoCentreProd_iff hn hpq]
  have hqu : q - midpointVec p q = -halfDiffVec p q := by
    rw [midpointVec_def, halfDiffVec_def]
    module
  have hu_pos : 0 < ‖halfDiffVec p q‖ := norm_pos_iff.mpr (halfDiffVec_ne_zero hpq)
  rw [hqu, twoCentreDisc_def, norm_neg, inner_neg_left, real_inner_self_eq_norm_sq]
  have hval : 3 * ‖halfDiffVec p q‖ ^ 4 + 4 * (-‖halfDiffVec p q‖ ^ 2) ^ 2 -
      2 * ‖halfDiffVec p q‖ ^ 2 * ‖halfDiffVec p q‖ ^ 2 - ‖halfDiffVec p q‖ ^ 4 =
      4 * ‖halfDiffVec p q‖ ^ 4 := by
    ring
  rw [hval]
  positivity

/-- For `n ≥ 2` and `p ≠ q`, the midpoint `c = (p + q)/2` lies in `K_{F_{p,q}}`. -/
theorem midpointVec_mem_hessPosCompl_twoCentreProd (hn : 2 ≤ n) {p q : EuclideanSpace ℝ (Fin n)}
    (hpq : p ≠ q) :
    midpointVec p q ∈ hessPosCompl (twoCentreProd p q) := by
  rw [hessPosCompl_twoCentreProd_eq hn hpq]
  change twoCentreDisc (halfDiffVec p q) (midpointVec p q - midpointVec p q) ≤ 0
  rw [sub_self, twoCentreDisc_def]
  simp [pow_nonneg (norm_nonneg (halfDiffVec p q)) 4]

/-- Boundary identity (`thm:two-centre-hmax`): wherever `D(x - c) = 0`,
`F_{p,q}(x) = 4 ‖x - c‖⁴`. -/
theorem twoCentreProd_eq_four_norm_pow_four_of_twoCentreDisc_eq_zero
    {p q x : EuclideanSpace ℝ (Fin n)}
    (hD : twoCentreDisc (halfDiffVec p q) (x - midpointVec p q) = 0) :
    twoCentreProd p q x = 4 * ‖x - midpointVec p q‖ ^ 4 := by
  rw [twoCentreDisc_def] at hD
  rw [twoCentreProd_normal_form]
  linarith

/-- On `frontier (hessPosCompl (twoCentreProd p q))`, the discriminant `D(x - c)` vanishes. -/
theorem twoCentreDisc_eq_zero_of_mem_frontier_hessPosCompl (hn : 2 ≤ n)
    {p q x : EuclideanSpace ℝ (Fin n)} (hpq : p ≠ q)
    (hx : x ∈ frontier (hessPosCompl (twoCentreProd p q))) :
    twoCentreDisc (halfDiffVec p q) (x - midpointVec p q) = 0 := by
  have hK_closed : IsClosed (hessPosCompl (twoCentreProd p q)) :=
    isClosed_hessPosCompl (contDiff_twoCentreProd p q)
  have hxK : x ∈ hessPosCompl (twoCentreProd p q) := hK_closed.frontier_subset hx
  rw [hessPosCompl_twoCentreProd_eq hn hpq] at hxK
  have hD_le : twoCentreDisc (halfDiffVec p q) (x - midpointVec p q) ≤ 0 := hxK
  have hx_cl : x ∈ closure (hessPosSet (twoCentreProd p q)) := by
    have h := hx.2
    rwa [← mem_compl_iff, ← closure_compl, hessPosCompl_def, compl_compl] at h
  by_contra hne
  have hlt : twoCentreDisc (halfDiffVec p q) (x - midpointVec p q) < 0 := lt_of_le_of_ne hD_le hne
  have hcont : Continuous fun z : EuclideanSpace ℝ (Fin n) ↦
      twoCentreDisc (halfDiffVec p q) (z - midpointVec p q) :=
    (continuous_twoCentreDisc _).comp (continuous_id.sub continuous_const)
  have hopen : IsOpen {z | twoCentreDisc (halfDiffVec p q) (z - midpointVec p q) < 0} :=
    isOpen_lt hcont continuous_const
  obtain ⟨z, hz_lt, hz_hess⟩ := mem_closure_iff_nhds.mp hx_cl _ (hopen.mem_nhds hlt)
  rw [mem_hessPosSet_twoCentreProd_iff hn hpq] at hz_hess
  exact absurd hz_hess (not_lt_of_ge (le_of_lt hz_lt))

/-- Upper bound `F_{p,q}(x) ≤ 4 a⁴` for every `x ∈ K_{F_{p,q}}`. -/
theorem twoCentreProd_le_four_norm_halfDiffVec_pow_four_of_mem_hessPosCompl (hn : 2 ≤ n)
    {p q x : EuclideanSpace ℝ (Fin n)} (hpq : p ≠ q)
    (hx : x ∈ hessPosCompl (twoCentreProd p q)) :
    twoCentreProd p q x ≤ 4 * ‖halfDiffVec p q‖ ^ 4 := by
  have hmem := hessPosCompl_twoCentreProd_subset_closedBall hn hpq hx
  rw [Metric.mem_closedBall, dist_eq_norm] at hmem
  have hsq : ‖x - midpointVec p q‖ ^ 2 ≤ ‖halfDiffVec p q‖ ^ 2 := by
    nlinarith [norm_nonneg (x - midpointVec p q)]
  rw [twoCentreProd_normal_form]
  have hsum : ‖x - midpointVec p q‖ ^ 2 + ‖halfDiffVec p q‖ ^ 2 ≤
      2 * ‖halfDiffVec p q‖ ^ 2 := by
    linarith
  have hpow : (‖x - midpointVec p q‖ ^ 2 + ‖halfDiffVec p q‖ ^ 2) ^ 2 ≤
      (2 * ‖halfDiffVec p q‖ ^ 2) ^ 2 := by
    nlinarith [sq_nonneg ‖x - midpointVec p q‖, sq_nonneg ‖halfDiffVec p q‖]
  have hquad : 0 ≤ 4 * ⟪x - midpointVec p q, halfDiffVec p q⟫_ℝ ^ 2 := by positivity
  linarith

/-- Attainment of `4 a⁴` on `K_{F_{p,q}}` at a point `x = c + y` with `‖y‖ = a` and
`⟪y, u⟫ = 0` when `n ≥ 2`. -/
theorem exists_mem_hessPosCompl_twoCentreProd_eq (hn : 2 ≤ n)
    {p q : EuclideanSpace ℝ (Fin n)} (hpq : p ≠ q) :
    ∃ x ∈ hessPosCompl (twoCentreProd p q),
      ‖x - midpointVec p q‖ = ‖halfDiffVec p q‖ ∧
      ⟪x - midpointVec p q, halfDiffVec p q⟫_ℝ = 0 ∧
      twoCentreDisc (halfDiffVec p q) (x - midpointVec p q) = 0 ∧
      twoCentreProd p q x = 4 * ‖halfDiffVec p q‖ ^ 4 := by
  let u := halfDiffVec p q
  let c := midpointVec p q
  obtain ⟨e, he_norm, he_orth⟩ := exists_unit_orth_of_two_le hn (halfDiffVec_ne_zero hpq)
  let x : EuclideanSpace ℝ (Fin n) := c + ‖u‖ • e
  have hxc : x - c = ‖u‖ • e := by simp [x]
  have hx_norm : ‖x - c‖ = ‖u‖ := by
    rw [hxc, norm_smul, Real.norm_of_nonneg (norm_nonneg u), he_norm, mul_one]
  have hx_orth : ⟪x - c, u⟫_ℝ = 0 := by
    rw [hxc, inner_smul_left, conj_trivial, he_orth, mul_zero]
  have hD : twoCentreDisc u (x - c) = 0 := by
    rw [twoCentreDisc_def, hx_norm, hx_orth]
    ring
  have hxK : x ∈ hessPosCompl (twoCentreProd p q) := by
    rw [hessPosCompl_twoCentreProd_eq hn hpq]
    exact hD.le
  have hval : twoCentreProd p q x = 4 * ‖u‖ ^ 4 := by
    rw [twoCentreProd_eq_four_norm_pow_four_of_twoCentreDisc_eq_zero hD, hx_norm]
  exact ⟨x, hxK, hx_norm, hx_orth, hD, hval⟩

/-- **Exact `h_max` for the two-centre product** (`thm:two-centre-hmax`): for `p ≠ q` and
`n ≥ 2`, `h_max(F_{p,q}) = 4 a⁴`. -/
theorem hMax_twoCentreProd (hn : 2 ≤ n) {p q : EuclideanSpace ℝ (Fin n)} (hpq : p ≠ q) :
    hMax (twoCentreProd p q) = ((4 * ‖halfDiffVec p q‖ ^ 4 : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · refine hMax_le_of_forall_mem fun x hx ↦ ?_
    exact EReal.coe_le_coe_iff.mpr
      (twoCentreProd_le_four_norm_halfDiffVec_pow_four_of_mem_hessPosCompl hn hpq hx)
  · obtain ⟨x, hxK, _, _, _, hval⟩ := exists_mem_hessPosCompl_twoCentreProd_eq hn hpq
    rw [← hval]
    exact le_hMax_of_mem_hessPosCompl hxK

/-- **Exact `h_max` in terms of centre separation** (`thm:two-centre-hmax`): for `p ≠ q` and
`n ≥ 2`, `h_max(F_{p,q}) = ‖p - q‖⁴ / 4`. -/
theorem hMax_twoCentreProd_eq_norm_sub_pow_four_div_four (hn : 2 ≤ n)
    {p q : EuclideanSpace ℝ (Fin n)} (hpq : p ≠ q) :
    hMax (twoCentreProd p q) = ((‖p - q‖ ^ 4 / 4 : ℝ) : EReal) := by
  rw [hMax_twoCentreProd hn hpq, four_norm_halfDiffVec_pow_four_eq]

private lemma hMax_twoCentreProd_self (hn : 1 ≤ n) (p : EuclideanSpace ℝ (Fin n)) :
    hMax (twoCentreProd p p) = (0 : EReal) := by
  have hmid : midpointVec p p = p := by
    rw [midpointVec_def, ← two_smul ℝ p, smul_smul]
    norm_num
  have hdiff : halfDiffVec p p = 0 := by
    rw [halfDiffVec_def, sub_self, smul_zero]
  have hK_sub : hessPosCompl (twoCentreProd p p) ⊆ {p} := by
    intro x hx
    by_contra hxp
    apply hx
    refine ⟨(contDiff_twoCentreProd p p).contDiffAt.isSelfAdjoint_hessianOperator, fun v hv ↦ ?_⟩
    have hop := twoCentreProd_hessianOperator_apply p p x v
    rw [hmid, hdiff, norm_zero, zero_pow two_ne_zero, add_zero, inner_zero_left, mul_zero,
      zero_smul, sub_zero] at hop
    have hinner : ⟪TauCeti.hessianOperator (twoCentreProd p p) x v, v⟫_ℝ =
        4 * ‖x - p‖ ^ 2 * ‖v‖ ^ 2 + 8 * ⟪x - p, v⟫_ℝ ^ 2 := by
      rw [hop, inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial,
        real_inner_self_eq_norm_sq]
      ring
    rw [hinner]
    have hnxp : 0 < ‖x - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxp)
    have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hsq : 0 ≤ 8 * ⟪x - p, v⟫_ℝ ^ 2 := by positivity
    positivity
  have hpK : p ∈ hessPosCompl (twoCentreProd p p) := by
    intro hp
    let v : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
    have hv : v ≠ 0 := by
      intro h0
      have h1 : (1 : ℝ) = 0 := by
        simpa [v] using congrArg (fun w : EuclideanSpace ℝ (Fin n) ↦ w ⟨0, hn⟩) h0
      norm_num at h1
    have hpos := hp.2 v hv
    have hop := twoCentreProd_hessianOperator_apply p p p v
    rw [hmid, hdiff, sub_self, norm_zero, zero_pow two_ne_zero, add_zero, mul_zero, zero_smul,
      inner_zero_left, mul_zero, zero_smul, add_zero, sub_zero] at hop
    rw [hop, inner_zero_left] at hpos
    exact lt_irrefl 0 hpos
  refine le_antisymm ?_ ?_
  · refine hMax_le_of_forall_mem fun x hx ↦ ?_
    have hxp : x = p := hK_sub hx
    rw [hxp, twoCentreProd_left]
    exact le_rfl
  · have hle := le_hMax_of_mem_hessPosCompl hpK
    simpa [twoCentreProd_left] using hle

/-- **Convexity of high two-centre sublevel sets** (`cor:two-centre-high-sublevels-convex`):
for every `λ > 4 a⁴`, `{x | F_{p,q}(x) ≤ λ}` is convex. -/
theorem convex_sublevel_twoCentreProd {p q : EuclideanSpace ℝ (Fin n)} {lam : ℝ}
    (hlam : 4 * ‖halfDiffVec p q‖ ^ 4 < lam) :
    Convex ℝ {x | twoCentreProd p q x ≤ lam} := by
  by_cases hpq : p = q
  · subst hpq
    have hlam_pos : 0 < lam := by
      have h0 : ‖halfDiffVec p p‖ = 0 := by rw [halfDiffVec_def, sub_self, smul_zero, norm_zero]
      simpa [h0] using hlam
    let r : ℝ := Real.sqrt (Real.sqrt lam)
    have heq :
        {x : EuclideanSpace ℝ (Fin n) | twoCentreProd p p x ≤ lam} = Metric.closedBall p r := by
      ext x
      rw [Set.mem_ofPred_eq, twoCentreProd_apply, Metric.mem_closedBall, dist_eq_norm]
      have hmul : ‖x - p‖ ^ 2 * ‖x - p‖ ^ 2 = (‖x - p‖ ^ 2) ^ 2 := by ring
      rw [hmul]
      constructor
      · intro hx
        have h1 : ‖x - p‖ ^ 2 ≤ Real.sqrt lam := Real.le_sqrt_of_sq_le hx
        exact Real.le_sqrt_of_sq_le h1
      · intro hx
        have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
        have h1 : ‖x - p‖ ^ 2 ≤ r ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (x - p)]) hx
        have hr2 : r ^ 2 = Real.sqrt lam := Real.sq_sqrt (Real.sqrt_nonneg lam)
        rw [hr2] at h1
        have h2 : (‖x - p‖ ^ 2) ^ 2 ≤ (Real.sqrt lam) ^ 2 :=
          sq_le_sq' (by linarith [sq_nonneg ‖x - p‖, Real.sqrt_nonneg lam]) h1
        rwa [Real.sq_sqrt hlam_pos.le] at h2
    rw [heq]
    exact convex_closedBall p r
  · by_cases hn : 2 ≤ n
    · refine convex_sublevel_of_superlevel_subset_hessPosSet (contDiff_twoCentreProd p q) ?_
      intro x hx
      refine mem_hessPosSet_of_hMax_lt ?_ hx
      rw [hMax_twoCentreProd hn hpq]
      exact EReal.coe_lt_coe_iff.mpr hlam
    · rcases Nat.lt_or_eq_of_le (by omega : n ≤ 1) with hn0 | rfl
      · obtain rfl : n = 0 := Nat.lt_one_iff.mp hn0
        exact Set.Subsingleton.convex Set.subsingleton_of_subsingleton
      · let c := midpointVec p q
        let u := halfDiffVec p q
        let a := ‖u‖
        have hlam_pos : 0 < lam := lt_of_le_of_lt (by positivity) hlam
        have ha2_lt : a ^ 2 < Real.sqrt lam := by
          refine Real.lt_sqrt_of_sq_lt ?_
          nlinarith [sq_nonneg (a ^ 2)]
        let r : ℝ := Real.sqrt (a ^ 2 + Real.sqrt lam)
        have heq : {x : EuclideanSpace ℝ (Fin 1) | twoCentreProd p q x ≤ lam} =
            Metric.closedBall c r := by
          ext x
          have hform : twoCentreProd p q x = (‖x - c‖ ^ 2 - a ^ 2) ^ 2 := by
            have hnx : ‖x - c‖ ^ 2 = ((x - c) 0) ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
            have hnu : a ^ 2 = (u 0) ^ 2 := by
              dsimp [a]
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
            have hinner : ⟪x - c, u⟫_ℝ = (x - c) 0 * u 0 := by
              rw [PiLp.inner_apply, Fin.sum_univ_one]
              simp only [RCLike.inner_apply, conj_trivial]
              ring
            rw [twoCentreProd_normal_form]
            change (‖x - c‖ ^ 2 + a ^ 2) ^ 2 - 4 * ⟪x - c, u⟫_ℝ ^ 2 = (‖x - c‖ ^ 2 - a ^ 2) ^ 2
            rw [hinner, show ((x - c) 0 * u 0) ^ 2 = ‖x - c‖ ^ 2 * a ^ 2 by
              rw [hnx, hnu]; ring]
            ring
          rw [Set.mem_ofPred_eq, hform, Metric.mem_closedBall, dist_eq_norm]
          constructor
          · intro hx
            have hsq : ‖x - c‖ ^ 2 - a ^ 2 ≤ Real.sqrt lam := Real.le_sqrt_of_sq_le hx
            exact Real.le_sqrt_of_sq_le (by linarith)
          · intro hx
            have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
            have hsq : ‖x - c‖ ^ 2 ≤ r ^ 2 := sq_le_sq' (by linarith [norm_nonneg (x - c)]) hx
            have hr2 : r ^ 2 = a ^ 2 + Real.sqrt lam :=
              Real.sq_sqrt (add_nonneg (sq_nonneg a) (Real.sqrt_nonneg lam))
            rw [hr2] at hsq
            have habs : |‖x - c‖ ^ 2 - a ^ 2| ≤ Real.sqrt lam := by
              rw [abs_le]
              exact ⟨by linarith [sq_nonneg ‖x - c‖, ha2_lt], by linarith⟩
            have h2 : (‖x - c‖ ^ 2 - a ^ 2) ^ 2 ≤ (Real.sqrt lam) ^ 2 := by
              rw [← sq_abs (‖x - c‖ ^ 2 - a ^ 2)]
              exact sq_le_sq' (by linarith [abs_nonneg (‖x - c‖ ^ 2 - a ^ 2), Real.sqrt_nonneg lam])
                habs
            rwa [Real.sq_sqrt hlam_pos.le] at h2
        rw [heq]
        exact convex_closedBall c r

/-- **Sharpness below the threshold** (`thm:two-centre-sharpness`): for `n ≥ 2` and every
`0 ≤ λ < 4 a⁴`, the sublevel set `{x | F_{p,q}(x) ≤ λ}` is not convex. -/
theorem not_convex_sublevel_twoCentreProd (hn : 2 ≤ n) {p q : EuclideanSpace ℝ (Fin n)}
    {lam : ℝ} (h0 : 0 ≤ lam) (hlam : lam < 4 * ‖halfDiffVec p q‖ ^ 4) :
    ¬ Convex ℝ {x | twoCentreProd p q x ≤ lam} := by
  intro hconv
  let c := midpointVec p q
  let u := halfDiffVec p q
  let a := ‖u‖
  have ha_pos : 0 < a := by
    by_contra hle
    push Not at hle
    have ha0 : a = 0 := le_antisymm hle (norm_nonneg u)
    rw [show ‖halfDiffVec p q‖ = a from rfl, ha0] at hlam
    norm_num at hlam
    linarith
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp ha_pos.ne'
  obtain ⟨w₀, hw₀_norm, hw₀_orth⟩ := exists_unit_orth_of_two_le hn hu_ne
  let ρ : ℝ := Real.sqrt (lam / (4 * a ^ 2))
  have hρ_nn : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ2 : ρ ^ 2 = lam / (4 * a ^ 2) :=
    Real.sq_sqrt (div_nonneg h0 (by positivity))
  have hρ2_lt : ρ ^ 2 < a ^ 2 := by
    rw [hρ2, div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * a ^ 2)]
    nlinarith
  let s : ℝ := Real.sqrt (a ^ 2 - ρ ^ 2)
  have hs2 : s ^ 2 = a ^ 2 - ρ ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hρ2_lt.le)
  let e : EuclideanSpace ℝ (Fin n) := a⁻¹ • u
  have he_norm : ‖e‖ = 1 := by
    dsimp [e]
    rw [norm_smul, norm_inv, Real.norm_of_nonneg ha_pos.le, inv_mul_cancel₀ ha_pos.ne']
  have he_sq : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he_norm, one_pow]
  have hew₀ : ⟪e, w₀⟫_ℝ = 0 := by
    dsimp [e]
    rw [inner_smul_left, conj_trivial, real_inner_comm, hw₀_orth, mul_zero]
  let w : EuclideanSpace ℝ (Fin n) := ρ • w₀
  have hw_norm : ‖w‖ ^ 2 = ρ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hρ_nn, hw₀_norm, mul_one]
  have hwu : ⟪w, u⟫_ℝ = 0 := by
    dsimp [w]
    rw [inner_smul_left, conj_trivial, hw₀_orth, mul_zero]
  have hew : ⟪e, w⟫_ℝ = 0 := by
    dsimp [w]
    rw [inner_smul_right, hew₀, mul_zero]
  let yPos : EuclideanSpace ℝ (Fin n) := s • e + w
  let yNeg : EuclideanSpace ℝ (Fin n) := (-s) • e + w
  let xPos : EuclideanSpace ℝ (Fin n) := c + yPos
  let xNeg : EuclideanSpace ℝ (Fin n) := c + yNeg
  have hyPos_sq : ‖yPos‖ ^ 2 = a ^ 2 := by
    dsimp [yPos]
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, he_norm, mul_one, sq_abs, hw_norm,
      inner_smul_left, conj_trivial, hew, mul_zero, mul_zero, add_zero, hs2]
    ring
  have hyNeg_sq : ‖yNeg‖ ^ 2 = a ^ 2 := by
    dsimp [yNeg]
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, he_norm, mul_one, sq_abs, hw_norm,
      inner_smul_left, conj_trivial, hew, mul_zero, mul_zero, add_zero, neg_sq, hs2]
    ring
  have heu : ⟪e, u⟫_ℝ = a := by
    dsimp [e]
    rw [inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
    change a⁻¹ * a ^ 2 = a
    field_simp [ha_pos.ne']
  have hyPos_u : ⟪yPos, u⟫_ℝ = a * s := by
    dsimp [yPos]
    rw [inner_add_left, inner_smul_left, conj_trivial, heu, hwu, add_zero]
    ring
  have hyNeg_u : ⟪yNeg, u⟫_ℝ = -(a * s) := by
    dsimp [yNeg]
    rw [inner_add_left, inner_smul_left, conj_trivial, heu, hwu, add_zero]
    ring
  have hxPos_val : twoCentreProd p q xPos = lam := by
    rw [twoCentreProd_normal_form]
    have hxc : xPos - c = yPos := by simp [xPos]
    change (‖xPos - c‖ ^ 2 + a ^ 2) ^ 2 - 4 * ⟪xPos - c, u⟫_ℝ ^ 2 = lam
    rw [hxc, hyPos_sq, hyPos_u]
    have h4a2 : 4 * a ^ 2 * ρ ^ 2 = lam := by
      rw [hρ2]
      field_simp [ha_pos.ne']
    calc (a ^ 2 + a ^ 2) ^ 2 - 4 * (a * s) ^ 2
        = 4 * a ^ 4 - 4 * a ^ 2 * s ^ 2 := by ring
      _ = 4 * a ^ 4 - 4 * a ^ 2 * (a ^ 2 - ρ ^ 2) := by rw [hs2]
      _ = 4 * a ^ 2 * ρ ^ 2 := by ring
      _ = lam := h4a2
  have hxNeg_val : twoCentreProd p q xNeg = lam := by
    rw [twoCentreProd_normal_form]
    have hxc : xNeg - c = yNeg := by simp [xNeg]
    change (‖xNeg - c‖ ^ 2 + a ^ 2) ^ 2 - 4 * ⟪xNeg - c, u⟫_ℝ ^ 2 = lam
    rw [hxc, hyNeg_sq, hyNeg_u]
    have h4a2 : 4 * a ^ 2 * ρ ^ 2 = lam := by
      rw [hρ2]
      field_simp [ha_pos.ne']
    calc (a ^ 2 + a ^ 2) ^ 2 - 4 * (-(a * s)) ^ 2
        = 4 * a ^ 4 - 4 * a ^ 2 * s ^ 2 := by ring
      _ = 4 * a ^ 4 - 4 * a ^ 2 * (a ^ 2 - ρ ^ 2) := by rw [hs2]
      _ = 4 * a ^ 2 * ρ ^ 2 := by ring
      _ = lam := h4a2
  have hmid : (1 / 2 : ℝ) • xPos + (1 / 2 : ℝ) • xNeg = c + w := by
    dsimp [xPos, xNeg, yPos, yNeg]
    module
  have hmid_val : twoCentreProd p q (c + w) = (a ^ 2 + ρ ^ 2) ^ 2 := by
    rw [twoCentreProd_normal_form]
    have hxc : c + w - c = w := by abel
    change (‖c + w - c‖ ^ 2 + a ^ 2) ^ 2 - 4 * ⟪c + w - c, u⟫_ℝ ^ 2 = (a ^ 2 + ρ ^ 2) ^ 2
    rw [hxc, hw_norm, hwu]
    ring
  have hmid_gt : lam < twoCentreProd p q ((1 / 2 : ℝ) • xPos + (1 / 2 : ℝ) • xNeg) := by
    rw [hmid, hmid_val]
    have hdiff_eq : (a ^ 2 + ρ ^ 2) ^ 2 - lam = (4 * a ^ 4 - lam) ^ 2 / (16 * a ^ 4) := by
      rw [hρ2]
      field_simp [ha_pos.ne']
      ring
    have hgap_ne : 4 * a ^ 4 - lam ≠ 0 := by linarith
    have hdiff_pos : 0 < (4 * a ^ 4 - lam) ^ 2 / (16 * a ^ 4) :=
      div_pos (sq_pos_of_ne_zero hgap_ne) (by positivity)
    linarith
  have hxPos_mem : xPos ∈ {x | twoCentreProd p q x ≤ lam} := hxPos_val.le
  have hxNeg_mem : xNeg ∈ {x | twoCentreProd p q x ≤ lam} := hxNeg_val.le
  have hmid_mem : (1 / 2 : ℝ) • xPos + (1 / 2 : ℝ) • xNeg ∈ {x | twoCentreProd p q x ≤ lam} :=
    hconv hxPos_mem hxNeg_mem (by norm_num) (by norm_num) (by norm_num)
  exact not_le_of_gt hmid_gt hmid_mem

/-- The global infimum of `twoCentreProd p q` is `0`. -/
theorem infVal_twoCentreProd (p q : EuclideanSpace ℝ (Fin n)) :
    infVal (twoCentreProd p q) = (0 : EReal) := by
  refine le_antisymm ?_ ?_
  · have h0 : twoCentreProd p q p = 0 := twoCentreProd_left p q
    simpa [h0] using infVal_le_coe (twoCentreProd p q) p
  · rw [infVal_def]
    refine le_sInf fun _ ⟨x, hx⟩ ↦ ?_
    rw [← hx]
    exact EReal.coe_nonneg.mpr (twoCentreProd_nonneg p q x)

/-- **Exact truncation levels for the two-centre product** (`cor:two-centre-truncation-levels`):
for `n ≥ 2`, `sql(F_{p,q}) = scl(F_{p,q}) = h_max(F_{p,q}) = ‖p - q‖⁴ / 4`. -/
theorem truncation_levels_twoCentreProd (hn : 2 ≤ n) (p q : EuclideanSpace ℝ (Fin n)) :
    smallestQuasiconvexLevel (twoCentreProd p q) = ((‖p - q‖ ^ 4 / 4 : ℝ) : EReal) ∧
      smallestConvexLevel (twoCentreProd p q) = ((‖p - q‖ ^ 4 / 4 : ℝ) : EReal) ∧
      hMax (twoCentreProd p q) = ((‖p - q‖ ^ 4 / 4 : ℝ) : EReal) := by
  let h : ℝ := 4 * ‖halfDiffVec p q‖ ^ 4
  have hh_eq : h = ‖p - q‖ ^ 4 / 4 := four_norm_halfDiffVec_pow_four_eq p q
  have hh_nn : 0 ≤ h := by dsimp [h]; positivity
  have hhMax : hMax (twoCentreProd p q) = (h : EReal) := by
    by_cases hpq : p = q
    · subst hpq
      have hh0 : h = 0 := by simp [h, halfDiffVec_def]
      rw [hh0, hMax_twoCentreProd_self (by omega) p]
      rfl
    · exact hMax_twoCentreProd hn hpq
  have hsql_le : smallestQuasiconvexLevel (twoCentreProd p q) ≤ (h : EReal) := by
    refine smallestQuasiconvexLevel_le_of_forall_gt fun t ht ↦ ⟨?_, ?_⟩
    · rw [infVal_twoCentreProd]
      exact EReal.coe_nonneg.mpr (hh_nn.trans ht.le)
    · rw [quasiconvexOn_truncFn_iff_convex_le]
      intro r hr
      exact convex_sublevel_twoCentreProd (lt_of_lt_of_le ht hr)
  have hle_sql : (h : EReal) ≤ smallestQuasiconvexLevel (twoCentreProd p q) := by
    rw [smallestQuasiconvexLevel_def]
    refine le_sInf fun τ ⟨t, ht_eq, hinf, hq⟩ ↦ ?_
    rw [ht_eq]
    rw [ht_eq, infVal_twoCentreProd, EReal.coe_nonneg] at hinf
    refine EReal.coe_le_coe_iff.mpr ?_
    by_contra hlt
    push Not at hlt
    have hconv_t : Convex ℝ {x | twoCentreProd p q x ≤ t} :=
      (quasiconvexOn_truncFn_iff_convex_le t (twoCentreProd p q)).mp hq t le_rfl
    exact not_convex_sublevel_twoCentreProd hn hinf hlt hconv_t
  have hscl_le : smallestConvexLevel (twoCentreProd p q) ≤ (h : EReal) := by
    have h1 := smallestConvexLevel_le_max_infVal_hMax (contDiff_twoCentreProd (m := 2) p q)
    rw [infVal_twoCentreProd, hhMax] at h1
    have h0h : (0 : EReal) ≤ (h : EReal) := EReal.coe_nonneg.mpr hh_nn
    rwa [max_eq_right h0h] at h1
  have hsql_eq : smallestQuasiconvexLevel (twoCentreProd p q) = (h : EReal) :=
    le_antisymm hsql_le hle_sql
  have hscl_eq : smallestConvexLevel (twoCentreProd p q) = (h : EReal) :=
    le_antisymm hscl_le (hsql_eq ▸ smallestQuasiconvexLevel_le_smallestConvexLevel _)
  rw [hh_eq] at hsql_eq hscl_eq hhMax
  exact ⟨hsql_eq, hscl_eq, hhMax⟩

end TwoCentreThreshold

section CassiniComparison

/-- Classical planar Cassini polynomial `f_a(x, y) = (x² + y²)² - 2 a² (x² - y²)`. -/
def cassiniPoly (a x y : ℝ) : ℝ :=
  (x ^ 2 + y ^ 2) ^ 2 - 2 * a ^ 2 * (x ^ 2 - y ^ 2)

/-- Definitional unfolding of `cassiniPoly`. -/
theorem cassiniPoly_def (a x y : ℝ) :
    cassiniPoly a x y = (x ^ 2 + y ^ 2) ^ 2 - 2 * a ^ 2 * (x ^ 2 - y ^ 2) := by
  rw [cassiniPoly]

/-- Evaluation of `cassiniPoly`. -/
@[simp]
theorem cassiniPoly_apply (a x y : ℝ) :
    cassiniPoly a x y = (x ^ 2 + y ^ 2) ^ 2 - 2 * a ^ 2 * (x ^ 2 - y ^ 2) := by
  rw [cassiniPoly]

/-- **Cassini shift identity** (Section 6): for `p = (-a, 0)` and `q = (a, 0)` in `ℝ²`,
`F_{p,q}(x, y) = f_a(x, y) + a⁴`. -/
theorem twoCentreProd_planar_eq_cassiniPoly_add (a x y : ℝ) :
    twoCentreProd (WithLp.toLp 2 ![-a, 0]) (WithLp.toLp 2 ![a, 0]) (WithLp.toLp 2 ![x, y]) =
      cassiniPoly a x y + a ^ 4 := by
  have hnorm1 : ‖WithLp.toLp 2 ![x, y] - WithLp.toLp 2 ![-a, 0]‖ ^ 2 =
      (x + a) ^ 2 + y ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hnorm2 : ‖WithLp.toLp 2 ![x, y] - WithLp.toLp 2 ![a, 0]‖ ^ 2 =
      (x - a) ^ 2 + y ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  rw [twoCentreProd_apply, hnorm1, hnorm2, cassiniPoly_apply]
  ring

/-- The symmetric planar product takes value `a⁴` at the midpoint `(0, 0)`. -/
theorem twoCentreProd_planar_origin (a : ℝ) :
    twoCentreProd (WithLp.toLp 2 ![-a, 0]) (WithLp.toLp 2 ![a, 0]) 0 = a ^ 4 := by
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) = WithLp.toLp 2 ![0, 0] := by
    ext i
    fin_cases i <;> simp
  rw [h0, twoCentreProd_planar_eq_cassiniPoly_add, cassiniPoly_apply]
  ring

/-- For `p = (-a, 0)` and `q = (a, 0)` in `ℝ²`, `h_max(F_{p,q}) = 4 a⁴`. -/
theorem hMax_twoCentreProd_planar (a : ℝ) :
    hMax (twoCentreProd (WithLp.toLp 2 ![-a, 0]) (WithLp.toLp 2 ![a, 0])) =
      ((4 * a ^ 4 : ℝ) : EReal) := by
  have hnorm : ‖WithLp.toLp 2 ![-a, 0] - WithLp.toLp 2 ![a, 0]‖ ^ 4 / 4 = 4 * a ^ 4 := by
    have hsq : ‖WithLp.toLp 2 ![-a, 0] - WithLp.toLp 2 ![a, 0]‖ ^ 2 = 4 * a ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    calc ‖WithLp.toLp 2 ![-a, 0] - WithLp.toLp 2 ![a, 0]‖ ^ 4 / 4
        = (‖WithLp.toLp 2 ![-a, 0] - WithLp.toLp 2 ![a, 0]‖ ^ 2) ^ 2 / 4 := by ring
      _ = (4 * a ^ 2) ^ 2 / 4 := by rw [hsq]
      _ = 4 * a ^ 4 := by ring
  simpa [hnorm] using
    (truncation_levels_twoCentreProd (by norm_num : 2 ≤ 2)
      (WithLp.toLp 2 ![-a, 0]) (WithLp.toLp 2 ![a, 0])).2.2

end CassiniComparison

end Papers.arxiv_2606_00316

end
