module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haibin Ye, Hao Ge, Gong Cheng, "A Note on
   the Point-Clothoid Distance Algorithm", arXiv:2609.10179, https://arxiv.org/abs/2609.10179.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_10179.EvoluteIntegrals
public import Papers.arxiv_2609_10179.GraphTangencyBounds

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Four Evolute Segments, Endpoint Affine Frames, Convexity, and Segmentwise Tangency Bounds

Formalizes the four-segment division `Γ₁..Γ₄` of the normalized clothoid evolute over `[0, s_{2π}]`,
the backward and forward endpoint affine frames (plus the limiting origin frame when `k₀ = 0`),
strict convexity and tangency-graph regularity of each evolute segment (`lem:convexity`), the exact
cardinality bijection between segment tangency parameters and graph tangent lines, and the
segmentwise tangency upper bounds `segBound` (`tab:tangents`).

## Main declarations

- **Evolute segment partition**: `segInterval`, `iUnion_segInterval`, `segInterval_inter_succ`,
  `segInterval_inter_eq_empty`, `evoluteSegment`.
- **Endpoint affine frames & coordinates**: `bwdFrame`, `bwdFrame_zero`, `bwdFrame_one`,
  `bwdFrame_two`, `bwdFrame_three`, `bwdMaxX`, `bwdMaxX_pos`, `bwdMaxY`, `bwdMaxY_pos`,
  `fwdFrame`, `fwdFrame_eq_bwdFrame`, `limFwdFrame`.
- **Segment graph functions & strict convexity**: `bwdGraphFn`, `bwdGraphFn_evolute`,
  `bwdGraphFn_eval_evolute`, `isTangencyGraph_bwdGraphFn`, `strictConvexOn_bwdGraphFn`,
  `tendsto_bwdGraphFn_right`, `fwdGraphFn`, `hasDerivAt_fwdFrame_one_evolute`,
  `deriv_fwdGraphFn_one_evolute`, `deriv_deriv_fwdGraphFn_one_evolute`,
  `isTangencyGraph_fwdGraphFn`, `strictConvexOn_fwdGraphFn`, `limFwdGraphFn`,
  `isTangencyGraph_limFwdGraphFn`, `strictConvexOn_limFwdGraphFn`.
- **Segment tangency bijection & bounds**: `segTangentParams`, `segTangentParams_finite`,
  `segTangentParams_ncard_eq`, `tangentLines_ncard_le_one_of_x_gt_and_y_pos`, `segBound`,
  `segBound_le_two`, `segTangentParams_ncard_le_segBound`.

## Source correspondence

Corresponds to `main.tex` (arXiv:2609.10179), Section 3.1:
- Segment partition and endpoint frames (`L202-L220`): `segInterval`, `evoluteSegment`, `bwdFrame`,
  `fwdFrame`, `limFwdFrame` (`L427-L436`).
- Strict convexity of segment graphs: `isTangencyGraph_bwdGraphFn`,
  `strictConvexOn_bwdGraphFn`, `isTangencyGraph_fwdGraphFn`, `isTangencyGraph_limFwdGraphFn`.
- Segmentwise tangency bounds (`\label{tab:tangents}`, `L317-L343`, `L376-L385`):
  `segTangentParams`, `segTangentParams_ncard_eq`, `segBound`, `segTangentParams_ncard_le_segBound`.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace Real

namespace Papers.arxiv_2609_10179

/-! ### 1. Four Evolute Segments -/

/-- Closed arc-length parameter interval `[s_{iπ/2}, s_{(i+1)π/2}]` of segment `i`. -/
noncomputable def segInterval (k₀ k : ℝ) (i : Fin 4) : Set ℝ :=
  Set.Icc (divParam k₀ k i.castSucc) (divParam k₀ k i.succ)

/-- Definitional unfolding of `segInterval`. -/
theorem segInterval_def (k₀ k : ℝ) (i : Fin 4) :
    segInterval k₀ k i = Set.Icc (divParam k₀ k i.castSucc) (divParam k₀ k i.succ) := by rfl

@[simp]
theorem mem_segInterval_iff {k₀ k s : ℝ} {i : Fin 4} :
    s ∈ segInterval k₀ k i ↔ divParam k₀ k i.castSucc ≤ s ∧ s ≤ divParam k₀ k i.succ := by rfl

/-- The four segment parameter intervals cover `[0, sTwoPi k₀ k]` when `0 ≤ k₀` and `0 < k`. -/
theorem iUnion_segInterval {k₀ k : ℝ} (hk₀ : 0 ≤ k₀) (hk : 0 < k) :
    (⋃ i : Fin 4, segInterval k₀ k i) = Set.Icc 0 (sTwoPi k₀ k) := by
  have hm := (strictMono_divParam (k₀ := k₀) hk).monotone
  ext s; simp only [Set.mem_iUnion, mem_segInterval_iff, Set.mem_Icc]
  refine ⟨fun ⟨i, hlo, hhi⟩ ↦ ⟨divParam_zero (k := k) hk₀ ▸ (hm (Fin.zero_le _)).trans hlo,
    divParam_four k₀ k ▸ hhi.trans (hm (Fin.le_last _))⟩, fun ⟨hs0, hs4⟩ ↦ ?_⟩
  rw [← divParam_zero (k := k) hk₀] at hs0; rw [← divParam_four k₀ k] at hs4
  by_cases h1 : s ≤ divParam k₀ k 1
  · exact ⟨0, hs0, h1⟩
  · by_cases h2 : s ≤ divParam k₀ k 2
    · exact ⟨1, le_of_not_ge h1, h2⟩
    · by_cases h3 : s ≤ divParam k₀ k 3
      · exact ⟨2, le_of_not_ge h2, h3⟩
      · exact ⟨3, le_of_not_ge h3, hs4⟩

/-- Adjacent segment intervals intersect purely at their shared internal division parameter. -/
theorem segInterval_inter_succ {k₀ k : ℝ} (hk : 0 < k) (j : Fin 3) :
    segInterval k₀ k ⟨j.1, by omega⟩ ∩ segInterval k₀ k ⟨j.1 + 1, by omega⟩ =
      {divParam k₀ k ⟨j.1 + 1, by omega⟩} := by
  have hsm := strictMono_divParam (k₀ := k₀) hk
  have h01 : divParam k₀ k ⟨j.1, by omega⟩ < divParam k₀ k ⟨j.1 + 1, by omega⟩ :=
    hsm (Fin.mk_lt_mk.mpr (by omega))
  have h12 : divParam k₀ k ⟨j.1 + 1, by omega⟩ < divParam k₀ k ⟨j.1 + 2, by omega⟩ :=
    hsm (Fin.mk_lt_mk.mpr (by omega))
  ext s; simp only [Set.mem_inter_iff, mem_segInterval_iff, Set.mem_singleton_iff, Fin.castSucc_mk,
    Fin.succ_mk]
  exact ⟨fun ⟨⟨_, h1⟩, ⟨h2, _⟩⟩ ↦ le_antisymm h1 h2,
    fun h ↦ ⟨⟨h ▸ h01.le, h ▸ le_rfl⟩, ⟨h ▸ le_rfl, h ▸ h12.le⟩⟩⟩

/-- Non-adjacent segment intervals are disjoint when `0 < k`. -/
theorem segInterval_inter_eq_empty {k₀ k : ℝ} (hk : 0 < k) {i j : Fin 4} (hij : i.1 + 1 < j.1) :
    segInterval k₀ k i ∩ segInterval k₀ k j = ∅ := by
  have hlt : divParam k₀ k i.succ < divParam k₀ k j.castSucc :=
    strictMono_divParam hk (Fin.lt_def.mpr hij)
  rw [Set.eq_empty_iff_forall_notMem]; rintro s ⟨⟨_, hi⟩, ⟨hj, _⟩⟩; linarith

/-- Geometric evolute segment `Γ_i` in `ℝ²` (using `(0, s_{π/2}]` when `i = 0` and `k₀ = 0`). -/
noncomputable def evoluteSegment (k₀ k : ℝ) (i : Fin 4) : Set (EuclideanSpace ℝ (Fin 2)) :=
  if i = 0 ∧ k₀ = 0 then evolute 0 0 0 k '' Set.Ioc 0 (divParam 0 k 1)
  else evolute 0 0 k₀ k '' segInterval k₀ k i

/-- Definitional unfolding of `evoluteSegment`. -/
theorem evoluteSegment_def (k₀ k : ℝ) (i : Fin 4) :
    evoluteSegment k₀ k i =
      if i = 0 ∧ k₀ = 0 then evolute 0 0 0 k '' Set.Ioc 0 (divParam 0 k 1)
      else evolute 0 0 k₀ k '' segInterval k₀ k i := by rfl

/-! ### 2. Parametric Tangency-Graph Engine -/

private lemma continuous_eval (j : Fin 2) : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p j) :=
  (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous

private lemma hasDerivAt_eval {g : ℝ → EuclideanSpace ℝ (Fin 2)} {g' : EuclideanSpace ℝ (Fin 2)}
    {s : ℝ} (j : Fin 2) (hg : HasDerivAt g g' s) : HasDerivAt (fun t ↦ g t j) (g' j) s :=
  (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) j :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s hg

private lemma continuous_frame (c u v : EuclideanSpace ℝ (Fin 2)) :
    Continuous (fun p ↦ vec2 ⟪p - c, u⟫_ℝ ⟪p - c, v⟫_ℝ) := by
  have heq : (fun p ↦ vec2 ⟪p - c, u⟫_ℝ ⟪p - c, v⟫_ℝ) =
      fun p ↦ ⟪p - c, u⟫_ℝ • vec2 1 0 + ⟪p - c, v⟫_ℝ • vec2 0 1 := by funext p; simp
  have hsub : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p - c) :=
    continuous_id'.sub continuous_const
  rw [heq]
  exact ((hsub.inner (𝕜 := ℝ) continuous_const).smul continuous_const).add
    ((hsub.inner (𝕜 := ℝ) continuous_const).smul continuous_const)

private noncomputable def paramInv (uL uR : ℝ) (X : ℝ → ℝ) (x : ℝ) : ℝ := by
  classical exact if h : ∃ u ∈ Set.Ioo uL uR, X u = x then Classical.choose h else 0

private noncomputable def leftLimFilter (b : WithBot ℝ) : Filter ℝ :=
  WithBot.recBotCoe atBot (fun b₀ : ℝ ↦ 𝓝 b₀) b

private lemma tan_tendsto_pi_div_two : Tendsto Real.tan (𝓝[<] (Real.pi / 2)) atTop := by
  have hsin : Tendsto Real.sin (𝓝[<] (Real.pi / 2)) (𝓝 1) := by
    simpa [Real.sin_pi_div_two] using
      (Real.continuous_sin.tendsto (Real.pi / 2)).mono_left nhdsWithin_le_nhds
  have hcos_gt : Tendsto Real.cos (𝓝[<] (Real.pi / 2)) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa [Real.cos_pi_div_two] using
      (Real.continuous_cos.tendsto (Real.pi / 2)).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [Ioo_mem_nhdsLT Real.pi_div_two_pos] with t ht
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, ht.1], ht.2⟩
  refine (Tendsto.pos_mul_atTop one_pos hsin
    (tendsto_inv_nhdsGT_zero.comp hcos_gt)).congr fun t ↦ ?_
  dsimp only [Function.comp_apply]; rw [← div_eq_mul_inv, ← Real.tan_eq_sin_div_cos]

private lemma param_mem_openInterval {uL uR : ℝ} {b : WithBot ℝ} {a : ℝ} {X : ℝ → ℝ}
    (hmono : StrictMonoOn X (Set.Ioo uL uR)) (hleft : Tendsto X (𝓝[>] uL) (leftLimFilter b))
    (hright : Tendsto X (𝓝[<] uR) (𝓝 a)) {u : ℝ} (hu : u ∈ Set.Ioo uL uR) :
    X u ∈ openInterval b a := by
  have hu2 : (u + uR) / 2 ∈ Set.Ioo uL uR := ⟨by linarith [hu.1, hu.2], by linarith [hu.2]⟩
  have hXu_lt : X u < a := by
    refine (hmono hu hu2 (by linarith [hu.2])).trans_le
      (le_of_tendsto_of_tendsto tendsto_const_nhds hright ?_)
    filter_upwards [Ioo_mem_nhdsLT (show (u + uR) / 2 < uR by linarith [hu.2])] with v hv
    exact (hmono hu2 ⟨by linarith [hu.1, hu.2, hv.1], hv.2⟩ hv.1).le
  rw [mem_openInterval_iff]; refine ⟨?_, hXu_lt⟩
  cases b with
  | bot => exact WithBot.bot_lt_coe (X u)
  | coe b₀ =>
    rw [WithBot.coe_lt_coe]; rw [leftLimFilter, WithBot.recBotCoe_coe] at hleft
    have hu1 : (uL + u) / 2 ∈ Set.Ioo uL uR := ⟨by linarith [hu.1], by linarith [hu.1, hu.2]⟩
    refine (le_of_tendsto hleft ?_).trans_lt (hmono hu1 hu (by linarith [hu.1]))
    filter_upwards [Ioo_mem_nhdsGT (show uL < (uL + u) / 2 by linarith [hu.1])] with v hv
    exact (hmono ⟨hv.1, by linarith [hu.1, hu.2, hv.2]⟩ hu1 hv.2).le

private lemma param_surj {uL uR : ℝ} {b : WithBot ℝ} {a : ℝ} {X : ℝ → ℝ}
    (huL : uL < uR) (hcont : ContinuousOn X (Set.Ioo uL uR))
    (hleft : Tendsto X (𝓝[>] uL) (leftLimFilter b)) (hright : Tendsto X (𝓝[<] uR) (𝓝 a))
    {x : ℝ} (hx : x ∈ openInterval b a) : ∃ u ∈ Set.Ioo uL uR, X u = x := by
  rw [mem_openInterval_iff] at hx
  obtain ⟨u₂, hu₂, hxu₂⟩ :=
    (Filter.Eventually.and (Ioo_mem_nhdsLT huL) (hright.eventually (Ioi_mem_nhds hx.2))).exists
  have hev_l_lt : ∀ᶠ v in 𝓝[>] uL, X v < x := by
    cases b with
    | bot =>
      rw [leftLimFilter, WithBot.recBotCoe_bot] at hleft
      exact hleft.eventually (eventually_lt_atBot x)
    | coe b₀ =>
      rw [leftLimFilter, WithBot.recBotCoe_coe] at hleft
      exact hleft.eventually (Iio_mem_nhds (WithBot.coe_lt_coe.mp hx.1))
  obtain ⟨u₁, hu₁, hxu₁⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT hu₂.1) hev_l_lt).exists
  have hsub : Set.Icc u₁ u₂ ⊆ Set.Ioo uL uR := fun t ht ↦
    ⟨hu₁.1.trans_le ht.1, ht.2.trans_lt hu₂.2⟩
  obtain ⟨u, hu_Icc, hXu⟩ := intermediate_value_Icc hu₁.2.le (hcont.mono hsub) ⟨hxu₁.le, hxu₂.le⟩
  exact ⟨u, hsub hu_Icc, hXu⟩

private lemma paramInv_spec {uL uR : ℝ} {b : WithBot ℝ} {a : ℝ} {X : ℝ → ℝ}
    (huL : uL < uR) (hcont : ContinuousOn X (Set.Ioo uL uR))
    (hleft : Tendsto X (𝓝[>] uL) (leftLimFilter b)) (hright : Tendsto X (𝓝[<] uR) (𝓝 a))
    {x : ℝ} (hx : x ∈ openInterval b a) :
    paramInv uL uR X x ∈ Set.Ioo uL uR ∧ X (paramInv uL uR X x) = x := by
  classical
  have hex := param_surj huL hcont hleft hright hx
  dsimp only [paramInv]; split_ifs; exact Classical.choose_spec hex

private lemma paramInv_apply_eq {uL uR : ℝ} {b : WithBot ℝ} {a : ℝ} {X : ℝ → ℝ}
    (huL : uL < uR) (hcont : ContinuousOn X (Set.Ioo uL uR))
    (hmono : StrictMonoOn X (Set.Ioo uL uR)) (hleft : Tendsto X (𝓝[>] uL) (leftLimFilter b))
    (hright : Tendsto X (𝓝[<] uR) (𝓝 a)) {u : ℝ} (hu : u ∈ Set.Ioo uL uR) :
    paramInv uL uR X (X u) = u := by
  obtain ⟨hu', hXu'⟩ := paramInv_spec huL hcont hleft hright
    (param_mem_openInterval hmono hleft hright hu)
  exact hmono.injOn hu' hu hXu'

private lemma strictMonoOn_paramInv {uL uR : ℝ} {b : WithBot ℝ} {a : ℝ} {X : ℝ → ℝ}
    (huL : uL < uR) (hcont : ContinuousOn X (Set.Ioo uL uR))
    (hmono : StrictMonoOn X (Set.Ioo uL uR)) (hleft : Tendsto X (𝓝[>] uL) (leftLimFilter b))
    (hright : Tendsto X (𝓝[<] uR) (𝓝 a)) :
    StrictMonoOn (paramInv uL uR X) (openInterval b a) := by
  intro x₁ hx₁ x₂ hx₂ hlt
  obtain ⟨hu₁, hX₁⟩ := paramInv_spec huL hcont hleft hright hx₁
  obtain ⟨hu₂, hX₂⟩ := paramInv_spec huL hcont hleft hright hx₂
  by_contra! hle; linarith [hmono.monotoneOn hu₂ hu₁ hle]

private lemma continuousAt_paramInv {uL uR : ℝ} {b : WithBot ℝ} {a : ℝ} {X : ℝ → ℝ}
    (huL : uL < uR) (hcont : ContinuousOn X (Set.Ioo uL uR))
    (hmono : StrictMonoOn X (Set.Ioo uL uR)) (hleft : Tendsto X (𝓝[>] uL) (leftLimFilter b))
    (hright : Tendsto X (𝓝[<] uR) (𝓝 a)) {x : ℝ} (hx : x ∈ openInterval b a) :
    ContinuousAt (paramInv uL uR X) x := by
  rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨hu, hXu⟩ := paramInv_spec huL hcont hleft hright hx
  set u := paramInv uL uR X x
  set r := min (ε / 2) (min ((u - uL) / 2) ((uR - u) / 2))
  have hr_pos : 0 < r := lt_min (half_pos hε)
    (lt_min (half_pos (sub_pos.mpr hu.1)) (half_pos (sub_pos.mpr hu.2)))
  have hr_lt_ε : r < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hr_le_l : r ≤ (u - uL) / 2 := (min_le_right (ε / 2) _).trans (min_le_left _ _)
  have hr_le_r : r ≤ (uR - u) / 2 := (min_le_right (ε / 2) _).trans (min_le_right _ _)
  have hu_lo : u - r ∈ Set.Ioo uL uR := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hu_hi : u + r ∈ Set.Ioo uL uR := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hx_lo : X (u - r) < x := hXu ▸ hmono hu_lo hu (by linarith)
  have hx_hi : x < X (u + r) := hXu ▸ hmono hu hu_hi (by linarith)
  have hmem_lo := param_mem_openInterval hmono hleft hright hu_lo
  have hmem_hi := param_mem_openInterval hmono hleft hright hu_hi
  have hsm := strictMonoOn_paramInv huL hcont hmono hleft hright
  refine ⟨min (x - X (u - r)) (X (u + r) - x),
    lt_min (sub_pos.mpr hx_lo) (sub_pos.mpr hx_hi), fun y hy ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hy
  have hy_lo : X (u - r) < y := by linarith [min_le_left (x - X (u - r)) (X (u + r) - x)]
  have hy_hi : y < X (u + r) := by linarith [min_le_right (x - X (u - r)) (X (u + r) - x)]
  have hy_mem : y ∈ openInterval b a := mem_openInterval_iff.mpr
    ⟨(mem_openInterval_iff.mp hmem_lo).1.trans (WithBot.coe_lt_coe.mpr hy_lo),
      hy_hi.trans (mem_openInterval_iff.mp hmem_hi).2⟩
  have h1 := hsm hmem_lo hy_mem hy_lo; have h2 := hsm hy_mem hmem_hi hy_hi
  rw [paramInv_apply_eq huL hcont hmono hleft hright hu_lo] at h1
  rw [paramInv_apply_eq huL hcont hmono hleft hright hu_hi] at h2
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

private lemma tendsto_paramInv_left {uL uR : ℝ} {b : WithBot ℝ} {a : ℝ} {X : ℝ → ℝ}
    (huL : uL < uR) (hcont : ContinuousOn X (Set.Ioo uL uR))
    (hmono : StrictMonoOn X (Set.Ioo uL uR)) (hleft : Tendsto X (𝓝[>] uL) (leftLimFilter b))
    (hright : Tendsto X (𝓝[<] uR) (𝓝 a)) :
    Tendsto (paramInv uL uR X) (leftFilter b) (𝓝[>] uL) := by
  have hsm := strictMonoOn_paramInv huL hcont hmono hleft hright
  have hev_lt : ∀ u₁ ∈ Set.Ioo uL uR, ∀ᶠ x in leftFilter b, x ∈ openInterval b a ∧ x < X u₁ := by
    intro u₁ hu₁; have hXu₁ := param_mem_openInterval hmono hleft hright hu₁
    cases b with
    | bot =>
      rw [leftFilter_bot]; filter_upwards [eventually_lt_atBot (X u₁)] with x hx
      exact ⟨mem_openInterval_iff.mpr ⟨WithBot.bot_lt_coe x,
        hx.trans (mem_openInterval_iff.mp hXu₁).2⟩, hx⟩
    | coe b₀ =>
      rw [leftFilter_coe]
      filter_upwards [Ioo_mem_nhdsGT (WithBot.coe_lt_coe.mp (mem_openInterval_iff.mp hXu₁).1)]
        with x hx
      exact ⟨mem_openInterval_iff.mpr ⟨WithBot.coe_lt_coe.mpr hx.1,
        hx.2.trans (mem_openInterval_iff.mp hXu₁).2⟩, hx.2⟩
  rw [tendsto_nhdsWithin_iff, Metric.tendsto_nhds]; refine ⟨fun ε hε ↦ ?_, ?_⟩
  · set u₁ := min (uL + ε / 2) ((uL + uR) / 2)
    have hu₁ : u₁ ∈ Set.Ioo uL uR :=
      ⟨lt_min (by linarith) (by linarith), (min_le_right _ _).trans_lt (by linarith)⟩
    filter_upwards [hev_lt u₁ hu₁] with x ⟨hx_mem, hx_lt⟩
    have h1 := (paramInv_spec huL hcont hleft hright hx_mem).1.1
    have h2 := hsm hx_mem (param_mem_openInterval hmono hleft hright hu₁) hx_lt
    rw [paramInv_apply_eq huL hcont hmono hleft hright hu₁] at h2
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith [min_le_left (uL + ε / 2) ((uL + uR) / 2)]⟩
  · filter_upwards [hev_lt ((uL + uR) / 2) ⟨by linarith, by linarith⟩] with x ⟨hx_mem, _⟩
    exact (paramInv_spec huL hcont hleft hright hx_mem).1.1

private lemma tendsto_paramInv_right {uL uR : ℝ} {b : WithBot ℝ} {a : ℝ} {X : ℝ → ℝ}
    (huL : uL < uR) (hcont : ContinuousOn X (Set.Ioo uL uR))
    (hmono : StrictMonoOn X (Set.Ioo uL uR)) (hleft : Tendsto X (𝓝[>] uL) (leftLimFilter b))
    (hright : Tendsto X (𝓝[<] uR) (𝓝 a)) :
    Tendsto (paramInv uL uR X) (𝓝[<] a) (𝓝[<] uR) := by
  have hsm := strictMonoOn_paramInv huL hcont hmono hleft hright
  have hev_gt : ∀ u₂ ∈ Set.Ioo uL uR, ∀ᶠ x in 𝓝[<] a, x ∈ openInterval b a ∧ X u₂ < x := by
    intro u₂ hu₂; have hXu₂ := param_mem_openInterval hmono hleft hright hu₂
    filter_upwards [Ioo_mem_nhdsLT (mem_openInterval_iff.mp hXu₂).2] with x hx
    exact ⟨mem_openInterval_iff.mpr
      ⟨(mem_openInterval_iff.mp hXu₂).1.trans (WithBot.coe_lt_coe.mpr hx.1), hx.2⟩, hx.1⟩
  rw [tendsto_nhdsWithin_iff, Metric.tendsto_nhds]; refine ⟨fun ε hε ↦ ?_, ?_⟩
  · set u₂ := max (uR - ε / 2) ((uL + uR) / 2)
    have hu₂ : u₂ ∈ Set.Ioo uL uR :=
      ⟨(by linarith : uL < (uL + uR) / 2).trans_le (le_max_right _ _),
        max_lt (by linarith) (by linarith)⟩
    filter_upwards [hev_gt u₂ hu₂] with x ⟨hx_mem, hx_gt⟩
    have h1 := (paramInv_spec huL hcont hleft hright hx_mem).1.2
    have h2 := hsm (param_mem_openInterval hmono hleft hright hu₂) hx_mem hx_gt
    rw [paramInv_apply_eq huL hcont hmono hleft hright hu₂] at h2
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [le_max_left (uR - ε / 2) ((uL + uR) / 2)], by linarith⟩
  · filter_upwards [hev_gt ((uL + uR) / 2) ⟨by linarith, by linarith⟩] with x ⟨hx_mem, _⟩
    exact (paramInv_spec huL hcont hleft hright hx_mem).1.2

private lemma hasDerivAt_paramInv {uL uR : ℝ} {b : WithBot ℝ} {a x x' : ℝ} {X : ℝ → ℝ}
    (huL : uL < uR) (hcont : ContinuousOn X (Set.Ioo uL uR))
    (hmono : StrictMonoOn X (Set.Ioo uL uR)) (hleft : Tendsto X (𝓝[>] uL) (leftLimFilter b))
    (hright : Tendsto X (𝓝[<] uR) (𝓝 a)) (hx : x ∈ openInterval b a)
    (hX' : HasDerivAt X x' (paramInv uL uR X x)) (hx' : x' ≠ 0) :
    HasDerivAt (paramInv uL uR X) x'⁻¹ x := by
  set g := paramInv uL uR X
  have hXg : X (g x) = x := (paramInv_spec huL hcont hleft hright hx).2
  have hmem_nhds : openInterval b a ∈ 𝓝[≠] x :=
    nhdsWithin_le_nhds ((isOpen_openInterval b a).mem_nhds hx)
  have hg_tendsto : Tendsto g (𝓝[≠] x) (𝓝[≠] (g x)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(continuousAt_paramInv huL hcont hmono hleft hright hx).tendsto.mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [hmem_nhds, self_mem_nhdsWithin] with y hy hne heq
    rw [mem_compl_singleton_iff] at hne; rw [mem_singleton_iff] at heq
    have hXy : X (g y) = y := (paramInv_spec huL hcont hleft hright hy).2
    exact hne (by rw [← hXy, heq, hXg])
  rw [hasDerivAt_iff_tendsto_slope]
  refine ((hX'.tendsto_slope.comp hg_tendsto).inv₀ hx').congr' ?_
  filter_upwards [hmem_nhds] with y hy
  simp only [Function.comp_apply, slope_def_field, inv_div]
  rw [(paramInv_spec huL hcont hleft hright hy).2, hXg]

private lemma isTangencyGraph_of_param {uL uR : ℝ} {b : WithBot ℝ} {a k : ℝ}
    {X Y φ κ : ℝ → ℝ}
    (huL : uL < uR) (hk : 0 < k)
    (hφ_bounds : ∀ u ∈ Set.Ioo uL uR, 0 < φ u ∧ φ u < Real.pi / 2)
    (hκ_pos : ∀ u ∈ Set.Ioo uL uR, 0 < κ u)
    (hκ_cont : ContinuousOn κ (Set.Ioo uL uR))
    (hX_deriv : ∀ u ∈ Set.Ioo uL uR, HasDerivAt X ((k / κ u ^ 2) * Real.cos (φ u)) u)
    (hY_deriv : ∀ u ∈ Set.Ioo uL uR, HasDerivAt Y ((k / κ u ^ 2) * Real.sin (φ u)) u)
    (hφ_deriv : ∀ u ∈ Set.Ioo uL uR, HasDerivAt φ (κ u) u)
    (hX_left : Tendsto X (𝓝[>] uL) (leftLimFilter b))
    (hX_right : Tendsto X (𝓝[<] uR) (𝓝 a))
    (hY_left : Tendsto Y (𝓝[>] uL) (𝓝 0))
    (hφ_left : Tendsto φ (𝓝[>] uL) (𝓝 0))
    (hφ_right : Tendsto φ (𝓝[<] uR) (𝓝 (Real.pi / 2))) :
    let g := paramInv uL uR X
    let f := fun x ↦ Y (g x)
    IsTangencyGraph b a f ∧
      (∀ x ∈ openInterval b a, HasDerivAt f (Real.tan (φ (g x))) x) ∧
      (∀ x ∈ openInterval b a,
        HasDerivAt (deriv f) (κ (g x) ^ 3 / (k * Real.cos (φ (g x)) ^ 3)) x) ∧
      ContinuousOn X (Set.Ioo uL uR) ∧
      StrictMonoOn X (Set.Ioo uL uR) := by
  intro g f
  have hX_cont : ContinuousOn X (Set.Ioo uL uR) := fun u hu ↦
    (hX_deriv u hu).continuousAt.continuousWithinAt
  have hφ_cont : ContinuousOn φ (Set.Ioo uL uR) := fun u hu ↦
    (hφ_deriv u hu).continuousAt.continuousWithinAt
  have hX'_pos : ∀ u ∈ Set.Ioo uL uR, 0 < (k / κ u ^ 2) * Real.cos (φ u) := fun u hu ↦
    mul_pos (div_pos hk (sq_pos_of_pos (hκ_pos u hu)))
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, (hφ_bounds u hu).1], (hφ_bounds u hu).2⟩)
  have hX_mono : StrictMonoOn X (Set.Ioo uL uR) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioo uL uR) hX_cont
      (fun u hu ↦ (hX_deriv u (interior_subset hu)).hasDerivWithinAt)
      fun u hu ↦ hX'_pos u (interior_subset hu)
  have hba : b < (a : WithBot ℝ) := by
    have hm := param_mem_openInterval hX_mono hX_left hX_right
      (show (uL + uR) / 2 ∈ Set.Ioo uL uR from ⟨by linarith, by linarith⟩)
    exact (mem_openInterval_iff.mp hm).1.trans
      (WithBot.coe_lt_coe.mpr (mem_openInterval_iff.mp hm).2)
  have hf_deriv : ∀ x ∈ openInterval b a, HasDerivAt f (Real.tan (φ (g x))) x := by
    intro x hx
    have hug := (paramInv_spec huL hX_cont hX_left hX_right hx).1
    have hg_d := hasDerivAt_paramInv huL hX_cont hX_mono hX_left hX_right hx
      (hX_deriv (g x) hug) (hX'_pos (g x) hug).ne'
    have hcos_pos : 0 < Real.cos (φ (g x)) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, (hφ_bounds (g x) hug).1],
        (hφ_bounds (g x) hug).2⟩
    refine ((hY_deriv (g x) hug).scomp x hg_d).congr_deriv ?_
    simp only [smul_eq_mul]; rw [Real.tan_eq_sin_div_cos]
    field_simp [hk.ne', (hκ_pos (g x) hug).ne', hcos_pos.ne']
  have hdf_deriv : ∀ x ∈ openInterval b a,
      HasDerivAt (deriv f) (κ (g x) ^ 3 / (k * Real.cos (φ (g x)) ^ 3)) x := by
    intro x hx
    have hug := (paramInv_spec huL hX_cont hX_left hX_right hx).1
    have hg_d := hasDerivAt_paramInv huL hX_cont hX_mono hX_left hX_right hx
      (hX_deriv (g x) hug) (hX'_pos (g x) hug).ne'
    have hcos_pos : 0 < Real.cos (φ (g x)) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, (hφ_bounds (g x) hug).1],
        (hφ_bounds (g x) hug).2⟩
    have htan_d := ((Real.hasDerivAt_tan hcos_pos.ne').scomp (g x)
      (hφ_deriv (g x) hug)).scomp x hg_d
    have hev : deriv f =ᶠ[𝓝 x] fun y ↦ Real.tan (φ (g y)) := by
      filter_upwards [(isOpen_openInterval b a).mem_nhds hx] with y hy
      exact (hf_deriv y hy).deriv
    refine (htan_d.congr_of_eventuallyEq hev).congr_deriv ?_
    simp only [smul_eq_mul]; field_simp [hk.ne', hcos_pos.ne', (hκ_pos (g x) hug).ne']
  have hS_open := isOpen_openInterval b a
  have hddf_cont : ContinuousOn (deriv (deriv f)) (openInterval b a) := by
    refine ContinuousOn.congr ?_ fun x hx ↦ (hdf_deriv x hx).deriv
    have hg_cont : ContinuousOn g (openInterval b a) := fun x hx ↦
      (continuousAt_paramInv huL hX_cont hX_mono hX_left hX_right hx).continuousWithinAt
    have hmaps : Set.MapsTo g (openInterval b a) (Set.Ioo uL uR) := fun x hx ↦
      (paramInv_spec huL hX_cont hX_left hX_right hx).1
    refine ContinuousOn.div ((hκ_cont.comp hg_cont hmaps).pow 3)
      (continuousOn_const.mul ((Real.continuous_cos.comp_continuousOn
        (hφ_cont.comp hg_cont hmaps)).pow 3)) fun x hx ↦ ?_
    have hφx := hφ_bounds (g x) (hmaps hx)
    exact mul_ne_zero hk.ne' (pow_ne_zero 3
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hφx.1], hφx.2⟩).ne')
  have hc1 : ContDiffOn ℝ 1 (deriv f) (openInterval b a) := by
    rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 by rfl,
      contDiffOn_succ_iff_deriv_of_isOpen hS_open]
    exact ⟨fun x hx ↦ (hdf_deriv x hx).differentiableAt.differentiableWithinAt,
      by simp, contDiffOn_zero.mpr hddf_cont⟩
  have hc2 : ContDiffOn ℝ 2 f (openInterval b a) := by
    rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 by rfl,
      contDiffOn_succ_iff_deriv_of_isOpen hS_open]
    exact ⟨fun x hx ↦ (hf_deriv x hx).differentiableAt.differentiableWithinAt,
      by simp, hc1⟩
  have hg_left := tendsto_paramInv_left huL hX_cont hX_mono hX_left hX_right
  have hg_right := tendsto_paramInv_right huL hX_cont hX_mono hX_left hX_right
  have hev_left_mem : ∀ᶠ x in leftFilter b, x ∈ openInterval b a := by
    cases b with
    | bot =>
      rw [leftFilter_bot]; filter_upwards [eventually_lt_atBot a] with x hx
      exact mem_openInterval_iff.mpr ⟨WithBot.bot_lt_coe x, hx⟩
    | coe b₀ =>
      rw [leftFilter_coe]; filter_upwards [Ioo_mem_nhdsGT (WithBot.coe_lt_coe.mp hba)] with x hx
      exact mem_openInterval_iff.mpr ⟨WithBot.coe_lt_coe.mpr hx.1, hx.2⟩
  have hev_right_mem : ∀ᶠ x in 𝓝[<] a, x ∈ openInterval b a := by
    cases b with
    | bot =>
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact mem_openInterval_iff.mpr ⟨WithBot.bot_lt_coe x, hx⟩
    | coe b₀ =>
      filter_upwards [Ioo_mem_nhdsLT (WithBot.coe_lt_coe.mp hba)] with x hx
      exact mem_openInterval_iff.mpr ⟨WithBot.coe_lt_coe.mpr hx.1, hx.2⟩
  have hdf_lim_left : Tendsto (deriv f) (leftFilter b) (𝓝 0) := by
    have htan0 : Tendsto Real.tan (𝓝 0) (𝓝 (Real.tan 0)) :=
      (Real.hasDerivAt_tan (by rw [Real.cos_zero]; exact one_ne_zero)).continuousAt.tendsto
    rw [Real.tan_zero] at htan0
    refine (htan0.comp (hφ_left.comp hg_left)).congr' ?_
    filter_upwards [hev_left_mem] with x hx; exact (hf_deriv x hx).deriv.symm
  have hdf_lim_right : Tendsto (deriv f) (𝓝[<] a) atTop := by
    have hφ_lt : Tendsto (fun x ↦ φ (g x)) (𝓝[<] a) (𝓝[<] (Real.pi / 2)) := by
      rw [tendsto_nhdsWithin_iff]; refine ⟨hφ_right.comp hg_right, ?_⟩
      filter_upwards [hev_right_mem] with x hx
      exact (hφ_bounds (g x) (paramInv_spec huL hX_cont hX_left hX_right hx).1).2
    refine (tan_tendsto_pi_div_two.comp hφ_lt).congr' ?_
    filter_upwards [hev_right_mem] with x hx; exact (hf_deriv x hx).deriv.symm
  refine ⟨?_, hf_deriv, hdf_deriv, hX_cont, hX_mono⟩
  rw [isTangencyGraph_def]
  refine ⟨hba, hc2, ?_, ?_, hY_left.comp hg_left, hdf_lim_left, hdf_lim_right⟩
  · intro x hx; rw [(hf_deriv x hx).deriv]
    have hφx := hφ_bounds (g x) (paramInv_spec huL hX_cont hX_left hX_right hx).1
    exact Real.tan_pos_of_pos_of_lt_pi_div_two hφx.1 hφx.2
  · intro x hx; rw [(hdf_deriv x hx).deriv]
    have hug := (paramInv_spec huL hX_cont hX_left hX_right hx).1
    have hφx := hφ_bounds (g x) hug
    exact div_pos (pow_pos (hκ_pos (g x) hug) 3)
      (mul_pos hk (pow_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hφx.1], hφx.2⟩) 3))

/-! ### 3. Backward Endpoint Affine Frame and `bwdGraphFn` -/

/-- Backward endpoint affine frame `[e(s_{(i+1)π/2}); N((i+1)π/2), T((i+1)π/2)]` at the right
endpoint of the `i`-th evolute segment. -/
noncomputable def bwdFrame (k₀ k : ℝ) (i : Fin 4) (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  vec2 ⟪p - evolute 0 0 k₀ k (divParam k₀ k i.succ), unitNorm (divAngle i.succ)⟫_ℝ
    ⟪p - evolute 0 0 k₀ k (divParam k₀ k i.succ), unitTan (divAngle i.succ)⟫_ℝ

/-- Definitional unfolding of `bwdFrame`. -/
theorem bwdFrame_def (k₀ k : ℝ) (i : Fin 4) (p : EuclideanSpace ℝ (Fin 2)) :
    bwdFrame k₀ k i p =
      vec2 ⟪p - evolute 0 0 k₀ k (divParam k₀ k i.succ), unitNorm (divAngle i.succ)⟫_ℝ
        ⟪p - evolute 0 0 k₀ k (divParam k₀ k i.succ), unitTan (divAngle i.succ)⟫_ℝ := by rfl

@[simp]
private lemma bwdFrame_self (k₀ k : ℝ) (i : Fin 4) :
    bwdFrame k₀ k i (evolute 0 0 k₀ k (divParam k₀ k i.succ)) = 0 := by simp [bwdFrame_def]

private lemma cos_three_pi_div_two : Real.cos (3 * Real.pi / 2) = 0 := by
  rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_two,
    neg_zero]

private lemma sin_three_pi_div_two : Real.sin (3 * Real.pi / 2) = -1 := by
  rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_two]

/-- Global-coordinate formula for `bwdFrame k₀ k 0`. -/
theorem bwdFrame_zero (k₀ k : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    bwdFrame k₀ k 0 p =
      vec2 (evolute 0 0 k₀ k (divParam k₀ k 1) 0 - p 0)
        (p 1 - evolute 0 0 k₀ k (divParam k₀ k 1) 1) := by
  rw [bwdFrame_def, show (0 : Fin 4).succ = 1 from rfl, divAngle_one,
    ← vec2_eta (p - evolute 0 0 k₀ k (divParam k₀ k 1)), unitNorm_def, unitTan_def]
  simp only [PiLp.sub_apply, Real.sin_pi_div_two, Real.cos_pi_div_two, inner_vec2]
  congr 1 <;> ring

/-- Global-coordinate formula for `bwdFrame k₀ k 1`. -/
theorem bwdFrame_one (k₀ k : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    bwdFrame k₀ k 1 p =
      vec2 (evolute 0 0 k₀ k (divParam k₀ k 2) 1 - p 1)
        (evolute 0 0 k₀ k (divParam k₀ k 2) 0 - p 0) := by
  rw [bwdFrame_def, show (1 : Fin 4).succ = 2 from rfl, divAngle_two,
    ← vec2_eta (p - evolute 0 0 k₀ k (divParam k₀ k 2)), unitNorm_def, unitTan_def]
  simp only [PiLp.sub_apply, Real.sin_pi, Real.cos_pi, inner_vec2]; congr 1 <;> ring

/-- Global-coordinate formula for `bwdFrame k₀ k 2`. -/
theorem bwdFrame_two (k₀ k : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    bwdFrame k₀ k 2 p =
      vec2 (p 0 - evolute 0 0 k₀ k (divParam k₀ k 3) 0)
        (evolute 0 0 k₀ k (divParam k₀ k 3) 1 - p 1) := by
  rw [bwdFrame_def, show (2 : Fin 4).succ = 3 from rfl, divAngle_three,
    ← vec2_eta (p - evolute 0 0 k₀ k (divParam k₀ k 3)), unitNorm_def, unitTan_def]
  simp only [PiLp.sub_apply, sin_three_pi_div_two, cos_three_pi_div_two, inner_vec2]
  congr 1 <;> ring

/-- Global-coordinate formula for `bwdFrame k₀ k 3`. -/
theorem bwdFrame_three (k₀ k : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    bwdFrame k₀ k 3 p =
      vec2 (p 1 - evolute 0 0 k₀ k (divParam k₀ k 4) 1)
        (p 0 - evolute 0 0 k₀ k (divParam k₀ k 4) 0) := by
  rw [bwdFrame_def, show (3 : Fin 4).succ = 4 from rfl, divAngle_four,
    ← vec2_eta (p - evolute 0 0 k₀ k (divParam k₀ k 4)), unitNorm_def, unitTan_def]
  simp only [PiLp.sub_apply, Real.sin_two_pi, Real.cos_two_pi, inner_vec2]; congr 1 <;> ring

/-- Right-hand abscissa bound `M_i` of `Γ_i` in `bwdFrame k₀ k i`. -/
noncomputable def bwdMaxX (k₀ k : ℝ) (i : Fin 4) : ℝ :=
  if i = 0 then evolute 0 0 k₀ k (divParam k₀ k 1) 0
  else bwdFrame k₀ k i (evolute 0 0 k₀ k (divParam k₀ k i.castSucc)) 0

/-- Definitional unfolding of `bwdMaxX`. -/
theorem bwdMaxX_def (k₀ k : ℝ) (i : Fin 4) :
    bwdMaxX k₀ k i =
      if i = 0 then evolute 0 0 k₀ k (divParam k₀ k 1) 0
      else bwdFrame k₀ k i (evolute 0 0 k₀ k (divParam k₀ k i.castSucc)) 0 := by rfl

/-- Explicit formula for `bwdMaxX k₀ k 0`. -/
theorem bwdMaxX_zero (k₀ k : ℝ) : bwdMaxX k₀ k 0 = evolute 0 0 k₀ k (divParam k₀ k 1) 0 := by rfl

/-- Explicit formula for `bwdMaxX k₀ k 1`. -/
theorem bwdMaxX_one (k₀ k : ℝ) : bwdMaxX k₀ k 1 =
    evolute 0 0 k₀ k (divParam k₀ k 2) 1 - evolute 0 0 k₀ k (divParam k₀ k 1) 1 := by
  rw [bwdMaxX_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide),
    show (1 : Fin 4).castSucc = 1 from rfl, bwdFrame_one, vec2_zero]

/-- Explicit formula for `bwdMaxX k₀ k 2`. -/
theorem bwdMaxX_two (k₀ k : ℝ) : bwdMaxX k₀ k 2 =
    evolute 0 0 k₀ k (divParam k₀ k 2) 0 - evolute 0 0 k₀ k (divParam k₀ k 3) 0 := by
  rw [bwdMaxX_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide),
    show (2 : Fin 4).castSucc = 2 from rfl, bwdFrame_two, vec2_zero]

/-- Explicit formula for `bwdMaxX k₀ k 3`. -/
theorem bwdMaxX_three (k₀ k : ℝ) : bwdMaxX k₀ k 3 =
    evolute 0 0 k₀ k (divParam k₀ k 3) 1 - evolute 0 0 k₀ k (divParam k₀ k 4) 1 := by
  rw [bwdMaxX_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide),
    show (3 : Fin 4).castSucc = 3 from rfl, bwdFrame_three, vec2_zero]

/-- Ordinate `bwdMaxY k₀ k i` of the left endpoint of `Γ_i` in `bwdFrame k₀ k i`. -/
noncomputable def bwdMaxY (k₀ k : ℝ) (i : Fin 4) : ℝ :=
  bwdFrame k₀ k i (evolute 0 0 k₀ k (divParam k₀ k i.castSucc)) 1

/-- Definitional unfolding of `bwdMaxY`. -/
theorem bwdMaxY_def (k₀ k : ℝ) (i : Fin 4) :
    bwdMaxY k₀ k i = bwdFrame k₀ k i (evolute 0 0 k₀ k (divParam k₀ k i.castSucc)) 1 := by rfl

/-- Explicit formula for `bwdMaxY k₀ k 0`. -/
theorem bwdMaxY_zero (k₀ k : ℝ) : bwdMaxY k₀ k 0 =
    evolute 0 0 k₀ k (divParam k₀ k 0) 1 - evolute 0 0 k₀ k (divParam k₀ k 1) 1 := by
  rw [bwdMaxY_def, show (0 : Fin 4).castSucc = 0 from rfl, bwdFrame_zero, vec2_one]

/-- Explicit formula for `bwdMaxY k₀ k 1`. -/
theorem bwdMaxY_one (k₀ k : ℝ) : bwdMaxY k₀ k 1 =
    evolute 0 0 k₀ k (divParam k₀ k 2) 0 - evolute 0 0 k₀ k (divParam k₀ k 1) 0 := by
  rw [bwdMaxY_def, show (1 : Fin 4).castSucc = 1 from rfl, bwdFrame_one, vec2_one]

/-- Explicit formula for `bwdMaxY k₀ k 2`. -/
theorem bwdMaxY_two (k₀ k : ℝ) : bwdMaxY k₀ k 2 =
    evolute 0 0 k₀ k (divParam k₀ k 3) 1 - evolute 0 0 k₀ k (divParam k₀ k 2) 1 := by
  rw [bwdMaxY_def, show (2 : Fin 4).castSucc = 2 from rfl, bwdFrame_two, vec2_one]

/-- Explicit formula for `bwdMaxY k₀ k 3`. -/
theorem bwdMaxY_three (k₀ k : ℝ) : bwdMaxY k₀ k 3 =
    evolute 0 0 k₀ k (divParam k₀ k 3) 0 - evolute 0 0 k₀ k (divParam k₀ k 4) 0 := by
  rw [bwdMaxY_def, show (3 : Fin 4).castSucc = 3 from rfl, bwdFrame_three, vec2_one]

private lemma inner_unitNorm_unitNorm (α β : ℝ) :
    ⟪unitNorm α, unitNorm β⟫_ℝ = Real.cos (β - α) := by
  rw [unitNorm_def, unitNorm_def, inner_vec2, Real.cos_sub]; ring

private lemma inner_unitNorm_unitTan' (α β : ℝ) :
    ⟪unitNorm α, unitTan β⟫_ℝ = Real.sin (β - α) := by
  rw [unitNorm_def, unitTan_def, inner_vec2, Real.sin_sub]; ring

private lemma divAngle_succ_eq (i : Fin 4) :
    divAngle i.succ = divAngle i.castSucc + Real.pi / 2 := by
  rw [divAngle_def, divAngle_def, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]; ring

private lemma divAngle_nonneg (m : Fin 5) : 0 ≤ divAngle m := by rw [divAngle_def]; positivity

private lemma divAngle_pos_of_ne_zero {m : Fin 5} (hm : m ≠ 0) : 0 < divAngle m := by
  rw [divAngle_def]
  have hpos : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h ↦ hm (Fin.ext h))
  positivity

private lemma angle_divParam {k₀ k : ℝ} (hk : 0 < k) (m : Fin 5) :
    angle 0 k₀ k (divParam k₀ k m) = divAngle m := by
  rw [divParam_def]
  exact angle_sAlpha hk (add_nonneg (sq_nonneg k₀)
    (mul_nonneg (mul_nonneg two_pos.le hk.le) (divAngle_nonneg m)))

private lemma bwdFrame_left_zero_eq {k₀ k : ℝ} (hk₀ : 0 ≤ k₀) {i : Fin 4}
    (hi : 0 < k₀ ∨ i ≠ 0) :
    bwdFrame k₀ k i (evolute 0 0 k₀ k (divParam k₀ k i.castSucc)) 0 = bwdMaxX k₀ k i := by
  by_cases hi0 : i = 0
  · subst hi0
    rw [bwdMaxX_zero, show (0 : Fin 4).castSucc = 0 from rfl, divParam_zero hk₀,
      bwdFrame_zero, vec2_zero, evolute_apply_zero]; simp
  · rw [bwdMaxX_def, ite_eq_right_iff.mpr fun h ↦ absurd h hi0]

private lemma hasDerivAt_bwdFrame_evolute {k₀ k s : ℝ} (i : Fin 4) (hκ : curvature k₀ k s ≠ 0) :
    HasDerivAt (fun t ↦ bwdFrame k₀ k i (evolute 0 0 k₀ k t))
      (vec2 (-(k / curvature k₀ k s ^ 2) * Real.cos (divAngle i.succ - angle 0 k₀ k s))
        (-(k / curvature k₀ k s ^ 2) * Real.sin (divAngle i.succ - angle 0 k₀ k s))) s := by
  have he := (hasDerivAt_evolute 0 0 k₀ k s hκ).sub_const (evolute 0 0 k₀ k (divParam k₀ k i.succ))
  have hx := (he.inner ℝ (hasDerivAt_const s (unitNorm (divAngle i.succ)))).congr_deriv (by
    rw [inner_zero_right, zero_add, real_inner_smul_left, inner_unitNorm_unitNorm])
  have hy := (he.inner ℝ (hasDerivAt_const s (unitTan (divAngle i.succ)))).congr_deriv (by
    rw [inner_zero_right, zero_add, real_inner_smul_left, inner_unitNorm_unitTan'])
  exact hasDerivAt_vec2 hx hy

private lemma curvature_pos_of_gt_left {k₀ k s : ℝ} (hk : 0 < k) (i : Fin 4)
    (hs : divParam k₀ k i.castSucc < s) : 0 < curvature k₀ k s := by
  have h1 : 0 ≤ curvature k₀ k (divParam k₀ k i.castSucc) := by
    rw [divParam_def, curvature_sAlpha hk]; exact Real.sqrt_nonneg _
  have h2 : curvature k₀ k (divParam k₀ k i.castSucc) < curvature k₀ k s := by
    rw [curvature_def, curvature_def]; nlinarith
  exact h1.trans_lt h2

private lemma curvature_left_pos {k₀ k : ℝ} (hk : 0 < k) {i : Fin 4} (hi : 0 < k₀ ∨ i ≠ 0) :
    0 < curvature k₀ k (divParam k₀ k i.castSucc) := by
  rw [divParam_def]; refine curvature_sAlpha_pos hk ?_
  rcases hi with hk₀ | hne
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hk₀)
      (mul_nonneg (mul_nonneg two_pos.le hk.le) (divAngle_nonneg _))
  · have hcs : i.castSucc ≠ 0 := fun h ↦ hne (Fin.ext (by simpa using congrArg Fin.val h))
    exact add_pos_of_nonneg_of_pos (sq_nonneg k₀)
      (mul_pos (mul_pos two_pos hk) (divAngle_pos_of_ne_zero hcs))

private lemma angle_mem_Ioo_divAngle {k₀ k : ℝ} (hk : 0 < k) (i : Fin 4) {s : ℝ}
    (hs : s ∈ Set.Ioo (divParam k₀ k i.castSucc) (divParam k₀ k i.succ)) :
    angle 0 k₀ k s ∈ Set.Ioo (divAngle i.castSucc) (divAngle i.succ) := by
  have hsm : StrictMonoOn (angle 0 k₀ k)
      (Set.Icc (divParam k₀ k i.castSucc) (divParam k₀ k i.succ)) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) (continuous_angle 0 k₀ k).continuousOn
      (fun t _ ↦ (hasDerivAt_angle 0 k₀ k t).hasDerivWithinAt) fun t ht ↦ by
        rw [interior_Icc] at ht; exact curvature_pos_of_gt_left hk i ht.1
  have hle : divParam k₀ k i.castSucc ≤ divParam k₀ k i.succ :=
    (strictMono_divParam hk (Fin.castSucc_lt_succ (i := i))).le
  exact ⟨angle_divParam hk i.castSucc ▸ hsm ⟨le_rfl, hle⟩ ⟨hs.1.le, hs.2.le⟩ hs.1,
    angle_divParam hk i.succ ▸ hsm ⟨hs.1.le, hs.2.le⟩ ⟨hle, le_rfl⟩ hs.2⟩

/-- Graph function `f : ℝ → ℝ` representing the `i`-th evolute segment in `bwdFrame k₀ k i`. -/
noncomputable def bwdGraphFn (k₀ k : ℝ) (i : Fin 4) (x : ℝ) : ℝ :=
  bwdFrame k₀ k i
    (evolute 0 0 k₀ k
      (-paramInv (-divParam k₀ k i.succ) (-divParam k₀ k i.castSucc)
        (fun u ↦ bwdFrame k₀ k i (evolute 0 0 k₀ k (-u)) 0) x)) 1

private lemma bwd_param_bundle {k₀ k : ℝ} (hk₀ : 0 ≤ k₀) (hk : 0 < k) (i : Fin 4) :
    let uL := -divParam k₀ k i.succ; let uR := -divParam k₀ k i.castSucc
    let X := fun u ↦ bwdFrame k₀ k i (evolute 0 0 k₀ k (-u)) 0; let g := paramInv uL uR X
    IsTangencyGraph ((0 : ℝ) : WithBot ℝ) (bwdMaxX k₀ k i) (bwdGraphFn k₀ k i) ∧
      (∀ x ∈ Set.Ioo 0 (bwdMaxX k₀ k i),
        HasDerivAt (bwdGraphFn k₀ k i) (Real.tan (divAngle i.succ - angle 0 k₀ k (-g x))) x) ∧
      (∀ x ∈ Set.Ioo 0 (bwdMaxX k₀ k i),
        HasDerivAt (deriv (bwdGraphFn k₀ k i))
          (curvature k₀ k (-g x) ^ 3 /
            (k * Real.cos (divAngle i.succ - angle 0 k₀ k (-g x)) ^ 3)) x) ∧
      ContinuousOn X (Set.Ioo uL uR) ∧ StrictMonoOn X (Set.Ioo uL uR) ∧
      Tendsto X (𝓝[>] uL) (leftLimFilter ((0 : ℝ) : WithBot ℝ)) ∧
      Tendsto X (𝓝[<] uR) (𝓝 (bwdMaxX k₀ k i)) := by
  intro uL uR X g
  have hs_lt : divParam k₀ k i.castSucc < divParam k₀ k i.succ :=
    strictMono_divParam hk (Fin.castSucc_lt_succ (i := i))
  have huL : uL < uR := neg_lt_neg hs_lt
  have hneg_mem : ∀ {u : ℝ}, u ∈ Set.Ioo uL uR →
      -u ∈ Set.Ioo (divParam k₀ k i.castSucc) (divParam k₀ k i.succ) := fun hu ↦
    ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hφ_bounds : ∀ u ∈ Set.Ioo uL uR,
      0 < divAngle i.succ - angle 0 k₀ k (-u) ∧
        divAngle i.succ - angle 0 k₀ k (-u) < Real.pi / 2 := fun u hu ↦ by
    have ha := angle_mem_Ioo_divAngle hk i (hneg_mem hu); have hsucc := divAngle_succ_eq i
    exact ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have hκ_pos : ∀ u ∈ Set.Ioo uL uR, 0 < curvature k₀ k (-u) := fun u hu ↦
    curvature_pos_of_gt_left hk i (hneg_mem hu).1
  have hX_deriv : ∀ u ∈ Set.Ioo uL uR, HasDerivAt X
      ((k / curvature k₀ k (-u) ^ 2) * Real.cos (divAngle i.succ - angle 0 k₀ k (-u))) u :=
    fun u hu ↦ (hasDerivAt_eval 0 ((hasDerivAt_bwdFrame_evolute i (hκ_pos u hu).ne').scomp u
      (hasDerivAt_id u).neg)).congr_deriv (by simp)
  have hY_deriv : ∀ u ∈ Set.Ioo uL uR,
      HasDerivAt (fun u ↦ bwdFrame k₀ k i (evolute 0 0 k₀ k (-u)) 1)
        ((k / curvature k₀ k (-u) ^ 2) * Real.sin (divAngle i.succ - angle 0 k₀ k (-u))) u :=
    fun u hu ↦ (hasDerivAt_eval 1 ((hasDerivAt_bwdFrame_evolute i (hκ_pos u hu).ne').scomp u
      (hasDerivAt_id u).neg)).congr_deriv (by simp)
  have hφ_deriv : ∀ u ∈ Set.Ioo uL uR,
      HasDerivAt (fun u ↦ divAngle i.succ - angle 0 k₀ k (-u)) (curvature k₀ k (-u)) u :=
    fun u _ ↦ (((hasDerivAt_angle 0 k₀ k (-u)).scomp u (hasDerivAt_id u).neg).const_sub
      (divAngle i.succ)).congr_deriv (by simp)
  have hbwd_cont : Continuous (bwdFrame k₀ k i) := continuous_frame _ _ _
  have hcont_R : ContinuousAt (fun u ↦ bwdFrame k₀ k i (evolute 0 0 k₀ k (-u))) uL := by
    have hc : ContinuousAt (evolute 0 0 k₀ k) (-uL) := by
      rw [show -uL = divParam k₀ k i.succ by ring]
      exact continuousAt_evolute 0 0 k₀ k _ (curvature_pos_of_gt_left hk i hs_lt).ne'
    exact hbwd_cont.continuousAt.comp (hc.comp continuous_neg.continuousAt)
  have hX_left : Tendsto X (𝓝[>] uL) (leftLimFilter ((0 : ℝ) : WithBot ℝ)) := by
    rw [leftLimFilter, WithBot.recBotCoe_coe]
    have h0 : ContinuousAt X uL := (continuous_eval 0).continuousAt.comp hcont_R
    have hval : X uL = 0 := by dsimp only [X, uL]; rw [neg_neg, bwdFrame_self, PiLp.zero_apply]
    simpa [hval] using h0.tendsto.mono_left nhdsWithin_le_nhds
  have hY_left : Tendsto (fun u ↦ bwdFrame k₀ k i (evolute 0 0 k₀ k (-u)) 1)
      (𝓝[>] uL) (𝓝 0) := by
    have h1 : ContinuousAt (fun u ↦ bwdFrame k₀ k i (evolute 0 0 k₀ k (-u)) 1) uL :=
      (continuous_eval 1).continuousAt.comp hcont_R
    have hval : bwdFrame k₀ k i (evolute 0 0 k₀ k (-uL)) 1 = 0 := by
      dsimp only [uL]; rw [neg_neg, bwdFrame_self, PiLp.zero_apply]
    simpa [hval] using h1.tendsto.mono_left nhdsWithin_le_nhds
  have hX_right : Tendsto X (𝓝[<] uR) (𝓝 (bwdMaxX k₀ k i)) := by
    by_cases hi : 0 < k₀ ∨ i ≠ 0
    · have hc : ContinuousAt (evolute 0 0 k₀ k) (-uR) := by
        rw [show -uR = divParam k₀ k i.castSucc by ring]
        exact continuousAt_evolute 0 0 k₀ k _ (curvature_left_pos hk hi).ne'
      have hcont_L : ContinuousAt X uR :=
        ((continuous_eval 0).comp hbwd_cont).continuousAt.comp (hc.comp continuous_neg.continuousAt)
      have hval : X uR = bwdMaxX k₀ k i := by
        dsimp only [X, uR]; rw [neg_neg]; exact bwdFrame_left_zero_eq hk₀ hi
      simpa [hval] using hcont_L.tendsto.mono_left nhdsWithin_le_nhds
    · push Not at hi
      have hk0 : k₀ = 0 := le_antisymm hi.1 hk₀; have hi0 : i = 0 := hi.2; subst hk0 hi0
      have huR0 : uR = 0 := by
        dsimp only [uR]; rw [show (0 : Fin 4).castSucc = 0 from rfl, divParam_zero le_rfl, neg_zero]
      rw [huR0, bwdMaxX_zero]
      have hneg_nhds : Tendsto (fun u : ℝ ↦ -u) (𝓝[<] 0) (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨by simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds,
            eventually_nhdsWithin_of_forall fun u (hu : u < 0) ↦ neg_pos.mpr hu⟩
      have hlim := ((tendsto_const_nhds (x := evolute 0 0 0 k (divParam 0 k 1) 0)).sub
        (evolute_zero_tendsto_zero hk)).comp hneg_nhds
      rw [sub_zero] at hlim
      refine hlim.congr fun u ↦ ?_
      dsimp only [X, Function.comp_apply]; rw [bwdFrame_zero, vec2_zero]
  have hφ_cont : Continuous (fun u ↦ divAngle i.succ - angle 0 k₀ k (-u)) :=
    continuous_const.sub ((continuous_angle 0 k₀ k).comp continuous_neg)
  have hφ_left : Tendsto (fun u ↦ divAngle i.succ - angle 0 k₀ k (-u)) (𝓝[>] uL) (𝓝 0) := by
    have hval : divAngle i.succ - angle 0 k₀ k (-uL) = 0 := by
      dsimp only [uL]; rw [neg_neg, angle_divParam hk, sub_self]
    simpa [hval] using (hφ_cont.tendsto uL).mono_left nhdsWithin_le_nhds
  have hφ_right : Tendsto (fun u ↦ divAngle i.succ - angle 0 k₀ k (-u))
      (𝓝[<] uR) (𝓝 (Real.pi / 2)) := by
    have hval : divAngle i.succ - angle 0 k₀ k (-uR) = Real.pi / 2 := by
      dsimp only [uR]; rw [neg_neg, angle_divParam hk, divAngle_succ_eq]; ring
    simpa [hval] using (hφ_cont.tendsto uR).mono_left nhdsWithin_le_nhds
  obtain ⟨htg, hd1, hd2, hX_cont, hX_mono⟩ := isTangencyGraph_of_param huL hk hφ_bounds hκ_pos
    ((continuous_curvature k₀ k).comp continuous_neg).continuousOn
    hX_deriv hY_deriv hφ_deriv hX_left hX_right hY_left hφ_left hφ_right
  exact ⟨htg, fun x hx ↦ hd1 x (by rwa [openInterval_coe]),
    fun x hx ↦ hd2 x (by rwa [openInterval_coe]), hX_cont, hX_mono, hX_left, hX_right⟩

/-- For `0 ≤ k₀` and `0 < k`, `bwdGraphFn k₀ k i` satisfies `IsTangencyGraph` on
`(0, bwdMaxX k₀ k i)`. -/
theorem isTangencyGraph_bwdGraphFn {k₀ k : ℝ} (hk₀ : 0 ≤ k₀) (hk : 0 < k) (i : Fin 4) :
    IsTangencyGraph (0 : WithBot ℝ) (bwdMaxX k₀ k i) (bwdGraphFn k₀ k i) := by
  rw [← WithBot.coe_zero]; exact (bwd_param_bundle hk₀ hk i).1

/-- Strict convexity of `bwdGraphFn k₀ k i` on `(0, bwdMaxX k₀ k i)`. -/
theorem strictConvexOn_bwdGraphFn {k₀ k : ℝ} (hk₀ : 0 ≤ k₀) (hk : 0 < k) (i : Fin 4) :
    StrictConvexOn ℝ (Set.Ioo 0 (bwdMaxX k₀ k i)) (bwdGraphFn k₀ k i) := by
  rw [← openInterval_coe]; exact (bwd_param_bundle hk₀ hk i).1.strictConvexOn

/-- Positivity of `bwdMaxX k₀ k i` for all `0 ≤ k₀`, `0 < k`, and `i : Fin 4`. -/
theorem bwdMaxX_pos {k₀ k : ℝ} (hk₀ : 0 ≤ k₀) (hk : 0 < k) (i : Fin 4) :
    0 < bwdMaxX k₀ k i :=
  WithBot.coe_lt_coe.mp (bwd_param_bundle hk₀ hk i).1.lt

/-- Positivity of `bwdMaxY k₀ k i` whenever `0 < k` and `0 < k₀ ∨ i ≠ 0`. -/
theorem bwdMaxY_pos {k₀ k : ℝ} (hk : 0 < k) {i : Fin 4} (hi : 0 < k₀ ∨ i ≠ 0) :
    0 < bwdMaxY k₀ k i := by
  have hs_lt : divParam k₀ k i.castSucc < divParam k₀ k i.succ :=
    strictMono_divParam hk (Fin.castSucc_lt_succ (i := i))
  have hκ_pos : ∀ s ∈ Set.Icc (divParam k₀ k i.castSucc) (divParam k₀ k i.succ),
      0 < curvature k₀ k s := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | hgt
    · exact curvature_left_pos hk hi
    · exact curvature_pos_of_gt_left hk i hgt
  let y_s := fun s ↦ bwdFrame k₀ k i (evolute 0 0 k₀ k s) 1
  have hy_deriv : ∀ s ∈ Set.Icc (divParam k₀ k i.castSucc) (divParam k₀ k i.succ),
      HasDerivAt y_s (-(k / curvature k₀ k s ^ 2) *
        Real.sin (divAngle i.succ - angle 0 k₀ k s)) s := fun s hs ↦
    (hasDerivAt_eval 1 (hasDerivAt_bwdFrame_evolute i (hκ_pos s hs).ne')).congr_deriv
      (vec2_one _ _)
  have hsa : StrictAntiOn y_s (Set.Icc (divParam k₀ k i.castSucc) (divParam k₀ k i.succ)) :=
    strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _)
      (fun s hs ↦ (hy_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hy_deriv s (interior_subset hs)).hasDerivWithinAt) fun s hs ↦ by
        rw [interior_Icc] at hs
        have ha := angle_mem_Ioo_divAngle hk i hs; have hsucc := divAngle_succ_eq i
        have hsin : 0 < Real.sin (divAngle i.succ - angle 0 k₀ k s) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith [ha.2]) (by linarith [ha.1, Real.pi_pos])
        have hcoef : 0 < k / curvature k₀ k s ^ 2 :=
          div_pos hk (sq_pos_of_pos (hκ_pos s ⟨hs.1.le, hs.2.le⟩))
        nlinarith
  simpa [y_s, bwdMaxY_def] using hsa ⟨le_rfl, hs_lt.le⟩ ⟨hs_lt.le, le_rfl⟩ hs_lt

/-- For `s ∈ (s_{iπ/2}, s_{(i+1)π/2})`, `bwdFrame` maps `evolute 0 0 k₀ k s` onto the open graph
of `bwdGraphFn k₀ k i` over `(0, bwdMaxX k₀ k i)`. -/
theorem bwdGraphFn_evolute {k₀ k : ℝ} (hk₀ : 0 ≤ k₀) (hk : 0 < k) (i : Fin 4) {s : ℝ}
    (hs : s ∈ Set.Ioo (divParam k₀ k i.castSucc) (divParam k₀ k i.succ)) :
    bwdFrame k₀ k i (evolute 0 0 k₀ k s) 0 ∈ Set.Ioo 0 (bwdMaxX k₀ k i) ∧
      bwdGraphFn k₀ k i (bwdFrame k₀ k i (evolute 0 0 k₀ k s) 0) =
        bwdFrame k₀ k i (evolute 0 0 k₀ k s) 1 := by
  obtain ⟨_, _, _, hX_cont, hX_mono, hX_left, hX_right⟩ := bwd_param_bundle hk₀ hk i
  have hu : -s ∈ Set.Ioo (-divParam k₀ k i.succ) (-divParam k₀ k i.castSucc) :=
    ⟨neg_lt_neg hs.2, neg_lt_neg hs.1⟩
  have hmem := param_mem_openInterval hX_mono hX_left hX_right hu
  have hinv := paramInv_apply_eq
    (neg_lt_neg (strictMono_divParam hk (Fin.castSucc_lt_succ (i := i))))
    hX_cont hX_mono hX_left hX_right hu
  rw [openInterval_coe, neg_neg] at hmem; simp only [neg_neg] at hinv
  exact ⟨hmem, by simp only [bwdGraphFn, hinv, neg_neg]⟩

/-- Evaluation of `bwdGraphFn k₀ k i` along `sAlpha k₀ k α` for
`α ∈ (divAngle i.castSucc, divAngle i.succ)`. -/
theorem bwdGraphFn_eval_evolute {k₀ k : ℝ} (hk₀ : 0 ≤ k₀) (hk : 0 < k) (i : Fin 4) {α : ℝ}
    (hα : α ∈ Set.Ioo (divAngle i.castSucc) (divAngle i.succ)) :
    bwdFrame k₀ k i (evolute 0 0 k₀ k (sAlpha k₀ k α)) 0 ∈ Set.Ioo 0 (bwdMaxX k₀ k i) ∧
      bwdGraphFn k₀ k i (bwdFrame k₀ k i (evolute 0 0 k₀ k (sAlpha k₀ k α)) 0) =
        bwdFrame k₀ k i (evolute 0 0 k₀ k (sAlpha k₀ k α)) 1 := by
  have h0 := divAngle_nonneg i.castSucc
  exact bwdGraphFn_evolute hk₀ hk i
    (by rw [divParam_def, divParam_def]
        exact ⟨strictMonoOn_sAlpha hk h0 (h0.trans hα.1.le) hα.1,
          strictMonoOn_sAlpha hk (h0.trans hα.1.le) (h0.trans (hα.1.trans hα.2).le) hα.2⟩)

/-- Every abscissa `x ∈ (0, bwdMaxX k₀ k i)` is realized by an angle
`α ∈ (divAngle i.castSucc, divAngle i.succ)` along `sAlpha k₀ k`. -/
theorem exists_divAngle_Ioo_bwdGraphFn {k₀ k : ℝ} (hk₀ : 0 ≤ k₀) (hk : 0 < k) (i : Fin 4)
    {x : ℝ} (hx : x ∈ Set.Ioo 0 (bwdMaxX k₀ k i)) :
    ∃ α ∈ Set.Ioo (divAngle i.castSucc) (divAngle i.succ),
      bwdFrame k₀ k i (evolute 0 0 k₀ k (sAlpha k₀ k α)) 0 = x ∧
        bwdGraphFn k₀ k i x = bwdFrame k₀ k i (evolute 0 0 k₀ k (sAlpha k₀ k α)) 1 := by
  obtain ⟨_, _, _, hX_cont, _, hX_left, hX_right⟩ := bwd_param_bundle hk₀ hk i
  obtain ⟨hu, hXu⟩ := paramInv_spec
    (neg_lt_neg (strictMono_divParam hk (Fin.castSucc_lt_succ (i := i))))
    hX_cont hX_left hX_right (by rwa [openInterval_coe])
  set s := -paramInv (-divParam k₀ k i.succ) (-divParam k₀ k i.castSucc)
    (fun u ↦ bwdFrame k₀ k i (evolute 0 0 k₀ k (-u)) 0) x
  have hs : s ∈ Set.Ioo (divParam k₀ k i.castSucc) (divParam k₀ k i.succ) :=
    ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have h0 : 0 ≤ divParam k₀ k i.castSucc := by
    rw [← divParam_zero (k := k) hk₀]; exact (strictMono_divParam hk).monotone (Fin.zero_le _)
  refine ⟨angle 0 k₀ k s, angle_mem_Ioo_divAngle hk i hs, ?_, ?_⟩ <;>
    rw [sAlpha_angle hk₀ hk (h0.trans hs.1.le)]
  · exact hXu
  · rfl

/-- Right-endpoint limit of `bwdGraphFn k₀ k i` equals `bwdMaxY k₀ k i` when `0 < k₀ ∨ i ≠ 0`. -/
theorem tendsto_bwdGraphFn_right {k₀ k : ℝ} (hk₀ : 0 ≤ k₀) (hk : 0 < k) {i : Fin 4}
    (hi : 0 < k₀ ∨ i ≠ 0) :
    Tendsto (bwdGraphFn k₀ k i) (𝓝[<] bwdMaxX k₀ k i) (𝓝 (bwdMaxY k₀ k i)) := by
  obtain ⟨_, _, _, hX_cont, hX_mono, hX_left, hX_right⟩ := bwd_param_bundle hk₀ hk i
  have hg_right := tendsto_paramInv_right
    (neg_lt_neg (strictMono_divParam hk (Fin.castSucc_lt_succ (i := i))))
    hX_cont hX_mono hX_left hX_right
  have hc : ContinuousAt (evolute 0 0 k₀ k) (- -divParam k₀ k i.castSucc) := by
    rw [neg_neg]; exact continuousAt_evolute 0 0 k₀ k _ (curvature_left_pos hk hi).ne'
  have hcont : ContinuousAt (fun u ↦ bwdFrame k₀ k i (evolute 0 0 k₀ k (-u)) 1)
      (-divParam k₀ k i.castSucc) :=
    ((continuous_eval 1).comp (continuous_frame _ _ _)).continuousAt.comp
      (hc.comp continuous_neg.continuousAt)
  exact (by simpa [bwdMaxY_def] using hcont.tendsto.mono_left nhdsWithin_le_nhds :
    Tendsto _ (𝓝[<] (-divParam k₀ k i.castSucc)) (𝓝 (bwdMaxY k₀ k i))).comp hg_right

/-! ### 4. Forward Endpoint Affine Frame and Zero-Curvature Limiting Frame -/

/-- Forward endpoint affine frame `[e(s_{iπ/2}); -N(iπ/2), T(iπ/2)]` at the left endpoint of the
`i`-th evolute segment. -/
noncomputable def fwdFrame (k₀ k : ℝ) (i : Fin 4) (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  vec2 ⟪p - evolute 0 0 k₀ k (divParam k₀ k i.castSucc), -unitNorm (divAngle i.castSucc)⟫_ℝ
    ⟪p - evolute 0 0 k₀ k (divParam k₀ k i.castSucc), unitTan (divAngle i.castSucc)⟫_ℝ

/-- Definitional unfolding of `fwdFrame`. -/
theorem fwdFrame_def (k₀ k : ℝ) (i : Fin 4) (p : EuclideanSpace ℝ (Fin 2)) :
    fwdFrame k₀ k i p =
      vec2 ⟪p - evolute 0 0 k₀ k (divParam k₀ k i.castSucc), -unitNorm (divAngle i.castSucc)⟫_ℝ
        ⟪p - evolute 0 0 k₀ k (divParam k₀ k i.castSucc), unitTan (divAngle i.castSucc)⟫_ℝ := by
  rfl

private lemma unitTan_divAngle_succ (i : Fin 4) :
    unitTan (divAngle i.succ) = unitNorm (divAngle i.castSucc) := by
  rw [divAngle_succ_eq, unitTan_def, unitNorm_def, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]

private lemma unitNorm_divAngle_succ (i : Fin 4) :
    unitNorm (divAngle i.succ) = -unitTan (divAngle i.castSucc) := by
  rw [divAngle_succ_eq, unitNorm_def, unitTan_def, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
    vec2_neg]

/-- Coordinate reflection identity expressing `fwdFrame` in terms of `bwdFrame`, `bwdMaxX`, and
`bwdMaxY` when `0 ≤ k₀` and `0 < k₀ ∨ i ≠ 0`. -/
theorem fwdFrame_eq_bwdFrame {k₀ k : ℝ} (hk₀ : 0 ≤ k₀) {i : Fin 4}
    (hi : 0 < k₀ ∨ i ≠ 0) (p : EuclideanSpace ℝ (Fin 2)) :
    fwdFrame k₀ k i p =
      vec2 (bwdMaxY k₀ k i - bwdFrame k₀ k i p 1) (bwdMaxX k₀ k i - bwdFrame k₀ k i p 0) := by
  rw [fwdFrame_def, ← bwdFrame_left_zero_eq hk₀ hi, bwdMaxY_def, bwdFrame_def, bwdFrame_def]
  simp only [vec2_zero, vec2_one, unitTan_divAngle_succ, unitNorm_divAngle_succ, inner_neg_right]
  congr 1 <;>
    (rw [show p - evolute 0 0 k₀ k (divParam k₀ k i.castSucc) =
        (p - evolute 0 0 k₀ k (divParam k₀ k i.succ)) -
          (evolute 0 0 k₀ k (divParam k₀ k i.castSucc) -
            evolute 0 0 k₀ k (divParam k₀ k i.succ)) by abel,
        inner_sub_left]; ring)

private lemma hasDerivAt_fwdFrame_evolute {k₀ k s : ℝ} (i : Fin 4) (hκ : curvature k₀ k s ≠ 0) :
    HasDerivAt (fun t ↦ fwdFrame k₀ k i (evolute 0 0 k₀ k t))
      (vec2 ((k / curvature k₀ k s ^ 2) * Real.cos (angle 0 k₀ k s - divAngle i.castSucc))
        ((k / curvature k₀ k s ^ 2) * Real.sin (angle 0 k₀ k s - divAngle i.castSucc))) s := by
  have he := (hasDerivAt_evolute 0 0 k₀ k s hκ).sub_const
    (evolute 0 0 k₀ k (divParam k₀ k i.castSucc))
  refine hasDerivAt_vec2
    ((he.inner ℝ (hasDerivAt_const s (-unitNorm (divAngle i.castSucc)))).congr_deriv ?_)
    ((he.inner ℝ (hasDerivAt_const s (unitTan (divAngle i.castSucc)))).congr_deriv ?_)
  · rw [inner_zero_right, zero_add, inner_neg_right, real_inner_smul_left, inner_unitNorm_unitNorm,
      show divAngle i.castSucc - angle 0 k₀ k s = -(angle 0 k₀ k s - divAngle i.castSucc) by ring,
      Real.cos_neg]; ring
  · rw [inner_zero_right, zero_add, real_inner_smul_left, inner_unitNorm_unitTan',
      show divAngle i.castSucc - angle 0 k₀ k s = -(angle 0 k₀ k s - divAngle i.castSucc) by ring,
      Real.sin_neg]; ring

/-- Explicit parametric derivative of `Γ₂` (`i = 1`) in its forward endpoint affine frame. -/
theorem hasDerivAt_fwdFrame_one_evolute {k₀ k s : ℝ} (hκ : curvature k₀ k s ≠ 0) :
    HasDerivAt (fun t ↦ fwdFrame k₀ k 1 (evolute 0 0 k₀ k t))
      (vec2 (k * Real.sin (angle 0 k₀ k s) / curvature k₀ k s ^ 2)
        (-(k * Real.cos (angle 0 k₀ k s) / curvature k₀ k s ^ 2))) s := by
  refine (hasDerivAt_fwdFrame_evolute (k₀ := k₀) (k := k) 1 hκ).congr_deriv ?_
  rw [show (1 : Fin 4).castSucc = 1 from rfl, divAngle_one, Real.cos_sub_pi_div_two,
    Real.sin_sub_pi_div_two]
  congr 1 <;> ring

/-- Graph function `f : ℝ → ℝ` representing `Γ_i` in `fwdFrame k₀ k i`. -/
noncomputable def fwdGraphFn (k₀ k : ℝ) (i : Fin 4) (x : ℝ) : ℝ :=
  fwdFrame k₀ k i
    (evolute 0 0 k₀ k
      (paramInv (divParam k₀ k i.castSucc) (divParam k₀ k i.succ)
        (fun s ↦ fwdFrame k₀ k i (evolute 0 0 k₀ k s) 0) x)) 1

private lemma fwd_param_bundle {k₀ k : ℝ} (hk : 0 < k) {i : Fin 4} (hi : 0 < k₀ ∨ i ≠ 0) :
    let sL := divParam k₀ k i.castSucc; let sR := divParam k₀ k i.succ
    let X := fun s ↦ fwdFrame k₀ k i (evolute 0 0 k₀ k s) 0; let g := paramInv sL sR X
    IsTangencyGraph ((0 : ℝ) : WithBot ℝ) (bwdMaxY k₀ k i) (fwdGraphFn k₀ k i) ∧
      (∀ x ∈ Set.Ioo 0 (bwdMaxY k₀ k i),
        HasDerivAt (fwdGraphFn k₀ k i)
          (Real.tan (angle 0 k₀ k (g x) - divAngle i.castSucc)) x) ∧
      (∀ x ∈ Set.Ioo 0 (bwdMaxY k₀ k i),
        HasDerivAt (deriv (fwdGraphFn k₀ k i))
          (curvature k₀ k (g x) ^ 3 /
            (k * Real.cos (angle 0 k₀ k (g x) - divAngle i.castSucc) ^ 3)) x) ∧
      ContinuousOn X (Set.Ioo sL sR) ∧ StrictMonoOn X (Set.Ioo sL sR) ∧
      Tendsto X (𝓝[>] sL) (leftLimFilter ((0 : ℝ) : WithBot ℝ)) ∧
      Tendsto X (𝓝[<] sR) (𝓝 (bwdMaxY k₀ k i)) := by
  intro sL sR X g
  have hs_lt : sL < sR := strictMono_divParam hk (Fin.castSucc_lt_succ (i := i))
  have hφ_bounds : ∀ s ∈ Set.Ioo sL sR,
      0 < angle 0 k₀ k s - divAngle i.castSucc ∧
        angle 0 k₀ k s - divAngle i.castSucc < Real.pi / 2 := fun s hs ↦ by
    have ha := angle_mem_Ioo_divAngle hk i hs; have hsucc := divAngle_succ_eq i
    exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have hκ_pos : ∀ s ∈ Set.Ioo sL sR, 0 < curvature k₀ k s := fun s hs ↦
    curvature_pos_of_gt_left hk i hs.1
  have hX_deriv : ∀ s ∈ Set.Ioo sL sR, HasDerivAt X
      ((k / curvature k₀ k s ^ 2) * Real.cos (angle 0 k₀ k s - divAngle i.castSucc)) s :=
    fun s hs ↦ (hasDerivAt_eval 0 (hasDerivAt_fwdFrame_evolute i (hκ_pos s hs).ne')).congr_deriv
      (vec2_zero _ _)
  have hY_deriv : ∀ s ∈ Set.Ioo sL sR,
      HasDerivAt (fun s ↦ fwdFrame k₀ k i (evolute 0 0 k₀ k s) 1)
        ((k / curvature k₀ k s ^ 2) * Real.sin (angle 0 k₀ k s - divAngle i.castSucc)) s :=
    fun s hs ↦ (hasDerivAt_eval 1 (hasDerivAt_fwdFrame_evolute i (hκ_pos s hs).ne')).congr_deriv
      (vec2_one _ _)
  have hfwd_cont : Continuous (fwdFrame k₀ k i) := continuous_frame _ _ _
  have hcont_L : ContinuousAt (fun s ↦ fwdFrame k₀ k i (evolute 0 0 k₀ k s)) sL :=
    hfwd_cont.continuousAt.comp (continuousAt_evolute 0 0 k₀ k sL (curvature_left_pos hk hi).ne')
  have hcont_R : ContinuousAt (fun s ↦ fwdFrame k₀ k i (evolute 0 0 k₀ k s)) sR :=
    hfwd_cont.continuousAt.comp
      (continuousAt_evolute 0 0 k₀ k sR (curvature_pos_of_gt_left hk i hs_lt).ne')
  have hX_left : Tendsto X (𝓝[>] sL) (leftLimFilter ((0 : ℝ) : WithBot ℝ)) := by
    rw [leftLimFilter, WithBot.recBotCoe_coe]
    have h0 : ContinuousAt X sL := (continuous_eval 0).continuousAt.comp hcont_L
    have hval : X sL = 0 := by simp [X, sL, fwdFrame_def]
    simpa [hval] using h0.tendsto.mono_left nhdsWithin_le_nhds
  have hY_left : Tendsto (fun s ↦ fwdFrame k₀ k i (evolute 0 0 k₀ k s) 1) (𝓝[>] sL) (𝓝 0) := by
    have h1 : ContinuousAt (fun s ↦ fwdFrame k₀ k i (evolute 0 0 k₀ k s) 1) sL :=
      (continuous_eval 1).continuousAt.comp hcont_L
    have hval : fwdFrame k₀ k i (evolute 0 0 k₀ k sL) 1 = 0 := by simp [sL, fwdFrame_def]
    simpa [hval] using h1.tendsto.mono_left nhdsWithin_le_nhds
  have hX_right : Tendsto X (𝓝[<] sR) (𝓝 (bwdMaxY k₀ k i)) := by
    have h0 : ContinuousAt X sR := (continuous_eval 0).continuousAt.comp hcont_R
    have hval : X sR = bwdMaxY k₀ k i := by
      simp only [X, sR, fwdFrame_def, bwdMaxY_def, bwdFrame_def, vec2_zero, vec2_one,
        unitTan_divAngle_succ, inner_neg_right]
      rw [← neg_sub (evolute 0 0 k₀ k (divParam k₀ k i.castSucc)), inner_neg_left, neg_neg]
    simpa [hval] using h0.tendsto.mono_left nhdsWithin_le_nhds
  have hφ_cont : Continuous (fun s ↦ angle 0 k₀ k s - divAngle i.castSucc) :=
    (continuous_angle 0 k₀ k).sub continuous_const
  have hφ_left : Tendsto (fun s ↦ angle 0 k₀ k s - divAngle i.castSucc) (𝓝[>] sL) (𝓝 0) := by
    have hval : angle 0 k₀ k sL - divAngle i.castSucc = 0 := by
      dsimp only [sL]; rw [angle_divParam hk, sub_self]
    simpa [hval] using (hφ_cont.tendsto sL).mono_left nhdsWithin_le_nhds
  have hφ_right : Tendsto (fun s ↦ angle 0 k₀ k s - divAngle i.castSucc)
      (𝓝[<] sR) (𝓝 (Real.pi / 2)) := by
    have hval : angle 0 k₀ k sR - divAngle i.castSucc = Real.pi / 2 := by
      dsimp only [sR]; rw [angle_divParam hk, divAngle_succ_eq]; ring
    simpa [hval] using (hφ_cont.tendsto sR).mono_left nhdsWithin_le_nhds
  obtain ⟨htg, hd1, hd2, hX_cont, hX_mono⟩ := isTangencyGraph_of_param hs_lt hk hφ_bounds hκ_pos
    (continuous_curvature k₀ k).continuousOn hX_deriv hY_deriv
    (fun s _ ↦ (hasDerivAt_angle 0 k₀ k s).sub_const _) hX_left hX_right hY_left hφ_left hφ_right
  exact ⟨htg, fun x hx ↦ hd1 x (by rwa [openInterval_coe]),
    fun x hx ↦ hd2 x (by rwa [openInterval_coe]), hX_cont, hX_mono, hX_left, hX_right⟩

/-- When `0 < k` and `0 < k₀ ∨ i ≠ 0`, `fwdGraphFn k₀ k i` satisfies `IsTangencyGraph` on
`(0, bwdMaxY k₀ k i)`. -/
theorem isTangencyGraph_fwdGraphFn {k₀ k : ℝ} (hk : 0 < k) {i : Fin 4} (hi : 0 < k₀ ∨ i ≠ 0) :
    IsTangencyGraph (0 : WithBot ℝ) (bwdMaxY k₀ k i) (fwdGraphFn k₀ k i) := by
  rw [← WithBot.coe_zero]; exact (fwd_param_bundle hk hi).1

/-- Strict convexity of `fwdGraphFn k₀ k i` on `(0, bwdMaxY k₀ k i)` when `0 < k` and
`0 < k₀ ∨ i ≠ 0`. -/
theorem strictConvexOn_fwdGraphFn {k₀ k : ℝ} (hk : 0 < k) {i : Fin 4} (hi : 0 < k₀ ∨ i ≠ 0) :
    StrictConvexOn ℝ (Set.Ioo 0 (bwdMaxY k₀ k i)) (fwdGraphFn k₀ k i) := by
  rw [← openInterval_coe]; exact (fwd_param_bundle hk hi).1.strictConvexOn

/-- Graph property of `fwdGraphFn k₀ k i` along `(s_{iπ/2}, s_{(i+1)π/2})`. -/
theorem fwdGraphFn_evolute {k₀ k : ℝ} (hk : 0 < k) {i : Fin 4} (hi : 0 < k₀ ∨ i ≠ 0) {s : ℝ}
    (hs : s ∈ Set.Ioo (divParam k₀ k i.castSucc) (divParam k₀ k i.succ)) :
    fwdFrame k₀ k i (evolute 0 0 k₀ k s) 0 ∈ Set.Ioo 0 (bwdMaxY k₀ k i) ∧
      fwdGraphFn k₀ k i (fwdFrame k₀ k i (evolute 0 0 k₀ k s) 0) =
        fwdFrame k₀ k i (evolute 0 0 k₀ k s) 1 := by
  obtain ⟨_, _, _, hX_cont, hX_mono, hX_left, hX_right⟩ := fwd_param_bundle hk hi
  have hmem := param_mem_openInterval hX_mono hX_left hX_right hs
  have hinv := paramInv_apply_eq (strictMono_divParam hk (Fin.castSucc_lt_succ (i := i)))
    hX_cont hX_mono hX_left hX_right hs
  rw [openInterval_coe] at hmem; exact ⟨hmem, by simp only [fwdGraphFn, hinv]⟩

/-- First derivative `f'(x) = -cos θ(s) / sin θ(s)` of the forward-frame graph function of `Γ₂`
(`i = 1`) at `x = fwdFrame k₀ k 1 (evolute 0 0 k₀ k s) 0`. -/
theorem deriv_fwdGraphFn_one_evolute {k₀ k s : ℝ} (hk : 0 < k)
    (hs : s ∈ Set.Ioo (divParam k₀ k 1) (divParam k₀ k 2)) :
    deriv (fwdGraphFn k₀ k 1) (fwdFrame k₀ k 1 (evolute 0 0 k₀ k s) 0) =
      -Real.cos (angle 0 k₀ k s) / Real.sin (angle 0 k₀ k s) := by
  have hi : 0 < k₀ ∨ (1 : Fin 4) ≠ 0 := Or.inr (by decide)
  obtain ⟨_, hd1, _, hX_cont, hX_mono, hX_left, hX_right⟩ := fwd_param_bundle hk hi
  have hx := (fwdGraphFn_evolute hk hi hs).1
  have hinv := paramInv_apply_eq (strictMono_divParam hk (Fin.castSucc_lt_succ (i := 1)))
    hX_cont hX_mono hX_left hX_right hs
  rw [(hd1 _ hx).deriv, hinv, show (1 : Fin 4).castSucc = 1 from rfl, divAngle_one,
    Real.tan_eq_sin_div_cos, Real.sin_sub_pi_div_two, Real.cos_sub_pi_div_two]

/-- Second derivative `f''(x) = κ(s)^3 / (k * sin θ(s)^3)` of the forward-frame graph function of
`Γ₂` (`i = 1`) at `x = fwdFrame k₀ k 1 (evolute 0 0 k₀ k s) 0`. -/
theorem deriv_deriv_fwdGraphFn_one_evolute {k₀ k s : ℝ} (hk : 0 < k)
    (hs : s ∈ Set.Ioo (divParam k₀ k 1) (divParam k₀ k 2)) :
    deriv (deriv (fwdGraphFn k₀ k 1)) (fwdFrame k₀ k 1 (evolute 0 0 k₀ k s) 0) =
      curvature k₀ k s ^ 3 / (k * Real.sin (angle 0 k₀ k s) ^ 3) := by
  have hi : 0 < k₀ ∨ (1 : Fin 4) ≠ 0 := Or.inr (by decide)
  obtain ⟨_, _, hd2, hX_cont, hX_mono, hX_left, hX_right⟩ := fwd_param_bundle hk hi
  have hx := (fwdGraphFn_evolute hk hi hs).1
  have hinv := paramInv_apply_eq (strictMono_divParam hk (Fin.castSucc_lt_succ (i := 1)))
    hX_cont hX_mono hX_left hX_right hs
  rw [(hd2 _ hx).deriv, hinv, show (1 : Fin 4).castSucc = 1 from rfl, divAngle_one,
    Real.cos_sub_pi_div_two]

/-- Limiting origin affine frame `[O; (0, -1), (1, 0)]` for `Γ₁` when `k₀ = 0`. -/
noncomputable def limFwdFrame (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (-p 1) (p 0)

/-- Definitional unfolding of `limFwdFrame`. -/
theorem limFwdFrame_def (p : EuclideanSpace ℝ (Fin 2)) : limFwdFrame p = vec2 (-p 1) (p 0) := by rfl

@[simp] theorem limFwdFrame_apply_zero (p : EuclideanSpace ℝ (Fin 2)) :
    limFwdFrame p 0 = -p 1 := by rw [limFwdFrame_def, vec2_zero]

@[simp] theorem limFwdFrame_apply_one (p : EuclideanSpace ℝ (Fin 2)) :
    limFwdFrame p 1 = p 0 := by rw [limFwdFrame_def, vec2_one]

/-- Graph function representing `Γ₁` in `limFwdFrame` over `(-∞, -y_e(s_{π/2}))` when `k₀ = 0`. -/
noncomputable def limFwdGraphFn (k : ℝ) (x : ℝ) : ℝ :=
  evolute 0 0 0 k (paramInv 0 (divParam 0 k 1) (fun s ↦ -evolute 0 0 0 k s 1) x) 0

private lemma limFwd_param_bundle {k : ℝ} (hk : 0 < k) :
    let sR := divParam 0 k 1
    let X := fun s ↦ -evolute 0 0 0 k s 1
    IsTangencyGraph ⊥ (-evolute 0 0 0 k sR 1) (limFwdGraphFn k) ∧
      ContinuousOn X (Set.Ioo 0 sR) ∧
      StrictMonoOn X (Set.Ioo 0 sR) ∧
      Tendsto X (𝓝[>] 0) (leftLimFilter ⊥) ∧
      Tendsto X (𝓝[<] sR) (𝓝 (-evolute 0 0 0 k sR 1)) := by
  intro sR X
  have hs0 : divParam 0 k 0 = 0 := divParam_zero le_rfl
  have hs_lt : 0 < sR := by
    dsimp only [sR]; conv_lhs => rw [← hs0]
    exact strictMono_divParam hk (by decide : (0 : Fin 5) < 1)
  have hφ_bounds : ∀ s ∈ Set.Ioo 0 sR, 0 < angle 0 0 k s ∧ angle 0 0 k s < Real.pi / 2 :=
    fun s hs ↦ by
      have ha := angle_mem_Ioo_divAngle (k₀ := 0) hk 0
        (show s ∈ Set.Ioo (divParam 0 k 0) sR by rw [hs0]; exact hs)
      simpa using ha
  have hκ_pos : ∀ s ∈ Set.Ioo 0 sR, 0 < curvature 0 k s := fun s hs ↦
    curvature_pos_of_gt_left hk 0 (show divParam 0 k 0 < s by rw [hs0]; exact hs.1)
  have hX_deriv : ∀ s ∈ Set.Ioo 0 sR,
      HasDerivAt X ((k / curvature 0 k s ^ 2) * Real.cos (angle 0 0 k s)) s := fun s hs ↦
    ((hasDerivAt_eval 1 (hasDerivAt_evolute 0 0 0 k s (hκ_pos s hs).ne')).neg).congr_deriv (by simp)
  have hY_deriv : ∀ s ∈ Set.Ioo 0 sR,
      HasDerivAt (fun s ↦ evolute 0 0 0 k s 0)
        ((k / curvature 0 k s ^ 2) * Real.sin (angle 0 0 k s)) s := fun s hs ↦
    (hasDerivAt_eval 0 (hasDerivAt_evolute 0 0 0 k s (hκ_pos s hs).ne')).congr_deriv (by simp)
  have hX_left : Tendsto X (𝓝[>] 0) (leftLimFilter ⊥) :=
    tendsto_neg_atTop_atBot.comp (evolute_one_tendsto_atTop hk)
  have hX_right : Tendsto X (𝓝[<] sR) (𝓝 (-evolute 0 0 0 k sR 1)) := by
    have hκR : curvature 0 k sR ≠ 0 :=
      (curvature_pos_of_gt_left hk 0 (show divParam 0 k 0 < sR by rw [hs0]; exact hs_lt)).ne'
    have hc : ContinuousAt X sR :=
      ((continuous_eval 1).continuousAt.comp (continuousAt_evolute 0 0 0 k sR hκR)).neg
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hφ_left : Tendsto (angle 0 0 k) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_angle 0 0 k).tendsto 0).mono_left nhdsWithin_le_nhds
  have hφ_right : Tendsto (angle 0 0 k) (𝓝[<] sR) (𝓝 (Real.pi / 2)) := by
    have hval : angle 0 0 k sR = Real.pi / 2 := by
      dsimp only [sR]; rw [angle_divParam hk, divAngle_one]
    simpa [hval] using ((continuous_angle 0 0 k).tendsto sR).mono_left nhdsWithin_le_nhds
  obtain ⟨htg, _, _, hX_cont, hX_mono⟩ := isTangencyGraph_of_param hs_lt hk hφ_bounds hκ_pos
    (continuous_curvature 0 k).continuousOn hX_deriv hY_deriv
    (fun s _ ↦ hasDerivAt_angle 0 0 k s) hX_left hX_right
    (evolute_zero_tendsto_zero hk) hφ_left hφ_right
  exact ⟨htg, hX_cont, hX_mono, hX_left, hX_right⟩

/-- When `k₀ = 0` and `0 < k`, `limFwdGraphFn k` satisfies `IsTangencyGraph` with `b = ⊥` and
`a = -evolute 0 0 0 k (divParam 0 k 1) 1`. -/
theorem isTangencyGraph_limFwdGraphFn {k : ℝ} (hk : 0 < k) :
    IsTangencyGraph ⊥ (-evolute 0 0 0 k (divParam 0 k 1) 1) (limFwdGraphFn k) :=
  (limFwd_param_bundle hk).1

/-- Strict convexity of `limFwdGraphFn k` on `(-∞, -evolute 0 0 0 k (divParam 0 k 1) 1)`. -/
theorem strictConvexOn_limFwdGraphFn {k : ℝ} (hk : 0 < k) :
    StrictConvexOn ℝ (Set.Iio (-evolute 0 0 0 k (divParam 0 k 1) 1)) (limFwdGraphFn k) := by
  rw [← openInterval_bot]; exact (limFwd_param_bundle hk).1.strictConvexOn

/-- Graph property of `limFwdGraphFn k` in `limFwdFrame` along `(0, s_{π/2})`. -/
theorem limFwdGraphFn_evolute {k s : ℝ} (hk : 0 < k) (hs : s ∈ Set.Ioo 0 (divParam 0 k 1)) :
    limFwdFrame (evolute 0 0 0 k s) 0 < -evolute 0 0 0 k (divParam 0 k 1) 1 ∧
      limFwdGraphFn k (limFwdFrame (evolute 0 0 0 k s) 0) =
        limFwdFrame (evolute 0 0 0 k s) 1 := by
  obtain ⟨_, hX_cont, hX_mono, hX_left, hX_right⟩ := limFwd_param_bundle hk
  have hs0 : divParam 0 k 0 = 0 := divParam_zero le_rfl
  have hs_lt : 0 < divParam 0 k 1 := by
    conv_lhs => rw [← hs0]
    exact strictMono_divParam hk (by decide : (0 : Fin 5) < 1)
  have hmem := param_mem_openInterval hX_mono hX_left hX_right hs
  have hinv := paramInv_apply_eq hs_lt hX_cont hX_mono hX_left hX_right hs
  rw [openInterval_bot, mem_Iio, ← limFwdFrame_apply_zero] at hmem
  exact ⟨hmem, by simp only [limFwdGraphFn, limFwdFrame_apply_zero, limFwdFrame_apply_one, hinv]⟩

/-! ### 5. Segment Tangency Bijection and Table 1 Bounds -/

/-- Set of parameters in `segInterval k₀ k i` whose evolute tangent line passes through `q`. -/
noncomputable def segTangentParams (k₀ k : ℝ) (i : Fin 4) (q : EuclideanSpace ℝ (Fin 2)) :
    Set ℝ :=
  {s ∈ segInterval k₀ k i | onEvoluteTangent 0 0 k₀ k s q}

/-- Definitional unfolding of `segTangentParams`. -/
theorem segTangentParams_def (k₀ k : ℝ) (i : Fin 4) (q : EuclideanSpace ℝ (Fin 2)) :
    segTangentParams k₀ k i q = {s ∈ segInterval k₀ k i | onEvoluteTangent 0 0 k₀ k s q} := by rfl

@[simp]
theorem mem_segTangentParams_iff {k₀ k s : ℝ} {i : Fin 4} {q : EuclideanSpace ℝ (Fin 2)} :
    s ∈ segTangentParams k₀ k i q ↔ s ∈ segInterval k₀ k i ∧ onEvoluteTangent 0 0 k₀ k s q := by
  rfl

/-- `segTangentParams k₀ k i q` is finite whenever `0 ≤ k₀` and `0 < k`. -/
theorem segTangentParams_finite {k₀ k : ℝ} (hk₀ : 0 ≤ k₀) (hk : 0 < k) (i : Fin 4)
    (q : EuclideanSpace ℝ (Fin 2)) : (segTangentParams k₀ k i q).Finite := by
  refine (finite_stationarySet 0 q 0 k₀ k (sTwoPi k₀ k) hk.ne').subset fun s hs ↦ ?_
  rw [mem_segTangentParams_iff, onEvoluteTangent_iff_sqDistDeriv_eq_zero] at hs
  rw [mem_stationarySet_iff, ← iUnion_segInterval hk₀ hk]
  exact ⟨Set.mem_iUnion.mpr ⟨i, hs.1⟩, hs.2⟩

private lemma onEvoluteTangent_iff_inner_eq_zero {k₀ k s : ℝ} (hκ : curvature k₀ k s ≠ 0)
    (q : EuclideanSpace ℝ (Fin 2)) :
    onEvoluteTangent 0 0 k₀ k s q ↔
      ⟪q - evolute 0 0 k₀ k s, unitTan (angle 0 k₀ k s)⟫_ℝ = 0 := by
  rw [onEvoluteTangent_def, ite_eq_left_iff.mpr fun h ↦ absurd hκ h]
  refine ⟨?_, fun h0 ↦ ⟨⟪q - evolute 0 0 k₀ k s, unitNorm (angle 0 k₀ k s)⟫_ℝ, ?_⟩⟩
  · rintro ⟨t, rfl⟩
    rw [add_sub_cancel_left, real_inner_smul_left, inner_unitNorm_unitTan, mul_zero]
  · have hexp := eq_inner_unitTan_smul_add_inner_unitNorm_smul
      (q - evolute 0 0 k₀ k s) (angle 0 k₀ k s)
    rw [h0, zero_smul, zero_add] at hexp; rw [← hexp]; abel

private lemma bwdFrame_sub_decomp (k₀ k : ℝ) (i : Fin 4) (q r : EuclideanSpace ℝ (Fin 2)) :
    q - r =
      (bwdFrame k₀ k i q 0 - bwdFrame k₀ k i r 0) • unitNorm (divAngle i.succ) +
        (bwdFrame k₀ k i q 1 - bwdFrame k₀ k i r 1) • unitTan (divAngle i.succ) := by
  have hexp := eq_inner_unitTan_smul_add_inner_unitNorm_smul (q - r) (divAngle i.succ)
  have hsub : q - r = (q - evolute 0 0 k₀ k (divParam k₀ k i.succ)) -
      (r - evolute 0 0 k₀ k (divParam k₀ k i.succ)) := by abel
  conv_lhs => rw [hexp]
  simp only [bwdFrame_def, vec2_zero, vec2_one, hsub, inner_sub_left]; abel

/-- Exact equality between the number of evolute tangents on `segInterval k₀ k i` through `q` and
the number of graph tangent lines of `bwdGraphFn k₀ k i` through `bwdFrame k₀ k i q`. -/
theorem segTangentParams_ncard_eq {k₀ k : ℝ} (hk₀ : 0 ≤ k₀) (hk : 0 < k) (i : Fin 4)
    (q : EuclideanSpace ℝ (Fin 2)) :
    (segTangentParams k₀ k i q).ncard =
      (tangentLinesThrough (0 : WithBot ℝ) (bwdMaxX k₀ k i) (bwdGraphFn k₀ k i)
        (bwdFrame k₀ k i q)).ncard := by
  rw [← WithBot.coe_zero]
  let sL := divParam k₀ k i.castSucc; let sR := divParam k₀ k i.succ
  set M := bwdMaxX k₀ k i; set f := bwdGraphFn k₀ k i; set p := bwdFrame k₀ k i q
  have hs_lt : sL < sR := strictMono_divParam hk (Fin.castSucc_lt_succ (i := i))
  obtain ⟨hf, hd1, _, hX_cont, hX_mono, hX_left, hX_right⟩ := bwd_param_bundle hk₀ hk i
  let Φ : ℝ → Set (EuclideanSpace ℝ (Fin 2)) := fun s ↦
    if s = sR then horizTangentLine
    else if s = sL then vertTangentLine M
    else graphTangentLine f (bwdFrame k₀ k i (evolute 0 0 k₀ k s) 0)
  have hΦ_R : Φ sR = horizTangentLine := by simp [Φ]
  have hΦ_L : Φ sL = vertTangentLine M := by simp [Φ, hs_lt.ne]
  have hΦ_oo : ∀ {s}, s ∈ Set.Ioo sL sR →
      Φ s = graphTangentLine f (bwdFrame k₀ k i (evolute 0 0 k₀ k s) 0) := fun hs ↦ by
    simp [Φ, hs.1.ne', hs.2.ne]
  have hR_iff : onEvoluteTangent 0 0 k₀ k sR q ↔ p ∈ horizTangentLine := by
    rw [onEvoluteTangent_iff_inner_eq_zero (curvature_pos_of_gt_left hk i hs_lt).ne',
      angle_divParam hk, mem_horizTangentLine_iff]
    simp only [p, bwdFrame_def, vec2_one, sR]
  have hL_iff : onEvoluteTangent 0 0 k₀ k sL q ↔ p ∈ vertTangentLine M := by
    rw [mem_vertTangentLine_iff]
    by_cases hi : 0 < k₀ ∨ i ≠ 0
    · rw [onEvoluteTangent_iff_inner_eq_zero (curvature_left_pos hk hi).ne', angle_divParam hk,
        show unitTan (divAngle i.castSucc) = -unitNorm (divAngle i.succ) from by
          rw [unitNorm_divAngle_succ, neg_neg],
        inner_neg_right, neg_eq_zero,
        show q - evolute 0 0 k₀ k sL =
          (q - evolute 0 0 k₀ k sR) - (evolute 0 0 k₀ k sL - evolute 0 0 k₀ k sR) by abel,
        inner_sub_left, sub_eq_zero]
      have hp0_eq : p 0 = ⟪q - evolute 0 0 k₀ k sR, unitNorm (divAngle i.succ)⟫_ℝ := by
        simp only [p, bwdFrame_def, vec2_zero, sR]
      have hM_eq : M = ⟪evolute 0 0 k₀ k sL - evolute 0 0 k₀ k sR,
          unitNorm (divAngle i.succ)⟫_ℝ := by
        dsimp only [M, sL, sR]; rw [← bwdFrame_left_zero_eq hk₀ hi, bwdFrame_def, vec2_zero]
      rw [← hp0_eq, ← hM_eq]
    · push Not at hi
      have hk0 : k₀ = 0 := le_antisymm hi.1 hk₀; have hi0 : i = 0 := hi.2; subst hk0 hi0
      have hsL0 : sL = 0 := by
        dsimp only [sL]; rw [show (0 : Fin 4).castSucc = 0 from rfl, divParam_zero le_rfl]
      have hκ0 : ¬ curvature 0 k 0 ≠ 0 := by simp [curvature_def]
      rw [hsL0, onEvoluteTangent_def, ite_eq_right_iff.mpr fun h ↦ absurd h hκ0]
      simp only [point_zero, angle_zero, unitNorm_zero, zero_add]
      have hp0 : p 0 = M - q 0 := by dsimp only [p, M]; rw [bwdMaxX_zero, bwdFrame_zero, vec2_zero]
      rw [hp0]; refine ⟨by rintro ⟨t, rfl⟩; simp, fun h ↦ ⟨q 1, ?_⟩⟩
      conv_lhs => rw [← vec2_eta q]
      rw [show q 0 = 0 by linarith, vec2_smul, mul_zero, mul_one]
  have hIoo_iff : ∀ s ∈ Set.Ioo sL sR,
      onEvoluteTangent 0 0 k₀ k s q ↔
        p ∈ graphTangentLine f (bwdFrame k₀ k i (evolute 0 0 k₀ k s) 0) := by
    intro s hs
    have hκ : curvature k₀ k s ≠ 0 := (curvature_pos_of_gt_left hk i hs.1).ne'
    obtain ⟨hx_mem, hfx⟩ := bwdGraphFn_evolute hk₀ hk i hs
    set x₀ := bwdFrame k₀ k i (evolute 0 0 k₀ k s) 0
    have hinv : -paramInv (-sR) (-sL)
        (fun u ↦ bwdFrame k₀ k i (evolute 0 0 k₀ k (-u)) 0) x₀ = s := by
      have h := paramInv_apply_eq (neg_lt_neg hs_lt) hX_cont hX_mono hX_left hX_right
        (show -s ∈ Set.Ioo (-sR) (-sL) from ⟨neg_lt_neg hs.2, neg_lt_neg hs.1⟩)
      simp only [neg_neg] at h; rw [h, neg_neg]
    have hdf : deriv f x₀ = Real.tan (divAngle i.succ - angle 0 k₀ k s) := by
      have h := (hd1 x₀ hx_mem).deriv; rw [hinv] at h; exact h
    have ha := angle_mem_Ioo_divAngle hk i hs; have hsucc := divAngle_succ_eq i
    set φ := divAngle i.succ - angle 0 k₀ k s
    have hcos_pos : 0 < Real.cos φ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [ha.2, Real.pi_pos], by linarith [ha.1]⟩
    have hdecomp := bwdFrame_sub_decomp k₀ k i q (evolute 0 0 k₀ k s); rw [← hfx] at hdecomp
    have hinner : ⟪q - evolute 0 0 k₀ k s, unitTan (angle 0 k₀ k s)⟫_ℝ =
        -(p 0 - x₀) * Real.sin φ + (p 1 - f x₀) * Real.cos φ := by
      rw [hdecomp, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        inner_unitNorm_unitTan']
      have hTT : ⟪unitTan (divAngle i.succ), unitTan (angle 0 k₀ k s)⟫_ℝ = Real.cos φ := by
        rw [unitTan_def, unitTan_def, inner_vec2, ← Real.cos_sub]
      rw [hTT, show angle 0 k₀ k s - divAngle i.succ = -φ by ring, Real.sin_neg]; ring
    rw [onEvoluteTangent_iff_inner_eq_zero hκ, hinner, mem_graphTangentLine_iff, hdf,
      Real.tan_eq_sin_div_cos]
    refine ⟨fun h0 ↦ ?_, fun hp1 ↦ ?_⟩
    · have h2 := congrArg (· / Real.cos φ)
        (show (p 1 - f x₀) * Real.cos φ = (p 0 - x₀) * Real.sin φ by linarith)
      rw [mul_div_cancel_right₀ _ hcos_pos.ne'] at h2
      linarith [show (p 0 - x₀) * Real.sin φ / Real.cos φ =
        Real.sin φ / Real.cos φ * (p 0 - x₀) by ring]
    · rw [show p 1 - f x₀ = Real.sin φ / Real.cos φ * (p 0 - x₀) by linarith]
      field_simp [hcos_pos.ne']; ring
  refine Set.BijOn.ncard_eq (f := Φ) ⟨fun s hs ↦ ?_, fun s₁ hs₁ s₂ hs₂ heq ↦ ?_, fun L hL ↦ ?_⟩
  · rw [mem_segTangentParams_iff, mem_segInterval_iff] at hs
    by_cases hsR : s = sR
    · subst hsR; rw [hΦ_R, mem_tangentLinesThrough_iff]
      exact ⟨hR_iff.mp hs.2, Or.inl ⟨WithBot.coe_ne_bot, rfl⟩⟩
    · by_cases hsL : s = sL
      · subst hsL; rw [hΦ_L, mem_tangentLinesThrough_iff]
        exact ⟨hL_iff.mp hs.2, Or.inr (Or.inl rfl)⟩
      · have hs_oo : s ∈ Set.Ioo sL sR :=
          ⟨lt_of_le_of_ne hs.1.1 (Ne.symm hsL), lt_of_le_of_ne hs.1.2 hsR⟩
        rw [hΦ_oo hs_oo, mem_tangentLinesThrough_iff]
        exact ⟨(hIoo_iff s hs_oo).mp hs.2, Or.inr (Or.inr
          ⟨_, by rw [openInterval_coe]; exact (bwdGraphFn_evolute hk₀ hk i hs_oo).1, rfl⟩)⟩
  · rw [mem_segTangentParams_iff, mem_segInterval_iff] at hs₁ hs₂
    have hcase : ∀ t : ℝ, sL ≤ t → t ≤ sR → t ≠ sR → t ≠ sL → t ∈ Set.Ioo sL sR :=
      fun t h1 h2 hR hL ↦ ⟨lt_of_le_of_ne h1 (Ne.symm hL), lt_of_le_of_ne h2 hR⟩
    by_cases h1R : s₁ = sR <;> by_cases h2R : s₂ = sR
    · exact h1R.trans h2R.symm
    · by_cases h2L : s₂ = sL
      · rw [h1R, h2L, hΦ_R, hΦ_L] at heq; exact False.elim (horiz_ne_vert M heq)
      · have hs₂_oo := hcase s₂ hs₂.1.1 hs₂.1.2 h2R h2L
        rw [h1R, hΦ_R, hΦ_oo hs₂_oo] at heq
        exact False.elim (graphTangentLine_ne_horiz hf
          (by rw [openInterval_coe]; exact (bwdGraphFn_evolute hk₀ hk i hs₂_oo).1) heq.symm)
    · by_cases h1L : s₁ = sL
      · rw [h1L, h2R, hΦ_L, hΦ_R] at heq; exact False.elim (horiz_ne_vert M heq.symm)
      · have hs₁_oo := hcase s₁ hs₁.1.1 hs₁.1.2 h1R h1L
        rw [h2R, hΦ_oo hs₁_oo, hΦ_R] at heq
        exact False.elim (graphTangentLine_ne_horiz hf
          (by rw [openInterval_coe]; exact (bwdGraphFn_evolute hk₀ hk i hs₁_oo).1) heq)
    · by_cases h1L : s₁ = sL <;> by_cases h2L : s₂ = sL
      · exact h1L.trans h2L.symm
      · have hs₂_oo := hcase s₂ hs₂.1.1 hs₂.1.2 h2R h2L
        rw [h1L, hΦ_L, hΦ_oo hs₂_oo] at heq
        exact False.elim (graphTangentLine_ne_vert M _ f heq.symm)
      · have hs₁_oo := hcase s₁ hs₁.1.1 hs₁.1.2 h1R h1L
        rw [h2L, hΦ_oo hs₁_oo, hΦ_L] at heq
        exact False.elim (graphTangentLine_ne_vert M _ f heq)
      · have hs₁_oo := hcase s₁ hs₁.1.1 hs₁.1.2 h1R h1L
        have hs₂_oo := hcase s₂ hs₂.1.1 hs₂.1.2 h2R h2L
        rw [hΦ_oo hs₁_oo, hΦ_oo hs₂_oo] at heq
        have hxeq := graphTangentLine_injOn hf
          (by rw [openInterval_coe]; exact (bwdGraphFn_evolute hk₀ hk i hs₁_oo).1)
          (by rw [openInterval_coe]; exact (bwdGraphFn_evolute hk₀ hk i hs₂_oo).1) heq
        have hu := hX_mono.injOn
          (show -s₁ ∈ Set.Ioo (-sR) (-sL) from ⟨neg_lt_neg hs₁_oo.2, neg_lt_neg hs₁_oo.1⟩)
          (show -s₂ ∈ Set.Ioo (-sR) (-sL) from ⟨neg_lt_neg hs₂_oo.2, neg_lt_neg hs₂_oo.1⟩)
          (by simpa using hxeq)
        linarith
  · rw [mem_tangentLinesThrough_iff] at hL
    rcases hL with ⟨hpL, (⟨_, rfl⟩ | rfl | ⟨x₀, hx₀, rfl⟩)⟩
    · exact ⟨sR, mem_segTangentParams_iff.mpr ⟨⟨hs_lt.le, le_rfl⟩, hR_iff.mpr hpL⟩, hΦ_R⟩
    · exact ⟨sL, mem_segTangentParams_iff.mpr ⟨⟨le_rfl, hs_lt.le⟩, hL_iff.mpr hpL⟩, hΦ_L⟩
    · obtain ⟨hu₀, hXu₀⟩ := paramInv_spec (neg_lt_neg hs_lt) hX_cont hX_left hX_right hx₀
      set s₀ := -paramInv (-sR) (-sL)
        (fun u ↦ bwdFrame k₀ k i (evolute 0 0 k₀ k (-u)) 0) x₀
      have hs₀ : s₀ ∈ Set.Ioo sL sR := ⟨by linarith [hu₀.2], by linarith [hu₀.1]⟩
      have hx_s₀ : bwdFrame k₀ k i (evolute 0 0 k₀ k s₀) 0 = x₀ := by simpa [s₀] using hXu₀
      exact ⟨s₀, mem_segTangentParams_iff.mpr ⟨⟨hs₀.1.le, hs₀.2.le⟩,
        (hIoo_iff s₀ hs₀).mpr (by rwa [hx_s₀])⟩, by rw [hΦ_oo hs₀, hx_s₀]⟩

/-- For any `IsTangencyGraph b a f`, if `a < p 0` and `0 < p 1`, at most one tangent line passes
through `p`. -/
theorem tangentLines_ncard_le_one_of_x_gt_and_y_pos {b : WithBot ℝ} {a : ℝ} {f : ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} (hf : IsTangencyGraph b a f) (hpx : a < p 0)
    (hpy : 0 < p 1) : (tangentLinesThrough b a f p).ncard ≤ 1 := by
  have hsub : (tangentLinesThrough b a f p).Subsingleton := by
    intro L₁ hL₁ L₂ hL₂; rw [mem_tangentLinesThrough_iff] at hL₁ hL₂
    rcases hL₁ with ⟨hp₁, (⟨_, rfl⟩ | rfl | ⟨x₁, hx₁, rfl⟩)⟩
    · simp only [mem_horizTangentLine_iff] at hp₁; linarith
    · simp only [mem_vertTangentLine_iff] at hp₁; linarith
    · rcases hL₂ with ⟨hp₂, (⟨_, rfl⟩ | rfl | ⟨x₂, hx₂, rfl⟩)⟩
      · simp only [mem_horizTangentLine_iff] at hp₂; linarith
      · simp only [mem_vertTangentLine_iff] at hp₂; linarith
      · suffices h_eq : x₁ = x₂ by subst h_eq; rfl
        by_contra hne
        wlog hlt : x₁ < x₂ generalizing x₁ x₂
        · exact this x₂ hx₂ hp₂ x₁ hx₁ hp₁ (Ne.symm hne) ((lt_or_gt_of_ne hne).resolve_left hlt)
        simp only [mem_graphTangentLine_iff] at hp₁ hp₂
        have h1 := tangent_strict_ineq hf hx₁ hx₂ hlt.ne
        have h2 := mul_lt_mul_of_pos_right (hf.strictMonoOn_deriv hx₁ hx₂ hlt)
          (sub_pos.mpr ((mem_openInterval_iff.mp hx₂).2.trans hpx))
        linarith
  exact (Set.ncard_le_one hsub.finite).mpr hsub

/-- Segmentwise tangency upper bound `u_i(q) ∈ {0, 1, 2}` induced by `bwdFrame k₀ k i`. -/
noncomputable def segBound (k₀ k : ℝ) (i : Fin 4) (q : EuclideanSpace ℝ (Fin 2)) : ℕ :=
  let p := bwdFrame k₀ k i q; let M := bwdMaxX k₀ k i; let f := bwdGraphFn k₀ k i
  if (p 0 < M ∧ convexExtension 0 f (p 0) < p 1) ∨ (M < p 0 ∧ p 1 < 0) then 0
  else if (0 < p 0 ∧ p 0 < M ∧ 0 ≤ p 1 ∧ p 1 < f (p 0)) ∨
      (p 0 = M ∧ 0 ≤ p 1 ∧ (i = 0 ∧ k₀ = 0 ∨ p 1 < bwdMaxY k₀ k i)) then 2
  else 1

/-- Definitional unfolding of `segBound`. -/
theorem segBound_def (k₀ k : ℝ) (i : Fin 4) (q : EuclideanSpace ℝ (Fin 2)) :
    segBound k₀ k i q =
      let p := bwdFrame k₀ k i q; let M := bwdMaxX k₀ k i; let f := bwdGraphFn k₀ k i
      if (p 0 < M ∧ convexExtension 0 f (p 0) < p 1) ∨ (M < p 0 ∧ p 1 < 0) then 0
      else if (0 < p 0 ∧ p 0 < M ∧ 0 ≤ p 1 ∧ p 1 < f (p 0)) ∨
          (p 0 = M ∧ 0 ≤ p 1 ∧ (i = 0 ∧ k₀ = 0 ∨ p 1 < bwdMaxY k₀ k i)) then 2
      else 1 := by rfl

/-- `segBound k₀ k i q` never exceeds `2`. -/
theorem segBound_le_two (k₀ k : ℝ) (i : Fin 4) (q : EuclideanSpace ℝ (Fin 2)) :
    segBound k₀ k i q ≤ 2 := by rw [segBound_def]; dsimp only; split_ifs <;> omega

/-- Every evolute segment has at most `segBound k₀ k i q` tangents passing through `q`. -/
theorem segTangentParams_ncard_le_segBound {k₀ k : ℝ} (hk₀ : 0 ≤ k₀) (hk : 0 < k) (i : Fin 4)
    (q : EuclideanSpace ℝ (Fin 2)) :
    (segTangentParams k₀ k i q).ncard ≤ segBound k₀ k i q := by
  rw [segTangentParams_ncard_eq hk₀ hk i q, ← WithBot.coe_zero, segBound_def]
  set p := bwdFrame k₀ k i q; set M := bwdMaxX k₀ k i; set f := bwdGraphFn k₀ k i
  have hf : IsTangencyGraph ((0 : ℝ) : WithBot ℝ) M f := (bwd_param_bundle hk₀ hk i).1
  have hM_pos : 0 < M := bwdMaxX_pos hk₀ hk i
  have hhi : ¬ (i = 0 ∧ k₀ = 0) → 0 < k₀ ∨ i ≠ 0 := fun h00 ↦ by
    by_cases hi0 : i = 0
    · exact Or.inl (lt_of_le_of_ne hk₀ fun h ↦ h00 ⟨hi0, h.symm⟩)
    · exact Or.inr hi0
  dsimp only; split_ifs with h0 h2
  · rcases h0 with ⟨hp0, hp1⟩ | ⟨hp0, hp1⟩
    · rw [tangentLines_eq_empty_of_lt_a_above_ext hf hp0 hp1, Set.ncard_empty]
    · rw [tangentLines_eq_empty_of_x_gt_and_y_neg hf hp0 hp1, Set.ncard_empty]
  · exact tangentLines_ncard_le_two hf
  · rcases lt_trichotomy (p 1) 0 with hp1_neg | hp1_zero | hp1_pos
    · exact tangentLines_ncard_le_one_of_y_neg hf hp1_neg
    · rcases le_or_gt (p 0) 0 with hp0_le | hp0_pos
      · exact tangentLines_ncard_le_one_of_y_zero hf hp1_zero (Or.inl ⟨0, rfl, hp0_le⟩)
      · rcases lt_trichotomy (p 0) M with hp0_lt | hp0_eq | hp0_gt
        · have hfp_pos : 0 < f (p 0) := hf.pos (by rw [openInterval_coe]; exact ⟨hp0_pos, hp0_lt⟩)
          exact False.elim (h2 (Or.inl ⟨hp0_pos, hp0_lt, hp1_zero.symm.le, hp1_zero ▸ hfp_pos⟩))
        · by_cases h00 : i = 0 ∧ k₀ = 0
          · exact False.elim (h2 (Or.inr ⟨hp0_eq, hp1_zero.symm.le, Or.inl h00⟩))
          · exact False.elim (h2 (Or.inr ⟨hp0_eq, hp1_zero.symm.le,
              Or.inr (hp1_zero ▸ bwdMaxY_pos hk (hhi h00))⟩))
        · exact tangentLines_ncard_le_one_of_y_zero hf hp1_zero (Or.inr hp0_gt)
    · rcases le_or_gt (p 0) 0 with hp0_le | hp0_pos
      · exact False.elim (h0 (Or.inl ⟨hp0_le.trans_lt hM_pos,
          by rwa [convexExtension_of_le f hp0_le]⟩))
      · rcases lt_trichotomy (p 0) M with hp0_lt | hp0_eq | hp0_gt
        · have hp1_le : p 1 ≤ f (p 0) := by
            by_contra! hgt; exact h0 (Or.inl ⟨hp0_lt, by rwa [convexExtension_of_lt f hp0_pos]⟩)
          have hp1_ge : f (p 0) ≤ p 1 := by
            by_contra! hlt; exact h2 (Or.inl ⟨hp0_pos, hp0_lt, hp1_pos.le, hlt⟩)
          have hp_eq : p = vec2 (p 0) (f (p 0)) := by rw [← le_antisymm hp1_le hp1_ge, vec2_eta]
          rw [hp_eq, tangentLines_ncard_eq_one_on_graph hf
            (by rw [openInterval_coe]; exact ⟨hp0_pos, hp0_lt⟩)]
        · have hnot00 : ¬ (i = 0 ∧ k₀ = 0) := fun h00 ↦
            h2 (Or.inr ⟨hp0_eq, hp1_pos.le, Or.inl h00⟩)
          have hp1_ge : bwdMaxY k₀ k i ≤ p 1 := by
            by_contra! hlt; exact h2 (Or.inr ⟨hp0_eq, hp1_pos.le, Or.inr hlt⟩)
          exact tangentLines_ncard_le_one_of_x_eq_a_ge hf
            (tendsto_bwdGraphFn_right hk₀ hk (hhi hnot00)) hp0_eq hp1_ge
        · exact tangentLines_ncard_le_one_of_x_gt_and_y_pos hf hp0_gt hp1_pos

end Papers.arxiv_2609_10179
