module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gang Meng, Yuzhou Tian, Bing Xie, Meirong
   Zhang, "Characterization of Maximizers for Sums of the First Two Eigenvalues of
   Sturm-Liouville Operators", arXiv:2603.06019, https://arxiv.org/abs/2603.06019v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2603_06019/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Connected.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.Monotone

/-!
# Finite-Component and Piecewise-Smooth Partition of the Critical Limit

Formalization of the Rolle/MVT gap-exclusion argument proving that the coincidence set
`I₁ = {t ∈ [0, 1] | y(t)^2 + z(t)^2 = 1}` cannot admit infinitely many disjoint open gaps,
hence has finitely many connected components and induces a finite partition of `[0, 1]` on which
the maximizing potential `\check{q}_r` is piecewise `0` or `C^\infty`, from `arXiv:2603.06019`.

## Main declarations

* `Papers.arxiv_2603_06019.not_infinite_disjoint_gaps_of_criticalLimit`
* `Papers.arxiv_2603_06019.exists_partition_of_criticalLimit`
* `Papers.arxiv_2603_06019.finite_connectedComponents_of_criticalLimit`
* `Papers.arxiv_2603_06019.piecewise_smooth_partition_of_criticalLimit`
* `Papers.arxiv_2603_06019.piecewise_contDiffOn_partition_of_criticalLimit`
* `Papers.arxiv_2603_06019.criticalLimit_sin_partition_witness`

## Source correspondence

* `sum-max-v1.tex`: `I₀`, `I₁` decomposition (lines 803–813),
  `\label{cst}` (line 818), `\label{smty}` (line 840), `\label{M21}` piecewise smoothness
  (line 337).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff

namespace Papers.arxiv_2603_06019

private lemma strictMonoOn_Icc_of_pos {f f' : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t) (hp : ∀ t ∈ Ioo a b, 0 < f' t) :
    StrictMonoOn f (Icc a b) := strictMonoOn_of_hasDerivWithinAt_pos (f' := f') (convex_Icc a b) hf
  (fun _ ht ↦ by rw [interior_Icc] at ht; exact (hd _ ht).hasDerivWithinAt)
  fun _ ht ↦ by rw [interior_Icc] at ht; exact hp _ ht

private lemma strictAntiOn_Icc_of_neg {f f' : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t) (hn : ∀ t ∈ Ioo a b, f' t < 0) :
    StrictAntiOn f (Icc a b) := strictAntiOn_of_hasDerivWithinAt_neg (f' := f') (convex_Icc a b) hf
  (fun _ ht ↦ by rw [interior_Icc] at ht; exact (hd _ ht).hasDerivWithinAt)
  fun _ ht ↦ by rw [interior_Icc] at ht; exact hn _ ht

private lemma mem_Ioo_of_mem_I₁ {y z : ℝ → ℝ}
    (hu_zero : y 0 ^ 2 + z 0 ^ 2 = 0 ∧ y 1 ^ 2 + z 1 ^ 2 = 0)
    {t : ℝ} (ht : t ∈ {s ∈ Icc (0 : ℝ) 1 | y s ^ 2 + z s ^ 2 = 1}) : t ∈ Ioo (0 : ℝ) 1 :=
  ⟨lt_of_le_of_ne ht.1.1 (fun h0 ↦ by subst h0; linarith [ht.2, hu_zero.1]),
    lt_of_le_of_ne ht.1.2 (fun h1 ↦ by subst h1; linarith [ht.2, hu_zero.2])⟩

private lemma gap_endpoints_deriv_u_zero {y z y' z' : ℝ → ℝ}
    (hy_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt y (y' t) (Icc 0 1) t)
    (hz_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt z (z' t) (Icc 0 1) t)
    (hu_le : ∀ t ∈ Icc (0 : ℝ) 1, y t ^ 2 + z t ^ 2 ≤ 1)
    {t : ℝ} (ht_Ioo : t ∈ Ioo (0 : ℝ) 1) (ht_one : y t ^ 2 + z t ^ 2 = 1) :
    2 * y t * y' t + 2 * z t * z' t = 0 := by
  have hn := Icc_mem_nhds ht_Ioo.1 ht_Ioo.2
  have hu_at : HasDerivAt (fun s ↦ y s ^ 2 + z s ^ 2) (2 * y t * y' t + 2 * z t * z' t) t := by
    convert ((hy_deriv t (Ioo_subset_Icc_self ht_Ioo)).hasDerivAt hn |>.pow 2).add
      ((hz_deriv t (Ioo_subset_Icc_self ht_Ioo)).hasDerivAt hn |>.pow 2) using 1; ring
  exact IsLocalMax.hasDerivAt_eq_zero (Filter.eventually_of_mem hn fun s hs ↦
    show y s ^ 2 + z s ^ 2 ≤ y t ^ 2 + z t ^ 2 by rw [ht_one]; exact hu_le s hs) hu_at

private lemma gap_rolle_h_zero {a b ξ η c d : ℝ} {y z y' z' : ℝ → ℝ}
    (hy_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt y (y' t) (Icc 0 1) t)
    (hz_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt z (z' t) (Icc 0 1) t)
    (hy'_cont : ContinuousOn y' (Icc 0 1)) (hz'_cont : ContinuousOn z' (Icc 0 1))
    (hu_le : ∀ t ∈ Icc (0 : ℝ) 1, y t ^ 2 + z t ^ 2 ≤ 1)
    (henergy : ∀ t ∈ Icc (0 : ℝ) 1, y' t ^ 2 + z' t ^ 2 + ξ * y t ^ 2 + η * z t ^ 2 = a ^ 2 + b ^ 2)
    (hy_ode : ∀ t ∈ Ioo (0 : ℝ) 1, y t ^ 2 + z t ^ 2 < 1 → HasDerivAt y' (-ξ * y t) t)
    (hz_ode : ∀ t ∈ Ioo (0 : ℝ) 1, y t ^ 2 + z t ^ 2 < 1 → HasDerivAt z' (-η * z t) t)
    (hcd : c < d) (hc : c ∈ {t ∈ Icc (0 : ℝ) 1 | y t ^ 2 + z t ^ 2 = 1})
    (hd : d ∈ {t ∈ Icc (0 : ℝ) 1 | y t ^ 2 + z t ^ 2 = 1})
    (hu_zero : y 0 ^ 2 + z 0 ^ 2 = 0 ∧ y 1 ^ 2 + z 1 ^ 2 = 0)
    (hgap : Ioo c d ⊆ {t ∈ Ioo (0 : ℝ) 1 | y t ^ 2 + z t ^ 2 < 1}) :
    let h := fun t ↦ 2 * (a ^ 2 + b ^ 2) - 4 * ξ * y t ^ 2 - 4 * η * z t ^ 2
    (h c ≤ 0 ∧ h d ≤ 0) ∧ ∃ s ∈ Ioo c d, h s = 0 := by
  intro h
  have hy_c : ContinuousOn y (Icc 0 1) := fun t ht ↦ (hy_deriv t ht).continuousWithinAt
  have hz_c : ContinuousOn z (Icc 0 1) := fun t ht ↦ (hz_deriv t ht).continuousWithinAt
  have hsub : Icc c d ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hc.1.1 hd.1.2
  let u : ℝ → ℝ := fun t ↦ y t ^ 2 + z t ^ 2
  let u' : ℝ → ℝ := fun t ↦ 2 * y t * y' t + 2 * z t * z' t
  have hu'_c : ContinuousOn u' (Icc c d) := (((continuousOn_const.mul (hy_c.mono hsub)).mul
    (hy'_cont.mono hsub)).add ((continuousOn_const.mul (hz_c.mono hsub)).mul (hz'_cont.mono hsub)))
  have hu_c : ContinuousOn u (Icc c d) := ((hy_c.pow 2).add (hz_c.pow 2)).mono hsub
  have hu_d : ∀ t ∈ Ioo c d, HasDerivAt u (u' t) t := fun t ht ↦ by
    have hn := Icc_mem_nhds (hgap ht).1.1 (hgap ht).1.2
    convert ((hy_deriv t (Ioo_subset_Icc_self (hgap ht).1)).hasDerivAt hn |>.pow 2).add
      ((hz_deriv t (Ioo_subset_Icc_self (hgap ht).1)).hasDerivAt hn |>.pow 2) using 1; ring
  have hu'_d : ∀ t ∈ Ioo c d, HasDerivAt u' (h t) t := fun t ht ↦ by
    have hmem := hgap ht; have hn := Icc_mem_nhds hmem.1.1 hmem.1.2
    refine ((((hy_deriv t (Ioo_subset_Icc_self hmem.1)).hasDerivAt hn |>.const_mul 2).mul
      (hy_ode t hmem.1 hmem.2)).add (((hz_deriv t (Ioo_subset_Icc_self hmem.1)).hasDerivAt hn
      |>.const_mul 2).mul (hz_ode t hmem.1 hmem.2))).congr_deriv ?_
    have he := henergy t (Ioo_subset_Icc_self hmem.1)
    dsimp only [h]; linarith [show 2 * y' t * y' t + 2 * y t * (-ξ * y t) +
      (2 * z' t * z' t + 2 * z t * (-η * z t)) =
      2 * (y' t ^ 2 + z' t ^ 2) - 2 * ξ * y t ^ 2 - 2 * η * z t ^ 2 by ring]
  have huc' := gap_endpoints_deriv_u_zero hy_deriv hz_deriv hu_le
    (mem_Ioo_of_mem_I₁ hu_zero hc) hc.2
  have hud' := gap_endpoints_deriv_u_zero hy_deriv hz_deriv hu_le
    (mem_Ioo_of_mem_I₁ hu_zero hd) hd.2
  have hh_c : ContinuousOn h (Icc 0 1) := ((continuousOn_const.sub
    (continuousOn_const.mul (hy_c.pow 2))).sub (continuousOn_const.mul (hz_c.pow 2)))
  have hc_le : h c ≤ 0 := by
    by_contra! hcpos
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hh_c c hc.1) (h c) hcpos
    set d₁ := min d (c + δ / 2); have hcd₁ : c < d₁ := lt_min hcd (by linarith)
    have hsub₁ : Icc c d₁ ⊆ Icc c d := Icc_subset_Icc_right (min_le_left _ _)
    have hu'_m := strictMonoOn_Icc_of_pos (hu'_c.mono hsub₁)
      (fun t ht ↦ hu'_d t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩) fun t ht ↦ by
        have hd1_le : d₁ ≤ c + δ / 2 := min_le_right _ _
        have hdist : dist t c < δ := by
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2, hd1_le]
        have hb := hδ_lt (hsub (hsub₁ (Ioo_subset_Icc_self ht))) hdist
        rw [Real.dist_eq, abs_lt] at hb; linarith
    have hu_m := strictMonoOn_Icc_of_pos (hu_c.mono hsub₁)
      (fun t ht ↦ hu_d t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩) fun t ht ↦ by
        have hlt := hu'_m (left_mem_Icc.2 hcd₁.le) (Ioo_subset_Icc_self ht) ht.1
        change u' c < u' t at hlt; rw [show u' c = 0 from huc'] at hlt; exact hlt
    have huc : u c = 1 := hc.2
    linarith [hu_m (left_mem_Icc.2 hcd₁.le) (right_mem_Icc.2 hcd₁.le) hcd₁,
      hu_le d₁ (hsub (hsub₁ (right_mem_Icc.2 hcd₁.le))), huc]
  have hd_le : h d ≤ 0 := by
    by_contra! hdpos
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hh_c d hd.1) (h d) hdpos
    set c₁ := max c (d - δ / 2); have hc₁d : c₁ < d := max_lt hcd (by linarith)
    have hsub₁ : Icc c₁ d ⊆ Icc c d := Icc_subset_Icc_left (le_max_left _ _)
    have hu'_m := strictMonoOn_Icc_of_pos (hu'_c.mono hsub₁)
      (fun t ht ↦ hu'_d t ⟨(le_max_left _ _).trans_lt ht.1, ht.2⟩) fun t ht ↦ by
        have hc1_le : d - δ / 2 ≤ c₁ := le_max_right _ _
        have hdist : dist t d < δ := by
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2, hc1_le, hδ]
        have hb := hδ_lt (hsub (hsub₁ (Ioo_subset_Icc_self ht))) hdist
        rw [Real.dist_eq, abs_lt] at hb; linarith
    have hu_a := strictAntiOn_Icc_of_neg (hu_c.mono hsub₁)
      (fun t ht ↦ hu_d t ⟨(le_max_left _ _).trans_lt ht.1, ht.2⟩) fun t ht ↦ by
        have hlt := hu'_m (Ioo_subset_Icc_self ht) (right_mem_Icc.2 hc₁d.le) ht.2
        change u' t < u' d at hlt; rw [show u' d = 0 from hud'] at hlt; exact hlt
    have hud : u d = 1 := hd.2
    linarith [hu_a (left_mem_Icc.2 hc₁d.le) (right_mem_Icc.2 hc₁d.le) hc₁d,
      hu_le c₁ (hsub (hsub₁ (left_mem_Icc.2 hc₁d.le))), hud]
  exact ⟨⟨hc_le, hd_le⟩, exists_hasDerivAt_eq_zero hcd hu'_c
    (by change 2 * y c * y' c + 2 * z c * z' c = 2 * y d * y' d + 2 * z d * z' d; rw [huc', hud'])
    hu'_d⟩

private lemma disjoint_intervals_lengths_tendsto_zero {c d : ℕ → ℝ}
    (hcd : ∀ k, c k < d k) (hc_mem : ∀ k, c k ∈ Icc (0 : ℝ) 1) (hd_mem : ∀ k, d k ∈ Icc (0 : ℝ) 1)
    (hdisj : Pairwise fun i j ↦ Disjoint (Ioo (c i) (d i)) (Ioo (c j) (d j))) :
    Tendsto (fun k ↦ d k - c k) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε; by_contra! hfreq
  have hinf : Set.Infinite {k : ℕ | ε ≤ d k - c k} := (Nat.frequently_atTop_iff_infinite).1
    (hfreq.mono fun k hk ↦ by rwa [Real.dist_eq, sub_zero, abs_of_pos (sub_pos.2 (hcd k))] at hk)
  obtain ⟨S, hS_sub, hS_card⟩ := hinf.exists_subset_card_eq (Nat.floor (1 / ε) + 2)
  have hsum_le : ∑ k ∈ S, (d k - c k) ≤ 1 := by
    have hvol : (∑ k ∈ S, ENNReal.ofReal (d k - c k)) = volume (⋃ k ∈ S, Ioo (c k) (d k)) := by
      rw [measure_biUnion_finset (fun i _ j _ hij ↦ hdisj hij) fun _ _ ↦ measurableSet_Ioo]
      exact Finset.sum_congr rfl fun k _ ↦ (Real.volume_Ioo).symm
    have hvol_real : (∑ k ∈ S, ENNReal.ofReal (d k - c k)).toReal ≤ 1 := by
      have h1 : (volume (Icc (0 : ℝ) 1)).toReal = 1 := by simp
      rw [← h1]; exact ENNReal.toReal_mono (by simp) (hvol.symm ▸ measure_mono
        (iUnion₂_subset fun k _ ↦ Ioo_subset_Icc_self.trans
          (Icc_subset_Icc (hc_mem k).1 (hd_mem k).2)))
    rw [ENNReal.toReal_sum fun _ _ ↦ ENNReal.ofReal_ne_top] at hvol_real
    exact (Finset.sum_le_sum fun k _ ↦ by rw [ENNReal.toReal_ofReal (sub_pos.2 (hcd k)).le]).trans
      hvol_real
  have hsum_ge : (S.card : ℝ) * ε ≤ ∑ k ∈ S, (d k - c k) :=
    (by simp [Finset.sum_const, nsmul_eq_mul] : (S.card : ℝ) * ε = ∑ _ ∈ S, ε).trans_le
      (Finset.sum_le_sum fun k hk ↦ hS_sub hk)
  have hgt : 1 < (S.card : ℝ) * ε := by
    rw [hS_card]; exact (div_lt_iff₀ hε).1 (by
      have h1 := Nat.lt_floor_add_one (1 / ε); push_cast; linarith)
  linarith

/-- Nonexistence of infinitely many pairwise disjoint open gaps in
`{t ∈ [0, 1] | y(t)^2 + z(t)^2 = 1}` for a critical limit `(y, z)`. -/
theorem not_infinite_disjoint_gaps_of_criticalLimit {a b ξ η : ℝ} (hξ : 0 < ξ) (hξη : ξ < η)
    {y z y' z' : ℝ → ℝ}
    (hy_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt y (y' t) (Icc 0 1) t)
    (hz_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt z (z' t) (Icc 0 1) t)
    (hy'_cont : ContinuousOn y' (Icc (0 : ℝ) 1)) (hz'_cont : ContinuousOn z' (Icc (0 : ℝ) 1))
    (hy_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < y t) (hu_le : ∀ t ∈ Icc (0 : ℝ) 1, y t ^ 2 + z t ^ 2 ≤ 1)
    (hu_zero : y 0 ^ 2 + z 0 ^ 2 = 0 ∧ y 1 ^ 2 + z 1 ^ 2 = 0)
    (henergy : ∀ t ∈ Icc (0 : ℝ) 1, y' t ^ 2 + z' t ^ 2 + ξ * y t ^ 2 + η * z t ^ 2 = a ^ 2 + b ^ 2)
    (hy_ode : ∀ t ∈ Ioo (0 : ℝ) 1, y t ^ 2 + z t ^ 2 < 1 → HasDerivAt y' (-ξ * y t) t)
    (hz_ode : ∀ t ∈ Ioo (0 : ℝ) 1, y t ^ 2 + z t ^ 2 < 1 → HasDerivAt z' (-η * z t) t)
    {c d : ℕ → ℝ} (hcd_lt : ∀ k, c k < d k)
    (hc_mem : ∀ k, c k ∈ {t ∈ Icc (0 : ℝ) 1 | y t ^ 2 + z t ^ 2 = 1})
    (hd_mem : ∀ k, d k ∈ {t ∈ Icc (0 : ℝ) 1 | y t ^ 2 + z t ^ 2 = 1})
    (hgap : ∀ k, Ioo (c k) (d k) ⊆ {t ∈ Ioo (0 : ℝ) 1 | y t ^ 2 + z t ^ 2 < 1})
    (hdisj : Pairwise fun i j ↦ Disjoint (Ioo (c i) (d i)) (Ioo (c j) (d j))) : False := by
  let I₁ : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | y t ^ 2 + z t ^ 2 = 1}
  let h : ℝ → ℝ := fun t ↦ 2 * (a ^ 2 + b ^ 2) - 4 * ξ * y t ^ 2 - 4 * η * z t ^ 2
  let h' : ℝ → ℝ := fun t ↦ -8 * ξ * y t * y' t - 8 * η * z t * z' t
  let h'' : ℝ → ℝ := fun t ↦ 8 * (ξ ^ 2 * y t ^ 2 + η ^ 2 * z t ^ 2 - ξ * y' t ^ 2 - η * z' t ^ 2)
  have hy_c : ContinuousOn y (Icc 0 1) := fun t ht ↦ (hy_deriv t ht).continuousWithinAt
  have hz_c : ContinuousOn z (Icc 0 1) := fun t ht ↦ (hz_deriv t ht).continuousWithinAt
  have hh_c : ContinuousOn h (Icc 0 1) := ((continuousOn_const.sub
    (continuousOn_const.mul (hy_c.pow 2))).sub (continuousOn_const.mul (hz_c.pow 2)))
  have hh'_c : ContinuousOn h' (Icc 0 1) := (((continuousOn_const.mul hy_c).mul hy'_cont).sub
    ((continuousOn_const.mul hz_c).mul hz'_cont))
  have hh''_c : ContinuousOn h'' (Icc 0 1) := continuousOn_const.mul
    ((((continuousOn_const.mul (hy_c.pow 2)).add (continuousOn_const.mul (hz_c.pow 2))).sub
      (continuousOn_const.mul (hy'_cont.pow 2))).sub (continuousOn_const.mul (hz'_cont.pow 2)))
  have hh_d : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt h (h' t) t := fun t ht ↦
    (((hasDerivAt_const t (2 * (a ^ 2 + b ^ 2))).sub (((hy_deriv t
      (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2) |>.pow 2).const_mul
      (4 * ξ))).sub (((hz_deriv t (Ioo_subset_Icc_self ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2) |>.pow 2).const_mul (4 * η))).congr_deriv (by dsimp only [h']; ring)
  have hh'_d : ∀ t ∈ Ioo (0 : ℝ) 1, y t ^ 2 + z t ^ 2 < 1 → HasDerivAt h' (h'' t) t :=
    fun t ht hl ↦ ((((hy_deriv t (Ioo_subset_Icc_self ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2) |>.const_mul (-8 * ξ)).mul (hy_ode t ht hl)).sub
      (((hz_deriv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2) |>.const_mul
      (8 * η)).mul (hz_ode t ht hl))).congr_deriv (by dsimp only [h'']; ring)
  have hI₁_cl : IsClosed I₁ := by
    have hI₁_eq : I₁ = Icc 0 1 ∩ (fun t ↦ y t ^ 2 + z t ^ 2) ⁻¹' {1} := by ext; simp [I₁]
    rw [hI₁_eq]; exact ((hy_c.pow 2).add (hz_c.pow 2)).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_singleton
  obtain ⟨t_star, ht_star_mem, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_Icc.of_isClosed_subset hI₁_cl fun _ ht ↦ ht.1).tendsto_subseq hc_mem
  have hφ_d_lim : Tendsto (d ∘ φ) atTop (𝓝 t_star) := by
    have hlen := disjoint_intervals_lengths_tendsto_zero hcd_lt
      (fun k ↦ (hc_mem k).1) (fun k ↦ (hd_mem k).1) hdisj
    simpa [Function.comp_def] using hφ_lim.add (hlen.comp hφ_mono.tendsto_atTop)
  have ht_star_Ioo := mem_Ioo_of_mem_I₁ hu_zero ht_star_mem
  have hs_data := fun k ↦ gap_rolle_h_zero hy_deriv hz_deriv hy'_cont hz'_cont hu_le henergy
    hy_ode hz_ode (hcd_lt (φ k)) (hc_mem (φ k)) (hd_mem (φ k)) hu_zero (hgap (φ k))
  let s_seq : ℕ → ℝ := fun k ↦ (hs_data k).2.choose
  have hs_mem : ∀ k, s_seq k ∈ Ioo (c (φ k)) (d (φ k)) := fun k ↦ (hs_data k).2.choose_spec.1
  have hs_zero : ∀ k, h (s_seq k) = 0 := fun k ↦ (hs_data k).2.choose_spec.2
  have hs_lim : Tendsto s_seq atTop (𝓝 t_star) := tendsto_of_tendsto_of_tendsto_of_le_of_le
    hφ_lim hφ_d_lim (fun k ↦ (hs_mem k).1.le) (fun k ↦ (hs_mem k).2.le)
  have h_star : h t_star = 0 := tendsto_nhds_unique
    ((hh_c.continuousAt (Icc_mem_nhds ht_star_Ioo.1 ht_star_Ioo.2)).tendsto.comp hs_lim)
    ((tendsto_const_nhds (x := (0 : ℝ))).congr' (.of_forall fun k ↦ (hs_zero k).symm))
  have hmvt_L : ∀ k, ∃ p ∈ Ioo (c (φ k)) (s_seq k), 0 ≤ h' p := fun k ↦ by
    obtain ⟨p, hp, hpeq⟩ := exists_hasDerivAt_eq_slope h h' (hs_mem k).1
      (hh_c.mono (Icc_subset_Icc (hc_mem (φ k)).1.1 ((hs_mem k).2.le.trans (hd_mem (φ k)).1.2)))
      fun t ht ↦ hh_d t (hgap (φ k) ⟨ht.1, ht.2.trans (hs_mem k).2⟩).1
    have hhc := (hs_data k).1.1; have hhs := hs_zero k; dsimp only [h] at hhc hhs
    refine ⟨p, hp, ?_⟩; rw [hpeq]; dsimp only [h]; rw [hhs]
    exact div_nonneg (by linarith) (sub_pos.2 (hs_mem k).1).le
  have hmvt_R : ∀ k, ∃ q ∈ Ioo (s_seq k) (d (φ k)), h' q ≤ 0 := fun k ↦ by
    obtain ⟨q, hq, hqeq⟩ := exists_hasDerivAt_eq_slope h h' (hs_mem k).2
      (hh_c.mono (Icc_subset_Icc ((hc_mem (φ k)).1.1.trans (hs_mem k).1.le) (hd_mem (φ k)).1.2))
      fun t ht ↦ hh_d t (hgap (φ k) ⟨(hs_mem k).1.trans ht.1, ht.2⟩).1
    have hhd := (hs_data k).1.2; have hhs := hs_zero k; dsimp only [h] at hhd hhs
    refine ⟨q, hq, ?_⟩; rw [hqeq]; dsimp only [h]; rw [hhs]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.2 (hs_mem k).2).le
  have h'_star : h' t_star = 0 := le_antisymm
    (le_of_tendsto ((hh'_c.continuousAt (Icc_mem_nhds ht_star_Ioo.1 ht_star_Ioo.2)).tendsto.comp
      (tendsto_of_tendsto_of_tendsto_of_le_of_le hs_lim hφ_d_lim
        (fun k ↦ (hmvt_R k).choose_spec.1.1.le) (fun k ↦ (hmvt_R k).choose_spec.1.2.le)))
      (.of_forall fun k ↦ (hmvt_R k).choose_spec.2))
    (ge_of_tendsto ((hh'_c.continuousAt (Icc_mem_nhds ht_star_Ioo.1 ht_star_Ioo.2)).tendsto.comp
      (tendsto_of_tendsto_of_tendsto_of_le_of_le hφ_lim hs_lim
        (fun k ↦ (hmvt_L k).choose_spec.1.1.le) (fun k ↦ (hmvt_L k).choose_spec.1.2.le)))
      (.of_forall fun k ↦ (hmvt_L k).choose_spec.2))
  have hu'_star := gap_endpoints_deriv_u_zero hy_deriv hz_deriv hu_le ht_star_Ioo ht_star_mem.2
  have h'_formula : h' t_star = -8 * (η - ξ) * z t_star * z' t_star := by
    dsimp only [h']; linear_combination -4 * ξ * hu'_star
  by_cases hz_star : z t_star ≠ 0
  · have hz'_star : z' t_star = 0 := (mul_eq_zero.1 (h'_formula ▸ h'_star)).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.2 hξη.ne')) hz_star)
    have hy'_star : y' t_star = 0 :=
      (mul_eq_zero.1 (by simpa [hz'_star] using hu'_star)).resolve_left
        (by linarith [hy_pos t_star ht_star_Ioo])
    have hh''_pos : 0 < h'' t_star := by
      dsimp only [h'']; rw [hy'_star, hz'_star]
      nlinarith [mul_pos (sq_pos_of_pos hξ) (sq_pos_of_pos (hy_pos t_star ht_star_Ioo)),
        mul_nonneg (sq_nonneg η) (sq_nonneg (z t_star))]
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hh''_c t_star ht_star_mem.1)
      (h'' t_star) hh''_pos
    obtain ⟨k, hck, hdk⟩ := ((hφ_lim.eventually (ball_mem_nhds t_star hδ)).and
      (hφ_d_lim.eventually (ball_mem_nhds t_star hδ))).exists
    have hsub_cd := Icc_subset_Icc (hc_mem (φ k)).1.1 (hd_mem (φ k)).1.2
    have h'_mono := strictMonoOn_Icc_of_pos (hh'_c.mono hsub_cd)
      (fun t ht ↦ hh'_d t (hgap (φ k) ht).1 (hgap (φ k) ht).2) fun t ht ↦ by
        rw [Real.dist_eq, abs_lt] at hck hdk
        change -δ < c (φ k) - t_star ∧ c (φ k) - t_star < δ at hck
        change -δ < d (φ k) - t_star ∧ d (φ k) - t_star < δ at hdk
        have hb := hδ_lt (hsub_cd (Ioo_subset_Icc_self ht))
          (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
        rw [Real.dist_eq, abs_lt] at hb; linarith
    obtain ⟨p, hp, _⟩ := hmvt_L k; obtain ⟨q, hq, _⟩ := hmvt_R k
    linarith [h'_mono ⟨hp.1.le, hp.2.le.trans (hs_mem k).2.le⟩
      ⟨(hs_mem k).1.le.trans hq.1.le, hq.2.le⟩ (hp.2.trans hq.1)]
  · push Not at hz_star
    have hy_star : y t_star = 1 := by
      have ht2 := ht_star_mem.2
      have hsq : y t_star ^ 2 = 1 := by rw [hz_star] at ht2; linarith
      nlinarith [hy_pos t_star ht_star_Ioo]
    have hy'_star : y' t_star = 0 :=
      (mul_eq_zero.1 (by simpa [hz_star] using hu'_star)).resolve_left
        (by linarith [hy_pos t_star ht_star_Ioo])
    have hab_eq : a ^ 2 + b ^ 2 = 2 * ξ := by
      dsimp only [h] at h_star; rw [hy_star, hz_star] at h_star; linarith
    have hz'_sq : z' t_star ^ 2 = ξ := by
      have he := henergy t_star ht_star_mem.1; rw [hy_star, hz_star, hy'_star] at he; linarith
    have hz'_ne : z' t_star ≠ 0 := fun h0 ↦ by rw [h0] at hz'_sq; linarith
    have hh''_neg : h'' t_star < 0 := by
      dsimp only [h'']; rw [hy_star, hz_star, hy'_star, hz'_sq]; nlinarith
    obtain ⟨δ₂, hδ₂, hδ₂_lt⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hh''_c t_star ht_star_mem.1)
      (-h'' t_star) (neg_pos.2 hh''_neg)
    obtain ⟨δ₁, hδ₁, hδ₁_lt⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hz'_cont t_star ht_star_mem.1)
      (|z' t_star|) (abs_pos.2 hz'_ne)
    set δ := min (min (δ₁ / 2) (δ₂ / 2)) (min t_star (1 - t_star))
    have hδ : 0 < δ := lt_min (lt_min (half_pos hδ₁) (half_pos hδ₂))
      (lt_min ht_star_Ioo.1 (sub_pos.2 ht_star_Ioo.2))
    obtain ⟨k, hck, hdk⟩ := ((hφ_lim.eventually (ball_mem_nhds t_star hδ)).and
      (hφ_d_lim.eventually (ball_mem_nhds t_star hδ))).exists
    have hsub_cd := Icc_subset_Icc (hc_mem (φ k)).1.1 (hd_mem (φ k)).1.2
    have h'_anti := strictAntiOn_Icc_of_neg (hh'_c.mono hsub_cd)
      (fun t ht ↦ hh'_d t (hgap (φ k) ht).1 (hgap (φ k) ht).2) fun t ht ↦ by
        rw [Real.dist_eq, abs_lt] at hck hdk
        change -δ < c (φ k) - t_star ∧ c (φ k) - t_star < δ at hck
        change -δ < d (φ k) - t_star ∧ d (φ k) - t_star < δ at hdk
        have hδ_lt : δ < δ₂ := lt_of_le_of_lt ((min_le_left (min (δ₁ / 2) (δ₂ / 2)) _).trans
          (min_le_right _ (δ₂ / 2))) (half_lt_self hδ₂)
        have hb := hδ₂_lt (hsub_cd (Ioo_subset_Icc_self ht))
          (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2, hδ_lt])
        rw [Real.dist_eq, abs_lt] at hb; linarith
    have hz'_same : ∀ t ∈ Icc (t_star - δ) (t_star + δ), 0 < z' t_star * z' t := fun t ht ↦ by
      have h1 : δ < δ₁ := lt_of_le_of_lt (le_trans (min_le_left (min (δ₁ / 2) (δ₂ / 2))
        (min t_star (1 - t_star))) (min_le_left (δ₁ / 2) (δ₂ / 2))) (half_lt_self hδ₁)
      have h0 : (0 : ℝ) ≤ t := by linarith [ht.1, (min_le_right (min (δ₁ / 2) (δ₂ / 2))
        (min t_star (1 - t_star))).trans (min_le_left t_star (1 - t_star))]
      have h2 : t ≤ 1 := by linarith [ht.2, (min_le_right (min (δ₁ / 2) (δ₂ / 2))
        (min t_star (1 - t_star))).trans (min_le_right t_star (1 - t_star))]
      have hdist : dist t t_star < δ₁ := by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2, h1]
      have hb := hδ₁_lt ⟨h0, h2⟩ hdist
      rw [Real.dist_eq, abs_lt] at hb
      rcases lt_or_gt_of_ne hz'_ne with hn | hp
      · rw [abs_of_neg hn] at hb; exact mul_pos_of_neg_of_neg hn (by linarith)
      · rw [abs_of_pos hp] at hb; exact mul_pos hp (by linarith)
    have hsign : ∀ w ∈ I₁ ∩ Icc (t_star - δ) (t_star + δ), (w - t_star) * h' w ≤ 0 := by
      intro w ⟨hwI, hw⟩
      rcases eq_or_ne w t_star with rfl | hne
      · simp [h'_star]
      · have hab : min w t_star < max w t_star := min_lt_max.2 hne
        have hsub_ab := Icc_subset_Icc
          (le_min hwI.1.1 ht_star_mem.1.1) (max_le hwI.1.2 ht_star_mem.1.2)
        obtain ⟨m, hm, hmeq⟩ := exists_hasDerivAt_eq_slope z z' hab (hz_c.mono hsub_ab)
          fun t ht ↦ (hz_deriv t (hsub_ab (Ioo_subset_Icc_self ht))).hasDerivAt
            (Icc_mem_nhds ((le_min hwI.1.1 ht_star_mem.1.1).trans_lt ht.1)
              (ht.2.trans_le (max_le hwI.1.2 ht_star_mem.1.2)))
        have hzw : z w = z' m * (w - t_star) := by
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · rw [min_eq_left hlt.le, max_eq_right hlt.le] at hmeq
            rw [hmeq, hz_star, zero_sub]; field_simp [sub_ne_zero.2 hlt.ne']; ring
          · rw [min_eq_right hgt.le, max_eq_left hgt.le] at hmeq
            rw [hmeq, hz_star, sub_zero, div_mul_cancel₀ _ (sub_ne_zero.2 hgt.ne')]
        have hm_mem : m ∈ Icc (t_star - δ) (t_star + δ) :=
          ⟨(le_min hw.1 (by linarith [hδ])).trans hm.1.le,
            hm.2.le.trans (max_le hw.2 (by linarith [hδ]))⟩
        have hsq :
            z' t_star ^ 2 * (z' m * z' w) = (z' t_star * z' m) * (z' t_star * z' w) := by ring
        have hm_pos : 0 < z' m * z' w := pos_of_mul_pos_right
          (hsq ▸ mul_pos (hz'_same m hm_mem) (hz'_same w hw)) (sq_nonneg _)
        have hu'w := gap_endpoints_deriv_u_zero hy_deriv hz_deriv hu_le
          (mem_Ioo_of_mem_I₁ hu_zero hwI) hwI.2
        have hh'w : h' w = -8 * (η - ξ) * (z w * z' w) := by
          dsimp only [h']; linear_combination -4 * ξ * hu'w
        have hval : (w - t_star) * h' w = -8 * (η - ξ) * (z' m * z' w) * (w - t_star) ^ 2 := by
          rw [hh'w, hzw]; ring
        rw [hval]; exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
          (by linarith) hm_pos.le) (sq_nonneg _)
    have hball_sub : ∀ t, t ∈ ball t_star δ → t ∈ Icc (t_star - δ) (t_star + δ) := fun t ht ↦ by
      rw [mem_ball, Real.dist_eq, abs_lt] at ht; exact ⟨by linarith, by linarith⟩
    rcases (by by_contra! hb; linarith [(hgap (φ k) ⟨hb.1, hb.2⟩).2, ht_star_mem.2] :
        t_star ≤ c (φ k) ∨ d (φ k) ≤ t_star) with htc | hdt
    · have hc'_nonpos : h' (c (φ k)) ≤ 0 := by
        rcases eq_or_lt_of_le htc with heq | hlt
        · rw [← heq, h'_star]
        · exact nonpos_of_mul_nonpos_right (hsign _ ⟨hc_mem (φ k), hball_sub _ hck⟩) (sub_pos.2 hlt)
      have hh_anti := strictAntiOn_Icc_of_neg (hh_c.mono hsub_cd)
        (fun t ht ↦ hh_d t (hgap (φ k) ht).1) fun t ht ↦ by
          linarith [h'_anti (left_mem_Icc.2 (hcd_lt (φ k)).le) (Ioo_subset_Icc_self ht) ht.1]
      linarith [hh_anti (left_mem_Icc.2 (hcd_lt (φ k)).le)
        (Ioo_subset_Icc_self (hs_mem k)) (hs_mem k).1, hs_zero k, (hs_data k).1.1]
    · have hd'_nonneg : 0 ≤ h' (d (φ k)) := by
        rcases eq_or_lt_of_le hdt with heq | hlt
        · rw [heq, h'_star]
        · exact nonneg_of_mul_nonpos_right (hsign _ ⟨hd_mem (φ k), hball_sub _ hdk⟩) (sub_neg.2 hlt)
      have hh_mono := strictMonoOn_Icc_of_pos (hh_c.mono hsub_cd)
        (fun t ht ↦ hh_d t (hgap (φ k) ht).1) fun t ht ↦ by
          linarith [h'_anti (Ioo_subset_Icc_self ht) (right_mem_Icc.2 (hcd_lt (φ k)).le) ht.2]
      linarith [hh_mono (Ioo_subset_Icc_self (hs_mem k))
        (right_mem_Icc.2 (hcd_lt (φ k)).le) (hs_mem k).2, hs_zero k, (hs_data k).1.2]

private lemma gap_end_unique {I₁ : Set ℝ} {c d z : ℝ} (hc_mem : c ∈ I₁) (hd_mem : d ∈ I₁)
    (hz : z ∈ Ioo c d) (hdisj : ∀ s ∈ Ioo c d, s ∉ I₁) :
    c = sSup (I₁ ∩ Iic z) ∧ d = sInf (I₁ ∩ Ici z) := by
  rw [mem_Ioo] at hz
  refine ⟨le_antisymm (le_csSup ⟨z, fun _ ht ↦ ht.2⟩ ⟨hc_mem, hz.1.le⟩)
    (csSup_le ⟨c, hc_mem, hz.1.le⟩ fun r hr ↦ ?_),
    le_antisymm (le_csInf ⟨d, hd_mem, hz.2.le⟩ fun r hr ↦ ?_)
    (csInf_le ⟨z, fun _ ht ↦ ht.2⟩ ⟨hd_mem, hz.2.le⟩)⟩
  · by_contra! hcr; exact hdisj r ⟨hcr, hr.2.trans_lt hz.2⟩ hr.1
  · by_contra! hrd; exact hdisj r ⟨lt_of_lt_of_le hz.1 hr.2, hrd⟩ hr.1

/-- Finite partition of `[0, 1]` induced by a critical limit `(y, z)`: there exist finitely
many grid points `0 = t₀ < t₁ < ⋯ < t_m = 1` such that each open subinterval `(t_j, t_{j+1})`
lies either in `{y^2 + z^2 < 1}` or in the interior of `I₁ = {y^2 + z^2 = 1}`. -/
theorem exists_partition_of_criticalLimit {a b ξ η : ℝ} (hξ : 0 < ξ) (hξη : ξ < η)
    {y z y' z' : ℝ → ℝ}
    (hy_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt y (y' t) (Icc 0 1) t)
    (hz_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt z (z' t) (Icc 0 1) t)
    (hy'_cont : ContinuousOn y' (Icc (0 : ℝ) 1)) (hz'_cont : ContinuousOn z' (Icc (0 : ℝ) 1))
    (hy_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < y t) (hu_le : ∀ t ∈ Icc (0 : ℝ) 1, y t ^ 2 + z t ^ 2 ≤ 1)
    (hu_zero : y 0 ^ 2 + z 0 ^ 2 = 0 ∧ y 1 ^ 2 + z 1 ^ 2 = 0)
    (henergy : ∀ t ∈ Icc (0 : ℝ) 1, y' t ^ 2 + z' t ^ 2 + ξ * y t ^ 2 + η * z t ^ 2 = a ^ 2 + b ^ 2)
    (hy_ode : ∀ t ∈ Ioo (0 : ℝ) 1, y t ^ 2 + z t ^ 2 < 1 → HasDerivAt y' (-ξ * y t) t)
    (hz_ode : ∀ t ∈ Ioo (0 : ℝ) 1, y t ^ 2 + z t ^ 2 < 1 → HasDerivAt z' (-η * z t) t) :
    let I₁ : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | y t ^ 2 + z t ^ 2 = 1}
    ∃ (m : ℕ) (t : Fin (m + 1) → ℝ), 0 < m ∧ StrictMono t ∧ t 0 = 0 ∧ t (Fin.last m) = 1 ∧
      ∀ j : Fin m, (Ioo (t j.castSucc) (t j.succ) ⊆ {s ∈ Ioo (0 : ℝ) 1 | y s ^ 2 + z s ^ 2 < 1}) ∨
        (Ioo (t j.castSucc) (t j.succ) ⊆ interior I₁) := by
  intro I₁; classical
  by_cases hne : I₁.Nonempty
  · have hy_c : ContinuousOn y (Icc 0 1) := fun t ht ↦ (hy_deriv t ht).continuousWithinAt
    have hz_c : ContinuousOn z (Icc 0 1) := fun t ht ↦ (hz_deriv t ht).continuousWithinAt
    have hI₁_cl : IsClosed I₁ := by
      have hI₁_eq : I₁ = Icc 0 1 ∩ (fun t ↦ y t ^ 2 + z t ^ 2) ⁻¹' {1} := by ext; simp [I₁]
      rw [hI₁_eq]
      exact ((hy_c.pow 2).add (hz_c.pow 2)).preimage_isClosed_of_isClosed isClosed_Icc
        isClosed_singleton
    let α_min := sInf I₁; let β_max := sSup I₁
    have hbddB : BddBelow I₁ := ⟨0, fun _ ht ↦ ht.1.1⟩
    have hbddA : BddAbove I₁ := ⟨1, fun _ ht ↦ ht.1.2⟩
    have hα_mem := hI₁_cl.csInf_mem hne hbddB; have hβ_mem := hI₁_cl.csSup_mem hne hbddA
    let gapL : ℝ → ℝ := fun x ↦ sSup (I₁ ∩ Iic x); let gapR : ℝ → ℝ := fun x ↦ sInf (I₁ ∩ Ici x)
    let gapSet : Set (ℝ × ℝ) := (fun x ↦ (gapL x, gapR x)) '' (Ioo α_min β_max \ I₁)
    have hgap_props : ∀ x ∈ Ioo α_min β_max \ I₁, gapL x < gapR x ∧ gapL x ∈ I₁ ∧ gapR x ∈ I₁ ∧
        Ioo (gapL x) (gapR x) ⊆ {s ∈ Ioo (0 : ℝ) 1 | y s ^ 2 + z s ^ 2 < 1} := fun x hx ↦ by
      have hL_m := (hI₁_cl.inter isClosed_Iic).csSup_mem ⟨α_min, hα_mem, hx.1.1.le⟩
        ⟨x, fun _ ht ↦ ht.2⟩
      have hR_m := (hI₁_cl.inter isClosed_Ici).csInf_mem ⟨β_max, hβ_mem, hx.1.2.le⟩
        ⟨x, fun _ ht ↦ ht.2⟩
      refine ⟨(lt_of_le_of_ne hL_m.2 fun heq ↦ hx.2 (heq ▸ hL_m.1)).trans
        (lt_of_le_of_ne hR_m.2 fun heq ↦ hx.2 (heq.symm ▸ hR_m.1)), hL_m.1, hR_m.1, fun s hs ↦ ?_⟩
      have hs0 := hL_m.1.1.1.trans_lt hs.1; have hs1 := hs.2.trans_le hR_m.1.1.2
      refine ⟨⟨hs0, hs1⟩, lt_of_le_of_ne (hu_le s ⟨hs0.le, hs1.le⟩) fun h1 ↦ ?_⟩
      have hsI₁ : s ∈ I₁ := ⟨⟨hs0.le, hs1.le⟩, h1⟩
      rcases le_or_gt s x with hsx | hxs
      · exact absurd (le_csSup (s := I₁ ∩ Iic x) ⟨x, fun _ ht ↦ ht.2⟩ ⟨hsI₁, hsx⟩) (not_le.2 hs.1)
      · exact absurd (csInf_le (s := I₁ ∩ Ici x) ⟨x, fun _ ht ↦ ht.2⟩ ⟨hsI₁, hxs.le⟩)
          (not_le.2 hs.2)
    have hgap_disj : Pairwise fun p q : gapSet ↦
        Disjoint (Ioo p.1.1 p.1.2) (Ioo q.1.1 q.1.2) := by
      intro p q hpq; rw [Set.disjoint_left]; intro z hzp hzq
      rcases p.2 with ⟨x, hx, hpx⟩; rcases q.2 with ⟨w, hw, hqw⟩
      have hp1 : p.1.1 = gapL x := congrArg Prod.fst hpx.symm
      have hp2 : p.1.2 = gapR x := congrArg Prod.snd hpx.symm
      have hq1 : q.1.1 = gapL w := congrArg Prod.fst hqw.symm
      have hq2 : q.1.2 = gapR w := congrArg Prod.snd hqw.symm
      have hp := gap_end_unique (hp1 ▸ (hgap_props x hx).2.1) (hp2 ▸ (hgap_props x hx).2.2.1)
        hzp fun s hs hsI₁ ↦ by
          rw [hp1, hp2] at hs; linarith [((hgap_props x hx).2.2.2 hs).2, hsI₁.2]
      have hq := gap_end_unique (hq1 ▸ (hgap_props w hw).2.1) (hq2 ▸ (hgap_props w hw).2.2.1)
        hzq fun s hs hsI₁ ↦ by
          rw [hq1, hq2] at hs; linarith [((hgap_props w hw).2.2.2 hs).2, hsI₁.2]
      exact hpq (Subtype.ext (Prod.ext (hp.1.trans hq.1.symm) (hp.2.trans hq.2.symm)))
    have hgap_fin : gapSet.Finite := by
      by_contra hinf
      have : Infinite gapSet := Set.infinite_coe_iff.2 hinf
      let f : ℕ ↪ gapSet := Infinite.natEmbedding gapSet
      refine not_infinite_disjoint_gaps_of_criticalLimit hξ hξη hy_deriv hz_deriv hy'_cont
        hz'_cont hy_pos hu_le hu_zero henergy hy_ode hz_ode (fun k ↦ by
          rcases (f k).2 with ⟨x, hx, hfx⟩; simpa [← hfx] using (hgap_props x hx).1)
        (fun k ↦ by rcases (f k).2 with ⟨x, hx, hfx⟩; rw [← hfx]; exact (hgap_props x hx).2.1)
        (fun k ↦ by rcases (f k).2 with ⟨x, hx, hfx⟩; rw [← hfx]; exact (hgap_props x hx).2.2.1)
        (fun k ↦ by rcases (f k).2 with ⟨x, hx, hfx⟩; simpa [← hfx] using (hgap_props x hx).2.2.2)
        (fun i j hij ↦ hgap_disj (f.injective.ne hij))
    let Gfin := hgap_fin.toFinset
    let P : Finset ℝ :=
      ({0, α_min, β_max, 1} : Finset ℝ) ∪ Gfin.image Prod.fst ∪ Gfin.image Prod.snd
    have hP0 : (0 : ℝ) ∈ P := by simp [P]
    have hP1 : (1 : ℝ) ∈ P := by simp [P]
    have hP_sub : ∀ p ∈ P, p ∈ Icc (0 : ℝ) 1 := fun p hp ↦ by
      simp only [P, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image] at hp
      rcases hp with ((rfl | rfl | rfl | rfl) | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩
      · exact left_mem_Icc.2 zero_le_one
      · exact hα_mem.1
      · exact hβ_mem.1
      · exact right_mem_Icc.2 zero_le_one
      · rcases hgap_fin.mem_toFinset.1 hq with ⟨x, hx, hqx⟩; exact hqx ▸ (hgap_props x hx).2.1.1
      · rcases hgap_fin.mem_toFinset.1 hq with ⟨x, hx, hqx⟩; exact hqx ▸ (hgap_props x hx).2.2.1.1
    have hP_card : 2 ≤ P.card := (Finset.card_pair zero_ne_one).symm.trans_le
      (Finset.card_le_card (Finset.insert_subset_iff.2 ⟨hP0, Finset.singleton_subset_iff.2 hP1⟩))
    obtain ⟨m, hm_eq⟩ : ∃ m, P.card = m + 1 := ⟨P.card - 1, by omega⟩
    let e : Fin (m + 1) ↪o ℝ := P.orderEmbOfFin hm_eq
    refine ⟨m, e, by omega, e.strictMono,
      (Finset.orderEmbOfFin_zero hm_eq (Nat.succ_pos m)).trans
        ((Finset.min'_eq_iff P ⟨0, hP0⟩ 0).2 ⟨hP0, fun x hx ↦ (hP_sub x hx).1⟩),
      (Finset.orderEmbOfFin_last hm_eq (Nat.succ_pos m)).trans
        ((Finset.max'_eq_iff P ⟨1, hP1⟩ 1).2 ⟨hP1, fun x hx ↦ (hP_sub x hx).2⟩), fun j ↦ ?_⟩
    have hnoP : ∀ p ∈ P, p ∉ Ioo (e j.castSucc) (e j.succ) := fun p hp ⟨hp1, hp2⟩ ↦ by
      have hmem : p ∈ Set.range (P.orderEmbOfFin hm_eq) := by
        rw [Finset.range_orderEmbOfFin]; exact hp
      rcases hmem with ⟨k, rfl⟩
      have h1 : (j : ℕ) < (k : ℕ) := e.strictMono.lt_iff_lt.1 hp1
      have h2 : (k : ℕ) < (j : ℕ) + 1 := e.strictMono.lt_iff_lt.1 hp2; omega
    rcases le_or_gt (e j.succ) α_min with hjα | hαj
    · left; intro s hs
      have hs0 := (hP_sub _ (P.orderEmbOfFin_mem hm_eq j.castSucc)).1.trans_lt hs.1
      have hs1 := hs.2.trans_le (hP_sub _ (P.orderEmbOfFin_mem hm_eq j.succ)).2
      exact ⟨⟨hs0, hs1⟩, lt_of_le_of_ne (hu_le s ⟨hs0.le, hs1.le⟩) fun h1 ↦ by
        linarith [csInf_le hbddB ⟨⟨hs0.le, hs1.le⟩, h1⟩, hs.2, hjα]⟩
    · have hα_le : α_min ≤ e j.castSucc := by
        by_contra! hlt; exact hnoP α_min (by simp [P]) ⟨hlt, hαj⟩
      rcases le_or_gt β_max (e j.castSucc) with hβj | hjβ
      · left; intro s hs
        have hs0 := (hP_sub _ (P.orderEmbOfFin_mem hm_eq j.castSucc)).1.trans_lt hs.1
        have hs1 := hs.2.trans_le (hP_sub _ (P.orderEmbOfFin_mem hm_eq j.succ)).2
        exact ⟨⟨hs0, hs1⟩, lt_of_le_of_ne (hu_le s ⟨hs0.le, hs1.le⟩) fun h1 ↦ by
          linarith [le_csSup hbddA ⟨⟨hs0.le, hs1.le⟩, h1⟩, hs.1, hβj]⟩
      · have h_le_β : e j.succ ≤ β_max := by
          by_contra! hlt; exact hnoP β_max (by simp [P]) ⟨hjβ, hlt⟩
        by_cases hex : ∃ s ∈ Ioo (e j.castSucc) (e j.succ), s ∉ I₁
        · left; rcases hex with ⟨s, hs, hs_not⟩
          have hs_mem : s ∈ Ioo α_min β_max \ I₁ := ⟨Ioo_subset_Ioo hα_le h_le_β hs, hs_not⟩
          have hpair : (gapL s, gapR s) ∈ Gfin := hgap_fin.mem_toFinset.2 ⟨s, hs_mem, rfl⟩
          have hL_lt_s := lt_of_le_of_ne ((hI₁_cl.inter isClosed_Iic).csSup_mem
            ⟨α_min, hα_mem, hα_le.trans hs.1.le⟩ ⟨s, fun _ ht ↦ ht.2⟩).2
            fun heq ↦ hs_not (heq ▸ (hgap_props s hs_mem).2.1)
          have hs_lt_R := lt_of_le_of_ne ((hI₁_cl.inter isClosed_Ici).csInf_mem
            ⟨β_max, hβ_mem, hs.2.le.trans h_le_β⟩ ⟨s, fun _ ht ↦ ht.2⟩).2
            fun heq ↦ hs_not (heq.symm ▸ (hgap_props s hs_mem).2.2.1)
          have hL_le : gapL s ≤ e j.castSucc := by
            by_contra! hlt
            exact hnoP (gapL s) (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image_of_mem Prod.fst hpair))) ⟨hlt, hL_lt_s.trans hs.2⟩
          have hR_ge : e j.succ ≤ gapR s := by
            by_contra! hlt
            exact hnoP (gapR s) (Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd hpair))
              ⟨hs.1.trans hs_lt_R, hlt⟩
          exact (Ioo_subset_Ioo hL_le hR_ge).trans (hgap_props s hs_mem).2.2.2
        · right; push Not at hex; exact interior_maximal hex isOpen_Ioo
  · rw [not_nonempty_iff_eq_empty] at hne
    refine ⟨1, fun k ↦ if k = 0 then 0 else 1, Nat.one_pos,
      fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all, by simp, by simp, fun j ↦ ?_⟩
    left; fin_cases j; intro s hs
    have hs01 : s ∈ Ioo (0 : ℝ) 1 := by simpa using hs
    exact ⟨hs01, lt_of_le_of_ne (hu_le s (Ioo_subset_Icc_self hs01)) fun h1 ↦ by
      have hbad : s ∈ I₁ := ⟨Ioo_subset_Icc_self hs01, h1⟩; rw [hne] at hbad; exact hbad⟩

/-- Finiteness of the set of connected components of `I₁ = {t ∈ [0, 1] | y(t)^2 + z(t)^2 = 1}`. -/
theorem finite_connectedComponents_of_criticalLimit {a b ξ η : ℝ} (hξ : 0 < ξ) (hξη : ξ < η)
    {y z y' z' : ℝ → ℝ} (hy_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt y (y' t) (Icc 0 1) t)
    (hz_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt z (z' t) (Icc 0 1) t)
    (hy'_cont : ContinuousOn y' (Icc (0 : ℝ) 1)) (hz'_cont : ContinuousOn z' (Icc (0 : ℝ) 1))
    (hy_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < y t) (hu_le : ∀ t ∈ Icc (0 : ℝ) 1, y t ^ 2 + z t ^ 2 ≤ 1)
    (hu_zero : y 0 ^ 2 + z 0 ^ 2 = 0 ∧ y 1 ^ 2 + z 1 ^ 2 = 0)
    (henergy : ∀ t ∈ Icc (0 : ℝ) 1, y' t ^ 2 + z' t ^ 2 + ξ * y t ^ 2 + η * z t ^ 2 = a ^ 2 + b ^ 2)
    (hy_ode : ∀ t ∈ Ioo (0 : ℝ) 1, y t ^ 2 + z t ^ 2 < 1 → HasDerivAt y' (-ξ * y t) t)
    (hz_ode : ∀ t ∈ Ioo (0 : ℝ) 1, y t ^ 2 + z t ^ 2 < 1 → HasDerivAt z' (-η * z t) t) :
    let I₁ : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | y t ^ 2 + z t ^ 2 = 1}
    Set.Finite (connectedComponentIn I₁ '' I₁) ∧ Finite (ConnectedComponents I₁) := by
  intro I₁
  obtain ⟨m, t, _, ht_mono, ht0, htm, hpart⟩ := exists_partition_of_criticalLimit hξ hξη hy_deriv
    hz_deriv hy'_cont hz'_cont hy_pos hu_le hu_zero henergy hy_ode hz_ode
  have hcov : connectedComponentIn I₁ '' I₁ ⊆
      range (fun j : Fin (m + 1) ↦ connectedComponentIn I₁ (t j)) ∪
      range (fun j : Fin m ↦ connectedComponentIn I₁ ((t j.castSucc + t j.succ) / 2)) := by
    rintro _ ⟨x, hx, rfl⟩
    by_cases hx_pt : ∃ j : Fin (m + 1), t j = x
    · rcases hx_pt with ⟨j, rfl⟩; exact Or.inl ⟨j, rfl⟩
    · have h0x : t 0 < x := lt_of_le_of_ne (ht0 ▸ hx.1.1) fun h ↦ hx_pt ⟨0, h⟩
      have hxm : x < t (Fin.last m) := lt_of_le_of_ne (htm ▸ hx.1.2) fun h ↦
        hx_pt ⟨Fin.last m, h.symm⟩
      let A := Finset.univ.filter fun k : Fin (m + 1) ↦ t k < x
      have hA_ne : A.Nonempty := ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ _, h0x⟩⟩
      let k₀ := A.max' hA_ne
      have hk₀_lt : t k₀ < x := (Finset.mem_filter.1 (A.max'_mem hA_ne)).2
      let j : Fin m := ⟨k₀, lt_of_le_of_ne (Nat.lt_succ_iff.1 k₀.isLt)
        fun h ↦ by have : k₀ = Fin.last m := Fin.ext h; rw [this] at hk₀_lt; linarith⟩
      have hsucc_ge : x ≤ t j.succ := by
        by_contra! hlt
        exact absurd (Finset.le_max' A j.succ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩))
          (not_le.2 (show k₀ < j.succ by simp [Fin.lt_def, j]))
      have hj : x ∈ Ioo (t j.castSucc) (t j.succ) :=
        ⟨(Fin.ext rfl : j.castSucc = k₀) ▸ hk₀_lt,
          lt_of_le_of_ne hsucc_ge fun heq ↦ hx_pt ⟨j.succ, heq.symm⟩⟩
      rcases hpart j with hlt | hsub
      · exfalso; linarith [(hlt hj).2, hx.2]
      · have hlt := ht_mono (show j.castSucc < j.succ by simp [Fin.lt_def])
        have hmid : (t j.castSucc + t j.succ) / 2 ∈ Ioo (t j.castSucc) (t j.succ) :=
          ⟨by linarith, by linarith⟩
        rw [(connectedComponentIn_eq (isPreconnected_Ioo.subset_connectedComponentIn hmid
          (hsub.trans interior_subset) hj)).symm]
        exact Or.inr ⟨j, rfl⟩
  have hfin_img := ((Set.finite_range _).union (Set.finite_range _)).subset hcov
  have : Finite (connectedComponentIn I₁ '' I₁) := hfin_img.to_subtype
  refine ⟨hfin_img, Finite.of_injective (fun c : ConnectedComponents I₁ ↦
    (⟨connectedComponentIn I₁ (Function.surjInv ConnectedComponents.surjective_coe c).1,
      (Function.surjInv ConnectedComponents.surjective_coe c).1,
      (Function.surjInv ConnectedComponents.surjective_coe c).2, rfl⟩ :
      connectedComponentIn I₁ '' I₁)) fun c₁ c₂ heq ↦ ?_⟩
  let g : ConnectedComponents I₁ → I₁ := Function.surjInv ConnectedComponents.surjective_coe
  have hmem : (g c₂).1 ∈ connectedComponentIn I₁ (g c₁).1 := by
    rw [show connectedComponentIn I₁ (g c₁).1 = connectedComponentIn I₁ (g c₂).1 from
      congrArg Subtype.val heq]; exact mem_connectedComponentIn (g c₂).2
  rw [connectedComponentIn_eq_image (g c₁).2] at hmem
  rcases hmem with ⟨y, hy, hy_eq⟩
  have hcoe : (g c₁ : ConnectedComponents I₁) = (g c₂ : ConnectedComponents I₁) :=
    (ConnectedComponents.coe_eq_coe'.2 (Subtype.ext hy_eq ▸ hy)).symm
  dsimp only [g] at hcoe
  rwa [Function.surjInv_eq ConnectedComponents.surjective_coe c₁,
    Function.surjInv_eq ConnectedComponents.surjective_coe c₂] at hcoe

/-- Piecewise-continuous finite partition for a critical-limit potential `q` vanishing where
`y^2 + z^2 < 1` and equal to `a^2 + b^2 - 2 ξ y^2 - 2 η z^2 ≤ 0` on `interior I₁`. -/
theorem piecewise_smooth_partition_of_criticalLimit {a b ξ η : ℝ} (hξ : 0 < ξ) (hξη : ξ < η)
    {y z y' z' q : ℝ → ℝ} (hy_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt y (y' t) (Icc 0 1) t)
    (hz_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt z (z' t) (Icc 0 1) t)
    (hy'_cont : ContinuousOn y' (Icc (0 : ℝ) 1)) (hz'_cont : ContinuousOn z' (Icc (0 : ℝ) 1))
    (hy_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < y t) (hu_le : ∀ t ∈ Icc (0 : ℝ) 1, y t ^ 2 + z t ^ 2 ≤ 1)
    (hu_zero : y 0 ^ 2 + z 0 ^ 2 = 0 ∧ y 1 ^ 2 + z 1 ^ 2 = 0)
    (henergy : ∀ t ∈ Icc (0 : ℝ) 1, y' t ^ 2 + z' t ^ 2 + ξ * y t ^ 2 + η * z t ^ 2 = a ^ 2 + b ^ 2)
    (hy_ode : ∀ t ∈ Ioo (0 : ℝ) 1, y t ^ 2 + z t ^ 2 < 1 → HasDerivAt y' (-ξ * y t) t)
    (hz_ode : ∀ t ∈ Ioo (0 : ℝ) 1, y t ^ 2 + z t ^ 2 < 1 → HasDerivAt z' (-η * z t) t)
    (hq0 : ∀ t ∈ Icc (0 : ℝ) 1, y t ^ 2 + z t ^ 2 < 1 → q t = 0)
    (hq1 : ∀ t ∈ interior {s ∈ Icc (0 : ℝ) 1 | y s ^ 2 + z s ^ 2 = 1},
      q t = (1 / 2) * (2 * (a ^ 2 + b ^ 2) - 4 * ξ * y t ^ 2 - 4 * η * z t ^ 2) ∧ q t ≤ 0) :
    let I₁ : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | y t ^ 2 + z t ^ 2 = 1}
    let h : ℝ → ℝ := fun t ↦ 2 * (a ^ 2 + b ^ 2) - 4 * ξ * y t ^ 2 - 4 * η * z t ^ 2
    Finite (ConnectedComponents I₁) ∧
    ∃ (m : ℕ) (t : Fin (m + 1) → ℝ), 0 < m ∧ StrictMono t ∧ t 0 = 0 ∧ t (Fin.last m) = 1 ∧
      ∀ j : Fin m, ContinuousOn q (Ioo (t j.castSucc) (t j.succ)) ∧
        ((∀ s ∈ Ioo (t j.castSucc) (t j.succ), y s ^ 2 + z s ^ 2 < 1 ∧ q s = 0) ∨
          (Ioo (t j.castSucc) (t j.succ) ⊆ interior I₁ ∧
            ∀ s ∈ Ioo (t j.castSucc) (t j.succ), q s = (1 / 2) * h s ∧ q s ≤ 0)) := by
  intro I₁ h
  obtain ⟨m, t, hm_pos, ht_mono, ht0, htm, hpart⟩ := exists_partition_of_criticalLimit hξ hξη
    hy_deriv hz_deriv hy'_cont hz'_cont hy_pos hu_le hu_zero henergy hy_ode hz_ode
  have hh_c : ContinuousOn h (Icc 0 1) := ((continuousOn_const.sub (continuousOn_const.mul
    (ContinuousOn.pow (fun s hs ↦ (hy_deriv s hs).continuousWithinAt) 2))).sub
    (continuousOn_const.mul (ContinuousOn.pow (fun s hs ↦ (hz_deriv s hs).continuousWithinAt) 2)))
  refine ⟨(finite_connectedComponents_of_criticalLimit hξ hξη hy_deriv hz_deriv hy'_cont hz'_cont
    hy_pos hu_le hu_zero henergy hy_ode hz_ode).2, m, t, hm_pos, ht_mono, ht0, htm, fun j ↦ ?_⟩
  rcases hpart j with hlt | hsub
  · have hq_eq : ∀ s ∈ Ioo (t j.castSucc) (t j.succ), y s ^ 2 + z s ^ 2 < 1 ∧ q s = 0 :=
      fun s hs ↦ ⟨(hlt hs).2, hq0 s (Ioo_subset_Icc_self (hlt hs).1) (hlt hs).2⟩
    exact ⟨continuousOn_const.congr fun s hs ↦ (hq_eq s hs).2, Or.inl hq_eq⟩
  · have hq_eq : ∀ s ∈ Ioo (t j.castSucc) (t j.succ), q s = (1 / 2) * h s ∧ q s ≤ 0 :=
      fun s hs ↦ hq1 s (hsub hs)
    exact ⟨(continuousOn_const.mul (hh_c.mono fun s hs ↦
      (interior_subset (hsub hs)).1)).congr fun s hs ↦ (hq_eq s hs).1, Or.inr ⟨hsub, hq_eq⟩⟩

/-- Piecewise `C^\infty` upgrade of `piecewise_smooth_partition_of_criticalLimit` when `y` and `z`
are `C^\infty` on open subintervals of `interior I₁`. -/
theorem piecewise_contDiffOn_partition_of_criticalLimit {a b ξ η : ℝ} (hξ : 0 < ξ) (hξη : ξ < η)
    {y z y' z' q : ℝ → ℝ} (hy_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt y (y' t) (Icc 0 1) t)
    (hz_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt z (z' t) (Icc 0 1) t)
    (hy'_cont : ContinuousOn y' (Icc (0 : ℝ) 1)) (hz'_cont : ContinuousOn z' (Icc (0 : ℝ) 1))
    (hy_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < y t) (hu_le : ∀ t ∈ Icc (0 : ℝ) 1, y t ^ 2 + z t ^ 2 ≤ 1)
    (hu_zero : y 0 ^ 2 + z 0 ^ 2 = 0 ∧ y 1 ^ 2 + z 1 ^ 2 = 0)
    (henergy : ∀ t ∈ Icc (0 : ℝ) 1, y' t ^ 2 + z' t ^ 2 + ξ * y t ^ 2 + η * z t ^ 2 = a ^ 2 + b ^ 2)
    (hy_ode : ∀ t ∈ Ioo (0 : ℝ) 1, y t ^ 2 + z t ^ 2 < 1 → HasDerivAt y' (-ξ * y t) t)
    (hz_ode : ∀ t ∈ Ioo (0 : ℝ) 1, y t ^ 2 + z t ^ 2 < 1 → HasDerivAt z' (-η * z t) t)
    (hq0 : ∀ t ∈ Icc (0 : ℝ) 1, y t ^ 2 + z t ^ 2 < 1 → q t = 0)
    (hq1 : ∀ t ∈ interior {s ∈ Icc (0 : ℝ) 1 | y s ^ 2 + z s ^ 2 = 1},
      q t = (1 / 2) * (2 * (a ^ 2 + b ^ 2) - 4 * ξ * y t ^ 2 - 4 * η * z t ^ 2) ∧ q t ≤ 0)
    (hyz_smooth : ∀ α β, α < β →
      Ioo α β ⊆ interior {s ∈ Icc (0 : ℝ) 1 | y s ^ 2 + z s ^ 2 = 1} →
      ContDiffOn ℝ ∞ y (Ioo α β) ∧ ContDiffOn ℝ ∞ z (Ioo α β)) :
    let I₁ : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | y t ^ 2 + z t ^ 2 = 1}
    let h : ℝ → ℝ := fun t ↦ 2 * (a ^ 2 + b ^ 2) - 4 * ξ * y t ^ 2 - 4 * η * z t ^ 2
    Finite (ConnectedComponents I₁) ∧
    ∃ (m : ℕ) (t : Fin (m + 1) → ℝ), 0 < m ∧ StrictMono t ∧ t 0 = 0 ∧ t (Fin.last m) = 1 ∧
      ∀ j : Fin m, ContDiffOn ℝ ∞ q (Ioo (t j.castSucc) (t j.succ)) ∧
        ((∀ s ∈ Ioo (t j.castSucc) (t j.succ), y s ^ 2 + z s ^ 2 < 1 ∧ q s = 0) ∨
          (Ioo (t j.castSucc) (t j.succ) ⊆ interior I₁ ∧
            ∀ s ∈ Ioo (t j.castSucc) (t j.succ), q s = (1 / 2) * h s ∧ q s ≤ 0)) := by
  intro I₁ h
  obtain ⟨hfin, m, t, hm_pos, ht_mono, ht0, htm, hpart⟩ :=
    piecewise_smooth_partition_of_criticalLimit hξ hξη hy_deriv hz_deriv hy'_cont hz'_cont
      hy_pos hu_le hu_zero henergy hy_ode hz_ode hq0 hq1
  refine ⟨hfin, m, t, hm_pos, ht_mono, ht0, htm, fun j ↦ ?_⟩
  rcases (hpart j).2 with h0 | ⟨hsub, h1⟩
  · exact ⟨contDiffOn_const.congr fun s hs ↦ (h0 s hs).2, Or.inl h0⟩
  · have hlt : t j.castSucc < t j.succ := ht_mono (by simp [Fin.lt_def])
    obtain ⟨hy_inf, hz_inf⟩ := hyz_smooth _ _ hlt hsub
    have hq_inf : ContDiffOn ℝ ∞ (fun s ↦ (1 / 2 : ℝ) * h s) (Ioo (t j.castSucc) (t j.succ)) :=
      contDiffOn_const.mul (((contDiffOn_const.sub (contDiffOn_const.mul (hy_inf.pow 2))).sub
        (contDiffOn_const.mul (hz_inf.pow 2))))
    exact ⟨hq_inf.congr fun s hs ↦ (h1 s hs).1, Or.inr ⟨hsub, h1⟩⟩

/-- Joint non-vacuity witness for the finite-partition theorem using
`y(t) = (1/2) sin(π t)` and `z(t) = (1/2) sin(2 π t)`. -/
theorem criticalLimit_sin_partition_witness :
    let y : ℝ → ℝ := fun t ↦ (1 / 2) * Real.sin (Real.pi * t)
    let z : ℝ → ℝ := fun t ↦ (1 / 2) * Real.sin (2 * Real.pi * t)
    ∃ (m : ℕ) (t : Fin (m + 1) → ℝ), 0 < m ∧ StrictMono t ∧ t 0 = 0 ∧ t (Fin.last m) = 1 ∧
      ∀ j : Fin m, (Ioo (t j.castSucc) (t j.succ) ⊆ {s ∈ Ioo (0 : ℝ) 1 | y s ^ 2 + z s ^ 2 < 1}) ∨
        (Ioo (t j.castSucc) (t j.succ) ⊆ interior {s ∈ Icc (0 : ℝ) 1 | y s ^ 2 + z s ^ 2 = 1}) := by
  intro y z; have hξ : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  exact exists_partition_of_criticalLimit (a := Real.pi / 2) (b := Real.pi)
    (ξ := Real.pi ^ 2) (η := 4 * Real.pi ^ 2) hξ (by nlinarith [hξ])
    (y' := fun t ↦ (Real.pi / 2) * Real.cos (Real.pi * t))
    (z' := fun t ↦ Real.pi * Real.cos (2 * Real.pi * t))
    (fun t _ ↦ ((((Real.hasDerivAt_sin (Real.pi * t)).scomp t ((hasDerivAt_id t).const_mul
      Real.pi)).const_mul (1 / 2 : ℝ)).hasDerivWithinAt).congr_deriv (by ring))
    (fun t _ ↦ ((((Real.hasDerivAt_sin (2 * Real.pi * t)).scomp t ((hasDerivAt_id t).const_mul
      (2 * Real.pi))).const_mul (1 / 2 : ℝ)).hasDerivWithinAt).congr_deriv (by ring))
    (Continuous.continuousOn (by fun_prop)) (Continuous.continuousOn (by fun_prop))
    (fun t ht ↦ mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht.1)
      (mul_lt_of_lt_one_right Real.pi_pos ht.2)))
    (fun t _ ↦ by dsimp only [y, z]; nlinarith [Real.sin_sq_le_one (Real.pi * t),
      Real.sin_sq_le_one (2 * Real.pi * t)]) (by simp [y, z, Real.sin_pi, Real.sin_two_pi])
    (fun t _ ↦ by
      have h1 := Real.sin_sq_add_cos_sq (Real.pi * t)
      have h2 := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
      dsimp only [y, z]; linear_combination (Real.pi ^ 2 / 4) * h1 + Real.pi ^ 2 * h2)
    (fun t _ _ ↦ (((Real.hasDerivAt_cos (Real.pi * t)).scomp t ((hasDerivAt_id t).const_mul
      Real.pi)).const_mul (Real.pi / 2)).congr_deriv (by dsimp only [y]; ring))
    (fun t _ _ ↦ (((Real.hasDerivAt_cos (2 * Real.pi * t)).scomp t ((hasDerivAt_id t).const_mul
      (2 * Real.pi))).const_mul Real.pi).congr_deriv (by dsimp only [z]; ring))

end Papers.arxiv_2603_06019
