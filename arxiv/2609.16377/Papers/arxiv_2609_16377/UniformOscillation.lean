module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faustin Adiceam, Volodymyr Pavlenkov,
   Evgeniy Zorin, "Rational Points near Monofractal Curves and the Strong Oscillation
   Principle", arXiv:2609.16377, https://arxiv.org/abs/2609.16377. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Holder.PointwiseMonofractal
public import PaperLib.NumberTheory.DiophantineApproximation.CurveRationalPoints

import PaperLib.Analysis.Holder.MonofractalRegularity

/-!
# Properties of (Strongly) Uniformly Oscillating Functions

This module formalizes the exponent-coincidence and hierarchy results relating monofractality,
uniform oscillation, and strong uniform oscillation for real-valued functions on compact intervals
with nonempty interior under standard Lean axioms, from Section 2 of Faustin Adiceam, Volodymyr
Pavlenkov, and Evgeniy Zorin, *"Rational Points near Monofractal Curves and the Strong Oscillation
Principle"* ([arXiv:2609.16377](https://arxiv.org/abs/2609.16377)):

1. **Coincidence of monofractal and uniformly oscillating exponents**: for any continuous function
   `f` on a compact order-connected interval `I` with nonempty interior (and specifically on
   `[a, b]` with `a < b`), if `f` is monofractal with exponent `γ` and uniformly oscillating with
   exponent `β`, then `β = γ`. Both half-inequalities `γ ≤ β` (proved via closedness of
   small-scale oscillation sublevel sets and the Baire Category Theorem) and `β ≤ γ` (proved via
   dyadic scale sandwiching, three-neighbor oscillation bounds, Markov counting against `avgOsc`,
   and the first Borel–Cantelli lemma, without requiring continuity) are established separately
   and combined. As an immediate consequence, the Oscillation Principle Conjecture assuming some
   uniformly oscillating exponent `β ∈ (0, 1]` is equivalent to assuming `β = γ`.
2. **Strong uniform oscillation implies uniform oscillation and monofractality**: any strongly
   uniformly oscillating function `f` on `I` with exponent `β ∈ (0, 1)` is continuous and nowhere
   differentiable on `I`, and is both uniformly oscillating and monofractal on `I` with the same
   exponent `β`.

## Main declarations

* `Papers.arxiv_2609_16377.le_of_isMonofractalOn_of_isUniformlyOscillatingOn_Icc`,
  `Papers.arxiv_2609_16377.le_of_isMonofractalOn_of_isUniformlyOscillatingOn`: Baire-category
  lower bound `γ ≤ β` for a continuous function that is monofractal with exponent `γ` and
  uniformly oscillating with exponent `β`.
* `Papers.arxiv_2609_16377.ge_of_isMonofractalOn_of_isUniformlyOscillatingOn_Icc`,
  `Papers.arxiv_2609_16377.ge_of_isMonofractalOn_of_isUniformlyOscillatingOn`: Borel–Cantelli
  upper bound `β ≤ γ` for a function that is monofractal with exponent `γ` and uniformly
  oscillating with exponent `β`.
* `Papers.arxiv_2609_16377.eq_of_isMonofractalOn_of_isUniformlyOscillatingOn_Icc`,
  `Papers.arxiv_2609_16377.eq_of_isMonofractalOn_of_isUniformlyOscillatingOn`: equality `β = γ`
  between the uniformly oscillating and monofractal exponents of a continuous function.
* `Papers.arxiv_2609_16377.oscillationPrincipleConjecture_iff_same_exponent`: equivalence of
  the Oscillation Principle Conjecture with the formulation requiring equal monofractal and
  uniformly oscillating exponents.
* `Papers.arxiv_2609_16377.continuousOn_and_not_differentiableWithinAt`: continuity and nowhere
  differentiability within `I` of strongly uniformly oscillating functions.
* `Papers.arxiv_2609_16377.isMonofractalOn_Icc_of_isStronglyUniformlyOscillatingOn`,
  `Papers.arxiv_2609_16377.isMonofractalOn_of_isStronglyUniformlyOscillatingOn`: strong uniform
  oscillation with exponent `β` implies monofractality with exponent `β`.
* `Papers.arxiv_2609_16377.isUniformlyOscillatingOn_Icc_of_isStronglyUniformlyOscillatingOn`,
  `Papers.arxiv_2609_16377.isUniformlyOscillatingOn_of_isStronglyUniformlyOscillatingOn`: strong
  uniform oscillation with exponent `β` implies uniform oscillation with exponent `β`.
* `Papers.arxiv_2609_16377.isUniformlyOscillatingOn_and_isMonofractalOn_Icc`,
  `Papers.arxiv_2609_16377.isUniformlyOscillatingOn_and_isMonofractalOn`: combined deduction of
  uniform oscillation and monofractality from strong uniform oscillation.

## Source correspondence

Corresponds to `oscprincip__2_.tex` (`arXiv:2609.16377`):
* `\label{monoandUO}` (proved in Section 2.1):
  `le_of_isMonofractalOn_of_isUniformlyOscillatingOn_Icc`,
  `le_of_isMonofractalOn_of_isUniformlyOscillatingOn`,
  `ge_of_isMonofractalOn_of_isUniformlyOscillatingOn_Icc`,
  `ge_of_isMonofractalOn_of_isUniformlyOscillatingOn`,
  `eq_of_isMonofractalOn_of_isUniformlyOscillatingOn_Icc`,
  `eq_of_isMonofractalOn_of_isUniformlyOscillatingOn`.
* `\label{conjoscprin}` remark (preceding `\label{monoandUO}`):
  `oscillationPrincipleConjecture_iff_same_exponent`.
* `\label{suo}` regularity remark and `\label{SUO=>UOandM}` (proved in Section 2.2):
  `continuousOn_and_not_differentiableWithinAt`,
  `isMonofractalOn_Icc_of_isStronglyUniformlyOscillatingOn`,
  `isMonofractalOn_of_isStronglyUniformlyOscillatingOn`,
  `isUniformlyOscillatingOn_Icc_of_isStronglyUniformlyOscillatingOn`,
  `isUniformlyOscillatingOn_of_isStronglyUniformlyOscillatingOn`,
  `isUniformlyOscillatingOn_and_isMonofractalOn_Icc`,
  `isUniformlyOscillatingOn_and_isMonofractalOn`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_16377

open Asymptotics Monofractal
open scoped ENNReal NNReal Topology

/-! ### 1. Pointwise local Hölder oscillation bounds -/

private lemma eLocalOscWithin_ne_top_of_isBounded {f : ℝ → ℝ} {I : Set ℝ}
    (hbdd : Bornology.IsBounded (f '' I)) (x η : ℝ) :
    eLocalOscWithin f I x η ≠ ⊤ := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hbdd
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal (|f x| + M)) ENNReal.ofReal_ne_top ?_
  rw [eLocalOscWithin_def]
  refine iSup₂_le fun y hy ↦ ENNReal.ofReal_le_ofReal ?_
  have hfy : |f y| ≤ M := by
    simpa only [Real.norm_eq_abs] using hM (f y) (Set.mem_image_of_mem f hy.1)
  exact (abs_sub _ _).trans (by linarith)

private lemma eventually_localOscWithin_le_rpow_of_lt_localHolderExponentWithin
    {f : ℝ → ℝ} {I : Set ℝ} (hbdd : Bornology.IsBounded (f '' I)) {x c : ℝ}
    (hc : (c : EReal) < localHolderExponentWithin f I x) :
    ∀ᶠ η in nhdsWithin 0 (Set.Ioi 0), localOscWithin f I x η ≤ η ^ c := by
  rw [localHolderExponentWithin_def, Filter.liminf_eq] at hc
  obtain ⟨a, ha_ev, hca⟩ := lt_sSup_iff.mp hc
  filter_upwards [ha_ev, Ioo_mem_nhdsGT zero_lt_one] with η hη_ge hη
  have hlt := hca.trans_le hη_ge
  have hw_top := eLocalOscWithin_ne_top_of_isBounded hbdd x η
  rcases eq_or_ne (eLocalOscWithin f I x η) 0 with hw0 | hw0
  · rw [localOscWithin_def, hw0, ENNReal.toReal_zero]; exact Real.rpow_nonneg hη.1.le c
  · rw [ENNReal.log_pos_real hw0 hw_top, ← localOscWithin_def, ← EReal.coe_div] at hlt
    have hlog_lt : Real.log (localOscWithin f I x η) < Real.log (η ^ c) := by
      rw [Real.log_rpow hη.1]
      exact (lt_div_iff_of_neg (Real.log_neg hη.1 hη.2)).mp (EReal.coe_lt_coe_iff.mp hlt)
    have hosc_pos : 0 < localOscWithin f I x η := by
      rw [localOscWithin_def]; exact ENNReal.toReal_pos hw0 hw_top
    exact ((Real.log_lt_log_iff hosc_pos (Real.rpow_pos_of_pos hη.1 c)).mp hlog_lt).le

private lemma frequently_rpow_le_localOscWithin_of_localHolderExponentWithin_lt
    {f : ℝ → ℝ} {I : Set ℝ} (hbdd : Bornology.IsBounded (f '' I)) {x c : ℝ}
    (hc : localHolderExponentWithin f I x < (c : EReal)) :
    ∃ᶠ η in nhdsWithin 0 (Set.Ioi 0), η ^ c ≤ localOscWithin f I x η := by
  rw [localHolderExponentWithin_def, Filter.liminf_eq] at hc
  have hfreq :
      ∃ᶠ η in nhdsWithin 0 (Set.Ioi 0),
        ENNReal.log (eLocalOscWithin f I x η) / (Real.log η : EReal) < (c : EReal) := by
    by_contra hnot
    rw [Filter.not_frequently] at hnot
    exact hc.not_ge (le_sSup (hnot.mono fun _ h ↦ not_lt.mp h))
  refine (hfreq.and_eventually (Ioo_mem_nhdsGT zero_lt_one)).mono ?_
  rintro η ⟨hlt, hη⟩
  have hw_top := eLocalOscWithin_ne_top_of_isBounded hbdd x η
  have hlog_neg : Real.log η < 0 := Real.log_neg hη.1 hη.2
  have hw0 : eLocalOscWithin f I x η ≠ 0 := fun hzero ↦ by
    have hlog_ereal_neg : (Real.log η : EReal) < 0 := by exact_mod_cast hlog_neg
    rw [hzero, ENNReal.log_zero,
      EReal.bot_div_of_neg_ne_bot hlog_ereal_neg (EReal.coe_ne_bot _)] at hlt
    exact not_top_lt hlt
  rw [ENNReal.log_pos_real hw0 hw_top, ← localOscWithin_def, ← EReal.coe_div] at hlt
  have hlog_gt : Real.log (η ^ c) < Real.log (localOscWithin f I x η) := by
    rw [Real.log_rpow hη.1]
    exact (div_lt_iff_of_neg hlog_neg).mp (EReal.coe_lt_coe_iff.mp hlt)
  have hosc_pos : 0 < localOscWithin f I x η := by
    rw [localOscWithin_def]; exact ENNReal.toReal_pos hw0 hw_top
  exact ((Real.log_lt_log_iff (Real.rpow_pos_of_pos hη.1 c) hosc_pos).mp hlog_gt).le

/-! ### 2. Baire-category lower bound `γ ≤ β` -/

private def uniformOscSublevelSet (f : ℝ → ℝ) (a b α : ℝ) (N : ℕ) : Set ℝ :=
  {x ∈ Set.Icc a b |
    ∀ η ∈ Set.Ioc (0 : ℝ) (1 / ((N : ℝ) + 1)),
      localOscWithin f (Set.Icc a b) x η ≤ η ^ α}

private lemma isClosed_uniformOscSublevelSet {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (α : ℝ) (N : ℕ) :
    IsClosed (uniformOscSublevelSet f a b α N) := by
  have hbdd := (isCompact_Icc.image_of_continuousOn hf).isBounded
  refine isClosed_of_closure_subset fun x hx_cl ↦ ?_
  have hx_Icc : x ∈ Set.Icc a b :=
    closure_minimal (fun _ (ht : _ ∈ uniformOscSublevelSet f a b α N) ↦ ht.1) isClosed_Icc hx_cl
  refine ⟨hx_Icc, fun η hη ↦ ?_⟩
  rw [localOscWithin_le_iff hbdd (Real.rpow_nonneg hη.1.le α)]
  intro y hy _ hxy_le
  obtain ⟨hxy₁, hxy₂⟩ := abs_sub_le_iff.mp hxy_le
  refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
  obtain ⟨r₁, hr₁, hcont_x⟩ := Metric.continuousOn_iff.mp hf x hx_Icc (δ / 2) (half_pos hδ)
  obtain ⟨r₂, hr₂, hcont_y⟩ := Metric.continuousOn_iff.mp hf y hy (δ / 2) (half_pos hδ)
  obtain ⟨x', hx'_mem, hx'_dist⟩ :=
    Metric.mem_closure_iff.mp hx_cl (min r₁ r₂) (lt_min hr₁ hr₂)
  dsimp only [uniformOscSublevelSet] at hx'_mem
  rw [dist_comm] at hx'_dist
  let y' : ℝ := max (x' - η) (min (x' + η) y)
  have hy'_Icc : y' ∈ Set.Icc a b :=
    ⟨(le_min (by linarith [hx'_mem.1.1, hη.1]) hy.1).trans (le_max_right _ _),
      max_le (by linarith [hx'_mem.1.2, hη.1]) ((min_le_right _ _).trans hy.2)⟩
  have hx'y'_le : |x' - y'| ≤ η := by
    have hlo : x' - η ≤ y' := le_max_left _ _
    have hhi : y' ≤ x' + η := max_le (by linarith [hη.1]) (min_le_left _ _)
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hy'y_dist : dist y' y ≤ dist x' x := by
    rw [Real.dist_eq, Real.dist_eq]
    obtain ⟨hd₁, hd₂⟩ := abs_sub_le_iff.mp (le_refl |x' - x|)
    have hlo : y - |x' - x| ≤ y' :=
      (le_min (by linarith) (by linarith [abs_nonneg (x' - x)])).trans (le_max_right _ _)
    have hhi : y' ≤ y + |x' - x| :=
      max_le (by linarith) ((min_le_right _ _).trans (by linarith [abs_nonneg (x' - x)]))
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hfx' : |f x' - f x| < δ / 2 := by
    simpa only [Real.dist_eq] using hcont_x x' hx'_mem.1 (hx'_dist.trans_le (min_le_left _ _))
  have hfy' : |f y' - f y| < δ / 2 := by
    simpa only [Real.dist_eq] using
      hcont_y y' hy'_Icc (hy'y_dist.trans_lt (hx'_dist.trans_le (min_le_right _ _)))
  have hfx'y' : |f x' - f y'| ≤ η ^ α := by
    rcases eq_or_ne x' y' with hxy_eq | hne
    · rw [hxy_eq, sub_self, abs_zero]; exact Real.rpow_nonneg hη.1.le α
    · exact (abs_sub_le_localOscWithin hbdd hy'_Icc (abs_sub_pos.mpr hne) hx'y'_le).trans
        (hx'_mem.2 η hη)
  calc
    |f x - f y| = |(f x - f x') + (f x' - f y') + (f y' - f y)| := by ring_nf
    _ ≤ |f x - f x'| + |f x' - f y'| + |f y' - f y| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ = |f x' - f x| + |f x' - f y'| + |f y' - f y| := by rw [abs_sub_comm (f x) (f x')]
    _ < δ / 2 + η ^ α + δ / 2 := by linarith
    _ = η ^ α + δ := by ring

private lemma iUnion_uniformOscSublevelSet_eq_Icc {f : ℝ → ℝ} {a b γ ε : ℝ}
    (hbdd : Bornology.IsBounded (f '' Set.Icc a b))
    (hmono : IsMonofractalOn f (Set.Icc a b) γ) (hε : 0 < ε) :
    (⋃ N : ℕ, uniformOscSublevelSet f a b (γ - ε) N) = Set.Icc a b := by
  refine Set.Subset.antisymm (Set.iUnion_subset fun _ _ hx ↦ hx.1) fun x hx ↦ ?_
  rw [Set.mem_iUnion]
  have hlt : ((γ - ε : ℝ) : EReal) < localHolderExponentWithin f (Set.Icc a b) x := by
    rw [(isMonofractalOn_iff.mp hmono).2 x hx]; exact_mod_cast sub_lt_self γ hε
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp
    (eventually_localOscWithin_le_rpow_of_lt_localHolderExponentWithin hbdd hlt)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
  refine ⟨N, hx, fun η hη ↦ hball ⟨?_, hη.1⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hη.1]
  exact hη.2.trans_lt hN

private lemma exists_dyadicInterval_subset_uniformOscSublevelSet {f : ℝ → ℝ} {a b γ ε : ℝ}
    (hab : a < b) (hf : ContinuousOn f (Set.Icc a b))
    (hmono : IsMonofractalOn f (Set.Icc a b) γ) (hε : 0 < ε) :
    ∃ (N : ℕ) (u v : ℝ),
      u < v ∧ Set.Icc u v ∈ dyadicIntervals (Set.Icc a b) ∧
        Set.Icc u v ⊆ uniformOscSublevelSet f a b (γ - ε) N := by
  have hbdd := (isCompact_Icc.image_of_continuousOn hf).isBounded
  have hex_int : ∃ N : ℕ, (interior (uniformOscSublevelSet f a b (γ - ε) N)).Nonempty := by
    by_contra! hemp
    have hnd : ∀ N : ℕ, IsNowhereDense (uniformOscSublevelSet f a b (γ - ε) N) := fun N ↦ by
      rw [IsNowhereDense, (isClosed_uniformOscSublevelSet hf (γ - ε) N).closure_eq, hemp N]
    have hiU : interior (⋃ N : ℕ, uniformOscSublevelSet f a b (γ - ε) N) = ∅ :=
      interior_iUnion_of_isClosed (isClosed_uniformOscSublevelSet hf (γ - ε)) hnd
    rw [iUnion_uniformOscSublevelSet_eq_Icc hbdd hmono hε, interior_Icc] at hiU
    exact (Set.nonempty_Ioo.mpr hab).ne_empty hiU
  obtain ⟨N, x₀, hx₀⟩ := hex_int
  have hx₀_Icc : x₀ ∈ Set.Icc a b := (interior_subset hx₀).1
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
  have hba : 0 < b - a := sub_pos.mpr hab
  obtain ⟨m, hm_pow⟩ := exists_pow_lt_of_lt_one (div_pos hr hba) (by norm_num : (1 / 2 : ℝ) < 1)
  have hm_lt : (b - a) / (2 : ℝ) ^ m < r := by
    have hpow_eq : (b - a) / (2 : ℝ) ^ m = (b - a) * (1 / 2 : ℝ) ^ m := by
      rw [one_div, inv_pow, div_eq_mul_inv]
    exact hpow_eq ▸ (lt_div_iff₀' hba).mp hm_pow
  have hx₀_union : x₀ ∈ ⋃ i : Fin (2 ^ m), dyadicSubinterval (Set.Icc a b) m i := by
    rwa [iUnion_dyadicSubinterval_Icc hab.le m]
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx₀_union
  let u : ℝ := a + (i : ℝ) * (b - a) / (2 : ℝ) ^ m
  let v : ℝ := a + ((i : ℝ) + 1) * (b - a) / (2 : ℝ) ^ m
  have hJ_eq : dyadicSubinterval (Set.Icc a b) m i = Set.Icc u v :=
    dyadicSubinterval_Icc_eq hab.le m i
  have hvu : v - u = (b - a) / (2 : ℝ) ^ m := by dsimp [u, v]; ring
  have huv : u < v := by
    have : 0 < (b - a) / (2 : ℝ) ^ m := by positivity
    linarith
  refine ⟨N, u, v, huv, hJ_eq ▸ (mem_dyadicIntervals_Icc_iff hab.le).mpr ⟨m, i, rfl⟩,
    fun y hy ↦ hball ?_⟩
  rw [hJ_eq] at hi
  rw [Metric.mem_ball, Real.dist_eq]
  have hdiff : |y - x₀| ≤ v - u :=
    abs_sub_le_iff.mpr ⟨by linarith [hy.2, hi.1], by linarith [hi.2, hy.1]⟩
  exact hdiff.trans_lt (hvu ▸ hm_lt)

private lemma avgOsc_le_rpow_of_subset_uniformOscSublevelSet {f : ℝ → ℝ} {a b u v α : ℝ} {N k : ℕ}
    (hbdd : Bornology.IsBounded (f '' Set.Icc a b)) (huv : u < v)
    (hsub : Set.Icc u v ⊆ uniformOscSublevelSet f a b α N)
    (hk : (v - u) / (2 : ℝ) ^ (k + 1) ≤ 1 / ((N : ℝ) + 1)) :
    avgOsc f (Set.Icc u v) (k + 1) ≤ ((v - u) / (2 : ℝ) ^ (k + 1)) ^ α := by
  let η_k : ℝ := (v - u) / (2 : ℝ) ^ (k + 1)
  have hvu : 0 < v - u := sub_pos.mpr huv
  have hη_pos : 0 < η_k := by positivity
  have hterm : ∀ j : Fin (2 ^ (k + 1)),
      oscOn f (dyadicSubinterval (Set.Icc u v) (k + 1) j) ≤ η_k ^ α := by
    intro j
    have hJj_sub_uv := dyadicSubinterval_Icc_subset huv.le (k + 1) j
    have hJj_sub_ab : dyadicSubinterval (Set.Icc u v) (k + 1) j ⊆ Set.Icc a b :=
      fun _ ht ↦ (hsub (hJj_sub_uv ht)).1
    rw [oscOn_le_iff (hbdd.subset (Set.image_mono hJj_sub_ab)) (Real.rpow_nonneg hη_pos.le α)]
    intro x hx y hy
    rcases eq_or_ne x y with rfl | hne
    · simp only [sub_self, abs_zero]; exact Real.rpow_nonneg hη_pos.le α
    · have hxy_le : |x - y| ≤ η_k := by
        rw [dyadicSubinterval_Icc_eq huv.le (k + 1) j] at hx hy
        have hlen : u + ((j : ℝ) + 1) * (v - u) / (2 : ℝ) ^ (k + 1) -
            (u + (j : ℝ) * (v - u) / (2 : ℝ) ^ (k + 1)) = η_k := by dsimp [η_k]; ring
        exact abs_sub_le_iff.mpr ⟨by linarith [hx.2, hy.1], by linarith [hy.2, hx.1]⟩
      exact (abs_sub_le_localOscWithin hbdd (hJj_sub_ab hy) (abs_sub_pos.mpr hne) hxy_le).trans
        ((hsub (hJj_sub_uv hx)).2 η_k ⟨hη_pos, hk⟩)
  rw [avgOsc_def]
  calc
    ((2 : ℝ) ^ (k + 1))⁻¹ * ∑ j : Fin (2 ^ (k + 1)),
        oscOn f (dyadicSubinterval (Set.Icc u v) (k + 1) j)
      ≤ ((2 : ℝ) ^ (k + 1))⁻¹ * ∑ _ : Fin (2 ^ (k + 1)), η_k ^ α :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hterm j) (by positivity)
    _ = η_k ^ α := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
        Nat.cast_ofNat, inv_mul_cancel_left₀ (by positivity)]

private lemma tendsto_div_two_pow_succ (L : ℝ) :
    Filter.Tendsto (fun k : ℕ ↦ L / (2 : ℝ) ^ (k + 1)) Filter.atTop (nhds 0) := by
  have hrew : (fun k : ℕ ↦ L / (2 : ℝ) ^ (k + 1)) = fun k : ℕ ↦ (L / 2) * (1 / 2 : ℝ) ^ k := by
    ext k; rw [pow_succ, one_div, inv_pow]; ring
  rw [hrew]
  simpa only [mul_zero] using Filter.Tendsto.const_mul (L / 2)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num))

private lemma exponent_le_of_eventually_rpow_le {L C α β : ℝ} (hL : 0 < L)
    (hev : ∀ᶠ k : ℕ in Filter.atTop,
      (L / (2 : ℝ) ^ (k + 1)) ^ β ≤ C * (L / (2 : ℝ) ^ (k + 1)) ^ α) :
    α ≤ β := by
  by_contra! hlt
  have hdiff_pos : 0 < α - β := sub_pos.mpr hlt
  let η : ℕ → ℝ := fun k ↦ L / (2 : ℝ) ^ (k + 1)
  have hrpow_tend : Filter.Tendsto (fun k : ℕ ↦ C * (η k) ^ (α - β)) Filter.atTop (nhds 0) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ C * t ^ (α - β)) 0 :=
      continuousAt_const.mul (Real.continuousAt_rpow_const 0 (α - β) (Or.inr hdiff_pos.le))
    simpa only [Function.comp_def, Real.zero_rpow hdiff_pos.ne', mul_zero] using
      hcont.tendsto.comp (tendsto_div_two_pow_succ L)
  have hlt_one : ∀ᶠ k : ℕ in Filter.atTop, C * (η k) ^ (α - β) < 1 :=
    hrpow_tend.eventually (gt_mem_nhds zero_lt_one)
  have hge_one : ∀ᶠ k : ℕ in Filter.atTop, 1 ≤ C * (η k) ^ (α - β) := by
    refine hev.mono fun k hk ↦ ?_
    have hη_pos : 0 < η k := div_pos hL (by positivity)
    calc
      (1 : ℝ) = (η k) ^ (β + -β) := by rw [add_neg_cancel, Real.rpow_zero]
      _ = (η k) ^ β * (η k) ^ (-β) := Real.rpow_add hη_pos β (-β)
      _ ≤ C * (η k) ^ α * (η k) ^ (-β) :=
        mul_le_mul_of_nonneg_right hk (Real.rpow_nonneg hη_pos.le (-β))
      _ = C * ((η k) ^ α * (η k) ^ (-β)) := mul_assoc _ _ _
      _ = C * (η k) ^ (α - β) := by rw [← Real.rpow_add hη_pos, sub_eq_add_neg]
  obtain ⟨k, hk_lt, hk_ge⟩ := (hlt_one.and hge_one).exists
  exact hk_lt.not_ge hk_ge

/-- On a nondegenerate closed interval `[a, b]` (`a < b`), if a continuous function `f` is
monofractal with exponent `γ` and uniformly oscillating with exponent `β`, then `γ ≤ β`. -/
theorem le_of_isMonofractalOn_of_isUniformlyOscillatingOn_Icc {f : ℝ → ℝ} {a b γ β : ℝ}
    (hab : a < b) (hf : ContinuousOn f (Set.Icc a b))
    (hmono : IsMonofractalOn f (Set.Icc a b) γ)
    (huo : IsUniformlyOscillatingOn f (Set.Icc a b) β) :
    γ ≤ β := by
  by_contra! hlt
  let ε : ℝ := (γ - β) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hlt)
  obtain ⟨N, u, v, huv, hJ_dyad, hJ_sub⟩ :=
    exists_dyadicInterval_subset_uniformOscSublevelSet hab hf hmono hε
  obtain ⟨hbdd, huo_dyad⟩ := isUniformlyOscillatingOn_iff.mp huo
  obtain ⟨C, hC_pos, hC_ev⟩ := (huo_dyad (Set.Icc u v) hJ_dyad).isBigO_symm.exists_pos
  rw [Asymptotics.isBigOWith_iff] at hC_ev
  have hvu : 0 < v - u := sub_pos.mpr huv
  have hN_pos : 0 < 1 / ((N : ℝ) + 1) := by positivity
  have hscale_ev : ∀ᶠ k : ℕ in Filter.atTop,
      (v - u) / (2 : ℝ) ^ (k + 1) ≤ 1 / ((N : ℝ) + 1) :=
    ((tendsto_div_two_pow_succ (v - u)).eventually (gt_mem_nhds hN_pos)).mono fun _ h ↦ h.le
  have hcomp_ev : ∀ᶠ k : ℕ in Filter.atTop,
      ((v - u) / (2 : ℝ) ^ (k + 1)) ^ β ≤ C * ((v - u) / (2 : ℝ) ^ (k + 1)) ^ (γ - ε) := by
    filter_upwards [hC_ev, hscale_ev] with k hk_lo hk_scale
    have hvol : MeasureTheory.volume.real (Set.Icc u v) = v - u := Real.volume_real_Icc_of_le huv.le
    have hη_pos : 0 < (v - u) / (2 : ℝ) ^ (k + 1) := div_pos hvu (by positivity)
    have hlo : ((v - u) / (2 : ℝ) ^ (k + 1)) ^ β ≤ C * avgOsc f (Set.Icc u v) (k + 1) := by
      simpa only [hvol, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hη_pos β),
        abs_of_nonneg (avgOsc_nonneg f (Set.Icc u v) (k + 1))] using hk_lo
    have hhi : avgOsc f (Set.Icc u v) (k + 1) ≤ ((v - u) / (2 : ℝ) ^ (k + 1)) ^ (γ - ε) :=
      avgOsc_le_rpow_of_subset_uniformOscSublevelSet hbdd huv hJ_sub hk_scale
    exact hlo.trans (mul_le_mul_of_nonneg_left hhi hC_pos.le)
  have hle : γ - ε ≤ β := exponent_le_of_eventually_rpow_le hvu hcomp_ev
  dsimp [ε] at hle
  linarith

/-- On a compact order-connected subset `I` of `ℝ` with nonempty interior, if a continuous
function `f` is monofractal with exponent `γ` and uniformly oscillating with exponent `β`, then
`γ ≤ β`. -/
theorem le_of_isMonofractalOn_of_isUniformlyOscillatingOn {f : ℝ → ℝ} {I : Set ℝ} {γ β : ℝ}
    (hK : IsCompact I) (hO : I.OrdConnected) (hI : (interior I).Nonempty)
    (hf : ContinuousOn f I) (hmono : IsMonofractalOn f I γ)
    (huo : IsUniformlyOscillatingOn f I β) :
    γ ≤ β := by
  obtain ⟨a, b, hab, rfl⟩ := eq_Icc_of_isCompact_ordConnected_interior_nonempty hK hO hI
  exact le_of_isMonofractalOn_of_isUniformlyOscillatingOn_Icc hab hf hmono huo

/-! ### 3. Borel–Cantelli upper bound `β ≤ γ` and exponent equality -/

private lemma frequently_dyadic_rpow_le_localOscWithin {f : ℝ → ℝ} {a b γ ε x : ℝ}
    (hab : a < b) (hbdd : Bornology.IsBounded (f '' Set.Icc a b))
    (hmono : IsMonofractalOn f (Set.Icc a b) γ) (hx : x ∈ Set.Icc a b) (hε : 0 < ε) :
    ∃ᶠ k : ℕ in Filter.atTop,
      ((b - a) / (2 : ℝ) ^ (k + 1)) ^ (γ + ε) ≤
        localOscWithin f (Set.Icc a b) x ((b - a) / (2 : ℝ) ^ (k + 1)) := by
  obtain ⟨hγ_Icc, hγ_pt⟩ := isMonofractalOn_iff.mp hmono
  have hε₂ : 0 < ε / 2 := half_pos hε
  have hlt : localHolderExponentWithin f (Set.Icc a b) x < ((γ + ε / 2 : ℝ) : EReal) := by
    rw [hγ_pt x hx]
    exact_mod_cast lt_add_of_pos_right γ hε₂
  have hfreq := frequently_rpow_le_localOscWithin_of_localHolderExponentWithin_lt hbdd hlt
  let η : ℕ → ℝ := fun k ↦ (b - a) / (2 : ℝ) ^ (k + 1)
  have hba : 0 < b - a := sub_pos.mpr hab
  have hη_pos : ∀ k : ℕ, 0 < η k := fun k ↦ div_pos hba (by positivity)
  have hη_tend : Filter.Tendsto η Filter.atTop (nhds 0) := tendsto_div_two_pow_succ (b - a)
  have hrpow_tend : Filter.Tendsto (fun k : ℕ ↦ (η k) ^ (ε / 2)) Filter.atTop (nhds 0) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ t ^ (ε / 2)) 0 :=
      Real.continuousAt_rpow_const 0 (ε / 2) (Or.inr hε₂.le)
    simpa only [Function.comp_def, Real.zero_rpow hε₂.ne'] using hcont.tendsto.comp hη_tend
  have hfac_pos : 0 < (1 / 2 : ℝ) ^ (γ + ε / 2) := Real.rpow_pos_of_pos (by norm_num) _
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (hrpow_tend.eventually (gt_mem_nhds hfac_pos))
  rw [Filter.frequently_atTop]
  intro K
  let K₁ : ℕ := max K K₀
  obtain ⟨δ, hδ_osc, hδ_Ioo⟩ :=
    (hfreq.and_eventually (Ioo_mem_nhdsGT (hη_pos K₁))).exists
  have hex : ∃ m : ℕ, η (K₁ + m) < δ := by
    have hshift : Filter.Tendsto (fun m : ℕ ↦ η (K₁ + m)) Filter.atTop (nhds 0) := by
      simpa only [Function.comp_def, add_comm K₁] using
        hη_tend.comp (Filter.tendsto_add_atTop_nat K₁)
    exact (hshift.eventually (gt_mem_nhds hδ_Ioo.1)).exists
  classical
  let m : ℕ := Nat.find hex
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by
    have hlt0 : η (K₁ + 0) < δ := hm0 ▸ Nat.find_spec hex
    exact (hδ_Ioo.2.trans hlt0).false
  let k : ℕ := K₁ + (m - 1)
  have hk_ge_K : K ≤ k := (le_max_left K K₀).trans (Nat.le_add_right _ _)
  have hk_ge_K₀ : K₀ ≤ k := (le_max_right K K₀).trans (Nat.le_add_right _ _)
  have hk_succ : K₁ + m = k + 1 := by dsimp [k]; omega
  have hη_succ_lt : η (k + 1) < δ := hk_succ ▸ Nat.find_spec hex
  have hδ_le_η : δ ≤ η k := not_lt.mp (Nat.find_min hex (Nat.sub_lt hm_pos zero_lt_one))
  have hη_half : η (k + 1) = (1 / 2 : ℝ) * η k := by dsimp [η]; rw [pow_succ]; ring
  have hexp_nonneg : 0 ≤ γ + ε / 2 := by linarith [hγ_Icc.1]
  refine ⟨k, hk_ge_K, ?_⟩
  calc
    (η k) ^ (γ + ε) = (η k) ^ (ε / 2 + (γ + ε / 2)) := by congr 1; ring
    _ = (η k) ^ (ε / 2) * (η k) ^ (γ + ε / 2) := Real.rpow_add (hη_pos k) _ _
    _ ≤ (1 / 2 : ℝ) ^ (γ + ε / 2) * (η k) ^ (γ + ε / 2) :=
      mul_le_mul_of_nonneg_right (hK₀ k hk_ge_K₀).le
        (Real.rpow_nonneg (hη_pos k).le _)
    _ = ((1 / 2 : ℝ) * η k) ^ (γ + ε / 2) :=
      (Real.mul_rpow (by norm_num) (hη_pos k).le).symm
    _ = (η (k + 1)) ^ (γ + ε / 2) := by rw [hη_half]
    _ ≤ δ ^ (γ + ε / 2) :=
      Real.rpow_le_rpow (hη_pos (k + 1)).le hη_succ_lt.le hexp_nonneg
    _ ≤ localOscWithin f (Set.Icc a b) x δ := hδ_osc
    _ ≤ localOscWithin f (Set.Icc a b) x (η k) := localOscWithin_mono hbdd hδ_le_η

private def dyadicNeighborFinset (n : ℕ) (ℓ : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun p : Fin n ↦ (p : ℕ) ≤ (ℓ : ℕ) + 1 ∧ (ℓ : ℕ) ≤ (p : ℕ) + 1

private lemma mem_dyadicNeighborFinset_iff {n : ℕ} {p ℓ : Fin n} :
    p ∈ dyadicNeighborFinset n ℓ ↔ (p : ℕ) ≤ (ℓ : ℕ) + 1 ∧ (ℓ : ℕ) ≤ (p : ℕ) + 1 := by
  simp [dyadicNeighborFinset]

private lemma self_mem_dyadicNeighborFinset {n : ℕ} (ℓ : Fin n) :
    ℓ ∈ dyadicNeighborFinset n ℓ := by
  rw [mem_dyadicNeighborFinset_iff]
  omega

private lemma mem_dyadicNeighborFinset_comm {n : ℕ} {p ℓ : Fin n} :
    p ∈ dyadicNeighborFinset n ℓ ↔ ℓ ∈ dyadicNeighborFinset n p := by
  rw [mem_dyadicNeighborFinset_iff, mem_dyadicNeighborFinset_iff, and_comm]

private lemma card_dyadicNeighborFinset_le_three (n : ℕ) (ℓ : Fin n) :
    (dyadicNeighborFinset n ℓ).card ≤ 3 := by
  have hle : (dyadicNeighborFinset n ℓ).card ≤
      (Finset.Icc ((ℓ : ℕ) - 1) ((ℓ : ℕ) + 1)).card := by
    refine Finset.card_le_card_of_injOn Fin.val (fun p hp ↦ ?_) Fin.val_injective.injOn
    rw [Finset.mem_coe, mem_dyadicNeighborFinset_iff] at hp
    rw [Finset.mem_coe, Finset.mem_Icc]
    omega
  rw [Nat.card_Icc] at hle
  omega

private lemma localOscWithin_le_sum_dyadicNeighborFinset {f : ℝ → ℝ} {a b x : ℝ}
    (hab : a < b) (hbdd : Bornology.IsBounded (f '' Set.Icc a b)) (k : ℕ)
    (ℓ : Fin (2 ^ (k + 1))) (hx : x ∈ dyadicSubinterval (Set.Icc a b) (k + 1) ℓ) :
    localOscWithin f (Set.Icc a b) x ((b - a) / (2 : ℝ) ^ (k + 1)) ≤
      ∑ p ∈ dyadicNeighborFinset (2 ^ (k + 1)) ℓ,
        oscOn f (dyadicSubinterval (Set.Icc a b) (k + 1) p) := by
  let n : ℕ := 2 ^ (k + 1)
  let η_k : ℝ := (b - a) / (2 : ℝ) ^ (k + 1)
  have hbdd_sub : ∀ p : Fin n,
      Bornology.IsBounded (f '' dyadicSubinterval (Set.Icc a b) (k + 1) p) := fun p ↦
    hbdd.subset (Set.image_mono (dyadicSubinterval_Icc_subset hab.le (k + 1) p))
  have hsum_nonneg : 0 ≤ ∑ p ∈ dyadicNeighborFinset n ℓ,
      oscOn f (dyadicSubinterval (Set.Icc a b) (k + 1) p) :=
    Finset.sum_nonneg fun p _ ↦ oscOn_nonneg f _
  rw [localOscWithin_le_iff hbdd hsum_nonneg]
  intro y hy _ hxy_le
  obtain ⟨hxy₁, hxy₂⟩ := abs_sub_le_iff.mp hxy_le
  have hx_Icc : x ∈ Set.Icc (a + (ℓ : ℝ) * η_k) (a + ((ℓ : ℝ) + 1) * η_k) := by
    simpa only [dyadicSubinterval_Icc_eq hab.le (k + 1) ℓ, mul_div_assoc] using hx
  have hη_nonneg : 0 ≤ η_k := div_nonneg (sub_nonneg.mpr hab.le) (by positivity)
  have hbridge : ∀ (p : Fin n) (z : ℝ),
      z ∈ dyadicSubinterval (Set.Icc a b) (k + 1) ℓ →
      z ∈ dyadicSubinterval (Set.Icc a b) (k + 1) p →
      y ∈ dyadicSubinterval (Set.Icc a b) (k + 1) p →
      p ∈ dyadicNeighborFinset n ℓ → p ≠ ℓ →
      |f x - f y| ≤ ∑ q ∈ dyadicNeighborFinset n ℓ,
        oscOn f (dyadicSubinterval (Set.Icc a b) (k + 1) q) := by
    intro p z hz_ℓ hz_p hy_p hp_mem hp_ne
    classical
    have hsub : ({ℓ, p} : Finset (Fin n)) ⊆ dyadicNeighborFinset n ℓ := by
      intro q hq
      rcases Finset.mem_insert.mp hq with hqℓ | hqp
      · exact hqℓ ▸ self_mem_dyadicNeighborFinset ℓ
      · exact (Finset.mem_singleton.mp hqp) ▸ hp_mem
    calc
      |f x - f y| = |(f x - f z) + (f z - f y)| := by ring_nf
      _ ≤ |f x - f z| + |f z - f y| := abs_add_le _ _
      _ ≤ oscOn f (dyadicSubinterval (Set.Icc a b) (k + 1) ℓ) +
            oscOn f (dyadicSubinterval (Set.Icc a b) (k + 1) p) :=
        add_le_add (abs_sub_le_oscOn (hbdd_sub ℓ) hx hz_ℓ)
          (abs_sub_le_oscOn (hbdd_sub p) hz_p hy_p)
      _ = ∑ q ∈ ({ℓ, p} : Finset (Fin n)),
            oscOn f (dyadicSubinterval (Set.Icc a b) (k + 1) q) := by
        rw [Finset.sum_pair hp_ne.symm]
      _ ≤ ∑ q ∈ dyadicNeighborFinset n ℓ, oscOn f (dyadicSubinterval (Set.Icc a b) (k + 1) q) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ oscOn_nonneg f _
  by_cases hy_lt : y < a + (ℓ : ℝ) * η_k
  · have hℓ_pos : 1 ≤ (ℓ : ℕ) := by
      by_contra hℓ0
      have h0 : (ℓ : ℕ) = 0 := by omega
      simp only [h0, Nat.cast_zero, zero_mul, add_zero] at hy_lt
      exact hy_lt.not_ge hy.1
    let p : Fin n := ⟨(ℓ : ℕ) - 1, by have := ℓ.isLt; omega⟩
    have hp_cast : (p : ℝ) + 1 = (ℓ : ℝ) := by exact_mod_cast Nat.sub_add_cancel hℓ_pos
    have hp_eq : (p : ℝ) = (ℓ : ℝ) - 1 := by linarith
    let z : ℝ := a + (ℓ : ℝ) * η_k
    refine hbridge p z ?_ ?_ ?_ ?_ ?_
    · rw [dyadicSubinterval_Icc_eq hab.le (k + 1) ℓ]; simp only [mul_div_assoc]
      exact ⟨le_rfl, by dsimp [z, η_k]; linarith⟩
    · rw [dyadicSubinterval_Icc_eq hab.le (k + 1) p]; simp only [mul_div_assoc, hp_cast]
      exact ⟨by rw [hp_eq]; dsimp [z, η_k]; linarith, le_rfl⟩
    · rw [dyadicSubinterval_Icc_eq hab.le (k + 1) p]; simp only [mul_div_assoc, hp_cast]
      exact ⟨by rw [hp_eq]; dsimp [η_k] at hx_Icc hxy₁ ⊢; linarith [hx_Icc.1], hy_lt.le⟩
    · rw [mem_dyadicNeighborFinset_iff]; dsimp [p]; omega
    · intro heq; have hval := congrArg Fin.val heq; dsimp [p] at hval; omega
  · by_cases hy_gt : a + ((ℓ : ℝ) + 1) * η_k < y
    · have hℓ_lt : (ℓ : ℕ) + 1 < n := by
        by_contra hge
        dsimp [n] at hge
        have heq_n : (ℓ : ℕ) + 1 = 2 ^ (k + 1) := by have := ℓ.isLt; omega
        have heq_real : ((ℓ : ℝ) + 1) = (2 : ℝ) ^ (k + 1) := by exact_mod_cast heq_n
        have hrhs : a + ((ℓ : ℝ) + 1) * η_k = b := by
          have hpow_ne : (2 : ℝ) ^ (k + 1) ≠ 0 := by positivity
          dsimp [η_k]; rw [heq_real, mul_div_cancel₀ _ hpow_ne]; ring
        exact (hrhs ▸ hy_gt).not_ge hy.2
      let p : Fin n := ⟨(ℓ : ℕ) + 1, hℓ_lt⟩
      have hp_cast : (p : ℝ) = (ℓ : ℝ) + 1 := by simp [p]
      let z : ℝ := a + ((ℓ : ℝ) + 1) * η_k
      refine hbridge p z ?_ ?_ ?_ ?_ ?_
      · rw [dyadicSubinterval_Icc_eq hab.le (k + 1) ℓ]; simp only [mul_div_assoc]
        exact ⟨by dsimp [z, η_k]; linarith, le_rfl⟩
      · rw [dyadicSubinterval_Icc_eq hab.le (k + 1) p]; simp only [mul_div_assoc, hp_cast]
        exact ⟨le_rfl, by dsimp [z, η_k]; linarith⟩
      · rw [dyadicSubinterval_Icc_eq hab.le (k + 1) p]; simp only [mul_div_assoc, hp_cast]
        dsimp [η_k] at hx_Icc hxy₂ hy_gt ⊢
        exact ⟨hy_gt.le, by linarith [hx_Icc.2]⟩
      · rw [mem_dyadicNeighborFinset_iff]; dsimp [p]; omega
      · intro heq; have hval := congrArg Fin.val heq; dsimp [p] at hval; omega
    · have hy_ℓ : y ∈ dyadicSubinterval (Set.Icc a b) (k + 1) ℓ := by
        rw [dyadicSubinterval_Icc_eq hab.le (k + 1) ℓ]
        simp only [mul_div_assoc]
        exact ⟨not_lt.mp hy_lt, not_lt.mp hy_gt⟩
      exact (abs_sub_le_oscOn (hbdd_sub ℓ) hx hy_ℓ).trans
        (Finset.single_le_sum (fun _ _ ↦ oscOn_nonneg f _) (self_mem_dyadicNeighborFinset ℓ))

private lemma volume_dyadicHighOscSet_le {f : ℝ → ℝ} {a b α : ℝ} (hab : a < b)
    (hbdd : Bornology.IsBounded (f '' Set.Icc a b)) (k : ℕ) :
    MeasureTheory.volume
      {x ∈ Set.Icc a b |
        ((b - a) / (2 : ℝ) ^ (k + 1)) ^ α ≤
          localOscWithin f (Set.Icc a b) x ((b - a) / (2 : ℝ) ^ (k + 1))} ≤
      ENNReal.ofReal
        (9 * (b - a) * (((b - a) / (2 : ℝ) ^ (k + 1)) ^ α)⁻¹ *
          avgOsc f (Set.Icc a b) (k + 1)) := by
  classical
  let n : ℕ := 2 ^ (k + 1)
  let η_k : ℝ := (b - a) / (2 : ℝ) ^ (k + 1)
  have hba : 0 < b - a := sub_pos.mpr hab
  have hη_pos : 0 < η_k := div_pos hba (by positivity)
  have hrpow_pos : 0 < η_k ^ α := Real.rpow_pos_of_pos hη_pos α
  let E : Set ℝ := {x ∈ Set.Icc a b | η_k ^ α ≤ localOscWithin f (Set.Icc a b) x η_k}
  let B : Finset (Fin n) :=
    Finset.univ.filter fun p : Fin n ↦
      η_k ^ α / 3 ≤ oscOn f (dyadicSubinterval (Set.Icc a b) (k + 1) p)
  let U : Finset (Fin n) := B.biUnion (dyadicNeighborFinset n)
  have hE_sub : E ⊆ ⋃ ℓ ∈ U, dyadicSubinterval (Set.Icc a b) (k + 1) ℓ := by
    intro x hx
    have hx_union : x ∈ ⋃ ℓ : Fin n, dyadicSubinterval (Set.Icc a b) (k + 1) ℓ := by
      rw [iUnion_dyadicSubinterval_Icc hab.le (k + 1)]
      exact hx.1
    obtain ⟨ℓ, hℓ⟩ := Set.mem_iUnion.mp hx_union
    have hsum_ge : η_k ^ α ≤
        ∑ p ∈ dyadicNeighborFinset n ℓ, oscOn f (dyadicSubinterval (Set.Icc a b) (k + 1) p) :=
      hx.2.trans (localOscWithin_le_sum_dyadicNeighborFinset hab hbdd k ℓ hℓ)
    have hex_heavy : ∃ p ∈ dyadicNeighborFinset n ℓ,
        η_k ^ α / 3 ≤ oscOn f (dyadicSubinterval (Set.Icc a b) (k + 1) p) := by
      by_contra! hall_lt
      have hne : (dyadicNeighborFinset n ℓ).Nonempty := ⟨ℓ, self_mem_dyadicNeighborFinset ℓ⟩
      have hsum_lt :
          ∑ p ∈ dyadicNeighborFinset n ℓ, oscOn f (dyadicSubinterval (Set.Icc a b) (k + 1) p) <
            ∑ _ ∈ dyadicNeighborFinset n ℓ, (η_k ^ α / 3) :=
        Finset.sum_lt_sum_of_nonempty hne fun p hp ↦ hall_lt p hp
      rw [Finset.sum_const, nsmul_eq_mul] at hsum_lt
      have hcard_le : ((dyadicNeighborFinset n ℓ).card : ℝ) ≤ 3 := by
        exact_mod_cast card_dyadicNeighborFinset_le_three n ℓ
      have hlt_self : η_k ^ α < η_k ^ α :=
        calc
          η_k ^ α ≤ ∑ p ∈ dyadicNeighborFinset n ℓ,
              oscOn f (dyadicSubinterval (Set.Icc a b) (k + 1) p) := hsum_ge
          _ < ((dyadicNeighborFinset n ℓ).card : ℝ) * (η_k ^ α / 3) := hsum_lt
          _ ≤ 3 * (η_k ^ α / 3) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
          _ = η_k ^ α := by ring
      exact hlt_self.false
    obtain ⟨p, hp_nb, hp_heavy⟩ := hex_heavy
    refine Set.mem_iUnion₂.mpr ⟨ℓ, Finset.mem_biUnion.mpr ⟨p, ?_, ?_⟩, hℓ⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp_heavy⟩
    · exact mem_dyadicNeighborFinset_comm.mp hp_nb
  have hU_card : U.card ≤ 3 * B.card := by
    calc
      U.card ≤ ∑ p ∈ B, (dyadicNeighborFinset n p).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ B, 3 := Finset.sum_le_sum fun p _ ↦ card_dyadicNeighborFinset_le_three n p
      _ = 3 * B.card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hvol_sub : ∀ ℓ : Fin n,
      MeasureTheory.volume (dyadicSubinterval (Set.Icc a b) (k + 1) ℓ) =
        ENNReal.ofReal η_k := by
    intro ℓ
    rw [dyadicSubinterval_Icc_eq hab.le (k + 1) ℓ, Real.volume_Icc]
    congr 1
    dsimp [η_k]
    ring
  have hmarkov : (B.card : ℝ) * (η_k ^ α / 3) ≤
      (2 : ℝ) ^ (k + 1) * avgOsc f (Set.Icc a b) (k + 1) := by
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
    calc
      (B.card : ℝ) * (η_k ^ α / 3) = ∑ _ ∈ B, (η_k ^ α / 3) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ B, oscOn f (dyadicSubinterval (Set.Icc a b) (k + 1) p) :=
        Finset.sum_le_sum fun p hp ↦ (Finset.mem_filter.mp hp).2
      _ ≤ ∑ p : Fin n, oscOn f (dyadicSubinterval (Set.Icc a b) (k + 1) p) :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ oscOn_nonneg f _
      _ = (2 : ℝ) ^ (k + 1) * avgOsc f (Set.Icc a b) (k + 1) := by
        rw [avgOsc_def, ← mul_assoc, mul_inv_cancel₀ hpow_pos.ne', one_mul]
  have hreal_bound :
      3 * η_k * (B.card : ℝ) ≤
        9 * (b - a) * (η_k ^ α)⁻¹ * avgOsc f (Set.Icc a b) (k + 1) := by
    have hη_pow : η_k * (2 : ℝ) ^ (k + 1) = b - a := by
      dsimp [η_k]
      exact div_mul_cancel₀ (b - a) (by positivity)
    calc
      3 * η_k * (B.card : ℝ)
        = 9 * η_k * (η_k ^ α)⁻¹ * ((B.card : ℝ) * (η_k ^ α / 3)) := by
          field_simp [hrpow_pos.ne']
          ring
      _ ≤ 9 * η_k * (η_k ^ α)⁻¹ * ((2 : ℝ) ^ (k + 1) * avgOsc f (Set.Icc a b) (k + 1)) :=
        mul_le_mul_of_nonneg_left hmarkov (by positivity)
      _ = 9 * (η_k * (2 : ℝ) ^ (k + 1)) * (η_k ^ α)⁻¹ * avgOsc f (Set.Icc a b) (k + 1) := by ring
      _ = 9 * (b - a) * (η_k ^ α)⁻¹ * avgOsc f (Set.Icc a b) (k + 1) := by rw [hη_pow]
  calc
    MeasureTheory.volume E
      ≤ MeasureTheory.volume (⋃ ℓ ∈ U, dyadicSubinterval (Set.Icc a b) (k + 1) ℓ) :=
      MeasureTheory.measure_mono hE_sub
    _ ≤ ∑ ℓ ∈ U, MeasureTheory.volume (dyadicSubinterval (Set.Icc a b) (k + 1) ℓ) :=
      MeasureTheory.measure_biUnion_finset_le U _
    _ = ∑ _ ∈ U, ENNReal.ofReal η_k := Finset.sum_congr rfl fun ℓ _ ↦ hvol_sub ℓ
    _ = U.card • ENNReal.ofReal η_k := Finset.sum_const _
    _ ≤ (3 * B.card) • ENNReal.ofReal η_k := nsmul_le_nsmul_left (by positivity) hU_card
    _ = ENNReal.ofReal (3 * η_k * (B.card : ℝ)) := by
      rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      push_cast
      ring_nf
    _ ≤ ENNReal.ofReal (9 * (b - a) * (η_k ^ α)⁻¹ * avgOsc f (Set.Icc a b) (k + 1)) :=
      ENNReal.ofReal_le_ofReal hreal_bound

/-- On a nondegenerate closed interval `[a, b]` (`a < b`), if `f` is monofractal with exponent `γ`
and uniformly oscillating with exponent `β`, then `β ≤ γ`. -/
theorem ge_of_isMonofractalOn_of_isUniformlyOscillatingOn_Icc {f : ℝ → ℝ} {a b γ β : ℝ}
    (hab : a < b) (hmono : IsMonofractalOn f (Set.Icc a b) γ)
    (huo : IsUniformlyOscillatingOn f (Set.Icc a b) β) :
    β ≤ γ := by
  by_contra! hlt
  obtain ⟨hbdd, huo_dyad⟩ := isUniformlyOscillatingOn_iff.mp huo
  let ε : ℝ := (β - γ) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hlt)
  let δ : ℝ := β - (γ + ε)
  have hδ : 0 < δ := by dsimp [δ, ε]; linarith
  let η : ℕ → ℝ := fun k ↦ (b - a) / (2 : ℝ) ^ (k + 1)
  have hba : 0 < b - a := sub_pos.mpr hab
  let E : ℕ → Set ℝ := fun k ↦
    {x ∈ Set.Icc a b |
      (η k) ^ (γ + ε) ≤ localOscWithin f (Set.Icc a b) x (η k)}
  obtain ⟨M, hM_pos, hM_ev⟩ :=
    (huo_dyad (Set.Icc a b) (mem_dyadicIntervals_self _)).isBigO.exists_pos
  rw [Asymptotics.isBigOWith_iff] at hM_ev
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp hM_ev
  let r : ℝ := (1 / 2 : ℝ) ^ δ
  have hr_nonneg : 0 ≤ r := Real.rpow_nonneg (by norm_num) δ
  have hr_lt_one : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hδ
  let C₀ : ℝ := 9 * (b - a) * M * ((b - a) / 2) ^ δ
  have hC₀_nonneg : 0 ≤ C₀ := by positivity
  have hvol_tail : ∀ k ≥ K₀, MeasureTheory.volume (E k) ≤ ENNReal.ofReal (C₀ * r ^ k) := by
    intro k hk
    have hη_pos : 0 < η k := div_pos hba (by positivity)
    have hvol_ab : MeasureTheory.volume.real (Set.Icc a b) = b - a :=
      Real.volume_real_Icc_of_le hab.le
    have havg_le : avgOsc f (Set.Icc a b) (k + 1) ≤ M * (η k) ^ β := by
      simpa only [η, hvol_ab, Real.norm_eq_abs,
        abs_of_nonneg (avgOsc_nonneg f (Set.Icc a b) (k + 1)),
        abs_of_pos (Real.rpow_pos_of_pos hη_pos β)] using hK₀ k hk
    have hη_split : η k = ((b - a) / 2) * (1 / 2 : ℝ) ^ k := by
      dsimp [η]; rw [pow_succ, one_div, inv_pow]; ring
    have hr_pow : ((1 / 2 : ℝ) ^ k) ^ δ = r ^ k := by
      dsimp [r]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
        Real.rpow_mul (by norm_num), Real.rpow_natCast]
    have hstep :
        9 * (b - a) * ((η k) ^ (γ + ε))⁻¹ * avgOsc f (Set.Icc a b) (k + 1) ≤ C₀ * r ^ k := by
      calc
        9 * (b - a) * ((η k) ^ (γ + ε))⁻¹ * avgOsc f (Set.Icc a b) (k + 1)
          ≤ 9 * (b - a) * ((η k) ^ (γ + ε))⁻¹ * (M * (η k) ^ β) :=
          mul_le_mul_of_nonneg_left havg_le (by positivity)
        _ = 9 * (b - a) * M * ((η k) ^ β * (η k) ^ (-(γ + ε))) := by
          rw [Real.rpow_neg hη_pos.le]; ring
        _ = 9 * (b - a) * M * (η k) ^ δ := by rw [← Real.rpow_add hη_pos, ← sub_eq_add_neg]
        _ = C₀ * r ^ k := by
          rw [hη_split, Real.mul_rpow (by positivity) (by positivity), hr_pow]; dsimp [C₀]; ring
    exact (volume_dyadicHighOscSet_le hab hbdd k).trans (ENNReal.ofReal_le_ofReal hstep)
  have htsum_ne_top : (∑' k : ℕ, MeasureTheory.volume (E k)) ≠ ⊤ := by
    let g₁ : ℕ → ℝ≥0∞ := fun k ↦ if k < K₀ then ENNReal.ofReal (b - a) else 0
    let g₂ : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (C₀ * r ^ k)
    have hdom : (fun k : ℕ ↦ MeasureTheory.volume (E k)) ≤ fun k : ℕ ↦ g₁ k + g₂ k := by
      intro k
      by_cases hk : k < K₀
      · simp only [g₁, hk, ↓reduceIte]
        have hE_le : MeasureTheory.volume (E k) ≤ ENNReal.ofReal (b - a) := by
          rw [← Real.volume_Icc]; exact MeasureTheory.measure_mono fun _ hx ↦ hx.1
        exact hE_le.trans le_self_add
      · simp only [g₁, g₂, hk, ↓reduceIte, zero_add]
        exact hvol_tail k (not_lt.mp hk)
    have hg₁_fin : (∑' k : ℕ, g₁ k) ≠ ⊤ := by
      rw [tsum_eq_sum fun k hk ↦ by
        have hk' : ¬ k < K₀ := Finset.mem_range.not.mp hk; simp only [g₁, hk', ↓reduceIte]]
      exact (ENNReal.sum_lt_top.mpr fun _ _ ↦ by dsimp [g₁]; split_ifs <;> simp).ne
    have hg₂_fin : (∑' k : ℕ, g₂ k) ≠ ⊤ := by
      have hsum : Summable (fun k : ℕ ↦ C₀ * r ^ k) :=
        (summable_geometric_of_lt_one hr_nonneg hr_lt_one).mul_left C₀
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum]
      exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hg₁_fin, hg₂_fin⟩)
      ((tsum_le_tsum hdom).trans_eq (tsum_add (f := g₁) (g := g₂)))
  have hlimsup_zero : MeasureTheory.volume (Filter.limsup E Filter.atTop) = 0 :=
    MeasureTheory.measure_limsup_atTop_eq_zero htsum_ne_top
  have hIcc_sub : Set.Icc a b ⊆ Filter.limsup E Filter.atTop := by
    intro x hx
    rw [Filter.mem_limsup_iff_frequently_mem]
    exact (frequently_dyadic_rpow_le_localOscWithin hab hbdd hmono hx hε).mono fun k hk ↦ ⟨hx, hk⟩
  have hvol_le_zero : MeasureTheory.volume (Set.Icc a b) ≤ 0 :=
    (MeasureTheory.measure_mono hIcc_sub).trans_eq hlimsup_zero
  rw [Real.volume_Icc] at hvol_le_zero
  exact (ENNReal.ofReal_pos.mpr hba).not_ge hvol_le_zero

/-- On a compact order-connected subset `I` of `ℝ` with nonempty interior, if `f` is monofractal
with exponent `γ` and uniformly oscillating with exponent `β`, then `β ≤ γ`. -/
theorem ge_of_isMonofractalOn_of_isUniformlyOscillatingOn {f : ℝ → ℝ} {I : Set ℝ} {γ β : ℝ}
    (hK : IsCompact I) (hO : I.OrdConnected) (hI : (interior I).Nonempty)
    (hmono : IsMonofractalOn f I γ) (huo : IsUniformlyOscillatingOn f I β) :
    β ≤ γ := by
  obtain ⟨a, b, hab, rfl⟩ := eq_Icc_of_isCompact_ordConnected_interior_nonempty hK hO hI
  exact ge_of_isMonofractalOn_of_isUniformlyOscillatingOn_Icc hab hmono huo

/-- On a nondegenerate closed interval `[a, b]` (`a < b`), if a continuous function `f` is
monofractal with exponent `γ` and uniformly oscillating with exponent `β`, then `β = γ`. -/
theorem eq_of_isMonofractalOn_of_isUniformlyOscillatingOn_Icc {f : ℝ → ℝ} {a b γ β : ℝ}
    (hab : a < b) (hf : ContinuousOn f (Set.Icc a b))
    (hmono : IsMonofractalOn f (Set.Icc a b) γ)
    (huo : IsUniformlyOscillatingOn f (Set.Icc a b) β) :
    β = γ :=
  le_antisymm
    (ge_of_isMonofractalOn_of_isUniformlyOscillatingOn_Icc hab hmono huo)
    (le_of_isMonofractalOn_of_isUniformlyOscillatingOn_Icc hab hf hmono huo)

/-- On a compact order-connected subset `I` of `ℝ` with nonempty interior, if a continuous
function `f` is monofractal with exponent `γ` and uniformly oscillating with exponent `β`, then
`β = γ`. -/
theorem eq_of_isMonofractalOn_of_isUniformlyOscillatingOn {f : ℝ → ℝ} {I : Set ℝ} {γ β : ℝ}
    (hK : IsCompact I) (hO : I.OrdConnected) (hI : (interior I).Nonempty)
    (hf : ContinuousOn f I) (hmono : IsMonofractalOn f I γ)
    (huo : IsUniformlyOscillatingOn f I β) :
    β = γ :=
  le_antisymm
    (ge_of_isMonofractalOn_of_isUniformlyOscillatingOn hK hO hI hmono huo)
    (le_of_isMonofractalOn_of_isUniformlyOscillatingOn hK hO hI hf hmono huo)

/-- By exponent coincidence between monofractality and uniform oscillation, the Oscillation
Principle Conjecture assuming uniform oscillation with some exponent `β ∈ (0, 1]` is equivalent to
the formulation requiring uniform oscillation with the same exponent `γ` as monofractality. -/
theorem oscillationPrincipleConjecture_iff_same_exponent :
    OscillationPrincipleConjecture ↔
      ∀ (I : Set ℝ), IsCompact I → I.OrdConnected → (interior I).Nonempty →
        ∀ (f : ℝ → ℝ), ContinuousOn f I →
        ∀ γ ∈ Set.Ioo 0 1, IsMonofractalOn f I γ →
        IsUniformlyOscillatingOn f I γ →
        OscillationPrincipleFor f I γ := by
  rw [oscillationPrincipleConjecture_iff]
  refine ⟨fun h I hK hO hI f hf γ hγ hmono huo ↦
      h I hK hO hI f hf γ hγ hmono ⟨γ, ⟨hγ.1, hγ.2.le⟩, huo⟩,
    fun h I hK hO hI f hf γ hγ hmono ⟨β, _, huo⟩ ↦ ?_⟩
  have hβγ : β = γ := eq_of_isMonofractalOn_of_isUniformlyOscillatingOn hK hO hI hf hmono huo
  exact h I hK hO hI f hf γ hγ hmono (hβγ ▸ huo)

/-! ### 4. Strong uniform oscillation implies uniform oscillation and monofractality -/

/-- Any strongly uniformly oscillating function on a compact order-connected set `I` with nonempty
interior is continuous on `I` and nowhere differentiable within `I`. -/
theorem continuousOn_and_not_differentiableWithinAt {f : ℝ → ℝ} {I : Set ℝ}
    (hK : IsCompact I) (hO : I.OrdConnected) (hI : (interior I).Nonempty) {β : ℝ}
    (hf : IsStronglyUniformlyOscillatingOn f I β) :
    ContinuousOn f I ∧ ∀ x ∈ I, ¬ DifferentiableWithinAt ℝ f I x :=
  ⟨hf.continuousOn hK hO hI, fun _ hx ↦ hf.not_differentiableWithinAt hK hO hI hx⟩

/-- Any strongly uniformly oscillating function on `[a, b]` (`a < b`) with exponent `β` is
monofractal on `[a, b]` with the same exponent `β`. -/
theorem isMonofractalOn_Icc_of_isStronglyUniformlyOscillatingOn {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) {β : ℝ} (hf : IsStronglyUniformlyOscillatingOn f (Set.Icc a b) β) :
    IsMonofractalOn f (Set.Icc a b) β := by
  have hI : (interior (Set.Icc a b)).Nonempty := by rw [interior_Icc, Set.nonempty_Ioo]; exact hab
  obtain ⟨hβ, c, C, η₀, hc, hC, hη₀, huv_est⟩ :=
    (isStronglyUniformlyOscillatingOn_iff_Icc isCompact_Icc Set.ordConnected_Icc hI).mp hf
  have hbddI : Bornology.IsBounded (f '' Set.Icc a b) :=
    hf.isBounded_image isCompact_Icc Set.ordConnected_Icc hI
  rw [isMonofractalOn_iff]
  refine ⟨⟨hβ.1.le, hβ.2.le⟩, fun x hx ↦ ?_⟩
  let δ₀ : ℝ := min η₀ (b - a)
  have hδ₀ : 0 < δ₀ := lt_min hη₀ (sub_pos.mpr hab)
  refine localHolderExponentWithin_eq_of_eventually_bounds hbddI (half_pos hc) hC hδ₀
    fun η hη ↦ ?_
  have hη_le_η₀ : η ≤ η₀ := hη.2.trans (min_le_left _ _)
  have hη_le_ba : η ≤ b - a := hη.2.trans (min_le_right _ _)
  refine ⟨?_, ?_⟩
  · obtain ⟨u, v, huv, hv_sub_u, hsub⟩ :=
      exists_Icc_subset_inter_Icc_of_le_length hab hx hη.1 hη_le_ba
    obtain ⟨_, hlo, _⟩ := huv_est u v huv (fun _ ht ↦ (hsub ht).1) (hv_sub_u ▸ hη_le_η₀)
    have hosc_win : oscOn f (Set.Icc u v) ≤ 2 * localOscWithin f (Set.Icc a b) x η :=
      (oscOn_mono hsub (hbddI.subset (Set.image_mono Set.inter_subset_left))).trans
        (oscOn_inter_Icc_le_two_mul_localOscWithin hbddI hx hη.1.le)
    rw [hv_sub_u] at hlo
    linarith
  · rw [localOscWithin_le_iff hbddI (mul_nonneg hC.le (Real.rpow_nonneg hη.1.le β))]
    intro y hy hpos hxy_le
    let u : ℝ := min x y
    let v : ℝ := max x y
    have huv : u < v := min_lt_max.mpr (sub_ne_zero.mp (abs_pos.mp hpos))
    have huv_sub : Set.Icc u v ⊆ Set.Icc a b :=
      Set.Icc_subset_Icc (le_min hx.1 hy.1) (max_le hx.2 hy.2)
    have hv_sub_u : v - u = |x - y| := by dsimp [u, v]; rw [max_sub_min_eq_abs, abs_sub_comm]
    obtain ⟨hbdd_uv, _, hhi⟩ := huv_est u v huv huv_sub (hv_sub_u ▸ hxy_le.trans hη_le_η₀)
    calc
      |f x - f y| ≤ oscOn f (Set.Icc u v) :=
        abs_sub_le_oscOn hbdd_uv ⟨min_le_left x y, le_max_left x y⟩
          ⟨min_le_right x y, le_max_right x y⟩
      _ ≤ C * (v - u) ^ β := hhi
      _ = C * |x - y| ^ β := by rw [hv_sub_u]
      _ ≤ C * η ^ β :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hxy_le hβ.1.le) hC.le

/-- Any strongly uniformly oscillating function on a compact order-connected set `I` with nonempty
interior and exponent `β` is monofractal on `I` with the same exponent `β`. -/
theorem isMonofractalOn_of_isStronglyUniformlyOscillatingOn {f : ℝ → ℝ} {I : Set ℝ}
    (hK : IsCompact I) (hO : I.OrdConnected) (hI : (interior I).Nonempty) {β : ℝ}
    (hf : IsStronglyUniformlyOscillatingOn f I β) :
    IsMonofractalOn f I β := by
  obtain ⟨a, b, hab, rfl⟩ := eq_Icc_of_isCompact_ordConnected_interior_nonempty hK hO hI
  exact isMonofractalOn_Icc_of_isStronglyUniformlyOscillatingOn hab hf

/-- Any strongly uniformly oscillating function on `[a, b]` (`a < b`) with exponent `β` is
uniformly oscillating on `[a, b]` with the same exponent `β`. -/
theorem isUniformlyOscillatingOn_Icc_of_isStronglyUniformlyOscillatingOn {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) {β : ℝ} (hf : IsStronglyUniformlyOscillatingOn f (Set.Icc a b) β) :
    IsUniformlyOscillatingOn f (Set.Icc a b) β := by
  have hI : (interior (Set.Icc a b)).Nonempty := by rw [interior_Icc, Set.nonempty_Ioo]; exact hab
  obtain ⟨_, c, C, η₀, hc, hC, hη₀, huv_est⟩ :=
    (isStronglyUniformlyOscillatingOn_iff_Icc isCompact_Icc Set.ordConnected_Icc hI).mp hf
  have hbddI : Bornology.IsBounded (f '' Set.Icc a b) :=
    hf.isBounded_image isCompact_Icc Set.ordConnected_Icc hI
  rw [isUniformlyOscillatingOn_iff]
  refine ⟨hbddI, fun J hJ ↦ ?_⟩
  obtain ⟨m, i, rfl⟩ := (mem_dyadicIntervals_Icc_iff hab.le).mp hJ
  let u₀ : ℝ := a + (i : ℝ) * (b - a) / (2 : ℝ) ^ m
  let v₀ : ℝ := a + ((i : ℝ) + 1) * (b - a) / (2 : ℝ) ^ m
  have hJ_eq : dyadicSubinterval (Set.Icc a b) m i = Set.Icc u₀ v₀ :=
    dyadicSubinterval_Icc_eq hab.le m i
  have hJ_sub : Set.Icc u₀ v₀ ⊆ Set.Icc a b :=
    hJ_eq ▸ dyadicSubinterval_Icc_subset hab.le m i
  have hv₀_sub_u₀ : v₀ - u₀ = (b - a) / (2 : ℝ) ^ m := by dsimp [u₀, v₀]; ring
  have hba : 0 < b - a := sub_pos.mpr hab
  have huv₀ : u₀ < v₀ := by
    have : 0 < (b - a) / (2 : ℝ) ^ m := div_pos hba (by positivity)
    linarith
  rw [hJ_eq]
  have hvol_J : MeasureTheory.volume.real (Set.Icc u₀ v₀) = v₀ - u₀ :=
    Real.volume_real_Icc_of_le huv₀.le
  let η : ℕ → ℝ := fun k ↦ (v₀ - u₀) / (2 : ℝ) ^ (k + 1)
  have hvu₀ : 0 < v₀ - u₀ := sub_pos.mpr huv₀
  have hscale_ev : ∀ᶠ k : ℕ in Filter.atTop, η k ≤ η₀ :=
    ((tendsto_div_two_pow_succ (v₀ - u₀)).eventually (gt_mem_nhds hη₀)).mono fun _ h ↦ h.le
  have hbounds_ev : ∀ᶠ k : ℕ in Filter.atTop,
      c * (η k) ^ β ≤ avgOsc f (Set.Icc u₀ v₀) (k + 1) ∧
        avgOsc f (Set.Icc u₀ v₀) (k + 1) ≤ C * (η k) ^ β := by
    refine hscale_ev.mono fun k hk ↦ ?_
    have hη_pos : 0 < η k := div_pos hvu₀ (by positivity)
    have hsub_est : ∀ j : Fin (2 ^ (k + 1)),
        c * (η k) ^ β ≤ oscOn f (dyadicSubinterval (Set.Icc u₀ v₀) (k + 1) j) ∧
          oscOn f (dyadicSubinterval (Set.Icc u₀ v₀) (k + 1) j) ≤ C * (η k) ^ β := by
      intro j
      let uj : ℝ := u₀ + (j : ℝ) * (v₀ - u₀) / (2 : ℝ) ^ (k + 1)
      let vj : ℝ := u₀ + ((j : ℝ) + 1) * (v₀ - u₀) / (2 : ℝ) ^ (k + 1)
      have hJj_eq : dyadicSubinterval (Set.Icc u₀ v₀) (k + 1) j = Set.Icc uj vj :=
        dyadicSubinterval_Icc_eq huv₀.le (k + 1) j
      have hvj_uj : vj - uj = η k := by dsimp [uj, vj, η]; ring
      have hJj_sub : Set.Icc uj vj ⊆ Set.Icc a b :=
        (hJj_eq ▸ dyadicSubinterval_Icc_subset huv₀.le (k + 1) j).trans hJ_sub
      obtain ⟨_, hlo, hhi⟩ := huv_est uj vj (by linarith) hJj_sub (hvj_uj ▸ hk)
      rw [hvj_uj] at hlo hhi; rw [hJj_eq]; exact ⟨hlo, hhi⟩
    rw [avgOsc_def]
    refine ⟨?_, ?_⟩
    · calc
        c * (η k) ^ β = ((2 : ℝ) ^ (k + 1))⁻¹ * ∑ _ : Fin (2 ^ (k + 1)), (c * (η k) ^ β) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
            Nat.cast_ofNat, inv_mul_cancel_left₀ (by positivity)]
        _ ≤ ((2 : ℝ) ^ (k + 1))⁻¹ *
              ∑ j : Fin (2 ^ (k + 1)), oscOn f (dyadicSubinterval (Set.Icc u₀ v₀) (k + 1) j) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ (hsub_est j).1) (by positivity)
    · calc
        ((2 : ℝ) ^ (k + 1))⁻¹ *
            ∑ j : Fin (2 ^ (k + 1)), oscOn f (dyadicSubinterval (Set.Icc u₀ v₀) (k + 1) j)
          ≤ ((2 : ℝ) ^ (k + 1))⁻¹ * ∑ _ : Fin (2 ^ (k + 1)), (C * (η k) ^ β) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ (hsub_est j).2) (by positivity)
        _ = C * (η k) ^ β := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
            Nat.cast_ofNat, inv_mul_cancel_left₀ (by positivity)]
  simp_rw [hvol_J]
  refine ⟨Asymptotics.IsBigO.of_bound C ?_, Asymptotics.IsBigO.of_bound c⁻¹ ?_⟩
  · refine hbounds_ev.mono fun k hk ↦ ?_
    have hη_pos : 0 < (v₀ - u₀) / (2 : ℝ) ^ (k + 1) := div_pos hvu₀ (by positivity)
    simpa only [η, Real.norm_eq_abs,
      abs_of_nonneg (avgOsc_nonneg f (Set.Icc u₀ v₀) (k + 1)),
      abs_of_pos (Real.rpow_pos_of_pos hη_pos β)] using hk.2
  · refine hbounds_ev.mono fun k hk ↦ ?_
    have hη_pos : 0 < (v₀ - u₀) / (2 : ℝ) ^ (k + 1) := div_pos hvu₀ (by positivity)
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hη_pos β),
      abs_of_nonneg (avgOsc_nonneg f (Set.Icc u₀ v₀) (k + 1))]
    exact (le_inv_mul_iff₀ hc).mpr hk.1

/-- Any strongly uniformly oscillating function on a compact order-connected set `I` with nonempty
interior and exponent `β` is uniformly oscillating on `I` with the same exponent `β`. -/
theorem isUniformlyOscillatingOn_of_isStronglyUniformlyOscillatingOn {f : ℝ → ℝ} {I : Set ℝ}
    (hK : IsCompact I) (hO : I.OrdConnected) (hI : (interior I).Nonempty) {β : ℝ}
    (hf : IsStronglyUniformlyOscillatingOn f I β) :
    IsUniformlyOscillatingOn f I β := by
  obtain ⟨a, b, hab, rfl⟩ := eq_Icc_of_isCompact_ordConnected_interior_nonempty hK hO hI
  exact isUniformlyOscillatingOn_Icc_of_isStronglyUniformlyOscillatingOn hab hf

/-- Any strongly uniformly oscillating function on `[a, b]` (`a < b`) with exponent `β` is both
uniformly oscillating and monofractal on `[a, b]` with the same exponent `β`. -/
theorem isUniformlyOscillatingOn_and_isMonofractalOn_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    {β : ℝ} (hf : IsStronglyUniformlyOscillatingOn f (Set.Icc a b) β) :
    IsUniformlyOscillatingOn f (Set.Icc a b) β ∧ IsMonofractalOn f (Set.Icc a b) β :=
  ⟨isUniformlyOscillatingOn_Icc_of_isStronglyUniformlyOscillatingOn hab hf,
    isMonofractalOn_Icc_of_isStronglyUniformlyOscillatingOn hab hf⟩

/-- Any strongly uniformly oscillating function on a compact order-connected set `I` with nonempty
interior and exponent `β` is both uniformly oscillating and monofractal on `I` with the same
exponent `β`. -/
theorem isUniformlyOscillatingOn_and_isMonofractalOn {f : ℝ → ℝ} {I : Set ℝ}
    (hK : IsCompact I) (hO : I.OrdConnected) (hI : (interior I).Nonempty) {β : ℝ}
    (hf : IsStronglyUniformlyOscillatingOn f I β) :
    IsUniformlyOscillatingOn f I β ∧ IsMonofractalOn f I β :=
  ⟨isUniformlyOscillatingOn_of_isStronglyUniformlyOscillatingOn hK hO hI hf,
    isMonofractalOn_of_isStronglyUniformlyOscillatingOn hK hO hI hf⟩

end Papers.arxiv_2609_16377
