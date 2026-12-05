module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kathryn E. Hare, Franklin Mendivil, "The
   attainable almost sure large dimensions", arXiv:2604.09899, https://arxiv.org/abs/2604.09899.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_09899.TwoSimilarities.Transition

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Two-Similarity Random Moran IFS: Finite Minimization Algorithm

Constructive finite descent algorithm (`TwoSimConfig.minAlgorithm`) minimizing the upper envelope
`M(p) = max_j f_j(p)` on `(0, 1)` in at most `L` steps, together with the unique global minimizer
theorem and the concrete counterexample for Lemma 7's tie index at `p = 1/2`.

## Main declarations

- `TwoSimConfig.leftBreak`, `TwoSimConfig.rightBreak`, `TwoSimConfig.leftDescent`,
  `TwoSimConfig.rightDescent`, `TwoSimConfig.minAlgorithm`: step-by-step finite descent along
  transition breakpoints and local minima.
- `TwoSimConfig.minAlgorithm_spec`, `TwoSimConfig.existsUnique_minimizer_M`: correctness of the
  algorithm and existence and uniqueness of the global minimizer of `M` on `(0, 1)`.
- `errata_lemma_half_counterexample`: concrete counterexample witnessing the Lemma 7 tie index.

## Source correspondence

Formalizes Section 6.3 (lines 1878–1948) of
`RangeLargeDimFunc_arxiv.tex` (`arXiv:2604.09899v1`).

## Formalization notes

In Case 2 of the algorithm (`arXiv:2604.09899v1`, lines 1932–1947), when `α_N = β_N`, the tie at
`p = 1/2` occurs between `f_{N-1}` and `f_N` (`T_{N-1} = T_N < T_{N+1}`), repaired in
`TwoSimConfig.minAlgorithm` and witnessed by `errata_lemma_half_counterexample`.
-/

public section

open Set Filter Topology

namespace Papers.arxiv_2604_09899.TwoSimilarities

namespace TwoSimConfig

variable (cfg : TwoSimConfig)

/-! ### Finite Minimization Algorithm and Unique Minimizer Theorem -/

lemma unique_min_of_S {j : Fin (cfg.L + 1)} (hSj : cfg.S j ∈ Ioo (0 : ℝ) 1)
    (hM : cfg.M (cfg.S j) = cfg.f j (cfg.S j)) :
    ∀ q ∈ Ioo (0 : ℝ) 1, q ≠ cfg.S j → cfg.M (cfg.S j) < cfg.M q := by
  intro q hq hne; rw [hM]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact lt_of_lt_of_le (cfg.strictAntiOn_f j ⟨hq, hlt.le⟩ ⟨hSj, le_rfl⟩ hlt) (cfg.f_le_M hq j)
  · exact lt_of_lt_of_le (cfg.strictMonoOn_f j ⟨hSj, le_rfl⟩ ⟨hq, hgt.le⟩ hgt) (cfg.f_le_M hq j)

lemma unique_min_of_join {j k : Fin (cfg.L + 1)} {b : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1)
    (hMj : cfg.M b = cfg.f j b) (hMk : cfg.M b = cfg.f k b)
    (hSj : cfg.S j ≤ b) (hSk : b ≤ cfg.S k) :
    ∀ q ∈ Ioo (0 : ℝ) 1, q ≠ b → cfg.M b < cfg.M q := by
  intro q hq hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [hMk]
    exact lt_of_lt_of_le (cfg.strictAntiOn_f k ⟨hq, le_trans hlt.le hSk⟩ ⟨hb, hSk⟩ hlt)
      (cfg.f_le_M hq k)
  · rw [hMj]
    exact lt_of_lt_of_le (cfg.strictMonoOn_f j ⟨hb, hSj⟩ ⟨hq, le_trans hSj hgt.le⟩ hgt)
      (cfg.f_le_M hq j)

/-- Left-descent step: largest `b ∈ (0, u)` where `f_i` stops dominating all `f_l`. -/
noncomputable def leftBreak (i : Fin (cfg.L + 1)) (u : ℝ) : ℝ :=
  sSup ({p ∈ Ioo (0 : ℝ) u | ∃ l ≠ i, cfg.f i p ≤ cfg.f l p} ∪ {0})

/-- Right-descent step: smallest `b ∈ (u, 1)` where `f_i` stops dominating all `f_l`. -/
noncomputable def rightBreak (i : Fin (cfg.L + 1)) (u : ℝ) : ℝ :=
  sInf ({p ∈ Ioo u (1 : ℝ) | ∃ l ≠ i, cfg.f i p ≤ cfg.f l p} ∪ {1})

private lemma f_eq_M_at_limit {i : Fin (cfg.L + 1)} {b : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1)
    {s : Set ℝ} (_ : (𝓝[s] b).NeBot)
    (hs : ∀ p ∈ s, p ∈ Ioo (0 : ℝ) 1 ∧ ∀ l ≠ i, cfg.f l p < cfg.f i p) :
    cfg.f i b = cfg.M b :=
  tendsto_nhds_unique
    (((cfg.continuousOn_f i).continuousAt (isOpen_Ioo.mem_nhds hb)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := s)) |>.congr' (Filter.eventually_of_mem self_mem_nhdsWithin
      fun p hp ↦ (cfg.M_eq_of_unique_max (hs p hp).1 (hs p hp).2).symm))
    (cfg.continuousOn_M.continuousAt (isOpen_Ioo.mem_nhds hb) |>.tendsto.mono_left
      (nhdsWithin_le_nhds (s := s)))

private lemma no_self_touch {i l : Fin (cfg.L + 1)} {b : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1)
    (hli : l ≠ i) (hfl : cfg.f i b = cfg.f l b)
    (hi_lo : ∀ r : Fin cfg.L, (r : ℕ) < i → b ≤ cfg.threshold r (cfg.f i b))
    (hi_hi : ∀ r : Fin cfg.L, (i : ℕ) ≤ r → cfg.threshold r (cfg.f i b) ≤ b) :
    ((l : ℕ) = (i : ℕ) + 1 ∨ (i : ℕ) = (l : ℕ) + 1) ∧
      ∀ r : Fin cfg.L, (((r : ℕ) < l ∧ ¬((r : ℕ) < i)) ∨ ((r : ℕ) < i ∧ ¬((r : ℕ) < l))) →
        b = cfg.threshold r (cfg.f i b) := by
  have hsum_eq : ∀ k : Fin (cfg.L + 1),
      (cfg.f k b - cfg.f i b) * (cfg.T k * Real.log cfg.a) =
        ∑ r : Fin cfg.L, cfg.π r * (if (r : ℕ) < k
          then Real.log b - cfg.f i b * cfg.α r * Real.log cfg.a
          else Real.log (1 - b) - cfg.f i b * cfg.β r * Real.log cfg.a) := by
    intro k
    rw [sub_mul, f_def, div_mul_cancel₀ _ (cfg.T_mul_log_a_neg k).ne, cfg.one_sub_S_eq, S_def,
      T_def, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> ring
  have h0 : ∑ r : Fin cfg.L, cfg.π r *
      ((if (r : ℕ) < l then Real.log b - cfg.f i b * cfg.α r * Real.log cfg.a
        else Real.log (1 - b) - cfg.f i b * cfg.β r * Real.log cfg.a) -
       (if (r : ℕ) < i then Real.log b - cfg.f i b * cfg.α r * Real.log cfg.a
        else Real.log (1 - b) - cfg.f i b * cfg.β r * Real.log cfg.a)) = 0 := by
    have : (cfg.f l b - cfg.f i b) * (cfg.T l * Real.log cfg.a) -
        (cfg.f i b - cfg.f i b) * (cfg.T i * Real.log cfg.a) = 0 := by rw [← hfl]; ring
    rw [hsum_eq l, hsum_eq i, ← Finset.sum_sub_distrib] at this
    convert this using 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hnn : ∀ r : Fin cfg.L, 0 ≤ cfg.π r *
      ((if (r : ℕ) < l then Real.log b - cfg.f i b * cfg.α r * Real.log cfg.a
        else Real.log (1 - b) - cfg.f i b * cfg.β r * Real.log cfg.a) -
       (if (r : ℕ) < i then Real.log b - cfg.f i b * cfg.α r * Real.log cfg.a
        else Real.log (1 - b) - cfg.f i b * cfg.β r * Real.log cfg.a)) := by
    intro r; refine mul_nonneg (cfg.hπ_pos r).le ?_
    split_ifs with hrl hri hri
    · simp
    · by_contra hlt; push Not at hlt
      have hEq := le_antisymm ((cfg.le_threshold_iff_log hb r (cfg.f i b)).mpr (by linarith))
        (hi_hi r (not_lt.mp hri))
      have h3 : cfg.a ^ ((cfg.β r - cfg.α r) * cfg.f i b) = (1 - b) / b := by
        rw [threshold_def, eq_div_iff (cfg.threshold_denom_pos r _).ne'] at hEq
        rw [eq_div_iff hb.1.ne']; linarith
      have h4 := congrArg Real.log h3
      rw [Real.log_rpow cfg.ha_pos, Real.log_div (sub_pos.mpr hb.2).ne' hb.1.ne'] at h4
      linarith
    · linarith [(cfg.le_threshold_iff_log hb r (cfg.f i b)).mp (hi_lo r hri)]
    · simp
  have hth : ∀ r : Fin cfg.L, (((r : ℕ) < l ∧ ¬((r : ℕ) < i)) ∨ ((r : ℕ) < i ∧ ¬((r : ℕ) < l))) →
      b = cfg.threshold r (cfg.f i b) := by
    intro r hr
    have hr0 := (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hnn k).mp h0 r
      (Finset.mem_univ r))).resolve_left (cfg.hπ_pos r).ne'
    have hrpow := Real.log_injOn_pos (Real.rpow_pos_of_pos cfg.ha_pos _)
      (div_pos (sub_pos.mpr hb.2) hb.1) (by
        rw [Real.log_rpow cfg.ha_pos, Real.log_div (sub_pos.mpr hb.2).ne' hb.1.ne']
        rcases hr with ⟨ha, hb'⟩ | ⟨ha, hb'⟩
        · have hr0' : Real.log b - cfg.f i b * cfg.α r * Real.log cfg.a -
              (Real.log (1 - b) - cfg.f i b * cfg.β r * Real.log cfg.a) = 0 := by
            simpa [ha, hb'] using hr0
          have h1 : (cfg.β r - cfg.α r) * cfg.f i b * Real.log cfg.a =
              cfg.f i b * cfg.β r * Real.log cfg.a - cfg.f i b * cfg.α r * Real.log cfg.a := by ring
          rw [h1]; linarith [hr0']
        · have hr0' : Real.log (1 - b) - cfg.f i b * cfg.β r * Real.log cfg.a -
              (Real.log b - cfg.f i b * cfg.α r * Real.log cfg.a) = 0 := by
            simpa [ha, hb'] using hr0
          have h1 : (cfg.β r - cfg.α r) * cfg.f i b * Real.log cfg.a =
              cfg.f i b * cfg.β r * Real.log cfg.a - cfg.f i b * cfg.α r * Real.log cfg.a := by ring
          rw [h1]; linarith [hr0'])
    rw [threshold_def, eq_div_iff (cfg.threshold_denom_pos r _).ne']
    rw [eq_div_iff hb.1.ne'] at hrpow; linarith
  refine ⟨?_, hth⟩
  have hneNat : (l : ℕ) ≠ (i : ℕ) := fun h ↦ hli (Fin.ext h)
  by_contra hnot; push Not at hnot
  rcases lt_or_gt_of_ne hneNat with hlt | hgt
  · have hlL : (l : ℕ) < cfg.L := by omega
    have hl1L : (l : ℕ) + 1 < cfg.L := by omega
    have e1 := hth ⟨l, hlL⟩ (Or.inr ⟨by dsimp; omega, by dsimp; omega⟩)
    have e2 := hth ⟨(l : ℕ) + 1, hl1L⟩ (Or.inr ⟨by dsimp; omega, by dsimp; omega⟩)
    have hst := cfg.strictAnti_threshold (cfg.f_pos hb i)
      (show (⟨l, hlL⟩ : Fin cfg.L) < ⟨(l : ℕ) + 1, hl1L⟩ from Nat.lt_succ_self _)
    linarith
  · have hiL : (i : ℕ) < cfg.L := by omega
    have hi1L : (i : ℕ) + 1 < cfg.L := by omega
    have e1 := hth ⟨i, hiL⟩ (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩)
    have e2 := hth ⟨(i : ℕ) + 1, hi1L⟩ (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩)
    have hst := cfg.strictAnti_threshold (cfg.f_pos hb i)
      (show (⟨i, hiL⟩ : Fin cfg.L) < ⟨(i : ℕ) + 1, hi1L⟩ from Nat.lt_succ_self _)
    linarith

private lemma eventually_dom_nhds {i : Fin (cfg.L + 1)} {b : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1)
    (hlt : ∀ l ≠ i, cfg.f l b < cfg.f i b) :
    ∀ᶠ p in 𝓝 b, ∀ l ≠ i, cfg.f l p < cfg.f i p :=
  Filter.eventually_all.mpr fun l : Fin (cfg.L + 1) ↦ by
    by_cases hli : l = i
    · exact Filter.Eventually.of_forall fun _ h ↦ absurd hli h
    · exact Filter.Eventually.mono
        ((((cfg.continuousOn_f i).continuousAt (isOpen_Ioo.mem_nhds hb)).sub
          ((cfg.continuousOn_f l).continuousAt (isOpen_Ioo.mem_nhds hb))).eventually
          (lt_mem_nhds (sub_pos.mpr (hlt l hli)))) fun _ hp _ ↦ sub_pos.mp hp

private lemma leftBreak_spec {i : Fin (cfg.L + 1)} {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hdom : ∃ ε > 0, ∀ p ∈ Ioo (u - ε) u, p ∈ Ioo (0 : ℝ) 1 ∧ ∀ l ≠ i, cfg.f l p < cfg.f i p) :
    let b := cfg.leftBreak i u
    0 ≤ b ∧ b < u ∧ (∀ p ∈ Ioo b u, ∀ l ≠ i, cfg.f l p < cfg.f i p) ∧
      (0 < b → ∃ l ≠ i, cfg.f i b = cfg.f l b) := by
  classical
  set A := {p ∈ Ioo (0 : ℝ) u | ∃ l ≠ i, cfg.f i p ≤ cfg.f l p} ∪ {0}
  obtain ⟨ε, hε, hdom'⟩ := hdom
  have hub_mem : u - min ε u ∈ upperBounds A := by
    rintro x (⟨⟨_, hxu⟩, l, hli, hle⟩ | rfl)
    · by_contra hgt; push Not at hgt
      linarith [(hdom' x ⟨by linarith [min_le_left ε u], hxu⟩).2 l hli]
    · linarith [min_le_right ε u]
  have hbdd : BddAbove A := ⟨u - min ε u, hub_mem⟩
  have hb0 : 0 ≤ sSup A := le_csSup hbdd (Or.inr rfl)
  have hbu : sSup A < u := by
    have h1 : sSup A ≤ u - min ε u := csSup_le ⟨0, Or.inr rfl⟩ hub_mem
    have h2 : 0 < min ε u := lt_min hε hu.1
    linarith
  have hstrict : ∀ p ∈ Ioo (sSup A) u, ∀ l ≠ i, cfg.f l p < cfg.f i p := fun p hp l hli ↦ by
    by_contra hle; push Not at hle
    exact not_lt.mpr (le_csSup hbdd (Or.inl ⟨⟨lt_of_le_of_lt hb0 hp.1, hp.2⟩, l, hli, hle⟩)) hp.1
  refine ⟨hb0, hbu, hstrict, fun hbpos ↦ ?_⟩
  have hbIoo : sSup A ∈ Ioo (0 : ℝ) 1 := ⟨hbpos, lt_trans hbu hu.2⟩
  by_contra hnone; push Not at hnone
  have hlt_all : ∀ l ≠ i, cfg.f l (sSup A) < cfg.f i (sSup A) := fun l hli ↦ by
    have : (𝓝[Ioo (sSup A) u] (sSup A)).NeBot := by
      rw [nhdsWithin_Ioo_eq_nhdsGT hbu]; infer_instance
    exact lt_of_le_of_ne (le_of_tendsto_of_tendsto
      (((cfg.continuousOn_f l).continuousAt (isOpen_Ioo.mem_nhds hbIoo)).tendsto.mono_left
        nhdsWithin_le_nhds)
      (((cfg.continuousOn_f i).continuousAt (isOpen_Ioo.mem_nhds hbIoo)).tendsto.mono_left
        nhdsWithin_le_nhds)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun p hp ↦ (hstrict p hp l hli).le))
      (Ne.symm (hnone l hli))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_dom_nhds cfg hbIoo hlt_all)
  have hmin : 0 < min δ (sSup A) := lt_min hδ hbpos
  obtain ⟨x, hxA, hxgt⟩ := exists_lt_of_lt_csSup ⟨0, Or.inr rfl⟩
    (show sSup A - min δ (sSup A) < sSup A by linarith)
  rcases hxA with hmem | rfl
  · have hdist : dist x (sSup A) < δ := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (le_csSup hbdd (Or.inl hmem)))]
      linarith [min_le_left δ (sSup A)]
    obtain ⟨l, hli, hle⟩ := hmem.2; linarith [hball hdist l hli]
  · linarith [min_le_right δ (sSup A)]

private lemma rightBreak_spec {i : Fin (cfg.L + 1)} {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hdom : ∃ ε > 0, ∀ p ∈ Ioo u (u + ε), p ∈ Ioo (0 : ℝ) 1 ∧ ∀ l ≠ i, cfg.f l p < cfg.f i p) :
    let b := cfg.rightBreak i u
    u < b ∧ b ≤ 1 ∧ (∀ p ∈ Ioo u b, ∀ l ≠ i, cfg.f l p < cfg.f i p) ∧
      (b < 1 → ∃ l ≠ i, cfg.f i b = cfg.f l b) := by
  classical
  set A := {p ∈ Ioo u (1 : ℝ) | ∃ l ≠ i, cfg.f i p ≤ cfg.f l p} ∪ {1}
  obtain ⟨ε, hε, hdom'⟩ := hdom
  have hlb_mem : u + min ε (1 - u) ∈ lowerBounds A := by
    rintro x (⟨⟨hux, _⟩, l, hli, hle⟩ | rfl)
    · by_contra hlt; push Not at hlt
      linarith [(hdom' x ⟨hux, by linarith [min_le_left ε (1 - u)]⟩).2 l hli]
    · linarith [min_le_right ε (1 - u)]
  have hbdd : BddBelow A := ⟨u + min ε (1 - u), hlb_mem⟩
  have hb1 : sInf A ≤ 1 := csInf_le hbdd (Or.inr rfl)
  have hub : u < sInf A := by
    have h1 : u + min ε (1 - u) ≤ sInf A := le_csInf ⟨1, Or.inr rfl⟩ hlb_mem
    have h2 : 0 < min ε (1 - u) := lt_min hε (sub_pos.mpr hu.2)
    linarith
  have hstrict : ∀ p ∈ Ioo u (sInf A), ∀ l ≠ i, cfg.f l p < cfg.f i p := fun p hp l hli ↦ by
    by_contra hle; push Not at hle
    exact not_lt.mpr (csInf_le hbdd (Or.inl ⟨⟨hp.1, lt_of_lt_of_le hp.2 hb1⟩, l, hli, hle⟩)) hp.2
  refine ⟨hub, hb1, hstrict, fun hblt ↦ ?_⟩
  have hbIoo : sInf A ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans hu.1 hub, hblt⟩
  by_contra hnone; push Not at hnone
  have hlt_all : ∀ l ≠ i, cfg.f l (sInf A) < cfg.f i (sInf A) := fun l hli ↦ by
    have : (𝓝[Ioo u (sInf A)] (sInf A)).NeBot := by
      rw [nhdsWithin_Ioo_eq_nhdsLT hub]; infer_instance
    exact lt_of_le_of_ne (le_of_tendsto_of_tendsto
      (((cfg.continuousOn_f l).continuousAt (isOpen_Ioo.mem_nhds hbIoo)).tendsto.mono_left
        nhdsWithin_le_nhds)
      (((cfg.continuousOn_f i).continuousAt (isOpen_Ioo.mem_nhds hbIoo)).tendsto.mono_left
        nhdsWithin_le_nhds)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun p hp ↦ (hstrict p hp l hli).le))
      (Ne.symm (hnone l hli))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_dom_nhds cfg hbIoo hlt_all)
  have hmin : 0 < min δ (1 - sInf A) := lt_min hδ (sub_pos.mpr hblt)
  obtain ⟨x, hxA, hxlt⟩ := exists_lt_of_csInf_lt ⟨1, Or.inr rfl⟩
    (show sInf A < sInf A + min δ (1 - sInf A) by linarith)
  rcases hxA with hmem | rfl
  · have hdist : dist x (sInf A) < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hbdd (Or.inl hmem)))]
      linarith [min_le_left δ (1 - sInf A)]
    obtain ⟨l, hli, hle⟩ := hmem.2; linarith [hball hdist l hli]
  · linarith [min_le_right δ (1 - sInf A)]

private lemma dom_on_noZero_interval {x y : ℝ} (hxy : x < y) (hx0 : 0 ≤ x) (hy1 : y ≤ 1)
    (hnoZ : ∀ p ∈ Ioo x y, ∀ k l : Fin (cfg.L + 1), k ≠ l → cfg.f k p ≠ cfg.f l p) :
    ∃ j : Fin (cfg.L + 1), ∀ p ∈ Ioo x y, p ∈ Ioo (0 : ℝ) 1 ∧
      (∃ θ ≥ 0, cfg.condIdx p θ = j) ∧ ∀ l ≠ j, cfg.f l p < cfg.f j p := by
  have hp0 : (x + y) / 2 ∈ Ioo x y := ⟨by linarith, by linarith⟩
  obtain ⟨j, _, hj⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun l ↦ cfg.f l ((x + y) / 2))
  refine ⟨j, fun p hp ↦ ?_⟩
  have hpIoo : p ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hx0 hp.1, lt_of_lt_of_le hp.2 hy1⟩
  have hlt : ∀ l ≠ j, cfg.f l p < cfg.f j p := fun l hlj ↦ by
    have h0 : cfg.f l ((x + y) / 2) < cfg.f j ((x + y) / 2) :=
      lt_of_le_of_ne (hj ▸ Finset.le_sup' (fun k ↦ cfg.f k ((x + y) / 2)) (Finset.mem_univ l))
        (hnoZ _ hp0 l j hlj)
    by_contra hge; push Not at hge
    have hgt : cfg.f j p < cfg.f l p := lt_of_le_of_ne hge (hnoZ _ hp j l hlj.symm)
    have hcont : ContinuousOn (fun z ↦ cfg.f j z - cfg.f l z) (uIcc p ((x + y) / 2)) :=
      ((cfg.continuousOn_f j).sub (cfg.continuousOn_f l)).mono fun z hz ↦ by
        rw [Set.mem_uIcc] at hz; rcases hz with ⟨_, _⟩ | ⟨_, _⟩
        · exact ⟨by linarith [hp.1, hp0.1], by linarith [hp.2, hp0.2]⟩
        · exact ⟨by linarith [hp.1, hp0.1], by linarith [hp.2, hp0.2]⟩
    have hmem0 : (0 : ℝ) ∈ uIcc ((fun z ↦ cfg.f j z - cfg.f l z) p)
        ((fun z ↦ cfg.f j z - cfg.f l z) ((x + y) / 2)) :=
      Set.mem_uIcc.mpr (Or.inl ⟨by dsimp; linarith, by dsimp; linarith⟩)
    obtain ⟨c, hc, hceq⟩ := intermediate_value_uIcc hcont hmem0
    have hc_in : c ∈ Ioo x y := by
      rw [Set.mem_uIcc] at hc; rcases hc with ⟨_, _⟩ | ⟨_, _⟩
      · exact ⟨by linarith [hp.1, hp0.1], by linarith [hp.2, hp0.2]⟩
      · exact ⟨by linarith [hp.1, hp0.1], by linarith [hp.2, hp0.2]⟩
    exact hnoZ c hc_in j l hlj.symm (sub_eq_zero.mp (by simpa using hceq))
  exact ⟨hpIoo, ⟨cfg.f j p, (cfg.f_pos hpIoo j).le, cfg.condIdx_f_eq_of_unique_max hpIoo hlt⟩, hlt⟩

private lemma exists_side_dom {b : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1) :
    (∃ (j : Fin (cfg.L + 1)) (ε : ℝ), 0 < ε ∧ ∀ p ∈ Ioo (b - ε) b, p ∈ Ioo (0 : ℝ) 1 ∧
      (∃ θ ≥ 0, cfg.condIdx p θ = j) ∧ ∀ l ≠ j, cfg.f l p < cfg.f j p) ∧
    (∃ (j : Fin (cfg.L + 1)) (ε : ℝ), 0 < ε ∧ ∀ p ∈ Ioo b (b + ε), p ∈ Ioo (0 : ℝ) 1 ∧
      (∃ θ ≥ 0, cfg.condIdx p θ = j) ∧ ∀ l ≠ j, cfg.f l p < cfg.f j p) := by
  classical
  set Z : Set ℝ := ⋃ (k : Fin (cfg.L + 1)), ⋃ (l : Fin (cfg.L + 1)), ⋃ (_ : k ≠ l),
    {p ∈ Ioo (0 : ℝ) 1 | cfg.f k p = cfg.f l p}
  have hZfin : Z.Finite := Set.finite_iUnion fun k ↦ Set.finite_iUnion fun l ↦
    Set.finite_iUnion fun hkl ↦ Set.finite_of_encard_le_coe (cfg.ncard_eq_le_two hkl)
  have hmemZ : ∀ p ∈ Ioo (0 : ℝ) 1, ∀ k l, k ≠ l → cfg.f k p = cfg.f l p → p ∈ Z := fun p hp
    k l hkl heq ↦ Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨hkl, hp, heq⟩⟩⟩
  have hZsub : ∀ x ∈ Z, x ∈ Ioo (0 : ℝ) 1 := fun x hx ↦ by
    rcases Set.mem_iUnion.mp hx with ⟨_, hk⟩; rcases Set.mem_iUnion.mp hk with ⟨_, hl⟩
    rcases Set.mem_iUnion.mp hl with ⟨_, h⟩; exact h.1
  constructor
  · set SL := hZfin.toFinset.filter (· < b)
    have ⟨ε, hε, hbε, hnoL⟩ : ∃ ε > 0, 0 ≤ b - ε ∧ ∀ p ∈ Ioo (b - ε) b, p ∉ Z := by
      by_cases hS : SL.Nonempty
      · refine ⟨b - SL.max' hS, sub_pos.mpr (Finset.mem_filter.mp (SL.max'_mem hS)).2, ?_,
          fun p hp hpZ ↦ ?_⟩
        · have h1 := hZsub _ (hZfin.mem_toFinset.mp (Finset.mem_filter.mp (SL.max'_mem hS)).1)
          linarith [h1.1]
        · linarith [SL.le_max' p (Finset.mem_filter.mpr ⟨hZfin.mem_toFinset.mpr hpZ, hp.2⟩), hp.1]
      · exact ⟨b, hb.1, le_of_eq (sub_self b).symm, fun p hp hpZ ↦
          hS ⟨p, Finset.mem_filter.mpr ⟨hZfin.mem_toFinset.mpr hpZ, hp.2⟩⟩⟩
    obtain ⟨j, hj⟩ := cfg.dom_on_noZero_interval (x := b - ε) (y := b) (by linarith) hbε hb.2.le
      fun p hp k l hkl heq ↦
        hnoL p hp (hmemZ p ⟨lt_of_le_of_lt hbε hp.1, lt_trans hp.2 hb.2⟩ k l hkl heq)
    exact ⟨j, ε, hε, hj⟩
  · set SR := hZfin.toFinset.filter (b < ·)
    have ⟨ε, hε, hbε, hnoR⟩ : ∃ ε > 0, b + ε ≤ 1 ∧ ∀ p ∈ Ioo b (b + ε), p ∉ Z := by
      by_cases hS : SR.Nonempty
      · refine ⟨SR.min' hS - b, sub_pos.mpr (Finset.mem_filter.mp (SR.min'_mem hS)).2, ?_,
          fun p hp hpZ ↦ ?_⟩
        · linarith [(hZsub _ (hZfin.mem_toFinset.mp (Finset.mem_filter.mp (SR.min'_mem hS)).1)).2]
        · linarith [SR.min'_le p (Finset.mem_filter.mpr ⟨hZfin.mem_toFinset.mpr hpZ, hp.1⟩), hp.2]
      · exact ⟨1 - b, sub_pos.mpr hb.2, by linarith, fun p hp hpZ ↦
          hS ⟨p, Finset.mem_filter.mpr ⟨hZfin.mem_toFinset.mpr hpZ, hp.1⟩⟩⟩
    obtain ⟨j, hj⟩ := cfg.dom_on_noZero_interval (x := b) (y := b + ε) (by linarith) hb.1.le hbε
      fun p hp k l hkl heq ↦
        hnoR p hp (hmemZ p ⟨lt_trans hb.1 hp.1, lt_of_lt_of_le hp.2 hbε⟩ k l hkl heq)
    exact ⟨j, ε, hε, hj⟩

/-- Left-descent recursion of the algorithm (`≤ L - i` steps). -/
noncomputable def leftDescent (i : Fin (cfg.L + 1)) (u : ℝ) : ℝ × ℕ :=
  let b := cfg.leftBreak i u
  if b ≤ cfg.S i then (cfg.S i, 0)
  else if h : (i : ℕ) < cfg.L then
    let i1 : Fin (cfg.L + 1) := ⟨(i : ℕ) + 1, Nat.succ_lt_succ h⟩
    if b ≤ cfg.S i1 then (b, 1) else let res := leftDescent i1 b; (res.1, res.2 + 1)
  else (b, 0)
termination_by cfg.L - (i : ℕ)
decreasing_by omega

/-- Right-descent recursion of the algorithm (`≤ i` steps). -/
noncomputable def rightDescent (i : Fin (cfg.L + 1)) (u : ℝ) : ℝ × ℕ :=
  let b := cfg.rightBreak i u
  if cfg.S i ≤ b then (cfg.S i, 0)
  else if h : 0 < (i : ℕ) then
    let i1 : Fin (cfg.L + 1) := ⟨(i : ℕ) - 1, by omega⟩
    if cfg.S i1 ≤ b then (b, 1) else let res := rightDescent i1 b; (res.1, res.2 + 1)
  else (b, 0)
termination_by (i : ℕ)
decreasing_by omega

/-- Full finite minimization algorithm of Section 6 (repaired Case 2 when `α_{N-1} = β_{N-1}`):
returns `(p*, steps)` in at most `L` steps. -/
noncomputable def minAlgorithm : ℝ × ℕ :=
  let jN : Fin (cfg.L + 1) := ⟨cfg.N, Nat.lt_succ_of_le cfg.hN_le⟩
  let jP : Fin (cfg.L + 1) := ⟨cfg.N - 1, cfg.pred_N_lt_succ⟩
  if cfg.α ⟨cfg.N - 1, cfg.pred_N_lt_L⟩ ≠ cfg.β ⟨cfg.N - 1, cfg.pred_N_lt_L⟩ then
    if cfg.S jN ≤ 1 / 2 then cfg.leftDescent jN (1 / 2) else cfg.rightDescent jN (1 / 2)
  else
    if cfg.S jN ≤ 1 / 2 then cfg.leftDescent jN (1 / 2)
    else if 1 / 2 ≤ cfg.S jP then cfg.rightDescent jP (1 / 2)
    else (1 / 2, 0)

/-- Predicate stating that `p` is either a local minimum `S_j` of `f_j` (`M(p) = f_j(S_j)`) or a
transition/intersection point between `f_j` and `f_{j+1}` (`M(p) = f_j(p) = f_{j+1}(p)`). -/
def IsMinWitness (p : ℝ) : Prop :=
  (∃ j : Fin (cfg.L + 1), p = cfg.S j ∧ cfg.M p = cfg.f j p) ∨
    (∃ (j : Fin (cfg.L + 1)) (hj : (j : ℕ) < cfg.L),
      cfg.M p = cfg.f j p ∧ cfg.M p = cfg.f ⟨(j : ℕ) + 1, Nat.succ_lt_succ hj⟩ p)

private lemma leftBreak_is_transition {i : Fin (cfg.L + 1)} {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hu_le : u ≤ 1 / 2) (hiN : cfg.N ≤ (i : ℕ)) (hL_lt : (i : ℕ) < cfg.L)
    (hdom : ∃ ε > 0, ∀ p ∈ Ioo (u - ε) u, p ∈ Ioo (0 : ℝ) 1 ∧ ∀ l ≠ i, cfg.f l p < cfg.f i p)
    (hSlt : cfg.S i < cfg.leftBreak i u) :
    let b := cfg.leftBreak i u
    let i1 : Fin (cfg.L + 1) := ⟨(i : ℕ) + 1, Nat.succ_lt_succ hL_lt⟩
    b ∈ Ioo (0 : ℝ) 1 ∧ b < u ∧ cfg.LeftTransitions i i1 b ∧
      (∃ ε > 0, ∀ p ∈ Ioo (b - ε) b, p ∈ Ioo (0 : ℝ) 1 ∧ ∀ l ≠ i1, cfg.f l p < cfg.f i1 p) := by
  set b := cfg.leftBreak i u
  obtain ⟨_, hbu, hstrict, heq_at_b⟩ := cfg.leftBreak_spec hu hdom
  have hbpos : 0 < b := lt_trans (cfg.S_pos_of_pos (lt_of_lt_of_le cfg.hN_pos hiN)) hSlt
  have hbIoo : b ∈ Ioo (0 : ℝ) 1 := ⟨hbpos, lt_trans hbu hu.2⟩
  obtain ⟨j, εL, hεL, hL⟩ := (cfg.exists_side_dom hbIoo).1
  have hji : j ≠ i := by
    intro heq; subst heq
    obtain ⟨l, hli, hfl⟩ := heq_at_b hbpos
    obtain ⟨hi_lo, hi_hi⟩ := cfg.threshold_bounds_at_limit hbIoo (s := Ioo b u)
      (by rw [nhdsWithin_Ioo_eq_nhdsGT hbu]; infer_instance)
      (fun p hp ↦ ⟨lt_trans hbpos hp.1, lt_trans hp.2 hu.2⟩) hstrict
    obtain ⟨hadj, hth⟩ := cfg.no_self_touch hbIoo hli hfl hi_lo hi_hi
    rcases hadj with hli1 | hil1
    · have hm : 0 < min εL (b - cfg.S j) := lt_min hεL (sub_pos.mpr hSlt)
      have hp : b - min εL (b - cfg.S j) / 2 ∈ Ioo (b - εL) b :=
        ⟨by linarith [min_le_left εL (b - cfg.S j)], by linarith⟩
      have hSb_le : cfg.S j ≤ b - min εL (b - cfg.S j) / 2 := by
        linarith [min_le_right εL (b - cfg.S j)]
      have hlt := cfg.strictMonoOn_f_sub_succ_of_ge_N hiN hL_lt
        ⟨(hL _ hp).1, hSb_le⟩ ⟨hbIoo, hSlt.le⟩ hp.2
      dsimp only at hlt
      have hl_eq : (⟨(j : ℕ) + 1, Nat.succ_lt_succ hL_lt⟩ : Fin (cfg.L + 1)) = l :=
        Fin.ext hli1.symm
      rw [hl_eq] at hlt
      linarith [hfl, (hL _ hp).2.2 l hli]
    · have hlL : (l : ℕ) < cfg.L := by have := j.isLt; omega
      have hNle_l : cfg.N ≤ (l : ℕ) := by
        by_contra hltN; push Not at hltN
        linarith [hth ⟨l, hlL⟩ (Or.inr ⟨by dsimp; omega, lt_irrefl _⟩),
          cfg.half_le_threshold_of_lt_N (i := ⟨l, hlL⟩) (by dsimp; exact hltN)
            (cfg.f_pos hbIoo j).le, lt_of_lt_of_le hbu hu_le]
      have hSl : cfg.S l ≤ b := le_trans (cfg.strictMono_S (show l < j by
        change (l : ℕ) < j; omega)).le hSlt.le
      have hp : (b + u) / 2 ∈ Ioo b u := ⟨by linarith, by linarith⟩
      have hlt := cfg.strictMonoOn_f_sub_succ_of_ge_N hNle_l hlL ⟨hbIoo, hSl⟩
        ⟨⟨lt_trans hbpos hp.1, lt_trans hp.2 hu.2⟩, le_trans hSl hp.1.le⟩ hp.1
      dsimp only at hlt
      have hj_eq : (⟨(l : ℕ) + 1, Nat.succ_lt_succ hlL⟩ : Fin (cfg.L + 1)) = j :=
        Fin.ext hil1.symm
      rw [hj_eq] at hlt
      linarith [hfl, hstrict _ hp l hli]
  have htrans : cfg.LeftTransitions i j b :=
    (cfg.leftTransitions_iff i j b).mpr
      ⟨hji.symm, min εL (u - b), lt_min hεL (sub_pos.mpr hbu),
        fun p hp ↦ by
          have hp' : p ∈ Ioo b u :=
            ⟨hp.1, lt_of_lt_of_le hp.2 (by linarith [min_le_right εL (u - b)])⟩
          have hpIoo : p ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans hbpos hp'.1, lt_trans hp'.2 hu.2⟩
          exact ⟨hpIoo, ⟨cfg.f i p, (cfg.f_pos hpIoo i).le,
            cfg.condIdx_f_eq_of_unique_max hpIoo (hstrict p hp')⟩, hstrict p hp'⟩,
        fun p hp ↦ hL p ⟨lt_of_le_of_lt (by linarith [min_le_left εL (u - b)]) hp.1, hp.2⟩⟩
  have hj_eq : j = ⟨(i : ℕ) + 1, Nat.succ_lt_succ hL_lt⟩ :=
    Fin.ext (cfg.leftTransitions_of_increasing (lt_of_lt_of_le hbu hu_le) hSlt.le htrans)
  subst hj_eq
  exact ⟨hbIoo, hbu, htrans, ⟨εL, hεL, fun p hp ↦ ⟨(hL p hp).1, (hL p hp).2.2⟩⟩⟩

private lemma rightBreak_is_transition {i : Fin (cfg.L + 1)} {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hu_ge : 1 / 2 ≤ u) (hiN : (i : ℕ) ≤ cfg.N) (hi0 : 0 < (i : ℕ))
    (hdom : ∃ ε > 0, ∀ p ∈ Ioo u (u + ε), p ∈ Ioo (0 : ℝ) 1 ∧ ∀ l ≠ i, cfg.f l p < cfg.f i p)
    (hSgt : cfg.rightBreak i u < cfg.S i) :
    let b := cfg.rightBreak i u
    let i1 : Fin (cfg.L + 1) := ⟨(i : ℕ) - 1, by omega⟩
    b ∈ Ioo (0 : ℝ) 1 ∧ u < b ∧ cfg.RightTransitions i i1 b ∧
      (∃ ε > 0, ∀ p ∈ Ioo b (b + ε), p ∈ Ioo (0 : ℝ) 1 ∧ ∀ l ≠ i1, cfg.f l p < cfg.f i1 p) := by
  set b := cfg.rightBreak i u
  obtain ⟨hub, _, hstrict, heq_at_b⟩ := cfg.rightBreak_spec hu hdom
  have hblt1 : b < 1 := lt_of_lt_of_le hSgt (cfg.S_le_one i)
  have hbIoo : b ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans hu.1 hub, hblt1⟩
  obtain ⟨j, εR, hεR, hR⟩ := (cfg.exists_side_dom hbIoo).2
  have hji : j ≠ i := by
    intro heq; subst heq
    obtain ⟨l, hli, hfl⟩ := heq_at_b hblt1
    obtain ⟨hi_lo, hi_hi⟩ := cfg.threshold_bounds_at_limit hbIoo (s := Ioo u b)
      (by rw [nhdsWithin_Ioo_eq_nhdsLT hub]; infer_instance)
      (fun p hp ↦ ⟨lt_trans hu.1 hp.1, lt_trans hp.2 hblt1⟩) hstrict
    obtain ⟨hadj, hth⟩ := cfg.no_self_touch hbIoo hli hfl hi_lo hi_hi
    rcases hadj with hli1 | hil1
    · have hjL : (j : ℕ) < cfg.L := by have := l.isLt; omega
      have hjN_lt : (j : ℕ) < cfg.N := by
        by_contra hgeN; push Not at hgeN
        linarith [hth ⟨j, hjL⟩ (Or.inl ⟨by dsimp; omega, lt_irrefl _⟩),
          cfg.threshold_le_half_of_ge_N (i := ⟨j, hjL⟩) (by dsimp; exact hgeN)
            (cfg.f_pos hbIoo j).le, lt_of_le_of_lt hu_ge hub]
      have hp : (u + b) / 2 ∈ Ioo u b := ⟨by linarith, by linarith⟩
      have hlt := cfg.strictMonoOn_f_sub_succ_of_lt_N (j := j) hjN_lt
        ⟨⟨lt_trans hu.1 hp.1, lt_trans hp.2 hblt1⟩, le_trans hp.2.le hSgt.le⟩ ⟨hbIoo, hSgt.le⟩ hp.2
      dsimp only at hlt
      have hl_eq : (⟨(j : ℕ) + 1, Nat.succ_lt_succ hjL⟩ : Fin (cfg.L + 1)) = l :=
        Fin.ext hli1.symm
      rw [hl_eq] at hlt
      linarith [hfl, hstrict _ hp l hli]
    · have hlL : (l : ℕ) < cfg.L := by have := j.isLt; omega
      have hloc : IsLocalMin (fun p ↦ cfg.f j p - cfg.f l p) b :=
        Filter.eventually_of_mem (Ioo_mem_nhds hub (show b < b + εR by linarith)) fun p hp ↦ by
          dsimp
          rcases lt_trichotomy p b with hlt | rfl | hgt
          · linarith [hstrict p ⟨hp.1, hlt⟩ l hli, hfl]
          · linarith
          · linarith [(hR p ⟨hgt, hp.2⟩).2.2 l hli, hfl]
      have hd0 := hloc.deriv_eq_zero
      have hj_eq : j = ⟨(l : ℕ) + 1, Nat.succ_lt_succ hlL⟩ := Fin.ext hil1
      have hd1 : HasDerivAt (fun x ↦ cfg.f j x - cfg.f l x)
          (-(((cfg.S l - b) * ((cfg.T l)⁻¹ - (cfg.T ⟨(l : ℕ) + 1, Nat.succ_lt_succ hlL⟩)⁻¹) -
            cfg.π ⟨l, hlL⟩ / cfg.T ⟨(l : ℕ) + 1, Nat.succ_lt_succ hlL⟩) /
            (b * (1 - b) * Real.log cfg.a))) b := by
        rw [hj_eq]
        simpa [Pi.neg_def] using (cfg.hasDerivAt_f_sub_succ hlL hbIoo).neg
      rw [hd1.deriv] at hd0
      have hTl_gt : cfg.β ⟨l, hlL⟩ * cfg.π ⟨l, hlL⟩ ≤ cfg.T l := by
        rw [T_def]
        simpa using Finset.single_le_sum (f := fun r : Fin cfg.L ↦
          if (r : ℕ) < l then cfg.α r * cfg.π r else cfg.β r * cfg.π r) (fun r _ ↦ by
            split_ifs
            · exact mul_nonneg (cfg.hα r).le (cfg.hπ_pos r).le
            · exact mul_nonneg (cfg.hβ r).le (cfg.hπ_pos r).le)
          (Finset.mem_univ (⟨l, hlL⟩ : Fin cfg.L))
      have hSj_eq : cfg.S j = cfg.S l + cfg.π ⟨l, hlL⟩ := by
        rw [hj_eq]; have h := cfg.S_step hlL
        rwa [show (⟨(l : ℕ), Nat.lt_succ_of_lt hlL⟩ : Fin (cfg.L + 1)) = l from Fin.ext rfl] at h
      have hTj_eq : cfg.T ⟨(l : ℕ) + 1, Nat.succ_lt_succ hlL⟩ =
          cfg.T l + (cfg.α ⟨l, hlL⟩ - cfg.β ⟨l, hlL⟩) * cfg.π ⟨l, hlL⟩ := by
        have h := cfg.T_step hlL
        rwa [show (⟨(l : ℕ), Nat.lt_succ_of_lt hlL⟩ : Fin (cfg.L + 1)) = l from Fin.ext rfl] at h
      have hdiff_nn : 0 ≤ cfg.β ⟨l, hlL⟩ - cfg.α ⟨l, hlL⟩ :=
        cfg.diff_nonneg ⟨l, hlL⟩ (by dsimp; omega)
      have hnum_zero : (cfg.S l - b) *
          ((cfg.T l)⁻¹ - (cfg.T ⟨(l : ℕ) + 1, Nat.succ_lt_succ hlL⟩)⁻¹) -
          cfg.π ⟨l, hlL⟩ / cfg.T ⟨(l : ℕ) + 1, Nat.succ_lt_succ hlL⟩ = 0 := by
        have hden : b * (1 - b) * Real.log cfg.a ≠ 0 :=
          mul_ne_zero (mul_ne_zero hbIoo.1.ne' (sub_pos.mpr hbIoo.2).ne') cfg.log_a_neg.ne
        exact (div_eq_zero_iff.mp (neg_eq_zero.mp hd0)).resolve_right hden
      have hTl_ne := (cfg.T_pos l).ne'
      have hTj_ne := (cfg.T_pos ⟨(l : ℕ) + 1, Nat.succ_lt_succ hlL⟩).ne'
      have hcomb : (cfg.S l - b) * (cfg.T ⟨(l : ℕ) + 1, Nat.succ_lt_succ hlL⟩ - cfg.T l) =
          cfg.π ⟨l, hlL⟩ * cfg.T l := by
        have h := congrArg
          (fun z ↦ z * (cfg.T l * cfg.T ⟨(l : ℕ) + 1, Nat.succ_lt_succ hlL⟩)) hnum_zero
        field_simp [hTl_ne, hTj_ne] at h; linarith
      rw [hTj_eq] at hcomb
      have hπ_pos := cfg.hπ_pos ⟨l, hlL⟩
      have hkey : (b - cfg.S l) * (cfg.β ⟨l, hlL⟩ - cfg.α ⟨l, hlL⟩) = cfg.T l := by
        have hmul : cfg.π ⟨l, hlL⟩ *
            ((b - cfg.S l) * (cfg.β ⟨l, hlL⟩ - cfg.α ⟨l, hlL⟩) - cfg.T l) = 0 := by linarith
        linarith [(mul_eq_zero.mp hmul).resolve_left hπ_pos.ne']
      have hb_sub : b - cfg.S l < cfg.π ⟨l, hlL⟩ := by linarith [hSgt, hSj_eq]
      by_cases hbS : b ≤ cfg.S l
      · have := mul_nonpos_of_nonpos_of_nonneg (show b - cfg.S l ≤ 0 by linarith) hdiff_nn
        linarith [cfg.T_pos l]
      · push Not at hbS
        have h1 := mul_le_mul_of_nonneg_right hb_sub.le hdiff_nn
        have h2 : cfg.π ⟨l, hlL⟩ * (cfg.β ⟨l, hlL⟩ - cfg.α ⟨l, hlL⟩) <
            cfg.β ⟨l, hlL⟩ * cfg.π ⟨l, hlL⟩ := by nlinarith [cfg.hα ⟨l, hlL⟩, hπ_pos]
        linarith
  have htrans : cfg.RightTransitions i j b :=
    (cfg.rightTransitions_iff i j b).mpr
      ⟨hji.symm, min εR (b - u), lt_min hεR (sub_pos.mpr hub),
        fun p hp ↦ by
          have hp' : p ∈ Ioo u b :=
            ⟨lt_of_le_of_lt (by linarith [min_le_right εR (b - u)]) hp.1, hp.2⟩
          have hpIoo : p ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans hu.1 hp'.1, lt_trans hp'.2 hblt1⟩
          exact ⟨hpIoo, ⟨cfg.f i p, (cfg.f_pos hpIoo i).le,
            cfg.condIdx_f_eq_of_unique_max hpIoo (hstrict p hp')⟩, hstrict p hp'⟩,
        fun p hp ↦ hR p ⟨hp.1, lt_of_lt_of_le hp.2 (by linarith [min_le_left εR (b - u)])⟩⟩
  have hj_eq : j = ⟨(i : ℕ) - 1, by omega⟩ := by
    have := cfg.rightTransitions_of_decreasing (lt_of_le_of_lt hu_ge hub) hSgt.le htrans
    ext; dsimp; omega
  subst hj_eq
  exact ⟨hbIoo, hub, htrans, ⟨εR, hεR, fun p hp ↦ ⟨(hR p hp).1, (hR p hp).2.2⟩⟩⟩

private lemma leftDescent_spec (i : Fin (cfg.L + 1)) (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1)
    (hu_le : u ≤ 1 / 2) (hiN : cfg.N ≤ (i : ℕ)) (hSi : cfg.S i ≤ u)
    (hdom : ∃ ε > 0, ∀ p ∈ Ioo (u - ε) u, p ∈ Ioo (0 : ℝ) 1 ∧ ∀ l ≠ i, cfg.f l p < cfg.f i p) :
    let res := cfg.leftDescent i u
    res.2 ≤ cfg.L - (i : ℕ) ∧ res.1 ∈ Ioo (0 : ℝ) 1 ∧ cfg.IsMinWitness res.1 ∧
      ∀ q ∈ Ioo (0 : ℝ) 1, q ≠ res.1 → cfg.M res.1 < cfg.M q := by
  set b := cfg.leftBreak i u
  obtain ⟨hb0, hbu, hstrict, _⟩ := cfg.leftBreak_spec hu hdom
  have hSIoo : cfg.S i ∈ Ioo (0 : ℝ) 1 :=
    ⟨cfg.S_pos_of_pos (lt_of_lt_of_le cfg.hN_pos hiN), lt_of_le_of_lt hSi hu.2⟩
  rw [leftDescent]; dsimp only
  split_ifs with h1 h2 h3
  · have hM_S : cfg.M (cfg.S i) = cfg.f i (cfg.S i) := by
      rcases lt_or_eq_of_le hSi with hlt | heq
      · rcases lt_or_eq_of_le h1 with hbS | hbS
        · exact cfg.M_eq_of_unique_max hSIoo (hstrict (cfg.S i) ⟨hbS, hlt⟩)
        · have : (𝓝[Ioo b u] (cfg.S i)).NeBot := by
            rw [← hbS, nhdsWithin_Ioo_eq_nhdsGT hbu]; infer_instance
          exact (cfg.f_eq_M_at_limit hSIoo this
            fun p hp ↦ ⟨⟨lt_of_le_of_lt hb0 hp.1, lt_trans hp.2 hu.2⟩, hstrict p hp⟩).symm
      · obtain ⟨ε, hε, hdom'⟩ := hdom; rw [heq]
        exact (cfg.f_eq_M_at_limit (heq ▸ hSIoo)
          (by rw [nhdsWithin_Ioo_eq_nhdsLT (by linarith)]; infer_instance) hdom').symm
    exact ⟨Nat.zero_le _, hSIoo, Or.inl ⟨i, rfl, hM_S⟩, cfg.unique_min_of_S hSIoo hM_S⟩
  · obtain ⟨hbIoo, _, htrans, _⟩ := cfg.leftBreak_is_transition hu hu_le hiN h2 hdom (not_le.mp h1)
    obtain ⟨_, hf_eq, hM_eq⟩ := cfg.leftTransitions_mem_and_eq htrans
    exact ⟨by omega, hbIoo, Or.inr ⟨i, h2, hM_eq.symm, hM_eq.symm.trans hf_eq⟩,
      cfg.unique_min_of_join hbIoo hM_eq.symm (hM_eq.symm.trans hf_eq) (not_le.mp h1).le h3⟩
  · obtain ⟨hbIoo, hbu', _, hdom'⟩ :=
      cfg.leftBreak_is_transition hu hu_le hiN h2 hdom (not_le.mp h1)
    have ih := leftDescent_spec ⟨(i : ℕ) + 1, Nat.succ_lt_succ h2⟩ (cfg.leftBreak i u) hbIoo
      (le_trans hbu'.le hu_le) (by dsimp; omega) (not_le.mp h3).le hdom'
    dsimp only at ih ⊢
    exact ⟨by omega, ih.2.1, ih.2.2.1, ih.2.2.2⟩
  · exfalso
    have hiL : i = ⟨cfg.L, Nat.lt_succ_self _⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
    rw [hiL, cfg.S_last] at hSi; linarith [hu.2]
termination_by cfg.L - (i : ℕ)
decreasing_by omega

private lemma rightDescent_spec (i : Fin (cfg.L + 1)) (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1)
    (hu_ge : 1 / 2 ≤ u) (hiN : (i : ℕ) ≤ cfg.N) (hSi : u ≤ cfg.S i)
    (hdom : ∃ ε > 0, ∀ p ∈ Ioo u (u + ε), p ∈ Ioo (0 : ℝ) 1 ∧ ∀ l ≠ i, cfg.f l p < cfg.f i p) :
    let res := cfg.rightDescent i u
    res.2 ≤ (i : ℕ) ∧ res.1 ∈ Ioo (0 : ℝ) 1 ∧ cfg.IsMinWitness res.1 ∧
      ∀ q ∈ Ioo (0 : ℝ) 1, q ≠ res.1 → cfg.M res.1 < cfg.M q := by
  set b := cfg.rightBreak i u
  obtain ⟨hub, hb1, hstrict, _⟩ := cfg.rightBreak_spec hu hdom
  rw [rightDescent]; dsimp only
  split_ifs with h1 h2 h3
  · have hSlt1 : cfg.S i < 1 := by
      by_contra hge1
      have hSe1 : cfg.S i = 1 := le_antisymm (cfg.S_le_one i) (not_lt.mp hge1)
      have hb_eq1 : b = 1 := le_antisymm hb1 (hSe1 ▸ h1)
      have hiL : i = ⟨cfg.L, Nat.lt_succ_self _⟩ :=
        cfg.strictMono_S.injective (hSe1.trans cfg.S_last.symm)
      have h0_ne : (0 : Fin (cfg.L + 1)) ≠ i := by
        rw [hiL]; intro h; have := congrArg Fin.val h; dsimp at this; have := cfg.hL; omega
      have hlim0 : Tendsto (fun p : ℝ ↦ (1 - p) ^ (cfg.T i) / p ^ (cfg.T 0)) (𝓝[<] 1) (𝓝 0) := by
        have hc1 : Tendsto (fun p : ℝ ↦ (1 - p) ^ (cfg.T i)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
          rw [← Real.zero_rpow (cfg.T_pos i).ne']
          refine Filter.Tendsto.rpow ?_ tendsto_const_nhds (Or.inr (cfg.T_pos i))
          exact (((continuous_const.sub continuous_id).tendsto 1).mono_left
            nhdsWithin_le_nhds).trans (by norm_num)
        have hc2 : Tendsto (fun p : ℝ ↦ p ^ (cfg.T 0)) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
          have hpow : ContinuousOn (fun p : ℝ ↦ p ^ cfg.T 0) (Ioi (0 : ℝ)) :=
            continuousOn_id.rpow continuousOn_const fun _ hx ↦ Or.inl (ne_of_gt hx)
          have h1 : ContinuousAt (fun p : ℝ ↦ p ^ cfg.T 0) 1 :=
            hpow.continuousAt (Ioi_mem_nhds one_pos)
          simpa using h1.tendsto.mono_left nhdsWithin_le_nhds
        simpa [div_eq_mul_inv] using hc1.mul (hc2.inv₀ one_ne_zero)
      have hev := Filter.Eventually.and (Ioo_mem_nhdsLT hu.2)
        (hlim0.eventually (gt_mem_nhds one_pos))
      have : (𝓝[<] (1 : ℝ)).NeBot := inferInstance
      obtain ⟨p, ⟨hpu, hp1⟩, hpow_lt⟩ := hev.exists
      have hp0 : 0 < p := lt_trans hu.1 hpu
      have hlog_lt := Real.log_lt_log (div_pos (Real.rpow_pos_of_pos (sub_pos.mpr hp1) _)
        (Real.rpow_pos_of_pos hp0 _)) hpow_lt
      rw [Real.log_div (Real.rpow_pos_of_pos (sub_pos.mpr hp1) _).ne'
        (Real.rpow_pos_of_pos hp0 _).ne', Real.log_rpow (sub_pos.mpr hp1),
        Real.log_rpow hp0, Real.log_one] at hlog_lt
      have hf0 : cfg.f 0 p = Real.log (1 - p) / (cfg.T 0 * Real.log cfg.a) := by
        rw [f_def, cfg.S_zero]; ring
      have hfi : cfg.f i p = Real.log p / (cfg.T i * Real.log cfg.a) := by
        rw [f_def, hSe1]; ring
      have hgt0 : cfg.f i p < cfg.f 0 p := by
        rw [hf0, hfi, ← neg_div_neg_eq (Real.log p) (cfg.T i * Real.log cfg.a),
          ← neg_div_neg_eq (Real.log (1 - p)) (cfg.T 0 * Real.log cfg.a),
          div_lt_div_iff₀ (neg_pos.mpr (cfg.T_mul_log_a_neg i))
            (neg_pos.mpr (cfg.T_mul_log_a_neg 0))]
        have hla := cfg.log_a_neg; nlinarith
      have hp_lt1 : p < b := by rw [hb_eq1]; exact hp1
      linarith [hstrict p ⟨hpu, hp_lt1⟩ 0 h0_ne]
    have hSIoo : cfg.S i ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le hu.1 hSi, hSlt1⟩
    have hM_S : cfg.M (cfg.S i) = cfg.f i (cfg.S i) := by
      rcases lt_or_eq_of_le hSi with hlt | heq
      · rcases lt_or_eq_of_le h1 with hSb | heqb
        · exact cfg.M_eq_of_unique_max hSIoo (hstrict (cfg.S i) ⟨hlt, hSb⟩)
        · have : (𝓝[Ioo u b] (cfg.S i)).NeBot := by
            rw [heqb, nhdsWithin_Ioo_eq_nhdsLT (heqb ▸ hub)]; infer_instance
          exact (cfg.f_eq_M_at_limit hSIoo this
            fun p hp ↦ ⟨⟨lt_trans hu.1 hp.1, lt_of_lt_of_le hp.2 hb1⟩, hstrict p hp⟩).symm
      · obtain ⟨ε, hε, hdom'⟩ := hdom; rw [← heq]
        exact (cfg.f_eq_M_at_limit (heq.symm ▸ hSIoo)
          (by rw [nhdsWithin_Ioo_eq_nhdsGT (by linarith)]; infer_instance) hdom').symm
    exact ⟨Nat.zero_le _, hSIoo, Or.inl ⟨i, rfl, hM_S⟩, cfg.unique_min_of_S hSIoo hM_S⟩
  · obtain ⟨hbIoo, _, htrans, _⟩ := cfg.rightBreak_is_transition hu hu_ge hiN h2 hdom (not_le.mp h1)
    obtain ⟨_, hf_eq, hM_eq⟩ :=
      cfg.leftTransitions_mem_and_eq ((cfg.leftTransitions_iff_rightTransitions _ i b).mpr htrans)
    have hi_lt : (i : ℕ) - 1 < cfg.L := by have := i.isLt; omega
    have hi_eq : (⟨(i : ℕ) - 1 + 1, Nat.succ_lt_succ hi_lt⟩ : Fin (cfg.L + 1)) = i := by
      ext; dsimp; omega
    refine ⟨by omega, hbIoo, Or.inr ⟨⟨(i : ℕ) - 1, by omega⟩, hi_lt, hM_eq.symm, ?_⟩,
      cfg.unique_min_of_join hbIoo hM_eq.symm (hM_eq.symm.trans hf_eq) h3 (not_le.mp h1).le⟩
    rw [hi_eq]; exact hM_eq.symm.trans hf_eq
  · obtain ⟨hbIoo, hub', _, hdom'⟩ :=
      cfg.rightBreak_is_transition hu hu_ge hiN h2 hdom (not_le.mp h1)
    have ih := rightDescent_spec ⟨(i : ℕ) - 1, by omega⟩ (cfg.rightBreak i u) hbIoo
      (le_trans hu_ge hub'.le) (by dsimp; omega) (not_le.mp h3).le hdom'
    dsimp only at ih ⊢
    exact ⟨by omega, ih.2.1, ih.2.2.1, ih.2.2.2⟩
  · exfalso
    have hi0 : i = 0 := Fin.ext (by dsimp; omega)
    rw [hi0, cfg.S_zero] at hSi; linarith [hu.1]
termination_by (i : ℕ)
decreasing_by omega

/-- Main correctness theorem for `minAlgorithm`: terminates in at most `L` steps and returns the
unique global minimizer `p* ∈ (0, 1)` of `M`, which is either a local minimum `S_j` or an adjacent
intersection/transition point `f_j(p*) = f_{j+1}(p*)`. -/
theorem minAlgorithm_spec :
    let res := cfg.minAlgorithm
    res.2 ≤ cfg.L ∧ res.1 ∈ Ioo (0 : ℝ) 1 ∧ cfg.IsMinWitness res.1 ∧
      ∀ q ∈ Ioo (0 : ℝ) 1, q ≠ res.1 → cfg.M res.1 < cfg.M q := by
  set jN : Fin (cfg.L + 1) := ⟨cfg.N, Nat.lt_succ_of_le cfg.hN_le⟩
  set jP : Fin (cfg.L + 1) := ⟨cfg.N - 1, cfg.pred_N_lt_succ⟩
  have hhalf : (1 : ℝ) / 2 ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hopen_all : ∀ (i : Fin (cfg.L + 1)), (∀ l ≠ i, cfg.f l (1 / 2) < cfg.f i (1 / 2)) →
      ∃ δ > 0, ∀ p ∈ Ioo (1 / 2 - δ) (1 / 2 + δ),
        p ∈ Ioo (0 : ℝ) 1 ∧ ∀ l ≠ i, cfg.f l p < cfg.f i p := fun i hst ↦ by
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_dom_nhds cfg hhalf hst)
    refine ⟨min δ (1 / 2), lt_min hδ (by norm_num), fun p hp ↦ ⟨?_, fun l hl ↦ hball ?_ l hl⟩⟩
    · exact ⟨by linarith [hp.1, min_le_right δ (1 / 2)], by linarith [hp.2, min_le_right δ (1 / 2)]⟩
    · rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hp.1, min_le_left δ (1 / 2)], by linarith [hp.2, min_le_left δ (1 / 2)]⟩
  rw [minAlgorithm]; dsimp only
  split_ifs with hne hSN hSN' hSP
  · obtain ⟨δ, hδ, hball⟩ := hopen_all jN (cfg.M_half_unique_of_ne hne).2
    have h := cfg.leftDescent_spec jN (1 / 2) hhalf le_rfl le_rfl hSN
      ⟨δ, hδ, fun p hp ↦ hball p ⟨hp.1, by linarith [hp.2]⟩⟩
    exact ⟨le_trans h.1 (Nat.sub_le _ _), h.2.1, h.2.2.1, h.2.2.2⟩
  · obtain ⟨δ, hδ, hball⟩ := hopen_all jN (cfg.M_half_unique_of_ne hne).2
    have h := cfg.rightDescent_spec jN (1 / 2) hhalf le_rfl le_rfl (not_le.mp hSN).le
      ⟨δ, hδ, fun p hp ↦ hball p ⟨by linarith [hp.1], hp.2⟩⟩
    exact ⟨le_trans h.1 cfg.hN_le, h.2.1, h.2.2.1, h.2.2.2⟩
  · push Not at hne
    obtain ⟨_, _, hstrict⟩ := cfg.M_half_tie_of_eq hne
    have hT_eq := cfg.T_pred_N_eq_iff.mpr hne
    have hf_sub : ∀ p ∈ Ioo (0 : ℝ) 1, cfg.f jN p - cfg.f jP p =
        cfg.π ⟨cfg.N - 1, cfg.pred_N_lt_L⟩ * (Real.log p - Real.log (1 - p)) /
          (cfg.T jN * Real.log cfg.a) := fun p _ ↦ by
      have hS := cfg.S_step cfg.pred_N_lt_L
      have hjN' : (⟨(cfg.N - 1) + 1, Nat.succ_lt_succ cfg.pred_N_lt_L⟩ : Fin (cfg.L + 1)) = jN := by
        ext; dsimp [jN]; have := cfg.hN_pos; omega
      rw [hjN'] at hS; rw [f_def, f_def, ← hT_eq, hS]; ring
    have hev : ∀ᶠ p in 𝓝 (1 / 2 : ℝ), ∀ l : Fin (cfg.L + 1), l ≠ jN → l ≠ jP →
        cfg.f l p < cfg.f jN p :=
      Filter.eventually_all.mpr fun l ↦ by
        by_cases h1 : l = jN
        · exact Filter.Eventually.of_forall fun _ h ↦ absurd h1 h
        · by_cases h2 : l = jP
          · exact Filter.Eventually.of_forall fun _ _ h ↦ absurd h2 h
          · exact Filter.Eventually.mono ((((cfg.continuousOn_f jN).continuousAt
                (isOpen_Ioo.mem_nhds hhalf)).sub ((cfg.continuousOn_f l).continuousAt
                (isOpen_Ioo.mem_nhds hhalf))).eventually
                (lt_mem_nhds (sub_pos.mpr (hstrict l h1 h2)))) fun _ hp _ _ ↦ sub_pos.mp hp
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
    have hdomL : ∃ ε > 0, ∀ p ∈ Ioo (1 / 2 - ε) (1 / 2), p ∈ Ioo (0 : ℝ) 1 ∧
        ∀ l ≠ jN, cfg.f l p < cfg.f jN p := by
      have hm : 0 < min δ (1 / 2) := lt_min hδ (by norm_num)
      refine ⟨min δ (1 / 2), hm, fun p hp ↦ ?_⟩
      have hpIoo : p ∈ Ioo (0 : ℝ) 1 :=
        ⟨by linarith [hp.1, min_le_right δ (1 / 2)], by linarith [hp.2]⟩
      refine ⟨hpIoo, fun l hlN ↦ ?_⟩
      by_cases hlP : l = jP
      · rw [hlP]
        have hpos : 0 < cfg.f jN p - cfg.f jP p := by
          rw [hf_sub p hpIoo]
          exact div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (cfg.hπ_pos _)
            (sub_neg.mpr (Real.log_lt_log hpIoo.1 (by linarith [hp.2]))))
            (cfg.T_mul_log_a_neg jN)
        linarith
      · exact hball (by
          rw [Real.dist_eq, abs_of_neg (by linarith [hp.2])]
          linarith [hp.1, min_le_left δ (1 / 2)]) l hlN hlP
    have h := cfg.leftDescent_spec jN (1 / 2) hhalf le_rfl le_rfl hSN' hdomL
    exact ⟨le_trans h.1 (Nat.sub_le _ _), h.2.1, h.2.2.1, h.2.2.2⟩
  · push Not at hne
    obtain ⟨_, hf_eq, hstrict⟩ := cfg.M_half_tie_of_eq hne
    have hT_eq := cfg.T_pred_N_eq_iff.mpr hne
    have hf_sub : ∀ p ∈ Ioo (0 : ℝ) 1, cfg.f jN p - cfg.f jP p =
        cfg.π ⟨cfg.N - 1, cfg.pred_N_lt_L⟩ * (Real.log p - Real.log (1 - p)) /
          (cfg.T jN * Real.log cfg.a) := fun p _ ↦ by
      have hS := cfg.S_step cfg.pred_N_lt_L
      have hjN' : (⟨(cfg.N - 1) + 1, Nat.succ_lt_succ cfg.pred_N_lt_L⟩ : Fin (cfg.L + 1)) = jN := by
        ext; dsimp [jN]; have := cfg.hN_pos; omega
      rw [hjN'] at hS; rw [f_def, f_def, ← hT_eq, hS]; ring
    have hev : ∀ᶠ p in 𝓝 (1 / 2 : ℝ), ∀ l : Fin (cfg.L + 1), l ≠ jN → l ≠ jP →
        cfg.f l p < cfg.f jP p :=
      Filter.eventually_all.mpr fun l ↦ by
        by_cases h1 : l = jN
        · exact Filter.Eventually.of_forall fun _ h ↦ absurd h1 h
        · by_cases h2 : l = jP
          · exact Filter.Eventually.of_forall fun _ _ h ↦ absurd h2 h
          · exact Filter.Eventually.mono ((((cfg.continuousOn_f jP).continuousAt
                (isOpen_Ioo.mem_nhds hhalf)).sub ((cfg.continuousOn_f l).continuousAt
                (isOpen_Ioo.mem_nhds hhalf))).eventually
                (lt_mem_nhds (sub_pos.mpr (hf_eq ▸ hstrict l h1 h2))))
              fun _ hp _ _ ↦ sub_pos.mp hp
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
    have hdomR : ∃ ε > 0, ∀ p ∈ Ioo (1 / 2) (1 / 2 + ε), p ∈ Ioo (0 : ℝ) 1 ∧
        ∀ l ≠ jP, cfg.f l p < cfg.f jP p := by
      have hm : 0 < min δ (1 / 2) := lt_min hδ (by norm_num)
      refine ⟨min δ (1 / 2), hm, fun p hp ↦ ?_⟩
      have hpIoo : p ∈ Ioo (0 : ℝ) 1 :=
        ⟨by linarith [hp.1], by linarith [hp.2, min_le_right δ (1 / 2)]⟩
      refine ⟨hpIoo, fun l hlP ↦ ?_⟩
      by_cases hlN : l = jN
      · rw [hlN]
        have hneg : cfg.f jN p - cfg.f jP p < 0 := by
          rw [hf_sub p hpIoo]
          exact div_neg_of_pos_of_neg (mul_pos (cfg.hπ_pos _)
            (sub_pos.mpr (Real.log_lt_log (sub_pos.mpr hpIoo.2) (by linarith [hp.1]))))
            (cfg.T_mul_log_a_neg jN)
        linarith
      · exact hball (by
          rw [Real.dist_eq, abs_of_pos (by linarith [hp.1])]
          linarith [hp.2, min_le_left δ (1 / 2)]) l hlN hlP
    have h := cfg.rightDescent_spec jP (1 / 2) hhalf le_rfl (by dsimp [jP]; omega) hSP hdomR
    exact ⟨le_trans h.1 (by dsimp [jP]; have := cfg.hN_le; omega), h.2.1, h.2.2.1, h.2.2.2⟩
  · push Not at hne
    obtain ⟨hM_half, hf_eq, _⟩ := cfg.M_half_tie_of_eq hne
    have hjPL : (jP : ℕ) < cfg.L := by dsimp [jP]; have := cfg.hN_pos; have := cfg.hN_le; omega
    have hjN' : (⟨(jP : ℕ) + 1, Nat.succ_lt_succ hjPL⟩ : Fin (cfg.L + 1)) = jN := by
      ext; dsimp [jP, jN]; have := cfg.hN_pos; omega
    refine ⟨Nat.zero_le _, hhalf, Or.inr ⟨jP, hjPL, hM_half.trans hf_eq, hjN' ▸ hM_half⟩,
      cfg.unique_min_of_join hhalf (hM_half.trans hf_eq) hM_half (not_le.mp hSP).le
        (not_le.mp hSN').le⟩

/-- Unique minimizer theorem: `M` attains a unique global minimum on `(0, 1)`. -/
theorem existsUnique_minimizer_M :
    ∃! p ∈ Ioo (0 : ℝ) 1, ∀ q ∈ Ioo (0 : ℝ) 1, cfg.M p ≤ cfg.M q := by
  have h := cfg.minAlgorithm_spec
  refine ⟨cfg.minAlgorithm.1, ⟨h.2.1, fun q hq ↦ ?_⟩, fun p ⟨hpIoo, hpmin⟩ ↦ ?_⟩
  · by_cases hq' : q = cfg.minAlgorithm.1
    · rw [hq']
    · exact (h.2.2.2 q hq hq').le
  · by_contra hne; linarith [h.2.2.2 p hpIoo hne, hpmin cfg.minAlgorithm.1 h.2.1]


end TwoSimConfig

/-- Concrete counterexample to the tie index in Lemma 7 of `arXiv:2604.09899v1`:
for `L = 3, N = 2, a = 1/2, α = ![1, 2, 3], β = ![3, 2, 1], π = ![1/3, 1/3, 1/3]`, all hypotheses
of Section 6 hold and `α 1 = β 1 = 2`, yet `f_3(1/2) < f_2(1/2)` while `f_1(1/2) = f_2(1/2)`. -/
theorem errata_lemma_half_counterexample :
    ∃ cfg : TwoSimConfig,
      ∃ (hL1 : 1 < cfg.L) (hL1' : 1 < cfg.L + 1) (hL2 : 2 < cfg.L + 1) (hL3 : 3 < cfg.L + 1),
        cfg.L = 3 ∧ cfg.N = 2 ∧
        cfg.α ⟨1, hL1⟩ = cfg.β ⟨1, hL1⟩ ∧
        cfg.f ⟨3, hL3⟩ (1 / 2) < cfg.f ⟨2, hL2⟩ (1 / 2) ∧
        cfg.f ⟨1, hL1'⟩ (1 / 2) = cfg.f ⟨2, hL2⟩ (1 / 2) := by
  let cfg : TwoSimConfig :=
    { L := 3, hL := by decide, a := 1 / 2, ha_pos := by norm_num, ha_lt_one := by norm_num
      α := ![1, 2, 3], β := ![3, 2, 1]
      hα := fun i ↦ by fin_cases i <;> norm_num
      hβ := fun i ↦ by fin_cases i <;> norm_num
      π := ![1 / 3, 1 / 3, 1 / 3], hπ_pos := fun i ↦ by fin_cases i <;> norm_num
      hπ_sum := by simp [Fin.sum_univ_three]; norm_num
      strictAnti_diff := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢; norm_num
      N := 2, hN_pos := by decide, hN_le := by decide
      diff_nonneg := fun i hi ↦ by fin_cases i <;> simp at hi ⊢
      diff_neg := fun i hi ↦ by fin_cases i <;> simp at hi ⊢ }
  refine ⟨cfg, by decide, by decide, by decide, by decide, rfl, rfl, by norm_num [cfg], ?_, ?_⟩
  · exact (cfg.f_half_lt_iff ⟨3, by decide⟩ ⟨2, by decide⟩).mpr (by
      simp only [TwoSimConfig.T_def, cfg, Fin.sum_univ_three]; norm_num)
  · rw [cfg.f_half, cfg.f_half, show cfg.T ⟨1, by decide⟩ = cfg.T ⟨2, by decide⟩ by
      simp only [TwoSimConfig.T_def, cfg, Fin.sum_univ_three]; norm_num]


end Papers.arxiv_2604_09899.TwoSimilarities
