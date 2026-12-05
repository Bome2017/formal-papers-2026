module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Han Wang, "Sparse Polynomial-Weighted
   Expansions", arXiv:2606.24972 (v4), https://arxiv.org/abs/2606.24972. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24972.DichotomySampling
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Four-Way Window Partition, Rare Prefixes, and Locked-Graph Glue

This module formalizes the window classification, rare-prefix estimate, polynomial-locking
specialization, and exterior-window span lower bound in `arXiv:2606.24972v4` under standard Lean
axioms:

1. Slice identities for `windowWord` (`windowWord_eq_append`, `take_windowWord`,
   `drop_windowWord`) and prefix-stability lemmas for `spanSplit` (`spanSplit_eq_of_prefix`) and
   `greedyBlocks` (`greedyBlocks_prefix_match`).
2. The integer top-Newton normalization factor `topNormFactor Q d w` ($A = Q \omega_d \ge 1$) and
   the explicit long-window span threshold `minLongSpanConst b Q d w`.
3. The four-way partition of `windowIndexSet S N W` into `shortWindowSet`, `rareLongWindowSet`,
   `exteriorWindowSet`, and `interiorWindowSet`, together with the exact sum decomposition
   `sum_windowSpan_four_way_eq`.
4. Uniform long-window prefix bounds (`windowPrefix_bounds`), the rare-prefix total span bound
   (`sum_rareLongWindowSet_le`), the locked polynomial graph specification
   (`lockedPrefixGraph_spec`), and the exterior-window span lower bound
   (`exteriorWindow_span_ge`).

## Main declarations

- `Papers.«arxiv-2606.24972».windowWord_eq_append`, `take_windowWord`, `drop_windowWord`,
  `spanSplit_eq_of_prefix`, `greedyBlocks_prefix_match`.
- `Papers.«arxiv-2606.24972».topNormFactor`, `topNormFactor_pos_and_cast`, `lockTarget`,
  `extTarget`, `minLongSpanConst`, `minLongSpanConst_pos`, `minLongSpanConst_bounds`.
- `Papers.«arxiv-2606.24972».windowPrefix`, `windowPostPrefix`, `shortWindowSet`, `longWindowSet`,
  `prefixOccSet`, `rareLongWindowSet`, `nonrareLongWindowSet`, `lockedPrefixGraph`,
  `lockedPrefixMu`, `interiorWindowSet`, `exteriorWindowSet`, `sum_windowSpan_four_way_eq`.
- `Papers.«arxiv-2606.24972».windowPrefix_bounds`, `sum_rareLongWindowSet_le`,
  `lockedPrefixGraph_spec`, `exteriorWindow_span_ge`.

## Source correspondence

- `EP260_v5.tex`, Section 2, lines 402–537 (`arXiv:2606.24972v4`),
  covering `\label{eq:prefixspan}`, `\label{eq:prefixcount}`, `\label{eq:rare}`,
  `\label{lem:locking}`, and `\label{lem:dichotomy}`.

-/

public section

namespace Papers.arxiv_2606_24972

open Polynomial

/-! ### `windowWord` slice helpers and prefix stability of `spanSplit` and `greedyBlocks` -/

/-- Splitting identity for `windowWord` across an additive length `r₁ + r₂`. -/
theorem windowWord_eq_append (S : Set ℕ) (k r₁ r₂ : ℕ) :
    windowWord S k (r₁ + r₂) = windowWord S k r₁ ++ windowWord S (k + r₁) r₂ := by
  rw [windowWord_def, windowWord_def, windowWord_def, List.range_add, List.map_append,
    List.map_map]
  congr 1
  refine List.map_congr_left fun r _ ↦ ?_
  simp only [Function.comp_apply, Nat.add_assoc]

/-- Taking the first `r ≤ m` entries of `windowWord S k m` yields `windowWord S k r`. -/
theorem take_windowWord (S : Set ℕ) (k : ℕ) {r m : ℕ} (h : r ≤ m) :
    (windowWord S k m).take r = windowWord S k r := by
  have hm : m = r + (m - r) := (Nat.add_sub_of_le h).symm
  rw [hm, windowWord_eq_append, List.take_left' (length_windowWord S k r)]

/-- Dropping the first `r ≤ m` entries of `windowWord S k m` yields
`windowWord S (k + r) (m - r)`. -/
theorem drop_windowWord (S : Set ℕ) (k : ℕ) {r m : ℕ} (h : r ≤ m) :
    (windowWord S k m).drop r = windowWord S (k + r) (m - r) := by
  have hm : m = r + (m - r) := (Nat.add_sub_of_le h).symm
  conv_lhs => rw [hm]
  rw [windowWord_eq_append, List.drop_left' (length_windowWord S k r)]

/-- Prefix stability of `spanSplit`: once `u` reaches span `target`, appending `extra` leaves the
extracted prefix unchanged and appends `extra` to the remaining suffix. -/
theorem spanSplit_eq_of_prefix {target : ℕ} {u extra : List ℕ} (hu : target ≤ wordSpan u) :
    (spanSplit target (u ++ extra)).1 = (spanSplit target u).1 ∧
      (spanSplit target (u ++ extra)).2 = (spanSplit target u).2 ++ extra := by
  induction u generalizing target with
  | nil =>
    rw [wordSpan_nil] at hu
    obtain rfl : target = 0 := by omega
    simp
  | cons g gs ih =>
    cases target with
    | zero => simp
    | succ t =>
      rw [wordSpan_cons] at hu
      simp only [List.cons_append, spanSplit_succ_cons]
      split_ifs with htg
      · simp
      · obtain ⟨ih1, ih2⟩ := ih (target := t + 1 - g) (by omega)
        simp [ih1, ih2]

/-- Prefix stability of `greedyBlocks`: for `1 ≤ target`, every completed block of
`greedyBlocks target u` appears at the same index in `greedyBlocks target (u ++ extra)` with
identical `word`, `startIdx`, and `endIdx`. -/
theorem greedyBlocks_prefix_match {target : ℕ} (ht : 1 ≤ target) {u extra : List ℕ} :
    ∃ hle : (greedyBlocks target u).length ≤ (greedyBlocks target (u ++ extra)).length,
      ∀ (r : ℕ) (hr : r < (greedyBlocks target u).length),
        let b₁ := (greedyBlocks target u)[r]
        let b₂ := (greedyBlocks target (u ++ extra))[r]'(lt_of_lt_of_le hr hle)
        b₁.word = b₂.word ∧ b₁.startIdx = b₂.startIdx ∧ b₁.endIdx = b₂.endIdx := by
  induction hlen : u.length using Nat.strongRecOn generalizing u with
  | ind n ih =>
    by_cases hu : target ≤ wordSpan u
    · have hu_ext : target ≤ wordSpan (u ++ extra) := by
        rw [wordSpan_append]; omega
      obtain ⟨hsp1, hsp2⟩ := spanSplit_eq_of_prefix (extra := extra) hu
      have hlt : (spanSplit target u).2.length < n :=
        hlen ▸ length_spanSplit_snd_lt ht hu
      obtain ⟨hle_sub, hmatch_sub⟩ := ih _ hlt (u := (spanSplit target u).2) rfl
      rw [greedyBlocks_eq_cons ht hu, greedyBlocks_eq_cons ht hu_ext]
      simp only [hsp1, hsp2]
      have hle_len :
          ({ word := (spanSplit target u).1, startIdx := 0,
             endIdx := (spanSplit target u).1.length,
             remSpan := wordSpan (spanSplit target u).2 } ::
            (greedyBlocks target (spanSplit target u).2).map
              (shiftBlockSegment (spanSplit target u).1.length)).length ≤
          ({ word := (spanSplit target u).1, startIdx := 0,
             endIdx := (spanSplit target u).1.length,
             remSpan := wordSpan ((spanSplit target u).2 ++ extra) } ::
            (greedyBlocks target ((spanSplit target u).2 ++ extra)).map
              (shiftBlockSegment (spanSplit target u).1.length)).length := by
        simpa only [List.length_cons, List.length_map] using Nat.add_le_add_right hle_sub 1
      refine ⟨hle_len, fun r hr ↦ ?_⟩
      cases r with
      | zero => simp
      | succ r =>
        simp only [List.length_cons, Nat.add_lt_add_iff_right, List.length_map] at hr
        have hsub := hmatch_sub r hr
        simp only [List.getElem_cons_succ, List.getElem_map, word_shiftBlockSegment,
          startIdx_shiftBlockSegment, endIdx_shiftBlockSegment]
        exact ⟨hsub.1, congrArg _ hsub.2.1, congrArg _ hsub.2.2⟩
    · rw [greedyBlocks_eq_nil_of_not fun hc ↦ hu hc.2]
      exact ⟨Nat.zero_le _, fun r hr ↦ by simp at hr⟩

/-! ### Top-Newton normalization factor and minimum long-window span constant -/

/-- Integer top-Newton normalization factor $A = Q \omega_d$, where $\omega_d$ is the degree-$d$
Newton coefficient of $w$. -/
noncomputable def topNormFactor (Q d : ℕ) (w : ℚ[X]) : ℤ :=
  (Q : ℤ) * (newtonCoeff w d).num

/-- Unfolding identity for `topNormFactor`. -/
theorem topNormFactor_def (Q d : ℕ) (w : ℚ[X]) :
    topNormFactor Q d w = (Q : ℤ) * (newtonCoeff w d).num := by
  rfl

/-- Positivity $1 \le A$ and rational cast $(A : \mathbb{Q}) = Q \omega_d$ for `topNormFactor` when
$Q \ge 1$, $w \in \mathrm{Int}(\mathbb{Z})$ has degree at most $d$, and $1 \le \omega_d$. -/
theorem topNormFactor_pos_and_cast {Q d : ℕ} {w : ℚ[X]} (hQ : 1 ≤ Q)
    (hw_int : w ∈ Polynomial.intValuedInt) (hw_deg : w.natDegree ≤ d)
    (hw_top : 1 ≤ newtonCoeff w d) :
    1 ≤ topNormFactor Q d w ∧ (topNormFactor Q d w : ℚ) = (Q : ℚ) * newtonCoeff w d := by
  rcases (mem_intValuedInt_iff_newtonCoeff hw_deg).mp hw_int d le_rfl with ⟨c, hc⟩
  have hnum : (newtonCoeff w d).num = c := by rw [← hc, Rat.num_intCast]
  have hc_pos : 1 ≤ c := by exact_mod_cast (hc.symm ▸ hw_top : (1 : ℚ) ≤ (c : ℚ))
  have hQZ : (1 : ℤ) ≤ (Q : ℤ) := by exact_mod_cast hQ
  rw [topNormFactor_def, hnum]
  refine ⟨by nlinarith, ?_⟩
  push_cast
  rw [hc]

/-- Discrete integer prefix-locking span target
$\Lambda_{\mathrm{lock}} L + 1 = (d + s + 2) L + 1$. -/
def lockTarget (d L : ℕ) : ℕ :=
  (d + triangularDim d + 2) * L + 1

/-- Unfolding identity for `lockTarget`. -/
theorem lockTarget_def (d L : ℕ) :
    lockTarget d L = (d + triangularDim d + 2) * L + 1 := by
  rfl

/-- Discrete integer exterior-continuation span target
$\Lambda_{\mathrm{ext}} L + 1 = (d + s + 2) L + 1$. -/
def extTarget (d L : ℕ) : ℕ :=
  (d + triangularDim d + 2) * L + 1

/-- Unfolding identity for `extTarget`. -/
theorem extTarget_def (d L : ℕ) :
    extTarget d L = (d + triangularDim d + 2) * L + 1 := by
  rfl

/-- Minimum long-window span multiplier $C_{0,\min}(b, Q, d, w) \ge 32$ ensuring sufficient span
budget for prefix locking, the post-prefix interior-exterior dichotomy, exterior continuation
extraction, $b$-primary denominator clearing, and interior greedy block retention. -/
noncomputable def minLongSpanConst (b Q d : ℕ) (w : ℚ[X]) : ℝ :=
  let A_nat : ℕ := (topNormFactor Q d w).natAbs + 1
  let C_clear : ℝ :=
    Real.logb 2 (A_nat : ℝ) + (triangularDim d : ℝ) * Real.logb 2 (b : ℝ) + 1
  let C_ell : ℝ :=
    (triangularDim d : ℝ) + max 0 (Real.logb (b : ℝ) (4 * (A_nat : ℝ))) + 1
  max 32
    (max (4 * (lockConst d + (d : ℝ) + 1))
      (max (4 * (2 * (d : ℝ) + 2 * localGapConst b Q w d + 1))
        (max (4 * (extConst d + 2))
          (max (8 * (C_clear + (d : ℝ) + localGapConst b Q w d + 1))
            (32 * (7 * C_ell + contConst d + (triangularDim d : ℝ) + 3))))))

/-- Unfolding identity for `minLongSpanConst`. -/
theorem minLongSpanConst_def (b Q d : ℕ) (w : ℚ[X]) :
    minLongSpanConst b Q d w =
      let A_nat : ℕ := (topNormFactor Q d w).natAbs + 1
      let C_clear : ℝ :=
        Real.logb 2 (A_nat : ℝ) + (triangularDim d : ℝ) * Real.logb 2 (b : ℝ) + 1
      let C_ell : ℝ :=
        (triangularDim d : ℝ) + max 0 (Real.logb (b : ℝ) (4 * (A_nat : ℝ))) + 1
      max 32
        (max (4 * (lockConst d + (d : ℝ) + 1))
          (max (4 * (2 * (d : ℝ) + 2 * localGapConst b Q w d + 1))
            (max (4 * (extConst d + 2))
              (max (8 * (C_clear + (d : ℝ) + localGapConst b Q w d + 1))
                (32 * (7 * C_ell + contConst d + (triangularDim d : ℝ) + 3)))))) := by
  rfl

/-- Strict positivity of `minLongSpanConst`. -/
theorem minLongSpanConst_pos (b Q d : ℕ) (w : ℚ[X]) : 0 < minLongSpanConst b Q d w := by
  rw [minLongSpanConst_def]
  exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 32) (le_max_left _ _)

/-- Component budget inequalities satisfied whenever `minLongSpanConst b Q d w ≤ C₀`. -/
theorem minLongSpanConst_bounds {b Q d : ℕ} {w : ℚ[X]} {C₀ : ℝ}
    (hC₀ : minLongSpanConst b Q d w ≤ C₀) :
    let A_nat : ℕ := (topNormFactor Q d w).natAbs + 1
    let C_clear : ℝ :=
      Real.logb 2 (A_nat : ℝ) + (triangularDim d : ℝ) * Real.logb 2 (b : ℝ) + 1
    let C_ell : ℝ :=
      (triangularDim d : ℝ) + max 0 (Real.logb (b : ℝ) (4 * (A_nat : ℝ))) + 1
    32 ≤ C₀ ∧
      4 * (lockConst d + (d : ℝ) + 1) ≤ C₀ ∧
      4 * (2 * (d : ℝ) + 2 * localGapConst b Q w d + 1) ≤ C₀ ∧
      4 * (extConst d + 2) ≤ C₀ ∧
      8 * (C_clear + (d : ℝ) + localGapConst b Q w d + 1) ≤ C₀ ∧
      32 * (7 * C_ell + contConst d + (triangularDim d : ℝ) + 3) ≤ C₀ := by
  rw [minLongSpanConst_def] at hC₀
  dsimp only at hC₀ ⊢
  refine ⟨(le_max_left _ _).trans hC₀, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((le_max_left _ _).trans (le_max_right _ _)).trans hC₀
  · exact ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hC₀
  · exact ((le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hC₀
  · exact ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))).trans hC₀
  · exact ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))).trans hC₀

/-! ### Four-way window classification and exact span sum decomposition -/

/-- Shortest initial gap prefix of `windowWord S k (windowWordLen b S N W)` whose span reaches
`lockTarget d (logScale b N)`. -/
noncomputable def windowPrefix (d b : ℕ) (S : Set ℕ) (N W k : ℕ) : List ℕ :=
  (spanSplit (lockTarget d (logScale b N)) (windowWord S k (windowWordLen b S N W))).1

/-- Unfolding identity for `windowPrefix`. -/
theorem windowPrefix_def (d b : ℕ) (S : Set ℕ) (N W k : ℕ) :
    windowPrefix d b S N W k =
      (spanSplit (lockTarget d (logScale b N)) (windowWord S k (windowWordLen b S N W))).1 := by
  rfl

/-- Remaining post-prefix gap word of `windowWord S k (windowWordLen b S N W)` after
`windowPrefix`. -/
noncomputable def windowPostPrefix (d b : ℕ) (S : Set ℕ) (N W k : ℕ) : List ℕ :=
  (spanSplit (lockTarget d (logScale b N)) (windowWord S k (windowWordLen b S N W))).2

/-- Unfolding identity for `windowPostPrefix`. -/
theorem windowPostPrefix_def (d b : ℕ) (S : Set ℕ) (N W k : ℕ) :
    windowPostPrefix d b S N W k =
      (spanSplit (lockTarget d (logScale b N)) (windowWord S k (windowWordLen b S N W))).2 := by
  rfl

/-- Set of short window indices $k \in \mathrm{windowIndexSet}(S, N, W)$ with $V_k \le C_0 L$. -/
noncomputable def shortWindowSet (b : ℕ) (C₀ : ℝ) (S : Set ℕ) (N W : ℕ) : Finset ℕ :=
  (windowIndexSet S N W).filter
    (fun k ↦ (windowSpan S k (windowWordLen b S N W) : ℝ) ≤ C₀ * (logScale b N : ℝ))

/-- Unfolding identity for `shortWindowSet`. -/
theorem shortWindowSet_def (b : ℕ) (C₀ : ℝ) (S : Set ℕ) (N W : ℕ) :
    shortWindowSet b C₀ S N W =
      (windowIndexSet S N W).filter
        (fun k ↦ (windowSpan S k (windowWordLen b S N W) : ℝ) ≤ C₀ * (logScale b N : ℝ)) := by
  rfl

@[simp]
theorem mem_shortWindowSet_iff {b : ℕ} {C₀ : ℝ} {S : Set ℕ} {N W k : ℕ} :
    k ∈ shortWindowSet b C₀ S N W ↔
      k ∈ windowIndexSet S N W ∧
        (windowSpan S k (windowWordLen b S N W) : ℝ) ≤ C₀ * (logScale b N : ℝ) :=
  Finset.mem_filter

/-- Set of long window indices $k \in \mathrm{windowIndexSet}(S, N, W)$ with $C_0 L < V_k$. -/
noncomputable def longWindowSet (b : ℕ) (C₀ : ℝ) (S : Set ℕ) (N W : ℕ) : Finset ℕ :=
  (windowIndexSet S N W).filter
    (fun k ↦ C₀ * (logScale b N : ℝ) < (windowSpan S k (windowWordLen b S N W) : ℝ))

/-- Unfolding identity for `longWindowSet`. -/
theorem longWindowSet_def (b : ℕ) (C₀ : ℝ) (S : Set ℕ) (N W : ℕ) :
    longWindowSet b C₀ S N W =
      (windowIndexSet S N W).filter
        (fun k ↦ C₀ * (logScale b N : ℝ) < (windowSpan S k (windowWordLen b S N W) : ℝ)) := by
  rfl

@[simp]
theorem mem_longWindowSet_iff {b : ℕ} {C₀ : ℝ} {S : Set ℕ} {N W k : ℕ} :
    k ∈ longWindowSet b C₀ S N W ↔
      k ∈ windowIndexSet S N W ∧
        C₀ * (logScale b N : ℝ) < (windowSpan S k (windowWordLen b S N W) : ℝ) :=
  Finset.mem_filter

/-- Set of long window indices in $(N, N + W]$ whose initial locking prefix equals `p`. -/
noncomputable def prefixOccSet (d b : ℕ) (C₀ : ℝ) (S : Set ℕ) (N W : ℕ) (p : List ℕ) :
    Finset ℕ :=
  (longWindowSet b C₀ S N W).filter (fun k ↦ windowPrefix d b S N W k = p)

/-- Unfolding identity for `prefixOccSet`. -/
theorem prefixOccSet_def (d b : ℕ) (C₀ : ℝ) (S : Set ℕ) (N W : ℕ) (p : List ℕ) :
    prefixOccSet d b C₀ S N W p =
      (longWindowSet b C₀ S N W).filter (fun k ↦ windowPrefix d b S N W k = p) := by
  rfl

@[simp]
theorem mem_prefixOccSet_iff {d b : ℕ} {C₀ : ℝ} {S : Set ℕ} {N W : ℕ} {p : List ℕ} {k : ℕ} :
    k ∈ prefixOccSet d b C₀ S N W p ↔
      k ∈ longWindowSet b C₀ S N W ∧ windowPrefix d b S N W k = p :=
  Finset.mem_filter

/-- Set of long window indices whose initial prefix occurs at most $d + 1$ times among long
windows in $(N, N + W]$. -/
noncomputable def rareLongWindowSet (d b : ℕ) (C₀ : ℝ) (S : Set ℕ) (N W : ℕ) : Finset ℕ :=
  (longWindowSet b C₀ S N W).filter
    (fun k ↦ (prefixOccSet d b C₀ S N W (windowPrefix d b S N W k)).card ≤ d + 1)

/-- Unfolding identity for `rareLongWindowSet`. -/
theorem rareLongWindowSet_def (d b : ℕ) (C₀ : ℝ) (S : Set ℕ) (N W : ℕ) :
    rareLongWindowSet d b C₀ S N W =
      (longWindowSet b C₀ S N W).filter
        (fun k ↦ (prefixOccSet d b C₀ S N W (windowPrefix d b S N W k)).card ≤ d + 1) := by
  rfl

@[simp]
theorem mem_rareLongWindowSet_iff {d b : ℕ} {C₀ : ℝ} {S : Set ℕ} {N W k : ℕ} :
    k ∈ rareLongWindowSet d b C₀ S N W ↔
      k ∈ longWindowSet b C₀ S N W ∧
        (prefixOccSet d b C₀ S N W (windowPrefix d b S N W k)).card ≤ d + 1 :=
  Finset.mem_filter

/-- Set of nonrare long window indices whose initial prefix occurs at least $d + 2$ times among
long windows in $(N, N + W]$. -/
noncomputable def nonrareLongWindowSet (d b : ℕ) (C₀ : ℝ) (S : Set ℕ) (N W : ℕ) : Finset ℕ :=
  (longWindowSet b C₀ S N W).filter
    (fun k ↦ d + 2 ≤ (prefixOccSet d b C₀ S N W (windowPrefix d b S N W k)).card)

/-- Unfolding identity for `nonrareLongWindowSet`. -/
theorem nonrareLongWindowSet_def (d b : ℕ) (C₀ : ℝ) (S : Set ℕ) (N W : ℕ) :
    nonrareLongWindowSet d b C₀ S N W =
      (longWindowSet b C₀ S N W).filter
        (fun k ↦ d + 2 ≤ (prefixOccSet d b C₀ S N W (windowPrefix d b S N W k)).card) := by
  rfl

@[simp]
theorem mem_nonrareLongWindowSet_iff {d b : ℕ} {C₀ : ℝ} {S : Set ℕ} {N W k : ℕ} :
    k ∈ nonrareLongWindowSet d b C₀ S N W ↔
      k ∈ longWindowSet b C₀ S N W ∧
        d + 2 ≤ (prefixOccSet d b C₀ S N W (windowPrefix d b S N W k)).card :=
  Finset.mem_filter

/-- Locked rational polynomial graph $P_p \in \mathbb{Q}[X]$ of degree at most $d$ interpolating
the terminal carries $R_{a_k + G}$ across `prefixOccSet d b C₀ S N W p` when one exists with
denominator multiplier $1 \le T_p \le W^s$, and `0` otherwise. -/
noncomputable def lockedPrefixGraph (b Q d : ℕ) (w : ℚ[X]) (C₀ : ℝ) (S : Set ℕ) (N W : ℕ)
    (p : List ℕ) : ℚ[X] := by
  classical
  exact
    if h :
        ∃ P_p : ℚ[X],
          P_p.natDegree ≤ d ∧
            (∀ k ∈ prefixOccSet d b C₀ S N W p,
              carrySeq b Q w S (supportEnum S k + wordSpan p) =
                Rat.cast (P_p.eval ((supportEnum S k + wordSpan p : ℕ) : ℚ))) ∧
            ∃ T_p : ℤ,
              1 ≤ T_p ∧ T_p ≤ (W : ℤ) ^ triangularDim d ∧
                (T_p : ℚ) • P_p ∈ Polynomial.intValuedInt then
      h.choose
    else 0

/-- Normalized top-Newton state $\mu_p = \vartheta_d(P_p) / A$ of `lockedPrefixGraph`. -/
noncomputable def lockedPrefixMu (b Q d : ℕ) (w : ℚ[X]) (C₀ : ℝ) (S : Set ℕ) (N W : ℕ)
    (p : List ℕ) : ℚ :=
  topState (topNormFactor Q d w) d (lockedPrefixGraph b Q d w C₀ S N W p)

/-- Unfolding identity for `lockedPrefixMu`. -/
theorem lockedPrefixMu_def (b Q d : ℕ) (w : ℚ[X]) (C₀ : ℝ) (S : Set ℕ) (N W : ℕ) (p : List ℕ) :
    lockedPrefixMu b Q d w C₀ S N W p =
      topState (topNormFactor Q d w) d (lockedPrefixGraph b Q d w C₀ S N W p) := by
  rfl

/-- Set of nonrare long window indices whose post-prefix interior segment has span at least
$V_k / 4$. -/
noncomputable def interiorWindowSet (b Q d : ℕ) (w : ℚ[X]) (C₀ : ℝ) (S : Set ℕ) (N W : ℕ) :
    Finset ℕ :=
  (nonrareLongWindowSet d b C₀ S N W).filter (fun k ↦
    (1 / 4 : ℝ) * (windowSpan S k (windowWordLen b S N W) : ℝ) ≤
      (wordSpan
        (interiorPrefix b
          (lockedPrefixMu b Q d w C₀ S N W (windowPrefix d b S N W k))
          (windowPostPrefix d b S N W k)) : ℝ))

/-- Unfolding identity for `interiorWindowSet`. -/
theorem interiorWindowSet_def (b Q d : ℕ) (w : ℚ[X]) (C₀ : ℝ) (S : Set ℕ) (N W : ℕ) :
    interiorWindowSet b Q d w C₀ S N W =
      (nonrareLongWindowSet d b C₀ S N W).filter (fun k ↦
        (1 / 4 : ℝ) * (windowSpan S k (windowWordLen b S N W) : ℝ) ≤
          (wordSpan
            (interiorPrefix b
              (lockedPrefixMu b Q d w C₀ S N W (windowPrefix d b S N W k))
              (windowPostPrefix d b S N W k)) : ℝ)) := by
  rfl

@[simp]
theorem mem_interiorWindowSet_iff {b Q d : ℕ} {w : ℚ[X]} {C₀ : ℝ} {S : Set ℕ} {N W k : ℕ} :
    k ∈ interiorWindowSet b Q d w C₀ S N W ↔
      k ∈ nonrareLongWindowSet d b C₀ S N W ∧
        (1 / 4 : ℝ) * (windowSpan S k (windowWordLen b S N W) : ℝ) ≤
          (wordSpan
            (interiorPrefix b
              (lockedPrefixMu b Q d w C₀ S N W (windowPrefix d b S N W k))
              (windowPostPrefix d b S N W k)) : ℝ) :=
  Finset.mem_filter

/-- Set of nonrare long window indices whose post-prefix interior segment has span strictly below
$V_k / 4$. -/
noncomputable def exteriorWindowSet (b Q d : ℕ) (w : ℚ[X]) (C₀ : ℝ) (S : Set ℕ) (N W : ℕ) :
    Finset ℕ :=
  (nonrareLongWindowSet d b C₀ S N W).filter (fun k ↦
    ¬ ((1 / 4 : ℝ) * (windowSpan S k (windowWordLen b S N W) : ℝ) ≤
      (wordSpan
        (interiorPrefix b
          (lockedPrefixMu b Q d w C₀ S N W (windowPrefix d b S N W k))
          (windowPostPrefix d b S N W k)) : ℝ)))

/-- Unfolding identity for `exteriorWindowSet`. -/
theorem exteriorWindowSet_def (b Q d : ℕ) (w : ℚ[X]) (C₀ : ℝ) (S : Set ℕ) (N W : ℕ) :
    exteriorWindowSet b Q d w C₀ S N W =
      (nonrareLongWindowSet d b C₀ S N W).filter (fun k ↦
        ¬ ((1 / 4 : ℝ) * (windowSpan S k (windowWordLen b S N W) : ℝ) ≤
          (wordSpan
            (interiorPrefix b
              (lockedPrefixMu b Q d w C₀ S N W (windowPrefix d b S N W k))
              (windowPostPrefix d b S N W k)) : ℝ))) := by
  rfl

@[simp]
theorem mem_exteriorWindowSet_iff {b Q d : ℕ} {w : ℚ[X]} {C₀ : ℝ} {S : Set ℕ} {N W k : ℕ} :
    k ∈ exteriorWindowSet b Q d w C₀ S N W ↔
      k ∈ nonrareLongWindowSet d b C₀ S N W ∧
        ¬ ((1 / 4 : ℝ) * (windowSpan S k (windowWordLen b S N W) : ℝ) ≤
          (wordSpan
            (interiorPrefix b
              (lockedPrefixMu b Q d w C₀ S N W (windowPrefix d b S N W k))
              (windowPostPrefix d b S N W k)) : ℝ)) :=
  Finset.mem_filter

/-- Exact four-way sum decomposition of `windowSpan` across `shortWindowSet`,
`rareLongWindowSet`, `exteriorWindowSet`, and `interiorWindowSet`. -/
theorem sum_windowSpan_four_way_eq (b Q d : ℕ) (w : ℚ[X]) (C₀ : ℝ) (S : Set ℕ) (N W : ℕ) :
    let m := windowWordLen b S N W
    ∑ k ∈ windowIndexSet S N W, (windowSpan S k m : ℝ) =
      (∑ k ∈ shortWindowSet b C₀ S N W, (windowSpan S k m : ℝ)) +
        (∑ k ∈ rareLongWindowSet d b C₀ S N W, (windowSpan S k m : ℝ)) +
        (∑ k ∈ exteriorWindowSet b Q d w C₀ S N W, (windowSpan S k m : ℝ)) +
        (∑ k ∈ interiorWindowSet b Q d w C₀ S N W, (windowSpan S k m : ℝ)) := by
  intro m
  have hlong_eq :
      longWindowSet b C₀ S N W =
        (windowIndexSet S N W).filter
          (fun k ↦ ¬ ((windowSpan S k m : ℝ) ≤ C₀ * (logScale b N : ℝ))) := by
    ext k
    simp only [m, mem_longWindowSet_iff, Finset.mem_filter, not_le]
  have hnonrare_eq :
      nonrareLongWindowSet d b C₀ S N W =
        (longWindowSet b C₀ S N W).filter
          (fun k ↦ ¬ ((prefixOccSet d b C₀ S N W (windowPrefix d b S N W k)).card ≤ d + 1)) := by
    ext k
    simp only [mem_nonrareLongWindowSet_iff, Finset.mem_filter, not_le, Nat.lt_iff_add_one_le]
  have h1 :
      (∑ k ∈ shortWindowSet b C₀ S N W, (windowSpan S k m : ℝ)) +
          ∑ k ∈ longWindowSet b C₀ S N W, (windowSpan S k m : ℝ) =
        ∑ k ∈ windowIndexSet S N W, (windowSpan S k m : ℝ) := by
    rw [shortWindowSet_def, hlong_eq]
    exact Finset.sum_filter_add_sum_filter_not _ _ _
  have h2 :
      (∑ k ∈ rareLongWindowSet d b C₀ S N W, (windowSpan S k m : ℝ)) +
          ∑ k ∈ nonrareLongWindowSet d b C₀ S N W, (windowSpan S k m : ℝ) =
        ∑ k ∈ longWindowSet b C₀ S N W, (windowSpan S k m : ℝ) := by
    rw [rareLongWindowSet_def, hnonrare_eq]
    exact Finset.sum_filter_add_sum_filter_not _ _ _
  have h3 :
      (∑ k ∈ interiorWindowSet b Q d w C₀ S N W, (windowSpan S k m : ℝ)) +
          ∑ k ∈ exteriorWindowSet b Q d w C₀ S N W, (windowSpan S k m : ℝ) =
        ∑ k ∈ nonrareLongWindowSet d b C₀ S N W, (windowSpan S k m : ℝ) := by
    rw [interiorWindowSet_def, exteriorWindowSet_def]
    exact Finset.sum_filter_add_sum_filter_not _ _ _
  linarith

/-! ### Prefix bounds, rare-prefix estimate, locking specialization, and exterior dichotomy -/

/-- Uniform prefix slice, span, positive-word membership, post-prefix span, and post-prefix gap
bounds across all long windows $k \in \mathrm{longWindowSet}(b, C_0, S, N, W)$ for $W \le N$ and
sufficiently large $N$. -/
theorem windowPrefix_bounds {b : ℕ} (hb : 2 ≤ b) {w : ℚ[X]}
    (hw_int : w ∈ Polynomial.intValuedInt) {d N_pos : ℕ} (hw_deg : w.natDegree ≤ d)
    (hw_pos : ∀ n > N_pos, 1 ≤ w.eval (n : ℚ)) {S : Set ℕ} (hS_inf : S.Infinite)
    {P_num : ℤ} {Q_full : ℕ} (hQ_full : 1 ≤ Q_full)
    (hser : (P_num : ℝ) / (Q_full : ℝ) = weightedSeries b w S) {C₀ : ℝ}
    (hC₀ : minLongSpanConst b (Nat.radicalCoprimePart b Q_full) d w ≤ C₀) :
    ∃ N₁ : ℕ, ∀ N ≥ N₁, ∀ W ≤ N, ∀ k ∈ longWindowSet b C₀ S N W,
      let L := logScale b N
      let m := windowWordLen b S N W
      let p := windowPrefix d b S N W k
      let rem := windowPostPrefix d b S N W k
      p ++ rem = windowWord S k m ∧
        windowWord S k p.length = p ∧
        rem = windowWord S (k + p.length) rem.length ∧
        lockConst d * (L : ℝ) < (wordSpan p : ℝ) ∧
        (wordSpan p : ℝ) ≤ (lockConst d + (d : ℝ) + 1) * (L : ℝ) ∧
        p ∈ positiveWords m ((lockConst d + (d : ℝ) + 1) * (L : ℝ)) ∧
        (3 / 4 : ℝ) * (windowSpan S k m : ℝ) ≤ (wordSpan rem : ℝ) ∧
        ∀ g ∈ rem, 1 ≤ g ∧
          (g : ℝ) ≤ (d : ℝ) * (L : ℝ) +
            localGapConst b (Nat.radicalCoprimePart b Q_full) w d := by
  set Q := Nat.radicalCoprimePart b Q_full
  rcases supportEnum_le_three_mul_and_window_disp hb hw_int hw_deg hw_pos hS_inf hQ_full hser
    with ⟨N_disp, hN_disp⟩
  let L_min : ℕ := Nat.ceil (1 + localGapConst b Q w d) + 1
  refine ⟨max N_disp (b ^ L_min), fun N hN W hWN k hk_long ↦ ?_⟩
  intro L m p rem
  have hN_d : N_disp ≤ N := (le_max_left _ _).trans hN
  have hL_ge : L_min ≤ L := logScale_ge_of_pow_le hb ((le_max_right _ _).trans hN)
  have hL1 : 1 ≤ L := le_trans (by omega : 1 ≤ L_min) hL_ge
  have hL1R : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
  have hL_gap : 1 + localGapConst b Q w d ≤ (L : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_of_succ_le hL_ge))
  obtain ⟨hk_win, hVk_gt⟩ := mem_longWindowSet_iff.mp hk_long
  have hk_Ioc := (mem_windowIndexSet_iff hS_inf).mp hk_win
  have hgap_bound := (hN_disp N hN_d W hWN k hk_Ioc).2
  have hcat : p ++ rem = windowWord S k m := by
    dsimp only [p, rem, m, L]
    rw [windowPrefix_def, windowPostPrefix_def]
    exact spanSplit_append _ _
  have hlen_sum : p.length + rem.length = m := by
    have h := congrArg List.length hcat
    rwa [List.length_append, length_windowWord] at h
  have hp_len_le : p.length ≤ m := by omega
  have hp_eq : windowWord S k p.length = p := by
    rw [← take_windowWord S k hp_len_le, ← hcat, List.take_left]
  have hrem_eq : rem = windowWord S (k + p.length) rem.length := by
    calc
      rem = (p ++ rem).drop p.length := List.drop_left.symm
      _ = (windowWord S k m).drop p.length := by rw [hcat]
      _ = windowWord S (k + p.length) (m - p.length) := drop_windowWord S k hp_len_le
      _ = windowWord S (k + p.length) rem.length := by
          rw [show m - p.length = rem.length by omega]
  set B_gap : ℝ := (d : ℝ) * (L : ℝ) + localGapConst b Q w d
  have hB_gap_nn : 0 ≤ B_gap := by
    dsimp [B_gap]; have := localGapConst_pos b Q w d; positivity
  have hall_word : ∀ g ∈ windowWord S k m, 1 ≤ g ∧ (g : ℝ) ≤ B_gap := by
    intro g hg
    rw [windowWord_def, List.mem_map] at hg
    rcases hg with ⟨r, hr, rfl⟩
    exact ⟨supportGap_pos hS_inf (k + r), hgap_bound r (List.mem_range.mp hr)⟩
  have hrem_gaps : ∀ g ∈ rem, 1 ≤ g ∧ (g : ℝ) ≤ B_gap := fun g hg ↦
    hall_word g (hcat ▸ List.mem_append_right _ hg)
  have hp_pos : ∀ g ∈ p, 1 ≤ g := fun g hg ↦
    (hall_word g (hcat ▸ List.mem_append_left _ hg)).1
  have hC₀_lock : 4 * (lockConst d + (d : ℝ) + 1) ≤ C₀ :=
    (minLongSpanConst_bounds hC₀).2.1
  have hlock_nn : 0 ≤ lockConst d := by rw [lockConst_def]; positivity
  have htarget_cast : (lockTarget d L : ℝ) = lockConst d * (L : ℝ) + 1 := by
    rw [lockTarget_def, lockConst_def]; push_cast; ring
  have htarget_lt_Vk : (lockTarget d L : ℝ) < (windowSpan S k m : ℝ) := by
    have h1 : (lockTarget d L : ℝ) ≤ 4 * (lockConst d + (d : ℝ) + 1) * (L : ℝ) := by
      rw [htarget_cast]; nlinarith [Nat.cast_nonneg (α := ℝ) d]
    exact lt_of_le_of_lt (h1.trans (mul_le_mul_of_nonneg_right hC₀_lock (Nat.cast_nonneg L))) hVk_gt
  have htarget_le_span : lockTarget d L ≤ wordSpan (windowWord S k m) := by
    rw [wordSpan_windowWord hS_inf k m]
    exact Nat.le_of_lt (Nat.cast_lt.mp htarget_lt_Vk)
  have hp_ge_nat : lockTarget d L ≤ wordSpan p := by
    dsimp only [p, m, L]
    rw [windowPrefix_def]
    exact le_wordSpan_spanSplit_fst htarget_le_span
  have hp_gt : lockConst d * (L : ℝ) < (wordSpan p : ℝ) := by
    have hp_geR : (lockTarget d L : ℝ) ≤ (wordSpan p : ℝ) := by exact_mod_cast hp_ge_nat
    linarith [htarget_cast]
  set M_gap : ℕ := Nat.floor B_gap
  have hp_le_nat : wordSpan p ≤ lockTarget d L + M_gap := by
    dsimp only [p, m, L]
    rw [windowPrefix_def]
    exact wordSpan_spanSplit_fst_le fun g hg ↦ Nat.le_floor (hall_word g hg).2
  have hp_le : (wordSpan p : ℝ) ≤ (lockConst d + (d : ℝ) + 1) * (L : ℝ) := by
    have hp_leR : (wordSpan p : ℝ) ≤ (lockTarget d L : ℝ) + (M_gap : ℝ) := by
      exact_mod_cast hp_le_nat
    have hM_le : (M_gap : ℝ) ≤ B_gap := Nat.floor_le hB_gap_nn
    dsimp [B_gap] at hM_le
    nlinarith [htarget_cast, hL_gap]
  have hS_max_nn : 0 ≤ (lockConst d + (d : ℝ) + 1) * (L : ℝ) := by positivity
  have hp_mem : p ∈ positiveWords m ((lockConst d + (d : ℝ) + 1) * (L : ℝ)) :=
    (mem_positiveWords_iff hS_max_nn).mpr ⟨hp_pos, hp_len_le, hp_le⟩
  have hspan_sum : (wordSpan p : ℝ) + (wordSpan rem : ℝ) = (windowSpan S k m : ℝ) := by
    have h := congrArg wordSpan hcat
    rw [wordSpan_append, wordSpan_windowWord hS_inf k m] at h
    exact_mod_cast h
  have hp_quarter : (wordSpan p : ℝ) ≤ (1 / 4 : ℝ) * (windowSpan S k m : ℝ) := by
    have h1 : (lockConst d + (d : ℝ) + 1) * (L : ℝ) ≤ (1 / 4 : ℝ) * (C₀ * (L : ℝ)) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) L]
    linarith
  exact ⟨hcat, hp_eq, hrem_eq, hp_gt, hp_le, hp_mem, by linarith, hrem_gaps⟩

/-- Total span of rare-prefix long windows is $o(m W)$ uniformly over admissible windows
$N^\theta \le W \le N$ with density $\delta \le \delta_0$ whenever
$\omega_{\Lambda_{\mathrm{lock}} + d + 1}(\sqrt{\delta_0}) < \theta$. -/
theorem sum_rareLongWindowSet_le {b : ℕ} (hb : 2 ≤ b) {w : ℚ[X]}
    (hw_int : w ∈ Polynomial.intValuedInt) {d N_pos : ℕ} (hw_deg : w.natDegree ≤ d)
    (hw_pos : ∀ n > N_pos, 1 ≤ w.eval (n : ℚ)) {S : Set ℕ} (hS_inf : S.Infinite)
    {P_num : ℤ} {Q_full : ℕ} (hQ_full : 1 ≤ Q_full)
    (hser : (P_num : ℝ) / (Q_full : ℝ) = weightedSeries b w S) {C₀ : ℝ}
    (hC₀ : minLongSpanConst b (Nat.radicalCoprimePart b Q_full) d w ≤ C₀)
    {θ δ₀ ε : ℝ} (hθ_pos : 0 < θ) (hδ₀_pos : 0 < δ₀) (hδ₀_le : δ₀ ≤ 1 / 4)
    (hent : wordEntropyExp b (lockConst d + (d : ℝ) + 1) (Real.sqrt δ₀) < θ)
    (hε_pos : 0 < ε) :
    ∃ N_ε : ℕ, ∀ N ≥ N_ε, ∀ W : ℕ, (N : ℝ) ^ θ ≤ (W : ℝ) → W ≤ N →
      windowDensity S N W ≤ δ₀ →
      ∑ k ∈ rareLongWindowSet d b C₀ S N W,
        (windowSpan S k (windowWordLen b S N W) : ℝ) ≤
          ε * (windowWordLen b S N W : ℝ) * (W : ℝ) := by
  set Q := Nat.radicalCoprimePart b Q_full
  set C₁ : ℝ := lockConst d + (d : ℝ) + 1
  set ρ₀ : ℝ := Real.sqrt δ₀
  set ε_p : ℝ := wordEntropyExp b C₁ ρ₀
  have hC₁_ge3 : 3 ≤ C₁ := by
    dsimp [C₁]; rw [lockConst_def]; linarith [Nat.cast_nonneg (α := ℝ) d,
      Nat.cast_nonneg (α := ℝ) (triangularDim d)]
  have hC₁_pos : 0 < C₁ := by linarith
  have hρ_pos : 0 < ρ₀ := Real.sqrt_pos.mpr hδ₀_pos
  have hρ_half : ρ₀ ≤ 1 / 2 := by
    have h := Real.sqrt_le_sqrt hδ₀_le
    have hq : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rwa [hq] at h
  have hρ_le : ρ₀ ≤ min (1 / 2 : ℝ) (C₁ / 2) := le_min hρ_half (by linarith)
  rcases windowPrefix_bounds hb hw_int hw_deg hw_pos hS_inf hQ_full hser hC₀ with ⟨N₁, hN₁⟩
  rcases windowSpan_le hb hw_int hw_deg hw_pos hS_inf hQ_full hser with ⟨N₂, hN₂⟩
  rcases windowWordLen_tendsto_unif hb hw_int hw_deg hw_pos hS_inf hQ_full hser hθ_pos 1
    with ⟨N_m, hN_m⟩
  let K_const : ℝ :=
    ((d + 1 : ℕ) : ℝ) * wordCountConst b C₁ ρ₀ * ((d : ℝ) + localGapConst b Q w d)
  rcases exists_mul_logScale_pow_le_rpow hb 1 (C := K_const / ε) (sub_pos.mpr hent)
    with ⟨N₃, hN₃⟩
  refine ⟨max b (max N₁ (max N₂ (max N_m N₃))), fun N hN W hW_lo hWN hδ ↦ ?_⟩
  have hNb : b ≤ N := (le_max_left _ _).trans hN
  have hN2 : 2 ≤ N := hb.trans hNb
  have hN_1 : N₁ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN_2 : N₂ ≤ N :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN
  have hN_m' : N_m ≤ N :=
    ((le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hN
  have hN_3 : N₃ ≤ N :=
    ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hN
  set L := logScale b N
  set m := windowWordLen b S N W
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    exact_mod_cast hN_m N hN_m' W hW_lo hWN
  have hL1 : 1 ≤ L := logScale_ge_of_pow_le hb (by simpa using hNb)
  have hL1R : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
  let P_words := positiveWords m (C₁ * (L : ℝ))
  let F : List ℕ → Finset ℕ := fun p ↦
    if (prefixOccSet d b C₀ S N W p).card ≤ d + 1 then prefixOccSet d b C₀ S N W p else ∅
  have hsub : rareLongWindowSet d b C₀ S N W ⊆ P_words.biUnion F := fun k hk ↦ by
    obtain ⟨hk_long, hk_card⟩ := mem_rareLongWindowSet_iff.mp hk
    have hp_mem : windowPrefix d b S N W k ∈ P_words :=
      (hN₁ N hN_1 W hWN k hk_long).2.2.2.2.2.1
    rw [Finset.mem_biUnion]
    refine ⟨windowPrefix d b S N W k, hp_mem, ?_⟩
    dsimp [F]
    rw [ite_eq_left_iff.mpr fun h ↦ (h hk_card).elim, mem_prefixOccSet_iff]
    exact ⟨hk_long, rfl⟩
  have hcard_rare :
      (rareLongWindowSet d b C₀ S N W).card ≤ (d + 1) * P_words.card := by
    calc
      (rareLongWindowSet d b C₀ S N W).card
        ≤ (P_words.biUnion F).card := Finset.card_le_card hsub
      _ ≤ ∑ p ∈ P_words, (F p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ P_words, (d + 1) := Finset.sum_le_sum fun p _ ↦ by
          dsimp [F]; split_ifs with hc
          · exact hc
          · exact Nat.zero_le _
      _ = (d + 1) * P_words.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have hm_le : (m : ℝ) ≤ ρ₀ * (L : ℝ) := by
    have hfl : (m : ℝ) ≤ (L : ℝ) * Real.sqrt (windowDensity S N W) := by
      dsimp only [m, L]
      rw [windowWordLen_def]
      exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
    exact hfl.trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hδ)
      (Nat.cast_nonneg L)).trans_eq (mul_comm _ _))
  have hP_card : (P_words.card : ℝ) ≤ wordCountConst b C₁ ρ₀ * (N : ℝ) ^ ε_p :=
    card_positiveWords_le hb hC₁_pos hρ_pos hρ_le hN2 hm_le
  set B_span : ℝ := (m : ℝ) * (((d : ℝ) + localGapConst b Q w d) * (L : ℝ))
  have hB_span_nn : 0 ≤ B_span := by
    dsimp [B_span]; have := localGapConst_pos b Q w d; positivity
  have hterm_le : ∀ k ∈ rareLongWindowSet d b C₀ S N W,
      (windowSpan S k m : ℝ) ≤ B_span := fun k hk ↦ by
    have hk_win : k ∈ windowIndexSet S N W :=
      (mem_longWindowSet_iff.mp (mem_rareLongWindowSet_iff.mp hk).1).1
    refine (hN₂ N hN_2 W hWN k hk_win m le_rfl).trans ?_
    dsimp [B_span]
    exact (mul_le_mul_iff_right₀ hm_pos).mpr (by nlinarith [localGapConst_pos b Q w d])
  have hsum_le1 :
      ∑ k ∈ rareLongWindowSet d b C₀ S N W, (windowSpan S k m : ℝ) ≤
        (K_const * (L : ℝ) * (N : ℝ) ^ ε_p) * (m : ℝ) := by
    calc
      ∑ k ∈ rareLongWindowSet d b C₀ S N W, (windowSpan S k m : ℝ)
        ≤ ∑ _k ∈ rareLongWindowSet d b C₀ S N W, B_span := Finset.sum_le_sum hterm_le
      _ = ((rareLongWindowSet d b C₀ S N W).card : ℝ) * B_span := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (((d + 1 : ℕ) : ℝ) * (wordCountConst b C₁ ρ₀ * (N : ℝ) ^ ε_p)) * B_span := by
          refine mul_le_mul ?_ le_rfl hB_span_nn (by
            have := one_le_wordCountConst hb hC₁_pos hρ_pos hρ_le
            have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
            have := Real.rpow_nonneg hN0 ε_p
            positivity)
          have hcR : ((rareLongWindowSet d b C₀ S N W).card : ℝ) ≤
              ((d + 1 : ℕ) : ℝ) * (P_words.card : ℝ) := by exact_mod_cast hcard_rare
          exact hcR.trans (mul_le_mul_of_nonneg_left hP_card (Nat.cast_nonneg _))
      _ = (K_const * (L : ℝ) * (N : ℝ) ^ ε_p) * (m : ℝ) := by dsimp [K_const, B_span]; ring
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have KL_le : K_const * (L : ℝ) ≤ ε * (N : ℝ) ^ (θ - ε_p) := by
    have hm_asymp :=
      mul_le_mul_of_nonneg_left (by simpa only [pow_one] using hN₃ N hN_3) hε_pos.le
    have hsimp : ε * ((K_const / ε) * (L : ℝ)) = K_const * (L : ℝ) := by field_simp [hε_pos.ne']
    linarith
  have hKL_N : K_const * (L : ℝ) * (N : ℝ) ^ ε_p ≤ ε * (W : ℝ) := by
    calc
      K_const * (L : ℝ) * (N : ℝ) ^ ε_p
        ≤ (ε * (N : ℝ) ^ (θ - ε_p)) * (N : ℝ) ^ ε_p :=
          mul_le_mul_of_nonneg_right KL_le (Real.rpow_nonneg hN_pos.le _)
      _ = ε * ((N : ℝ) ^ (θ - ε_p) * (N : ℝ) ^ ε_p) := by ring
      _ = ε * (N : ℝ) ^ θ := by rw [← Real.rpow_add hN_pos, sub_add_cancel]
      _ ≤ ε * (W : ℝ) := mul_le_mul_of_nonneg_left hW_lo hε_pos.le
  exact hsum_le1.trans (((mul_le_mul_iff_left₀ hm_pos).mpr hKL_N).trans_eq (by ring))

/-- Polynomial locking specialized to `lockedPrefixGraph`: for all sufficiently large $N$, all
$W \le N$, and every nonrare prefix $p$ with `#prefixOccSet \ge d + 2$, `lockedPrefixGraph` has
degree at most $d$, interpolates all terminal carries $R_{a_k + G}$ across `prefixOccSet`, and has
an integer clearing multiplier $1 \le T_p \le W^s$. -/
theorem lockedPrefixGraph_spec {b : ℕ} (hb : 2 ≤ b) {w : ℚ[X]}
    (hw_int : w ∈ Polynomial.intValuedInt) {d N_pos : ℕ} (hw_deg : w.natDegree ≤ d)
    (hw_pos : ∀ n > N_pos, 1 ≤ w.eval (n : ℚ)) {S : Set ℕ} (hS_inf : S.Infinite)
    {P_num : ℤ} {Q_full : ℕ} (hQ_full : 1 ≤ Q_full)
    (hser : (P_num : ℝ) / (Q_full : ℝ) = weightedSeries b w S) {C₀ : ℝ}
    (hC₀ : minLongSpanConst b (Nat.radicalCoprimePart b Q_full) d w ≤ C₀) :
    let Q := Nat.radicalCoprimePart b Q_full
    ∃ N_lock : ℕ, ∀ N ≥ N_lock, ∀ W ≤ N, ∀ p : List ℕ,
      d + 2 ≤ (prefixOccSet d b C₀ S N W p).card →
      let P_p := lockedPrefixGraph b Q d w C₀ S N W p
      P_p.natDegree ≤ d ∧
        (∀ k ∈ prefixOccSet d b C₀ S N W p,
          carrySeq b Q w S (supportEnum S k + wordSpan p) =
            Rat.cast (P_p.eval ((supportEnum S k + wordSpan p : ℕ) : ℚ))) ∧
        ∃ T_p : ℤ,
          1 ≤ T_p ∧ T_p ≤ (W : ℤ) ^ triangularDim d ∧
            (T_p : ℚ) • P_p ∈ Polynomial.intValuedInt := by
  intro Q
  rcases exists_dvd_pow_radicalPart b Q_full with ⟨N_star, hdvd⟩
  rcases supportEnum_le_three_mul_and_window_disp hb hw_int hw_deg hw_pos hS_inf hQ_full hser
    with ⟨N_disp, hN_disp⟩
  rcases windowPrefix_bounds hb hw_int hw_deg hw_pos hS_inf hQ_full hser hC₀ with ⟨N₁, hN₁⟩
  let C_B : ℝ := carryBoundConst b Q w * (4 : ℝ) ^ d
  let N_gap : ℕ := Nat.ceil ((d + 2 : ℝ) * C_B) + 1
  refine ⟨max 2 (max N_star (max N_disp (max N₁ N_gap))), fun N hN W hWN p hcard ↦ ?_⟩
  have hN2 : 2 ≤ N := (le_max_left _ _).trans hN
  have hN_star : N_star ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN_d : N_disp ≤ N :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN
  have hN_1 : N₁ ≤ N :=
    ((le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hN
  have hN_g : N_gap ≤ N :=
    ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hN
  let occ : Finset ℕ := (prefixOccSet d b C₀ S N W p).image (supportEnum S)
  have hocc_card : d + 2 ≤ occ.card := by
    rwa [Finset.card_image_of_injective _ (supportEnum_strictMono hS_inf).injective]
  obtain ⟨k₀, hk₀⟩ : (prefixOccSet d b C₀ S N W p).Nonempty :=
    Finset.card_pos.mp (by omega)
  obtain ⟨hk₀_long, hk₀_p⟩ := mem_prefixOccSet_iff.mp hk₀
  have hp_span_gt : lockConst d * (logScale b N : ℝ) < (wordSpan p : ℝ) := by
    simpa only [hk₀_p] using (hN₁ N hN_1 W hWN k₀ hk₀_long).2.2.2.1
  have hp_span_ge : (d + triangularDim d + 2) * logScale b N ≤ wordSpan p := by
    rw [lockConst_def] at hp_span_gt
    have hlt_cast : (((d + triangularDim d + 2) * logScale b N : ℕ) : ℝ) < (wordSpan p : ℝ) := by
      push_cast; exact hp_span_gt
    exact (Nat.cast_lt.mp hlt_cast).le
  let B_R : ℝ := C_B * (N : ℝ) ^ d
  have hex_lock := exists_lockedGraph (b := b) (Q := Q) (d := d) (W := W) (B_R := B_R)
    (w := w) (S := S) (gs := p) (occ := occ) hb hS_inf hw_int hw_deg hocc_card
    (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ ↦ ?_) ?_
  · rcases hex_lock.exists with ⟨P_w, hPw_deg, hPw_eval, hPw_T⟩
    have hex :
        ∃ P_p : ℚ[X],
          P_p.natDegree ≤ d ∧
            (∀ k ∈ prefixOccSet d b C₀ S N W p,
              carrySeq b Q w S (supportEnum S k + wordSpan p) =
                Rat.cast (P_p.eval ((supportEnum S k + wordSpan p : ℕ) : ℚ))) ∧
            ∃ T_p : ℤ,
              1 ≤ T_p ∧ T_p ≤ (W : ℤ) ^ triangularDim d ∧
                (T_p : ℚ) • P_p ∈ Polynomial.intValuedInt :=
      ⟨P_w, hPw_deg, fun k hk ↦ hPw_eval _ (Finset.mem_image_of_mem _ hk), hPw_T⟩
    change (lockedPrefixGraph b Q d w C₀ S N W p).natDegree ≤ d ∧ _
    have hdef : lockedPrefixGraph b Q d w C₀ S N W p = hex.choose := by
      classical
      rw [lockedPrefixGraph]
      split_ifs
      rfl
    rw [hdef]
    exact hex.choose_spec
  · rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
    obtain ⟨hk_long, hk_p⟩ := mem_prefixOccSet_iff.mp hk
    have hpre := (hN₁ N hN_1 W hWN k hk_long).2.1
    rw [hk_p] at hpre
    exact ⟨k, rfl, hpre⟩
  · rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
    obtain ⟨hk_long, hk_p⟩ := mem_prefixOccSet_iff.mp hk
    have hk_Ioc := (mem_windowIndexSet_iff hS_inf).mp (mem_longWindowSet_iff.mp hk_long).1
    have hbounds := hN₁ N hN_1 W hWN k hk_long
    have hcat := hbounds.1
    have hp_word : windowWord S k p.length = p := by simpa only [hk_p] using hbounds.2.1
    have hp_len : p.length ≤ windowWordLen b S N W := by
      have h := congrArg List.length hcat
      rw [List.length_append, length_windowWord, hk_p] at h
      omega
    have hy_eq : supportEnum S k + wordSpan p = supportEnum S (k + p.length) := by
      calc
        supportEnum S k + wordSpan p
          = supportEnum S k + wordSpan (windowWord S k p.length) := by rw [hp_word]
        _ = supportEnum S (k + p.length) := supportEnum_add_wordSpan_windowWord hS_inf k p.length
    have hy_3N : supportEnum S k + wordSpan p ≤ 3 * N := by
      rw [hy_eq]
      exact ((hN_disp N hN_d W hWN k hk_Ioc).1 p.length hp_len).1
    have hy_star : N_star ≤ supportEnum S k + wordSpan p := by
      have := hk_Ioc.1; omega
    rcases carrySeq_mem_int hb hw_int hQ_full hser hdvd (N := supportEnum S k + wordSpan p)
      hy_star with ⟨R_y, hRy⟩
    refine ⟨R_y, hRy.symm, ?_⟩
    rw [hRy]
    refine (abs_carrySeq_le hb Q hw_deg S (supportEnum S k + wordSpan p)).trans ?_
    have h4N : ((supportEnum S k + wordSpan p + 1 : ℕ) : ℝ) ≤ 4 * (N : ℝ) := by
      exact_mod_cast (by omega : supportEnum S k + wordSpan p + 1 ≤ 4 * N)
    have hpow4 : ((supportEnum S k + wordSpan p + 1 : ℕ) : ℝ) ^ d ≤ (4 : ℝ) ^ d * (N : ℝ) ^ d :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) h4N d).trans_eq (mul_pow 4 (N : ℝ) d)
    have hC_pos := one_le_carryBoundConst b Q w
    dsimp [B_R, C_B]
    nlinarith [mul_le_mul_of_nonneg_left hpow4 (by linarith : 0 ≤ carryBoundConst b Q w)]
  · rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
    have hk_Ioc := (mem_windowIndexSet_iff hS_inf).mp
      (mem_longWindowSet_iff.mp (mem_prefixOccSet_iff.mp hk).1).1
    rcases carrySeq_mem_int hb hw_int hQ_full hser hdvd (N := supportEnum S k)
      (by have := hk_Ioc.1; omega) with ⟨R_x, hRx⟩
    exact ⟨R_x, hRx.symm⟩
  · rcases Finset.mem_image.mp hx₁ with ⟨k₁, hk₁, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨k₂, hk₂, rfl⟩
    rcases Set.mem_Ioc.mp ((mem_windowIndexSet_iff hS_inf).mp
      (mem_longWindowSet_iff.mp (mem_prefixOccSet_iff.mp hk₁).1).1) with ⟨hk₁_lo, hk₁_hi⟩
    rcases Set.mem_Ioc.mp ((mem_windowIndexSet_iff hS_inf).mp
      (mem_longWindowSet_iff.mp (mem_prefixOccSet_iff.mp hk₂).1).1) with ⟨hk₂_lo, hk₂_hi⟩
    exact abs_le.mpr ⟨by omega, by omega⟩
  · set s := triangularDim d
    have hCB_pos : 0 < C_B := by
      dsimp [C_B]; have := one_le_carryBoundConst b Q w; positivity
    have hN_gt_CB : (d + 2 : ℝ) * C_B < (N : ℝ) :=
      lt_of_le_of_lt (Nat.le_ceil _)
        (by exact_mod_cast (Nat.lt_of_add_one_le hN_g : Nat.ceil ((d + 2 : ℝ) * C_B) < N))
    have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have hCB_lt_sq : (d + 2 : ℝ) * C_B < (N : ℝ) ^ 2 :=
      lt_of_lt_of_le hN_gt_CB (by nlinarith)
    have hWs_le : (W : ℝ) ^ s ≤ (N : ℝ) ^ s :=
      pow_le_pow_left₀ (Nat.cast_nonneg W) (by exact_mod_cast hWN) s
    have hNds_pos : 0 < (N : ℝ) ^ d * (N : ℝ) ^ s := by positivity
    have hlhs_lt : (d + 2 : ℝ) * B_R * (W : ℝ) ^ s < (N : ℝ) ^ (d + s + 2) := by
      calc
        (d + 2 : ℝ) * B_R * (W : ℝ) ^ s
          = ((d + 2 : ℝ) * C_B) * (N : ℝ) ^ d * (W : ℝ) ^ s := by dsimp [B_R]; ring
        _ ≤ ((d + 2 : ℝ) * C_B) * (N : ℝ) ^ d * (N : ℝ) ^ s :=
            mul_le_mul_of_nonneg_left hWs_le (by positivity)
        _ = ((d + 2 : ℝ) * C_B) * ((N : ℝ) ^ d * (N : ℝ) ^ s) := by ring
        _ < (N : ℝ) ^ 2 * ((N : ℝ) ^ d * (N : ℝ) ^ s) :=
            mul_lt_mul_of_pos_right hCB_lt_sq hNds_pos
        _ = (N : ℝ) ^ (d + s + 2) := by rw [← pow_add, ← pow_add]; ring_nf
    have hb_gt1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
    have hN_le_bL : (N : ℝ) ≤ (b : ℝ) ^ logScale b N := by
      have hceil : Real.logb (b : ℝ) (N : ℝ) ≤ (logScale b N : ℝ) := by
        rw [logScale_def]; exact Nat.le_ceil _
      calc
        (N : ℝ) = (b : ℝ) ^ Real.logb (b : ℝ) (N : ℝ) :=
          (Real.rpow_logb (by linarith) hb_gt1.ne' (by linarith)).symm
        _ ≤ (b : ℝ) ^ (logScale b N : ℝ) := (Real.rpow_le_rpow_left_iff hb_gt1).mpr hceil
        _ = (b : ℝ) ^ logScale b N := Real.rpow_natCast _ _
    have hNpow_le : (N : ℝ) ^ (d + s + 2) ≤ (b : ℝ) ^ wordSpan p := by
      calc
        (N : ℝ) ^ (d + s + 2)
          ≤ ((b : ℝ) ^ logScale b N) ^ (d + s + 2) :=
            pow_le_pow_left₀ (Nat.cast_nonneg N) hN_le_bL _
        _ = (b : ℝ) ^ ((d + s + 2) * logScale b N) := by
            rw [← pow_mul, Nat.mul_comm]
        _ ≤ (b : ℝ) ^ wordSpan p := pow_le_pow_right₀ hb_gt1.le hp_span_ge
    exact lt_of_lt_of_le hlhs_lt hNpow_le

/-- Post-prefix exterior-span lower bound for exterior windows: for all sufficiently large $N$ and
all $W \le N$ with `windowDensity S N W ≤ 1 / 4`, every $k \in \mathrm{exteriorWindowSet}$ has
strictly exterior post-prefix suffix of span at least $V_k / 4$. -/
theorem exteriorWindow_span_ge {b : ℕ} (hb : 2 ≤ b) {w : ℚ[X]}
    (hw_int : w ∈ Polynomial.intValuedInt) {d N_pos : ℕ} (hw_deg : w.natDegree ≤ d)
    (hw_pos : ∀ n > N_pos, 1 ≤ w.eval (n : ℚ)) {S : Set ℕ} (hS_inf : S.Infinite)
    {P_num : ℤ} {Q_full : ℕ} (hQ_full : 1 ≤ Q_full)
    (hser : (P_num : ℝ) / (Q_full : ℝ) = weightedSeries b w S) {C₀ : ℝ}
    (hC₀ : minLongSpanConst b (Nat.radicalCoprimePart b Q_full) d w ≤ C₀) :
    let Q := Nat.radicalCoprimePart b Q_full
    ∃ N_dich : ℕ, ∀ N ≥ N_dich, ∀ W ≤ N,
      windowDensity S N W ≤ 1 / 4 →
      ∀ k ∈ exteriorWindowSet b Q d w C₀ S N W,
        (1 / 4 : ℝ) * (windowSpan S k (windowWordLen b S N W) : ℝ) ≤
          (wordSpan
            (exteriorSuffix b
              (lockedPrefixMu b Q d w C₀ S N W (windowPrefix d b S N W k))
              (windowPostPrefix d b S N W k)) : ℝ) := by
  intro Q
  rcases windowPrefix_bounds hb hw_int hw_deg hw_pos hS_inf hQ_full hser hC₀ with ⟨N₁, hN₁⟩
  refine ⟨max b N₁, fun N hN W hWN hδ k hk_ext ↦ ?_⟩
  have hNb : b ≤ N := (le_max_left _ _).trans hN
  have hN_1 : N₁ ≤ N := (le_max_right _ _).trans hN
  obtain ⟨hk_nonrare, hnot_int⟩ := mem_exteriorWindowSet_iff.mp hk_ext
  have hk_long : k ∈ longWindowSet b C₀ S N W := (mem_nonrareLongWindowSet_iff.mp hk_nonrare).1
  have hVk_gt : C₀ * (logScale b N : ℝ) <
      (windowSpan S k (windowWordLen b S N W) : ℝ) := (mem_longWindowSet_iff.mp hk_long).2
  obtain ⟨hcat, _, _, _, _, _, hrem_span, hrem_gaps⟩ := hN₁ N hN_1 W hWN k hk_long
  set L := logScale b N
  set m := windowWordLen b S N W
  set p := windowPrefix d b S N W k
  set rem := windowPostPrefix d b S N W k
  set μ := lockedPrefixMu b Q d w C₀ S N W p
  have hL1 : 1 ≤ L := logScale_ge_of_pow_le hb (by simpa using hNb)
  have hL1R : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
  have hrem_len : rem.length ≤ m := by
    have h := congrArg List.length hcat
    rw [List.length_append, length_windowWord] at h
    omega
  set B_gap : ℝ := (d : ℝ) * (L : ℝ) + localGapConst b Q w d
  have hB_gap_nn : 0 ≤ B_gap := by
    dsimp [B_gap]; have := localGapConst_pos b Q w d; positivity
  set G_gap : ℕ := Nat.floor B_gap
  have hG_le : (G_gap : ℝ) ≤ B_gap := Nat.floor_le hB_gap_nn
  have hm_le_L : (m : ℝ) ≤ (1 / 2 : ℝ) * (L : ℝ) := by
    have hfl : (m : ℝ) ≤ (L : ℝ) * Real.sqrt (windowDensity S N W) := by
      dsimp only [m, L]
      rw [windowWordLen_def]
      exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
    have hsq : Real.sqrt (windowDensity S N W) ≤ 1 / 2 := by
      have h := Real.sqrt_le_sqrt hδ
      have hq : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
        rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rwa [hq] at h
    nlinarith [Nat.cast_nonneg (α := ℝ) L]
  have hC₀_dich : 4 * (2 * (d : ℝ) + 2 * localGapConst b Q w d + 1) ≤ C₀ :=
    (minLongSpanConst_bounds hC₀).2.2.1
  have hbudget : 2 * (G_gap : ℝ) + (m : ℝ) ≤
      (1 / 4 : ℝ) * (windowSpan S k m : ℝ) := by
    have h1 : 2 * (G_gap : ℝ) + (m : ℝ) ≤
        (2 * (d : ℝ) + 2 * localGapConst b Q w d + 1) * (L : ℝ) := by
      dsimp [B_gap] at hG_le
      nlinarith [localGapConst_pos b Q w d, hL1R]
    have h2 : (2 * (d : ℝ) + 2 * localGapConst b Q w d + 1) * (L : ℝ) ≤
        (1 / 4 : ℝ) * (C₀ * (L : ℝ)) := by nlinarith
    nlinarith
  have hdich := interior_exterior_dichotomy hb μ rem
    (fun g hg ↦ (hrem_gaps g hg).1)
    (fun g hg ↦ Nat.le_floor (hrem_gaps g hg).2)
    hrem_len hrem_span hbudget
  exact hdich.resolve_left hnot_int

end Papers.arxiv_2606_24972
