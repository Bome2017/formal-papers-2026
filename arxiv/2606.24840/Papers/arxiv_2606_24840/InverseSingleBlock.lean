module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga Azenhas, "The inverse reduction map in
   the quantum Littlewood-Richardson bijection", arXiv:2606.24840,
   https://arxiv.org/abs/2606.24840v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24840.ExpandingGeneral

/-!
# Inverse Reduction for Single-Block Symplectic Columns

This module formalizes the single-block inverse-reduction specializations and concrete examples
from Section 3.2 of Olga Azenhas, *The inverse reduction map in the quantum Littlewood-Richardson
bijection* (`arXiv:2606.24840v2`), under standard Lean axioms:

- `lem_reductionsurj` (`\label{lem:reductionsurj}`, single even consecutive block `A`);
- `thm_xA` (`\label{thm:xA}`, with parameters `p₀, t₁`) and `thm_left_word_single_block`
  (left unpaired word plus single block `x_1 ⋯ x_{p_0} A_1`, for nonempty block `2 ≤ t₁`; see
  `README.md` (`## Formalization Notes`) and `Errata.lean` for the `t = 0` unconstrained-`a₁`
  note) and its empty-block (`t = 0`) specialization `cor_left_word_empty_block`;
- `thm_xAy` (`\label{thm:xAy}`, with parameters `p₀, t₁, p₁`) and `thm_two_sided_single_block`
  (two-sided unpaired words `x_1 ⋯ x_{p_0} A_1 y_1 ⋯ y_{p_1}`, for `2 ≤ t₁`) and its empty-block
  (`t = 0`) specialization `cor_two_sided_empty_block`;
- concrete column witnesses `ex_discussion_1`, `ex_discussion_2`, `ex_discussion_3`, and
  `ex_discussion_4` matching `\label{ex:discussion}` items (1)–(3), and `ex_1057_1`.
-/

@[expose] public section

namespace Papers.arxiv_2606_24840

open TauCeti Young

/-! ### 1. Gap bounds, segment widths, and unpaired-word expansion -/

private theorem even_min {a b : ℕ} (ha : Even a) (hb : Even b) : Even (min a b) := by
  rcases le_total a b with h | h <;> [rwa [min_eq_left h]; rwa [min_eq_right h]]

private theorem even_sub {a b : ℕ} (ha : Even a) (hb : Even b) : Even (a - b) := by
  rcases ha with ⟨k, _⟩; rcases hb with ⟨m, _⟩; exact ⟨k - m, by omega⟩

/-- Starting index `gapStart x` of the free interval strictly above `x`. -/
def gapStart (x : ℕ) : ℕ := if Even x then x + 1 else x + 2

/-- Definitional formula for `gapStart`. -/
theorem gapStart_def (x : ℕ) : gapStart x = if Even x then x + 1 else x + 2 := rfl

/-- Evaluation of `gapStart` at even arguments. -/
@[simp] theorem gapStart_even {x : ℕ} (hx : Even x) : gapStart x = x + 1 := by simp [gapStart, hx]

/-- Evaluation of `gapStart` at odd arguments. -/
@[simp] theorem gapStart_odd {x : ℕ} (hx : ¬ Even x) : gapStart x = x + 2 := by
  simp [gapStart, hx]

/-- `gapStart x` is always odd. -/
theorem not_even_gapStart (x : ℕ) : ¬ Even (gapStart x) := by
  by_cases hx : Even x
  · rw [gapStart_even hx, Nat.even_add_one]; exact not_not.mpr hx
  · rw [gapStart_odd hx]; rw [Nat.even_iff] at hx ⊢; omega

/-- Exclusive upper endpoint `gapEnd y` of the free interval strictly below `{y, s(y)}`. -/
def gapEnd (y : ℕ) : ℕ := if Even y then y - 1 else y

/-- Definitional formula for `gapEnd`. -/
theorem gapEnd_def (y : ℕ) : gapEnd y = if Even y then y - 1 else y := rfl

/-- Evaluation of `gapEnd` at even arguments. -/
@[simp] theorem gapEnd_even {y : ℕ} (hy : Even y) : gapEnd y = y - 1 := by simp [gapEnd, hy]

/-- Evaluation of `gapEnd` at odd arguments. -/
@[simp] theorem gapEnd_odd {y : ℕ} (hy : ¬ Even y) : gapEnd y = y := by simp [gapEnd, hy]

/-- For `1 ≤ y`, `gapEnd y` is odd. -/
theorem not_even_gapEnd {y : ℕ} (hy : 1 ≤ y) : ¬ Even (gapEnd y) := by
  by_cases he : Even y
  · rw [gapEnd_even he, Nat.even_iff]; rw [Nat.even_iff] at he; omega
  · rwa [gapEnd_odd he]

/-- Gap width `gapEnd w₂ - gapStart w₁` expressed via the four parity cases of `w₁` and `w₂`. -/
theorem gapEnd_sub_gapStart_eq (w₁ w₂ : ℕ) :
    gapEnd w₂ - gapStart w₁ =
      if (Even w₁ ∧ Even w₂) ∨ (¬ Even w₁ ∧ ¬ Even w₂) then w₂ - w₁ - 2
      else if Even w₁ ∧ ¬ Even w₂ then w₂ - w₁ - 1
      else w₂ - w₁ - 3 := by
  by_cases h1 : Even w₁ <;> by_cases h2 : Even w₂ <;> simp [h1, h2] <;> omega

/-- Sequence of interval widths `(l₁, …, l_{m+1})` allocated across free gaps around `ws`. -/
def wordSegLens (start : ℕ) : List ℕ → ℕ → List ℕ
  | [], cap => [cap]
  | w :: ws, cap =>
    let len := min (gapEnd w - start) cap
    len :: wordSegLens (gapStart w) ws (cap - len)

/-- Definitional base case for `wordSegLens`. -/
theorem wordSegLens_nil (start cap : ℕ) : wordSegLens start [] cap = [cap] := rfl

/-- Step equation for `wordSegLens`. -/
theorem wordSegLens_cons (start w : ℕ) (ws : List ℕ) (cap : ℕ) :
    wordSegLens start (w :: ws) cap =
      min (gapEnd w - start) cap ::
        wordSegLens (gapStart w) ws (cap - min (gapEnd w - start) cap) := rfl

/-- Length of `wordSegLens start ws cap`. -/
@[simp] theorem length_wordSegLens (start : ℕ) (ws : List ℕ) (cap : ℕ) :
    (wordSegLens start ws cap).length = ws.length + 1 := by
  induction ws generalizing start cap <;> simp [wordSegLens, *]

/-- Sum of `wordSegLens start ws cap` equals `cap`. -/
@[simp] theorem sum_wordSegLens (start : ℕ) (ws : List ℕ) (cap : ℕ) :
    (wordSegLens start ws cap).sum = cap := by
  induction ws generalizing start cap with
  | nil => simp [wordSegLens]
  | cons w ws ih => simp only [wordSegLens, List.sum_cons, ih]; omega

/-- First width formula when `ws = w₁ :: ws'` and `start = base + 1`. -/
theorem wordSegLens_zero_of_cons (base w₁ : ℕ) (ws' : List ℕ) (cap : ℕ) :
    (wordSegLens (base + 1) (w₁ :: ws') cap)[0]'(by simp) =
      if Even w₁ then min (w₁ - base - 2) cap else min (w₁ - base - 1) cap := by
  by_cases h1 : Even w₁
  · simp [wordSegLens_cons, h1]; congr 1; omega
  · simp [wordSegLens_cons, h1, Nat.sub_sub]

/-- Intermediate width formula `(wordSegLens start ws cap)[i + 1]` for `i + 1 < ws.length`. -/
theorem wordSegLens_succ_eq (start : ℕ) (ws : List ℕ) (cap : ℕ) {i : ℕ}
    (hi : i + 1 < ws.length) : (wordSegLens start ws cap)[i + 1]'(by simp; omega) =
      min (gapEnd ws[i + 1] - gapStart ws[i])
        (cap - ((wordSegLens start ws cap).take (i + 1)).sum) := by
  induction ws generalizing start cap i with
  | nil => simp at hi
  | cons w ws ih => cases i with
    | zero => cases ws with | nil => simp at hi | cons _ _ => simp [wordSegLens_cons]
    | succ i' =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
      simp only [wordSegLens_cons, List.getElem_cons_succ, List.take_succ_cons, List.sum_cons,
        ih (gapStart w) (cap - min (gapEnd w - start) cap) hi]; congr 1; omega

/-- Final remainder width `(wordSegLens start ws cap)[ws.length]`. -/
theorem wordSegLens_last_eq (start : ℕ) (ws : List ℕ) (cap : ℕ) :
    (wordSegLens start ws cap)[ws.length]'(by simp) =
      cap - ((wordSegLens start ws cap).take ws.length).sum := by
  induction ws generalizing start cap with | nil => simp [wordSegLens] | cons w ws ih =>
    simp only [wordSegLens_cons, List.length_cons, List.getElem_cons_succ, List.take_succ_cons,
      List.sum_cons, ih]; omega

/-- All widths in `wordSegLens start ws cap` are even when `start` is odd, `cap` is even, and
`ws` entries are positive. -/
theorem even_mem_wordSegLens {start : ℕ} {ws : List ℕ} {cap : ℕ}
    (hstart : ¬ Even start) (hpos : ∀ w ∈ ws, 1 ≤ w) (hcap : Even cap) :
    ∀ lᵢ ∈ wordSegLens start ws cap, Even lᵢ := by
  induction ws generalizing start cap with
  | nil => simpa [wordSegLens] using hcap
  | cons w ws ih =>
    have h1 := not_even_gapEnd (hpos w (by simp))
    have hgap : Even (gapEnd w - start) := by rw [Nat.even_iff] at h1 hstart ⊢; omega
    have hlen := even_min hgap hcap
    intro lᵢ hlᵢ; rw [wordSegLens_cons, List.mem_cons] at hlᵢ
    exact hlᵢ.elim (fun h ↦ h ▸ hlen)
      (ih (not_even_gapStart w) (fun u hu ↦ hpos u (by simp [hu])) (even_sub hcap hlen) lᵢ)

/-- Flattened list of newly inserted free entries around `ws` starting at `start`. -/
def wordPoolTake (start : ℕ) : List ℕ → ℕ → List ℕ
  | [], cap => List.range' start cap
  | w :: ws, cap =>
    let len := min (gapEnd w - start) cap
    List.range' start len ++ wordPoolTake (gapStart w) ws (cap - len)

/-- Definitional base case for `wordPoolTake`. -/
theorem wordPoolTake_nil (start cap : ℕ) :
    wordPoolTake start [] cap = List.range' start cap := rfl

/-- Step equation for `wordPoolTake`. -/
theorem wordPoolTake_cons (start w : ℕ) (ws : List ℕ) (cap : ℕ) :
    wordPoolTake start (w :: ws) cap =
      List.range' start (min (gapEnd w - start) cap) ++
        wordPoolTake (gapStart w) ws (cap - min (gapEnd w - start) cap) := rfl

/-- Expanded column segment `T₀ T₁ ⋯ Tₘ` interleaving `ws` with free gap intervals. -/
def wordExpand (start : ℕ) : List ℕ → ℕ → List ℕ
  | [], cap => List.range' start cap
  | w :: ws, cap =>
    let len := min (gapEnd w - start) cap
    List.range' start len ++ w :: wordExpand (gapStart w) ws (cap - len)

/-- Definitional base case for `wordExpand`. -/
theorem wordExpand_nil (start cap : ℕ) : wordExpand start [] cap = List.range' start cap := rfl

/-- Step equation for `wordExpand`. -/
theorem wordExpand_cons (start w : ℕ) (ws : List ℕ) (cap : ℕ) :
    wordExpand start (w :: ws) cap =
      List.range' start (min (gapEnd w - start) cap) ++
        w :: wordExpand (gapStart w) ws (cap - min (gapEnd w - start) cap) := rfl

/-- Explicit factor decomposition `T₀ ++ T₁ ++ ⋯ ++ Tₘ` for `wordExpand`. -/
theorem wordExpand_eq_blocks (start : ℕ) (ws : List ℕ) (cap : ℕ) :
    wordExpand start ws cap =
      List.range' start ((wordSegLens start ws cap)[0]'(by simp)) ++
        ((List.finRange ws.length).map fun i ↦
          ws[i.1] :: List.range' (gapStart ws[i.1])
            ((wordSegLens start ws cap)[i.1 + 1]'(by simp))).flatten := by
  induction ws generalizing start cap with
  | nil => simp [wordExpand, wordSegLens]
  | cons w ws ih =>
    simp only [wordExpand_cons, wordSegLens_cons, List.getElem_cons_zero]
    rw [ih]; simp [List.finRange_succ, List.cons_append, List.map_map, Function.comp_def]

/-! ### 2. Properties of `wordGaps`, `wordPoolTake`, and `wordExpand` -/

private def wordGaps (start bound : ℕ) : List ℕ → List ℕ
  | [] => List.range' start (bound + 1 - start)
  | w :: ws => List.range' start (gapEnd w - start) ++ wordGaps (gapStart w) bound ws

private theorem pairwise_lt_range'_one_step (u len : ℕ) : (List.range' u len).Pairwise (· < ·) :=
  List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ by simp; omega

private theorem take_range'_eq (u m k : ℕ) :
    (List.range' u m).take k = List.range' u (min m k) := by
  induction m generalizing u k with
  | zero => simp
  | succ m ih => cases k <;> simp [List.range'_succ, ih, Nat.succ_min_succ]

private theorem step_constraints_of_cons {start bound w : ℕ} {ws : List ℕ}
    (hstart : ¬ Even start) (hbound : Even bound)
    (hpair : (w :: ws).Pairwise (· < ·)) (hno : NoOddEvenPair (w :: ws))
    (hbnd : ∀ u ∈ w :: ws, start ≤ u ∧ u ≤ bound) :
    start ≤ gapEnd w ∧ gapEnd w ≤ w ∧ w < gapStart w ∧ gapStart w ≤ bound + 1 ∧
      ¬ Even (gapStart w) ∧ (∀ u ∈ ws, gapStart w ≤ u ∧ u ≤ bound) ∧
      ws.Pairwise (· < ·) ∧ NoOddEvenPair ws := by
  rcases List.pairwise_cons.mp hpair with ⟨hw_lt, hws_pair⟩
  have hw := hbnd w (by simp)
  by_cases he : Even w
  · have : start < w := lt_of_le_of_ne hw.1 fun h ↦ hstart (h ▸ he)
    refine ⟨by simp [he]; omega, by simp [he], by simp [he], by simp [he]; omega,
      not_even_gapStart w, fun u hu ↦ ⟨by have := hw_lt u hu; simp [he]; omega,
        (hbnd u (by simp [hu])).2⟩, hws_pair, hno.sublist (List.sublist_cons_self w ws)⟩
  · have : w < bound := lt_of_le_of_ne hw.2 fun h ↦ he (h ▸ hbound)
    refine ⟨by simp [he, hw.1], by simp [he], by simp [he], by simp [he]; omega,
      not_even_gapStart w, fun u hu ↦ ⟨?_, (hbnd u (by simp [hu])).2⟩,
      hws_pair, hno.sublist (List.sublist_cons_self w ws)⟩
    have hwu := hw_lt u hu
    have hne : u ≠ w + 1 := fun h ↦
      hno w (by simp) (by rw [Nat.paritySwap_apply_odd he, ← h]; simp [hu])
    simp [he]; omega

private theorem mem_gap_interval_iff {w z : ℕ} (hw : 1 ≤ w) :
    (z = w ∨ Nat.paritySwap z = w) ↔ gapEnd w ≤ z ∧ z < gapStart w := by
  by_cases hwe : Even w <;> by_cases hze : Even z <;>
    simp [hwe, hze, Nat.paritySwap_apply_even, Nat.paritySwap_apply_odd] <;>
    (rw [Nat.even_iff] at hwe hze; omega)

private theorem wordGaps_spec {start bound : ℕ} {ws : List ℕ}
    (hstart : ¬ Even start) (hbound : Even bound) (hsb : start ≤ bound + 1)
    (hpair : ws.Pairwise (· < ·)) (hno : NoOddEvenPair ws)
    (hbnd : ∀ u ∈ ws, start ≤ u ∧ u ≤ bound) :
    (wordGaps start bound ws).Pairwise (· < ·) ∧
      (wordGaps start bound ws).length + 2 * ws.length = bound + 1 - start ∧
      ∀ z : ℕ, z ∈ wordGaps start bound ws ↔
        start ≤ z ∧ z ≤ bound ∧ z ∉ ws ∧ Nat.paritySwap z ∉ ws := by
  induction ws generalizing start with
  | nil =>
    refine ⟨pairwise_lt_range'_one_step start _, by simp [wordGaps], fun z ↦ ?_⟩
    simp only [wordGaps, List.mem_range', Nat.one_mul, List.not_mem_nil, not_false_eq_true,
      and_true]
    exact ⟨fun ⟨_, _, _⟩ ↦ ⟨by omega, by omega⟩, fun ⟨_, _⟩ ↦ ⟨z - start, by omega, by omega⟩⟩
  | cons w ws ih =>
    obtain ⟨hsg, _, _, hgb, hgs_odd, hws_bnd, hws_pair, hno_ws⟩ :=
      step_constraints_of_cons hstart hbound hpair hno hbnd
    obtain ⟨ih_pair, ih_len, ih_mem⟩ := ih hgs_odd hgb hws_pair hno_ws hws_bnd
    have hw_pos : 1 ≤ w := by
      have := (hbnd w (by simp)).1
      rcases Nat.eq_zero_or_pos start with rfl | _ <;> [exact absurd Even.zero hstart; omega]
    have hdiff : gapStart w - gapEnd w = 2 := by
      by_cases he : Even w <;> [(simp [he]; omega); simp [he]]
    refine ⟨?_, ?_, fun z ↦ ?_⟩
    · rw [wordGaps, List.pairwise_append]
      refine ⟨pairwise_lt_range'_one_step start _, ih_pair, fun x hx y hy ↦ ?_⟩
      rw [List.mem_range'] at hx; have := (ih_mem y).mp hy; omega
    · rw [wordGaps, List.length_append, List.length_range', List.length_cons]; omega
    · rw [wordGaps, List.mem_append, List.mem_range', ih_mem]
      simp only [Nat.one_mul, List.mem_cons, not_or]
      refine ⟨?_, fun ⟨hz_s, hz_b, ⟨hzw, hz_ws⟩, ⟨hsw_w, hsw_ws⟩⟩ ↦ ?_⟩
      · rintro (⟨k, hk, rfl⟩ | ⟨hz_gs, hz_b, hz_nws, hsw_nws⟩)
        · have hnw : ¬ (start + k = w ∨ Nat.paritySwap (start + k) = w) := by
            rw [mem_gap_interval_iff hw_pos]; omega
          have hsw_le : Nat.paritySwap (start + k) ≤ start + k + 1 := by
            by_cases hze : Even (start + k) <;>
              [rw [Nat.paritySwap_apply_even hze]; rw [Nat.paritySwap_apply_odd hze]]; omega
          exact ⟨by omega, by omega,
            ⟨fun h ↦ hnw (.inl h), fun hm ↦ by have := (hws_bnd _ hm).1; omega⟩,
            ⟨fun h ↦ hnw (.inr h), fun hm ↦ by have := (hws_bnd _ hm).1; omega⟩⟩
        · have hnw : ¬ (z = w ∨ Nat.paritySwap z = w) := by
            rw [mem_gap_interval_iff hw_pos]; omega
          exact ⟨by omega, hz_b, ⟨fun h ↦ hnw (.inl h), hz_nws⟩, ⟨fun h ↦ hnw (.inr h), hsw_nws⟩⟩
      · have hng : ¬ (gapEnd w ≤ z ∧ z < gapStart w) := by
          rw [← mem_gap_interval_iff hw_pos]; exact fun h ↦ h.elim hzw hsw_w
        exact if hlt : z < gapEnd w then .inl ⟨z - start, by omega, by omega⟩
          else .inr ⟨by omega, hz_b, hz_ws, hsw_ws⟩

private theorem wordPoolTake_zero (start : ℕ) (ws : List ℕ) : wordPoolTake start ws 0 = [] := by
  induction ws generalizing start <;> simp [wordPoolTake, *]

private theorem wordExpand_spec {start bound : ℕ} {ws : List ℕ} {cap : ℕ}
    (hstart : ¬ Even start) (hbound : Even bound) (hsb : start ≤ bound + 1)
    (hpair : ws.Pairwise (· < ·)) (hno : NoOddEvenPair ws)
    (hbnd : ∀ u ∈ ws, start ≤ u ∧ u ≤ bound)
    (hcap : cap ≤ (wordGaps start bound ws).length) :
    (wordGaps start bound ws).take cap = wordPoolTake start ws cap ∧
      (wordExpand start ws cap).Pairwise (· < ·) ∧
      (∀ z : ℕ, z ∈ wordExpand start ws cap ↔ z ∈ ws ∨ z ∈ wordPoolTake start ws cap) ∧
      (∀ z ∈ wordExpand start ws cap, start ≤ z ∧ z ≤ bound) := by
  induction ws generalizing start cap with
  | nil =>
    rw [wordGaps, List.length_range'] at hcap
    refine ⟨by simp [wordGaps, wordPoolTake, hcap], pairwise_lt_range'_one_step start cap,
      fun _ ↦ by simp [wordExpand, wordPoolTake],
      fun z hz ↦ by rw [wordExpand_nil, List.mem_range'] at hz; omega⟩
  | cons w ws ih =>
    obtain ⟨_, _, _, hgb, hgs_odd, hws_bnd, hws_pair, hno_ws⟩ :=
      step_constraints_of_cons hstart hbound hpair hno hbnd
    rw [wordGaps, List.length_append, List.length_range'] at hcap
    rcases ih (cap := cap - min (gapEnd w - start) cap) hgs_odd hgb hws_pair hno_ws hws_bnd
      (by omega) with ⟨ih_take, ih_pair, ih_mem, ih_bnd⟩
    refine ⟨?_, ?_, fun z ↦ by
        simp only [wordExpand_cons, wordPoolTake_cons, List.mem_append, List.mem_cons, ih_mem]
        tauto, fun z hz ↦ ?_⟩
    · rw [wordGaps, wordPoolTake_cons, List.take_append, take_range'_eq, List.length_range',
        min_comm (gapEnd w - start) cap]
      congr 1; by_cases hle : cap ≤ gapEnd w - start
      · simp [min_eq_left hle, Nat.sub_eq_zero_of_le hle, wordPoolTake_zero]
      · rw [min_eq_right (by omega)]; rwa [min_eq_left (by omega)] at ih_take
    · rw [wordExpand_cons, List.pairwise_append]
      refine ⟨pairwise_lt_range'_one_step start _,
        List.pairwise_cons.mpr ⟨fun z hz ↦ by have := (ih_bnd z hz).1; omega, ih_pair⟩,
        fun x hx y hy ↦ ?_⟩
      rw [List.mem_range'] at hx
      rcases List.mem_cons.mp hy with rfl | hy' <;> [omega; (have := (ih_bnd y hy').1; omega)]
    · rw [wordExpand_cons, List.mem_append, List.mem_cons, List.mem_range'] at hz
      rcases hz with ⟨_, _, rfl⟩ | rfl | h2 <;>
        [omega; exact hbnd _ (by simp); (have := ih_bnd z h2; omega)]

/-! ### 3. Splitting `freePoolPairs`, `greedyPickPairs`, and single-interval bridges -/

/-- A list whose `f`-values are strictly increasing splits as its `< M` prefix followed by its
`≥ M` suffix. -/
theorem list_eq_filter_lt_append_ge {α : Type*} (f : α → ℕ) (M : ℕ) {ps : List α}
    (hps : (ps.map f).Pairwise (· < ·)) :
    ps = ps.filter (fun p ↦ decide (f p < M)) ++ ps.filter (fun p ↦ decide (M ≤ f p)) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.map_cons, List.pairwise_cons] at hps
    have hp_lt : ∀ q ∈ ps, f p < f q := fun q hq ↦ hps.1 _ (List.mem_map.mpr ⟨q, hq, rfl⟩)
    by_cases hpM : f p < M
    · simp only [List.filter_cons, decide_eq_true hpM, decide_eq_false (by omega : ¬ M ≤ f p),
        ↓reduceIte, Bool.false_eq_true, List.cons_append]; exact congrArg (p :: ·) (ih hps.2)
    · have h1 : ps.filter (fun q ↦ decide (f q < M)) = [] :=
        List.filter_eq_nil_iff.mpr fun q hq ↦ by have := hp_lt q hq; simp; omega
      have h2 : ps.filter (fun q ↦ decide (M ≤ f q)) = ps :=
        List.filter_eq_self.mpr fun q hq ↦ by have := hp_lt q hq; simp; omega
      simp [hpM, show M ≤ f p by omega, h1, h2]

/-- Greedy pair selection distributes over list concatenation by shifting the accumulator by twice
the number of pairs picked from the prefix. -/
theorem greedyPickPairs_append (cap : ℕ → ℕ) (ps₁ ps₂ : List (ℕ × ℕ)) (acc : ℕ) :
    greedyPickPairs cap (ps₁ ++ ps₂) acc =
      greedyPickPairs cap ps₁ acc ++
        greedyPickPairs cap ps₂ (acc + 2 * (greedyPickPairs cap ps₁ acc).length) := by
  induction ps₁ generalizing acc with
  | nil => simp
  | cons p ps₁ ih =>
    rw [List.cons_append, greedyPickPairs_cons, greedyPickPairs_cons]
    split_ifs
    · rw [List.cons_append, List.length_cons, ih (acc + 2)]
      exact congrArg (fun k ↦ p :: greedyPickPairs cap ps₁ (acc + 2) ++ greedyPickPairs cap ps₂ k)
        (by omega)
    · exact ih acc

private theorem greedyPickPairs_eq_take_of_const (cap : ℕ → ℕ) (ps : List (ℕ × ℕ)) (c acc : ℕ)
    (hc : Even c) (hacc_even : Even acc) (hacc_le : acc ≤ c)
    (hconst : ∀ p ∈ ps, cap p.1 = c) :
    greedyPickPairs cap ps acc = ps.take ((c - acc) / 2) := by
  induction ps generalizing acc with
  | nil => simp
  | cons p ps ih =>
    have hconst' : ∀ q ∈ ps, cap q.1 = c := fun q hq ↦ hconst q (by simp [hq])
    rw [greedyPickPairs_cons, hconst p (by simp)]
    by_cases hfit : acc + 2 ≤ c
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hfit hn,
        ih (acc + 2) (hacc_even.add even_two) hfit hconst',
        show (c - acc) / 2 = (c - (acc + 2)) / 2 + 1 by omega, List.take_succ_cons]
    · have heq : acc = c := by rw [Nat.even_iff] at hc hacc_even; omega
      rw [ite_eq_right_iff.mpr (by omega), heq, Nat.sub_self, Nat.zero_div, List.take_zero]
      clear ih hfit hconst hacc_even hacc_le heq p
      induction ps with | nil => simp | cons q qs ihq =>
        rw [greedyPickPairs_cons, hconst' q (by simp), ite_eq_right_iff.mpr (by omega)]
        exact ihq fun r hr ↦ hconst' r (by simp [hr])

private theorem filter_flatMap_pairs_Ioc {ps : List (ℕ × ℕ)} {base bound : ℕ}
    (hps : ∀ p ∈ ps, p.2 = p.1 + 1 ∧ ¬ Even p.1) (hbase : Even base) (hbound : Even bound) :
    ((ps.flatMap fun p ↦ [p.1, p.2]).filter (fun z ↦ decide (base < z ∧ z ≤ bound))) =
      (ps.filter fun p ↦ decide (base < p.1 ∧ p.1 ≤ bound)).flatMap fun p ↦ [p.1, p.2] := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hp := hps p (by simp)
    rw [List.flatMap_cons, List.filter_append, ih fun q hq ↦ hps q (by simp [hq]),
      List.filter_cons]
    have : p.1 ≠ base := fun h ↦ hp.2 (h ▸ hbase)
    have : p.1 ≠ bound := fun h ↦ hp.2 (h ▸ hbound)
    by_cases hpI : base < p.1 ∧ p.1 ≤ bound <;>
      [simp [hpI.1, hpI.2, show base < p.2 ∧ p.2 ≤ bound by omega];
       simp [hpI, show ¬ (base < p.2 ∧ p.2 ≤ bound) by omega]]

private theorem take_two_mul_flatMap_pair_local (ps : List (ℕ × ℕ)) (r : ℕ) :
    (ps.flatMap fun p ↦ [p.1, p.2]).take (2 * r) =
      (ps.take r).flatMap fun p ↦ [p.1, p.2] := by
  induction r generalizing ps with
  | zero => simp
  | succ r ih => cases ps with | nil => simp | cons p ps =>
    rw [List.flatMap_cons, show 2 * (r + 1) = 2 * r + 1 + 1 by omega]
    simp [List.take_succ_cons, ih]

private theorem two_mul_div_two_of_even {m : ℕ} (hm : Even m) : 2 * (m / 2) = m :=
  hm.elim fun _ h ↦ by omega

private theorem eq_of_pairwise_lt_of_mem_iff {a b : List ℕ} (ha : a.Pairwise (· < ·))
    (hb : b.Pairwise (· < ·)) (hmem : ∀ x : ℕ, x ∈ a ↔ x ∈ b) : a = b := by
  induction a generalizing b with
  | nil => cases b with | nil => rfl | cons y _ => have := hmem y; simp at this
  | cons x xs ih => cases b with
    | nil => exact absurd ((hmem x).mp (by simp)) (by simp)
    | cons y ys =>
      rcases List.pairwise_cons.mp ha with ⟨hx, hxs⟩
      rcases List.pairwise_cons.mp hb with ⟨hy, hys⟩
      have hxy : x = y := by
        rcases List.mem_cons.mp ((hmem x).mp (by simp)) with rfl | h1; · rfl
        rcases List.mem_cons.mp ((hmem y).mpr (by simp)) with rfl | h2; · rfl
        have := hx y h2; have := hy x h1; omega
      subst hxy; refine congrArg (x :: ·) (ih hxs hys fun z ↦ ?_)
      have hz := hmem z; simp only [List.mem_cons] at hz
      exact ⟨fun h ↦ (hz.mp (.inr h)).resolve_left fun e ↦ lt_irrefl x (e ▸ hx z h),
        fun h ↦ (hz.mpr (.inr h)).resolve_left fun e ↦ lt_irrefl x (e ▸ hy z h)⟩

/-- Specification of greedy pair selection on a half-open interval `(base, bound]` where `capAt`
is constant `acc + cap` and `a` agrees with an unpaired strictly increasing word `ws`. -/
theorem freePoolPairs_Ioc_spec {n l base bound acc cap : ℕ} {a ws : List ℕ}
    (hbase : Even base) (hbound : Even bound) (hbb : base ≤ bound) (hbn : bound ≤ 2 * n)
    (hpair : ws.Pairwise (· < ·)) (hno : NoOddEvenPair ws)
    (hbnd : ∀ w ∈ ws, base < w ∧ w ≤ bound)
    (ha_iff : ∀ z : ℕ, base < z → z ≤ bound → (z ∈ a ↔ z ∈ ws))
    (hacc_even : Even acc) (hcap_even : Even cap) (hcap_le : cap ≤ (bound - base) - 2 * ws.length)
    (hconst : ∀ q ∈ freePoolPairs n a, base < q.1 → q.1 ≤ bound → capAt a l q.1 = acc + cap) :
    let psI := (freePoolPairs n a).filter fun q ↦ decide (base < q.1 ∧ q.1 ≤ bound)
    2 * (greedyPickPairs (capAt a l) psI acc).length = cap ∧
    (greedyPickPairs (capAt a l) psI acc).flatMap (fun q ↦ [q.1, q.2]) =
      wordPoolTake (base + 1) ws cap ∧
    (wordExpand (base + 1) ws cap).Pairwise (· < ·) ∧
    (∀ z : ℕ, z ∈ wordExpand (base + 1) ws cap ↔
      z ∈ ws ∨ z ∈ wordPoolTake (base + 1) ws cap) ∧
    (∀ z ∈ wordExpand (base + 1) ws cap, base + 1 ≤ z ∧ z ≤ bound) := by
  intro psI
  have hstart : ¬ Even (base + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hbase
  obtain ⟨hws_pair, hws_len, hws_mem⟩ := wordGaps_spec hstart hbound (by omega) hpair hno hbnd
  have hpool_eq : (freePool n a).filter (fun z ↦ decide (base < z ∧ z ≤ bound)) =
      wordGaps (base + 1) bound ws := by
    refine eq_of_pairwise_lt_of_mem_iff ((pairwise_lt_freePool n a).filter _) hws_pair fun z ↦ ?_
    rw [List.mem_filter, decide_eq_true_eq, mem_freePool_iff, hws_mem]
    refine ⟨fun ⟨⟨_, _, hna, hnsa⟩, hz1, hz2⟩ ↦ ?_, fun ⟨hz1, hz2, hnws, hnsws⟩ ↦ ?_⟩ <;>
    · have hsw : base < Nat.paritySwap z ∧ Nat.paritySwap z ≤ bound := by
        by_cases hze : Even z
        · rw [Nat.paritySwap_apply_even hze, Nat.even_iff] at *; omega
        · rw [Nat.paritySwap_apply_odd hze]; have : z ≠ bound := fun h ↦ hze (h ▸ hbound); omega
      first
      | exact ⟨hz1, hz2, fun h ↦ hna ((ha_iff z hz1 hz2).mpr h),
          fun h ↦ hnsa ((ha_iff _ hsw.1 hsw.2).mpr h)⟩
      | exact ⟨⟨by omega, by omega, fun h ↦ hnws ((ha_iff z hz1 hz2).mp h),
          fun h ↦ hnsws ((ha_iff _ hsw.1 hsw.2).mp h)⟩, hz1, hz2⟩
  have hflat : psI.flatMap (fun q ↦ [q.1, q.2]) = wordGaps (base + 1) bound ws := by
    rw [← filter_flatMap_pairs_Ioc (fun q hq ↦ ⟨(mem_freePoolPairs_spec hq).1,
      (mem_freePoolPairs_spec hq).2.1⟩) hbase hbound, ← freePool_eq_flatMap_pairs, hpool_eq]
  have hlen_ps : 2 * psI.length = bound - base - 2 * ws.length := by
    have h1 : (psI.flatMap fun q ↦ [q.1, q.2]).length = 2 * psI.length := by
      induction psI with | nil => simp | cons q qs ih => simp [List.flatMap_cons]; omega
    rw [← h1, hflat]; omega
  have hgreedy : greedyPickPairs (capAt a l) psI acc = psI.take (cap / 2) := by
    have := greedyPickPairs_eq_take_of_const (capAt a l) psI (acc + cap) acc
      (hacc_even.add hcap_even) hacc_even (Nat.le_add_right acc cap) fun q hq ↦ by
        simp only [psI, List.mem_filter, decide_eq_true_eq] at hq
        exact hconst q hq.1 hq.2.1 hq.2.2
    rwa [Nat.add_sub_cancel_left] at this
  have hcap_gaps : cap ≤ (wordGaps (base + 1) bound ws).length := by omega
  obtain ⟨htake, hexp⟩ := wordExpand_spec hstart hbound (by omega) hpair hno hbnd hcap_gaps
  refine ⟨?_, ?_, hexp⟩
  · rw [hgreedy, List.length_take_of_le (by omega), two_mul_div_two_of_even hcap_even]
  · rw [hgreedy, ← take_two_mul_flatMap_pair_local, two_mul_div_two_of_even hcap_even, hflat,
      htake]

/-- Any strictly increasing list `T` whose elements are precisely those of `G.1.colList` together
with `expPool n l G.1.colList` equals `expCol n l G.1.colList` and realizes `exp`. -/
theorem expCol_spec_of_pairwise {n l t : ℕ} (hl : l ≤ 2 * n)
    (ht : t ≤ min l (2 * n - l)) (heven : Even (l - t))
    (G : SymplecticTableau n (YoungDiagram.vertical t)) {T : List ℕ}
    (hT_pair : T.Pairwise (· < ·))
    (hT_mem : ∀ z : ℕ, z ∈ T ↔ z ∈ G.1.colList ∨ z ∈ expPool n l G.1.colList) :
    T = expCol n l G.1.colList ∧ IsStrictBoundedColumn n l T ∧
    remCol T = expPool n l G.1.colList ∧
    remCol T = T.filter (fun z ↦ decide (z ∉ G.1.colList)) ∧ redCol T = G.1.colList ∧
    ∀ hT : IsStrictBoundedColumn n l T, ofColList hT = exp hl ⟨⟨t, ht, heven⟩, G⟩ := by
  set a := G.1.colList
  have ha_col := G.1.isStrictBoundedColumn_colList
  have ha_sym := BoundedSSYT.isKingSymplectic_iff_isSymplecticCol.mp G.2
  have hT_eq : T = expCol n l a := eq_of_pairwise_lt_of_mem_iff hT_pair (pairwise_lt_expCol n l a)
    fun z ↦ by rw [hT_mem, mem_expCol_iff ha_col]
  have hT_col := hT_eq ▸ isStrictBoundedColumn_expCol ha_col ha_sym hl ht heven
  have hrem_exp := hT_eq ▸ remCol_expCol ha_col ha_sym hl ht heven
  refine ⟨hT_eq, hT_col, hrem_exp, eq_of_pairwise_lt_of_mem_iff (pairwise_lt_remCol hT_col.2.1)
      (hT_col.2.1.filter _) fun z ↦ by
        rw [List.mem_filter, decide_eq_true_eq, hrem_exp, hT_eq, mem_expCol_iff ha_col]
        exact ⟨fun h ↦ ⟨.inr h, fun hza ↦ disjoint_expPool n l a z ⟨hza, h⟩⟩,
          fun ⟨h, hna⟩ ↦ h.elim (fun hza ↦ absurd hza hna) id⟩,
    hT_eq ▸ redCol_expCol ha_col ha_sym hl ht heven,
    fun hT ↦ (boundedSSYTColEquiv n l).injective (Subtype.ext (by simpa [exp_def] using hT_eq))⟩

/-! ### 4. Single-block inverse reduction theorems (`lem:reductionsurj` and generalizations) -/

/-- **Two-sided single-block inverse reduction theorem**: for `G : SymplecticTableau n
(YoungDiagram.vertical (t + r + p))` with column `x_1 ⋯ x_r A_1 y_1 ⋯ y_p`, where `A_1 =
(a_1, …, a_1 + t - 1)` has even length `t ≥ 2`, odd start `a_1`, and `s(x_i), s(y_j) ∉
G.1.colList`, `a_1 ≥ t + 2 * r + 1` and the block expansion equals `expCol n l G.1.colList`. -/
theorem thm_two_sided_single_block {n l t r p a₁ : ℕ} {xs ys : List ℕ}
    (hl : l ≤ 2 * n) (ht2 : 2 ≤ t) (ht_even : Even t)
    (htrp : t + r + p ≤ min l (2 * n - l)) (heven : Even (l - (t + r + p)))
    (ha1_odd : ¬ Even a₁)
    (G : SymplecticTableau n (YoungDiagram.vertical (t + r + p)))
    (hxs_len : xs.length = r) (hys_len : ys.length = p)
    (hG : G.1.colList = xs ++ List.range' a₁ t ++ ys)
    (hno_xs : ∀ x ∈ xs, Nat.paritySwap x ∉ G.1.colList)
    (hno_ys : ∀ y ∈ ys, Nat.paritySwap y ∉ G.1.colList) :
    let tilde_l₁ := min (a₁ - t - 2 * r - 1) (l - t - r - p)
    let y₀ := a₁ + t - 1
    let tilde_l₂ := l - t - r - p - tilde_l₁
    let ls := wordSegLens 1 xs tilde_l₁
    let rs := wordSegLens (y₀ + 1) ys tilde_l₂
    let T := wordExpand 1 xs tilde_l₁ ++ List.range' a₁ t ++ wordExpand (y₀ + 1) ys tilde_l₂
    t + 2 * r + 1 ≤ a₁ ∧
    Even y₀ ∧ Even tilde_l₁ ∧ Even tilde_l₂ ∧
    (∀ lᵢ ∈ ls, Even lᵢ) ∧ (∀ rᵢ ∈ rs, Even rᵢ) ∧
    T = expCol n l G.1.colList ∧
    IsStrictBoundedColumn n l T ∧
    remCol T = wordPoolTake 1 xs tilde_l₁ ++ wordPoolTake (y₀ + 1) ys tilde_l₂ ∧
    remCol T = T.filter (fun z ↦ decide (z ∉ G.1.colList)) ∧
    redCol T = G.1.colList ∧
    ∀ hT : IsStrictBoundedColumn n l T,
      ofColList hT = exp hl ⟨⟨t + r + p, htrp, heven⟩, G⟩ := by
  set a := G.1.colList
  have ha_col : IsStrictBoundedColumn n (t + r + p) a := G.1.isStrictBoundedColumn_colList
  have ha_sym := BoundedSSYT.isKingSymplectic_iff_isSymplecticCol.mp G.2
  have ha_pair : a.Pairwise (· < ·) := ha_col.2.1
  have hxs_sub : xs.Sublist a := by rw [hG, List.append_assoc]; exact List.sublist_append_left _ _
  have hA_sub : (List.range' a₁ t).Sublist a := by
    rw [hG]; exact (List.sublist_append_right _ _).trans (List.sublist_append_left _ _)
  have hys_sub : ys.Sublist a := by rw [hG]; exact List.sublist_append_right _ _
  let d : SymplecticBlockDecomp := ⟨xs, [⟨a₁, t, ys⟩]⟩
  have hd_list : d.toList = a := by
    simp [d, SymplecticBlockDecomp.toList_def, PairedBlock.toList_def, hG, List.append_assoc]
  have hd_can : d.IsCanonical := by
    rw [SymplecticBlockDecomp.isCanonical_def, hd_list]
    exact ⟨ha_pair, fun z hz ↦ (ha_col.2.2 z hz).1, hno_xs,
      by simp only [d, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
         exact ⟨ha1_odd, ht_even, ht2, hno_ys⟩, fun j hj ↦ by simp [d] at hj⟩
  have hdecomp : decomposeCol a = d := (decomposeCol_unique hd_can hd_list).symm
  have ha1_bnd : t + 2 * r + 1 ≤ a₁ := by
    have h := block_start_ge_of_isCanonical_isSymplecticCol hd_can (hd_list.symm ▸ ha_sym)
      (j := 0) (by simp [d])
    simp only [d, SymplecticBlockDecomp.prefixLen_def, List.take_zero, List.map_nil,
      List.sum_nil, Nat.add_zero, hxs_len, List.getElem_cons_zero] at h; omega
  have hy0_even : Even (a₁ + t - 1) := by rw [Nat.even_iff] at ht_even ha1_odd ⊢; omega
  have heven_sub : Even (l - t - r - p) := by simpa [Nat.sub_sub] using heven
  have htl1_even := even_min (by rw [Nat.even_iff] at ht_even ha1_odd ⊢; omega :
    Even (a₁ - t - 2 * r - 1)) heven_sub
  have htl2_even := even_sub heven_sub htl1_even
  have hy0_le_2n : a₁ + t - 1 ≤ 2 * n :=
    (ha_col.2.2 _ (hA_sub.subset (List.mem_range'.mpr ⟨t - 1, by omega, by omega⟩))).2
  have hxs_bnd : ∀ x ∈ xs, 0 < x ∧ x ≤ a₁ - 1 := fun x hx ↦ ⟨(ha_col.2.2 x (hxs_sub.subset hx)).1,
    by have := (List.pairwise_append.mp (show (xs ++ List.range' a₁ t).Pairwise (· < ·) by
        rw [hG] at ha_pair; exact ha_pair.sublist (List.sublist_append_left _ ys))).2.2
        x hx a₁ (List.mem_range'.mpr ⟨0, by omega, by simp⟩); omega⟩
  have hys_bnd : ∀ y ∈ ys, a₁ + t - 1 < y ∧ y ≤ 2 * n := fun y hy ↦
    ⟨(List.pairwise_append.mp (hG ▸ ha_pair)).2.2 (a₁ + t - 1)
      (List.mem_append_right _ (List.mem_range'.mpr ⟨t - 1, by omega, by omega⟩)) y hy,
      (ha_col.2.2 y (hys_sub.subset hy)).2⟩
  have hlen_blks : (decomposeCol a).blocks.length = 1 := by simp [hdecomp, d]
  have hblk_at : ∀ j : Fin (decomposeCol a).blocks.length,
      (decomposeCol a).blocks[j.1] = ⟨a₁, t, ys⟩ := fun j ↦ Option.some.inj (by
    rw [← List.getElem?_eq_getElem j.isLt, show j.1 = 0 by omega, hdecomp]; rfl)
  have hblockCap_eq : ∀ j : Fin (decomposeCol a).blocks.length,
      (decomposeCol a).blockCap j = a₁ - t - 2 * r - 1 := fun j ↦ by
    have hj : j.1 = 0 := by have := j.isLt; omega
    simp only [SymplecticBlockDecomp.blockCap_def, hj, SymplecticBlockDecomp.prefixLen_def,
      List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero, hdecomp, d,
      List.getElem_cons_zero, hxs_len]; omega
  set tl₁ := min (a₁ - t - 2 * r - 1) (l - t - r - p)
  set tl₂ := l - t - r - p - tl₁
  have hcap_lt : ∀ u < a₁, capAt a l u = tl₁ := fun u hu ↦ by
    refine le_antisymm (le_min ((capAt_le_blockCap a l u ⟨0, by omega⟩
        (by rw [hblk_at ⟨0, by omega⟩]; exact hu)).trans_eq (hblockCap_eq ⟨0, by omega⟩))
      (by have := capAt_le_sub a l u; rw [ha_col.1] at this; omega)) ?_
    rcases capAt_eq_sub_or_exists_blockCap a l u with heq | ⟨j', _, heq⟩ <;>
      [exact (min_le_right _ _).trans_eq (by rw [heq, ha_col.1]; omega);
       exact (min_le_left _ _).trans_eq (by rw [heq, hblockCap_eq j'])]
  have hcap_ge : ∀ u, a₁ ≤ u → capAt a l u = l - t - r - p := fun u hu ↦ by
    rw [capAt_eq_sub_of_ge_all a l u (fun j ↦ by rw [hblk_at j]; exact hu), ha_col.1]; omega
  have ha_iff_L : ∀ z, 0 < z → z ≤ a₁ - 1 → (z ∈ a ↔ z ∈ xs) := fun z _ hz2 ↦ by
    rw [hG, List.mem_append, List.mem_append]
    exact ⟨fun h ↦ h.elim (·.elim id fun hA ↦ by rw [List.mem_range'] at hA; omega)
      fun hy ↦ by have := (hys_bnd z hy).1; omega, (.inl ∘ .inl)⟩
  have ha_iff_R : ∀ z, a₁ + t - 1 < z → z ≤ 2 * n → (z ∈ a ↔ z ∈ ys) := fun z hz1 _ ↦ by
    rw [hG, List.mem_append, List.mem_append]
    exact ⟨fun h ↦ h.elim (·.elim (fun hx ↦ by have := (hxs_bnd z hx).2; omega)
      fun hA ↦ by rw [List.mem_range'] at hA; omega) id, .inr⟩
  set ps := freePoolPairs n a
  have hpsL : ps.filter (fun q ↦ decide (q.1 < a₁)) =
      ps.filter (fun q ↦ decide (0 < q.1 ∧ q.1 ≤ a₁ - 1)) := List.filter_congr fun q hq ↦ by
    have := (mem_freePool_bounds (mem_freePoolPairs_spec hq).2.2.2.2.2.1).1
    simp only [decide_eq_decide]; omega
  have hpsR : ps.filter (fun q ↦ decide (a₁ ≤ q.1)) =
      ps.filter (fun q ↦ decide (a₁ + t - 1 < q.1 ∧ q.1 ≤ 2 * n)) :=
    List.filter_congr fun q hq ↦ by
      have hqf := (mem_freePoolPairs_spec hq).2.2.2.2.2.1
      have hqb := mem_freePool_bounds hqf
      have hqna : ¬ (a₁ ≤ q.1 ∧ q.1 ≤ a₁ + t - 1) := fun h ↦ (mem_freePool_iff.mp hqf).2.2.1
        (hA_sub.subset (List.mem_range'.mpr ⟨q.1 - a₁, by omega, by omega⟩))
      simp only [decide_eq_decide]; omega
  obtain ⟨hL_len, hL_flat, hL_pair, hL_mem, hL_bnd⟩ := freePoolPairs_Ioc_spec (n := n) (l := l)
    Even.zero (by rw [Nat.even_iff] at ha1_odd ⊢; omega) (Nat.zero_le _) (by omega)
    (ha_pair.sublist hxs_sub) (fun x hx hsw ↦ hno_xs x hx (hxs_sub.subset hsw)) hxs_bnd ha_iff_L
    Even.zero htl1_even (by have := (le_min_iff.mp htrp).2; rw [hxs_len]; omega)
    fun q _ _ hq2 ↦ by rw [hcap_lt q.1 (by omega), zero_add]
  obtain ⟨_, hR_flat, hR_pair, hR_mem, hR_bnd⟩ := freePoolPairs_Ioc_spec (n := n) (l := l)
    hy0_even (even_two_mul n) hy0_le_2n le_rfl (ha_pair.sublist hys_sub)
    (fun y hy hsw ↦ hno_ys y hy (hys_sub.subset hsw)) hys_bnd ha_iff_R htl1_even htl2_even
    (by have := (le_min_iff.mp htrp).2; rw [hys_len]; dsimp only [tl₁, tl₂]
        rcases le_total (a₁ - t - 2 * r - 1) (l - t - r - p) with h | h <;>
          [rw [min_eq_left h]; rw [min_eq_right h]] <;> omega)
    fun q _ hq1 _ ↦ by rw [hcap_ge q.1 (by omega), Nat.add_sub_cancel' (min_le_right _ _)]
  have hexpPool_eq : expPool n l a =
      wordPoolTake 1 xs tl₁ ++ wordPoolTake (a₁ + t - 1 + 1) ys tl₂ := by
    rw [expPool_def, expPoolPairs_def,
      list_eq_filter_lt_append_ge Prod.fst a₁ (pairwise_fst_lt_freePoolPairs n a),
      greedyPickPairs_append, zero_add, hpsL, hpsR, hL_len, List.flatMap_append, hL_flat, hR_flat]
  have hT_pair : (wordExpand 1 xs tl₁ ++ List.range' a₁ t ++
      wordExpand (a₁ + t - 1 + 1) ys tl₂).Pairwise (· < ·) :=
    List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨hL_pair,
      pairwise_lt_range'_one_step a₁ t, fun u hu v hv ↦ by
        have := (hL_bnd u hu).2; rw [List.mem_range'] at hv; omega⟩,
      hR_pair, fun x hx y hy ↦ by
        have := (hR_bnd y hy).1; rcases List.mem_append.mp hx with hxL | hxA <;>
          [have := (hL_bnd x hxL).2; rw [List.mem_range'] at hxA] <;> omega⟩
  have hspec := expCol_spec_of_pairwise hl htrp heven G hT_pair fun z ↦ by
    rw [List.mem_append, List.mem_append, hL_mem, hR_mem, hexpPool_eq,
      show G.1.colList = xs ++ List.range' a₁ t ++ ys from hG,
      List.mem_append, List.mem_append, List.mem_append]; tauto
  rw [hexpPool_eq] at hspec
  exact ⟨ha1_bnd, hy0_even, htl1_even, htl2_even,
    even_mem_wordSegLens (by decide : ¬ Even 1) (fun x hx ↦ (hxs_bnd x hx).1) htl1_even,
    even_mem_wordSegLens (by rw [Nat.even_add_one]; exact not_not.mpr hy0_even)
      (fun y hy ↦ by have := (hys_bnd y hy).1; omega) htl2_even, hspec⟩

/-- **Left-word single-block inverse reduction theorem**: for `G : SymplecticTableau n
(YoungDiagram.vertical (t + r))` with column `x_1 ⋯ x_r A_1`, where `A_1 = (a_1, …, a_1 + t
- 1)` has even length `t ≥ 2`, odd start `a_1`, and `s(x_i) ∉ G.1.colList`, we have `a_1 ≥ t
+ 2 * r + 1` and explicit expansion `expCol n l a`. -/
theorem thm_left_word_single_block {n l t r a₁ : ℕ} {xs : List ℕ}
    (hl : l ≤ 2 * n) (ht2 : 2 ≤ t) (ht_even : Even t)
    (htr : t + r ≤ min l (2 * n - l)) (heven : Even (l - (t + r))) (ha1_odd : ¬ Even a₁)
    (G : SymplecticTableau n (YoungDiagram.vertical (t + r)))
    (hxs_len : xs.length = r) (hG : G.1.colList = xs ++ List.range' a₁ t)
    (hno : ∀ x ∈ xs, Nat.paritySwap x ∉ G.1.colList) :
    let tilde_l₁ := min (a₁ - t - 2 * r - 1) (l - t - r)
    let tilde_l_tail := l - t - r - tilde_l₁
    let ls := wordSegLens 1 xs tilde_l₁
    let T := wordExpand 1 xs tilde_l₁ ++ List.range' a₁ t ++ List.range' (a₁ + t) tilde_l_tail
    t + 2 * r + 1 ≤ a₁ ∧ Even tilde_l₁ ∧ Even tilde_l_tail ∧
    (∀ lᵢ ∈ ls, Even lᵢ) ∧
    T = expCol n l G.1.colList ∧
    IsStrictBoundedColumn n l T ∧
    remCol T = wordPoolTake 1 xs tilde_l₁ ++ List.range' (a₁ + t) tilde_l_tail ∧
    remCol T = T.filter (fun z ↦ decide (z ∉ G.1.colList)) ∧
    redCol T = G.1.colList ∧
    ∀ hT : IsStrictBoundedColumn n l T,
      ofColList hT = exp hl ⟨⟨t + r, htr, heven⟩, G⟩ := by
  have hres := thm_two_sided_single_block (p := 0) (ys := []) hl ht2 ht_even
    (by simpa using htr) (by simpa using heven) ha1_odd G hxs_len rfl
    (by simpa using hG) hno (by simp)
  dsimp only at hres; simp only [Nat.sub_zero, wordExpand_nil, wordPoolTake_nil,
    show a₁ + t - 1 + 1 = a₁ + t by omega] at hres
  rcases hres with ⟨h1, _, h2, h3, h4, _, h5, h6, h7, h8, h9, h10⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, fun hT ↦ by simpa using h10 hT⟩

/-- **Empty-block (`t = 0`) corollary**: when `A₁` is empty (`t = 0`) so `G.1.colList = xs` with
`s(x_i) ∉ G.1.colList`, `expCol n l G.1.colList` reduces to `wordExpand 1 xs (l - r)`. -/
theorem cor_left_word_empty_block {n l r : ℕ} {xs : List ℕ}
    (hl : l ≤ 2 * n) (hr : r ≤ min l (2 * n - l)) (heven : Even (l - r))
    (G : SymplecticTableau n (YoungDiagram.vertical r))
    (hxs_len : xs.length = r) (hG : G.1.colList = xs)
    (hno : ∀ x ∈ xs, Nat.paritySwap x ∉ G.1.colList) :
    let tilde_l₁ := l - r
    let ls := wordSegLens 1 xs tilde_l₁
    let T := wordExpand 1 xs tilde_l₁
    Even tilde_l₁ ∧ (∀ lᵢ ∈ ls, Even lᵢ) ∧
    T = expCol n l G.1.colList ∧
    IsStrictBoundedColumn n l T ∧
    remCol T = wordPoolTake 1 xs tilde_l₁ ∧
    remCol T = T.filter (fun z ↦ decide (z ∉ G.1.colList)) ∧
    redCol T = G.1.colList ∧
    ∀ hT : IsStrictBoundedColumn n l T,
      ofColList hT = exp hl ⟨⟨r, hr, heven⟩, G⟩ := by
  set a := G.1.colList
  have ha_col : IsStrictBoundedColumn n r a := G.1.isStrictBoundedColumn_colList
  have ha_pair : a.Pairwise (· < ·) := ha_col.2.1
  have ha_no : NoOddEvenPair a := fun x hx hsw ↦ hno x (by rw [← hG]; exact hx) hsw
  have hblks_nil : (decomposeCol a).blocks.length = 0 := by
    have hd_can : SymplecticBlockDecomp.IsCanonical ⟨a, []⟩ := by
      rw [SymplecticBlockDecomp.isCanonical_def, SymplecticBlockDecomp.toList_def,
        List.map_nil, List.flatten_nil, List.append_nil]
      exact ⟨ha_pair, fun z hz ↦ (ha_col.2.2 z hz).1, ha_no, by simp, by simp⟩
    rw [(decomposeCol_unique hd_can (by simp [SymplecticBlockDecomp.toList_def])).symm]; rfl
  have hxs_bnd : ∀ z ∈ xs, 0 < z ∧ z ≤ 2 * n := fun z hz ↦ ha_col.2.2 z (hG ▸ hz)
  obtain ⟨_, hflat, hT_pair, hT_mem, _⟩ := freePoolPairs_Ioc_spec (n := n) (a := a) (l := l)
    Even.zero (even_two_mul n) (Nat.zero_le _) le_rfl (hG ▸ ha_pair) (hG ▸ ha_no) hxs_bnd
    (fun z _ _ ↦ by rw [hG]) Even.zero heven
    (by have := (le_min_iff.mp hr).2; rw [hxs_len]; omega) fun q _ _ _ ↦ by
      rw [capAt_eq_sub_of_ge_all a l q.1 (fun j ↦ False.elim (by have := j.isLt; omega)),
        ha_col.1, zero_add]
  have hexpPool_eq : expPool n l a = wordPoolTake 1 xs (l - r) := by
    rw [List.filter_eq_self.mpr fun q hq ↦ by
      have hb := mem_freePool_bounds (mem_freePoolPairs_spec hq).2.2.2.2.2.1
      simp only [decide_eq_true_eq]; exact ⟨hb.1, hb.2⟩] at hflat
    rwa [expPool_def, expPoolPairs_def]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := expCol_spec_of_pairwise hl hr heven G hT_pair
    fun z ↦ by rw [hT_mem, hexpPool_eq, show G.1.colList = xs from hG]
  exact ⟨heven, even_mem_wordSegLens (by decide : ¬ Even 1)
      (fun x hx ↦ (ha_col.2.2 x (hG ▸ hx)).1) heven, h1, h2, h3.trans hexpPool_eq, h4, h5, h6⟩

/-- **Two-sided empty-block (`t = 0`) corollary**: when `A₁` is empty (`t = 0`) so
`G.1.colList = xs ++ ys` with `s(x_i), s(y_j) ∉ G.1.colList`, `expCol n l G.1.colList` reduces to
`wordExpand 1 (xs ++ ys) (l - (r + p))`. -/
theorem cor_two_sided_empty_block {n l r p : ℕ} {xs ys : List ℕ}
    (hl : l ≤ 2 * n) (hrp : r + p ≤ min l (2 * n - l)) (heven : Even (l - (r + p)))
    (G : SymplecticTableau n (YoungDiagram.vertical (r + p)))
    (hxs_len : xs.length = r) (hys_len : ys.length = p)
    (hG : G.1.colList = xs ++ ys)
    (hno_xs : ∀ x ∈ xs, Nat.paritySwap x ∉ G.1.colList)
    (hno_ys : ∀ y ∈ ys, Nat.paritySwap y ∉ G.1.colList) :
    let tilde_l₁ := l - (r + p)
    let ls := wordSegLens 1 (xs ++ ys) tilde_l₁
    let T := wordExpand 1 (xs ++ ys) tilde_l₁
    Even tilde_l₁ ∧ (∀ lᵢ ∈ ls, Even lᵢ) ∧
    T = expCol n l G.1.colList ∧
    IsStrictBoundedColumn n l T ∧
    remCol T = wordPoolTake 1 (xs ++ ys) tilde_l₁ ∧
    remCol T = T.filter (fun z ↦ decide (z ∉ G.1.colList)) ∧
    redCol T = G.1.colList ∧
    ∀ hT : IsStrictBoundedColumn n l T,
      ofColList hT = exp hl ⟨⟨r + p, hrp, heven⟩, G⟩ :=
  cor_left_word_empty_block hl hrp heven G
    (by rw [List.length_append, hxs_len, hys_len]) hG
    (fun z hz ↦ (List.mem_append.mp hz).elim (hno_xs z) (hno_ys z))

/-- **Single consecutive block inverse reduction**: for `G : SymplecticTableau n
(YoungDiagram.vertical t)` consisting of `t ≥ 2` consecutive integers starting at odd `a₁`,
`t + 1 ≤ a₁` and `expCol n l G.1.colList` has the explicit 3-block form. -/
theorem lem_reductionsurj {n l t a₁ : ℕ} (hl : l ≤ 2 * n) (ht2 : 2 ≤ t) (ht_even : Even t)
    (ht : t ≤ min l (2 * n - l)) (heven : Even (l - t)) (ha1_odd : ¬ Even a₁)
    (G : SymplecticTableau n (YoungDiagram.vertical t))
    (hG : G.1.colList = List.range' a₁ t) :
    let l₁ := min (a₁ - t - 1) (l - t)
    let l_tail := l - t - l₁
    let T := List.range' 1 l₁ ++ List.range' a₁ t ++ List.range' (a₁ + t) l_tail
    t + 1 ≤ a₁ ∧ Even l₁ ∧ Even l_tail ∧
    T = expCol n l G.1.colList ∧
    IsStrictBoundedColumn n l T ∧
    remCol T = List.range' 1 l₁ ++ List.range' (a₁ + t) l_tail ∧
    redCol T = G.1.colList ∧
    ∀ hT : IsStrictBoundedColumn n l T,
      ofColList hT = exp hl ⟨⟨t, ht, heven⟩, G⟩ := by
  have hres := thm_left_word_single_block (r := 0) (xs := []) hl ht2 ht_even
    (by simpa using ht) (by simpa using heven) ha1_odd G rfl (by simpa using hG) (by simp)
  dsimp only at hres; simp only [Nat.mul_zero, Nat.sub_zero, Nat.add_zero, wordExpand_nil,
    wordPoolTake_nil] at hres
  rcases hres with ⟨h1, h2, h3, _, h4, h5, h6, _, h7, h8⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, fun hT ↦ by simpa using h8 hT⟩

/-- **Left-word single-block inverse reduction** (`p₀, t₁` parameterization): for
`G : SymplecticTableau n (YoungDiagram.vertical (t₁ + p₀))` with column `x_1 ⋯ x_{p_0} A_1`,
where `A_1 = (a_1, …, a_1 + t_1 - 1)` has even length `t_1 ≥ 2`, odd start `a_1`, and
`s(x_i) ∉ G.1.colList`, we have `a_1 ≥ t_1 + 2 * p_0 + 1` and explicit expansion
`expCol n l G.1.colList`. -/
theorem thm_xA {n l t₁ p₀ a₁ : ℕ} {xs : List ℕ}
    (hl : l ≤ 2 * n) (ht2 : 2 ≤ t₁) (ht_even : Even t₁)
    (htp : t₁ + p₀ ≤ min l (2 * n - l)) (heven : Even (l - (t₁ + p₀))) (ha1_odd : ¬ Even a₁)
    (G : SymplecticTableau n (YoungDiagram.vertical (t₁ + p₀)))
    (hxs_len : xs.length = p₀) (hG : G.1.colList = xs ++ List.range' a₁ t₁)
    (hno : ∀ x ∈ xs, Nat.paritySwap x ∉ G.1.colList) :
    let tilde_l₁ := min (a₁ - t₁ - 2 * p₀ - 1) (l - t₁ - p₀)
    let tilde_l_tail := l - t₁ - p₀ - tilde_l₁
    let ls := wordSegLens 1 xs tilde_l₁
    let T := wordExpand 1 xs tilde_l₁ ++ List.range' a₁ t₁ ++ List.range' (a₁ + t₁) tilde_l_tail
    t₁ + 2 * p₀ + 1 ≤ a₁ ∧ Even tilde_l₁ ∧ Even tilde_l_tail ∧
    (∀ lᵢ ∈ ls, Even lᵢ) ∧
    T = expCol n l G.1.colList ∧
    IsStrictBoundedColumn n l T ∧
    remCol T = wordPoolTake 1 xs tilde_l₁ ++ List.range' (a₁ + t₁) tilde_l_tail ∧
    remCol T = T.filter (fun z ↦ decide (z ∉ G.1.colList)) ∧
    redCol T = G.1.colList ∧
    ∀ hT : IsStrictBoundedColumn n l T,
      ofColList hT = exp hl ⟨⟨t₁ + p₀, htp, heven⟩, G⟩ :=
  thm_left_word_single_block hl ht2 ht_even htp heven ha1_odd G hxs_len hG hno

/-- **Two-sided single-block inverse reduction** (`p₀, t₁, p₁` parameterization): for
`G : SymplecticTableau n (YoungDiagram.vertical (t₁ + p₀ + p₁))` with column
`x_1 ⋯ x_{p_0} A_1 y_1 ⋯ y_{p_1}`, where `A_1 = (a_1, …, a_1 + t_1 - 1)` has even length
`t_1 ≥ 2`, odd start `a_1`, and `s(x_i), s(y_j) ∉ G.1.colList`, we have `a_1 ≥ t_1 + 2 * p_0 + 1`
and explicit expansion `expCol n l G.1.colList`. -/
theorem thm_xAy {n l t₁ p₀ p₁ a₁ : ℕ} {xs ys : List ℕ}
    (hl : l ≤ 2 * n) (ht2 : 2 ≤ t₁) (ht_even : Even t₁)
    (htp : t₁ + p₀ + p₁ ≤ min l (2 * n - l)) (heven : Even (l - (t₁ + p₀ + p₁)))
    (ha1_odd : ¬ Even a₁)
    (G : SymplecticTableau n (YoungDiagram.vertical (t₁ + p₀ + p₁)))
    (hxs_len : xs.length = p₀) (hys_len : ys.length = p₁)
    (hG : G.1.colList = xs ++ List.range' a₁ t₁ ++ ys)
    (hno_xs : ∀ x ∈ xs, Nat.paritySwap x ∉ G.1.colList)
    (hno_ys : ∀ y ∈ ys, Nat.paritySwap y ∉ G.1.colList) :
    let tilde_l₁ := min (a₁ - t₁ - 2 * p₀ - 1) (l - t₁ - p₀ - p₁)
    let y₀ := a₁ + t₁ - 1
    let tilde_l₂ := l - t₁ - p₀ - p₁ - tilde_l₁
    let ls := wordSegLens 1 xs tilde_l₁
    let rs := wordSegLens (y₀ + 1) ys tilde_l₂
    let T := wordExpand 1 xs tilde_l₁ ++ List.range' a₁ t₁ ++ wordExpand (y₀ + 1) ys tilde_l₂
    t₁ + 2 * p₀ + 1 ≤ a₁ ∧
    Even y₀ ∧ Even tilde_l₁ ∧ Even tilde_l₂ ∧
    (∀ lᵢ ∈ ls, Even lᵢ) ∧ (∀ rᵢ ∈ rs, Even rᵢ) ∧
    T = expCol n l G.1.colList ∧
    IsStrictBoundedColumn n l T ∧
    remCol T = wordPoolTake 1 xs tilde_l₁ ++ wordPoolTake (y₀ + 1) ys tilde_l₂ ∧
    remCol T = T.filter (fun z ↦ decide (z ∉ G.1.colList)) ∧
    redCol T = G.1.colList ∧
    ∀ hT : IsStrictBoundedColumn n l T,
      ofColList hT = exp hl ⟨⟨t₁ + p₀ + p₁, htp, heven⟩, G⟩ :=
  thm_two_sided_single_block hl ht2 ht_even htp heven ha1_odd G hxs_len hys_len hG hno_xs hno_ys

/-! ### 5. Concrete single-block examples (`ex:discussion` and Section 3.2) -/

private theorem ex_col_check {n l t : ℕ} {a T : List ℕ}
    (h : IsStrictBoundedColumn n l T ∧ IsStrictBoundedColumn n t a ∧ IsSymplecticCol a ∧
      l ≤ 2 * n ∧ t ≤ min l (2 * n - l) ∧ Even (l - t))
    (hred : redCol T = a) : redCol T = a ∧ T = expCol n l a :=
  ⟨hred, eq_expCol_of_redCol_eq h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2 hred⟩

/-- **Example `ex:discussion` (1)**: `n = 7, l = 11, a = [4, 9, 10]`. -/
theorem ex_discussion_1 :
    let a := [4, 9, 10]; let T := [1, 2, 4, 5, 6, 9, 10, 11, 12, 13, 14]
    redCol T = a ∧ T = expCol 7 11 a :=
  ex_col_check (n := 7) (l := 11) (t := 3) (by decide)
    (by simp [redCol_def, remCol_def, remColRev_cons_cons, Nat.even_iff])

/-- **Example `ex:discussion` (2)**: `n = 7, l = 11, a = [8, 9, 10]`. -/
theorem ex_discussion_2 :
    let a := [8, 9, 10]; let T := [1, 2, 3, 4, 8, 9, 10, 11, 12, 13, 14]
    redCol T = a ∧ T = expCol 7 11 a :=
  ex_col_check (n := 7) (l := 11) (t := 3) (by decide)
    (by simp [redCol_def, remCol_def, remColRev_cons_cons, Nat.even_iff])

/-- **Example `ex:discussion` (3)**: `n = 7, l = 10, a = [1, 7, 11, 12]`. -/
theorem ex_discussion_3 :
    let a := [1, 7, 11, 12]; let T := [1, 3, 4, 5, 6, 7, 11, 12, 13, 14]
    redCol T = a ∧ T = expCol 7 10 a :=
  ex_col_check (n := 7) (l := 10) (t := 4) (by decide)
    (by simp [redCol_def, remCol_def, remColRev_cons_cons, Nat.even_iff])

/-- **Concrete single-block expansion** (`n = 9, l = 10, t₁ = 4, p₀ = 2, t = 6`):
`a = [1, 7, 11, 12, 13, 14]` expands to `T = [1, 3, 4, 7, 11, 12, 13, 14, 15, 16]` with
`tilde_l₁ = 2`, segment widths `[0, 2, 0]`, and tail width `2`. -/
theorem ex_discussion_4 :
    let a := [1, 7, 11, 12, 13, 14]
    let T := [1, 3, 4, 7, 11, 12, 13, 14, 15, 16]
    redCol T = a ∧ T = expCol 9 10 a ∧
      wordSegLens 1 [1, 7] 2 = [0, 2, 0] ∧
      wordExpand 1 [1, 7] 2 ++ List.range' 11 4 ++ List.range' 15 2 = T :=
  let h := ex_col_check (n := 9) (l := 10) (t := 6) (by decide)
    (by simp [redCol_def, remCol_def, remColRev_cons_cons, Nat.even_iff])
  ⟨h.1, h.2, by decide, by decide⟩

/-- **Concrete two-sided single-block expansion**: `n = 9, l = 11, a = [8, 9, 10, 11, 16]`. -/
theorem ex_1057_1 :
    let a := [8, 9, 10, 11, 16]; let T := [1, 2, 3, 4, 8, 9, 10, 11, 13, 14, 16]
    redCol T = a ∧ T = expCol 9 11 a :=
  ex_col_check (n := 9) (l := 11) (t := 5) (by decide)
    (by simp [redCol_def, remCol_def, remColRev_cons_cons, Nat.even_iff])

end Papers.arxiv_2606_24840
