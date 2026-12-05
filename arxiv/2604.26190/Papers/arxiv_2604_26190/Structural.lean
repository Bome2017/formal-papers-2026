module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Konstantinovsky, Gur Yaari,
   "Flashback: A Reversible Bilateral Run-Peeling Decomposition of Strings", arXiv:2604.26190,
   https://arxiv.org/abs/2604.26190. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_26190.RunPairing
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.List.Palindrome
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Int.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic

/-!
# Flashback: Optimality, Peeling Kernel, Palindromes, and Edit Locality

This module formalizes Sections 6.2--6.4 of Thomas Konstantinovsky and Gur Yaari,
*Flashback: A Reversible Bilateral Run-Peeling Decomposition of Strings* (`arXiv:2604.26190`).

## Main definitions

- `AdmissiblePeel`: admissible bilateral run-peeling decompositions (Definition 6.3,
  `def:admissible`).
- `alphabetCard`: number of distinct symbols `|alphabet(w)|` appearing in a string.

## Main results

- `admissiblePeel_length_ge`, `admissiblePeel_peel`, `peel_attains_min_admissible`:
  **Theorem 6.4 (Greedy optimality, `thm:optimality`)** — every admissible decomposition of `s`
  uses at least `⌈r/2⌉` content tokens, and Flashback attains this minimum.
- `admissiblePeel_unique_of_even`: **Corollary 6.5 (Even-run uniqueness, `cor:optimality_even`)**
  — when `r` is even, Flashback is the unique token-minimal admissible decomposition (plus
  `admissiblePeel_nonunique_odd_witness` demonstrating sharpness at odd `r`).
- `peelingKernel_eq_odd`, `peelingKernel_eq_even`, `alphabetCard_peelingKernel_le_two`,
  `alphabetCard_peelingKernel_eq_one_iff`, `alphabetCard_peelingKernel_eq_two_iff`:
  **Corollary 6.7 (Kernel structure, `thm:kernel_alphabet`)** — exact kernel formula and
  `|alphabet(𝒦(s))| ≤ 2`.
- `palindrome_iff_rle_symmetric`, `palindrome_iff_flashback`: **Palindromes** (`main.tex:853-860`)
  using Mathlib's `List.Palindrome`.
- `run_length_locality`, `run_length_locality_finset`, `single_run_locality`:
  **Proposition 6.8 (Run-length locality, `prop:run_length_locality`, `cor:single_run_locality`)**,
  plus character-level edit stability `numRuns_insert_diff_le_two`,
  `length_decompose_insert_diff_le_one`, `numRuns_subst_diff_le_two`, and
  `length_decompose_subst_diff_le_one` (`main.tex:904-909`).
-/

public section

namespace Papers.arxiv_2604_26190

/-! ### Section 6.2: Optimality of Maximal Peeling (`def:admissible`, `thm:optimality`) -/

/-- **Definition 6.3 (Admissible bilateral run-peeling, `def:admissible`)**:
inductive characterization of admissible bilateral run-peeling token sequences of a non-empty
string `w`. -/
inductive AdmissiblePeel {α : Type*} [DecidableEq α] : List α → List (BilateralToken α) → Prop
  /-- Termination: if the active span has `1` or `2` runs, emit one terminal token and stop. -/
  | terminate (w : List α) (hw : w ≠ []) (hr : numRuns w ≤ 2) :
      AdmissiblePeel w [⟨w, 0⟩]
  /-- Peeling step: if the active span has `≥ 3` runs, choose `1 ≤ x ≤ L` and `1 ≤ y ≤ R`,
  emit `(front_x ++ back_y, x)`, and recurse on the remaining middle. -/
  | step (w : List α) (hr : 3 ≤ numRuns w) (x y : ℕ)
      (hx1 : 1 ≤ x) (hx2 : x ≤ leadingRunLen w)
      (hy1 : 1 ≤ y) (hy2 : y ≤ trailingRunLen w)
      {rest : List (BilateralToken α)}
      (hrest : AdmissiblePeel ((w.drop x).take (w.length - x - y)) rest) :
      AdmissiblePeel w (⟨w.take x ++ w.drop (w.length - y), x⟩ :: rest)

section Optimality

variable {α : Type*} [DecidableEq α]

/-- Helper: trimming `x` (`1 ≤ x ≤ r₁.len`) from the left and `y` (`1 ≤ y ≤ r₂.len`) from the
right of a valid RLE `r₁ :: mid ++ [r₂]` (`mid ≠ []`) yields a valid RLE whose length is
`mid.length` plus `1` if `x < r₁.len` plus `1` if `y < r₂.len`. -/
private theorem trim_rle_of_three_or_more {r₁ r₂ : Run α} {mid : List (Run α)}
    (hmid : mid ≠ []) (hvalid : IsValidRle (r₁ :: mid ++ [r₂]))
    {x y : ℕ} (hx2 : x ≤ r₁.len) (hy2 : y ≤ r₂.len) :
    let w := expandRle (r₁ :: mid ++ [r₂])
    let midW := (w.drop x).take (w.length - x - y)
    midW ≠ [] ∧
    numRuns midW =
      mid.length + (if x < r₁.len then 1 else 0) + (if y < r₂.len then 1 else 0) := by
  have h1 : 1 ≤ r₁.len := hvalid.1 r₁ (by simp)
  have h2 : 1 ≤ r₂.len := hvalid.1 r₂ (by simp)
  have hmid_valid : IsValidRle mid := by
    have h1' : IsValidRle (r₁ :: mid) :=
      isValidRle_of_append_left (R₁ := r₁ :: mid) (R₂ := [r₂])
        (by simpa [List.cons_append] using hvalid)
    exact ⟨fun z hz => h1'.1 z (List.mem_cons_of_mem _ hz), h1'.2.tail⟩
  have hmid_len_pos : 0 < (expandRle mid).length := by
    have hle := length_le_length_expandRle hmid_valid
    have hmpos : 0 < mid.length := List.length_pos_of_ne_nil hmid
    omega
  set w := expandRle (r₁ :: mid ++ [r₂]) with hw_def
  have hexp : w = List.replicate r₁.len r₁.symbol ++ expandRle mid ++
      List.replicate r₂.len r₂.symbol := by
    simp [hw_def, List.append_assoc]
  have hwlen : w.length = r₁.len + (expandRle mid).length + r₂.len := by
    rw [hexp]; simp [Nat.add_assoc]
  have hmidW : (w.drop x).take (w.length - x - y) =
      List.replicate (r₁.len - x) r₁.symbol ++ expandRle mid ++
        List.replicate (r₂.len - y) r₂.symbol := by
    rw [hwlen, hexp]
    have hdrop' : (List.replicate r₁.len r₁.symbol ++ expandRle mid ++
        List.replicate r₂.len r₂.symbol).drop x =
        List.replicate (r₁.len - x) r₁.symbol ++ expandRle mid ++
          List.replicate r₂.len r₂.symbol := by
      rw [List.append_assoc, List.drop_append_of_le_length (by simp; omega),
        List.drop_replicate, List.append_assoc]
    rw [hdrop']
    have htake_len : r₁.len + (expandRle mid).length + r₂.len - x - y =
        (List.replicate (r₁.len - x) r₁.symbol ++ expandRle mid).length + (r₂.len - y) := by
      simp only [List.length_append, List.length_replicate]; omega
    rw [htake_len, List.take_append, List.take_of_length_le (by omega),
      Nat.add_sub_cancel_left, List.take_replicate, Nat.min_eq_left (by omega)]
  set L : List (Run α) := if x < r₁.len then [⟨r₁.symbol, r₁.len - x⟩] else []
  set R : List (Run α) := if y < r₂.len then [⟨r₂.symbol, r₂.len - y⟩] else []
  have hL_exp : expandRle L = List.replicate (r₁.len - x) r₁.symbol := by
    dsimp only [L]
    split_ifs with hlt
    · simp
    · have : r₁.len - x = 0 := by omega
      simp [this]
  have hR_exp : expandRle R = List.replicate (r₂.len - y) r₂.symbol := by
    dsimp only [R]
    split_ifs with hlt
    · simp
    · have : r₂.len - y = 0 := by omega
      simp [this]
  have hLR_exp : expandRle (L ++ mid ++ R) = (w.drop x).take (w.length - x - y) := by
    rw [expandRle_append, expandRle_append, hL_exp, hR_exp, hmidW]
  have hL_valid : IsValidRle L := by
    dsimp only [L]
    split_ifs with hlt
    · exact ⟨by intro z hz; simp only [List.mem_singleton] at hz; subst hz; dsimp; omega,
        List.IsChain.singleton _⟩
    · exact ⟨by simp, List.IsChain.nil⟩
  have hR_valid : IsValidRle R := by
    dsimp only [R]
    split_ifs with hlt
    · exact ⟨by intro z hz; simp only [List.mem_singleton] at hz; subst hz; dsimp; omega,
        List.IsChain.singleton _⟩
    · exact ⟨by simp, List.IsChain.nil⟩
  have hchain_all := hvalid.2
  have hLM_valid : IsValidRle (L ++ mid) := by
    apply isValidRle_append hL_valid hmid_valid
    intro a ha b hb
    dsimp only [L] at ha
    split_ifs at ha with hlt
    · simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at ha
      subst ha
      cases hmid_eq : mid with
      | nil => contradiction
      | cons m₁ ms =>
        rw [hmid_eq] at hb
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
        subst hb
        rw [hmid_eq, List.cons_append] at hchain_all
        exact (List.isChain_cons_cons.mp hchain_all).1
    · simp at ha
  have hLMR_valid : IsValidRle (L ++ mid ++ R) := by
    apply isValidRle_append hLM_valid hR_valid
    intro a ha b hb
    dsimp only [R] at hb
    split_ifs at hb with hlt
    · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
      subst hb
      have hlast_eq : (L ++ mid).getLast? = mid.getLast? := List.getLast?_append_of_ne_nil L hmid
      rw [hlast_eq] at ha
      have hch_split : List.IsChain (fun r₁ r₂ : Run α => r₁.symbol ≠ r₂.symbol)
          ((r₁ :: mid) ++ [r₂]) := hchain_all
      have hchain_mr := (List.isChain_append.mp hch_split).2.2
      exact hchain_mr a (by rw [List.getLast?_cons_of_ne_nil hmid]; exact ha) r₂ (by simp)
    · simp at hb
  have hrle_eq : rle ((w.drop x).take (w.length - x - y)) = L ++ mid ++ R := by
    rw [← hLR_exp, rle_expandRle hLMR_valid]
  have hne : (w.drop x).take (w.length - x - y) ≠ [] := by
    intro h
    have hl := congrArg List.length h
    rw [hmidW] at hl
    simp only [List.length_append, List.length_replicate, List.length_nil] at hl
    omega
  refine ⟨hne, ?_⟩
  simp only [numRuns_eq_length_rle]
  rw [hrle_eq]
  have hLlen : L.length = if x < r₁.len then 1 else 0 := by
    dsimp only [L]; split_ifs <;> rfl
  have hRlen : R.length = if y < r₂.len then 1 else 0 := by
    dsimp only [R]; split_ifs <;> rfl
  simp only [List.length_append, hLlen, hRlen]
  omega

/-- Each admissible peeling step on a span with `r ≥ 3` runs reduces the run count by at most `2`,
and reduces it by exactly `2` if and only if both boundary runs are peeled in full
(`x = leadingRunLen w ∧ y = trailingRunLen w`). -/
theorem admissible_step_numRuns {w : List α} (hr : 3 ≤ numRuns w)
    {x y : ℕ} (hx2 : x ≤ leadingRunLen w) (hy2 : y ≤ trailingRunLen w) :
    let midW := (w.drop x).take (w.length - x - y)
    midW ≠ [] ∧
    numRuns w - 2 ≤ numRuns midW ∧
    (numRuns midW = numRuns w - 2 ↔ x = leadingRunLen w ∧ y = trailingRunLen w) := by
  have hvalid := isValidRle_rle w
  have hexp := expandRle_rle w
  match hR : rle w with
  | [] => simp only [numRuns_eq_length_rle] at hr; rw [hR] at hr; simp at hr
  | [_] => simp only [numRuns_eq_length_rle] at hr; rw [hR] at hr; simp at hr
  | [_, _] => simp only [numRuns_eq_length_rle] at hr; rw [hR] at hr; simp at hr
  | r₁ :: r₂ :: r₃ :: rest =>
    have hdecomp : r₁ :: r₂ :: r₃ :: rest =
        r₁ :: (r₂ :: r₃ :: rest).dropLast ++
          [(r₂ :: r₃ :: rest).getLast (List.cons_ne_nil _ _)] := by
      have h := List.dropLast_append_getLast (l := r₂ :: r₃ :: rest) (List.cons_ne_nil _ _)
      simp only [List.cons_append]
      exact congrArg (r₁ :: ·) h.symm
    set mid := (r₂ :: r₃ :: rest).dropLast with hmid_def
    set last := (r₂ :: r₃ :: rest).getLast (List.cons_ne_nil _ _) with hlast_def
    have hmid_ne : mid ≠ [] := by
      intro h; have := congrArg List.length h; simp [hmid_def] at this
    have hmid_len : mid.length = numRuns w - 2 := by
      simp only [numRuns_eq_length_rle]; rw [hR, hmid_def]; simp
    have hw_eq : w = expandRle (r₁ :: mid ++ [last]) := by
      rw [← hexp, hR, hdecomp]
    have hvalid' : IsValidRle (r₁ :: mid ++ [last]) := by
      rw [← hdecomp, ← hR]; exact hvalid
    have hL : leadingRunLen w = r₁.len := by
      rw [hw_eq]
      exact leadingRunLen_expandRle_cons (by simpa [List.cons_append] using hvalid')
    have hRlen : trailingRunLen w = last.len := by
      rw [hw_eq]
      exact trailingRunLen_expandRle_concat (pre := r₁ :: mid) (r := last)
        (by simpa [List.cons_append] using hvalid')
    have htrim := trim_rle_of_three_or_more hmid_ne hvalid' (hL ▸ hx2) (hRlen ▸ hy2)
    rw [← hw_eq] at htrim
    rcases htrim with ⟨hne, hcnt⟩
    refine ⟨hne, by omega, ?_⟩
    rw [hcnt, hmid_len, hL, hRlen]
    have hx2' : x ≤ r₁.len := hL ▸ hx2
    have hy2' : y ≤ last.len := hRlen ▸ hy2
    split_ifs <;> omega

/-- **Theorem 6.4 (Greedy optimality — lower bound, `thm:optimality`)**:
every admissible bilateral run-peeling decomposition of `s` uses at least `⌈r/2⌉` content
tokens. -/
theorem admissiblePeel_length_ge {s : List α} {T : List (BilateralToken α)}
    (h : AdmissiblePeel s T) :
    (numRuns s + 1) / 2 ≤ T.length := by
  induction h with
  | terminate w hw hr =>
    have hpos := numRuns_pos hw
    simp only [List.length_singleton]
    omega
  | step w hr x y _ hx2 _ hy2 _ ih =>
    have hstep := admissible_step_numRuns hr hx2 hy2
    simp only [List.length_cons]
    omega

/-- Flashback's `peel s` is itself an admissible bilateral run-peeling decomposition
(for every non-empty `s`). -/
theorem admissiblePeel_peel {s : List α} (hs : s ≠ []) : AdmissiblePeel s (peel s) := by
  induction hlen : s.length using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    by_cases hr : numRuns s ≤ 2
    · have hlen_peel : (peel s).length = 1 := by
        rw [length_peel_eq_ceil_half_numRuns]
        have hpos := numRuns_pos hs
        omega
      have hnest := nest_peel s
      cases hps : peel s with
      | nil => rw [hps] at hlen_peel; simp at hlen_peel
      | cons τ rest =>
        cases rest with
        | cons _ _ => rw [hps] at hlen_peel; simp at hlen_peel
        | nil =>
          rw [hps, nest_singleton] at hnest
          have hterm : τ.split = 0 := by
            have := (isTerminal_iff_last_peel s (i := 0) (by rw [hps]; simp)).mpr
              (by rw [hps]; simp)
            simpa [hps, BilateralToken.isTerminal_iff_split_eq_zero] using this
          have hτ : τ = ⟨s, 0⟩ := BilateralToken.ext hnest hterm
          subst hτ
          exact AdmissiblePeel.terminate s hs hr
    · have hr3 : 3 ≤ numRuns s := by omega
      have hvalid := isValidRle_rle s
      have hexp := expandRle_rle s
      have hLlt : leadingRunLen s + trailingRunLen s < s.length := by
        match hR : rle s with
        | [] => simp only [numRuns_eq_length_rle] at hr3; rw [hR] at hr3; simp at hr3
        | [_] => simp only [numRuns_eq_length_rle] at hr3; rw [hR] at hr3; simp at hr3
        | [_, _] => simp only [numRuns_eq_length_rle] at hr3; rw [hR] at hr3; simp at hr3
        | r₁ :: r₂ :: r₃ :: rest =>
          have hdecomp : r₁ :: r₂ :: r₃ :: rest =
              r₁ :: (r₂ :: r₃ :: rest).dropLast ++
                [(r₂ :: r₃ :: rest).getLast (List.cons_ne_nil _ _)] := by
            have h := List.dropLast_append_getLast (l := r₂ :: r₃ :: rest) (List.cons_ne_nil _ _)
            simp only [List.cons_append]
            exact congrArg (r₁ :: ·) h.symm
          set mid := (r₂ :: r₃ :: rest).dropLast
          set last := (r₂ :: r₃ :: rest).getLast (List.cons_ne_nil _ _)
          have hvalid' : IsValidRle (r₁ :: mid ++ [last]) := by rw [← hdecomp, ← hR]; exact hvalid
          have hs_eq : s = expandRle (r₁ :: mid ++ [last]) := by rw [← hexp, hR, hdecomp]
          have hL : leadingRunLen (expandRle (r₁ :: mid ++ [last])) = r₁.len :=
            leadingRunLen_expandRle_cons (by simpa [List.cons_append] using hvalid')
          have hRt : trailingRunLen (expandRle (r₁ :: mid ++ [last])) = last.len :=
            trailingRunLen_expandRle_concat (pre := r₁ :: mid) (r := last)
              (by simpa [List.cons_append] using hvalid')
          have hmid_valid : IsValidRle mid := by
            have h1' := isValidRle_of_append_left (R₁ := r₁ :: mid) (R₂ := [last])
              (by simpa [List.cons_append] using hvalid')
            exact ⟨fun z hz => h1'.1 z (List.mem_cons_of_mem _ hz), h1'.2.tail⟩
          have hmid_pos : 0 < (expandRle mid).length := by
            have hle := length_le_length_expandRle hmid_valid
            have hmpos : 0 < mid.length := by simp [mid]
            omega
          rw [hs_eq, hL, hRt]
          simp only [expandRle_cons, expandRle_append, expandRle_nil, List.length_append,
            List.length_replicate, List.append_nil]
          omega
      rw [peel_of_three_or_more_runs hLlt]
      have hposL := leadingRunLen_pos hs
      have hposR := trailingRunLen_pos hs
      have hstep := admissible_step_numRuns hr3 (Nat.le_refl _) (Nat.le_refl _)
      have hmid_lt :
          ((s.drop (leadingRunLen s)).take
            (s.length - leadingRunLen s - trailingRunLen s)).length < n := by
        simp only [List.length_take, List.length_drop]
        omega
      exact AdmissiblePeel.step s hr3 (leadingRunLen s) (trailingRunLen s)
        hposL (Nat.le_refl _) hposR (Nat.le_refl _) (ih _ hmid_lt hstep.1 rfl)

/-- **Theorem 6.4 (Greedy optimality — attainment, `thm:optimality`)**:
Flashback attains the exact minimum `⌈r/2⌉` content tokens among all admissible bilateral
run-peeling decompositions. -/
theorem peel_attains_min_admissible {s : List α} (hs : s ≠ []) :
    AdmissiblePeel s (peel s) ∧ (peel s).length = (numRuns s + 1) / 2 :=
  ⟨admissiblePeel_peel hs, length_peel_eq_ceil_half_numRuns s⟩

/-- **Corollary 6.5 (Even-run uniqueness, `cor:optimality_even`)**:
if `numRuns s` is even, Flashback is the unique token-minimal admissible decomposition of `s`. -/
theorem admissiblePeel_unique_of_even {s : List α} {T : List (BilateralToken α)}
    (heven : Even (numRuns s)) (h : AdmissiblePeel s T)
    (hmin : T.length = (numRuns s + 1) / 2) :
    T = peel s := by
  induction h with
  | terminate w hw hr =>
    have hpos := numRuns_pos hw
    have hpeel_len : (peel w).length = 1 := by
      rw [length_peel_eq_ceil_half_numRuns]; omega
    have hnest := nest_peel w
    cases hpw : peel w with
    | nil => rw [hpw] at hpeel_len; simp at hpeel_len
    | cons τ rest =>
      cases rest with
      | cons _ _ => rw [hpw] at hpeel_len; simp at hpeel_len
      | nil =>
        rw [hpw, nest_singleton] at hnest
        have hterm : τ.split = 0 := by
          have := (isTerminal_iff_last_peel w (i := 0) (by rw [hpw]; simp)).mpr
            (by rw [hpw]; simp)
          simpa [hpw, BilateralToken.isTerminal_iff_split_eq_zero] using this
        have hτ : τ = ⟨w, 0⟩ := BilateralToken.ext hnest hterm
        subst hτ
        rfl
  | @step w hr x y _ hx2 _ hy2 rest hrest ih =>
    have hstep := admissible_step_numRuns hr hx2 hy2
    have hge := admissiblePeel_length_ge hrest
    simp only [List.length_cons] at hmin
    rcases heven with ⟨m, hm⟩
    have hmid_runs : numRuns ((w.drop x).take (w.length - x - y)) = numRuns w - 2 := by
      omega
    obtain ⟨hx_eq, hy_eq⟩ := hstep.2.2.mp hmid_runs
    subst hx_eq; subst hy_eq
    have hmid_even : Even (numRuns ((w.drop (leadingRunLen w)).take
        (w.length - leadingRunLen w - trailingRunLen w))) := by
      refine ⟨m - 1, ?_⟩; omega
    have hmid_min : rest.length = (numRuns ((w.drop (leadingRunLen w)).take
        (w.length - leadingRunLen w - trailingRunLen w)) + 1) / 2 := by
      omega
    have hrec := ih hmid_even hmid_min
    have hlt3 : leadingRunLen w + trailingRunLen w < w.length := by
      have hne := hstep.1
      by_contra hnot
      have hnil : (w.drop (leadingRunLen w)).take
          (w.length - leadingRunLen w - trailingRunLen w) = [] := by
        have : w.length - leadingRunLen w - trailingRunLen w = 0 := by omega
        simp [this]
      exact hne hnil
    rw [peel_of_three_or_more_runs hlt3, hrec]

/-- Sharpness witness for Corollary 6.5: when `r = 3` is odd (`s = [0, 0, 1, 2]`), there exists
a token-minimal admissible decomposition distinct from `peel s`. -/
theorem admissiblePeel_nonunique_odd_witness :
    ∃ (s : List (Fin 3)) (T : List (BilateralToken (Fin 3))),
      Odd (numRuns s) ∧ AdmissiblePeel s T ∧
        T.length = (numRuns s + 1) / 2 ∧ T ≠ peel s := by
  let s : List (Fin 3) := [0, 0, 1, 2]
  let T : List (BilateralToken (Fin 3)) := [⟨[0, 2], 1⟩, ⟨[0, 1], 0⟩]
  have hmid : AdmissiblePeel ([0, 1] : List (Fin 3)) [⟨[0, 1], 0⟩] :=
    AdmissiblePeel.terminate [0, 1] (by decide) (by decide)
  have hT : AdmissiblePeel s T :=
    AdmissiblePeel.step s (by decide) 1 1 (by decide) (by decide) (by decide) (by decide) hmid
  have hpeel : peel s = [⟨[0, 0, 2], 2⟩, ⟨[1], 0⟩] := by
    rw [peel_of_three_or_more_runs (by decide)]
    have h1 : peel ([1] : List (Fin 3)) = [⟨[1], 0⟩] :=
      peel_of_leadingRunLen_eq (by decide) (by decide)
    exact congrArg (⟨[0, 0, 2], 2⟩ :: ·) h1
  refine ⟨s, T, ⟨1, by decide⟩, hT, by decide, ?_⟩
  rw [hpeel]
  intro heq
  have hsp := congrArg (fun L => L.head?.map BilateralToken.split) heq
  simp [T] at hsp

end Optimality

/-! ### Section 6.3: The Peeling Kernel and Palindromes (`thm:kernel_alphabet`) -/

/-- The size of the alphabet of a string: number of distinct symbols `|alphabet(w)|`. -/
@[expose] def alphabetCard {β : Type*} [DecidableEq β] (w : List β) : ℕ :=
  w.toFinset.card

section KernelAndPalindromes

variable {α : Type*} [DecidableEq α]

/-- **Corollary 6.7 (Kernel structure — odd `r`, `thm:kernel_alphabet`)**:
when `s ≠ []` has an odd number of runs `r`,
`peelingKernel s = (a_h^{m_h}).map .sym`. -/
theorem peelingKernel_eq_odd {s : List α} (hs : s ≠ []) (hodd : Odd (numRuns s)) :
    peelingKernel s =
      (List.replicate ((rle s)[numRuns s / 2]'(by
          have := numRuns_pos hs; simp only [numRuns_eq_length_rle] at this ⊢; omega)).len
        ((rle s)[numRuns s / 2]'(by
          have := numRuns_pos hs; simp only [numRuns_eq_length_rle] at this ⊢; omega)).symbol).map
        SentinelChar.sym := by
  rw [peelingKernel_eq_getElem_last s, decompose_terminal_token_odd hs hodd]
  rfl

/-- **Corollary 6.7 (Kernel structure — even `r`, `thm:kernel_alphabet`)**:
when `s ≠ []` has an even number of runs `r`,
`peelingKernel s = (a_h^{m_h} · a_{h+1}^{m_{h+1}}).map .sym`. -/
theorem peelingKernel_eq_even {s : List α} (hs : s ≠ []) (heven : Even (numRuns s)) :
    peelingKernel s =
      (List.replicate ((rle s)[numRuns s / 2 - 1]'(by
          have := numRuns_pos hs; simp only [numRuns_eq_length_rle] at this ⊢; omega)).len
          ((rle s)[numRuns s / 2 - 1]'(by
            have := numRuns_pos hs; simp only [numRuns_eq_length_rle] at this ⊢; omega)).symbol ++
        List.replicate ((rle s)[numRuns s / 2]'(by
          have := numRuns_pos hs; simp only [numRuns_eq_length_rle] at this ⊢; omega)).len
          ((rle s)[numRuns s / 2]'(by
            have := numRuns_pos hs; simp only [numRuns_eq_length_rle] at this ⊢; omega)).symbol).map
        SentinelChar.sym := by
  rw [peelingKernel_eq_getElem_last s, decompose_terminal_token_even hs heven]
  rfl

/-- Distinct-symbol count of a positive constant run is `1`. -/
private theorem alphabetCard_replicate {β : Type*} [DecidableEq β] {m : ℕ} (hm : 1 ≤ m) (a : β) :
    alphabetCard (List.replicate m a) = 1 := by
  unfold alphabetCard
  have hfin : (List.replicate m a).toFinset = {a} := by
    ext x
    simp only [List.mem_toFinset, List.mem_replicate, Finset.mem_singleton]
    exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨by omega, hx⟩⟩
  rw [hfin, Finset.card_singleton]

/-- Distinct-symbol count of two positive runs with distinct symbols is `2`. -/
private theorem alphabetCard_replicate_append {β : Type*} [DecidableEq β] {m₁ m₂ : ℕ}
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) {a b : β} (hab : a ≠ b) :
    alphabetCard (List.replicate m₁ a ++ List.replicate m₂ b) = 2 := by
  unfold alphabetCard
  have hfin : (List.replicate m₁ a ++ List.replicate m₂ b).toFinset = {a, b} := by
    ext x
    simp only [List.mem_toFinset, List.mem_append, List.mem_replicate, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (⟨_, rfl⟩ | ⟨_, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact Or.inl ⟨by omega, rfl⟩
      · exact Or.inr ⟨by omega, rfl⟩
  rw [hfin, Finset.card_pair hab]

/-- When `r` is odd (`s ≠ []`), `|alphabet(𝒦(s))| = 1`. -/
theorem alphabetCard_peelingKernel_of_odd {s : List α} (hs : s ≠ []) (hodd : Odd (numRuns s)) :
    alphabetCard (peelingKernel s) = 1 := by
  rw [peelingKernel_eq_odd hs hodd, List.map_replicate]
  have hvalid := (isValidRle_rle s).1
  have hpos := numRuns_pos hs
  have h1 : 1 ≤ ((rle s)[numRuns s / 2]'(by
      simp only [numRuns_eq_length_rle] at hpos ⊢; omega)).len :=
    hvalid _ (List.getElem_mem _)
  exact alphabetCard_replicate h1 _

/-- When `r` is even (`s ≠ []`), `|alphabet(𝒦(s))| = 2`. -/
theorem alphabetCard_peelingKernel_of_even {s : List α} (hs : s ≠ []) (heven : Even (numRuns s)) :
    alphabetCard (peelingKernel s) = 2 := by
  rw [peelingKernel_eq_even hs heven, List.map_append, List.map_replicate, List.map_replicate]
  have hvalid := isValidRle_rle s
  have hpos := numRuns_pos hs
  have hidx_lt : numRuns s / 2 - 1 + 1 < (rle s).length := by
    rcases heven with ⟨k, hk⟩
    simp only [numRuns_eq_length_rle] at hpos hk ⊢
    omega
  have h1 : 1 ≤ ((rle s)[numRuns s / 2 - 1]'(by
      simp only [numRuns_eq_length_rle] at hpos ⊢; omega)).len :=
    hvalid.1 _ (List.getElem_mem _)
  have h2 : 1 ≤ ((rle s)[numRuns s / 2]'(by
      simp only [numRuns_eq_length_rle] at hpos ⊢; omega)).len :=
    hvalid.1 _ (List.getElem_mem _)
  have hne_sym :
      ((rle s)[numRuns s / 2 - 1]'(by simp only [numRuns_eq_length_rle] at hpos ⊢; omega)).symbol ≠
      ((rle s)[numRuns s / 2]'(by simp only [numRuns_eq_length_rle] at hpos ⊢; omega)).symbol := by
    have hch := List.isChain_iff_getElem.mp hvalid.2 (numRuns s / 2 - 1) hidx_lt
    have hstep : numRuns s / 2 - 1 + 1 = numRuns s / 2 := by
      rcases heven with ⟨k, hk⟩
      simp only [numRuns_eq_length_rle] at hpos hk ⊢
      omega
    simpa only [hstep] using hch
  apply alphabetCard_replicate_append h1 h2
  intro heq
  exact hne_sym (SentinelChar.sym.inj heq)

/-- **Corollary 6.7 (Kernel alphabet bound, `thm:kernel_alphabet`)**:
for every non-empty string `s`, `|alphabet(𝒦(s))| ≤ 2`. -/
theorem alphabetCard_peelingKernel_le_two {s : List α} (hs : s ≠ []) :
    alphabetCard (peelingKernel s) ≤ 2 := by
  rcases Nat.even_or_odd (numRuns s) with hev | hodd
  · rw [alphabetCard_peelingKernel_of_even hs hev]
  · rw [alphabetCard_peelingKernel_of_odd hs hodd]; omega

/-- **Corollary A.2 / Section 6.3 parity equivalence (`cor:kernel_random`)**:
for `s ≠ []`, `|alphabet(𝒦(s))| = 1 ↔ Odd (numRuns s)`. -/
theorem alphabetCard_peelingKernel_eq_one_iff {s : List α} (hs : s ≠ []) :
    alphabetCard (peelingKernel s) = 1 ↔ Odd (numRuns s) := by
  constructor
  · intro h1
    rcases Nat.even_or_odd (numRuns s) with hev | hodd
    · rw [alphabetCard_peelingKernel_of_even hs hev] at h1; omega
    · exact hodd
  · exact alphabetCard_peelingKernel_of_odd hs

/-- **Corollary A.2 / Section 6.3 parity equivalence (`cor:kernel_random`)**:
for `s ≠ []`, `|alphabet(𝒦(s))| = 2 ↔ Even (numRuns s)`. -/
theorem alphabetCard_peelingKernel_eq_two_iff {s : List α} (hs : s ≠ []) :
    alphabetCard (peelingKernel s) = 2 ↔ Even (numRuns s) := by
  constructor
  · intro h2
    rcases Nat.even_or_odd (numRuns s) with hev | hodd
    · exact hev
    · rw [alphabetCard_peelingKernel_of_odd hs hodd] at h2; omega
  · exact alphabetCard_peelingKernel_of_even hs

/-- **Palindromes — RLE symmetry characterization (`main.tex:853-857`)**:
a non-empty string `s` is a palindrome (`List.Palindrome s`) if and only if `r = numRuns s` is
odd and its RLE is symmetric: `(rle s)[j] = (rle s)[r - 1 - j]` for all `j < r / 2`. -/
theorem palindrome_iff_rle_symmetric {s : List α} (hs : s ≠ []) :
    s.Palindrome ↔
      Odd (numRuns s) ∧
      ∀ (j : ℕ) (hj : j < numRuns s / 2),
        (rle s)[j]'(by simp only [numRuns_eq_length_rle] at hj; omega) =
          (rle s)[numRuns s - 1 - j]'(by simp only [numRuns_eq_length_rle] at hj ⊢; omega) := by
  rw [List.Palindrome.iff_reverse_eq]
  constructor
  · intro hrev
    have hrle_rev : (rle s).reverse = rle s := by
      rw [← rle_reverse, hrev]
    have hsym : ∀ (i : ℕ) (hi : i < (rle s).length),
        (rle s)[i]'hi = (rle s)[(rle s).length - 1 - i]'(by omega) := by
      intro i hi
      have hget := congrArg (fun l => l[i]?) hrle_rev
      rw [List.getElem?_eq_getElem (by simpa using hi), List.getElem?_eq_getElem hi,
        List.getElem_reverse] at hget
      exact (Option.some.inj hget).symm
    have hodd : Odd (numRuns s) := by
      rcases Nat.even_or_odd (numRuns s) with hev | hodd
      · exfalso
        have hpos := numRuns_pos hs
        rcases hev with ⟨k, hk⟩
        have hlt : k - 1 + 1 < (rle s).length := by
          simp only [numRuns_eq_length_rle] at hk hpos; omega
        have hch := List.isChain_iff_getElem.mp (isValidRle_rle s).2 (k - 1) hlt
        have heq := hsym (k - 1) (by omega)
        have hidx : (rle s).length - 1 - (k - 1) = k - 1 + 1 := by
          simp only [numRuns_eq_length_rle] at hk hpos; omega
        simp only [hidx] at heq
        exact hch (congrArg Run.symbol heq)
      · exact hodd
    exact ⟨hodd, fun j hj => hsym j (by simp only [numRuns_eq_length_rle] at hj; omega)⟩
  · rintro ⟨hodd, hsym⟩
    have hrle_rev : (rle s).reverse = rle s := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        rw [List.getElem_reverse]
        rcases hodd with ⟨k, hk⟩
        have hlen : (rle s).length = 2 * k + 1 := hk
        by_cases hlt : i < k
        · exact (hsym i (by simp only [numRuns_eq_length_rle]; omega)).symm
        · by_cases heq : i = k
          · congr 1; omega
          · have hj : (rle s).length - 1 - i < numRuns s / 2 := by
              simp only [numRuns_eq_length_rle]; omega
            have h := hsym ((rle s).length - 1 - i) hj
            have hinv : numRuns s - 1 - ((rle s).length - 1 - i) = i := by
              simp only [numRuns_eq_length_rle]; omega
            simpa only [hinv] using h
    have h1 := congrArg expandRle hrle_rev
    rw [expandRle_reverse, expandRle_rle] at h1
    exact h1

/-- **Palindromes — Flashback characterization (`main.tex:858-860`)**:
a non-empty string `s` is a palindrome if and only if its peeling kernel `𝒦(s)` is a single run
(`|alphabet(𝒦(s))| = 1`) and every non-terminal content token has equal front and back parts. -/
theorem palindrome_iff_flashback {s : List α} (hs : s ≠ []) :
    s.Palindrome ↔
      alphabetCard (peelingKernel s) = 1 ∧
      ∀ (j : ℕ) (_ : 1 ≤ j) (hj2 : j < (decompose s).length - 1),
        ((decompose s)[j]'(by omega)).front = ((decompose s)[j]'(by omega)).back := by
  rw [palindrome_iff_rle_symmetric hs, alphabetCard_peelingKernel_eq_one_iff hs]
  have hlen := length_decompose_eq_one_add_ceil_half_numRuns hs
  constructor
  · rintro ⟨hodd, hsym⟩
    refine ⟨hodd, fun j hj1 hj2 => ?_⟩
    have hjlt : j < (numRuns s + 1) / 2 := by omega
    rw [decompose_content_token_eq hs hj1 hjlt]
    have hjm : j - 1 < numRuns s / 2 := by
      rcases hodd with ⟨k, hk⟩; omega
    have hr := hsym (j - 1) hjm
    have hidx : numRuns s - 1 - (j - 1) = numRuns s - j := by omega
    simp only [hidx] at hr
    simp only [BilateralToken.mapSymbols_mk, BilateralToken.front_eq_take,
      BilateralToken.back_eq_drop, List.map_append, List.map_replicate, hr]
    rw [List.take_left' (by simp), List.drop_left' (by simp)]
  · rintro ⟨hodd, hfb⟩
    refine ⟨hodd, fun j hj => ?_⟩
    have hj1 : 1 ≤ j + 1 := by omega
    have hj2 : j + 1 < (decompose s).length - 1 := by
      rcases hodd with ⟨k, hk⟩; omega
    have hjlt : j + 1 < (numRuns s + 1) / 2 := by omega
    have h := hfb (j + 1) hj1 hj2
    rw [decompose_content_token_eq hs hj1 hjlt] at h
    simp only [BilateralToken.mapSymbols_mk, BilateralToken.front_eq_take,
      BilateralToken.back_eq_drop, List.map_append, List.map_replicate] at h
    rw [List.take_left' (by simp), List.drop_left' (by simp)] at h
    have hlen_eq : ((rle s)[j]'(by simp only [numRuns_eq_length_rle] at hj; omega)).len =
        ((rle s)[numRuns s - (j + 1)]'(by
            simp only [numRuns_eq_length_rle] at hj ⊢; omega)).len := by
      have := congrArg List.length h
      simpa using this
    have hpos1 : 1 ≤ ((rle s)[j]'(by simp only [numRuns_eq_length_rle] at hj; omega)).len :=
      (isValidRle_rle s).1 _ (List.getElem_mem _)
    have hsym_eq : ((rle s)[j]'(by simp only [numRuns_eq_length_rle] at hj; omega)).symbol =
        ((rle s)[numRuns s - (j + 1)]'(by
            simp only [numRuns_eq_length_rle] at hj ⊢; omega)).symbol := by
      have h0 := congrArg (fun l => l[0]?) h
      rw [List.getElem?_replicate, List.getElem?_replicate] at h0
      simp only [Nat.add_sub_cancel] at h0
      have hpos1' : 0 < ((rle s)[j]'(by
          simp only [numRuns_eq_length_rle] at hj; omega)).len := by omega
      have hpos2' : 0 < ((rle s)[numRuns s - (j + 1)]'(by
          simp only [numRuns_eq_length_rle] at hj ⊢; omega)).len := by
        omega
      simp only [hpos1', hpos2', ↓reduceIte] at h0
      exact SentinelChar.sym.inj (Option.some.inj h0)
    have hsub : numRuns s - 1 - j = numRuns s - (j + 1) := by omega
    simp only [hsub]
    exact Run.ext hsym_eq hlen_eq

end KernelAndPalindromes

/-! ### Section 6.4: Edit Locality (`prop:run_length_locality`, `cor:single_run_locality`) -/

section EditLocality

variable {α : Type*} [DecidableEq α]

omit [DecidableEq α] in
/-- Two concatenations of distinct-symbol positive runs are equal iff their lengths match. -/
private theorem replicate_append_eq_iff {a b : α} (hab : a ≠ b) {m₁ m₂ m₁' m₂' : ℕ}
    (h1 : 1 ≤ m₁) (h2 : 1 ≤ m₂) (h1' : 1 ≤ m₁') (h2' : 1 ≤ m₂') :
    List.replicate m₁ a ++ List.replicate m₂ b =
      List.replicate m₁' a ++ List.replicate m₂' b ↔ m₁ = m₁' ∧ m₂ = m₂' := by
  classical
  constructor
  · intro heq
    have hL := congrArg leadingRunLen heq
    rw [leadingRunLen_replicate_append (by omega) a (by
          intro c hc
          cases m₂ with
          | zero => omega
          | succ k =>
            rw [List.replicate_succ, List.head?_cons] at hc
            exact (Option.some.inj hc ▸ Ne.symm hab)),
      leadingRunLen_replicate_append (by omega) a (by
          intro c hc
          cases m₂' with
          | zero => omega
          | succ k =>
            rw [List.replicate_succ, List.head?_cons] at hc
            exact (Option.some.inj hc ▸ Ne.symm hab))] at hL
    have hlen := congrArg List.length heq
    simp only [List.length_append, List.length_replicate] at hlen
    exact ⟨hL, by omega⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- **Proposition 6.8 (Run-length locality — pointwise form, `prop:run_length_locality`)**:
if non-empty strings `s` and `t` have the same RLE symbol skeleton
(`(rle s).map Run.symbol = (rle t).map Run.symbol`, length `r`), then for every content depth
`1 ≤ d ≤ ⌈r/2⌉`, token `d` of `ℱ(s)` differs from token `d` of `ℱ(t)` if and only if there is a
1-indexed run `i ∈ {1, ..., r}` with `m_i ≠ m'_i` and `d = min i (r + 1 - i)`. -/
theorem run_length_locality {s t : List α} (hs : s ≠ [])
    (hskel : (rle s).map Run.symbol = (rle t).map Run.symbol)
    {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ (numRuns s + 1) / 2) :
    (decompose s)[d]'(by rw [length_decompose_eq_one_add_ceil_half_numRuns hs]; omega) ≠
      (decompose t)[d]'(by
        have hr_eq : numRuns s = numRuns t := by
          simp only [numRuns_eq_length_rle]
          have := congrArg List.length hskel
          simpa using this
        have ht : t ≠ [] := by
          intro h; rw [h, numRuns_nil] at hr_eq
          exact absurd hr_eq (Nat.ne_of_gt (numRuns_pos hs))
        rw [length_decompose_eq_one_add_ceil_half_numRuns ht, ← hr_eq]; omega) ↔
    ∃ (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ numRuns s),
      ((rle s)[i - 1]'(by simp only [numRuns_eq_length_rle] at hi2; omega)).len ≠
        ((rle t)[i - 1]'(by
          have hr_eq : (rle s).length = (rle t).length := by
            have := congrArg List.length hskel; simpa using this
          simp only [numRuns_eq_length_rle] at hi2; omega)).len ∧
      d = min i (numRuns s + 1 - i) := by
  have hr_eq : (rle s).length = (rle t).length := by
    have := congrArg List.length hskel; simpa using this
  have hnr_eq : numRuns s = numRuns t := hr_eq
  have ht : t ≠ [] := by
    intro h; rw [h, numRuns_nil] at hnr_eq
    exact absurd hnr_eq (Nat.ne_of_gt (numRuns_pos hs))
  have hsym_eq : ∀ (k : ℕ) (hk : k < (rle s).length),
      ((rle s)[k]'hk).symbol = ((rle t)[k]'(hr_eq ▸ hk)).symbol := by
    intro k hk
    have h := congrArg (fun l => l[k]?) hskel
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hk,
      List.getElem?_eq_getElem (hr_eq ▸ hk)] at h
    exact Option.some.inj h
  by_cases hlt : d < (numRuns s + 1) / 2
  · have hlt' : d < (numRuns t + 1) / 2 := hnr_eq ▸ hlt
    rw [decompose_content_token_eq hs hd1 hlt, decompose_content_token_eq ht hd1 hlt']
    have hsym1 := hsym_eq (d - 1) (by simp only [numRuns_eq_length_rle] at hlt; omega)
    have hsym2 : ((rle s)[numRuns s - d]'(by
        simp only [numRuns_eq_length_rle] at hlt ⊢; omega)).symbol =
        ((rle t)[numRuns t - d]'(by
            simp only [numRuns_eq_length_rle] at hlt' ⊢; omega)).symbol := by
      have := hsym_eq (numRuns s - d) (by simp only [numRuns_eq_length_rle] at hlt ⊢; omega)
      simpa only [hnr_eq] using this
    have heq_iff :
        BilateralToken.mapSymbols SentinelChar.sym
          ⟨List.replicate ((rle s)[d - 1]'(by simp only [numRuns_eq_length_rle] at hlt; omega)).len
              ((rle s)[d - 1]'(by simp only [numRuns_eq_length_rle] at hlt; omega)).symbol ++
            List.replicate ((rle s)[numRuns s - d]'(by
                simp only [numRuns_eq_length_rle] at hlt ⊢; omega)).len
              ((rle s)[numRuns s - d]'(by
                  simp only [numRuns_eq_length_rle] at hlt ⊢; omega)).symbol,
            ((rle s)[d - 1]'(by simp only [numRuns_eq_length_rle] at hlt; omega)).len⟩ =
        BilateralToken.mapSymbols SentinelChar.sym
          ⟨List.replicate ((rle t)[d - 1]'(by simp only [numRuns_eq_length_rle] at hlt'; omega)).len
              ((rle t)[d - 1]'(by simp only [numRuns_eq_length_rle] at hlt'; omega)).symbol ++
            List.replicate ((rle t)[numRuns t - d]'(by
                simp only [numRuns_eq_length_rle] at hlt' ⊢; omega)).len
              ((rle t)[numRuns t - d]'(by
                  simp only [numRuns_eq_length_rle] at hlt' ⊢; omega)).symbol,
            ((rle t)[d - 1]'(by simp only [numRuns_eq_length_rle] at hlt'; omega)).len⟩ ↔
        ((rle s)[d - 1]'(by simp only [numRuns_eq_length_rle] at hlt; omega)).len =
          ((rle t)[d - 1]'(by simp only [numRuns_eq_length_rle] at hlt'; omega)).len ∧
        ((rle s)[numRuns s - d]'(by simp only [numRuns_eq_length_rle] at hlt ⊢; omega)).len =
          ((rle t)[numRuns t - d]'(by simp only [numRuns_eq_length_rle] at hlt' ⊢; omega)).len := by
      constructor
      · intro htok
        have hsp : ((rle s)[d - 1]'(by simp only [numRuns_eq_length_rle] at hlt; omega)).len =
            ((rle t)[d - 1]'(by simp only [numRuns_eq_length_rle] at hlt'; omega)).len :=
          congrArg BilateralToken.split htok
        have hlen := congrArg (fun τ => τ.symbols.length) htok
        simp only [BilateralToken.mapSymbols_mk, List.length_map, List.length_append,
          List.length_replicate] at hlen
        exact ⟨hsp, by omega⟩
      · rintro ⟨h1, h2⟩
        simp only [BilateralToken.mapSymbols_mk, h1, h2, hsym1, hsym2]
    rw [ne_eq, heq_iff]
    constructor
    · intro hnot
      by_cases h1 : ((rle s)[d - 1]'(by simp only [numRuns_eq_length_rle] at hlt; omega)).len =
          ((rle t)[d - 1]'(by simp only [numRuns_eq_length_rle] at hlt'; omega)).len
      · refine ⟨numRuns s + 1 - d, by omega, by omega, ?_, by omega⟩
        have hsub : numRuns s + 1 - d - 1 = numRuns s - d := by omega
        have hsubt : numRuns t + 1 - d - 1 = numRuns t - d := by omega
        intro h2
        apply hnot
        refine ⟨h1, ?_⟩
        simpa only [hsub, hnr_eq, hsubt] using h2
      · exact ⟨d, hd1, by omega, h1, by omega⟩
    · rintro ⟨i, hi1, hi2, hne, hmin⟩ ⟨h1, h2⟩
      have hcases : i = d ∨ i = numRuns s + 1 - d := by omega
      rcases hcases with rfl | rfl
      · exact hne h1
      · have hsub : numRuns s + 1 - d - 1 = numRuns s - d := by omega
        have hsubt : numRuns t + 1 - d - 1 = numRuns t - d := by omega
        apply hne
        simpa only [hsub, hnr_eq, hsubt] using h2
  · have hd_eq : d = (numRuns s + 1) / 2 := by omega
    have hidx_s : d = (decompose s).length - 1 := by
      rw [length_decompose_eq_one_add_ceil_half_numRuns hs]; omega
    have hidx_t : d = (decompose t).length - 1 := by
      rw [length_decompose_eq_one_add_ceil_half_numRuns ht, ← hnr_eq]; omega
    simp_rw [hidx_s]
    have ht_get : (decompose t)[(decompose s).length - 1]'(by
        rw [length_decompose_eq_one_add_ceil_half_numRuns hs,
          length_decompose_eq_one_add_ceil_half_numRuns ht, hnr_eq]; omega) =
        (decompose t)[(decompose t).length - 1]'(by
          have := List.length_pos_of_ne_nil (decompose_ne_nil t); omega) := by
      congr 1; omega
    rw [ht_get]
    rcases Nat.even_or_odd (numRuns s) with heven | hodd
    · have heven' : Even (numRuns t) := hnr_eq ▸ heven
      rw [decompose_terminal_token_even hs heven, decompose_terminal_token_even ht heven']
      have hpos := numRuns_pos hs
      have hsym1 := hsym_eq (numRuns s / 2 - 1) (by
          simp only [numRuns_eq_length_rle] at hpos ⊢; omega)
      have hsym2 := hsym_eq (numRuns s / 2) (by simp only [numRuns_eq_length_rle] at hpos ⊢; omega)
      have hidx_lt : numRuns s / 2 - 1 + 1 < (rle s).length := by
        rcases heven with ⟨k, hk⟩; simp only [numRuns_eq_length_rle] at hpos hk ⊢; omega
      have hne_ab :
          ((rle s)[numRuns s / 2 - 1]'(by
              simp only [numRuns_eq_length_rle] at hpos ⊢; omega)).symbol ≠
          ((rle s)[numRuns s / 2]'(by
              simp only [numRuns_eq_length_rle] at hpos ⊢; omega)).symbol := by
        have hch := List.isChain_iff_getElem.mp (isValidRle_rle s).2 (numRuns s / 2 - 1) hidx_lt
        have hst : numRuns s / 2 - 1 + 1 = numRuns s / 2 := by
          rcases heven with ⟨k, hk⟩; simp only [numRuns_eq_length_rle] at hpos hk ⊢; omega
        simpa only [hst] using hch
      have h1s : 1 ≤ ((rle s)[numRuns s / 2 - 1]'(by
          simp only [numRuns_eq_length_rle] at hpos ⊢; omega)).len :=
        (isValidRle_rle s).1 _ (List.getElem_mem _)
      have h2s : 1 ≤ ((rle s)[numRuns s / 2]'(by
          simp only [numRuns_eq_length_rle] at hpos ⊢; omega)).len :=
        (isValidRle_rle s).1 _ (List.getElem_mem _)
      have h1t :
          1 ≤ ((rle t)[numRuns t / 2 - 1]'(by
              simp only [numRuns_eq_length_rle] at hpos hnr_eq ⊢; omega)).len :=
        (isValidRle_rle t).1 _ (List.getElem_mem _)
      have h2t : 1 ≤ ((rle t)[numRuns t / 2]'(by
          simp only [numRuns_eq_length_rle] at hpos hnr_eq ⊢; omega)).len :=
        (isValidRle_rle t).1 _ (List.getElem_mem _)
      have heq_iff :
          BilateralToken.mapSymbols SentinelChar.sym
            ⟨List.replicate ((rle s)[numRuns s / 2 - 1]'(by
                simp only [numRuns_eq_length_rle] at hpos ⊢; omega)).len
                ((rle s)[numRuns s / 2 - 1]'(by
                    simp only [numRuns_eq_length_rle] at hpos ⊢; omega)).symbol ++
              List.replicate ((rle s)[numRuns s / 2]'(by
                  simp only [numRuns_eq_length_rle] at hpos ⊢; omega)).len
                ((rle s)[numRuns s / 2]'(by
                    simp only [numRuns_eq_length_rle] at hpos ⊢; omega)).symbol, 0⟩ =
          BilateralToken.mapSymbols SentinelChar.sym
            ⟨List.replicate
                ((rle t)[numRuns t / 2 - 1]'(by
                    simp only [numRuns_eq_length_rle] at hpos hnr_eq ⊢; omega)).len
                ((rle t)[numRuns t / 2 - 1]'(by
                    simp only [numRuns_eq_length_rle] at hpos hnr_eq ⊢; omega)).symbol ++
              List.replicate
                ((rle t)[numRuns t / 2]'(by
                    simp only [numRuns_eq_length_rle] at hpos hnr_eq ⊢; omega)).len
                ((rle t)[numRuns t / 2]'(by
                    simp only [numRuns_eq_length_rle] at hpos hnr_eq ⊢; omega)).symbol, 0⟩ ↔
          ((rle s)[numRuns s / 2 - 1]'(by simp only [numRuns_eq_length_rle] at hpos ⊢; omega)).len =
            ((rle t)[numRuns t / 2 - 1]'(by
                simp only [numRuns_eq_length_rle] at hpos hnr_eq ⊢; omega)).len ∧
          ((rle s)[numRuns s / 2]'(by simp only [numRuns_eq_length_rle] at hpos ⊢; omega)).len =
            ((rle t)[numRuns t / 2]'(by
                simp only [numRuns_eq_length_rle] at hpos hnr_eq ⊢; omega)).len := by
        have hsym1' :
            ((rle t)[numRuns t / 2 - 1]'(by
                simp only [numRuns_eq_length_rle] at hpos hnr_eq ⊢; omega)).symbol =
            ((rle s)[numRuns s / 2 - 1]'(by
                simp only [numRuns_eq_length_rle] at hpos ⊢; omega)).symbol := by
          simpa only [hnr_eq] using hsym1.symm
        have hsym2' :
            ((rle t)[numRuns t / 2]'(by
                simp only [numRuns_eq_length_rle] at hpos hnr_eq ⊢; omega)).symbol =
            ((rle s)[numRuns s / 2]'(by
                simp only [numRuns_eq_length_rle] at hpos ⊢; omega)).symbol := by
          simpa only [hnr_eq] using hsym2.symm
        simp only [BilateralToken.mapSymbols_mk, hsym1', hsym2', BilateralToken.mk.injEq, and_true]
        rw [(List.map_injective_iff.mpr fun _ _ h => SentinelChar.sym.inj h).eq_iff]
        exact replicate_append_eq_iff hne_ab h1s h2s h1t h2t
      rw [ne_eq, heq_iff]
      rcases heven with ⟨k, hk⟩
      have hd_k : d = k := by omega
      constructor
      · intro hnot
        by_cases h1 : ((rle s)[numRuns s / 2 - 1]'(by
            simp only [numRuns_eq_length_rle] at hpos ⊢; omega)).len =
            ((rle t)[numRuns t / 2 - 1]'(by
                simp only [numRuns_eq_length_rle] at hpos hnr_eq ⊢; omega)).len
        · refine ⟨k + 1, by omega, by omega, ?_, by omega⟩
          intro h2
          apply hnot
          refine ⟨h1, ?_⟩
          have hk1 : k + 1 - 1 = numRuns s / 2 := by omega
          simpa only [hk1, hnr_eq] using h2
        · refine ⟨k, by omega, by omega, ?_, by omega⟩
          have hk1 : k - 1 = numRuns s / 2 - 1 := by omega
          simpa only [hk1, hnr_eq] using h1
      · rintro ⟨i, hi1, hi2, hne, hmin⟩ ⟨h1, h2⟩
        have hcases : i = k ∨ i = k + 1 := by omega
        rcases hcases with hi_eq | hi_eq
        · apply hne
          have hk1 : i - 1 = numRuns s / 2 - 1 := by omega
          simpa only [hk1, hnr_eq] using h1
        · apply hne
          have hk1 : i - 1 = numRuns s / 2 := by omega
          simpa only [hk1, hnr_eq] using h2
    · have hodd' : Odd (numRuns t) := hnr_eq ▸ hodd
      rw [decompose_terminal_token_odd hs hodd, decompose_terminal_token_odd ht hodd']
      have hpos := numRuns_pos hs
      have hsym1 := hsym_eq (numRuns s / 2) (by simp only [numRuns_eq_length_rle] at hpos ⊢; omega)
      have hsym1' :
          ((rle t)[numRuns t / 2]'(by
              simp only [numRuns_eq_length_rle] at hpos hnr_eq ⊢; omega)).symbol =
          ((rle s)[numRuns s / 2]'(by
              simp only [numRuns_eq_length_rle] at hpos ⊢; omega)).symbol := by
        simpa only [hnr_eq] using hsym1.symm
      have heq_iff :
          BilateralToken.mapSymbols SentinelChar.sym
            ⟨List.replicate ((rle s)[numRuns s / 2]'(by
                simp only [numRuns_eq_length_rle] at hpos ⊢; omega)).len
              ((rle s)[numRuns s / 2]'(by
                  simp only [numRuns_eq_length_rle] at hpos ⊢; omega)).symbol, 0⟩ =
          BilateralToken.mapSymbols SentinelChar.sym
            ⟨List.replicate
                ((rle t)[numRuns t / 2]'(by
                    simp only [numRuns_eq_length_rle] at hpos hnr_eq ⊢; omega)).len
              ((rle t)[numRuns t / 2]'(by
                  simp only [numRuns_eq_length_rle] at hpos hnr_eq ⊢; omega)).symbol, 0⟩ ↔
          ((rle s)[numRuns s / 2]'(by simp only [numRuns_eq_length_rle] at hpos ⊢; omega)).len =
            ((rle t)[numRuns t / 2]'(by
                simp only [numRuns_eq_length_rle] at hpos hnr_eq ⊢; omega)).len := by
        simp only [BilateralToken.mapSymbols_mk, hsym1', BilateralToken.mk.injEq, and_true]
        constructor
        · intro heq; have := congrArg List.length heq; simpa using this
        · intro heq; rw [heq]
      rw [ne_eq, heq_iff]
      rcases hodd with ⟨k, hk⟩
      have hd_k : d = k + 1 := by omega
      constructor
      · intro hne
        refine ⟨k + 1, by omega, by omega, ?_, by omega⟩
        have hk1 : k + 1 - 1 = numRuns s / 2 := by omega
        simpa only [hk1, hnr_eq] using hne
      · rintro ⟨i, hi1, hi2, hne, hmin⟩ heq
        have hi : i = k + 1 := by omega
        subst hi
        apply hne
        have hk1 : k + 1 - 1 = numRuns s / 2 := by omega
        simpa only [hk1, hnr_eq] using heq

/-- **Proposition 6.8 (Run-length locality — exact Finset form, `prop:run_length_locality`)**:
the set of token indices where `decompose s` and `decompose t` differ equals
`{ min(i, r + 1 - i) : i ∈ D }` where `D = { i ∈ [1, r] : m_i ≠ m'_i }`. -/
theorem run_length_locality_finset {s t : List α} (hs : s ≠ [])
    (hskel : (rle s).map Run.symbol = (rle t).map Run.symbol) :
    (Finset.range (decompose s).length).filter (fun d =>
      (decompose s)[d]? ≠ (decompose t)[d]?) =
    ((Finset.Icc 1 (numRuns s)).filter (fun i =>
      (rle s)[i - 1]?.map Run.len ≠ (rle t)[i - 1]?.map Run.len)).image
      (fun i => min i (numRuns s + 1 - i)) := by
  have hr_eq : (rle s).length = (rle t).length := by
    have := congrArg List.length hskel; simpa using this
  have hnr_eq : numRuns s = numRuns t := hr_eq
  have ht : t ≠ [] := by
    intro h; rw [h, numRuns_nil] at hnr_eq
    exact absurd hnr_eq (Nat.ne_of_gt (numRuns_pos hs))
  have hlen_s := length_decompose_eq_one_add_ceil_half_numRuns hs
  have hlen_t := length_decompose_eq_one_add_ceil_half_numRuns ht
  ext d
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨hd_lt, hne⟩
    cases d with
    | zero =>
      exfalso
      have h0s : (decompose s)[0]? = some BilateralToken.sentinelNonTerminal := by
        rw [decompose_of_ne_nil hs]; rfl
      have h0t : (decompose t)[0]? = some BilateralToken.sentinelNonTerminal := by
        rw [decompose_of_ne_nil ht]; rfl
      exact hne (h0s.trans h0t.symm)
    | succ d' =>
      have hd1 : 1 ≤ d' + 1 := by omega
      have hd2 : d' + 1 ≤ (numRuns s + 1) / 2 := by omega
      have hne' : (decompose s)[d' + 1]'(by omega) ≠
          (decompose t)[d' + 1]'(by omega) := by
        intro heq
        apply hne
        rw [List.getElem?_eq_getElem hd_lt, List.getElem?_eq_getElem (by omega), heq]
      obtain ⟨i, hi1, hi2, hlen_ne, hmin⟩ := (run_length_locality hs hskel hd1 hd2).mp hne'
      refine ⟨i, ⟨⟨hi1, hi2⟩, ?_⟩, hmin.symm⟩
      rw [List.getElem?_eq_getElem (by simp only [numRuns_eq_length_rle] at hi2; omega),
        List.getElem?_eq_getElem (by simp only [numRuns_eq_length_rle] at hi2 hnr_eq; omega)]
      simp [hlen_ne]
  · rintro ⟨i, ⟨⟨hi1, hi2⟩, hlen_ne⟩, rfl⟩
    have hd1 : 1 ≤ min i (numRuns s + 1 - i) := by omega
    have hd2 : min i (numRuns s + 1 - i) ≤ (numRuns s + 1) / 2 := by omega
    have hlt_s : min i (numRuns s + 1 - i) < (decompose s).length := by omega
    have hlt_t : min i (numRuns s + 1 - i) < (decompose t).length := by omega
    refine ⟨hlt_s, ?_⟩
    rw [List.getElem?_eq_getElem hlt_s, List.getElem?_eq_getElem hlt_t]
    intro heq
    have htok := Option.some.inj heq
    have hlen_ne' : ((rle s)[i - 1]'(by simp only [numRuns_eq_length_rle] at hi2; omega)).len ≠
        ((rle t)[i - 1]'(by simp only [numRuns_eq_length_rle] at hi2 hnr_eq; omega)).len := by
      rw [List.getElem?_eq_getElem (by simp only [numRuns_eq_length_rle] at hi2; omega),
        List.getElem?_eq_getElem (by
            simp only [numRuns_eq_length_rle] at hi2 hnr_eq; omega)] at hlen_ne
      simpa using hlen_ne
    exact (run_length_locality hs hskel hd1 hd2).mpr ⟨i, hi1, hi2, hlen_ne', rfl⟩ htok

/-- **Proposition 6.8 (Single-run edit locality, `cor:single_run_locality`)**:
changing a single run length `m_{i₀}` rewrites exactly one content token, at depth
`min(i₀, r + 1 - i₀)`. -/
theorem single_run_locality {s t : List α} (hs : s ≠ [])
    (hskel : (rle s).map Run.symbol = (rle t).map Run.symbol)
    {i₀ : ℕ} (hi1 : 1 ≤ i₀) (hi2 : i₀ ≤ numRuns s)
    (hdiff : ∀ i, 1 ≤ i → i ≤ numRuns s →
      ((rle s)[i - 1]?.map Run.len ≠ (rle t)[i - 1]?.map Run.len ↔ i = i₀)) :
    (Finset.range (decompose s).length).filter (fun d =>
      (decompose s)[d]? ≠ (decompose t)[d]?) =
      {min i₀ (numRuns s + 1 - i₀)} := by
  rw [run_length_locality_finset hs hskel]
  have hfilt : (Finset.Icc 1 (numRuns s)).filter (fun i =>
      (rle s)[i - 1]?.map Run.len ≠ (rle t)[i - 1]?.map Run.len) = {i₀} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h1, h2⟩, hne⟩
      exact (hdiff i h1 h2).mp hne
    · intro hi_eq
      subst hi_eq
      exact ⟨⟨hi1, hi2⟩, (hdiff i hi1 hi2).mpr rfl⟩
  rw [hfilt, Finset.image_singleton]

/-! #### Character-level edit stability (`main.tex:904-909`) -/

/-- Step recurrence for `numRuns`: prepending `a` to `b :: t` increases `numRuns` by `1` iff
`a ≠ b`. -/
theorem numRuns_cons_cons (a b : α) (t : List α) :
    numRuns (a :: b :: t) = numRuns (b :: t) + if a = b then 0 else 1 := by
  obtain ⟨m, rest, hr, _⟩ := rle_cons_head_symbol b t
  simp only [numRuns_eq_length_rle]
  conv_lhs => rw [rle_cons_eq]
  rw [hr]
  dsimp only
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, List.length_cons, Nat.add_zero]
  · have hba : b ≠ a := Ne.symm hab
    simp only [hab, hba, ↓reduceIte, List.length_cons]

/-- Number of runs of `u ++ v` differs from `numRuns u + numRuns v` by `0` or `1` (merging at
most one boundary run). -/
theorem numRuns_append (u v : List α) :
    numRuns (u ++ v) =
      numRuns u + numRuns v -
        if ∃ a, u.getLast? = some a ∧ v.head? = some a then 1 else 0 := by
  induction u with
  | nil => simp
  | cons a u' ih =>
    cases u' with
    | nil =>
      cases v with
      | nil => simp
      | cons b v' =>
        simp only [List.singleton_append, numRuns_cons_cons, numRuns_singleton,
          List.getLast?_singleton, List.head?_cons, Option.some.injEq]
        by_cases hab : a = b
        · subst hab
          simp
        · have hnex : ¬ ∃ x, a = x ∧ b = x := by rintro ⟨x, rfl, h⟩; exact hab h.symm
          simp [hab, hnex]
          omega
    | cons b u'' =>
      have hne : b :: u'' ≠ [] := List.cons_ne_nil b u''
      simp only [List.cons_append, numRuns_cons_cons, List.getLast?_cons_of_ne_nil hne] at ih ⊢
      rw [ih]
      have hpos_v : (if ∃ x, (b :: u'').getLast? = some x ∧ v.head? = some x then 1 else 0) ≤
          numRuns (b :: u'') + numRuns v := by
        split_ifs
        · have := numRuns_pos hne; omega
        · omega
      omega

/-- **Character-level insertion/deletion stability (`main.tex:904-909`)**:
inserting (or deleting) a single character changes `numRuns` by at most `2`. -/
theorem numRuns_insert_diff_le_two (u v : List α) (a : α) :
    |(numRuns (u ++ [a] ++ v) : ℤ) - (numRuns (u ++ v) : ℤ)| ≤ 2 := by
  have h1 := numRuns_append (u ++ [a]) v
  have h2 := numRuns_append u [a]
  have h3 := numRuns_append u v
  have hpos_a : numRuns [a] = 1 := rfl
  have hle_uv : (if ∃ x, u.getLast? = some x ∧ v.head? = some x then 1 else 0) ≤
      numRuns u + numRuns v := by
    split_ifs with h
    · rcases h with ⟨x, hu, _⟩
      have hune : u ≠ [] := by intro h0; subst h0; simp at hu
      have := numRuns_pos hune; omega
    · omega
  have hle_uav : (if ∃ x, (u ++ [a]).getLast? = some x ∧ v.head? = some x then 1 else 0) ≤
      numRuns (u ++ [a]) + numRuns v := by
    split_ifs with h
    · have hne : u ++ [a] ≠ [] := by simp
      have := numRuns_pos hne; omega
    · omega
  rw [h1, h2, h3, hpos_a]
  have hsub1 : (if ∃ x, (u ++ [a]).getLast? = some x ∧ v.head? = some x then 1 else 0) ≤
      numRuns u + 1 - (if ∃ x, u.getLast? = some x ∧ [a].head? = some x then 1 else 0) +
        numRuns v := by
    rwa [h2, hpos_a] at hle_uav
  rw [abs_le]
  split_ifs at hle_uv hsub1 ⊢ <;> omega

/-- **Character-level insertion/deletion token-count stability (`main.tex:904-909`)**:
inserting or deleting one character changes `|ℱ(s)|` by at most `1`. -/
theorem length_decompose_insert_diff_le_one (u v : List α) (a : α) :
    |((decompose (u ++ [a] ++ v)).length : ℤ) - ((decompose (u ++ v)).length : ℤ)| ≤ 1 := by
  have hne1 : u ++ [a] ++ v ≠ [] := by simp
  rw [length_decompose_eq_one_add_ceil_half_numRuns hne1]
  by_cases hne2 : u ++ v = []
  · have hu : u = [] := (List.append_eq_nil_iff.mp hne2).1
    have hv : v = [] := (List.append_eq_nil_iff.mp hne2).2
    subst hu; subst hv
    rw [abs_le]
    simp
  · rw [length_decompose_eq_one_add_ceil_half_numRuns hne2, abs_le]
    have hr := abs_le.mp (numRuns_insert_diff_le_two u v a)
    omega

/-- **Character-level substitution stability (`main.tex:904-909`)**:
substituting one character changes `numRuns` by at most `2`. -/
theorem numRuns_subst_diff_le_two (u v : List α) (a b : α) :
    |(numRuns (u ++ [a] ++ v) : ℤ) - (numRuns (u ++ [b] ++ v) : ℤ)| ≤ 2 := by
  have h1 := numRuns_append (u ++ [a]) v
  have h2 := numRuns_append u [a]
  have h3 := numRuns_append (u ++ [b]) v
  have h4 := numRuns_append u [b]
  have hpos_a : numRuns [a] = 1 := rfl
  have hpos_b : numRuns [b] = 1 := rfl
  have hle_a : (if ∃ x, (u ++ [a]).getLast? = some x ∧ v.head? = some x then 1 else 0) ≤
      numRuns (u ++ [a]) + numRuns v := by
    split_ifs
    · have := numRuns_pos (by simp : u ++ [a] ≠ []); omega
    · omega
  have hle_b : (if ∃ x, (u ++ [b]).getLast? = some x ∧ v.head? = some x then 1 else 0) ≤
      numRuns (u ++ [b]) + numRuns v := by
    split_ifs
    · have := numRuns_pos (by simp : u ++ [b] ≠ []); omega
    · omega
  rw [h2, hpos_a] at hle_a
  rw [h4, hpos_b] at hle_b
  rw [h1, h2, h3, h4, hpos_a, hpos_b, abs_le]
  split_ifs at hle_a hle_b ⊢ <;> omega

/-- **Character-level substitution token-count stability (`main.tex:904-909`)**:
substituting a single character changes `|ℱ(s)|` by at most `1`. -/
theorem length_decompose_subst_diff_le_one (u v : List α) (a b : α) :
    |((decompose (u ++ [a] ++ v)).length : ℤ) - ((decompose (u ++ [b] ++ v)).length : ℤ)| ≤ 1 := by
  have hne1 : u ++ [a] ++ v ≠ [] := by simp
  have hne2 : u ++ [b] ++ v ≠ [] := by simp
  rw [length_decompose_eq_one_add_ceil_half_numRuns hne1,
    length_decompose_eq_one_add_ceil_half_numRuns hne2, abs_le]
  have hr := abs_le.mp (numRuns_subst_diff_le_two u v a b)
  omega

end EditLocality

end Papers.arxiv_2604_26190

end
