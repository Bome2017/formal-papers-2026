module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Shibata, Mitsuru Funakoshi, Takuya
   Mieno, Masakazu Ishihata, Yuto Nakashima, Shunsuke Inenaga, Hideo Bannai, Masayuki Takeda,
   "Online Computation of Palindromes and Suffix Trees on Tries", arXiv:2601.16485,
   https://arxiv.org/abs/2601.16485. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_16485.EertreeDefs

/-!
# EERTREE Basic, Quick-Link, and Direct-Link Combinatorics (Section 4.1)

This module proves the traversal bounds, counterexamples, and support bounds underlying the three
online EERTREE algorithms in Section 4.1 of `arXiv:2601.16485`:

- **Basic algorithm** (`ssse:basic`, `main.tex:812-826`): `basicFindParent` correctness and exact
  `Ω(m²)` worst-case lower bound (`basic_algorithm_quadratic_lower_bound`) on
  `{a, ..., a^m} ∪ {a^m b₁, ..., a^m b_m}`.
- **Quick-link algorithm** (`ssse:quicklink`, `main.tex:828-876`): `eertreeQlink_recurrence`
  (correcting the minor `main.tex:859` typo `slink(qlink(x))` → `qlink(slink(x))`),
  `qlinkFindParent` correctness, repaired `O(log |p|)` hop bound (`qlinkFindParent_steps_le_log`:
  `≤ 2 * Nat.log 2 p.length + 4`), and concrete `Ω(log h)` counterexample over `Fin 3`
  (`qlink_min_log_sigma_counterexample`, refuting `O(min(log h, σ))` at `main.tex:846-848`).
- **Direct-link support bound** (`card_dlink_support_le_min`, for Theorem 3 & Corollary 3):
  proves `#{c : α | eertreeDlink (some p) c ≠ none} ≤ min (4 * Nat.log 2 p.length + 5) σ`.
-/

public section

namespace Papers.arxiv_2601_16485

section BasicAndQuickLink

variable {α : Type*} [DecidableEq α]

/-- **Basic algorithm** (`ssse:basic`, `main.tex:812-826`): follows `slink` one step at a time,
returning `(eertreeDlink x c, steps)`. -/
@[expose] def basicFindParent : EertreeNode α → α → EertreeNode α × ℕ
  | none, _ => (none, 0)
  | some [], _ => (none, 0)
  | some (a :: rest), c =>
    if slinkPrecChar (some (a :: rest)) = some c then (some (lps rest), 1)
    else
      let (res, steps) := basicFindParent (some (lps rest)) c
      (res, steps + 1)
termination_by x _ => match x with | none => 0 | some p => p.length
decreasing_by
  have := (lps_isSuffix rest).length_le
  simp only [List.length_cons]
  omega

/-- Exact correctness of `basicFindParent`. -/
theorem basicFindParent_fst (x : EertreeNode α) (c : α) :
    (basicFindParent x c).1 = eertreeDlink x c := by
  cases x with
  | none => simp [basicFindParent.eq_def]
  | some p =>
    generalize hn : p.length = n
    induction n using Nat.strong_induction_on generalizing p with
    | ind n ih =>
      cases p with
      | nil => simp [basicFindParent.eq_def]
      | cons a rest =>
        rw [basicFindParent.eq_def, eertreeDlink_eq]
        dsimp only
        split_ifs
        · rfl
        · have hlt : (lps rest).length < n := by
            have := (lps_isSuffix rest).length_le
            simp only [List.length_cons] at hn
            omega
          exact ih (lps rest).length hlt (lps rest) rfl

/-- Helper: `lps (List.replicate n a) = List.replicate n a`. -/
private theorem lps_replicate (n : ℕ) (a : α) :
    lps (List.replicate n a) = List.replicate n a :=
  lps_of_palindrome (palindrome_of_rev List.reverse_replicate)

/-- Helper: on `a^n` with `c ≠ a`, `basicFindParent` takes exactly `n` suffix-link steps. -/
theorem basicFindParent_replicate_steps (n : ℕ) {a c : α} (hne : a ≠ c) :
    (basicFindParent (some (List.replicate n a)) c).2 = n := by
  induction n with
  | zero => simp only [List.replicate_zero, basicFindParent.eq_def]
  | succ k ih =>
    rw [List.replicate_succ, basicFindParent.eq_def]
    dsimp only
    have hpc : slinkPrecChar (some (a :: List.replicate k a)) = some a := by
      have hlt : (List.replicate k a).length < (a :: List.replicate k a).length := by
        simp only [List.length_cons, List.length_replicate]
        exact Nat.lt_succ_self _
      rw [slinkPrecChar_some_cons, lps_replicate, precChar_of_lt hlt]
      simp
    have hneq : slinkPrecChar (some (a :: List.replicate k a)) ≠ some c := by
      rw [hpc]
      exact fun h ↦ hne (Option.some.inj h)
    rw [ite_eq_right hneq, lps_replicate]
    dsimp only
    rw [ih]

/-- Helper: summing `k` copies of `m` yields `k * m`. -/
private theorem sum_replicate_nat (k m : ℕ) : (List.replicate k m).sum = k * m := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.sum_cons, ih, Nat.succ_mul]
    omega

/-- **Worst-case `Ω(m²)` Lower Bound for the Basic Algorithm (`ssse:basic`, `main.tex:821-826`)**:
on the trie `{a, aa, ..., a^m}` extended by `m` leaves `a^m · b_i` (`b_i ≠ a`), each of the `m`
leaf insertions traverses `m` suffix links starting from `LPS(a^m) = a^m`, giving total traversal
cost `m²`. -/
theorem basic_algorithm_quadratic_lower_bound (m : ℕ) (a : α) (bs : List α)
    (hlen : bs.length = m) (hdisj : ∀ b ∈ bs, a ≠ b) :
    (bs.map fun b ↦ (basicFindParent (some (lps (List.replicate m a))) b).2).sum = m * m := by
  rw [lps_replicate]
  have hmap : (bs.map fun b ↦ (basicFindParent (some (List.replicate m a)) b).2) =
      List.replicate bs.length m := by
    apply List.ext_getElem (by simp)
    intro i hi _
    have hi' : i < bs.length := by simpa using hi
    simp only [List.getElem_map, List.getElem_replicate]
    exact basicFindParent_replicate_steps m (hdisj (bs[i]'hi') (List.getElem_mem hi'))
  rw [hmap, sum_replicate_nat, hlen]

/-- **Quick link** `qlink(x)` (`main.tex:785-787, 791-792, 856-860`), defined via the corrected
`O(1)` recurrence (`qlink(slink(x))`, fixing the `main.tex:859` typo `slink(qlink(x))`):
if `slinkPrecChar (slink x) = slinkPrecChar x` then `qlink (slink x)` else `slink (slink x)`. -/
@[expose] def eertreeQlink : EertreeNode α → EertreeNode α
  | none => none
  | some [] => none
  | some (a :: rest) =>
    if slinkPrecChar (some (lps rest)) = slinkPrecChar (some (a :: rest)) then
      eertreeQlink (some (lps rest))
    else
      eertreeSlink (some (lps rest))
termination_by x => match x with | none => 0 | some p => p.length
decreasing_by
  have := (lps_isSuffix rest).length_le
  simp only [List.length_cons]
  omega

/-- Quick link of `⊥` (`none`) is `none`. -/
@[simp] theorem eertreeQlink_none : eertreeQlink (none : EertreeNode α) = none := by
  simp [eertreeQlink.eq_def]

/-- Quick link of `ε` (`some []`) is `none`. -/
@[simp] theorem eertreeQlink_some_nil : eertreeQlink (some ([] : List α)) = none := by
  simp [eertreeQlink.eq_def]

/-- **Corrected `O(1)` Quick-Link Recurrence** (`main.tex:859`):
`qlink(x) = if slinkPrecChar (slink x) = slinkPrecChar x then qlink (slink x) else slink (slink x)`.
(Corrects the minor typo `slink(qlink(x))` at `main.tex:859`.) -/
theorem eertreeQlink_recurrence (x : EertreeNode α) :
    eertreeQlink x =
      if slinkPrecChar (eertreeSlink x) = slinkPrecChar x then
        eertreeQlink (eertreeSlink x)
      else
        eertreeSlink (eertreeSlink x) := by
  cases x with
  | none => simp
  | some p =>
    cases p with
    | nil => simp
    | cons a rest =>
      rw [eertreeQlink.eq_def]
      rfl

/-- Stored character preceding `qlink(x)` inside `x` (`main.tex:842-843`), computed in `O(1)` from
`slink(x)`. -/
@[expose] def qlinkPrecChar : EertreeNode α → Option α
  | none => none
  | some [] => none
  | some (a :: rest) =>
    if slinkPrecChar (some (lps rest)) = slinkPrecChar (some (a :: rest)) then
      qlinkPrecChar (some (lps rest))
    else
      slinkPrecChar (some (lps rest))
termination_by x => match x with | none => 0 | some p => p.length
decreasing_by
  have := (lps_isSuffix rest).length_le
  simp only [List.length_cons]
  omega

/-- `qlinkPrecChar` at `⊥` (`none`) is `none`. -/
@[simp] theorem qlinkPrecChar_none : qlinkPrecChar (none : EertreeNode α) = none := by
  simp [qlinkPrecChar.eq_def]

/-- `qlinkPrecChar` at `ε` (`some []`) is `none`. -/
@[simp] theorem qlinkPrecChar_some_nil : qlinkPrecChar (some ([] : List α)) = none := by
  simp [qlinkPrecChar.eq_def]

/-- `O(1)` recurrence for `qlinkPrecChar x`. -/
theorem qlinkPrecChar_recurrence (x : EertreeNode α) :
    qlinkPrecChar x =
      if slinkPrecChar (eertreeSlink x) = slinkPrecChar x then
        qlinkPrecChar (eertreeSlink x)
      else
        slinkPrecChar (eertreeSlink x) := by
  cases x with
  | none => simp
  | some p =>
    cases p with
    | nil => simp
    | cons a rest =>
      rw [qlinkPrecChar.eq_def]
      rfl

/-- Exact semantic characterization of `eertreeQlink` and `qlinkPrecChar` (`main.tex:785-787`). -/
theorem eertreeQlink_spec :
    ∀ n (p : List α), p.length = n → p.Palindrome → p ≠ [] →
      match eertreeQlink (some p) with
      | none =>
        qlinkPrecChar (some p) = none ∧
        ∀ r, r.Palindrome → r <:+ p → r.length < p.length →
          precChar p p.length r.length = slinkPrecChar (some p)
      | some q =>
        q.Palindrome ∧ q <:+ p ∧ q.length < (lps p.tail).length ∧
        qlinkPrecChar (some p) = precChar p p.length q.length ∧
        precChar p p.length q.length ≠ slinkPrecChar (some p) ∧
        ∀ r, r.Palindrome → r <:+ p → r.length < p.length →
          precChar p p.length r.length ≠ slinkPrecChar (some p) → r.length ≤ q.length := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p hlen hp hne
    cases p with
    | nil => exact absurd rfl hne
    | cons a rest =>
      set s := lps rest
      have ⟨hspal, hssuf_rest, hsmax_rest⟩ := lps_spec rest
      have hssuf : s <:+ a :: rest := hssuf_rest.trans (List.suffix_cons a rest)
      have hslt : s.length < (a :: rest).length := by
        have hle_s : s.length ≤ rest.length := hssuf_rest.length_le
        simp only [List.length_cons]
        omega
      have hsmax : ∀ r, r.Palindrome → r <:+ a :: rest → r.length < (a :: rest).length →
          r.length ≤ s.length := fun r hr hru hrlt ↦
        hsmax_rest r hr (suffix_tail_of_suffix_lt hru hrlt)
      have hspc : slinkPrecChar (some (a :: rest)) =
          precChar (a :: rest) (a :: rest).length s.length := rfl
      rw [eertreeQlink_recurrence, qlinkPrecChar_recurrence]
      have hs_slink : eertreeSlink (some (a :: rest)) = some s := rfl
      rw [hs_slink]
      by_cases hsame : slinkPrecChar (some s) = slinkPrecChar (some (a :: rest))
      · have hsne : s ≠ [] := by
          intro h0
          rw [h0] at hsame
          obtain ⟨b, hb⟩ := slinkPrecChar_isSome (List.cons_ne_nil a rest)
          rw [hb] at hsame
          cases hsame
        have hih := ih s.length (by omega) s rfl hspal hsne
        rw [ite_eq_left hsame, ite_eq_left hsame]
        cases hq : eertreeQlink (some s) with
        | none =>
          rw [hq] at hih
          dsimp only
          refine ⟨hih.1, fun r hr hru hrlt ↦ ?_⟩
          have hrle := hsmax r hr hru hrlt
          rcases eq_or_lt_of_le hrle with heq | hlt_s
          · rw [heq, hspc]
          · rw [precChar_of_suffix hssuf hlt_s,
              hih.2 r hr (suffix_of_suffix_le hru hssuf hrle) hlt_s, hsame]
        | some q =>
          rw [hq] at hih
          dsimp only
          obtain ⟨hqpal, hqs, hqlts, hqpc_s, hqne_s, hqmax_s⟩ := hih
          have hqlt_s : q.length < s.length := lt_trans hqlts (by
            cases hs_eq : s with
            | nil => exact absurd hs_eq hsne
            | cons x xs =>
              have := (lps_isSuffix xs).length_le
              simp only [List.tail_cons, List.length_cons]
              omega)
          refine ⟨hqpal, hqs.trans hssuf, hqlt_s,
            hqpc_s.trans (precChar_of_suffix hssuf hqlt_s).symm,
            by rw [precChar_of_suffix hssuf hqlt_s, ← hsame]; exact hqne_s,
            fun r hr hru hrlt hrne ↦ ?_⟩
          have hrle := hsmax r hr hru hrlt
          have hrlt_s : r.length < s.length := by
            rcases eq_or_lt_of_le hrle with heq | hlt
            · rw [heq] at hrne
              exact absurd hspc.symm hrne
            · exact hlt
          exact hqmax_s r hr (suffix_of_suffix_le hru hssuf hrle) hrlt_s (by
            rwa [← precChar_of_suffix hssuf hrlt_s, hsame])
      · rw [ite_eq_right hsame, ite_eq_right hsame]
        cases hs_cases : s with
        | nil =>
          simp only [eertreeSlink_some_nil, slinkPrecChar_some_nil]
          refine ⟨trivial, fun r hr hru hrlt ↦ ?_⟩
          have hrle := hsmax r hr hru hrlt
          rw [hs_cases, List.length_nil] at hrle
          have hr0 : r.length = 0 := by omega
          rw [hr0]
          change precChar (a :: rest) (a :: rest).length 0 =
            precChar (a :: rest) (a :: rest).length s.length
          rw [hs_cases]
          rfl
        | cons x xs =>
          obtain ⟨q, hq_eq, hqpal, hqs, hqlt, hqmax⟩ :=
            eertreeSlink_spec (List.cons_ne_nil x xs)
          have hq_len_eq : q = lps xs := Option.some.inj hq_eq.symm
          rw [hq_eq]
          dsimp only
          have hssuf' : x :: xs <:+ a :: rest := hs_cases ▸ hssuf
          have hqpc_eq : slinkPrecChar (some (x :: xs)) =
              precChar (a :: rest) (a :: rest).length q.length := by
            rw [hq_len_eq]
            exact (precChar_of_suffix hssuf' (hq_len_eq ▸ hqlt)).symm
          have hqlt_tail : q.length < (lps (a :: rest).tail).length := by
            change q.length < s.length
            rw [hs_cases]
            exact hqlt
          refine ⟨hqpal, hqs.trans hssuf', hqlt_tail, hqpc_eq,
            by rw [← hqpc_eq, ← hs_cases]; exact hsame,
            fun r hr hru hrlt hrne ↦ ?_⟩
          have hrle := hsmax r hr hru hrlt
          have hrlt_s : r.length < (x :: xs).length := by
            rw [hs_cases] at hrle
            rcases eq_or_lt_of_le hrle with heq | hlt
            · rw [heq, ← hs_cases] at hrne
              exact absurd hspc.symm hrne
            · exact hlt
          exact hqmax r hr (hs_cases ▸ suffix_of_suffix_le hru hssuf hrle) hrlt_s

/-- Unconditional strict length decrease of `eertreeQlink` on non-empty lists (for termination of
`qlinkFindParent`). -/
theorem eertreeQlink_length_lt :
    ∀ n (p : List α), p.length = n → p ≠ [] →
      (match eertreeQlink (some p) with | none => 0 | some q => q.length) < p.length := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p hlen hne
    cases p with
    | nil => exact absurd rfl hne
    | cons a rest =>
      rw [eertreeQlink_recurrence]
      change (match if slinkPrecChar (some (lps rest)) = slinkPrecChar (some (a :: rest)) then
          eertreeQlink (some (lps rest)) else eertreeSlink (some (lps rest)) with
        | none => 0 | some q => q.length) < (a :: rest).length
      have hs_lt : (lps rest).length < (a :: rest).length := by
        have := (lps_isSuffix rest).length_le
        simp only [List.length_cons]
        omega
      split_ifs with hsame
      · cases hs0 : lps rest with
        | nil => simp [eertreeQlink.eq_def]
        | cons x xs =>
          have h1 := ih (x :: xs).length (by rw [← hs0]; omega) (x :: xs) rfl
            (List.cons_ne_nil x xs)
          exact lt_trans h1 (by rw [← hs0]; exact hs_lt)
      · cases hs0 : lps rest with
        | nil => simp
        | cons x xs =>
          simp only [eertreeSlink_some_cons]
          have h2 : (lps xs).length < (x :: xs).length := by
            have := (lps_isSuffix xs).length_le
            simp only [List.length_cons]
            omega
          rw [← hs0] at h2
          exact lt_trans h2 hs_lt

/-- **Quick-link parent search** (`ssse:quicklink`, `main.tex:838-848`): follows `qlink` to compute
`eertreeDlink x c` and returns `(result, numHops)`. -/
@[expose] def qlinkFindParent : EertreeNode α → α → EertreeNode α × ℕ
  | none, _ => (none, 0)
  | some [], _ => (none, 0)
  | some (a :: rest), c =>
    if slinkPrecChar (some (a :: rest)) = some c then (eertreeSlink (some (a :: rest)), 1)
    else if qlinkPrecChar (some (a :: rest)) = some c then (eertreeQlink (some (a :: rest)), 1)
    else
      let (res, steps) := qlinkFindParent (eertreeQlink (some (a :: rest))) c
      (res, steps + 1)
termination_by x _ => match x with | none => 0 | some p => p.length
decreasing_by
  exact eertreeQlink_length_lt (a :: rest).length (a :: rest) rfl (List.cons_ne_nil a rest)

/-- `qlinkFindParent` at `⊥` (`none`) is `(none, 0)`. -/
@[simp] theorem qlinkFindParent_none (c : α) :
    qlinkFindParent (none : EertreeNode α) c = (none, 0) := by
  simp [qlinkFindParent.eq_def]

/-- `qlinkFindParent` at `ε` (`some []`) is `(none, 0)`. -/
@[simp] theorem qlinkFindParent_some_nil (c : α) :
    qlinkFindParent (some ([] : List α)) c = (none, 0) := by
  simp [qlinkFindParent.eq_def]

/-- Step equation of `qlinkFindParent` on a non-empty palindrome. -/
theorem qlinkFindParent_some_cons (a : α) (rest : List α) (c : α) :
    qlinkFindParent (some (a :: rest)) c =
      if slinkPrecChar (some (a :: rest)) = some c then (eertreeSlink (some (a :: rest)), 1)
      else if qlinkPrecChar (some (a :: rest)) = some c then (eertreeQlink (some (a :: rest)), 1)
      else
        let (res, steps) := qlinkFindParent (eertreeQlink (some (a :: rest))) c
        (res, steps + 1) := by
  rw [qlinkFindParent.eq_def]

/-- Exact correctness of `qlinkFindParent`: for any valid EERTREE node `x` and character `c`,
`(qlinkFindParent x c).1 = eertreeDlink x c`. -/
theorem qlinkFindParent_fst {x : EertreeNode α} (hx : x.IsValid) (c : α) :
    (qlinkFindParent x c).1 = eertreeDlink x c := by
  cases x with
  | none => simp
  | some p =>
    generalize hn : p.length = n
    induction n using Nat.strong_induction_on generalizing p with
    | ind n ih =>
      cases p with
      | nil => simp
      | cons a rest =>
        rw [qlinkFindParent.eq_def]
        dsimp only
        by_cases h1 : slinkPrecChar (some (a :: rest)) = some c
        · rw [ite_eq_left h1, eertreeDlink_eq, ite_eq_left h1]
        · rw [ite_eq_right h1]
          have hqspec := eertreeQlink_spec (a :: rest).length (a :: rest) rfl hx
            (List.cons_ne_nil a rest)
          have hdspec := eertreeDlink_spec (a :: rest).length (a :: rest) rfl hx c
          cases hql : eertreeQlink (some (a :: rest)) with
          | none =>
            rw [hql] at hqspec
            have hqpc_none : qlinkPrecChar (some (a :: rest)) ≠ some c := by
              rw [hqspec.1]
              simp
            rw [ite_eq_right hqpc_none]
            dsimp only
            rw [qlinkFindParent.eq_def]
            cases hd : eertreeDlink (some (a :: rest)) c with
            | none => rfl
            | some d =>
              rw [hd] at hdspec
              have hbad := hqspec.2 d hdspec.1 hdspec.2.1 hdspec.2.2.1
              exact absurd (hbad.symm.trans hdspec.2.2.2.1) h1
          | some q =>
            rw [hql] at hqspec
            obtain ⟨hqpal, hqsuf, hqlt_s, hqpc_eq, _, hqmax⟩ := hqspec
            have hqlt : q.length < (a :: rest).length := by
              have := (lps_isSuffix rest).length_le
              simp only [List.tail_cons, List.length_cons] at hqlt_s ⊢
              omega
            by_cases h2 : qlinkPrecChar (some (a :: rest)) = some c
            · rw [ite_eq_left h2]
              have hqpc_c : precChar (a :: rest) (a :: rest).length q.length = some c :=
                hqpc_eq.symm.trans h2
              cases hd : eertreeDlink (some (a :: rest)) c with
              | none =>
                rw [hd] at hdspec
                exact absurd hqpc_c (hdspec q hqpal hqsuf hqlt)
              | some d =>
                rw [hd] at hdspec
                obtain ⟨hdpal, hdsuf, hdlt, hdpc, hdmax⟩ := hdspec
                have hle1 : q.length ≤ d.length := hdmax q hqpal hqsuf hqlt hqpc_c
                have hle2 : d.length ≤ q.length :=
                  hqmax d hdpal hdsuf hdlt (by rw [hdpc]; exact Ne.symm h1)
                exact congrArg some (eq_of_suffix_length_eq hqsuf hdsuf (le_antisymm hle1 hle2))
            · rw [ite_eq_right h2]
              dsimp only
              rw [ih q.length (by omega) q hqpal rfl]
              have hdq := eertreeDlink_spec q.length q rfl hqpal c
              have hsub_q : ∀ r, r.Palindrome → r <:+ a :: rest → r.length < (a :: rest).length →
                  precChar (a :: rest) (a :: rest).length r.length = some c →
                  r <:+ q ∧ r.length < q.length ∧ precChar q q.length r.length = some c := by
                intro r hr hru hrlt hrc
                have hrle : r.length ≤ q.length :=
                  hqmax r hr hru hrlt (by rw [hrc]; exact Ne.symm h1)
                have hrne : r.length ≠ q.length := by
                  intro heq
                  rw [heq] at hrc
                  exact h2 (hqpc_eq.trans hrc)
                have hrlt_q : r.length < q.length := by omega
                exact ⟨suffix_of_suffix_le hru hqsuf hrle, hrlt_q,
                  (precChar_of_suffix hqsuf hrlt_q).symm.trans hrc⟩
              cases hd1 : eertreeDlink (some q) c with
              | none =>
                rw [hd1] at hdq
                cases hd2 : eertreeDlink (some (a :: rest)) c with
                | none => rfl
                | some d =>
                  rw [hd2] at hdspec
                  obtain ⟨hds, hdl, hdc⟩ :=
                    hsub_q d hdspec.1 hdspec.2.1 hdspec.2.2.1 hdspec.2.2.2.1
                  exact absurd hdc (hdq d hdspec.1 hds hdl)
              | some d1 =>
                rw [hd1] at hdq
                obtain ⟨hd1pal, hd1s, hd1lt, hd1c, hd1max⟩ := hdq
                cases hd2 : eertreeDlink (some (a :: rest)) c with
                | none =>
                  rw [hd2] at hdspec
                  exact absurd ((precChar_of_suffix hqsuf hd1lt).trans hd1c)
                    (hdspec d1 hd1pal (hd1s.trans hqsuf) (lt_trans hd1lt hqlt))
                | some d2 =>
                  rw [hd2] at hdspec
                  obtain ⟨hd2pal, hd2s, hd2lt, hd2c, hd2max⟩ := hdspec
                  obtain ⟨hd2sq, hd2ltq, hd2cq⟩ := hsub_q d2 hd2pal hd2s hd2lt hd2c
                  have hle1 : d1.length ≤ d2.length :=
                    hd2max d1 hd1pal (hd1s.trans hqsuf) (lt_trans hd1lt hqlt)
                      ((precChar_of_suffix hqsuf hd1lt).trans hd1c)
                  have hle2 : d2.length ≤ d1.length := hd1max d2 hd2pal hd2sq hd2ltq hd2cq
                  exact congrArg some
                    (eq_of_suffix_length_eq (hd1s.trans hqsuf) hd2s (le_antisymm hle1 hle2))

/-- Helper: in a flattened pairwise-strictly-increasing list of blocks, every element of an earlier
block is strictly less than every element of a later block. -/
private theorem lt_of_mem_flatten_pairwise {Ls : List (List ℕ)} (hLs : Ls.flatten.Pairwise (· < ·))
    {u v : ℕ} (hu : u < Ls.length) (hv : v < Ls.length) (huv : u < v)
    {a b : ℕ} (ha : a ∈ Ls[u]) (hb : b ∈ Ls[v]) : a < b := by
  induction Ls generalizing u v with
  | nil => simp at hu
  | cons L rest ih =>
    rw [List.flatten_cons, List.pairwise_append] at hLs
    cases u with
    | zero =>
      cases v with
      | zero => omega
      | succ v' =>
        exact hLs.2.2 a ha b (List.mem_flatten.mpr
          ⟨rest[v']'(by simp at hv; omega), List.getElem_mem _, hb⟩)
    | succ u' =>
      cases v with
      | zero => omega
      | succ v' =>
        exact ih hLs.2.1 (by simp at hu; omega) (by simp at hv; omega) (by omega) ha hb

/-- Helper: if `x` lies in `maxPalEndLengths p p.length` with `g.start ≤ x ≤ q.length` and
`q.length ∈ g.toList` for `g ∈ maxPalGroups p p.length`, then `x ∈ g.toList`. -/
private theorem mem_group_of_between {p : List α} {g : APGroup}
    (hg : g ∈ maxPalGroups p p.length) {x qlen : ℕ}
    (hx : x ∈ maxPalEndLengths p p.length) (hq : qlen ∈ g.toList)
    (hlo : g.start ≤ x) (hhi : x ≤ qlen) : x ∈ g.toList := by
  have hflat := maxPalGroups_flatten p p.length
  have hpw := pairwise_lt_maxPalEndLengths p p.length
  have hx_flat : x ∈ ((maxPalGroups p p.length).map APGroup.toList).flatten := by
    rw [hflat]
    exact hx
  obtain ⟨xs, hxs, hxxs⟩ := List.mem_flatten.mp hx_flat
  obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hxs
  by_cases hgg : g' = g
  · rwa [hgg] at hxxs
  · exfalso
    have hpw_flat : (((maxPalGroups p p.length).map APGroup.toList).flatten).Pairwise (· < ·) := by
      rw [hflat]
      exact hpw
    obtain ⟨i, hi, hig⟩ := List.getElem_of_mem hg
    obtain ⟨j, hj, hjg⟩ := List.getElem_of_mem hg'
    have hij : i ≠ j := fun h ↦ hgg (by subst h; rw [← hjg, ← hig])
    obtain ⟨kq, hkq, _⟩ := APGroup.mem_toList_iff.mp hq
    have hst_mem : g.start ∈ g.toList := APGroup.mem_toList_iff.mpr ⟨0, by omega, by simp⟩
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have := lt_of_mem_flatten_pairwise hpw_flat (u := i) (v := j)
        (by simpa using hi) (by simpa using hj) hlt
        (by simpa [hig] using hq) (by simpa [hjg] using hxxs)
      omega
    · have := lt_of_mem_flatten_pairwise hpw_flat (u := j) (v := i)
        (by simpa using hj) (by simpa using hi) hgt
        (by simpa [hjg] using hxxs) (by simpa [hig] using hst_mem)
      omega

/-- Helper: every non-empty `qlink` jump from `q <:+ p` skips completely past the AP group of
`q.length` in `maxPalGroups p p.length`. -/
private theorem qlink_skips_ap_group {p q : List α} (hqpal : q.Palindrome)
    (hqsuf : q <:+ p) (hqne : q ≠ []) :
    match eertreeQlink (some q) with
    | none => True
    | some [] => True
    | some r =>
      ∀ g ∈ maxPalGroups p p.length, q.length ∈ g.toList → r.length < g.start := by
  have hqspec := eertreeQlink_spec q.length q rfl hqpal hqne
  cases hql : eertreeQlink (some q) with
  | none => trivial
  | some r =>
    cases r with
    | nil => trivial
    | cons b bs =>
      rw [hql] at hqspec
      obtain ⟨hrpal, hrsuf_q, hrlt_s, _, hrne_s, _⟩ := hqspec
      intro g hg hq_mem
      obtain ⟨k, hk, hq_eq⟩ := APGroup.mem_toList_iff.mp hq_mem
      have hr_lt_q : (b :: bs).length < q.length := by
        cases q with
        | nil => exact absurd rfl hqne
        | cons x xs =>
          have := (lps_isSuffix xs).length_le
          simp only [List.tail_cons, List.length_cons] at hrlt_s ⊢
          omega
      by_contra hge
      push Not at hge
      have hr_in_end : (b :: bs).length ∈ maxPalEndLengths p p.length := by
        rw [mem_maxPalEndLengths_iff, isMaxPalEnd_length_iff]
        have hsuf_p : (b :: bs) <:+ p := hrsuf_q.trans hqsuf
        have hdrop : p.drop (p.length - (b :: bs).length) = b :: bs :=
          (List.suffix_iff_eq_drop.mp hsuf_p).symm
        exact ⟨by simp, hsuf_p.length_le, by rwa [hdrop]⟩
      have hsub_r : (b :: bs).length ∈ g.toList :=
        mem_group_of_between hg hr_in_end hq_mem hge (le_of_lt hr_lt_q)
      obtain ⟨kr, hkr, hr_eq⟩ := APGroup.mem_toList_iff.mp hsub_r
      have hdiff_pos : 0 < g.diff := by
        by_contra h0
        have hd0 : g.diff = 0 := by omega
        rw [hd0] at hr_eq hq_eq
        simp at hr_eq hq_eq
        omega
      have hkr_lt : kr < k := by
        by_contra hle
        push Not at hle
        have := Nat.mul_le_mul_right g.diff hle
        omega
      have hkr_nonlast : kr + 1 < g.count := by omega
      set s := lps q.tail
      have hs_ge : g.start ≤ s.length := by omega
      have hs_lt_q : s.length < q.length := by
        cases q with
        | nil => exact absurd rfl hqne
        | cons x xs =>
          have := (lps_isSuffix xs).length_le
          simp only [s, List.tail_cons, List.length_cons]
          omega
      have hs_in_end : s.length ∈ maxPalEndLengths p p.length := by
        rw [mem_maxPalEndLengths_iff, isMaxPalEnd_length_iff]
        have hssuf_q : s <:+ q := by
          cases q with
          | nil => exact absurd rfl hqne
          | cons x xs => exact (lps_isSuffix xs).trans (List.suffix_cons x xs)
        have hssuf_p : s <:+ p := hssuf_q.trans hqsuf
        have hdrop : p.drop (p.length - s.length) = s := (List.suffix_iff_eq_drop.mp hssuf_p).symm
        have hspal : s.Palindrome := palindrome_lps q.tail
        exact ⟨by omega, hssuf_p.length_le, by rwa [hdrop]⟩
      have hsub_s : s.length ∈ g.toList :=
        mem_group_of_between hg hs_in_end hq_mem hs_ge (le_of_lt hs_lt_q)
      obtain ⟨ks, hks, hs_eq⟩ := APGroup.mem_toList_iff.mp hsub_s
      have hks_lt : ks < k := by
        by_contra hle
        push Not at hle
        have := Nat.mul_le_mul_right g.diff hle
        omega
      have hks_nonlast : ks + 1 < g.count := by omega
      have hpc_r := precChar_eq_of_mem_group_nonlast hg hkr_nonlast
      have hpc_s := precChar_eq_of_mem_group_nonlast hg hks_nonlast
      rw [hr_eq] at hpc_r
      rw [hs_eq] at hpc_s
      have hpc_eq_p : precChar p p.length (b :: bs).length = precChar p p.length s.length :=
        hpc_r.trans hpc_s.symm
      rw [precChar_of_suffix hqsuf hr_lt_q, precChar_of_suffix hqsuf hs_lt_q] at hpc_eq_p
      have hspc_q : slinkPrecChar (some q) = precChar q q.length s.length := by
        cases q with
        | nil => exact absurd rfl hqne
        | cons x xs => rfl
      exact hrne_s (hpc_eq_p.trans hspc_q.symm)

/-- **Repaired `O(log |p|)` Hop Bound for `qlinkFindParent`**:
for any palindrome `p` and character `c`, `qlinkFindParent (some p) c` takes at most
`(maxPalGroups p p.length).length + 2 ≤ 2 * Nat.log 2 p.length + 4` hops. -/
theorem qlinkFindParent_steps_le_log {p : List α} (hp : p.Palindrome) (c : α) :
    (qlinkFindParent (some p) c).2 ≤ 2 * Nat.log 2 p.length + 4 := by
  let μ : List α → ℕ := fun q ↦
    ((maxPalGroups p p.length).filter fun g ↦ decide (g.start ≤ q.length)).length
  have haux : ∀ n (q : List α), q.length = n → q.Palindrome → q <:+ p →
      (qlinkFindParent (some q) c).2 ≤ μ q + 2 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro q hlen hqpal hqsuf
      cases q with
      | nil => simp [qlinkFindParent.eq_def]
      | cons a rest =>
        rw [qlinkFindParent.eq_def]
        dsimp only
        split_ifs
        · omega
        · omega
        · dsimp only
          have hqspec := eertreeQlink_spec (a :: rest).length (a :: rest) rfl hqpal
            (List.cons_ne_nil a rest)
          cases hql : eertreeQlink (some (a :: rest)) with
          | none => simp [qlinkFindParent.eq_def]
          | some r =>
            cases r with
            | nil => simp [qlinkFindParent.eq_def]
            | cons b bs =>
              rw [hql] at hqspec
              obtain ⟨hrpal, hrsuf_q, hrlt_s, _⟩ := hqspec
              have hr_lt_q : (b :: bs).length < (a :: rest).length := by
                have := (lps_isSuffix rest).length_le
                simp only [List.tail_cons, List.length_cons] at hrlt_s ⊢
                omega
              have hskip := qlink_skips_ap_group hqpal hqsuf (List.cons_ne_nil a rest)
              rw [hql] at hskip
              have hq_in_end : (a :: rest).length ∈ maxPalEndLengths p p.length := by
                rw [mem_maxPalEndLengths_iff, isMaxPalEnd_length_iff]
                have hdrop : p.drop (p.length - (a :: rest).length) = a :: rest :=
                  (List.suffix_iff_eq_drop.mp hqsuf).symm
                exact ⟨by simp, hqsuf.length_le, by rwa [hdrop]⟩
              have hq_in_flat : (a :: rest).length ∈
                  ((maxPalGroups p p.length).map APGroup.toList).flatten := by
                rw [maxPalGroups_flatten]
                exact hq_in_end
              obtain ⟨xs, hxs, hqxs⟩ := List.mem_flatten.mp hq_in_flat
              obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hxs
              have hlt_g0 : (b :: bs).length < g0.start := hskip g0 hg0 hqxs
              have hg0_le_q : g0.start ≤ (a :: rest).length := by
                obtain ⟨_, _, hkeq⟩ := APGroup.mem_toList_iff.mp hqxs
                omega
              have hμ_lt : μ (b :: bs) < μ (a :: rest) := by
                have hfilt_lt : ∀ (L : List APGroup) (B A : ℕ), B ≤ A → g0 ∈ L →
                    B < g0.start → g0.start ≤ A →
                    (L.filter fun g ↦ decide (g.start ≤ B)).length <
                    (L.filter fun g ↦ decide (g.start ≤ A)).length := by
                  intro L B A hBA hmem hBg0 hg0A
                  have hsub_le : ∀ (M : List APGroup),
                      (M.filter fun g ↦ decide (g.start ≤ B)).length ≤
                      (M.filter fun g ↦ decide (g.start ≤ A)).length := by
                    intro M
                    induction M with
                    | nil => simp
                    | cons x xs ihM =>
                      simp only [List.filter_cons]
                      by_cases hx1 : x.start ≤ B
                      · have hx2 : x.start ≤ A := by omega
                        simp only [decide_eq_true hx1, decide_eq_true hx2, ↓reduceIte,
                          List.length_cons]
                        omega
                      · by_cases hx2 : x.start ≤ A
                        · simp only [decide_eq_false hx1, decide_eq_true hx2, Bool.false_eq_true,
                            ↓reduceIte, List.length_cons]
                          omega
                        · simp only [decide_eq_false hx1, decide_eq_false hx2, Bool.false_eq_true,
                            ↓reduceIte]
                          exact ihM
                  induction L with
                  | nil => simp at hmem
                  | cons g gs ihL =>
                    simp only [List.filter_cons]
                    rcases List.mem_cons.mp hmem with rfl | hgs
                    · have h1 : ¬ g0.start ≤ B := by omega
                      simp only [decide_eq_false h1, decide_eq_true hg0A, Bool.false_eq_true,
                        ↓reduceIte, List.length_cons]
                      have := hsub_le gs
                      omega
                    · have hlt_tl := ihL hgs
                      by_cases hg1 : g.start ≤ B
                      · have hg2 : g.start ≤ A := by omega
                        simp only [decide_eq_true hg1, decide_eq_true hg2, ↓reduceIte,
                          List.length_cons]
                        omega
                      · by_cases hg2 : g.start ≤ A
                        · simp only [decide_eq_false hg1, decide_eq_true hg2, Bool.false_eq_true,
                            ↓reduceIte, List.length_cons]
                          omega
                        · simp only [decide_eq_false hg1, decide_eq_false hg2, Bool.false_eq_true,
                            ↓reduceIte]
                          exact hlt_tl
                exact hfilt_lt (maxPalGroups p p.length) (b :: bs).length (a :: rest).length
                  (le_of_lt hr_lt_q) hg0 hlt_g0 hg0_le_q
              have hih := ih (b :: bs).length (by omega) (b :: bs) rfl hrpal (hrsuf_q.trans hqsuf)
              omega
  have h1 := haux p.length p rfl hp (List.suffix_refl p)
  have h2 : μ p ≤ (maxPalGroups p p.length).length := List.length_filter_le _ _
  have h3 := lemma1_iii_num_groups_le_log p p.length
  omega

/-- **Refutation of `O(min(log h, σ))` for `quickLink` (`main.tex:846-848`, Theorem 2)**:
over the 3-character alphabet `Fin 3` (`σ = 3`), embedding `binPal k` into `{0, 1} ⊆ Fin 3` and
querying the fresh character `c = 2` forces `qlinkFindParent` to execute at least `k / 2 = Ω(log h)`
hops, proving that `qlink` traversal is NOT `O(σ)`. -/
theorem qlink_min_log_sigma_counterexample (k : ℕ) :
    let u : List (Fin 3) := (binPal k).map fun b ↦ if b then (1 : Fin 3) else 0
    u.length = 2 ^ (k + 1) - 1 ∧ u.Palindrome ∧
      k / 2 ≤ (qlinkFindParent (some u) 2).2 := by
  let f : Bool → Fin 3 := fun b ↦ if b then 1 else 0
  have hf_inj : Function.Injective f := by
    intro a b h
    cases a <;> cases b <;> simp [f] at h ⊢
  have hpal : ∀ n, ((binPal n).map f).Palindrome := fun n ↦
    palindrome_of_rev (by rw [← List.map_reverse, (palindrome_binPal n).reverse_eq])
  have hne_bin : ∀ m, (binPal m).map f ≠ [] := by
    intro m h0
    have hlen0 := congrArg List.length h0
    rw [List.length_map, length_binPal, List.length_nil] at hlen0
    have hpow : 2 ≤ 2 ^ (m + 1) := by
      simpa using Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ m + 1)
    omega
  have hslink_bin : ∀ n, eertreeSlink (some ((binPal (n + 1)).map f)) =
      some ((binPal n).map f) := by
    intro n
    have hne : (binPal (n + 1)).map f ≠ [] := hne_bin (n + 1)
    obtain ⟨q, hq_eq, hqpal, hqsuf, hqlt, hqmax⟩ := eertreeSlink_spec hne
    rw [hq_eq]
    congr 1
    have hbin_suf : (binPal n).map f <:+ (binPal (n + 1)).map f :=
      (binPal_suffix_of_le (Nat.le_succ n)).map f
    have hbin_lt : ((binPal n).map f).length < ((binPal (n + 1)).map f).length := by
      simp only [List.length_map, length_binPal]
      have h1 : 2 ^ (n + 1) < 2 ^ (n + 2) := Nat.pow_lt_pow_right (by omega) (by omega)
      have h2 : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
      omega
    have hge : ((binPal n).map f).length ≤ q.length := hqmax _ (hpal n) hbin_suf hbin_lt
    have hq_le : q.length ≤ ((binPal n).map f).length := by
      have hdrop_q : ((binPal (n + 1)).map f).drop
          (((binPal (n + 1)).map f).length - q.length) = q :=
        (List.suffix_iff_eq_drop.mp hqsuf).symm
      have hq_pos : 1 ≤ q.length := by
        have : 1 ≤ ((binPal n).map f).length := by
          rw [List.length_map, length_binPal]
          have : 2 ≤ 2 ^ (n + 1) := by
            simpa using Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ n + 1)
          omega
        omega
      have hpre_pal :
          ((binPal (n + 1)).drop ((binPal (n + 1)).length - q.length)).Palindrome := by
        apply palindrome_of_rev
        apply List.map_injective_iff.mpr hf_inj
        rw [List.map_reverse, List.map_drop, ← List.length_map (f := f), hdrop_q, hqpal.reverse_eq]
      have hmp : IsMaxPalEnd (binPal (n + 1)) (binPal (n + 1)).length q.length := by
        rw [isMaxPalEnd_length_iff]
        exact ⟨hq_pos, by rw [List.length_map] at hqlt; omega, hpre_pal⟩
      obtain ⟨j, _, hjeq⟩ := (isMaxPalEnd_binPal_iff (n + 1) q.length).mp hmp
      have hj_le_n : j ≤ n := by
        by_contra hgt
        have hjeqn : j = n + 1 := by omega
        subst hjeqn
        rw [List.length_map, length_binPal] at hqlt
        omega
      rw [hjeq, List.length_map, length_binPal]
      have := Nat.pow_le_pow_right (n := 2) (by omega) (Nat.succ_le_succ hj_le_n)
      omega
    exact eq_of_suffix_length_eq hqsuf hbin_suf (le_antisymm hq_le hge)
  have hspc_bin : ∀ n, slinkPrecChar (some ((binPal (n + 1)).map f)) =
      some (f (decide (n % 2 = 0))) := by
    intro n
    have h1 := hslink_bin n
    have hne : (binPal (n + 1)).map f ≠ [] := hne_bin (n + 1)
    cases hb : (binPal (n + 1)).map f with
    | nil => exact absurd hb hne
    | cons a rest =>
      rw [hb] at h1
      simp only [eertreeSlink_some_cons, Option.some.injEq] at h1
      rw [slinkPrecChar_some_cons, h1, ← hb]
      have hlt : (binPal n).length < (binPal (n + 1)).length := by
        rw [length_binPal, length_binPal]
        have h1 : 2 ^ (n + 1) < 2 ^ (n + 2) := Nat.pow_lt_pow_right (by omega) (by omega)
        have h2 : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
        omega
      rw [precChar_of_lt (by simpa [List.length_map] using hlt)]
      simp only [List.length_map, List.getElem?_map]
      have hidx : (binPal (n + 1)).length - (binPal n).length - 1 < (binPal (n + 1)).length := by
        omega
      rw [List.getElem?_eq_getElem hidx, Option.map_some, binPal_prec_sep (Nat.lt_succ_self n)]
  have hqlink_bin : ∀ n, eertreeQlink (some ((binPal (n + 2)).map f)) =
      some ((binPal n).map f) := by
    intro n
    rw [eertreeQlink_recurrence, hslink_bin (n + 1), hspc_bin n, hspc_bin (n + 1)]
    have hdiff : f (decide (n % 2 = 0)) ≠ f (decide ((n + 1) % 2 = 0)) := by
      intro h
      have := hf_inj h
      have : (n % 2 = 0) ↔ ((n + 1) % 2 = 0) := by simpa [decide_eq_decide] using this
      omega
    rw [ite_eq_right (fun h ↦ hdiff (Option.some.inj h)), hslink_bin n]
  have hqpc_bin : ∀ n, qlinkPrecChar (some ((binPal (n + 2)).map f)) =
      some (f (decide (n % 2 = 0))) := by
    intro n
    rw [qlinkPrecChar_recurrence, hslink_bin (n + 1), hspc_bin n, hspc_bin (n + 1)]
    have hdiff : f (decide (n % 2 = 0)) ≠ f (decide ((n + 1) % 2 = 0)) := by
      intro h
      have := hf_inj h
      have : (n % 2 = 0) ↔ ((n + 1) % 2 = 0) := by simpa [decide_eq_decide] using this
      omega
    rw [ite_eq_right (fun h ↦ hdiff (Option.some.inj h))]
  have hne2 : ∀ b : Bool, f b ≠ (2 : Fin 3) := by intro b; cases b <;> decide
  have hsteps : ∀ m, m / 2 ≤ (qlinkFindParent (some ((binPal m).map f)) 2).2 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      match m with
      | 0 => omega
      | 1 => omega
      | n + 2 =>
        have hne : (binPal (n + 2)).map f ≠ [] := hne_bin (n + 2)
        cases hb : (binPal (n + 2)).map f with
        | nil => exact absurd hb hne
        | cons a rest =>
          rw [qlinkFindParent.eq_def]
          dsimp only
          have h1 : slinkPrecChar (some (a :: rest)) ≠ some (2 : Fin 3) := by
            rw [← hb, hspc_bin (n + 1)]
            exact fun h ↦ hne2 _ (Option.some.inj h)
          have h2 : qlinkPrecChar (some (a :: rest)) ≠ some (2 : Fin 3) := by
            rw [← hb, hqpc_bin n]
            exact fun h ↦ hne2 _ (Option.some.inj h)
          rw [ite_eq_right h1, ite_eq_right h2]
          dsimp only
          rw [← hb, hqlink_bin n]
          have hih := ih n (by omega)
          omega
  exact ⟨by rw [List.length_map, length_binPal], hpal k, hsteps k⟩

/-- **Exact Direct-Link Support Bound (for Theorem 3 & Corollary 3)**:
for any palindrome `p` over a finite alphabet `[Fintype α]`, the number of characters `c : α`
with `eertreeDlink (some p) c ≠ none` is at most
`min (4 * Nat.log 2 p.length + 5) (Fintype.card α) = O(min(log |p|, σ))`. -/
theorem card_dlink_support_le_min [Fintype α] {p : List α} (hp : p.Palindrome) :
    (Finset.univ.filter fun c : α ↦ eertreeDlink (some p) c ≠ none).card ≤
      min (4 * Nat.log 2 p.length + 5) (Fintype.card α) := by
  refine le_min ?_ ((Finset.card_filter_le _ _).trans (by simp))
  cases p with
  | nil =>
    have hemp :
        (Finset.univ.filter fun c : α ↦ eertreeDlink (some ([] : List α)) c ≠ none) = ∅ := by
      ext c
      simp
    rw [hemp]
    simp
  | cons a rest =>
    set p := a :: rest
    have hsub : (Finset.univ.filter fun c : α ↦ eertreeDlink (some p) c ≠ none) ⊆
        insert (p.getLast (List.cons_ne_nil a rest)) (distinctPrecChars p p.length) := by
      intro c hc
      rw [Finset.mem_filter] at hc
      have hdspec := eertreeDlink_spec p.length p rfl hp c
      cases hd : eertreeDlink (some p) c with
      | none => exact absurd hd hc.2
      | some q =>
        rw [hd] at hdspec
        obtain ⟨hqpal, hqsuf, hqlt, hqpc, _⟩ := hdspec
        rw [Finset.mem_insert]
        by_cases hq0 : q.length = 0
        · left
          rw [hq0] at hqpc
          have hp_pos : 0 < p.length := by simp [p]
          have hidx : p.length - 1 < p.length := by omega
          rw [precChar_of_lt hp_pos, Nat.sub_zero, List.getElem?_eq_getElem hidx] at hqpc
          rw [List.getLast_eq_getElem]
          exact (Option.some.inj hqpc).symm
        · right
          rw [mem_distinctPrecChars_iff]
          refine ⟨q.length, ?_, hqpc⟩
          rw [mem_maxPalEndLengths_iff, isMaxPalEnd_length_iff]
          have hdrop : p.drop (p.length - q.length) = q := (List.suffix_iff_eq_drop.mp hqsuf).symm
          exact ⟨by omega, le_of_lt hqlt, by rwa [hdrop]⟩
    have h1 := Finset.card_le_card hsub
    have h2 : (insert (p.getLast (List.cons_ne_nil a rest)) (distinctPrecChars p p.length)).card ≤
        (distinctPrecChars p p.length).card + 1 := Finset.card_insert_le _ _
    have h3 := (card_distinctPrecChars_le_log_min p p.length).trans (min_le_left _ _)
    omega

end BasicAndQuickLink

end Papers.arxiv_2601_16485
