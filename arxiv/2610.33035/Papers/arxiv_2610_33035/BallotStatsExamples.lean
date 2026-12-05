module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moon Duchin, Kristopher Tapp, "An
   autocomplete model for elections", arXiv:2610.33035 (v1), https://arxiv.org/abs/2610.33035.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_33035.BallotStats

/-!
# Appendix B Examples: Ballot Length Increases Under Reject and SARW

This module formalizes Examples 1 and 2 from Appendix B (`sec:ballotstats`) of Duchin and Tapp
(`arXiv:2610.33035v1`), demonstrating that unlike `terminate`, `keepFirst`, and `lerw`, the
`reject` and `sarw` ballot-generation rules can strictly increase expected ballot length even on
profiles with two-sided succession matrices.

## Main declarations

- `appendixB1Profile`, `reject_ballot_length_can_increase`: 5-ballot profile on `14` candidates
  showing that `reject` can strictly increase expected ballot length (`18 / 5 < 148 / 41`).
- `appendixB2Profile`, `sarw_ballot_length_can_increase`: 23-ballot profile on `4` candidates
  showing that `sarw` can strictly increase expected ballot length (`34 / 23 < 63163 / 42320`).

## Source correspondence

- Appendix B (`sec:ballotstats`, L837–848, Examples 1 and 2).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_33035

section AppendixBExamples

private lemma pairCount_zero_local {C : Type*} [DecidableEq C] (x y : Option C) :
    pairCount (0 : Profile C) x y = 0 := by
  simp [pairCount_def]

private lemma pairCount_add_local {C : Type*} [DecidableEq C] (P Q : Profile C) (x y : Option C) :
    pairCount (P + Q) x y = pairCount P x y + pairCount Q x y := by
  simp [pairCount_def, Multiset.filter_add]

private lemma pairCount_cons_local {C : Type*} [DecidableEq C] (σ : NonemptyBallot C)
    (Q : Profile C) (x y : Option C) :
    pairCount (σ ::ₘ Q) x y = (if HasAdj σ x y then 1 else 0) + pairCount Q x y := by
  simp only [pairCount_def, Multiset.filter_cons]
  split_ifs <;> simp [Nat.add_comm]

private lemma pairCount_replicate_local {C : Type*} [DecidableEq C] (n : ℕ)
    (σ : NonemptyBallot C) (x y : Option C) :
    pairCount (Multiset.replicate n σ) x y = if HasAdj σ x y then n else 0 := by
  induction n with
  | zero => simp [pairCount_def]
  | succ n ih =>
    rw [Multiset.replicate_succ, pairCount_cons_local, ih]
    split_ifs <;> omega

private lemma mentionCount_zero_local {C : Type*} [DecidableEq C] (i : C) :
    mentionCount (0 : Profile C) i = 0 := by
  simp [mentionCount_def]

private lemma mentionCount_add_local {C : Type*} [DecidableEq C] (P Q : Profile C) (i : C) :
    mentionCount (P + Q) i = mentionCount P i + mentionCount Q i := by
  simp [mentionCount_def, Multiset.filter_add]

private lemma mentionCount_cons_local {C : Type*} [DecidableEq C] (σ : NonemptyBallot C)
    (Q : Profile C) (i : C) :
    mentionCount (σ ::ₘ Q) i = (if i ∈ σ.1 then 1 else 0) + mentionCount Q i := by
  simp only [mentionCount_def, Multiset.filter_cons]
  split_ifs <;> simp [Nat.add_comm]

private lemma mentionCount_replicate_local {C : Type*} [DecidableEq C] (n : ℕ)
    (σ : NonemptyBallot C) (i : C) :
    mentionCount (Multiset.replicate n σ) i = if i ∈ σ.1 then n else 0 := by
  induction n with
  | zero => simp [mentionCount_def]
  | succ n ih =>
    rw [Multiset.replicate_succ, mentionCount_cons_local, ih]
    split_ifs <;> omega

private def ex1B0 : NonemptyBallot (Fin 14) := ⟨[0], by decide, by decide⟩
private def ex1B1 : NonemptyBallot (Fin 14) := ⟨[1], by decide, by decide⟩
private def ex1B01 : NonemptyBallot (Fin 14) := ⟨[0, 1], by decide, by decide⟩
private def ex1B10 : NonemptyBallot (Fin 14) := ⟨[1, 0], by decide, by decide⟩
private def ex1BLong : NonemptyBallot (Fin 14) :=
  ⟨[2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], by decide, by decide⟩

/-- Appendix B, Example 1 (`k = 11`, `14` candidates): uniform profile on the five ballots
`[0]`, `[1]`, `[0, 1]`, `[1, 0]`, and `[2, 3, ..., 13]`. -/
def appendixB1Profile : Profile (Fin 14) :=
  ex1B0 ::ₘ ex1B1 ::ₘ ex1B01 ::ₘ ex1B10 ::ₘ ex1BLong ::ₘ 0

private lemma appendixB1Profile_def :
    appendixB1Profile = ex1B0 ::ₘ ex1B1 ::ₘ ex1B01 ::ₘ ex1B10 ::ₘ ex1BLong ::ₘ 0 := by
  unfold appendixB1Profile; rfl

private noncomputable def ex1Mat : Matrix (Option (Fin 14)) (Option (Fin 14)) ℝ :=
  Matrix.of fun x y ↦
    match x, y with
    | none, none => 0
    | none, some i =>
      if i = 0 then 2 / 5 else if i = 1 then 2 / 5 else if i = 2 then 1 / 5 else 0
    | some i, none =>
      if i = 0 then 2 / 3 else if i = 1 then 2 / 3 else if i = 13 then 1 else 0
    | some i, some j =>
      if i = 0 ∧ j = 1 then 1 / 3
      else if i = 1 ∧ j = 0 then 1 / 3
      else if 2 ≤ i.1 ∧ i.1 < 13 ∧ j.1 = i.1 + 1 then 1
      else 0

private lemma ex1_mentionCount (x : Fin 14) :
    mentionCount appendixB1Profile x = if x = 0 ∨ x = 1 then 3 else 1 := by
  simp only [appendixB1Profile_def, mentionCount_cons_local, mentionCount_zero_local]
  fin_cases x <;> decide

private lemma ex1B0_hasAdj_iff (x y : Fin 14) :
    HasAdj ex1B0 (some x) (some y) ↔ False := by
  rw [hasAdj_iff, extendedWalk_def]
  dsimp only [ex1B0]
  simp

private lemma ex1B1_hasAdj_iff (x y : Fin 14) :
    HasAdj ex1B1 (some x) (some y) ↔ False := by
  rw [hasAdj_iff, extendedWalk_def]
  dsimp only [ex1B1]
  simp

private lemma ex1B01_hasAdj_iff (x y : Fin 14) :
    HasAdj ex1B01 (some x) (some y) ↔ x = 0 ∧ y = 1 := by
  rw [hasAdj_iff, extendedWalk_def]
  dsimp only [ex1B01]
  simp

private lemma ex1B10_hasAdj_iff (x y : Fin 14) :
    HasAdj ex1B10 (some x) (some y) ↔ x = 1 ∧ y = 0 := by
  rw [hasAdj_iff, extendedWalk_def]
  dsimp only [ex1B10]
  simp

private lemma ex1BLong_hasAdj_iff (x y : Fin 14) :
    HasAdj ex1BLong (some x) (some y) ↔ 2 ≤ x.1 ∧ x.1 < 13 ∧ y.1 = x.1 + 1 := by
  rw [hasAdj_iff, extendedWalk_def]
  dsimp only [ex1BLong]
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.tail_cons,
    List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq, Option.some.injEq, reduceCtorEq, false_and, and_false, false_or]
  fin_cases x <;> norm_num [Fin.ext_iff]

private lemma ex1_successionMatrix_eq : successionMatrix appendixB1Profile = ex1Mat := by
  ext x y
  rcases x with _ | x <;> rcases y with _ | y
  · simp only [successionMatrix_none, pairFreq_def, appendixB1Profile_def, Multiset.card_cons,
      Multiset.card_zero, pairCount_cons_local, pairCount_zero_local, ex1Mat, Matrix.of_apply,
      hasAdj_iff, extendedWalk_def, ex1B0, ex1B1, ex1B01, ex1B10, ex1BLong]
    norm_num
  · simp only [successionMatrix_none, pairFreq_def, appendixB1Profile_def, Multiset.card_cons,
      Multiset.card_zero, pairCount_cons_local, pairCount_zero_local, ex1Mat, Matrix.of_apply,
      hasAdj_iff, extendedWalk_def, ex1B0, ex1B1, ex1B01, ex1B10, ex1BLong]
    fin_cases y <;> norm_num
  · simp only [successionMatrix_some, appendixB1Profile_def, pairCount_cons_local,
      pairCount_zero_local, mentionCount_cons_local, mentionCount_zero_local, ex1Mat,
      Matrix.of_apply, hasAdj_iff, extendedWalk_def, ex1B0, ex1B1, ex1B01, ex1B10, ex1BLong]
    fin_cases x <;> norm_num
  · rw [successionMatrix_some, ex1_mentionCount, appendixB1Profile_def, ex1Mat, Matrix.of_apply]
    simp only [pairCount_cons_local, pairCount_zero_local, ex1B0_hasAdj_iff, ex1B1_hasAdj_iff,
      ex1B01_hasAdj_iff, ex1B10_hasAdj_iff, ex1BLong_hasAdj_iff]
    by_cases hx0 : x = 0
    · subst hx0
      by_cases hy1 : y = 1 <;> simp [hy1]
    · by_cases hx1 : x = 1
      · subst hx1
        by_cases hy0 : y = 0 <;> simp [hy0]
      · have h0 : x.1 ≠ 0 := fun h ↦ hx0 (Fin.ext h)
        have h1 : x.1 ≠ 1 := fun h ↦ hx1 (Fin.ext h)
        have hge2 : 2 ≤ x.1 := by omega
        by_cases hl : x.1 < 13 ∧ y.1 = x.1 + 1
        · simp [hx0, hx1, hge2, hl]
        · simp [hx0, hx1, hge2, hl]

private lemma ex1Mat_none_some_ne_zero {x : Fin 14} (h : ex1Mat none (some x) ≠ 0) :
    x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> simp [ex1Mat] at h ⊢

private lemma ex1Mat_some_zero_ne_zero {y : Fin 14} (h : ex1Mat (some 0) (some y) ≠ 0) :
    y = 1 := by
  fin_cases y <;> simp [ex1Mat] at h ⊢

private lemma ex1Mat_some_one_ne_zero {y : Fin 14} (h : ex1Mat (some 1) (some y) ≠ 0) :
    y = 0 := by
  fin_cases y <;> simp [ex1Mat] at h ⊢

private lemma ex1Mat_some_none_ne_zero_of_ge_two {x : Fin 14} (hx : 2 ≤ x.1)
    (h : ex1Mat (some x) none ≠ 0) : x = 13 := by
  simp only [ex1Mat, Matrix.of_apply] at h
  have h0 : x ≠ 0 := fun h0 ↦ by simp [h0] at hx
  have h1 : x ≠ 1 := fun h1 ↦ by simp [h1] at hx
  simpa [h0, h1] using h

private lemma ex1Mat_some_some_ne_zero_of_ge_two {x y : Fin 14} (hx : 2 ≤ x.1)
    (h : ex1Mat (some x) (some y) ≠ 0) : x.1 < 13 ∧ y.1 = x.1 + 1 := by
  simp only [ex1Mat, Matrix.of_apply] at h
  have h0 : x ≠ 0 := fun h0 ↦ by simp [h0] at hx
  have h1 : x ≠ 1 := fun h1 ↦ by simp [h1] at hx
  exact (by simpa [h0, h1] using h : 2 ≤ x.1 ∧ x.1 < 13 ∧ y.1 = x.1 + 1).2

private lemma ex1_tail_eq_of_nonzero (n : ℕ) (hn : 2 ≤ n) (hn14 : n < 14) (t : List (Fin 14))
    (hstep : ∀ i : ℕ, (hi : i + 1 < (⟨n, hn14⟩ :: t).length) →
      ex1Mat (some ((⟨n, hn14⟩ :: t)[i]'(by omega)))
        (some ((⟨n, hn14⟩ :: t)[i + 1]'hi)) ≠ 0)
    (hstop : ex1Mat (some ((⟨n, hn14⟩ :: t).getLast (List.cons_ne_nil _ _))) none ≠ 0) :
    ⟨n, hn14⟩ :: t = List.ofFn (fun k : Fin (14 - n) ↦ ⟨n + k.1, by omega⟩) := by
  induction t generalizing n with
  | nil =>
    have hx : (⟨n, hn14⟩ : Fin 14) = 13 :=
      ex1Mat_some_none_ne_zero_of_ge_two hn (by simpa using hstop)
    have hn13 : n = 13 := congrArg Fin.val hx
    subst hn13
    refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
    have hi0 : i = 0 := by simp at h1; omega
    subst hi0
    rfl
  | cons b t' ih =>
    have h0 : ex1Mat (some ⟨n, hn14⟩) (some b) ≠ 0 := hstep 0 (by simp)
    obtain ⟨hn13, hb⟩ := ex1Mat_some_some_ne_zero_of_ge_two hn h0
    have hn13' : n < 13 := hn13
    have hb_eq : b = ⟨n + 1, by omega⟩ := Fin.ext hb
    rw [hb_eq] at hstep hstop ⊢
    have iht := ih (n + 1) (by omega) (by omega)
      (fun i hi ↦ hstep (i + 1) (by simpa using hi))
      (by simpa [List.getLast_cons (List.cons_ne_nil _ _)] using hstop)
    rw [iht]
    refine List.ext_getElem (by simp; omega) fun i h1 h2 ↦ ?_
    cases i with
    | zero => simp
    | succ i' =>
      simp only [List.getElem_cons_succ, List.getElem_ofFn, Fin.ext_iff]
      omega

private lemma ex1_rawWalkWeight_eq_zero_of_not_mem (τ : NonemptyBallot (Fin 14))
    (hnot : τ ∉ ({ex1B0, ex1B1, ex1B01, ex1B10, ex1BLong} : Finset (NonemptyBallot (Fin 14)))) :
    rawWalkWeight ex1Mat (rawWalkOfBallot τ) = 0 := by
  by_contra hw_ne
  rw [rawWalkWeight_def] at hw_ne
  have hstart : ex1Mat none (some ((rawWalkOfBallot τ).2 0)) ≠ 0 := fun h ↦
    hw_ne (by rw [h, zero_mul, zero_mul])
  have hmid : ∀ t : Fin (rawWalkOfBallot τ).1,
      ex1Mat (some ((rawWalkOfBallot τ).2 t.castSucc))
        (some ((rawWalkOfBallot τ).2 t.succ)) ≠ 0 := fun t ht ↦ by
    have hp : (∏ s : Fin (rawWalkOfBallot τ).1,
        ex1Mat (some ((rawWalkOfBallot τ).2 s.castSucc))
          (some ((rawWalkOfBallot τ).2 s.succ))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ t) ht
    exact hw_ne (by rw [hp, mul_zero, zero_mul])
  have hstop : ex1Mat (some ((rawWalkOfBallot τ).2
      ⟨(rawWalkOfBallot τ).1, Nat.lt_succ_self (rawWalkOfBallot τ).1⟩)) none ≠ 0 := fun h ↦
    hw_ne (by rw [h, mul_zero])
  rcases τ with ⟨l, hnd, hne⟩
  have hstep_list : ∀ i : ℕ, (hi : i + 1 < l.length) →
      ex1Mat (some (l[i]'(by omega))) (some (l[i + 1]'hi)) ≠ 0 := by
    intro i hi
    have hi' : i < (rawWalkOfBallot ⟨l, hnd, hne⟩).1 := by
      simp only [rawWalkOfBallot_fst]; omega
    simpa [rawWalkOfBallot_snd] using hmid ⟨i, hi'⟩
  have hstop_list : ex1Mat (some (l.getLast hne)) none ≠ 0 := by
    have hlast : l.getLast hne = (rawWalkOfBallot ⟨l, hnd, hne⟩).2
        ⟨(rawWalkOfBallot ⟨l, hnd, hne⟩).1,
          Nat.lt_succ_self (rawWalkOfBallot ⟨l, hnd, hne⟩).1⟩ := by
      rw [List.getLast_eq_getElem]
      simp [rawWalkOfBallot_fst, rawWalkOfBallot_snd]
    simpa [hlast] using hstop
  rcases l with _ | ⟨a, t⟩
  · exact absurd rfl hne
  · have ha0 : ex1Mat none (some a) ≠ 0 := by simpa [rawWalkOfBallot_snd] using hstart
    rcases ex1Mat_none_some_ne_zero ha0 with rfl | rfl | rfl
    · rcases t with _ | ⟨b, t1⟩
      · exact hnot (by simp [ex1B0])
      · have hb := ex1Mat_some_zero_ne_zero (hstep_list 0 (by simp))
        subst hb
        rcases t1 with _ | ⟨c, t2⟩
        · exact hnot (by simp [ex1B01])
        · have hc := ex1Mat_some_one_ne_zero (hstep_list 1 (by simp))
          subst hc
          simp at hnd
    · rcases t with _ | ⟨b, t1⟩
      · exact hnot (by simp [ex1B1])
      · have hb := ex1Mat_some_one_ne_zero (hstep_list 0 (by simp))
        subst hb
        rcases t1 with _ | ⟨c, t2⟩
        · exact hnot (by simp [ex1B10])
        · have hc := ex1Mat_some_zero_ne_zero (hstep_list 1 (by simp))
          subst hc
          simp at hnd
    · have hl_eq := ex1_tail_eq_of_nonzero 2 (by omega) (by omega) t hstep_list hstop_list
      have hlong : (2 :: t) = ex1BLong.1 := hl_eq.trans (by decide)
      exact hnot (by simp [ex1BLong, hlong])

private lemma prod_rawWalkOfBallot_eq_one (σ : NonemptyBallot (Fin 14))
    (h : ∀ i : ℕ, (hi : i + 1 < σ.1.length) →
      ex1Mat (some (σ.1[i]'(by omega))) (some (σ.1[i + 1]'hi)) = 1) :
    (∏ t : Fin (rawWalkOfBallot σ).1,
      ex1Mat (some ((rawWalkOfBallot σ).2 t.castSucc))
        (some ((rawWalkOfBallot σ).2 t.succ))) = 1 := by
  refine Finset.prod_eq_one fun t _ ↦ ?_
  simp only [rawWalkOfBallot_snd]
  have hlt : t.1 + 1 < σ.1.length := by
    have ht := Nat.lt_of_lt_of_eq t.isLt (rawWalkOfBallot_fst σ)
    omega
  exact h t.1 hlt

private lemma prod_rawWalkOfBallot_len_two (σ : NonemptyBallot (Fin 14))
    (hlen : σ.1.length = 2) :
    (∏ t : Fin (rawWalkOfBallot σ).1,
      ex1Mat (some ((rawWalkOfBallot σ).2 t.castSucc))
        (some ((rawWalkOfBallot σ).2 t.succ))) =
      ex1Mat (some (σ.1[0]'(by omega))) (some (σ.1[1]'(by omega))) := by
  have h0lt : 0 < (rawWalkOfBallot σ).1 := by rw [rawWalkOfBallot_fst, hlen]; omega
  rw [Finset.prod_eq_single ⟨0, h0lt⟩]
  · simp [rawWalkOfBallot_snd]
  · intro t _ hne
    exfalso; apply hne; ext
    have ht := Nat.lt_of_lt_of_eq t.isLt (rawWalkOfBallot_fst σ)
    dsimp only
    omega
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma ex1_w0 : rawWalkWeight ex1Mat (rawWalkOfBallot ex1B0) = 4 / 15 := by
  rw [rawWalkWeight_def, prod_rawWalkOfBallot_eq_one ex1B0 (fun i hi ↦ by simp [ex1B0] at hi)]
  simp only [rawWalkOfBallot_snd]
  simp [rawWalkOfBallot_fst, ex1B0, ex1Mat]; norm_num

private lemma ex1_w1 : rawWalkWeight ex1Mat (rawWalkOfBallot ex1B1) = 4 / 15 := by
  rw [rawWalkWeight_def, prod_rawWalkOfBallot_eq_one ex1B1 (fun i hi ↦ by simp [ex1B1] at hi)]
  simp only [rawWalkOfBallot_snd]
  simp [rawWalkOfBallot_fst, ex1B1, ex1Mat]; norm_num

private lemma ex1_w01 : rawWalkWeight ex1Mat (rawWalkOfBallot ex1B01) = 4 / 45 := by
  rw [rawWalkWeight_def, prod_rawWalkOfBallot_len_two ex1B01 rfl]
  simp only [rawWalkOfBallot_snd]
  simp [rawWalkOfBallot_fst, ex1B01, ex1Mat]; norm_num

private lemma ex1_w10 : rawWalkWeight ex1Mat (rawWalkOfBallot ex1B10) = 4 / 45 := by
  rw [rawWalkWeight_def, prod_rawWalkOfBallot_len_two ex1B10 rfl]
  simp only [rawWalkOfBallot_snd]
  simp [rawWalkOfBallot_fst, ex1B10, ex1Mat]; norm_num

private lemma ex1BLong_getElem (i : ℕ) (hi : i < 12) :
    (ex1BLong.1[i]'(by simpa [ex1BLong] using hi)).1 = i + 2 := by
  interval_cases i <;> rfl

private lemma ex1_wlong : rawWalkWeight ex1Mat (rawWalkOfBallot ex1BLong) = 1 / 5 := by
  rw [rawWalkWeight_def, prod_rawWalkOfBallot_eq_one ex1BLong fun i hi ↦ by
    have hi11 : i < 11 := by simp [ex1BLong] at hi; omega
    have ha := ex1BLong_getElem i (by omega)
    have hb := ex1BLong_getElem (i + 1) (by omega)
    have h0 : ex1BLong.1[i]'(by omega) ≠ 0 := fun h ↦ by
      have := congrArg Fin.val h; change (ex1BLong.1[i]'(by omega)).1 = 0 at this; omega
    have h1 : ex1BLong.1[i]'(by omega) ≠ 1 := fun h ↦ by
      have := congrArg Fin.val h; change (ex1BLong.1[i]'(by omega)).1 = 1 at this; omega
    have h2 : 2 ≤ (ex1BLong.1[i]'(by omega)).1 ∧ (ex1BLong.1[i]'(by omega)).1 < 13 ∧
        (ex1BLong.1[i + 1]'hi).1 = (ex1BLong.1[i]'(by omega)).1 + 1 := by omega
    simp only [ex1Mat, Matrix.of_apply, h0, false_and, ↓reduceIte, h1, h2, and_self]]
  simp only [rawWalkOfBallot_snd]
  have h0 : ex1BLong.1[((0 : Fin ((rawWalkOfBallot ex1BLong).1 + 1)) : ℕ)]'(by
      simp [rawWalkOfBallot_fst, ex1BLong]) = (2 : Fin 14) := by
    refine Fin.ext ?_
    simpa using ex1BLong_getElem 0 (by omega)
  have hlast : ex1BLong.1[((⟨(rawWalkOfBallot ex1BLong).1,
      Nat.lt_succ_self _⟩ : Fin ((rawWalkOfBallot ex1BLong).1 + 1)) : ℕ)]'(by
      simp [rawWalkOfBallot_fst, ex1BLong]) = (13 : Fin 14) := by
    have hidx : ((⟨(rawWalkOfBallot ex1BLong).1,
        Nat.lt_succ_self _⟩ : Fin ((rawWalkOfBallot ex1BLong).1 + 1)) : ℕ) = 11 := by
      change (rawWalkOfBallot ex1BLong).1 = 11
      rw [rawWalkOfBallot_fst]
      rfl
    have hval : ∀ k (hk : k < ex1BLong.1.length), k = 11 → (ex1BLong.1[k]'hk).1 = 13 := by
      rintro _ hk rfl
      exact ex1BLong_getElem 11 (by omega)
    exact Fin.ext (hval _ _ hidx)
  rw [h0, hlast]
  simp only [ex1Mat, Matrix.of_apply]
  norm_num

private lemma ex1_weights :
    rawWalkWeight ex1Mat (rawWalkOfBallot ex1B0) = 4 / 15 ∧
    rawWalkWeight ex1Mat (rawWalkOfBallot ex1B1) = 4 / 15 ∧
    rawWalkWeight ex1Mat (rawWalkOfBallot ex1B01) = 4 / 45 ∧
    rawWalkWeight ex1Mat (rawWalkOfBallot ex1B10) = 4 / 45 ∧
    rawWalkWeight ex1Mat (rawWalkOfBallot ex1BLong) = 1 / 5 :=
  ⟨ex1_w0, ex1_w1, ex1_w01, ex1_w10, ex1_wlong⟩

/-- **Appendix B, Example 1** (L837–840): under `reject`, expected generated ballot length can
strictly exceed the original average ballot length (`18 / 5 < 148 / 41`). -/
theorem reject_ballot_length_can_increase :
    avgBallotLength appendixB1Profile = 18 / 5 ∧
    distAvgLength (genBallotDist .reject (successionMatrix appendixB1Profile)) = 148 / 41 ∧
    avgBallotLength appendixB1Profile <
      distAvgLength (genBallotDist .reject (successionMatrix appendixB1Profile)) := by
  have hL : avgBallotLength appendixB1Profile = 18 / 5 := by
    rw [avgBallotLength_def, appendixB1Profile_def]
    simp [ex1B0, ex1B1, ex1B01, ex1B10, ex1BLong]
    norm_num
  let S : Finset (NonemptyBallot (Fin 14)) := {ex1B0, ex1B1, ex1B01, ex1B10, ex1BLong}
  have hsum_w : (∑ τ : NonemptyBallot (Fin 14), rawWalkWeight ex1Mat (rawWalkOfBallot τ)) =
      41 / 45 := by
    rw [← Finset.sum_subset (Finset.subset_univ S) fun τ _ hnot ↦
      ex1_rawWalkWeight_eq_zero_of_not_mem τ hnot]
    dsimp only [S]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    obtain ⟨w0, w1, w01, w10, wlong⟩ := ex1_weights
    linarith
  have hM_nn : ∀ x y, 0 ≤ ex1Mat x y := by
    intro x y
    rcases x with _ | x <;> rcases y with _ | y <;> simp only [ex1Mat, Matrix.of_apply]
    · rfl
    · split_ifs <;> norm_num
    · split_ifs <;> norm_num
    · split_ifs <;> norm_num
  have hreject_sum : ∑ σ : NonemptyBallot (Fin 14), rejectBallotProb ex1Mat σ = 1 := by
    simp only [rejectBallotProb_def, ← Finset.sum_div, hsum_w]
    norm_num
  have hdist_eq : distAvgLength (genBallotDist .reject (successionMatrix appendixB1Profile)) =
      148 / 41 := by
    rw [ex1_successionMatrix_eq, distAvgLength_def]
    simp_rw [genBallotDist_reject_toReal_of_sum_eq_one hM_nn hreject_sum, rejectBallotProb_def,
      hsum_w]
    rw [← Finset.sum_subset (Finset.subset_univ S) fun τ _ hnot ↦ by
      rw [ex1_rawWalkWeight_eq_zero_of_not_mem τ hnot]; simp]
    dsimp only [S]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    obtain ⟨w0, w1, w01, w10, wlong⟩ := ex1_weights
    rw [w0, w1, w01, w10, wlong]
    simp [ex1B0, ex1B1, ex1B01, ex1B10, ex1BLong]
    norm_num
  exact ⟨hL, hdist_eq, by linarith⟩

private def ex2B2 : NonemptyBallot (Fin 4) := ⟨[2], by decide, by decide⟩
private def ex2B2301 : NonemptyBallot (Fin 4) := ⟨[2, 3, 0, 1], by decide, by decide⟩
private def ex2B321 : NonemptyBallot (Fin 4) := ⟨[3, 2, 1], by decide, by decide⟩

/-- Appendix B, Example 2 (`23` ballots on `4` candidates): `19 × [2] + 3 × [2, 3, 0, 1] +
1 × [3, 2, 1]` (`0 = A₁, 1 = A₂, 2 = A₃, 3 = A₄`). -/
def appendixB2Profile : Profile (Fin 4) :=
  Multiset.replicate 19 ex2B2 +
  Multiset.replicate 3 ex2B2301 +
  Multiset.replicate 1 ex2B321

private lemma appendixB2Profile_def :
    appendixB2Profile =
      Multiset.replicate 19 ex2B2 +
      Multiset.replicate 3 ex2B2301 +
      Multiset.replicate 1 ex2B321 := by
  unfold appendixB2Profile; rfl

private noncomputable def ex2Mat : Matrix (Option (Fin 4)) (Option (Fin 4)) ℝ :=
  Matrix.of fun x y ↦
    match x, y with
    | none, some 2 => 22 / 23
    | none, some 3 => 1 / 23
    | some 2, none => 19 / 23
    | some 2, some 3 => 3 / 23
    | some 2, some 1 => 1 / 23
    | some 3, some 0 => 3 / 4
    | some 3, some 2 => 1 / 4
    | some 0, some 1 => 1
    | some 1, none => 1
    | _, _ => 0

private lemma ex2_successionMatrix_eq : successionMatrix appendixB2Profile = ex2Mat := by
  ext x y
  rcases x with _ | x <;> rcases y with _ | y
  · simp only [successionMatrix_none, pairFreq_def, appendixB2Profile_def, Multiset.card_add,
      Multiset.card_replicate, pairCount_add_local, pairCount_replicate_local, ex2Mat,
      Matrix.of_apply, hasAdj_iff, extendedWalk_def, ex2B2, ex2B2301, ex2B321]
    norm_num
  · simp only [successionMatrix_none, pairFreq_def, appendixB2Profile_def, Multiset.card_add,
      Multiset.card_replicate, pairCount_add_local, pairCount_replicate_local, ex2Mat,
      Matrix.of_apply, hasAdj_iff, extendedWalk_def, ex2B2, ex2B2301, ex2B321]
    fin_cases y <;> norm_num
  · simp only [successionMatrix_some, appendixB2Profile_def, pairCount_add_local,
      pairCount_replicate_local, mentionCount_add_local, mentionCount_replicate_local, ex2Mat,
      Matrix.of_apply, hasAdj_iff, extendedWalk_def, ex2B2, ex2B2301, ex2B321]
    fin_cases x <;> norm_num
  · simp only [successionMatrix_some, appendixB2Profile_def, pairCount_add_local,
      pairCount_replicate_local, mentionCount_add_local, mentionCount_replicate_local, ex2Mat,
      Matrix.of_apply, hasAdj_iff, extendedWalk_def, ex2B2, ex2B2301, ex2B321]
    fin_cases x <;> fin_cases y <;> norm_num

private def ex2SarwB2 : NonemptyBallot (Fin 4) := ⟨[2], by decide, by decide⟩
private def ex2SarwB21 : NonemptyBallot (Fin 4) := ⟨[2, 1], by decide, by decide⟩
private def ex2SarwB2301 : NonemptyBallot (Fin 4) := ⟨[2, 3, 0, 1], by decide, by decide⟩
private def ex2SarwB301 : NonemptyBallot (Fin 4) := ⟨[3, 0, 1], by decide, by decide⟩
private def ex2SarwB32 : NonemptyBallot (Fin 4) := ⟨[3, 2], by decide, by decide⟩
private def ex2SarwB321 : NonemptyBallot (Fin 4) := ⟨[3, 2, 1], by decide, by decide⟩

private lemma ex2_sarwAux_nil_eq_zero {x : Option (Fin 4)} {V : Finset (Fin 4)} {c : Fin 4}
    (hnone : ex2Mat x none = 0) (hc : c ∉ V) (hpos : 0 < ex2Mat x (some c)) :
    sarwAux ex2Mat x V [] = 0 := by
  have hnn : ∀ y : Fin 4, 0 ≤ ex2Mat x (some y) := fun y ↦ by
    rcases x with _ | x
    · fin_cases y <;> norm_num [ex2Mat]
    · fin_cases x <;> fin_cases y <;> norm_num [ex2Mat]
  have hle : ex2Mat x (some c) ≤ ∑ y ∈ Finset.univ \ V, ex2Mat x (some y) :=
    Finset.single_le_sum (fun y _ ↦ hnn y) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hc⟩)
  have hne : sarwAvailMass ex2Mat x V ≠ 0 := by
    rw [sarwAvailMass_def]
    linarith
  simp only [sarwAux_nil, hne, ↓reduceIte, hnone, zero_div]

private lemma ex2_sarw_zero_of_not_mem (σ : NonemptyBallot (Fin 4))
    (hnot : σ ∉ ({ex2SarwB2, ex2SarwB21, ex2SarwB2301, ex2SarwB301, ex2SarwB32, ex2SarwB321} :
      Finset (NonemptyBallot (Fin 4)))) :
    sarwBallotProb ex2Mat σ = 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
  rcases hnot with ⟨h2, h21, h2301, h301, h32, h321⟩
  rcases σ with ⟨l, hnd, hne⟩
  rw [sarwBallotProb_def]
  rcases l with _ | ⟨a, t1⟩
  · exact absurd rfl hne
  · fin_cases a
    · simp [sarwAux_cons, ex2Mat]
    · simp [sarwAux_cons, ex2Mat]
    · rcases t1 with _ | ⟨b, t2⟩
      · exact absurd (Subtype.ext rfl) h2
      · fin_cases b
        · simp [sarwAux_cons, ex2Mat]
        · rcases t2 with _ | ⟨c, t3⟩
          · exact absurd (Subtype.ext rfl) h21
          · fin_cases c <;> simp [sarwAux_cons, ex2Mat]
        · simp at hnd
        · rcases t2 with _ | ⟨c, t3⟩
          · simp only [sarwAux_cons]
            rw [ex2_sarwAux_nil_eq_zero (c := 0) (by simp [ex2Mat]) (by decide)
              (by norm_num [ex2Mat])]
            simp
          · fin_cases c
            · rcases t3 with _ | ⟨d, t4⟩
              · simp only [sarwAux_cons]
                rw [ex2_sarwAux_nil_eq_zero (c := 1) (by simp [ex2Mat]) (by decide)
                  (by norm_num [ex2Mat])]
                simp
              · fin_cases d
                · simp at hnd
                · rcases t4 with _ | ⟨e, t5⟩
                  · exact absurd (Subtype.ext rfl) h2301
                  · fin_cases e <;> simp at hnd
                · simp at hnd
                · simp at hnd
            · simp [sarwAux_cons, ex2Mat]
            · simp at hnd
            · simp at hnd
    · rcases t1 with _ | ⟨b, t2⟩
      · simp only [sarwAux_cons]
        rw [ex2_sarwAux_nil_eq_zero (c := 0) (by simp [ex2Mat]) (by decide) (by norm_num [ex2Mat])]
        simp
      · fin_cases b
        · rcases t2 with _ | ⟨c, t3⟩
          · simp only [sarwAux_cons]
            rw [ex2_sarwAux_nil_eq_zero (c := 1) (by simp [ex2Mat]) (by decide)
              (by norm_num [ex2Mat])]
            simp
          · fin_cases c
            · simp at hnd
            · rcases t3 with _ | ⟨d, t4⟩
              · exact absurd (Subtype.ext rfl) h301
              · fin_cases d
                · simp at hnd
                · simp at hnd
                · simp [sarwAux_cons, ex2Mat]
                · simp at hnd
            · simp [sarwAux_cons, ex2Mat]
            · simp at hnd
        · simp [sarwAux_cons, ex2Mat]
        · rcases t2 with _ | ⟨c, t3⟩
          · exact absurd (Subtype.ext rfl) h32
          · fin_cases c
            · simp [sarwAux_cons, ex2Mat]
            · rcases t3 with _ | ⟨d, t4⟩
              · exact absurd (Subtype.ext rfl) h321
              · fin_cases d
                · simp [sarwAux_cons, ex2Mat]
                · simp at hnd
                · simp at hnd
                · simp at hnd
            · simp at hnd
            · simp at hnd
        · simp at hnd

private lemma ex2_sarw_probs :
    sarwBallotProb ex2Mat ex2SarwB2 = 418 / 529 ∧
    sarwBallotProb ex2Mat ex2SarwB21 = 22 / 529 ∧
    sarwBallotProb ex2Mat ex2SarwB2301 = 66 / 529 ∧
    sarwBallotProb ex2Mat ex2SarwB301 = 3 / 92 ∧
    sarwBallotProb ex2Mat ex2SarwB32 = 19 / 1840 ∧
    sarwBallotProb ex2Mat ex2SarwB321 = 1 / 1840 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [sarwBallotProb_def, ex2SarwB2, sarwAux_cons, sarwAux_nil, sarwAvailMass_def,
      Fin.sum_univ_four, ex2Mat]
    norm_num
  · simp [sarwBallotProb_def, ex2SarwB21, sarwAux_cons, sarwAux_nil, sarwAvailMass_def,
      Fin.sum_univ_four, ex2Mat]
    norm_num
  · simp [sarwBallotProb_def, ex2SarwB2301, sarwAux_cons, sarwAux_nil, sarwAvailMass_def,
      Fin.sum_univ_four, ex2Mat]
    norm_num
  · simp [sarwBallotProb_def, ex2SarwB301, sarwAux_cons, sarwAux_nil, sarwAvailMass_def,
      Fin.sum_univ_four, ex2Mat]
    norm_num
  · simp [sarwBallotProb_def, ex2SarwB32, sarwAux_cons, sarwAux_nil, sarwAvailMass_def,
      Fin.sum_univ_four, ex2Mat]
    norm_num
  · simp [sarwBallotProb_def, ex2SarwB321, sarwAux_cons, sarwAux_nil, sarwAvailMass_def,
      Fin.sum_univ_four, ex2Mat]
    norm_num

/-- **Appendix B, Example 2** (L842–848): under `sarw`, expected generated ballot length can
strictly exceed the original average ballot length (`34 / 23 < 63163 / 42320`). -/
theorem sarw_ballot_length_can_increase :
    avgBallotLength appendixB2Profile = 34 / 23 ∧
    distAvgLength (genBallotDist .sarw (successionMatrix appendixB2Profile)) = 63163 / 42320 ∧
    avgBallotLength appendixB2Profile <
      distAvgLength (genBallotDist .sarw (successionMatrix appendixB2Profile)) := by
  have hL : avgBallotLength appendixB2Profile = 34 / 23 := by
    rw [avgBallotLength_def, appendixB2Profile_def]
    simp [ex2B2, ex2B2301, ex2B321]
    norm_num
  have hP_ne : appendixB2Profile ≠ 0 := by
    rw [appendixB2Profile_def]; decide
  have hment : ∀ i : Fin 4, ∃ σ ∈ appendixB2Profile, i ∈ σ.1 := by
    intro i; fin_cases i
    · exact ⟨ex2B2301, by simp [appendixB2Profile_def], by decide⟩
    · exact ⟨ex2B2301, by simp [appendixB2Profile_def], by decide⟩
    · exact ⟨ex2B2, by simp [appendixB2Profile_def], by decide⟩
    · exact ⟨ex2B2301, by simp [appendixB2Profile_def], by decide⟩
  have hstoch : ProbabilityTheory.IsStochasticMatrix ex2Mat :=
    ex2_successionMatrix_eq ▸ isStochasticMatrix_successionMatrix hP_ne hment
  have hstar : ex2Mat none none = 0 := by simp [ex2Mat]
  let S : Finset (NonemptyBallot (Fin 4)) :=
    {ex2SarwB2, ex2SarwB21, ex2SarwB2301, ex2SarwB301, ex2SarwB32, ex2SarwB321}
  have hdist_eq : distAvgLength (genBallotDist .sarw (successionMatrix appendixB2Profile)) =
      63163 / 42320 := by
    rw [ex2_successionMatrix_eq, distAvgLength_def]
    simp_rw [genBallotDist_sarw_toReal hstoch hstar]
    rw [← Finset.sum_subset (Finset.subset_univ S) fun σ _ hnot ↦ by
      rw [ex2_sarw_zero_of_not_mem σ hnot]; simp]
    dsimp only [S]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    obtain ⟨p2, p21, p2301, p301, p32, p321⟩ := ex2_sarw_probs
    rw [p2, p21, p2301, p301, p32, p321]
    simp [ex2SarwB2, ex2SarwB21, ex2SarwB2301, ex2SarwB301, ex2SarwB32, ex2SarwB321]
    norm_num
  exact ⟨hL, hdist_eq, by linarith⟩

end AppendixBExamples

end Papers.arxiv_2610_33035

end
