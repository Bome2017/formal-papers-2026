module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lucía Asencio-Martín and Paloma López-Larios,
"Groups with finitely many shortlex cones", arXiv:2607.14036 (v1),
https://arxiv.org/abs/2607.14036. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2607_14036.CannonOrderings
public import Papers.arxiv_2607_14036.ShortlexFFTP

/-!
# Shortlex FFTP Classification on Cannon's Group and Introductory Theorem B

This module completes the classification of total orderings on $\{a, a^{-1}, t\}$ for Cannon's group
$G = \langle a, t \mid t^2 = 1,\, a t a t = t a t a \rangle$ from Section 4
(`sec_fftp_vs_slfftp.tex`, lines 24–43 and 99–118) and bundles
Introductory Theorem B (`sec_intro.tex`, lines 22–24) of Lucía
Asencio-Martín and Paloma López-Larios, *Groups with finitely many shortlex cones*
(`arXiv:2607.14036v1`):

- **Non-SL-FFTP orderings (Proposition 4.2, Remark 4.3)**:
  `CannonGroup.not_hasSLFFTP_cannonOrderATAInv` ($a < t < a^{-1}$) and
  `CannonGroup.not_hasSLFFTP_cannonOrderAInvTA` ($a^{-1} < t < a$).
- **SL-FFTP orderings with constant $K = 3$ (Proposition 4.5)**:
  `CannonGroup.hasSLFFTPWith_three_cannonOrderAAInvT` ($a < a^{-1} < t$),
  `CannonGroup.hasSLFFTPWith_three_cannonOrderAInvAT` ($a^{-1} < a < t$),
  `CannonGroup.hasSLFFTPWith_three_cannonOrderTAAInv` ($t < a < a^{-1}$),
  `CannonGroup.hasSLFFTPWith_three_cannonOrderTAInvA` ($t < a^{-1} < a$), and their `HasSLFFTP`
  corollaries.
- **Introductory Theorem B**: `CannonGroup.cannonGroup_intro_theorem_b` and existential
  formulation `exists_group_not_hasFFTP_some_hasSLFFTP_always_regular`.

## Main declarations

- `CannonGroup.not_hasSLFFTP_cannonOrderATAInv`, `CannonGroup.not_hasSLFFTP_cannonOrderAInvTA`.
- `CannonGroup.hasSLFFTPWith_three_of_lt_genT`, `CannonGroup.hasSLFFTPWith_three_of_genT_lt`,
  `CannonGroup.hasSLFFTPWith_three_cannonOrderAAInvT`,
  `CannonGroup.hasSLFFTPWith_three_cannonOrderAInvAT`,
  `CannonGroup.hasSLFFTPWith_three_cannonOrderTAAInv`,
  `CannonGroup.hasSLFFTPWith_three_cannonOrderTAInvA`,
  `CannonGroup.hasSLFFTP_cannonOrderAAInvT`, `CannonGroup.hasSLFFTP_cannonOrderAInvAT`,
  `CannonGroup.hasSLFFTP_cannonOrderTAAInv`, `CannonGroup.hasSLFFTP_cannonOrderTAInvA`,
  `CannonGroup.hasSLFFTP_cannonGenSet_iff`.
- `CannonGroup.cannonGroup_intro_theorem_b`,
  `Papers.arxiv_2607_14036.exists_group_not_hasFFTP_some_hasSLFFTP_always_regular`.

## Source correspondence

Corresponds to Section 1 (`sec_intro.tex`, lines 22–24) and
Section 4 (`sec_fftp_vs_slfftp.tex`, lines 24–43 and 99–118):
- Proposition 4.2 (`sec_fftp_vs_slfftp.tex:24-40`):
  `CannonGroup.not_hasSLFFTP_cannonOrderATAInv`.
- Remark 4.3 (`sec_fftp_vs_slfftp.tex:41-43`):
  `CannonGroup.not_hasSLFFTP_cannonOrderAInvTA`.
- Proposition 4.5 (`sec_fftp_vs_slfftp.tex:100-118`):
  `CannonGroup.hasSLFFTPWith_three_cannonOrderAAInvT`, `_AInvAT`, `_TAAInv`, `_TAInvA` and their
  `HasSLFFTP` counterparts.
- Theorem B (`sec_intro.tex:22-24`): `CannonGroup.cannonGroup_intro_theorem_b` and
  `exists_group_not_hasFFTP_some_hasSLFFTP_always_regular`.
-/

@[expose] public section

namespace Papers.arxiv_2607_14036

open scoped Computability Pointwise

namespace CannonGroup

/-! ### 1. Failure of SL-FFTP for `a < t < a⁻¹` and `a⁻¹ < t < a` -/

private lemma false_of_lex_cons_ne {α : Type*} [LinearOrder α] {p : List α} {a b : α}
    {as bs : List α} (hne : a ≠ b) (hnot : ¬ a < b)
    (h : List.Lex (· < ·) (p ++ a :: as) (p ++ b :: bs)) : False := by
  rw [list_lex_append_left_iff] at h
  cases h with
  | rel hab => exact hnot hab
  | cons _ => exact hne rfl

private lemma twisted_shortlex_impossible
    (ord : LinearOrder ↥(cannonGenSet ∪ cannonGenSet⁻¹))
    {x y : ℤ} {lx ly : ↥(cannonGenSet ∪ cannonGenSet⁻¹)}
    (hlx_ne : lx ≠ genT) (hly_ne : ly ≠ genT)
    (hlx_ord : ord.lt genT lx) (hly_ord : ord.lt ly genT)
    (hx_head : ∀ x₁ x₂ : ℤ, x₁ + x₂ = x → x₁.natAbs + x₂.natAbs = x.natAbs → x₁ ≠ 0 →
      ∃ ws, genAPow x₁ = lx :: ws)
    (hy_split : ∀ y₁ y₂ : ℤ, y₁ + y₂ = y → y₁.natAbs + y₂.natAbs = y.natAbs → y₁ ≠ y →
      ∃ ws, genAPow y = genAPow y₁ ++ ly :: ws)
    {w' : List ↥(cannonGenSet ∪ cannonGenSet⁻¹)}
    (ht3 : countGenT w' = 3)
    (heval : wordEval w' = wordEval ([genT] ++ genAPow y ++ [genT] ++ genAPow x ++ [genT]))
    (hlt : @List.Shortlex _ (fun a b ↦ ord.lt a b) w'
      ([genT] ++ genAPow y ++ [genT] ++ genAPow x ++ [genT])) : False := by
  let instOrd := ord
  let w := [genT] ++ genAPow y ++ [genT] ++ genAPow x ++ [genT]
  have hw_len : ([genT] ++ genAPow y ++ [genT] ++ genAPow x ++ [genT]).length =
      x.natAbs + y.natAbs + 3 := by simp; omega
  have hw_eval : wordEval w = cannonA ^ x * cannonT * cannonA ^ y := by
    apply ext_cannonCoords <;> simp [w]
  have hcx : cannonX (wordEval w') = x := by rw [heval, hw_eval]; simp
  have hcy : cannonY (wordEval w') = y := by rw [heval, hw_eval]; simp
  have hbound := natAbs_cannonCoords_add_countGenT_le_length w'
  rw [hcx, hcy, ht3] at hbound
  rcases List.shortlex_def.mp hlt with hlt_len | ⟨hw'_len, hlex⟩
  · omega
  · have hw'_len' : w'.length = x.natAbs + y.natAbs + 3 := by omega
    rw [← hcx, ← hcy] at hw'_len'
    obtain ⟨x₁, y₁, x₂, y₂, hxsum, hysum, hxabs, hyabs, hw'_eq⟩ :=
      exists_genAPow_of_countGenT_eq_three ht3 hw'_len'
    rw [hcx] at hxsum hxabs; rw [hcy] at hysum hyabs
    by_cases hx₁ : x₁ = 0
    · rw [hx₁, genAPow_zero, List.nil_append] at hw'_eq
      have hx₂ : x₂ = x := by omega
      rw [hx₂] at hw'_eq
      by_cases hy₁ : y₁ = y
      · have hy₂ : y₂ = 0 := by omega
        rw [hy₁, hy₂, genAPow_zero, List.append_nil] at hw'_eq
        rw [hw'_eq] at hlex; exact irrefl_of (List.Lex (· < ·)) w hlex
      · obtain ⟨ws, hsplit⟩ := hy_split y₁ y₂ hysum hyabs hy₁
        have hw'_rw : w' = ([genT] ++ genAPow y₁) ++
            genT :: (genAPow x ++ [genT] ++ genAPow y₂) := by
          simp [hw'_eq, List.append_assoc]
        have hw_rw : [genT] ++ genAPow y ++ [genT] ++ genAPow x ++ [genT] =
            ([genT] ++ genAPow y₁) ++ ly :: (ws ++ [genT] ++ genAPow x ++ [genT]) := by
          simp [hsplit, List.append_assoc]
        rw [hw'_rw, hw_rw] at hlex
        exact false_of_lex_cons_ne hly_ne.symm hly_ord.asymm hlex
    · obtain ⟨ws, hhead⟩ := hx_head x₁ x₂ hxsum hxabs hx₁
      have hw'_rw : w' = [] ++ lx :: (ws ++ [genT] ++ genAPow y₁ ++ [genT] ++ genAPow x₂ ++
          [genT] ++ genAPow y₂) := by
        simp [hw'_eq, hhead, List.append_assoc]
      have hw_rw : [genT] ++ genAPow y ++ [genT] ++ genAPow x ++ [genT] =
          [] ++ genT :: (genAPow y ++ [genT] ++ genAPow x ++ [genT]) := by simp
      rw [hw'_rw, hw_rw] at hlex
      exact false_of_lex_cons_ne hlx_ne hlx_ord.asymm hlex

private lemma not_hasSLFFTP_twisted_witness
    (ord : LinearOrder ↥(cannonGenSet ∪ cannonGenSet⁻¹))
    (x y : ℕ → ℤ) (hx_abs : ∀ n, (x n).natAbs = n) (hy_abs : ∀ n, (y n).natAbs = n)
    (h3 : ∀ n w', countGenT w' = 3 →
      wordEval w' = wordEval ([genT] ++ genAPow (y n) ++ [genT] ++ genAPow (x n) ++ [genT]) →
      @List.Shortlex _ (fun a b ↦ ord.lt a b) w'
        ([genT] ++ genAPow (y n) ++ [genT] ++ genAPow (x n) ++ [genT]) → False) :
    ¬ @HasSLFFTP _ _ cannonGenSet ord := by
  let instOrd := ord
  intro hSL
  obtain ⟨K, hK⟩ := hasSLFFTP_iff_exists_nat.mp hSL
  let n : ℕ := K + 1
  let w := [genT] ++ genAPow (y n) ++ [genT] ++ genAPow (x n) ++ [genT]
  have hw_eval : wordEval w = cannonA ^ x n * cannonT * cannonA ^ y n := by
    apply ext_cannonCoords <;> simp [w]
  have hw_len : w.length = 2 * n + 3 := by simp [w, hx_abs n, hy_abs n]; omega
  have hw_not_mem : w ∉ shortlexLanguage cannonGenSet := by
    intro hmem
    have hwl := length_eq_wordLength_of_mem_shortlexLanguage cannonGenSet_finite
      closure_cannonGenSet hmem
    rw [hw_len, hw_eval, wordLength_cannonGenSet_eq] at hwl
    simp [hx_abs n, hy_abs n] at hwl; omega
  obtain ⟨w', hw'_ft, hw'_eval, hw'_lt⟩ := hK.2 w hw_not_mem
  have hcx : cannonX (wordEval w') = x n := by rw [hw'_eval, hw_eval]; simp
  have hcy : cannonY (wordEval w') = y n := by rw [hw'_eval, hw_eval]; simp
  have hbound := natAbs_cannonCoords_add_countGenT_le_length w'
  rw [hcx, hcy, hx_abs n, hy_abs n] at hbound
  have hlen_le : w'.length ≤ 2 * n + 3 := by
    rw [← hw_len]
    rcases List.shortlex_def.mp hw'_lt with hlt | ⟨heq, _⟩
    exacts [hlt.le, heq.le]
  have hpar : countGenT w' % 2 = 1 := by
    have hp := countGenT_mod_two_eq_of_wordEval_eq hw'_eval
    have htw : countGenT w = 3 := by simp [w]
    rw [htw] at hp; exact hp
  have ht13 : countGenT w' = 1 ∨ countGenT w' = 3 := by omega
  rcases ht13 with ht1 | ht3
  · obtain ⟨u, v, rfl, hu0, hv0⟩ := exists_append_genT_of_countGenT_eq_succ ht1
    obtain ⟨heu, _⟩ := wordEval_eq_cannonA_zpow_of_countGenT_eq_zero hu0
    obtain ⟨hev, _⟩ := wordEval_eq_cannonA_zpow_of_countGenT_eq_zero hv0
    have heval_uv : wordEval (u ++ [genT] ++ v) =
        cannonA ^ cannonX (wordEval u) * cannonT * cannonA ^ cannonX (wordEval v) := by
      conv_lhs => rw [wordEval_append, wordEval_append, wordEval_singleton, val_genT, heu, hev]
    have hcx_u : cannonX (wordEval u) = x n := by
      have hx := congrArg cannonX heval_uv
      rw [hcx] at hx; simpa using hx.symm
    have hu_eval : wordEval u = cannonA ^ x n := by rw [heu, hcx_u]
    obtain ⟨_, gRep, _, _, _, hg_dist⟩ :=
      (wordsAsyncFellowTravel_iff_wordLength_le closure_cannonGenSet).mp hw'_ft
    let j : Fin ((u ++ [genT] ++ v).length + 1) := ⟨u.length, by simp⟩
    have hj_vert : wordVert 1 (u ++ [genT] ++ v) j.1 = cannonA ^ x n := by
      change wordVert 1 (u ++ [genT] ++ v) u.length = cannonA ^ x n
      rw [wordVert_one, List.append_assoc, List.take_left' rfl, hu_eval]
    have hd_nat :
        Group.wordLength cannonGenSet ((cannonA ^ x n)⁻¹ * wordEval (w.take (gRep j).1)) ≤ K := by
      have hd := hg_dist j
      rw [hj_vert, wordVert_one] at hd
      exact_mod_cast hd
    have hd_ge := min_le_wordLength_cannonTwistedWord_prefix (x n) (y n) (gRep j).1
    rw [hx_abs n, hy_abs n, min_self] at hd_ge
    dsimp only [n, w] at hd_nat hd_ge; omega
  · exact h3 n w' ht3 hw'_eval hw'_lt

private lemma genAPow_head_of_neg {x₁ : ℤ} (hx : x₁ < 0) :
    ∃ ws, genAPow x₁ = genAInv :: ws := by
  refine ⟨List.replicate (x₁.natAbs - 1) genAInv, ?_⟩
  rw [genAPow_def]; split_ifs
  · omega
  · conv_lhs => rw [show x₁.natAbs = (x₁.natAbs - 1) + 1 by omega, List.replicate_succ]

private lemma genAPow_head_of_pos {x₁ : ℤ} (hx : 0 < x₁) :
    ∃ ws, genAPow x₁ = genA :: ws := by
  refine ⟨List.replicate (x₁.natAbs - 1) genA, ?_⟩
  rw [genAPow_def]; split_ifs
  · conv_lhs => rw [show x₁.natAbs = (x₁.natAbs - 1) + 1 by omega, List.replicate_succ]
  · omega

private lemma genAPow_split_pos {y y₁ y₂ : ℤ} (hy : 0 < y) (hs : y₁ + y₂ = y)
    (ha : y₁.natAbs + y₂.natAbs = y.natAbs) (hne : y₁ ≠ y) :
    ∃ ws, genAPow y = genAPow y₁ ++ genA :: ws := by
  have hy₁ : 0 ≤ y₁ := by omega
  refine ⟨List.replicate (y.natAbs - y₁.natAbs - 1) genA, ?_⟩
  rw [genAPow_def, genAPow_def]; split_ifs <;> try omega
  rw [← List.replicate_succ, ← List.replicate_add]; congr 1; omega

private lemma genAPow_split_neg {y y₁ y₂ : ℤ} (hy : y < 0) (hs : y₁ + y₂ = y)
    (ha : y₁.natAbs + y₂.natAbs = y.natAbs) (hne : y₁ ≠ y) :
    ∃ ws, genAPow y = genAPow y₁ ++ genAInv :: ws := by
  have hy₁ : y₁ ≤ 0 := by omega
  refine ⟨List.replicate (y.natAbs - y₁.natAbs - 1) genAInv, ?_⟩
  rcases eq_or_lt_of_le hy₁ with rfl | hneg
  · rw [genAPow_zero, List.nil_append, genAPow_def]; split_ifs <;> try omega
    rw [← List.replicate_succ]; congr 1; omega
  · rw [genAPow_def, genAPow_def]; split_ifs <;> try omega
    rw [← List.replicate_succ, ← List.replicate_add]; congr 1; omega

private lemma not_hasSLFFTP_of_genA_lt_genT_lt_genAInv
    (ord : LinearOrder ↥(cannonGenSet ∪ cannonGenSet⁻¹))
    (hAT : ord.lt genA genT) (hTI : ord.lt genT genAInv) :
    ¬ @HasSLFFTP _ _ cannonGenSet ord := by
  refine not_hasSLFFTP_twisted_witness ord (fun n ↦ -(n : ℤ)) (fun n ↦ (n : ℤ))
    (fun n ↦ Int.natAbs_neg _) (fun n ↦ Int.natAbs_natCast _) fun n w' ht3 heval hlt ↦ ?_
  refine twisted_shortlex_impossible ord (lx := genAInv) (ly := genA)
    genAInv_ne_genT genA_ne_genT hTI hAT
    (fun x₁ _ hxsum hxabs hx₁ ↦ genAPow_head_of_neg (by omega))
    (fun y₁ y₂ hysum hyabs hy₁ ↦ genAPow_split_pos (by omega) hysum hyabs hy₁)
    ht3 heval hlt

private lemma not_hasSLFFTP_of_genAInv_lt_genT_lt_genA
    (ord : LinearOrder ↥(cannonGenSet ∪ cannonGenSet⁻¹))
    (hIT : ord.lt genAInv genT) (hTA : ord.lt genT genA) :
    ¬ @HasSLFFTP _ _ cannonGenSet ord := by
  refine not_hasSLFFTP_twisted_witness ord (fun n ↦ (n : ℤ)) (fun n ↦ -(n : ℤ))
    (fun n ↦ Int.natAbs_natCast _) (fun n ↦ Int.natAbs_neg _) fun n w' ht3 heval hlt ↦ ?_
  refine twisted_shortlex_impossible ord (lx := genA) (ly := genAInv)
    genA_ne_genT genAInv_ne_genT hTA hIT
    (fun x₁ _ hxsum hxabs hx₁ ↦ genAPow_head_of_pos (by omega))
    (fun y₁ y₂ hysum hyabs hy₁ ↦ genAPow_split_neg (by omega) hysum hyabs hy₁)
    ht3 heval hlt

/-- Under the ordering $a < t < a^{-1}$ (`cannonOrderATAInv`), Cannon's group does not satisfy
`HasSLFFTP`. -/
theorem not_hasSLFFTP_cannonOrderATAInv : ¬ @HasSLFFTP _ _ cannonGenSet cannonOrderATAInv :=
  not_hasSLFFTP_of_genA_lt_genT_lt_genAInv cannonOrderATAInv
    cannonOrderATAInv_lt.1 cannonOrderATAInv_lt.2

/-- Under the ordering $a^{-1} < t < a$ (`cannonOrderAInvTA`), Cannon's group does not satisfy
`HasSLFFTP`. -/
theorem not_hasSLFFTP_cannonOrderAInvTA : ¬ @HasSLFFTP _ _ cannonGenSet cannonOrderAInvTA :=
  not_hasSLFFTP_of_genAInv_lt_genT_lt_genA cannonOrderAInvTA
    cannonOrderAInvTA_lt.1 cannonOrderAInvTA_lt.2

/-! ### 2. Positive SL-FFTP for the Four Remaining Orderings (`K = 3`) -/

private lemma wordLength_inv_mul_letter_mul_le (u : CannonGroup)
    {s : ↥(cannonGenSet ∪ cannonGenSet⁻¹)} (hs : s = genA ∨ s = genAInv) :
    Group.wordLength cannonGenSet (u⁻¹ * ((s : CannonGroup) * u)) ≤ 3 := by
  rw [wordLength_cannonGenSet_eq]
  rcases hs with rfl | rfl <;> cases h : cannonTopLayer u <;> simp [h]

private lemma letter_comm_countGenT_zero {s : ↥(cannonGenSet ∪ cannonGenSet⁻¹)}
    (hs : s = genA ∨ s = genAInv) {m : List ↥(cannonGenSet ∪ cannonGenSet⁻¹)}
    (hm : countGenT m = 0) :
    (s : CannonGroup) * (cannonT * wordEval m * cannonT) =
      cannonT * wordEval m * cannonT * (s : CannonGroup) := by
  obtain ⟨hm_eval, _⟩ := wordEval_eq_cannonA_zpow_of_countGenT_eq_zero hm
  rw [hm_eval]
  rcases hs with rfl | rfl
  · simpa [val_genA] using cannonA_pow_conj_cannonT 1 (cannonX (wordEval m))
  · simpa [val_genAInv] using cannonA_pow_conj_cannonT (-1) (cannonX (wordEval m))

private lemma wordEval_shift_block {s : ↥(cannonGenSet ∪ cannonGenSet⁻¹)}
    (hs : s = genA ∨ s = genAInv) {m : List ↥(cannonGenSet ∪ cannonGenSet⁻¹)}
    (hm : countGenT m = 0) :
    wordEval ([s] ++ [genT] ++ m ++ [genT]) = wordEval ([genT] ++ m ++ [genT] ++ [s]) := by
  have hc := letter_comm_countGenT_zero hs hm
  simpa [wordEval_append, wordEval_singleton, val_genT, mul_assoc] using hc

private lemma wordsAsyncFellowTravel_three_shift_block
    {s : ↥(cannonGenSet ∪ cannonGenSet⁻¹)} (hs : s = genA ∨ s = genAInv)
    {m : List ↥(cannonGenSet ∪ cannonGenSet⁻¹)} (hm : countGenT m = 0) :
    WordsAsyncFellowTravel 3 ([s] ++ [genT] ++ m ++ [genT]) ([genT] ++ m ++ [genT] ++ [s]) := by
  let mid := [genT] ++ m ++ [genT]
  let lhs := [s] ++ mid
  let rhs := mid ++ [s]
  change WordsAsyncFellowTravel 3 lhs rhs
  have heval_comm : wordEval rhs = (s : CannonGroup) * wordEval mid := by
    have hc := wordEval_shift_block hs hm
    simpa [lhs, rhs, mid, wordEval_append, wordEval_singleton] using hc.symm
  let f : Fin (lhs.length + 1) → Fin (rhs.length + 1) :=
    fun i ↦ ⟨i.1 - 1, by have hi := i.2; simp only [lhs, rhs, List.length_append] at hi ⊢; omega⟩
  let g : Fin (rhs.length + 1) → Fin (lhs.length + 1) :=
    fun j ↦ ⟨min (j.1 + 1) (mid.length + 1),
      by simp only [lhs, List.length_append, List.length_singleton]; omega⟩
  refine ⟨f, g, fun a b hab ↦ Nat.sub_le_sub_right hab 1,
    fun a b hab ↦ min_le_min (Nat.add_le_add_right hab 1) le_rfl, fun i ↦ ?_, fun j ↦ ?_⟩
  · rcases i with ⟨_ | k, hk⟩
    · simp only [zero_tsub, f, wordVert_zero]
      exact SimpleGraph.WalkDistLe.refl (by norm_num) (1 : CannonGroup)
    · have hk_le : k ≤ mid.length := by simp [lhs] at hk; omega
      have hvl : wordVert 1 lhs (k + 1) = (s : CannonGroup) * wordVert 1 mid k := by
        simp [lhs, wordVert_def]
      have hvr : wordVert 1 rhs (f ⟨k + 1, hk⟩).1 = wordVert 1 mid k := by
        simp only [f, Nat.add_sub_cancel, rhs]
        exact wordVert_append_of_le 1 [s] hk_le
      rw [hvl, hvr]
      exact (((SimpleGraph.walkDistLe_mulCayley_iff_wordLength_le closure_cannonGenSet).mpr
        (by norm_cast; exact wordLength_inv_mul_letter_mul_le (wordVert 1 mid k) hs))).symm
  · by_cases hj : j.1 ≤ mid.length
    · have hvr : wordVert 1 rhs j.1 = wordVert 1 mid j.1 := wordVert_append_of_le 1 [s] hj
      have hvl : wordVert 1 lhs (g j).1 = (s : CannonGroup) * wordVert 1 mid j.1 := by
        have hmin : min (j.1 + 1) (mid.length + 1) = j.1 + 1 := min_eq_left (by omega)
        simp [g, hmin, lhs, wordVert_def]
      rw [hvr, hvl]
      exact (SimpleGraph.walkDistLe_mulCayley_iff_wordLength_le closure_cannonGenSet).mpr
        (by norm_cast; exact wordLength_inv_mul_letter_mul_le (wordVert 1 mid j.1) hs)
    · have hj_eq : j.1 = mid.length + 1 := by
        have hlt := j.2; simp [rhs] at hlt; omega
      have hmin : min (j.1 + 1) (mid.length + 1) = mid.length + 1 := by omega
      have hlen_rhs : rhs.length ≤ mid.length + 1 := by simp [rhs]
      have hlen_lhs : lhs.length ≤ mid.length + 1 := by simp [lhs]
      have hvr : wordVert (1 : CannonGroup) rhs j.1 = wordEval rhs := by
        rw [hj_eq, wordVert_of_length_le (1 : CannonGroup) hlen_rhs, one_mul]
      have hvl : wordVert (1 : CannonGroup) lhs (g j).1 = wordEval lhs := by
        simp only [g, hmin]; rw [wordVert_of_length_le (1 : CannonGroup) hlen_lhs, one_mul]
      rw [hvr, hvl, heval_comm]
      have hlhs_ev : wordEval lhs = (s : CannonGroup) * wordEval mid := by simp [lhs]
      rw [hlhs_ev]
      exact SimpleGraph.WalkDistLe.refl (by norm_num) _

private lemma wordsAsyncFellowTravel_three_cancel_endpoints
    {s₁ s₂ : ↥(cannonGenSet ∪ cannonGenSet⁻¹)} (hs₁ : s₁ = genA ∨ s₁ = genAInv)
    (u : List ↥(cannonGenSet ∪ cannonGenSet⁻¹))
    (heval_comm : (s₁ : CannonGroup) * wordEval u * (s₂ : CannonGroup) = wordEval u) :
    WordsAsyncFellowTravel 3 ([s₁] ++ u ++ [s₂]) u := by
  let lhs := [s₁] ++ u ++ [s₂]
  let f : Fin (lhs.length + 1) → Fin (u.length + 1) :=
    fun i ↦ ⟨min (i.1 - 1) u.length, Nat.lt_succ_of_le (min_le_right _ _)⟩
  let g : Fin (u.length + 1) → Fin (lhs.length + 1) :=
    fun j ↦ ⟨j.1 + 1, by simp only [lhs, List.length_append, List.length_singleton]; omega⟩
  refine ⟨f, g, fun a b hab ↦ min_le_min (Nat.sub_le_sub_right hab 1) le_rfl,
    fun a b hab ↦ Nat.add_le_add_right hab 1, fun i ↦ ?_, fun j ↦ ?_⟩
  · rcases i with ⟨_ | k, hk⟩
    · simp only [zero_tsub, Nat.zero_min, f, wordVert_zero]
      exact SimpleGraph.WalkDistLe.refl (by norm_num) (1 : CannonGroup)
    · by_cases hk_le : k ≤ u.length
      · have hmin : min ((k + 1) - 1) u.length = k := by omega
        have hvl : wordVert 1 lhs (k + 1) = (s₁ : CannonGroup) * wordVert 1 u k := by
          have hpre : lhs.take (k + 1) = s₁ :: u.take k := by
            dsimp only [lhs]
            rw [List.append_assoc, List.singleton_append, List.take_succ_cons,
              List.take_append_of_le_length hk_le]
          simp [wordVert_def, hpre, wordEval_cons]
        have hvr : wordVert 1 u (f ⟨k + 1, hk⟩).1 = wordVert 1 u k := by
          change wordVert 1 u (min ((k + 1) - 1) u.length) = wordVert 1 u k
          rw [hmin]
        rw [hvl, hvr]
        exact ((SimpleGraph.walkDistLe_mulCayley_iff_wordLength_le closure_cannonGenSet).mpr
          (by norm_cast; exact wordLength_inv_mul_letter_mul_le (wordVert 1 u k) hs₁)).symm
      · have hk_eq : k = u.length + 1 := by simp at hk; omega
        have hmin : min ((k + 1) - 1) u.length = u.length := by omega
        have hvl : wordVert (1 : CannonGroup) lhs (k + 1) = wordEval u := by
          rw [hk_eq, show u.length + 1 + 1 = lhs.length by simp [lhs], wordVert_length]
          simpa [lhs, wordEval_append, wordEval_singleton, mul_assoc] using heval_comm
        have hvr : wordVert (1 : CannonGroup) u (f ⟨k + 1, hk⟩).1 = wordEval u := by
          change wordVert (1 : CannonGroup) u (min ((k + 1) - 1) u.length) = wordEval u
          rw [hmin, wordVert_length, one_mul]
        rw [hvl, hvr]
        exact SimpleGraph.WalkDistLe.refl (by norm_num) _
  · have hvl : wordVert 1 lhs (g j).1 = (s₁ : CannonGroup) * wordVert 1 u j.1 := by
      have hj_le : j.1 ≤ u.length := Nat.lt_succ_iff.mp j.2
      have hpre : lhs.take (j.1 + 1) = s₁ :: u.take j.1 := by
        dsimp only [lhs]
        rw [List.append_assoc, List.singleton_append, List.take_succ_cons,
          List.take_append_of_le_length hj_le]
      simp [g, wordVert_def, hpre, wordEval_cons]
    rw [hvl]
    exact (SimpleGraph.walkDistLe_mulCayley_iff_wordLength_le closure_cannonGenSet).mpr
      (by norm_cast; exact wordLength_inv_mul_letter_mul_le (wordVert 1 u j.1) hs₁)

private lemma mul_cancel_bottom {g : CannonGroup} (hg : cannonTopLayer g = false)
    {s₁ s₂ : ↥(cannonGenSet ∪ cannonGenSet⁻¹)} (hs₁ : s₁ = genA ∨ s₁ = genAInv)
    (hs₁₂ : (s₁ : CannonGroup) * (s₂ : CannonGroup) = 1) :
    (s₁ : CannonGroup) * g * (s₂ : CannonGroup) = g := by
  have hs₂ : (s₂ : CannonGroup) = (s₁ : CannonGroup)⁻¹ := eq_inv_of_mul_eq_one_right hs₁₂
  rw [hs₂]; apply ext_cannonCoords <;> rcases hs₁ with rfl | rfl <;> simp [hg]

private lemma exists_adj_inv_or_no_adj_inv (w : List ↥(cannonGenSet ∪ cannonGenSet⁻¹)) :
    (∃ (u v : List ↥(cannonGenSet ∪ cannonGenSet⁻¹)) (s₁ s₂ : ↥(cannonGenSet ∪ cannonGenSet⁻¹)),
        w = u ++ [s₁, s₂] ++ v ∧ (s₁ : CannonGroup) * (s₂ : CannonGroup) = 1) ∨
      ∀ (u v : List ↥(cannonGenSet ∪ cannonGenSet⁻¹)) (s₁ s₂ : ↥(cannonGenSet ∪ cannonGenSet⁻¹)),
        w = u ++ [s₁, s₂] ++ v → (s₁ : CannonGroup) * (s₂ : CannonGroup) ≠ 1 := by
  by_cases h :
      ∃ (u v : List ↥(cannonGenSet ∪ cannonGenSet⁻¹)) (s₁ s₂ : ↥(cannonGenSet ∪ cannonGenSet⁻¹)),
        w = u ++ [s₁, s₂] ++ v ∧ (s₁ : CannonGroup) * (s₂ : CannonGroup) = 1
  · exact Or.inl h
  · push Not at h; exact Or.inr h

private lemma eq_genAPow_of_countGenT_zero_no_adj_inv
    {w : List ↥(cannonGenSet ∪ cannonGenSet⁻¹)} (ht : countGenT w = 0)
    (hno : ∀ (u v : List ↥(cannonGenSet ∪ cannonGenSet⁻¹))
        (s₁ s₂ : ↥(cannonGenSet ∪ cannonGenSet⁻¹)),
        w = u ++ [s₁, s₂] ++ v → (s₁ : CannonGroup) * (s₂ : CannonGroup) ≠ 1) :
    w = genAPow (cannonX (wordEval w)) := by
  induction w with
  | nil => simp
  | cons s ws ih =>
    rw [countGenT_cons] at ht
    have hws : countGenT ws = 0 := by omega
    have hs : isGenT s = false := by cases h : isGenT s <;> simp_all
    have hno_ws : ∀ (u v : List ↥(cannonGenSet ∪ cannonGenSet⁻¹))
          (s₁ s₂ : ↥(cannonGenSet ∪ cannonGenSet⁻¹)),
          ws = u ++ [s₁, s₂] ++ v → (s₁ : CannonGroup) * (s₂ : CannonGroup) ≠ 1 :=
      fun u v s₁ s₂ heq ↦ hno (s :: u) v s₁ s₂ (by simp [heq])
    have ih' := ih hws hno_ws
    obtain ⟨heval_ws, _⟩ := wordEval_eq_cannonA_zpow_of_countGenT_eq_zero hws
    set x := cannonX (wordEval ws)
    rcases isGenT_eq_false_iff.mp hs with rfl | rfl
    · have hx_nn : 0 ≤ x := by
        by_contra! hx_neg
        obtain ⟨ts, hts⟩ := genAPow_head_of_neg hx_neg
        have heq_w : genA :: ws = [] ++ [genA, genAInv] ++ ts := by
          rw [ih', hts]; rfl
        exact absurd (by simp : (genA : CannonGroup) * genAInv = 1) (hno [] ts genA genAInv heq_w)
      rw [wordEval_cons, val_genA, heval_ws, mul_cannonA_zpow, cannonX_cannonA_zpow, ih',
        genAPow_def, genAPow_def]
      split_ifs <;> try omega
      rw [show (1 + x).natAbs = x.natAbs + 1 by omega, List.replicate_succ]
    · have hx_np : x ≤ 0 := by
        by_contra! hx_pos
        obtain ⟨ts, hts⟩ := genAPow_head_of_pos hx_pos
        have heq_w : genAInv :: ws = [] ++ [genAInv, genA] ++ ts := by
          rw [ih', hts]; rfl
        exact absurd (by simp : (genAInv : CannonGroup) * genA = 1)
          (hno [] ts genAInv genA heq_w)
      rw [wordEval_cons, val_genAInv, heval_ws, mul_cannonA_inv_zpow, cannonX_cannonA_zpow, ih']
      rcases eq_or_lt_of_le hx_np with hx0 | hx_neg
      · have hx0' : x = 0 := hx0
        rw [hx0', genAPow_zero]; simp [genAPow_def]
      · rw [genAPow_def, genAPow_def]; split_ifs <;> try omega
        rw [show (-1 + x).natAbs = x.natAbs + 1 by omega, List.replicate_succ]

private lemma exists_three_genT_decomp {w : List ↥(cannonGenSet ∪ cannonGenSet⁻¹)}
    (ht : 3 ≤ countGenT w) :
    ∃ u₁ v u₂ rest,
      w = u₁ ++ [genT] ++ v ++ [genT] ++ u₂ ++ [genT] ++ rest ∧
      countGenT u₁ = 0 ∧ countGenT v = 0 ∧ countGenT u₂ = 0 := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' ht
  obtain ⟨u₁, r₁, rfl, hu₁, hr₁⟩ := exists_append_genT_of_countGenT_eq_succ hk
  obtain ⟨v, r₂, rfl, hv, hr₂⟩ := exists_append_genT_of_countGenT_eq_succ hr₁
  obtain ⟨u₂, rest, rfl, hu₂, _⟩ := exists_append_genT_of_countGenT_eq_succ hr₂
  exact ⟨u₁, v, u₂, rest, by simp [List.append_assoc], hu₁, hv, hu₂⟩

private lemma ne_nil_of_append_genT_no_adj
    {p v q : List ↥(cannonGenSet ∪ cannonGenSet⁻¹)}
    (hno : ∀ (a b : List ↥(cannonGenSet ∪ cannonGenSet⁻¹))
        (s₁ s₂ : ↥(cannonGenSet ∪ cannonGenSet⁻¹)),
        p ++ [genT] ++ v ++ [genT] ++ q = a ++ [s₁, s₂] ++ b →
        (s₁ : CannonGroup) * (s₂ : CannonGroup) ≠ 1) : v ≠ [] := by
  intro hv; subst hv
  exact hno p q genT genT (by simp [List.append_assoc]) (by simp)

private lemma replicate_succ_eq_append {α : Type*} (n : ℕ) (a : α) :
    List.replicate (n + 1) a = List.replicate n a ++ [a] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    conv_lhs => rw [List.replicate_succ, ih]
    rw [List.replicate_succ, List.cons_append]

private lemma genAPow_tail_of_pos {z : ℤ} (hz : 0 < z) :
    ∃ r, genAPow z = r ++ [genA] := by
  refine ⟨List.replicate (z.natAbs - 1) genA, ?_⟩
  rw [genAPow_def]; split_ifs <;> try omega
  conv_lhs => rw [show z.natAbs = (z.natAbs - 1) + 1 by omega, replicate_succ_eq_append]

private lemma genAPow_tail_of_neg {z : ℤ} (hz : z < 0) :
    ∃ r, genAPow z = r ++ [genAInv] := by
  refine ⟨List.replicate (z.natAbs - 1) genAInv, ?_⟩
  rw [genAPow_def]; split_ifs <;> try omega
  conv_lhs => rw [show z.natAbs = (z.natAbs - 1) + 1 by omega, replicate_succ_eq_append]

private lemma genAPow_first_of_ne_zero {z : ℤ} (hz : z ≠ 0) :
    ∃ s r, (s = genA ∨ s = genAInv) ∧ genAPow z = s :: r := by
  rcases lt_or_gt_of_ne hz with hneg | hpos
  · obtain ⟨r, hr⟩ := genAPow_head_of_neg hneg
    exact ⟨genAInv, r, Or.inr rfl, hr⟩
  · obtain ⟨r, hr⟩ := genAPow_head_of_pos hpos
    exact ⟨genA, r, Or.inl rfl, hr⟩

private lemma genAPow_last_of_ne_zero {z : ℤ} (hz : z ≠ 0) :
    ∃ r s, (s = genA ∨ s = genAInv) ∧ genAPow z = r ++ [s] := by
  rcases lt_or_gt_of_ne hz with hneg | hpos
  · obtain ⟨r, hr⟩ := genAPow_tail_of_neg hneg
    exact ⟨r, genAInv, Or.inr rfl, hr⟩
  · obtain ⟨r, hr⟩ := genAPow_tail_of_pos hpos
    exact ⟨r, genA, Or.inl rfl, hr⟩

private lemma list_ne_nil_last_of_countGenT_zero {v : List ↥(cannonGenSet ∪ cannonGenSet⁻¹)}
    (hv0 : countGenT v = 0) (hvne : v ≠ []) :
    ∃ r s, (s = genA ∨ s = genAInv) ∧ v = r ++ [s] := by
  induction v using List.reverseRecOn with
  | nil => exact absurd rfl hvne
  | append_singleton r s _ =>
    rw [countGenT_append] at hv0
    have hs : isGenT s = false := by
      have hc : countGenT [s] = 0 := by omega
      simp only [countGenT_cons, countGenT_nil, zero_add] at hc
      cases h : isGenT s <;> simp_all
    exact ⟨r, s, isGenT_eq_false_iff.mp hs, rfl⟩

private lemma list_ne_nil_first_of_countGenT_zero {v : List ↥(cannonGenSet ∪ cannonGenSet⁻¹)}
    (hv0 : countGenT v = 0) (hvne : v ≠ []) :
    ∃ s r, (s = genA ∨ s = genAInv) ∧ v = s :: r := by
  cases v with
  | nil => exact absurd rfl hvne
  | cons s r =>
    rw [countGenT_cons] at hv0
    have hs : isGenT s = false := by cases h : isGenT s <;> simp_all
    exact ⟨s, r, isGenT_eq_false_iff.mp hs, rfl⟩

private lemma cancel_opposite_sign_block {x₁ y x₂ : ℤ}
    {s₁ s₂ : ↥(cannonGenSet ∪ cannonGenSet⁻¹)}
    (hs₁ : s₁ = genA ∨ s₁ = genAInv) (hs₁₂ : (s₁ : CannonGroup) * (s₂ : CannonGroup) = 1)
    {r₁' r₂' : List ↥(cannonGenSet ∪ cannonGenSet⁻¹)}
    (hfirst : genAPow x₁ = s₁ :: r₁') (hlast : genAPow x₂ = r₂' ++ [s₂]) :
    ∃ w',
      WordsAsyncFellowTravel 3 (genAPow x₁ ++ [genT] ++ genAPow y ++ [genT] ++ genAPow x₂) w' ∧
        wordEval w' = wordEval (genAPow x₁ ++ [genT] ++ genAPow y ++ [genT] ++ genAPow x₂) ∧
        w'.length < (genAPow x₁ ++ [genT] ++ genAPow y ++ [genT] ++ genAPow x₂).length := by
  let u' := r₁' ++ [genT] ++ genAPow y ++ [genT] ++ r₂'
  have hdecomp : genAPow x₁ ++ [genT] ++ genAPow y ++ [genT] ++ genAPow x₂ =
      [s₁] ++ u' ++ [s₂] := by
    rw [hfirst, hlast]; simp [u', List.append_assoc]
  have hbot : cannonTopLayer (wordEval u') = false := by
    have hc1 : countGenT r₁' = 0 := by
      have hc := countGenT_genAPow x₁; rw [hfirst, countGenT_cons] at hc; omega
    have hc2 : countGenT r₂' = 0 := by
      have hc := countGenT_genAPow x₂; rw [hlast, countGenT_append] at hc; omega
    have hct : countGenT u' = 2 := by simp [u', hc1, hc2]
    rw [cannonTopLayer_wordEval, hct]; rfl
  have hcomm : (s₁ : CannonGroup) * wordEval u' * (s₂ : CannonGroup) = wordEval u' :=
    mul_cancel_bottom hbot hs₁ hs₁₂
  refine ⟨u', hdecomp ▸ wordsAsyncFellowTravel_three_cancel_endpoints hs₁ u' hcomm, ?_,
    by rw [hdecomp]; simp⟩
  rw [hdecomp]; simpa [wordEval_append, wordEval_singleton, mul_assoc] using hcomm.symm

private lemma cannon_non_shortlex_cases (ord : LinearOrder ↥(cannonGenSet ∪ cannonGenSet⁻¹))
    {w : List ↥(cannonGenSet ∪ cannonGenSet⁻¹)}
    (hw_not : w ∉ @shortlexLanguage _ _ cannonGenSet ord) :
    (∃ w', WordsAsyncFellowTravel 3 w w' ∧ wordEval w' = wordEval w ∧
        @List.Shortlex _ (fun a b ↦ ord.lt a b) w' w) ∨
      (∃ x₁ y x₂ : ℤ, 0 ≤ x₁ * x₂ ∧ y ≠ 0 ∧
        w = genAPow x₁ ++ [genT] ++ genAPow y ++ [genT] ++ genAPow x₂) ∨
      (∃ u₁ v u₂ rest,
        w = u₁ ++ [genT] ++ v ++ [genT] ++ u₂ ++ [genT] ++ rest ∧
        countGenT u₁ = 0 ∧ countGenT v = 0 ∧ countGenT u₂ = 0 ∧ v ≠ [] ∧ u₂ ≠ []) := by
  let instOrd := ord
  rcases exists_adj_inv_or_no_adj_inv w with ⟨u, v, s₁, s₂, rfl, hmul⟩ | hno
  · refine Or.inl ⟨u ++ v, (wordsAsyncFellowTravel_cancel_pair u v hmul).mono (by norm_num), ?_,
      List.Shortlex.of_length_lt (by simp)⟩
    rw [wordEval_append, wordEval_append, wordEval_append, wordEval_cons, wordEval_cons,
      wordEval_nil, mul_one, hmul, mul_one]
  · rcases lt_trichotomy (countGenT w) 2 with ht_lt | ht2 | ht_gt
    · obtain ht0 | ht1 : countGenT w = 0 ∨ countGenT w = 1 := by omega
      · have heq := eq_genAPow_of_countGenT_zero_no_adj_inv ht0 hno
        have hmem : w ∈ shortlexLanguage cannonGenSet := by
          rw [mem_shortlexLanguage_iff, heq, wordEval_genAPow, shortlexRep_cannonA_zpow]
        exact (hw_not hmem).elim
      · obtain ⟨u, v, rfl, hu0, hv0⟩ := exists_append_genT_of_countGenT_eq_succ ht1
        have hu_eq := eq_genAPow_of_countGenT_zero_no_adj_inv hu0
          (fun a b s₁ s₂ heq ↦ hno a (b ++ [genT] ++ v) s₁ s₂ (by simp [heq, List.append_assoc]))
        have hv_eq := eq_genAPow_of_countGenT_zero_no_adj_inv hv0
          (fun a b s₁ s₂ heq ↦ hno (u ++ [genT] ++ a) b s₁ s₂ (by simp [heq, List.append_assoc]))
        have hmem : u ++ [genT] ++ v ∈ shortlexLanguage cannonGenSet := by
          rw [mem_shortlexLanguage_iff, hu_eq, hv_eq, wordEval_append, wordEval_append,
            wordEval_genAPow, wordEval_singleton, val_genT, wordEval_genAPow,
            shortlexRep_cannonA_zpow_mul_cannonT_mul_cannonA_zpow]
        exact (hw_not hmem).elim
    · obtain ⟨u₁, r₁, rfl, hu₁, hr₁⟩ := exists_append_genT_of_countGenT_eq_succ (k := 1) ht2
      obtain ⟨v, u₂, rfl, hv0, hu₂⟩ := exists_append_genT_of_countGenT_eq_succ hr₁
      have hu₁_eq := eq_genAPow_of_countGenT_zero_no_adj_inv hu₁ (fun a b s₁ s₂ heq ↦
        hno a (b ++ [genT] ++ v ++ [genT] ++ u₂) s₁ s₂ (by simp [heq, List.append_assoc]))
      have hv_eq := eq_genAPow_of_countGenT_zero_no_adj_inv hv0 (fun a b s₁ s₂ heq ↦
        hno (u₁ ++ [genT] ++ a) (b ++ [genT] ++ u₂) s₁ s₂ (by simp [heq, List.append_assoc]))
      have hu₂_eq := eq_genAPow_of_countGenT_zero_no_adj_inv hu₂ (fun a b s₁ s₂ heq ↦
        hno (u₁ ++ [genT] ++ v ++ [genT] ++ a) b s₁ s₂ (by simp [heq, List.append_assoc]))
      set x₁ := cannonX (wordEval u₁)
      set y := cannonX (wordEval v)
      set x₂ := cannonX (wordEval u₂)
      have hw_rw : u₁ ++ [genT] ++ (v ++ [genT] ++ u₂) =
          genAPow x₁ ++ [genT] ++ genAPow y ++ [genT] ++ genAPow x₂ := by
        rw [hu₁_eq, hv_eq, hu₂_eq]; simp [List.append_assoc]
      have hy_ne : y ≠ 0 := by
        intro hy0
        have hv_nil : v = [] := by rw [hv_eq, hy0, genAPow_zero]
        exact ne_nil_of_append_genT_no_adj (p := u₁) (v := v) (q := u₂)
          (fun a b s₁ s₂ heq ↦ hno a b s₁ s₂ (by simpa [List.append_assoc] using heq)) hv_nil
      by_cases hmul_neg : x₁ * x₂ < 0
      · have hne0 : x₁ ≠ 0 ∧ x₂ ≠ 0 := ⟨by intro h0; simp [h0] at hmul_neg,
          by intro h0; simp [h0] at hmul_neg⟩
        rcases lt_or_gt_of_ne hne0.1 with hx₁_neg | hx₁_pos <;>
          rcases lt_or_gt_of_ne hne0.2 with hx₂_neg | hx₂_pos
        · exact absurd (mul_nonneg_of_nonpos_of_nonpos hx₁_neg.le hx₂_neg.le) (not_le.mpr hmul_neg)
        · obtain ⟨r₁', hfirst⟩ := genAPow_head_of_neg hx₁_neg
          obtain ⟨r₂', hlast⟩ := genAPow_tail_of_pos hx₂_pos
          obtain ⟨w', hft, hev, hlt⟩ :=
            cancel_opposite_sign_block (Or.inr rfl) (by simp) hfirst hlast
          exact Or.inl ⟨w', hw_rw ▸ hft, hw_rw ▸ hev, List.Shortlex.of_length_lt (hw_rw ▸ hlt)⟩
        · obtain ⟨r₁', hfirst⟩ := genAPow_head_of_pos hx₁_pos
          obtain ⟨r₂', hlast⟩ := genAPow_tail_of_neg hx₂_neg
          obtain ⟨w', hft, hev, hlt⟩ :=
            cancel_opposite_sign_block (Or.inl rfl) (by simp) hfirst hlast
          exact Or.inl ⟨w', hw_rw ▸ hft, hw_rw ▸ hev, List.Shortlex.of_length_lt (hw_rw ▸ hlt)⟩
        · exact absurd (mul_nonneg hx₁_pos.le hx₂_pos.le) (not_le.mpr hmul_neg)
      · exact Or.inr (Or.inl ⟨x₁, y, x₂, not_lt.mp hmul_neg, hy_ne, hw_rw⟩)
    · obtain ⟨u₁, v, u₂, rest, hw_eq, hu₁, hv0, hu₂⟩ := exists_three_genT_decomp ht_gt
      have hv_ne : v ≠ [] := ne_nil_of_append_genT_no_adj (p := u₁) (v := v)
        (q := u₂ ++ [genT] ++ rest)
        (fun a b s₁ s₂ heq ↦ hno a b s₁ s₂ (by rw [hw_eq]; simpa [List.append_assoc] using heq))
      have hu₂_ne : u₂ ≠ [] := ne_nil_of_append_genT_no_adj (p := u₁ ++ [genT] ++ v)
        (v := u₂) (q := rest)
        (fun a b s₁ s₂ heq ↦ hno a b s₁ s₂ (by rw [hw_eq]; simpa [List.append_assoc] using heq))
      exact Or.inr (Or.inr ⟨u₁, v, u₂, rest, hw_eq, hu₁, hv0, hu₂, hv_ne, hu₂_ne⟩)

private lemma shortlex_step_head (ord : LinearOrder ↥(cannonGenSet ∪ cannonGenSet⁻¹))
    (hAT : ord.lt genA genT) (hIT : ord.lt genAInv genT)
    {w : List ↥(cannonGenSet ∪ cannonGenSet⁻¹)}
    (p q m : List ↥(cannonGenSet ∪ cannonGenSet⁻¹)) {s : ↥(cannonGenSet ∪ cannonGenSet⁻¹)}
    (hs : s = genA ∨ s = genAInv) (hm : countGenT m = 0)
    (heq : w = p ++ ([genT] ++ m ++ [genT] ++ [s]) ++ q) :
    ∃ w', WordsAsyncFellowTravel 3 w w' ∧ wordEval w' = wordEval w ∧
      @List.Shortlex _ (fun a b ↦ ord.lt a b) w' w := by
  let instOrd := ord
  let w' := p ++ ([s] ++ [genT] ++ m ++ [genT]) ++ q
  refine ⟨w', ?_, ?_, ?_⟩
  · rw [heq]
    exact (wordsAsyncFellowTravel_three_shift_block hs hm).symm.append_left_right p
      (wordEval_shift_block hs hm).symm q
  · rw [heq]; simp only [w', wordEval_append, wordEval_shift_block hs hm]
  · refine List.Shortlex.of_lex (by rw [heq]; simp [w']; omega) ?_
    rw [heq, show p ++ ([genT] ++ m ++ [genT] ++ [s]) ++ q =
        p ++ genT :: (m ++ [genT] ++ [s] ++ q) by simp [List.append_assoc],
      show w' = p ++ s :: (genT :: (m ++ [genT] ++ q)) by simp [w', List.append_assoc],
      list_lex_append_left_iff]
    exact .rel (hs.elim (· ▸ hAT) (· ▸ hIT))

private lemma shortlex_step_tail (ord : LinearOrder ↥(cannonGenSet ∪ cannonGenSet⁻¹))
    (hTA : ord.lt genT genA) (hTI : ord.lt genT genAInv)
    {w : List ↥(cannonGenSet ∪ cannonGenSet⁻¹)}
    (p q m : List ↥(cannonGenSet ∪ cannonGenSet⁻¹)) {s : ↥(cannonGenSet ∪ cannonGenSet⁻¹)}
    (hs : s = genA ∨ s = genAInv) (hm : countGenT m = 0)
    (heq : w = p ++ ([s] ++ [genT] ++ m ++ [genT]) ++ q) :
    ∃ w', WordsAsyncFellowTravel 3 w w' ∧ wordEval w' = wordEval w ∧
      @List.Shortlex _ (fun a b ↦ ord.lt a b) w' w := by
  let instOrd := ord
  let w' := p ++ ([genT] ++ m ++ [genT] ++ [s]) ++ q
  refine ⟨w', ?_, ?_, ?_⟩
  · rw [heq]
    exact (wordsAsyncFellowTravel_three_shift_block hs hm).append_left_right p
      (wordEval_shift_block hs hm) q
  · rw [heq]; simp only [w', wordEval_append, wordEval_shift_block hs hm]
  · refine List.Shortlex.of_lex (by rw [heq]; simp [w']; omega) ?_
    rw [heq, show p ++ ([s] ++ [genT] ++ m ++ [genT]) ++ q =
        p ++ s :: (genT :: (m ++ [genT] ++ q)) by simp [List.append_assoc],
      show w' = p ++ genT :: (m ++ [genT] ++ [s] ++ q) by simp [w', List.append_assoc],
      list_lex_append_left_iff]
    exact .rel (hs.elim (· ▸ hTA) (· ▸ hTI))

/-- Quantitative `HasSLFFTPWith 3 cannonGenSet ord` whenever $a < t$ and $a^{-1} < t$. -/
theorem hasSLFFTPWith_three_of_lt_genT (ord : LinearOrder ↥(cannonGenSet ∪ cannonGenSet⁻¹))
    (hAT : ord.lt genA genT) (hIT : ord.lt genAInv genT) :
    @HasSLFFTPWith _ _ 3 cannonGenSet ord := by
  let instOrd := ord
  refine ⟨by norm_num, fun w hw_not ↦ ?_⟩
  rcases cannon_non_shortlex_cases ord hw_not with
    hdone | ⟨x₁, y, x₂, hmul, hy_ne, hw_eq⟩ | ⟨u₁, v, u₂, rest, hw_eq, _, hv0, hu₂, _, hu₂_ne⟩
  · exact hdone
  · by_cases hx₂0 : x₂ = 0
    · have hmem : w ∈ shortlexLanguage cannonGenSet := by
        rw [hw_eq, hx₂0, genAPow_zero, List.append_nil, mem_shortlexLanguage_iff]
        simp only [wordEval_append, wordEval_genAPow, wordEval_singleton, val_genT]
        exact shortlexRep_bottom_head ord hy_ne (fun _ ↦ hAT) (fun _ ↦ hIT)
      exact (hw_not hmem).elim
    · obtain ⟨s, r₂', hs, hfirst⟩ := genAPow_first_of_ne_zero hx₂0
      exact shortlex_step_head ord hAT hIT (genAPow x₁) r₂' (genAPow y) hs (countGenT_genAPow y)
        (by rw [hw_eq, hfirst]; simp [List.append_assoc])
  · obtain ⟨s, r₂', hs, hfirst⟩ := list_ne_nil_first_of_countGenT_zero hu₂ hu₂_ne
    exact shortlex_step_head ord hAT hIT u₁ (r₂' ++ [genT] ++ rest) v hs hv0
      (by rw [hw_eq, hfirst]; simp [List.append_assoc])

/-- Quantitative `HasSLFFTPWith 3 cannonGenSet ord` whenever $t < a$ and $t < a^{-1}$. -/
theorem hasSLFFTPWith_three_of_genT_lt (ord : LinearOrder ↥(cannonGenSet ∪ cannonGenSet⁻¹))
    (hTA : ord.lt genT genA) (hTI : ord.lt genT genAInv) :
    @HasSLFFTPWith _ _ 3 cannonGenSet ord := by
  let instOrd := ord
  refine ⟨by norm_num, fun w hw_not ↦ ?_⟩
  rcases cannon_non_shortlex_cases ord hw_not with
    hdone | ⟨x₁, y, x₂, hmul, hy_ne, hw_eq⟩ | ⟨u₁, v, u₂, rest, hw_eq, hu₁, hv0, hu₂, hv_ne, _⟩
  · exact hdone
  · by_cases hx₁0 : x₁ = 0
    · have hmem : w ∈ shortlexLanguage cannonGenSet := by
        rw [hw_eq, hx₁0, genAPow_zero, List.nil_append, mem_shortlexLanguage_iff]
        have hev : wordEval ([genT] ++ genAPow y ++ [genT] ++ genAPow x₂) =
            cannonA ^ x₂ * cannonT * cannonA ^ y * cannonT :=
          ext_cannonCoords (by simp) (by simp) (by simp)
        rw [hev]
        exact shortlexRep_bottom_tail ord hy_ne (fun _ ↦ hTA) (fun _ ↦ hTI)
      exact (hw_not hmem).elim
    · obtain ⟨r₁', s, hs, hlast⟩ := genAPow_last_of_ne_zero hx₁0
      exact shortlex_step_tail ord hTA hTI r₁' (genAPow x₂) (genAPow y) hs (countGenT_genAPow y)
        (by rw [hw_eq, hlast]; simp [List.append_assoc])
  · by_cases hu₁_nil : u₁ = []
    · obtain ⟨r_v, s, hs, hlast⟩ := list_ne_nil_last_of_countGenT_zero hv0 hv_ne
      exact shortlex_step_tail ord hTA hTI ([genT] ++ r_v) rest u₂ hs hu₂
        (by rw [hw_eq, hu₁_nil, List.nil_append, hlast]; simp [List.append_assoc])
    · obtain ⟨r₁', s, hs, hlast⟩ := list_ne_nil_last_of_countGenT_zero hu₁ hu₁_nil
      exact shortlex_step_tail ord hTA hTI r₁' (u₂ ++ [genT] ++ rest) v hs hv0
        (by rw [hw_eq, hlast]; simp [List.append_assoc])

/-- Under $a < a^{-1} < t$, Cannon's group satisfies `HasSLFFTPWith 3`. -/
theorem hasSLFFTPWith_three_cannonOrderAAInvT :
    @HasSLFFTPWith _ _ 3 cannonGenSet cannonOrderAAInvT :=
  hasSLFFTPWith_three_of_lt_genT cannonOrderAAInvT
    (by simp [cannonLinearOrder_lt_iff]) cannonOrderAAInvT_lt.2

/-- Under $a^{-1} < a < t$, Cannon's group satisfies `HasSLFFTPWith 3`. -/
theorem hasSLFFTPWith_three_cannonOrderAInvAT :
    @HasSLFFTPWith _ _ 3 cannonGenSet cannonOrderAInvAT :=
  hasSLFFTPWith_three_of_lt_genT cannonOrderAInvAT
    cannonOrderAInvAT_lt.2 (by simp [cannonLinearOrder_lt_iff])

/-- Under $t < a < a^{-1}$, Cannon's group satisfies `HasSLFFTPWith 3`. -/
theorem hasSLFFTPWith_three_cannonOrderTAAInv :
    @HasSLFFTPWith _ _ 3 cannonGenSet cannonOrderTAAInv :=
  hasSLFFTPWith_three_of_genT_lt cannonOrderTAAInv
    cannonOrderTAAInv_lt.1 (by simp [cannonLinearOrder_lt_iff])

/-- Under $t < a^{-1} < a$, Cannon's group satisfies `HasSLFFTPWith 3`. -/
theorem hasSLFFTPWith_three_cannonOrderTAInvA :
    @HasSLFFTPWith _ _ 3 cannonGenSet cannonOrderTAInvA :=
  hasSLFFTPWith_three_of_genT_lt cannonOrderTAInvA
    (by simp [cannonLinearOrder_lt_iff]) cannonOrderTAInvA_lt.1

/-- Complete characterization of `HasSLFFTP` across all linear orderings on `{a, a⁻¹, t}`:
Cannon's group satisfies `HasSLFFTP` iff `genT` is extremal (`genA < genT ∧ genAInv < genT`, or
`genT < genA ∧ genT < genAInv`). -/
theorem hasSLFFTP_cannonGenSet_iff (ord : LinearOrder ↥(cannonGenSet ∪ cannonGenSet⁻¹)) :
    @HasSLFFTP _ _ cannonGenSet ord ↔
      (ord.lt genA genT ∧ ord.lt genAInv genT) ∨ (ord.lt genT genA ∧ ord.lt genT genAInv) := by
  refine ⟨fun hSL ↦ ?_, ?_⟩
  · let instOrd := ord
    rcases cannonSymmGen_linearOrder_cases ord with
      ⟨hAI, hIT⟩ | ⟨hIA, hAT⟩ | ⟨hTA, hAI⟩ | ⟨hTI, hIA⟩ | ⟨hAT, hTI⟩ | ⟨hIT, hTA⟩
    · exact Or.inl ⟨lt_trans hAI hIT, hIT⟩
    · exact Or.inl ⟨hAT, lt_trans hIA hAT⟩
    · exact Or.inr ⟨hTA, lt_trans hTA hAI⟩
    · exact Or.inr ⟨lt_trans hTI hIA, hTI⟩
    · exact absurd hSL (not_hasSLFFTP_of_genA_lt_genT_lt_genAInv ord hAT hTI)
    · exact absurd hSL (not_hasSLFFTP_of_genAInv_lt_genT_lt_genA ord hIT hTA)
  · rintro (⟨hAT, hIT⟩ | ⟨hTA, hTI⟩)
    · exact ⟨3, hasSLFFTPWith_three_of_lt_genT ord hAT hIT⟩
    · exact ⟨3, hasSLFFTPWith_three_of_genT_lt ord hTA hTI⟩

/-- Under $a < a^{-1} < t$, Cannon's group satisfies `HasSLFFTP`. -/
theorem hasSLFFTP_cannonOrderAAInvT : @HasSLFFTP _ _ cannonGenSet cannonOrderAAInvT :=
  ⟨3, hasSLFFTPWith_three_cannonOrderAAInvT⟩

/-- Under $a^{-1} < a < t$, Cannon's group satisfies `HasSLFFTP`. -/
theorem hasSLFFTP_cannonOrderAInvAT : @HasSLFFTP _ _ cannonGenSet cannonOrderAInvAT :=
  ⟨3, hasSLFFTPWith_three_cannonOrderAInvAT⟩

/-- Under $t < a < a^{-1}$, Cannon's group satisfies `HasSLFFTP`. -/
theorem hasSLFFTP_cannonOrderTAAInv : @HasSLFFTP _ _ cannonGenSet cannonOrderTAAInv :=
  ⟨3, hasSLFFTPWith_three_cannonOrderTAAInv⟩

/-- Under $t < a^{-1} < a$, Cannon's group satisfies `HasSLFFTP`. -/
theorem hasSLFFTP_cannonOrderTAInvA : @HasSLFFTP _ _ cannonGenSet cannonOrderTAInvA :=
  ⟨3, hasSLFFTPWith_three_cannonOrderTAInvA⟩

/-! ### 3. Introductory Theorem B -/

/-- Introductory Theorem B specialized to Cannon's group
$G = \langle a, t \mid t^2 = 1,\, a t a t = t a t a \rangle$ and generating set `{a, t}`:
`(G, Σ)` does not have FFTP, satisfies SL-FFTP for four orderings of `{a, a⁻¹, t}`, fails SL-FFTP
for the remaining two orderings, and has a regular shortlex language (hence finitely many
shortlex cones) for every total ordering of `{a, a⁻¹, t}`. -/
theorem cannonGroup_intro_theorem_b :
    ¬ Group.HasFFTP cannonGenSet ∧
      (@HasSLFFTP _ _ cannonGenSet cannonOrderAAInvT ∧
        @HasSLFFTP _ _ cannonGenSet cannonOrderAInvAT ∧
        @HasSLFFTP _ _ cannonGenSet cannonOrderTAAInv ∧
        @HasSLFFTP _ _ cannonGenSet cannonOrderTAInvA) ∧
      (¬ @HasSLFFTP _ _ cannonGenSet cannonOrderATAInv ∧
        ¬ @HasSLFFTP _ _ cannonGenSet cannonOrderAInvTA) ∧
      (∀ ord : LinearOrder ↥(cannonGenSet ∪ cannonGenSet⁻¹),
        (@shortlexLanguage _ _ cannonGenSet ord).IsRegular ∧
          (Set.range (@shortlexCone _ _ cannonGenSet ord)).Finite) :=
  ⟨not_hasFFTP_cannonGenSet,
    ⟨hasSLFFTP_cannonOrderAAInvT, hasSLFFTP_cannonOrderAInvAT,
      hasSLFFTP_cannonOrderTAAInv, hasSLFFTP_cannonOrderTAInvA⟩,
    ⟨not_hasSLFFTP_cannonOrderATAInv, not_hasSLFFTP_cannonOrderAInvTA⟩,
    fun ord ↦ ⟨isRegular_shortlexLanguage_cannonGenSet ord,
      finite_range_shortlexCone_cannonGenSet ord⟩⟩

end CannonGroup

/-- Introductory Theorem B: there exists a finitely generated group `(G, Σ)` failing FFTP such
that SL-FFTP holds for some total orderings on `Σ ∪ Σ⁻¹`, fails for others, and the language of
shortlex representatives is regular for every total ordering on `Σ ∪ Σ⁻¹`. -/
theorem exists_group_not_hasFFTP_some_hasSLFFTP_always_regular :
    ∃ (G : Type) (_ : Group G) (S : Set G),
      S.Finite ∧ Subgroup.closure S = ⊤ ∧ ¬ Group.HasFFTP S ∧
        (∃ ord₁ : LinearOrder ↥(S ∪ S⁻¹), @HasSLFFTP G _ S ord₁) ∧
        (∃ ord₂ : LinearOrder ↥(S ∪ S⁻¹), ¬ @HasSLFFTP G _ S ord₂) ∧
        (∀ ord : LinearOrder ↥(S ∪ S⁻¹), (@shortlexLanguage G _ S ord).IsRegular) :=
  ⟨CannonGroup, inferInstance, CannonGroup.cannonGenSet,
    CannonGroup.cannonGenSet_finite, CannonGroup.closure_cannonGenSet,
    CannonGroup.not_hasFFTP_cannonGenSet,
    ⟨CannonGroup.cannonOrderAAInvT, CannonGroup.hasSLFFTP_cannonOrderAAInvT⟩,
    ⟨CannonGroup.cannonOrderATAInv, CannonGroup.not_hasSLFFTP_cannonOrderATAInv⟩,
    CannonGroup.isRegular_shortlexLanguage_cannonGenSet⟩

end Papers.arxiv_2607_14036

end
