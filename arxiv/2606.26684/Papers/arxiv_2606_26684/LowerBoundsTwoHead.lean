module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jana Schulz, "Parallel Communicating Finite
   Automata: The Non-Forgetting Model", arXiv:2606.26684, https://arxiv.org/abs/2606.26684, DOI:
   https://doi.org/10.4204/EPTCS.446.6. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_26684.LowerBoundsCore

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Degree-1 and Degree-2 Lower Bounds (`L_rcc ∉ ℒ(2-DFA)` and `L_rc ∉ ℒ(nfDCPCFA(2))`)

Establishes two key low-degree separation results:

1. **Counterexamples to Theorem 7 for `k = 1, 2`** (`main.tex:547-552`):
   `L_rcc ∉ ℒ(2-DFA)` (and hence `L_rcc ∉ ℒ(1-DFA)`, `L_rcc ∉ ℒ(DRPCFA(k))`, and
   `L_rcc ∉ ℒ(nfDRPCFA(k))` for `k ∈ {1, 2}`), showing that the sharp threshold for the positive
   membership half of Theorem 7 is `k ≥ 3`.
2. **Degree-2 separation via `L_rc`**: `L_rc ∉ ℒ(nfDCPCFA(2))` (and `L_rc ∉ ℒ(DCPCFA(2))`),
   which combined with `lrc_mem_twoDFA` yields `ℒ(nfDCPCFA(2)) ⊂ ℒ(2-DFA)`.

## Main results

* `lrcc_not_mem_twoDFA`, `lrcc_not_mem_oneDFA`: `L_rcc ∉ ℒ(2-DFA)` and `L_rcc ∉ ℒ(1-DFA)`.
* `lrcc_not_mem_drpcfa_one`, `lrcc_not_mem_drpcfa_two`, `lrcc_not_mem_nfDRPCFA_one`,
  `lrcc_not_mem_nfDRPCFA_two`: Case-1 disproofs of Theorem 7's membership claim at `k = 1, 2`.
* `lrc_not_mem_nfDCPCFA_two`, `lrc_not_mem_dcpcfa_two`: `L_rc ∉ ℒ(nfDCPCFA(2))` and
  `L_rc ∉ ℒ(DCPCFA(2))`.
-/

public section

namespace Papers.arxiv_2606_26684

/-! ### Generic block-splicing `headSym` helpers -/

/-- Changing a middle block `X` to an equal-length block `Y` preserves `headSym (·.drop p)` at
every position `p` outside `[A.length, A.length + X.length)`. -/
theorem headSym_drop_mid_eq {α : Type*} {A B X Y : List α} (hXY : X.length = Y.length)
    {p : ℕ} (hp : p < A.length ∨ A.length + X.length ≤ p) :
    headSym ((A ++ X ++ B).drop p) = headSym ((A ++ Y ++ B).drop p) := by
  have hlen : (A ++ X ++ B).length = (A ++ Y ++ B).length := by simp [hXY]
  apply headSym_drop_eq_of_getElem_eq hlen
  intro hlt
  rcases hp with hleft | hright
  · have h1 : p < (A ++ X).length := by simp; omega
    have h2 : p < (A ++ Y).length := by simp; omega
    rw [List.getElem_append_left h1, List.getElem_append_left hleft,
      List.getElem_append_left h2, List.getElem_append_left hleft]
  · have h1 : (A ++ X).length ≤ p := by simp; omega
    have h2 : (A ++ Y).length ≤ p := by simp; omega
    rw [List.getElem_append_right h1, List.getElem_append_right h2]
    congr 1
    simp [hXY]

/-- Inside a contiguous unary block `List.replicate N a` starting at `A.length`, `headSym` is
`.sym a`. -/
theorem headSym_drop_replicate_mid {α : Type*} (A B : List α) (a : α) (N p : ℕ)
    (h1 : A.length ≤ p) (h2 : p < A.length + N) :
    headSym ((A ++ List.replicate N a ++ B).drop p) = .sym a := by
  have hlt : p < (A ++ List.replicate N a ++ B).length := by simp; omega
  rw [headSym_drop_of_lt hlt]
  have hlt1 : p < (A ++ List.replicate N a).length := by simp; omega
  rw [List.getElem_append_left hlt1, List.getElem_append_right h1]
  simp

/-- If `w_*` agrees with `w₁` or `w₂` at position `p` and `w₁, w₂` have the same `headSym` at
`p`, then `headSym (w_*.drop p)` matches both `w₁` and `w₂`. -/
theorem headSym_drop_eq_of_dichotomy {α : Type*} {w₁ w₂ wStar : List α} {p : ℕ}
    (hdich : headSym (wStar.drop p) = headSym (w₁.drop p) ∨
      headSym (wStar.drop p) = headSym (w₂.drop p))
    (heq : headSym (w₁.drop p) = headSym (w₂.drop p)) :
    headSym (wStar.drop p) = headSym (w₁.drop p) ∧
    headSym (wStar.drop p) = headSym (w₂.drop p) := by
  rcases hdich with h | h
  · exact ⟨h, h.trans heq⟩
  · exact ⟨h.trans heq.symm, h⟩

/-! ### Part 1: `L_rcc ∉ ℒ(2-DFA)` and Theorem 7 counterexamples at `k = 1, 2` -/

/-- For `k = 2`, `L_rcc ∉ ℒ(2-DFA)` (Case-1 counterexample showing Theorem 7's membership claim
at `main.tex:547-552` fails for `k = 2`). -/
theorem lrcc_not_mem_twoDFA : langLrcc ∉ kDFALang 2 Sym5 := by
  classical
  rintro hmem
  rw [mem_kDFALang_iff] at hmem
  rcases hmem with ⟨S, hfin, M, _, hL⟩
  have : Fintype S := Fintype.ofFinite S
  let MS := Fintype.card S
  -- Choose `n ≥ 1` with `2 * (4 * MS^3 * 4^6 * (n + 1)^6) < 2^n`.
  let C : ℕ := 2 * (4 * (MS + 1) ^ 3 * 4 ^ 6)
  rcases exists_nat_ge_mul_pow_lt_two_pow 1 C 6 with ⟨n, hn1, hbig⟩
  -- Helper word constructor `W2Gen u v v' u' = u # v $ v' # u'` (x = y = 0).
  let W2Gen : (Fin n → Bool) → (Fin n → Bool) → (Fin n → Bool) → (Fin n → Bool) → List Sym5 :=
    fun u v v' u' => wordLrccGen (ofFnBoolWord u) (ofFnBoolWord v) 0 (ofFnBoolWord v') 0
      (ofFnBoolWord u')
  let W2 : (Fin n → Bool) → (Fin n → Bool) → List Sym5 := fun u v => W2Gen u v v u
  have hW2Gen_len : ∀ u v v' u', (W2Gen u v v' u').length = 4 * n + 3 := by
    intro u v v' u'
    simp only [W2Gen, length_wordLrccGen, length_ofFnBoolWord]
    omega
  have hW2_acc : ∀ u v, M.Accepts (W2 u v) := by
    intro u v
    have hmem' : W2 u v ∈ M.language := by
      rw [hL, mem_langLrcc_iff]
      exact ⟨ofFnBoolWord u, ofFnBoolWord v, 0, 0,
        isABWord_ofFnBoolWord u, isABWord_ofFnBoolWord v, rfl⟩
    exact (MultiHeadFA.mem_language_iff M _).1 hmem'
  have hW2Gen_not_acc : ∀ u v v' u', (u ≠ u' ∨ v ≠ v') → ¬ M.Accepts (W2Gen u v v' u') := by
    intro u v v' u' hne hacc
    have hmem' : W2Gen u v v' u' ∈ langLrcc := hL ▸ (MultiHeadFA.mem_language_iff M _).2 hacc
    rw [wordLrccGen_mem_langLrcc_iff (isABWord_ofFnBoolWord u) (isABWord_ofFnBoolWord v)
      (isABWord_ofFnBoolWord v') (isABWord_ofFnBoolWord u')] at hmem'
    rcases hne with hu | hv
    · exact hu (ofFnBoolWord_injective hmem'.1)
    · exact hv (ofFnBoolWord_injective hmem'.2)
  -- Block agreement lemmas for `W2Gen`.
  have hW2_eq_u2 : ∀ u v v' u₁ u₂ p, p < 3 * n + 3 →
      headSym ((W2Gen u v v' u₁).drop p) = headSym ((W2Gen u v v' u₂).drop p) := by
    intro u v v' u₁ u₂ p hp
    let pref := ofFnBoolWord u ++ [.hash] ++ ofFnBoolWord v ++ [.dollar] ++ ofFnBoolWord v' ++
      [.hash]
    have h1 : W2Gen u v v' u₁ = pref ++ ofFnBoolWord u₁ ++ [] := by
      simp [W2Gen, pref, wordLrccGen_split_u', List.append_assoc]
    have h2 : W2Gen u v v' u₂ = pref ++ ofFnBoolWord u₂ ++ [] := by
      simp [W2Gen, pref, wordLrccGen_split_u', List.append_assoc]
    rw [h1, h2]
    refine headSym_drop_mid_eq (by simp [length_ofFnBoolWord]) (Or.inl ?_)
    simp [pref, length_ofFnBoolWord]; omega
  have hW2_eq_u1 : ∀ u₁ u₂ v v' u' p, n ≤ p →
      headSym ((W2Gen u₁ v v' u').drop p) = headSym ((W2Gen u₂ v v' u').drop p) := by
    intro u₁ u₂ v v' u' p hp
    let suf := [.hash] ++ ofFnBoolWord v ++ [.dollar] ++ ofFnBoolWord v' ++ [.hash] ++
      ofFnBoolWord u'
    have h1 : W2Gen u₁ v v' u' = [] ++ ofFnBoolWord u₁ ++ suf := by
      simp [W2Gen, suf, wordLrccGen_split_u, List.append_assoc]
    have h2 : W2Gen u₂ v v' u' = [] ++ ofFnBoolWord u₂ ++ suf := by
      simp [W2Gen, suf, wordLrccGen_split_u, List.append_assoc]
    rw [h1, h2]
    refine headSym_drop_mid_eq (by simp [length_ofFnBoolWord]) (Or.inr ?_)
    simp [length_ofFnBoolWord]; omega
  have hW2_eq_v2 : ∀ u v v₁ v₂ u' p, (p < 2 * n + 2 ∨ 3 * n + 2 ≤ p) →
      headSym ((W2Gen u v v₁ u').drop p) = headSym ((W2Gen u v v₂ u').drop p) := by
    intro u v v₁ v₂ u' p hp
    let A := ofFnBoolWord u ++ [.hash] ++ ofFnBoolWord v ++ [.dollar]
    let B := [.hash] ++ ofFnBoolWord u'
    have h1 : W2Gen u v v₁ u' = A ++ ofFnBoolWord v₁ ++ B := by
      simp [W2Gen, A, B, wordLrccGen_split_v', List.append_assoc]
    have h2 : W2Gen u v v₂ u' = A ++ ofFnBoolWord v₂ ++ B := by
      simp [W2Gen, A, B, wordLrccGen_split_v', List.append_assoc]
    rw [h1, h2]
    refine headSym_drop_mid_eq (by simp [length_ofFnBoolWord]) ?_
    rcases hp with h | h
    · left; simp [A, length_ofFnBoolWord]; omega
    · right; simp [A, length_ofFnBoolWord]; omega
  have hW2_eq_v1 : ∀ u v₁ v₂ v' u' p, (p < n + 1 ∨ 2 * n + 1 ≤ p) →
      headSym ((W2Gen u v₁ v' u').drop p) = headSym ((W2Gen u v₂ v' u').drop p) := by
    intro u v₁ v₂ v' u' p hp
    let A := ofFnBoolWord u ++ [.hash]
    let B := [.dollar] ++ ofFnBoolWord v' ++ [.hash] ++ ofFnBoolWord u'
    have h1 : W2Gen u v₁ v' u' = A ++ ofFnBoolWord v₁ ++ B := by
      simp [W2Gen, A, B, wordLrccGen_split_v, List.append_assoc]
    have h2 : W2Gen u v₂ v' u' = A ++ ofFnBoolWord v₂ ++ B := by
      simp [W2Gen, A, B, wordLrccGen_split_v, List.append_assoc]
    rw [h1, h2]
    refine headSym_drop_mid_eq (by simp [length_ofFnBoolWord]) ?_
    rcases hp with h | h
    · left; simp [A, length_ofFnBoolWord]; omega
    · right; simp [A, length_ofFnBoolWord]; omega
  -- Choose an accepting run `run u v` for every `(u, v)`.
  let run : (u v : Fin n → Bool) → MultiHeadRun M (W2 u v) :=
    fun u v => Classical.choice (M.exists_run_of_accepts (hW2_acc u v))
  -- Claim 0: in every run `run u v`, some head reaches `3 * n + 2` (2nd `#`).
  have hreach_hash2 : ∀ u v, ∃ t ≤ (run u v).T, ∃ i, 3 * n + 2 ≤ (run u v).pos t i := by
    intro u v
    by_contra hno
    push Not at hno
    rcases exists_ne_boolFn hn1 u with ⟨u', hu'⟩
    have hseg := (run u v).transfer_segment (w₂ := W2Gen u v v u')
      (by rw [hW2Gen_len, hW2Gen_len]) (Nat.zero_le _) le_rfl
      (fun t _ ht i => (hW2_eq_u2 u v v u u' _ (by have := hno t (Nat.le_of_lt ht) i; omega)).symm)
    have hacc' := (run u v).transfer_accepting (w₂ := W2Gen u v v u')
      (fun i => (hW2_eq_u2 u v v u u' _ (by have := hno (run u v).T le_rfl i; omega)).symm)
    have hinit : (⟨(run u v).st 0, fun i => (W2Gen u v v u').drop ((run u v).pos 0 i)⟩ :
        MultiHeadFAConfig 2 Sym5 S) = M.initConfig (W2Gen u v v u') := by
      apply MultiHeadFAConfig.ext
      · exact (run u v).st_zero
      · funext i; simp [(run u v).pos_zero i]
    exact hW2Gen_not_acc u v v u' (Or.inl hu'.symm)
      ((MultiHeadFA.accepts_iff _ _).2 ⟨_, hinit ▸ hseg, hacc'⟩)
  -- Define `tStar u v` as the first time some head reaches `3 * n + 2`.
  have htStar_ex : ∀ u v, ∃ t ≤ (run u v).T,
      (∃ i, (run u v).pos t i = 3 * n + 2) ∧
      (∀ s < t, ∀ i, (run u v).pos s i < 3 * n + 2) := by
    intro u v
    rcases hreach_hash2 u v with ⟨t0, ht0, i0, hi0⟩
    have hT : ∃ i, 3 * n + 2 ≤ (run u v).pos (run u v).T i :=
      ⟨i0, le_trans hi0 ((run u v).pos_mono ht0 le_rfl i0)⟩
    rcases first_reach_any (run u v).pos_zero (fun t ht => (run u v).pos_step_bounds ht) hT with
      ⟨t, htT, heq, hlt, _⟩
    exact ⟨t, htT, heq, hlt⟩
  let tStar : (Fin n → Bool) → (Fin n → Bool) → ℕ := fun u v => Classical.choose (htStar_ex u v)
  have htStar_spec : ∀ u v, tStar u v ≤ (run u v).T ∧
      (∃ i, (run u v).pos (tStar u v) i = 3 * n + 2) ∧
      (∀ s < tStar u v, ∀ i, (run u v).pos s i < 3 * n + 2) :=
    fun u v => Classical.choose_spec (htStar_ex u v)
  -- Apply 2D fiber split on `P u v ↔ ∀ i, n ≤ (run u v).pos (tStar u v) i`.
  let P : (Fin n → Bool) → (Fin n → Bool) → Prop :=
    fun u v => ∀ i : Fin 2, n ≤ (run u v).pos (tStar u v) i
  have hcard_fn : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
  have hsplit := exists_fiber_split (α := Fin n → Bool) (β := Fin n → Bool) rfl
    (by simp) P
  let L := 4 * n + 3
  -- Configuration profile at a single step: `(state, pos 0, pos 1)`.
  let Prof := S × (Fin 2 → Fin (L + 1))
  have hcard_prof : Fintype.card Prof = MS * (L + 1) ^ 2 := by
    simp [Prof, MS]
  have hL1_le : L + 1 ≤ 4 * (n + 1) := by dsimp only [L]; omega
  rcases hsplit with ⟨v₀, hv₀⟩ | ⟨u₀, hu₀⟩
  · -- Case A: fixed `v₀`, `2^n ≤ 2 * |S_A|`, collide `Prof` at `tStar u v₀`.
    let SA := Finset.univ.filter fun u : Fin n → Bool => P u v₀
    let sigA : (Fin n → Bool) → Prof := fun u =>
      ((run u v₀).st (tStar u v₀), fun i =>
        ⟨(run u v₀).pos (tStar u v₀) i, by
          have := (run u v₀).pos_le (tStar u v₀) (htStar_spec u v₀).1 i
          rw [hW2Gen_len] at this; omega⟩)
    have hlt_card : Fintype.card Prof < SA.card := by
      have h1 : 2 * Fintype.card Prof < 2 ^ n := by
        have h2 : Fintype.card Prof ≤ 4 * (MS + 1) ^ 3 * 4 ^ 6 * (n + 1) ^ 6 := by
          rw [hcard_prof]
          have hMS : MS ≤ (MS + 1) ^ 3 := by
            calc MS ≤ MS + 1 := Nat.le_succ _
              _ = (MS + 1) ^ 1 := (pow_one _).symm
              _ ≤ (MS + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
          have hLp : (L + 1) ^ 2 ≤ 4 ^ 6 * (n + 1) ^ 6 := by
            calc (L + 1) ^ 2 ≤ (4 * (n + 1)) ^ 2 := Nat.pow_le_pow_left hL1_le 2
              _ = 4 ^ 2 * (n + 1) ^ 2 := mul_pow _ _ _
              _ ≤ 4 ^ 6 * (n + 1) ^ 6 :=
                Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by decide))
                  (Nat.pow_le_pow_right (by omega) (by decide))
          calc MS * (L + 1) ^ 2 ≤ (MS + 1) ^ 3 * (4 ^ 6 * (n + 1) ^ 6) :=
                Nat.mul_le_mul hMS hLp
            _ ≤ 4 * (MS + 1) ^ 3 * 4 ^ 6 * (n + 1) ^ 6 := by nlinarith
        dsimp only [C] at hbig
        rw [mul_assoc] at hbig
        omega
      rw [hcard_fn] at hv₀
      dsimp only [SA]
      omega
    rcases exists_ne_of_card_lt sigA hlt_card with ⟨u₁, hu₁, u₂, hu₂, hne, hsig⟩
    have hP1 : P u₁ v₀ := (Finset.mem_filter.1 hu₁).2
    have hP2 : P u₂ v₀ := (Finset.mem_filter.1 hu₂).2
    let wStar := W2Gen u₁ v₀ v₀ u₂
    have hst_eq : (run u₁ v₀).st (tStar u₁ v₀) = (run u₂ v₀).st (tStar u₂ v₀) :=
      congrArg Prod.fst hsig
    have hpos_eq : (run u₁ v₀).pos (tStar u₁ v₀) = (run u₂ v₀).pos (tStar u₂ v₀) := by
      funext i
      exact congrArg Fin.val (congrFun (congrArg Prod.snd hsig) i)
    -- Segment 1: `[0, tStar u₁ v₀]` transferred from `W2 u₁ v₀` to `wStar`.
    have hseg1 := (run u₁ v₀).transfer_segment (w₂ := wStar)
      (by rw [hW2Gen_len, hW2Gen_len]) (Nat.zero_le _) (htStar_spec u₁ v₀).1
      (fun t _ ht i => (hW2_eq_u2 u₁ v₀ v₀ u₁ u₂ _ (by
        have := (htStar_spec u₁ v₀).2.2 t ht i; omega)).symm)
    -- Segment 2: `[tStar u₂ v₀, T₂]` transferred from `W2 u₂ v₀` to `wStar`.
    have hseg2 := (run u₂ v₀).transfer_segment (w₂ := wStar)
      (by rw [hW2Gen_len, hW2Gen_len]) (htStar_spec u₂ v₀).1 le_rfl
      (fun t ht htT i => (hW2_eq_u1 u₂ u₁ v₀ v₀ u₂ _ (le_trans (hP2 i)
        ((run u₂ v₀).pos_mono ht (Nat.le_of_lt htT) i))).symm)
    have haccStar := (run u₂ v₀).transfer_accepting (w₂ := wStar)
      (fun i => (hW2_eq_u1 u₂ u₁ v₀ v₀ u₂ _ (le_trans (hP2 i)
        ((run u₂ v₀).pos_mono (htStar_spec u₂ v₀).1 le_rfl i))).symm)
    have hglue : (⟨(run u₁ v₀).st (tStar u₁ v₀),
      fun i => wStar.drop ((run u₁ v₀).pos (tStar u₁ v₀) i)⟩ :
        MultiHeadFAConfig 2 Sym5 S) =
        ⟨(run u₂ v₀).st (tStar u₂ v₀), fun i => wStar.drop ((run u₂ v₀).pos (tStar u₂ v₀) i)⟩ := by
      apply MultiHeadFAConfig.ext
      · exact hst_eq
      · funext i; rw [hpos_eq]
    have hinit : (⟨(run u₁ v₀).st 0, fun i => wStar.drop ((run u₁ v₀).pos 0 i)⟩ :
        MultiHeadFAConfig 2 Sym5 S) = M.initConfig wStar := by
      apply MultiHeadFAConfig.ext
      · exact (run u₁ v₀).st_zero
      · funext i; simp [(run u₁ v₀).pos_zero i]
    exact hW2Gen_not_acc u₁ v₀ v₀ u₂ (Or.inl hne)
      ((MultiHeadFA.accepts_iff _ _).2 ⟨_, (hinit ▸ hseg1).trans (hglue ▸ hseg2), haccStar⟩)
  · -- Case B: fixed `u₀`, `2^n ≤ 2 * |S_B|`, 4-segment crossing-sequence pasting on `v`.
    let SB := Finset.univ.filter fun v : Fin n → Bool => ¬ P u₀ v
    let otherHead : Fin 2 → Fin 2 := fun h => ⟨1 - h.val, by omega⟩
    have hother_ne : ∀ h : Fin 2, otherHead h ≠ h := by
      intro h; fin_cases h <;> simp [otherHead]
    have hother_cases : ∀ (h i : Fin 2), i = h ∨ i = otherHead h := by
      intro h i; fin_cases h <;> fin_cases i <;> simp [otherHead]
    -- For each `v ∈ SB`, extract leading head `lead v` (at `3n+2`), `t1 v` (first time `lead`
    -- reaches `$ = 2n+1`), `reached2 v` (whether `otherHead (lead v)` reaches `2n+1`), and `t2 v`.
    have hB_data : ∀ v, ¬ P u₀ v →
        ∃ d : Fin 2 × ℕ × Bool × ℕ,
          (run u₀ v).pos (tStar u₀ v) d.1 = 3 * n + 2 ∧
          (run u₀ v).pos (tStar u₀ v) (otherHead d.1) < n ∧
          d.2.1 ≤ tStar u₀ v ∧
          (run u₀ v).pos d.2.1 d.1 = 2 * n + 1 ∧
          (∀ s < d.2.1, (run u₀ v).pos s d.1 < 2 * n + 1) ∧
          tStar u₀ v ≤ d.2.2.2 ∧ d.2.2.2 ≤ (run u₀ v).T ∧
          (d.2.2.1 = true → (run u₀ v).pos d.2.2.2 (otherHead d.1) = 2 * n + 1 ∧
            ∀ s < d.2.2.2, (run u₀ v).pos s (otherHead d.1) < 2 * n + 1) ∧
          (d.2.2.1 = false → d.2.2.2 = (run u₀ v).T ∧
            ∀ s ≤ (run u₀ v).T, (run u₀ v).pos s (otherHead d.1) < 2 * n + 1) := by
      intro v hnotP
      rcases (htStar_spec u₀ v).2.1 with ⟨h, hh⟩
      have hnot_all : ∃ j : Fin 2, (run u₀ v).pos (tStar u₀ v) j < n := by
        dsimp only [P] at hnotP; push Not at hnotP; exact hnotP
      rcases hnot_all with ⟨j, hj⟩
      have hj_eq : j = otherHead h := by
        rcases hother_cases h j with rfl | rfl
        · omega
        · rfl
      subst hj_eq
      rcases first_reach_nat ((run u₀ v).pos_zero h)
          (fun t ht => (run u₀ v).pos_step_bounds (lt_of_lt_of_le ht (htStar_spec u₀ v).1) h)
          (show 2 * n + 1 ≤ (run u₀ v).pos (tStar u₀ v) h by omega) with
        ⟨t1, ht1_le, hpos_t1, hlt_t1, _⟩
      by_cases hr2 : 2 * n + 1 ≤ (run u₀ v).pos (run u₀ v).T (otherHead h)
      · rcases first_reach_nat ((run u₀ v).pos_zero (otherHead h))
            (fun t ht => (run u₀ v).pos_step_bounds ht (otherHead h)) hr2 with
          ⟨t2, ht2_le, hpos_t2, hlt_t2, _⟩
        have htStar_le_t2 : tStar u₀ v ≤ t2 := by
          by_contra hlt; push Not at hlt
          have := (run u₀ v).pos_mono (Nat.le_of_lt hlt) (htStar_spec u₀ v).1 (otherHead h)
          omega
        exact ⟨(h, t1, true, t2), hh, hj, ht1_le, hpos_t1, hlt_t1, htStar_le_t2, ht2_le,
          fun _ => ⟨hpos_t2, hlt_t2⟩, fun hc => Bool.noConfusion hc⟩
      · refine ⟨(h, t1, false, (run u₀ v).T), hh, hj, ht1_le, hpos_t1, hlt_t1,
          (htStar_spec u₀ v).1, le_rfl, fun hc => Bool.noConfusion hc, fun _ => ⟨rfl,
            fun s hs => ?_⟩⟩
        dsimp only
        have := (run u₀ v).pos_mono hs le_rfl (otherHead h)
        omega
    let mkProf : (Fin n → Bool) → ℕ → Prof := fun v t =>
      ((run u₀ v).st t, fun i =>
        ⟨min ((run u₀ v).pos t i) L, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)
    let SigB := Fin 2 × Bool × Prof × Prof × Prof
    have hcard_sigB : Fintype.card SigB = 4 * (MS * (L + 1) ^ 2) ^ 3 := by
      simp [SigB, hcard_prof]; ring
    let sigB : (Fin n → Bool) → SigB := fun v =>
      if hv : ¬ P u₀ v then
        let d := Classical.choose (hB_data v hv)
        (d.1, d.2.2.1, mkProf v d.2.1, mkProf v (tStar u₀ v), mkProf v d.2.2.2)
      else
        (⟨0, by decide⟩, false, mkProf v 0, mkProf v 0, mkProf v 0)
    have hlt_card : Fintype.card SigB < SB.card := by
      have h1 : 2 * Fintype.card SigB < 2 ^ n := by
        have h2 : Fintype.card SigB ≤ 4 * (MS + 1) ^ 3 * 4 ^ 6 * (n + 1) ^ 6 := by
          rw [hcard_sigB]
          have hMS : MS ^ 3 ≤ (MS + 1) ^ 3 := Nat.pow_le_pow_left (Nat.le_succ _) 3
          have hLp : ((L + 1) ^ 2) ^ 3 ≤ 4 ^ 6 * (n + 1) ^ 6 := by
            rw [← Nat.pow_mul]
            calc (L + 1) ^ 6 ≤ (4 * (n + 1)) ^ 6 := Nat.pow_le_pow_left hL1_le 6
              _ = 4 ^ 6 * (n + 1) ^ 6 := mul_pow _ _ _
          calc 4 * (MS * (L + 1) ^ 2) ^ 3
              = 4 * (MS ^ 3 * ((L + 1) ^ 2) ^ 3) := by rw [mul_pow]
            _ ≤ 4 * ((MS + 1) ^ 3 * (4 ^ 6 * (n + 1) ^ 6)) :=
                Nat.mul_le_mul_left 4 (Nat.mul_le_mul hMS hLp)
            _ = 4 * (MS + 1) ^ 3 * 4 ^ 6 * (n + 1) ^ 6 := by ring
        dsimp only [C] at hbig
        rw [mul_assoc] at hbig
        omega
      rw [hcard_fn] at hu₀
      dsimp only [SB]
      omega
    rcases exists_ne_of_card_lt sigB hlt_card with ⟨v₁, hv₁, v₂, hv₂, hne, hsig⟩
    have hnP1 : ¬ P u₀ v₁ := (Finset.mem_filter.1 hv₁).2
    have hnP2 : ¬ P u₀ v₂ := (Finset.mem_filter.1 hv₂).2
    simp only [sigB, hnP1, hnP2, not_false_eq_true, ↓reduceDIte] at hsig
    have hsp1 := Classical.choose_spec (hB_data v₁ hnP1)
    have hsp2 := Classical.choose_spec (hB_data v₂ hnP2)
    generalize Classical.choose (hB_data v₁ hnP1) = d₁ at hsig hsp1
    generalize Classical.choose (hB_data v₂ hnP2) = d₂ at hsig hsp2
    rcases d₁ with ⟨h₁, t1₁, r2₁, t2₁⟩
    rcases d₂ with ⟨h₂, t1₂, r2₂, t2₂⟩
    dsimp only at hsig hsp1 hsp2
    have hr2_eq : r2₁ = r2₂ := congrArg (fun x => x.2.1) hsig
    have hp1_eq : mkProf v₁ t1₁ = mkProf v₂ t1₂ := congrArg (fun x => x.2.2.1) hsig
    have hpS_eq : mkProf v₁ (tStar u₀ v₁) = mkProf v₂ (tStar u₀ v₂) :=
      congrArg (fun x => x.2.2.2.1) hsig
    have hp2_eq : mkProf v₁ t2₁ = mkProf v₂ t2₂ := congrArg (fun x => x.2.2.2.2) hsig
    rcases hsp1 with ⟨h1_lead, h1_oth, h1_t1le, h1_post1, h1_ltt1, h1_tSle, h1_t2le, h1_r2t, h1_r2f⟩
    rcases hsp2 with ⟨h2_lead, h2_oth, h2_t1le, h2_post1, h2_ltt1, h2_tSle, h2_t2le, h2_r2t, h2_r2f⟩
    have hmkProf_eq : ∀ {ta tb}, ta ≤ (run u₀ v₁).T → tb ≤ (run u₀ v₂).T →
        mkProf v₁ ta = mkProf v₂ tb →
        (run u₀ v₁).st ta = (run u₀ v₂).st tb ∧ (run u₀ v₁).pos ta = (run u₀ v₂).pos tb := by
      intro ta tb hta htb heq
      refine ⟨congrArg Prod.fst heq, ?_⟩
      funext i
      have hv := congrArg Fin.val (congrFun (congrArg Prod.snd heq) i)
      dsimp only [mkProf] at hv
      have h1 := (run u₀ v₁).pos_le ta hta i; rw [hW2Gen_len] at h1
      have h2 := (run u₀ v₂).pos_le tb htb i; rw [hW2Gen_len] at h2
      rw [Nat.min_eq_left h1, Nat.min_eq_left h2] at hv
      exact hv
    let wStar := W2Gen u₀ v₁ v₂ u₀
    have hglue_cfg : ∀ {ta tb}, ta ≤ (run u₀ v₁).T → tb ≤ (run u₀ v₂).T →
        mkProf v₁ ta = mkProf v₂ tb →
        (⟨(run u₀ v₁).st ta, fun i => wStar.drop ((run u₀ v₁).pos ta i)⟩ :
          MultiHeadFAConfig 2 Sym5 S) =
        ⟨(run u₀ v₂).st tb, fun i => wStar.drop ((run u₀ v₂).pos tb i)⟩ := by
      intro ta tb hta htb heq
      rcases hmkProf_eq hta htb heq with ⟨hs, hp⟩
      apply MultiHeadFAConfig.ext
      · exact hs
      · funext i; rw [hp]
    -- Segment 1: `[0, t1₁]` from `W2 u₀ v₁` to `wStar` (both heads `< 2n+2`).
    have hseg1 := (run u₀ v₁).transfer_segment (w₂ := wStar)
      (by rw [hW2Gen_len, hW2Gen_len]) (Nat.zero_le _) (le_trans h1_t1le (htStar_spec u₀ v₁).1)
      (fun t _ ht i => (hW2_eq_v2 u₀ v₁ v₁ v₂ u₀ _ (Or.inl (by
        rcases hother_cases h₁ i with rfl | rfl
        · have := h1_ltt1 t ht; omega
        · have := (run u₀ v₁).pos_mono (le_trans (Nat.le_of_lt ht) h1_t1le)
            (htStar_spec u₀ v₁).1 (otherHead h₁)
          omega))).symm)
    -- Segment 2: `[t1₂, tStar u₀ v₂]` from `W2 u₀ v₂` to `wStar` (`h₂ ≥ 2n+1`, `otherHead h₂ < n`).
    have hseg2 := (run u₀ v₂).transfer_segment (w₂ := wStar)
      (by rw [hW2Gen_len, hW2Gen_len]) h2_t1le (htStar_spec u₀ v₂).1
      (fun t ht1 htS i => (hW2_eq_v1 u₀ v₂ v₁ v₂ u₀ _ (by
        rcases hother_cases h₂ i with hi | hi
        · right; rw [hi]
          have := (run u₀ v₂).pos_mono ht1 (le_trans (Nat.le_of_lt htS) (htStar_spec u₀ v₂).1) h₂
          omega
        · left; rw [hi]
          have := (run u₀ v₂).pos_mono (Nat.le_of_lt htS) (htStar_spec u₀ v₂).1 (otherHead h₂)
          omega)).symm)
    -- Segment 3: `[tStar u₀ v₁, t2₁]` from `W2 u₀ v₁` to `wStar` (`h₁ ≥ 3n+2`, `otherHead h₁ <
    -- 2n+1`).
    have hseg3 := (run u₀ v₁).transfer_segment (w₂ := wStar)
      (by rw [hW2Gen_len, hW2Gen_len]) h1_tSle h1_t2le
      (fun t htS ht2 i => (hW2_eq_v2 u₀ v₁ v₁ v₂ u₀ _ (by
        rcases hother_cases h₁ i with hi | hi
        · right; rw [hi]
          have := (run u₀ v₁).pos_mono htS (le_trans (Nat.le_of_lt ht2) h1_t2le) h₁
          omega
        · left; rw [hi]
          cases hr1 : r2₁ with
          | true => have := (h1_r2t hr1).2 t ht2; omega
          | false =>
            have := (h1_r2f hr1).2 t (le_trans (Nat.le_of_lt ht2) h1_t2le); omega)).symm)
    have hinit : (⟨(run u₀ v₁).st 0, fun i => wStar.drop ((run u₀ v₁).pos 0 i)⟩ :
        MultiHeadFAConfig 2 Sym5 S) = M.initConfig wStar := by
      apply MultiHeadFAConfig.ext
      · exact (run u₀ v₁).st_zero
      · funext i; simp [(run u₀ v₁).pos_zero i]
    have hreach_t2_1 : Relation.ReflTransGen M.Step (M.initConfig wStar)
        ⟨(run u₀ v₁).st t2₁, fun i => wStar.drop ((run u₀ v₁).pos t2₁ i)⟩ := by
      have hg1 := hglue_cfg (le_trans h1_t1le (htStar_spec u₀ v₁).1)
        (le_trans h2_t1le (htStar_spec u₀ v₂).1) hp1_eq
      have hgS := hglue_cfg (htStar_spec u₀ v₁).1 (htStar_spec u₀ v₂).1 hpS_eq
      exact (((hinit ▸ hseg1).trans (hg1 ▸ hseg2)).trans (hgS.symm ▸ hseg3))
    cases hr1 : r2₁ with
    | false =>
      have ht2eq : t2₁ = (run u₀ v₁).T := (h1_r2f hr1).1
      have haccStar := (run u₀ v₁).transfer_accepting (w₂ := wStar) (fun i =>
        (hW2_eq_v2 u₀ v₁ v₁ v₂ u₀ _ (by
          rcases hother_cases h₁ i with hi | hi
          · right; rw [hi]
            have := (run u₀ v₁).pos_mono (htStar_spec u₀ v₁).1 le_rfl h₁
            omega
          · left; rw [hi]
            have := (h1_r2f hr1).2 (run u₀ v₁).T le_rfl
            omega)).symm)
      exact hW2Gen_not_acc u₀ v₁ v₂ u₀ (Or.inr hne)
        ((MultiHeadFA.accepts_iff _ _).2 ⟨_, ht2eq ▸ hreach_t2_1, haccStar⟩)
    | true =>
      have hr2_true : r2₂ = true := hr2_eq.symm.trans hr1
      -- Segment 4: `[t2₂, T₂]` from `W2 u₀ v₂` to `wStar` (both heads `≥ 2n+1`).
      have hseg4 := (run u₀ v₂).transfer_segment (w₂ := wStar)
        (by rw [hW2Gen_len, hW2Gen_len]) h2_t2le le_rfl
        (fun t ht2 htT i => (hW2_eq_v1 u₀ v₂ v₁ v₂ u₀ _ (Or.inr (by
          rcases hother_cases h₂ i with hi | hi
          · rw [hi]
            have := (run u₀ v₂).pos_mono (le_trans h2_tSle ht2) (Nat.le_of_lt htT) h₂
            omega
          · rw [hi]
            have := (run u₀ v₂).pos_mono ht2 (Nat.le_of_lt htT) (otherHead h₂)
            have hp2 := (h2_r2t hr2_true).1
            omega))).symm)
      have haccStar := (run u₀ v₂).transfer_accepting (w₂ := wStar) (fun i =>
        (hW2_eq_v1 u₀ v₂ v₁ v₂ u₀ _ (Or.inr (by
          rcases hother_cases h₂ i with hi | hi
          · rw [hi]
            have := (run u₀ v₂).pos_mono (htStar_spec u₀ v₂).1 le_rfl h₂
            omega
          · rw [hi]
            have := (run u₀ v₂).pos_mono h2_t2le le_rfl (otherHead h₂)
            have hp2 := (h2_r2t hr2_true).1
            omega))).symm)
      have hg2 := hglue_cfg h1_t2le h2_t2le hp2_eq
      exact hW2Gen_not_acc u₀ v₁ v₂ u₀ (Or.inr hne)
        ((MultiHeadFA.accepts_iff _ _).2 ⟨_, hreach_t2_1.trans (hg2 ▸ hseg4), haccStar⟩)

/-- For `k = 1`, `L_rcc ∉ ℒ(1-DFA)` (corollary of `lrcc_not_mem_twoDFA`). -/
theorem lrcc_not_mem_oneDFA : langLrcc ∉ kDFALang 1 Sym5 :=
  fun h => lrcc_not_mem_twoDFA (kDFALang_mono_degree (by decide) Sym5 h)

/-- Case-1 disproof of Theorem 7's membership claim at `k = 1`: `L_rcc ∉ ℒ(DRPCFA(1))`. -/
theorem lrcc_not_mem_drpcfa_one : langLrcc ∉ drpcfaLang 1 Sym5 :=
  fun h => lrcc_not_mem_oneDFA (pcfaFamily_det_subset_kDFALang false true 1 Sym5 h)

/-- Case-1 disproof of Theorem 7's membership claim at `k = 2`: `L_rcc ∉ ℒ(DRPCFA(2))`. -/
theorem lrcc_not_mem_drpcfa_two : langLrcc ∉ drpcfaLang 2 Sym5 :=
  fun h => lrcc_not_mem_twoDFA (pcfaFamily_det_subset_kDFALang false true 2 Sym5 h)

/-- Case-1 disproof of Theorem 7's `nfDRPCFA` membership claim at `k = 1`. -/
theorem lrcc_not_mem_nfDRPCFA_one : langLrcc ∉ nfDRPCFALang 1 Sym5 := by
  rw [(nfPCFA_family_equalities (by decide) Sym5).2.2]
  exact lrcc_not_mem_oneDFA

/-- Case-1 disproof of Theorem 7's `nfDRPCFA` membership claim at `k = 2`. -/
theorem lrcc_not_mem_nfDRPCFA_two : langLrcc ∉ nfDRPCFALang 2 Sym5 := by
  rw [(nfPCFA_family_equalities (by decide) Sym5).2.2]
  exact lrcc_not_mem_twoDFA

/-! ### Part 2: `L_rc ∉ ℒ(nfDCPCFA(2))` (Degree-2 Separation) -/

/-- For `k = 2`, `L_rc ∉ ℒ(nfDCPCFA(2))`, providing the degree-2 separation witness for
`ℒ(nfDCPCFA(2)) ⊂ ℒ(2-DFA)` (`main.tex:544, 679`, Figure 1). -/
theorem lrc_not_mem_nfDCPCFA_two : langLrc ∉ nfDCPCFALang 2 Sym5 := by
  classical
  rintro hmem
  rw [mem_nfPCFAFamily_iff] at hmem
  rcases hmem with ⟨S, hfin, A, hdet', hcent', hL⟩
  have hdet : A.IsDeterministic := hdet' rfl
  rcases (NfPCFA.isCentralized_iff _).1 (hcent' rfl) with ⟨c₀, hcent⟩
  let c₁ : Fin 2 := ⟨1 - c₀.val, by omega⟩
  have hc₁_ne : c₁ ≠ c₀ := by fin_cases c₀ <;> simp [c₁]
  have hc_cases : ∀ i : Fin 2, i = c₀ ∨ i = c₁ := by
    intro i; fin_cases c₀ <;> fin_cases i <;> simp [c₁]
  have : ∀ i, Fintype (S i) := fun i => Fintype.ofFinite (S i)
  let M0 := Fintype.card (S c₀)
  let M1 := Fintype.card (S c₁)
  let MS := Fintype.card ((i : Fin 2) → S i)
  have hM1_pos : 1 ≤ M1 := Fintype.card_pos_iff.2 ⟨A.init c₁⟩
  -- Choose `n ≥ 4 * M1 + 4` large enough that `2 * |SigB| < 2^n`.
  let N₀ := 4 * M1 + 4
  let C : ℕ := 2 * (4 * (MS + 1) ^ 3 * 36 ^ 3 * 5 ^ 6)
  rcases exists_nat_ge_mul_pow_lt_two_pow N₀ C 12 with ⟨n, hnN0, hbig⟩
  have hn1 : 1 ≤ n := by omega
  have hM1_n : M1 * (2 * n + 2) ≤ n ^ 2 := by dsimp only [N₀] at hnN0; nlinarith
  let L := n ^ 2 + 4 * n + 3
  let Pv1 := n + 1 + n ^ 2
  let Pdol := n ^ 2 + 2 * n + 1
  let Pv2 := n ^ 2 + 3 * n + 3
  let WrcGen : (Fin n → Bool) → (Fin n → Bool) → (Fin n → Bool) → (Fin n → Bool) → List Sym5 :=
    fun u v u' v' => wordLrcGen (ofFnBoolWord u) (ofFnBoolWord v) (n ^ 2)
      (ofFnBoolWord u') (ofFnBoolWord v')
  let Wrc : (Fin n → Bool) → (Fin n → Bool) → List Sym5 := fun u v => WrcGen u v u v
  have hWrcGen_len : ∀ u v u' v', (WrcGen u v u' v').length = L := by
    intro u v u' v'
    simp only [WrcGen, length_wordLrcGen, length_ofFnBoolWord, L]
    omega
  have hWrc_acc : ∀ u v, A.Accepts false (Wrc u v) := by
    intro u v
    have hmem' : Wrc u v ∈ A.language false := by
      rw [hL, mem_langLrc_iff]
      exact ⟨ofFnBoolWord u, ofFnBoolWord v, n ^ 2,
        isABWord_ofFnBoolWord u, isABWord_ofFnBoolWord v, rfl⟩
    exact (NfPCFA.mem_language_iff A false _).1 hmem'
  have hWrcGen_not_acc : ∀ u v u' v', (u ≠ u' ∨ v ≠ v') → ¬ A.Accepts false (WrcGen u v u' v') := by
    intro u v u' v' hne hacc
    have hmem' : WrcGen u v u' v' ∈ langLrc := hL ▸ (NfPCFA.mem_language_iff A false _).2 hacc
    rw [wordLrcGen_mem_langLrc_iff (isABWord_ofFnBoolWord u) (isABWord_ofFnBoolWord v)
      (isABWord_ofFnBoolWord u') (isABWord_ofFnBoolWord v')] at hmem'
    rcases hne with hu | hv
    · exact hu (ofFnBoolWord_injective hmem'.1)
    · exact hv (ofFnBoolWord_injective hmem'.2)
  -- Block agreement lemmas for `WrcGen`.
  have hWrc_eq_u2 : ∀ u v u₁ u₂ v' p, (p < Pdol + 1 ∨ Pv2 - 1 ≤ p) →
      headSym ((WrcGen u v u₁ v').drop p) = headSym ((WrcGen u v u₂ v').drop p) := by
    intro u v u₁ u₂ v' p hp
    let A0 := ofFnBoolWord u ++ [.hash] ++ List.replicate (n ^ 2) .c ++ ofFnBoolWord v ++ [.dollar]
    let B0 := [.hash] ++ ofFnBoolWord v'
    have h1 : WrcGen u v u₁ v' = A0 ++ ofFnBoolWord u₁ ++ B0 := by
      simp [WrcGen, A0, B0, wordLrcGen_split_u', List.append_assoc]
    have h2 : WrcGen u v u₂ v' = A0 ++ ofFnBoolWord u₂ ++ B0 := by
      simp [WrcGen, A0, B0, wordLrcGen_split_u', List.append_assoc]
    rw [h1, h2]
    refine headSym_drop_mid_eq (by simp [length_ofFnBoolWord]) ?_
    rcases hp with h | h
    · left; simp [A0, length_ofFnBoolWord]; omega
    · right; simp [A0, length_ofFnBoolWord]; omega
  have hWrc_eq_u1 : ∀ u₁ u₂ v u' v' p, n ≤ p →
      headSym ((WrcGen u₁ v u' v').drop p) = headSym ((WrcGen u₂ v u' v').drop p) := by
    intro u₁ u₂ v u' v' p hp
    let suf := [.hash] ++ List.replicate (n ^ 2) .c ++ ofFnBoolWord v ++ [.dollar] ++
      ofFnBoolWord u' ++ [.hash] ++ ofFnBoolWord v'
    have h1 : WrcGen u₁ v u' v' = [] ++ ofFnBoolWord u₁ ++ suf := by
      simp [WrcGen, suf, wordLrcGen_split_u, List.append_assoc]
    have h2 : WrcGen u₂ v u' v' = [] ++ ofFnBoolWord u₂ ++ suf := by
      simp [WrcGen, suf, wordLrcGen_split_u, List.append_assoc]
    rw [h1, h2]
    refine headSym_drop_mid_eq (by simp [length_ofFnBoolWord]) (Or.inr ?_)
    simp [length_ofFnBoolWord]; omega
  have hWrc_eq_v2 : ∀ u v u' v₁ v₂ p, (p < Pv2 ∨ L ≤ p) →
      headSym ((WrcGen u v u' v₁).drop p) = headSym ((WrcGen u v u' v₂).drop p) := by
    intro u v u' v₁ v₂ p hp
    let A0 := ofFnBoolWord u ++ [.hash] ++ List.replicate (n ^ 2) .c ++ ofFnBoolWord v ++
      [.dollar] ++ ofFnBoolWord u' ++ [.hash]
    have h1 : WrcGen u v u' v₁ = A0 ++ ofFnBoolWord v₁ ++ [] := by
      simp [WrcGen, A0, wordLrcGen_split_v', List.append_assoc]
    have h2 : WrcGen u v u' v₂ = A0 ++ ofFnBoolWord v₂ ++ [] := by
      simp [WrcGen, A0, wordLrcGen_split_v', List.append_assoc]
    rw [h1, h2]
    refine headSym_drop_mid_eq (by simp [length_ofFnBoolWord]) ?_
    rcases hp with h | h
    · left; simp [A0, length_ofFnBoolWord]; omega
    · right; simp [A0, length_ofFnBoolWord]; omega
  have hWrc_eq_v1 : ∀ u v₁ v₂ u' v' p, (p < Pv1 ∨ Pdol ≤ p) →
      headSym ((WrcGen u v₁ u' v').drop p) = headSym ((WrcGen u v₂ u' v').drop p) := by
    intro u v₁ v₂ u' v' p hp
    let A0 := ofFnBoolWord u ++ [.hash] ++ List.replicate (n ^ 2) .c
    let B0 := [.dollar] ++ ofFnBoolWord u' ++ [.hash] ++ ofFnBoolWord v'
    have h1 : WrcGen u v₁ u' v' = A0 ++ ofFnBoolWord v₁ ++ B0 := by
      simp [WrcGen, A0, B0, wordLrcGen_split_v, List.append_assoc]
    have h2 : WrcGen u v₂ u' v' = A0 ++ ofFnBoolWord v₂ ++ B0 := by
      simp [WrcGen, A0, B0, wordLrcGen_split_v, List.append_assoc]
    rw [h1, h2]
    refine headSym_drop_mid_eq (by simp [length_ofFnBoolWord]) ?_
    rcases hp with h | h
    · left; simp [A0, length_ofFnBoolWord]; omega
    · right; simp [A0, length_ofFnBoolWord]; omega
  -- Choose a macro-step run `run u v` for every `(u, v)`.
  let run : (u v : Fin n → Bool) → NfDcpcfaRun A c₀ (Wrc u v) :=
    fun u v => Classical.choice (A.exists_dcpcfaRun_of_accepts hcent (hWrc_acc u v))
  -- Claim 0: some component reaches `Pdol` (`$`).
  have hreach_dol : ∀ u v, ∃ t ≤ (run u v).T, ∃ i, Pdol ≤ (run u v).pos t i := by
    intro u v
    by_contra hno
    push Not at hno
    rcases exists_ne_boolFn hn1 u with ⟨u', hu'⟩
    have hseg := (run u v).transfer_segment (w₂ := WrcGen u v u' v)
      (by rw [hWrcGen_len, hWrcGen_len]) (Nat.zero_le _) le_rfl
      (fun t _ ht i => (hWrc_eq_u2 u v u u' v _ (Or.inl (by
        have := hno t (Nat.le_of_lt ht) i; omega))).symm)
    have hacc' := (run u v).transfer_accepting (w₂ := WrcGen u v u' v)
      (fun i => (hWrc_eq_u2 u v u u' v _ (Or.inl (by
        have := hno (run u v).T le_rfl i; omega))).symm)
    have hinit : NfPCFA.mkInnateCfg (S := S) (WrcGen u v u' v) ((run u v).st 0) ((run u v).pos 0) =
        A.initConfig (WrcGen u v u' v) := by
      rw [(run u v).st_zero, show (run u v).pos 0 = fun _ => 0 from funext (run u v).pos_zero]
      exact NfPCFA.mkInnateCfg_init A _
    exact hWrcGen_not_acc u v u' v (Or.inl hu'.symm)
      ((NfPCFA.accepts_iff _ _ _).2 ⟨_, hinit ▸ hseg, hacc'⟩)
  -- `tStar u v` = first macro-step some component reaches `Pdol`.
  have htStar_ex : ∀ u v, ∃ t ≤ (run u v).T,
      (∃ i, (run u v).pos t i = Pdol) ∧ (∀ s < t, ∀ i, (run u v).pos s i < Pdol) ∧ Pdol ≤ t := by
    intro u v
    rcases hreach_dol u v with ⟨t0, ht0, i0, hi0⟩
    have hT : ∃ i, Pdol ≤ (run u v).pos (run u v).T i :=
      ⟨i0, le_trans hi0 ((run u v).pos_mono ht0 le_rfl i0)⟩
    exact first_reach_any (run u v).pos_zero (fun t ht => (run u v).pos_step_bounds ht) hT
  let tStar : (Fin n → Bool) → (Fin n → Bool) → ℕ := fun u v => Classical.choose (htStar_ex u v)
  have htStar_spec : ∀ u v, tStar u v ≤ (run u v).T ∧
      (∃ i, (run u v).pos (tStar u v) i = Pdol) ∧
      (∀ s < tStar u v, ∀ i, (run u v).pos s i < Pdol) ∧ Pdol ≤ tStar u v :=
    fun u v => Classical.choose_spec (htStar_ex u v)
  -- Profile at a single macro-step: `(st, pos, headSym)`.
  let Prof := ((i : Fin 2) → S i) × (Fin 2 → Fin (L + 1)) × (Fin 2 → TapeSymbol Sym5)
  have hcard_ts5 : Fintype.card (TapeSymbol Sym5) = 6 := by
    have he : TapeSymbol Sym5 ≃ Option Sym5 :=
      { toFun := fun x => match x with | .eoi => none | .sym s => some s
        invFun := fun o => match o with | none => .eoi | some s => .sym s
        left_inv := fun x => by cases x <;> rfl
        right_inv := fun o => by cases o <;> rfl }
    rw [Fintype.card_congr he, Fintype.card_option]
    have h5 : Fintype.card Sym5 = 5 := by
      have he5 : Sym5 ≃ Fin 5 :=
        { toFun := fun s => match s with
            | .a => ⟨0, by decide⟩ | .b => ⟨1, by decide⟩ | .c => ⟨2, by decide⟩
            | .hash => ⟨3, by decide⟩ | .dollar => ⟨4, by decide⟩
          invFun := fun i => match i.val with
            | 0 => .a | 1 => .b | 2 => .c | 3 => .hash | _ => .dollar
          left_inv := fun s => by cases s <;> rfl
          right_inv := fun i => by fin_cases i <;> rfl }
      rw [Fintype.card_congr he5, Fintype.card_fin]
    omega
  have hcard_prof : Fintype.card Prof = MS * (L + 1) ^ 2 * 36 := by
    simp only [Prof, MS, Fintype.card_prod, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, hcard_ts5]
    ring
  have hL1_le : L + 1 ≤ 5 * (n + 1) ^ 2 := by dsimp only [L]; nlinarith
  let mkProf : (u v : Fin n → Bool) → ℕ → Prof := fun u v t =>
    ((run u v).st t,
     fun i => ⟨min ((run u v).pos t i) L, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩,
     fun i => headSym ((Wrc u v).drop ((run u v).pos t i)))
  have hmkProf_eq : ∀ {u₁ v₁ u₂ v₂ ta tb}, ta ≤ (run u₁ v₁).T → tb ≤ (run u₂ v₂).T →
      mkProf u₁ v₁ ta = mkProf u₂ v₂ tb →
      (run u₁ v₁).st ta = (run u₂ v₂).st tb ∧
      (run u₁ v₁).pos ta = (run u₂ v₂).pos tb ∧
      (∀ i, headSym ((Wrc u₁ v₁).drop ((run u₁ v₁).pos ta i)) =
        headSym ((Wrc u₂ v₂).drop ((run u₂ v₂).pos tb i))) := by
    intro u₁ v₁ u₂ v₂ ta tb hta htb heq
    have hst := congrArg Prod.fst heq
    have hrest := congrArg Prod.snd heq
    have hpos : (run u₁ v₁).pos ta = (run u₂ v₂).pos tb := by
      funext i
      have hv := congrArg Fin.val (congrFun (congrArg Prod.fst hrest) i)
      dsimp only [mkProf] at hv
      have h1 := (run u₁ v₁).pos_le ta hta i; rw [hWrcGen_len] at h1
      have h2 := (run u₂ v₂).pos_le tb htb i; rw [hWrcGen_len] at h2
      rw [Nat.min_eq_left h1, Nat.min_eq_left h2] at hv
      exact hv
    have hsym : ∀ i, headSym ((Wrc u₁ v₁).drop ((run u₁ v₁).pos ta i)) =
        headSym ((Wrc u₂ v₂).drop ((run u₂ v₂).pos tb i)) :=
      fun i => congrFun (congrArg Prod.snd hrest) i
    exact ⟨hst, hpos, hsym⟩
  -- 2D fiber split on `P u v ↔ n ≤ (run u v).pos (tStar u v) c₀`.
  let P : (Fin n → Bool) → (Fin n → Bool) → Prop :=
    fun u v => n ≤ (run u v).pos (tStar u v) c₀
  have hcard_fn : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
  have hsplit := exists_fiber_split (α := Fin n → Bool) (β := Fin n → Bool) rfl (by simp) P
  rcases hsplit with ⟨v₀, hv₀⟩ | ⟨u₀, hu₀⟩
  · -- Case A: fixed `v₀`, `n ≤ pos (tStar) c₀`; collide `Prof` at `tStar`.
    let SA := Finset.univ.filter fun u : Fin n → Bool => P u v₀
    let sigA : (Fin n → Bool) → Prof := fun u => mkProf u v₀ (tStar u v₀)
    have hlt_card : Fintype.card Prof < SA.card := by
      have h1 : 2 * Fintype.card Prof < 2 ^ n := by
        have h2 : Fintype.card Prof ≤ 4 * (MS + 1) ^ 3 * 36 ^ 3 * 5 ^ 6 * (n + 1) ^ 12 := by
          rw [hcard_prof]
          have hMS : MS ≤ (MS + 1) ^ 3 := by
            calc MS ≤ MS + 1 := Nat.le_succ _
              _ = (MS + 1) ^ 1 := (pow_one _).symm
              _ ≤ (MS + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
          have hLp : (L + 1) ^ 2 ≤ 5 ^ 6 * (n + 1) ^ 12 := by
            calc (L + 1) ^ 2 ≤ (5 * (n + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left hL1_le 2
              _ = 5 ^ 2 * (n + 1) ^ 4 := by ring
              _ ≤ 5 ^ 6 * (n + 1) ^ 12 :=
                Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by decide))
                  (Nat.pow_le_pow_right (by omega) (by decide))
          have h36 : 36 ≤ 36 ^ 3 := by decide
          calc MS * (L + 1) ^ 2 * 36
              ≤ (MS + 1) ^ 3 * (5 ^ 6 * (n + 1) ^ 12) * 36 ^ 3 :=
                Nat.mul_le_mul (Nat.mul_le_mul hMS hLp) h36
            _ ≤ 4 * (MS + 1) ^ 3 * 36 ^ 3 * 5 ^ 6 * (n + 1) ^ 12 := by nlinarith
        dsimp only [C] at hbig
        rw [mul_assoc] at hbig
        omega
      rw [hcard_fn] at hv₀
      dsimp only [SA]
      omega
    rcases exists_ne_of_card_lt sigA hlt_card with ⟨u₁, hu₁, u₂, hu₂, hne, hsig⟩
    have hP1 : P u₁ v₀ := (Finset.mem_filter.1 hu₁).2
    have hP2 : P u₂ v₀ := (Finset.mem_filter.1 hu₂).2
    rcases hmkProf_eq (htStar_spec u₁ v₀).1 (htStar_spec u₂ v₀).1 hsig with ⟨hst_eq, hpos_eq,
      hsym_eq⟩
    let wStar := WrcGen u₁ v₀ u₂ v₀
    have hseg1 := (run u₁ v₀).transfer_segment (w₂ := wStar)
      (by rw [hWrcGen_len, hWrcGen_len]) (Nat.zero_le _) (htStar_spec u₁ v₀).1
      (fun t _ ht i => (hWrc_eq_u2 u₁ v₀ u₁ u₂ v₀ _ (Or.inl (by
        have := (htStar_spec u₁ v₀).2.2.1 t ht i; omega))).symm)
    -- In `[tStar u₂ v₀, T₂]`, `c₀` is `≥ n`; `c₁` is either `≥ n` or stuck at `< n`!
    have hagree2 : ∀ t, tStar u₂ v₀ ≤ t → t ≤ (run u₂ v₀).T → ∀ i,
        headSym (wStar.drop ((run u₂ v₀).pos t i)) =
          headSym ((Wrc u₂ v₀).drop ((run u₂ v₀).pos t i)) := by
      intro t ht htT i
      rcases hc_cases i with hi | hi
      · rw [hi]
        exact (hWrc_eq_u1 u₂ u₁ v₀ u₂ v₀ _ (le_trans hP2 ((run u₂ v₀).pos_mono ht htT c₀))).symm
      · rw [hi]
        by_cases hge : n ≤ (run u₂ v₀).pos (tStar u₂ v₀) c₁
        · exact (hWrc_eq_u1 u₂ u₁ v₀ u₂ v₀ _ (le_trans hge ((run u₂ v₀).pos_mono ht htT c₁))).symm
        · -- `c₁` stayed `< n` for `tStar ≥ Pdol > M1 * n` steps, so `c₁` is stuck forever!
          have hplt : (run u₂ v₀).pos (tStar u₂ v₀) c₁ < (Wrc u₂ v₀).length := by
            rw [hWrcGen_len]; dsimp only [L]; omega
          have hst_c1 := ((run u₂ v₀).stuck_of_bounded hdet hc₁_ne (t_a := 0)
            (t_b := tStar u₂ v₀) (m := n) (Nat.zero_le _) (htStar_spec u₂ v₀).1 hplt
            (by rw [(run u₂ v₀).pos_zero]; omega)
            (by
              have htS := (htStar_spec u₂ v₀).2.2.2
              dsimp only [M1, Pdol, N₀] at htS hnN0 ⊢
              rw [Nat.sub_zero]
              nlinarith)).1
          rw [hst_c1 t ht htT]
          have hdich : headSym (wStar.drop ((run u₂ v₀).pos (tStar u₂ v₀) c₁)) =
              headSym ((Wrc u₁ v₀).drop ((run u₂ v₀).pos (tStar u₂ v₀) c₁)) :=
            (hWrc_eq_u2 u₁ v₀ u₁ u₂ v₀ _ (Or.inl (by dsimp only [Pdol]; omega))).symm
          have hsym_c1 := hsym_eq c₁
          rw [hpos_eq] at hsym_c1
          exact (headSym_drop_eq_of_dichotomy (Or.inl hdich) hsym_c1).2
    have hseg2 := (run u₂ v₀).transfer_segment (w₂ := wStar)
      (by rw [hWrcGen_len, hWrcGen_len]) (htStar_spec u₂ v₀).1 le_rfl
      (fun t ht htT i => hagree2 t ht (Nat.le_of_lt htT) i)
    have haccStar := (run u₂ v₀).transfer_accepting (w₂ := wStar)
      (fun i => hagree2 (run u₂ v₀).T (htStar_spec u₂ v₀).1 le_rfl i)
    have hinit : NfPCFA.mkInnateCfg (S := S) wStar ((run u₁ v₀).st 0) ((run u₁ v₀).pos 0) =
        A.initConfig wStar := by
      rw [(run u₁ v₀).st_zero, show (run u₁ v₀).pos 0 = fun _ => 0 from funext (run u₁ v₀).pos_zero]
      exact NfPCFA.mkInnateCfg_init A _
    have hglue : NfPCFA.mkInnateCfg (S := S) wStar ((run u₁ v₀).st (tStar u₁ v₀))
        ((run u₁ v₀).pos (tStar u₁ v₀)) =
        NfPCFA.mkInnateCfg (S := S) wStar ((run u₂ v₀).st (tStar u₂ v₀))
        ((run u₂ v₀).pos (tStar u₂ v₀)) := by
      rw [hst_eq, hpos_eq]
    exact hWrcGen_not_acc u₁ v₀ u₂ v₀ (Or.inl hne)
      ((NfPCFA.accepts_iff _ _ _).2 ⟨_, (hinit ▸ hseg1).trans (hglue ▸ hseg2), haccStar⟩)
  · -- Case B: fixed `u₀`, `pos (tStar) c₀ < n` (hence `pos (tStar) c₁ = Pdol`).
    let SB := Finset.univ.filter fun v : Fin n → Bool => ¬ P u₀ v
    have hB_data : ∀ v, ¬ P u₀ v →
        ∃ d : Bool × Bool × ℕ × ℕ,
          (run u₀ v).pos (tStar u₀ v) c₁ = Pdol ∧
          (run u₀ v).pos (tStar u₀ v) c₀ < n ∧
          tStar u₀ v ≤ d.2.2.1 ∧ d.2.2.1 ≤ d.2.2.2 ∧ d.2.2.2 ≤ (run u₀ v).T ∧
          (d.1 = false → d.2.2.1 = (run u₀ v).T ∧ d.2.2.2 = (run u₀ v).T ∧ d.2.1 = false ∧
            ∀ s ≤ (run u₀ v).T, (run u₀ v).pos s c₀ < Pv1) ∧
          (d.1 = true → (run u₀ v).pos d.2.2.1 c₀ = Pv1 ∧
            (∀ s < d.2.2.1, (run u₀ v).pos s c₀ < Pv1) ∧
            n ^ 2 ≤ d.2.2.1 - tStar u₀ v ∧
            (d.2.1 = true → (run u₀ v).pos d.2.2.2 c₀ = Pdol ∧
              ∀ s < d.2.2.2, (run u₀ v).pos s c₀ < Pdol) ∧
            (d.2.1 = false → d.2.2.2 = (run u₀ v).T ∧
              ∀ s ≤ (run u₀ v).T, (run u₀ v).pos s c₀ < Pdol)) := by
      intro v hnotP
      have hc0_lt : (run u₀ v).pos (tStar u₀ v) c₀ < n := Nat.lt_of_not_ge hnotP
      rcases (htStar_spec u₀ v).2.1 with ⟨j, hj⟩
      have hj_eq : j = c₁ := by
        rcases hc_cases j with rfl | rfl
        · dsimp only [Pdol] at hj; omega
        · rfl
      subst hj_eq
      by_cases h1 : Pv1 ≤ (run u₀ v).pos (run u₀ v).T c₀
      · rcases first_reach_nat ((run u₀ v).pos_zero c₀)
            (fun t ht => (run u₀ v).pos_step_bounds ht c₀) h1 with
          ⟨tv1, htv1_T, hpos_tv1, hlt_tv1, _⟩
        have htS_le_tv1 : tStar u₀ v ≤ tv1 := by
          by_contra hlt; push Not at hlt
          have := (run u₀ v).pos_mono (Nat.le_of_lt hlt) (htStar_spec u₀ v).1 c₀
          dsimp only [Pv1] at hpos_tv1; omega
        have hgap : n ^ 2 ≤ tv1 - tStar u₀ v := by
          have hadd : ∀ u, tStar u₀ v + u ≤ (run u₀ v).T →
              (run u₀ v).pos (tStar u₀ v + u) c₀ ≤ (run u₀ v).pos (tStar u₀ v) c₀ + u := by
            intro u
            induction u with
            | zero => intro _; simp
            | succ u ih =>
              intro hu
              have hst := ((run u₀ v).pos_step_bounds (t := tStar u₀ v + u) (by omega) c₀).2
              have hih := ih (by omega)
              rw [← Nat.add_assoc]
              omega
          have := hadd (tv1 - tStar u₀ v) (by omega)
          rw [show tStar u₀ v + (tv1 - tStar u₀ v) = tv1 by omega, hpos_tv1] at this
          dsimp only [Pv1] at this; omega
        by_cases h2 : Pdol ≤ (run u₀ v).pos (run u₀ v).T c₀
        · rcases first_reach_nat ((run u₀ v).pos_zero c₀)
              (fun t ht => (run u₀ v).pos_step_bounds ht c₀) h2 with
            ⟨tdol, htdol_T, hpos_tdol, hlt_tdol, _⟩
          have htv1_le_tdol : tv1 ≤ tdol := by
            by_contra hlt; push Not at hlt
            have := (run u₀ v).pos_mono (Nat.le_of_lt hlt) htv1_T c₀
            dsimp only [Pv1, Pdol] at hpos_tv1 hpos_tdol; omega
          exact ⟨(true, true, tv1, tdol), hj, hc0_lt, htS_le_tv1, htv1_le_tdol, htdol_T,
            fun hc => Bool.noConfusion hc,
            fun _ => ⟨hpos_tv1, hlt_tv1, hgap, fun _ => ⟨hpos_tdol, hlt_tdol⟩,
              fun hc => Bool.noConfusion hc⟩⟩
        · refine ⟨(true, false, tv1, (run u₀ v).T), hj, hc0_lt, htS_le_tv1, htv1_T, le_rfl,
            fun hc => Bool.noConfusion hc,
            fun _ => ⟨hpos_tv1, hlt_tv1, hgap, fun hc => Bool.noConfusion hc,
              fun _ => ⟨rfl, fun s hs => ?_⟩⟩⟩
          have := (run u₀ v).pos_mono hs le_rfl c₀; omega
      · refine ⟨(false, false, (run u₀ v).T, (run u₀ v).T), hj, hc0_lt,
          (htStar_spec u₀ v).1, le_rfl, le_rfl,
          fun _ => ⟨rfl, rfl, rfl, fun s hs => ?_⟩, fun hc => Bool.noConfusion hc⟩
        have := (run u₀ v).pos_mono hs le_rfl c₀; omega
    let SigB := Bool × Bool × Prof × Prof × Prof
    have hcard_sigB : Fintype.card SigB = 4 * (MS * (L + 1) ^ 2 * 36) ^ 3 := by
      simp [SigB, hcard_prof]; ring
    let sigB : (Fin n → Bool) → SigB := fun v =>
      if hv : ¬ P u₀ v then
        let d := Classical.choose (hB_data v hv)
        (d.1, d.2.1, mkProf u₀ v (tStar u₀ v), mkProf u₀ v d.2.2.1, mkProf u₀ v d.2.2.2)
      else
        (false, false, mkProf u₀ v 0, mkProf u₀ v 0, mkProf u₀ v 0)
    have hlt_card : Fintype.card SigB < SB.card := by
      have h1 : 2 * Fintype.card SigB < 2 ^ n := by
        have h2 : Fintype.card SigB ≤ 4 * (MS + 1) ^ 3 * 36 ^ 3 * 5 ^ 6 * (n + 1) ^ 12 := by
          rw [hcard_sigB]
          have hMS : MS ^ 3 ≤ (MS + 1) ^ 3 := Nat.pow_le_pow_left (Nat.le_succ _) 3
          have hLp : ((L + 1) ^ 2) ^ 3 ≤ 5 ^ 6 * (n + 1) ^ 12 := by
            rw [← Nat.pow_mul]
            calc (L + 1) ^ 6 ≤ (5 * (n + 1) ^ 2) ^ 6 := Nat.pow_le_pow_left hL1_le 6
              _ = 5 ^ 6 * (n + 1) ^ 12 := by ring
          calc 4 * (MS * (L + 1) ^ 2 * 36) ^ 3
              = 4 * MS ^ 3 * 36 ^ 3 * ((L + 1) ^ 2) ^ 3 := by ring
            _ ≤ 4 * (MS + 1) ^ 3 * 36 ^ 3 * (5 ^ 6 * (n + 1) ^ 12) := by
                have hA : 4 * MS ^ 3 * 36 ^ 3 ≤ 4 * (MS + 1) ^ 3 * 36 ^ 3 :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hMS)
                exact Nat.mul_le_mul hA hLp
            _ = 4 * (MS + 1) ^ 3 * 36 ^ 3 * 5 ^ 6 * (n + 1) ^ 12 := by ring
        dsimp only [C] at hbig
        rw [mul_assoc] at hbig
        omega
      rw [hcard_fn] at hu₀
      dsimp only [SB]
      omega
    rcases exists_ne_of_card_lt sigB hlt_card with ⟨v₁, hv₁, v₂, hv₂, hne, hsig⟩
    have hnP1 : ¬ P u₀ v₁ := (Finset.mem_filter.1 hv₁).2
    have hnP2 : ¬ P u₀ v₂ := (Finset.mem_filter.1 hv₂).2
    simp only [sigB, hnP1, hnP2, not_false_eq_true, ↓reduceDIte] at hsig
    have hsp1 := Classical.choose_spec (hB_data v₁ hnP1)
    have hsp2 := Classical.choose_spec (hB_data v₂ hnP2)
    generalize Classical.choose (hB_data v₁ hnP1) = d₁ at hsig hsp1
    generalize Classical.choose (hB_data v₂ hnP2) = d₂ at hsig hsp2
    rcases d₁ with ⟨rv1₁, rdol₁, tv1₁, tdol₁⟩
    rcases d₂ with ⟨rv1₂, rdol₂, tv1₂, tdol₂⟩
    dsimp only at hsig hsp1 hsp2
    have hrv1_eq : rv1₁ = rv1₂ := congrArg Prod.fst hsig
    have hrdol_eq : rdol₁ = rdol₂ := congrArg (fun x => x.2.1) hsig
    have hpS_eq : mkProf u₀ v₁ (tStar u₀ v₁) = mkProf u₀ v₂ (tStar u₀ v₂) :=
      congrArg (fun x => x.2.2.1) hsig
    have hpv1_eq : mkProf u₀ v₁ tv1₁ = mkProf u₀ v₂ tv1₂ :=
      congrArg (fun x => x.2.2.2.1) hsig
    have hpdol_eq : mkProf u₀ v₁ tdol₁ = mkProf u₀ v₂ tdol₂ :=
      congrArg (fun x => x.2.2.2.2) hsig
    rcases hsp1 with ⟨h1_c1, _, h1_tSv1, h1_v1dol, h1_dolT, h1_f, h1_t⟩
    rcases hsp2 with ⟨h2_c1, _, h2_tSv1, h2_v1dol, h2_dolT, h2_f, h2_t⟩
    let wStar := WrcGen u₀ v₁ u₀ v₂
    have hinit : NfPCFA.mkInnateCfg (S := S) wStar ((run u₀ v₁).st 0) ((run u₀ v₁).pos 0) =
        A.initConfig wStar := by
      rw [(run u₀ v₁).st_zero, show (run u₀ v₁).pos 0 = fun _ => 0 from funext (run u₀ v₁).pos_zero]
      exact NfPCFA.mkInnateCfg_init A _
    have hglue : ∀ {ta tb}, ta ≤ (run u₀ v₁).T → tb ≤ (run u₀ v₂).T →
        mkProf u₀ v₁ ta = mkProf u₀ v₂ tb →
        NfPCFA.mkInnateCfg (S := S) wStar ((run u₀ v₁).st ta) ((run u₀ v₁).pos ta) =
        NfPCFA.mkInnateCfg (S := S) wStar ((run u₀ v₂).st tb) ((run u₀ v₂).pos tb) := by
      intro ta tb hta htb heq
      rcases hmkProf_eq hta htb heq with ⟨hs, hp, _⟩
      rw [hs, hp]
    -- Segment 1: `[0, tStar u₀ v₁]` from `Wrc u₀ v₁` to `wStar` (both heads `< Pdol < Pv2`).
    have hseg1 := (run u₀ v₁).transfer_segment (w₂ := wStar)
      (by rw [hWrcGen_len, hWrcGen_len]) (Nat.zero_le _) (htStar_spec u₀ v₁).1
      (fun t _ ht i => (hWrc_eq_v2 u₀ v₁ u₀ v₁ v₂ _ (Or.inl (by
        have := (htStar_spec u₀ v₁).2.2.1 t ht i; dsimp only [Pdol, Pv2] at *; omega))).symm)
    have hreach_S2 : Relation.ReflTransGen (A.Step false) (A.initConfig wStar)
        (NfPCFA.mkInnateCfg wStar ((run u₀ v₂).st (tStar u₀ v₂))
          ((run u₀ v₂).pos (tStar u₀ v₂))) :=
      (hinit ▸ hseg1).trans (by
        rw [hglue (htStar_spec u₀ v₁).1 (htStar_spec u₀ v₂).1 hpS_eq])
    cases hrv1 : rv1₁ with
    | false =>
      have hrv2 : rv1₂ = false := hrv1_eq.symm.trans hrv1
      rcases h2_f hrv2 with ⟨_, _, _, h2_ltv1⟩
      have hseg2 := (run u₀ v₂).transfer_segment (w₂ := wStar)
        (by rw [hWrcGen_len, hWrcGen_len]) (htStar_spec u₀ v₂).1 le_rfl
        (fun t ht htT i => (hWrc_eq_v1 u₀ v₂ v₁ u₀ v₂ _ (by
          rcases hc_cases i with rfl | rfl
          · exact Or.inl (h2_ltv1 t (Nat.le_of_lt htT))
          · right
            have := (run u₀ v₂).pos_mono ht (Nat.le_of_lt htT) c₁
            omega)).symm)
      have haccStar := (run u₀ v₂).transfer_accepting (w₂ := wStar) (fun i =>
        (hWrc_eq_v1 u₀ v₂ v₁ u₀ v₂ _ (by
          rcases hc_cases i with rfl | rfl
          · exact Or.inl (h2_ltv1 (run u₀ v₂).T le_rfl)
          · right
            have := (run u₀ v₂).pos_mono (htStar_spec u₀ v₂).1 le_rfl c₁
            omega)).symm)
      exact hWrcGen_not_acc u₀ v₁ u₀ v₂ (Or.inr hne)
        ((NfPCFA.accepts_iff _ _ _).2 ⟨_, hreach_S2.trans hseg2, haccStar⟩)
    | true =>
      have hrv2 : rv1₂ = true := hrv1_eq.symm.trans hrv1
      rcases h1_t hrv1 with ⟨_, _, h1_gap, h1_dt, h1_df⟩
      rcases h2_t hrv2 with ⟨_, h2_ltv1, _, h2_dt, _⟩
      -- Segment 2: `[tStar u₀ v₂, tv1₂]` from `Wrc u₀ v₂` to `wStar` (`c₀ < Pv1`, `c₁ ≥ Pdol`).
      have hseg2 := (run u₀ v₂).transfer_segment (w₂ := wStar)
        (by rw [hWrcGen_len, hWrcGen_len]) h2_tSv1 (le_trans h2_v1dol h2_dolT)
        (fun t htS htv i => (hWrc_eq_v1 u₀ v₂ v₁ u₀ v₂ _ (by
          rcases hc_cases i with rfl | rfl
          · exact Or.inl (h2_ltv1 t htv)
          · right
            have := (run u₀ v₂).pos_mono htS (le_trans (Nat.le_of_lt htv)
              (le_trans h2_v1dol h2_dolT)) c₁
            omega)).symm)
      -- At `tv1₁`: `c₁` is either at `L` (`◁`) or stuck forever at `pos tv1₁ c₁ < L`!
      have hc1_after_tv1 : ∀ t, tv1₁ ≤ t → t ≤ (run u₀ v₁).T →
          headSym (wStar.drop ((run u₀ v₁).pos t c₁)) =
            headSym ((Wrc u₀ v₁).drop ((run u₀ v₁).pos t c₁)) := by
        intro t ht htT
        by_cases hL_eq : (run u₀ v₁).pos tv1₁ c₁ = L
        · have hge : L ≤ (run u₀ v₁).pos t c₁ :=
            hL_eq ▸ (run u₀ v₁).pos_mono ht htT c₁
          exact (hWrc_eq_v2 u₀ v₁ u₀ v₁ v₂ _ (Or.inr hge)).symm
        · have hple := (run u₀ v₁).pos_le tv1₁ (le_trans h1_v1dol h1_dolT) c₁
          rw [hWrcGen_len] at hple
          have hplt : (run u₀ v₁).pos tv1₁ c₁ < (Wrc u₀ v₁).length := by
            rw [hWrcGen_len]; omega
          have hst_c1 := ((run u₀ v₁).stuck_of_bounded hdet hc₁_ne (t_a := tStar u₀ v₁)
            (t_b := tv1₁) (m := 2 * n + 2) h1_tSv1 (le_trans h1_v1dol h1_dolT) hplt
            (by rw [h1_c1]; dsimp only [L, Pdol] at *; omega) (le_trans hM1_n h1_gap)).1
          rw [hst_c1 t ht htT]
          rcases hmkProf_eq (le_trans h1_v1dol h1_dolT) (le_trans h2_v1dol h2_dolT) hpv1_eq with
            ⟨_, hpos_v1, hsym_v1⟩
          have hdich : headSym (wStar.drop ((run u₀ v₁).pos tv1₁ c₁)) =
              headSym ((Wrc u₀ v₁).drop ((run u₀ v₁).pos tv1₁ c₁)) ∨
              headSym (wStar.drop ((run u₀ v₁).pos tv1₁ c₁)) =
              headSym ((Wrc u₀ v₂).drop ((run u₀ v₁).pos tv1₁ c₁)) := by
            by_cases hp : (run u₀ v₁).pos tv1₁ c₁ < Pv2
            · exact Or.inl (hWrc_eq_v2 u₀ v₁ u₀ v₁ v₂ _ (Or.inl hp)).symm
            · exact Or.inr (hWrc_eq_v1 u₀ v₂ v₁ u₀ v₂ _ (Or.inr (by
                dsimp only [Pdol, Pv2] at *; omega))).symm
          have hsym_c1 := hsym_v1 c₁
          rw [← hpos_v1] at hsym_c1
          exact (headSym_drop_eq_of_dichotomy hdich hsym_c1).1
      -- Segment 3: `[tv1₁, tdol₁]` from `Wrc u₀ v₁` to `wStar`.
      have hseg3 := (run u₀ v₁).transfer_segment (w₂ := wStar)
        (by rw [hWrcGen_len, hWrcGen_len]) h1_v1dol h1_dolT
        (fun t htv htd i => by
          rcases hc_cases i with rfl | rfl
          · refine (hWrc_eq_v2 u₀ v₁ u₀ v₁ v₂ _ (Or.inl ?_)).symm
            cases hrd : rdol₁ with
            | true => have := (h1_dt hrd).2 t htd; dsimp only [Pdol, Pv2] at *; omega
            | false =>
              have := (h1_df hrd).2 t (le_trans (Nat.le_of_lt htd) h1_dolT)
              dsimp only [Pdol, Pv2] at *; omega
          · exact hc1_after_tv1 t htv (le_trans (Nat.le_of_lt htd) h1_dolT))
      have hreach_dol1 : Relation.ReflTransGen (A.Step false) (A.initConfig wStar)
          (NfPCFA.mkInnateCfg wStar ((run u₀ v₁).st tdol₁) ((run u₀ v₁).pos tdol₁)) := by
        have hg := hglue (le_trans h1_v1dol h1_dolT) (le_trans h2_v1dol h2_dolT) hpv1_eq
        exact (hreach_S2.trans hseg2).trans (hg.symm ▸ hseg3)
      cases hrd : rdol₁ with
      | false =>
        have hteq : tdol₁ = (run u₀ v₁).T := (h1_df hrd).1
        have haccStar := (run u₀ v₁).transfer_accepting (w₂ := wStar) (fun i => by
          rcases hc_cases i with rfl | rfl
          · have := (h1_df hrd).2 (run u₀ v₁).T le_rfl
            exact (hWrc_eq_v2 u₀ v₁ u₀ v₁ v₂ _ (Or.inl (by
              dsimp only [Pdol, Pv2] at *; omega))).symm
          · exact hc1_after_tv1 (run u₀ v₁).T (le_trans h1_v1dol h1_dolT) le_rfl)
        exact hWrcGen_not_acc u₀ v₁ u₀ v₂ (Or.inr hne)
          ((NfPCFA.accepts_iff _ _ _).2 ⟨_, hteq ▸ hreach_dol1, haccStar⟩)
      | true =>
        have hrd2 : rdol₂ = true := hrdol_eq.symm.trans hrd
        have h2_pdol : (run u₀ v₂).pos tdol₂ c₀ = Pdol := (h2_dt hrd2).1
        -- Segment 4: `[tdol₂, T₂]` from `Wrc u₀ v₂` to `wStar` (both heads `≥ Pdol`).
        have hseg4 := (run u₀ v₂).transfer_segment (w₂ := wStar)
          (by rw [hWrcGen_len, hWrcGen_len]) h2_dolT le_rfl
          (fun t htd htT i => (hWrc_eq_v1 u₀ v₂ v₁ u₀ v₂ _ (Or.inr (by
            rcases hc_cases i with hi | hi
            · rw [hi]; have := (run u₀ v₂).pos_mono htd (Nat.le_of_lt htT) c₀; omega
            · rw [hi]
              have := (run u₀ v₂).pos_mono (le_trans (le_trans h2_tSv1 h2_v1dol) htd)
                (Nat.le_of_lt htT) c₁
              omega))).symm)
        have haccStar := (run u₀ v₂).transfer_accepting (w₂ := wStar) (fun i =>
          (hWrc_eq_v1 u₀ v₂ v₁ u₀ v₂ _ (Or.inr (by
            rcases hc_cases i with hi | hi
            · rw [hi]; have := (run u₀ v₂).pos_mono h2_dolT le_rfl c₀; omega
            · rw [hi]
              have := (run u₀ v₂).pos_mono (htStar_spec u₀ v₂).1 le_rfl c₁
              omega))).symm)
        have hg := hglue h1_dolT h2_dolT hpdol_eq
        exact hWrcGen_not_acc u₀ v₁ u₀ v₂ (Or.inr hne)
          ((NfPCFA.accepts_iff _ _ _).2 ⟨_, hreach_dol1.trans (hg ▸ hseg4), haccStar⟩)

/-- Classical `DCPCFA(2)` corollary: `L_rc ∉ ℒ(DCPCFA(2))`. -/
theorem lrc_not_mem_dcpcfa_two : langLrc ∉ dcpcfaLang 2 Sym5 :=
  fun h => lrc_not_mem_nfDCPCFA_two (dcpcfaLang_subset_nfDCPCFALang 2 Sym5 h)

end Papers.arxiv_2606_26684
