module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Grätz, "A Denotational Semantics for
   Synchronized Regular Expressions (extended version)", arXiv:2608.18007,
   https://arxiv.org/abs/2608.18007. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18007.Defs
public import Papers.arxiv_2608_18007.Pumping
import Papers.arxiv_2608_18007.Concretizations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Pumping Lemma Applications, Multiplicity Counterexample, and Full-SRegex Separation

This file formalizes:
- `pumping_literal_multiplicity_counterexample`: refutation of the literal quantitative
  multiplicity refinement at `main.tex:520-521` (`arXiv:2608.18007`) via
  `a^{*_1} (b c^{*_2} d c^{*_2})^{*_1}`;
- **Proposition `lem:pumproof1` (`main.tex:553-558`)**: `{a^{n^2} | n ∈ ℕ}` is not pure
  synchronized (`not_isPureSynchronized_squares`), yet IS full synchronized
  (`isFullSynchronized_squares`);
- **Proposition `lem:pumproof2` (`main.tex:560-565`)**: `{(a b^m)^n | n, m ∈ ℕ}` is not pure
  synchronized (`not_isPureSynchronized_ab_pow`), yet IS full synchronized
  (`isFullSynchronized_ab_pow`);
- `example_ab_pow_same_label_lang`: exact language `{(a b^n)^n | n ∈ ℕ}` of the printed expression
  `(a b^{*_1})_↑^{*_1}` (`main.tex:664`).
-/

namespace Papers.arxiv_2608_18007

public section

universe u v

/-! ### Counterexample to the Literal Multiplicity Refinement (`main.tex:520-521`) -/

section Counterexample

/-- The counterexample pure sregex `a^{*_1} (b c^{*_2} d c^{*_2})^{*_1}` over `Fin 4`
(`0 = a, 1 = b, 2 = c, 3 = d`). Every label occurs at most `2` times. -/
@[expose] def pumpingCounterexampleRegex : PureSRegex (Fin 4) ℕ :=
  .concat (.star 1 (.char 0))
    (.star 1
      (.concat (.char 1)
        (.concat (.star 2 (.char 2))
          (.concat (.char 3) (.star 2 (.char 2))))))

/-- Inner body `b c^{*_2} d c^{*_2}` of `pumpingCounterexampleRegex`. -/
private abbrev ceBody : PureSRegex (Fin 4) ℕ :=
  .concat (.char 1) (.concat (.star 2 (.char 2)) (.concat (.char 3) (.star 2 (.char 2))))

/-- A single block `b c^m d c^m` in `pumpingCounterexampleRegex.lang`. -/
private def ceBlock (m : ℕ) : List (Fin 4) :=
  [1] ++ List.replicate m 2 ++ [3] ++ List.replicate m 2

/-- Alternating-sign sum of `2`s (`c`s): `+1` between `1` (`b`) and `3` (`d`), `-1` after `3`. -/
private def altSum2 : Bool → List (Fin 4) → ℤ
  | _, [] => 0
  | b, x :: xs =>
    if x = 1 then altSum2 true xs
    else if x = 3 then altSum2 false xs
    else if x = 2 then (if b then 1 else -1) + altSum2 b xs
    else altSum2 b xs

/-- Ending flag of `altSum2` after processing a list. -/
private def altFlag : Bool → List (Fin 4) → Bool
  | b, [] => b
  | b, x :: xs =>
    if x = 1 then altFlag true xs
    else if x = 3 then altFlag false xs
    else altFlag b xs

private theorem altFlag_append (b : Bool) (u v : List (Fin 4)) :
    altFlag b (u ++ v) = altFlag (altFlag b u) v := by
  induction u generalizing b with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, altFlag]
    split_ifs <;> exact ih _

private theorem altSum2_append (b : Bool) (u v : List (Fin 4)) :
    altSum2 b (u ++ v) = altSum2 b u + altSum2 (altFlag b u) v := by
  induction u generalizing b with
  | nil => simp [altSum2, altFlag]
  | cons x xs ih =>
    simp only [List.cons_append, altSum2, altFlag]
    split_ifs
    · exact ih true
    · exact ih false
    · rw [ih b, Int.add_assoc]
    · rw [ih b, Int.add_assoc]
    · exact ih b

private theorem altFlag_replicate_two (b : Bool) (m : ℕ) :
    altFlag b (List.replicate m (2 : Fin 4)) = b := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, altFlag, ih]

private theorem altSum2_replicate_two (b : Bool) (m : ℕ) :
    altSum2 b (List.replicate m (2 : Fin 4)) = if b then (m : ℤ) else -(m : ℤ) := by
  induction m with
  | zero => simp [altSum2]
  | succ m ih =>
    simp only [List.replicate_succ, altSum2]
    cases b
    · simp [ih]
    · simp [ih]; omega

private theorem altFlag_replicate_zero (b : Bool) (m : ℕ) :
    altFlag b (List.replicate m (0 : Fin 4)) = b := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, altFlag, ih]

private theorem altSum2_replicate_zero (b : Bool) (m : ℕ) :
    altSum2 b (List.replicate m (0 : Fin 4)) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, altSum2, ih]

private theorem altSum2_ceBlock (b : Bool) (m : ℕ) :
    altSum2 b (ceBlock m) = 0 ∧ altFlag b (ceBlock m) = false := by
  unfold ceBlock
  constructor
  · simp [altSum2_append, altSum2, altSum2_replicate_two]
  · simp [altFlag_append, altFlag, altFlag_replicate_two]

private theorem evalPure_star_eq {I L α : Type*} (C : Concretization I L) (l : L)
    (r : PureSRegex α L) (x : I) :
    C.evalPure (.star l r) x = ((C.star l x).mapM (C.evalPure r)).map List.flatten := by
  change (do let ws ← (C.star l x).mapM (C.evalPure r); pure ws.flatten) = _
  cases (C.star l x).mapM (C.evalPure r) <;> rfl

private theorem mem_pumpingCounterexampleRegex_lang_iff (w : List (Fin 4)) :
    w ∈ pumpingCounterexampleRegex.lang ↔
      ∃ (ms : List ℕ),
        w = List.replicate ms.length 0 ++ (ms.map ceBlock).flatten := by
  rw [PureSRegex.mem_lang_iff]
  constructor
  · rintro ⟨I, C, hC⟩
    rw [pumpingCounterexampleRegex, Concretization.evalPure_concat_eq_some] at hC
    rcases hC with ⟨w₁, w₂, h₁, h₂, rfl⟩
    rw [evalPure_star_char] at h₁
    cases h₁
    have hbody : ∀ j : I, C.evalPure ceBody j = some (ceBlock (C.star 2 j).length) := by
      intro j
      rw [ceBody, Concretization.evalPure_concat_eq_some]
      refine ⟨[1], List.replicate (C.star 2 j).length 2 ++ [3] ++
        List.replicate (C.star 2 j).length 2, rfl, ?_, by simp [ceBlock, List.append_assoc]⟩
      rw [Concretization.evalPure_concat_eq_some]
      refine ⟨List.replicate (C.star 2 j).length 2, [3] ++ List.replicate (C.star 2 j).length 2,
        evalPure_star_char C 2 2 j, ?_, by simp [List.append_assoc]⟩
      rw [Concretization.evalPure_concat_eq_some]
      exact ⟨[3], List.replicate (C.star 2 j).length 2, rfl, evalPure_star_char C 2 2 j, rfl⟩
    have hmap : ∀ js : List I,
        js.mapM (C.evalPure ceBody) = some (js.map fun j => ceBlock (C.star 2 j).length) := by
      intro js
      induction js with
      | nil => rfl
      | cons j js ihjs =>
        rw [List.mapM_cons, hbody j, ihjs]
        rfl
    change C.evalPure (.star 1 ceBody) C.init = some w₂ at h₂
    rw [evalPure_star_eq, hmap] at h₂
    simp only [Option.map_some, Option.some.injEq] at h₂
    subst h₂
    refine ⟨(C.star 1 C.init).map (fun j => (C.star 2 j).length), ?_⟩
    simp [List.map_map, Function.comp_def]
  · rintro ⟨ms, rfl⟩
    let C : Concretization (Option (Fin ms.length)) ℕ :=
      { init := none
        alt := fun _ _ => .left
        star := fun l i =>
          if l = 1 then (List.finRange ms.length).map some
          else if l = 2 then
            match i with
            | none => []
            | some k => List.replicate (ms[k.val]'k.isLt) none
          else [] }
    refine ⟨Option (Fin ms.length), C, ?_⟩
    rw [pumpingCounterexampleRegex, Concretization.evalPure_concat_eq_some]
    refine ⟨List.replicate ms.length 0, (ms.map ceBlock).flatten, ?_, ?_, rfl⟩
    · simpa [C] using evalPure_star_char C 1 (0 : Fin 4) none
    · have hbody : ∀ k : Fin ms.length,
          C.evalPure ceBody (some k) = some (ceBlock (ms[k.val]'k.isLt)) := by
        intro k
        rw [ceBody, Concretization.evalPure_concat_eq_some]
        refine ⟨[1], List.replicate (ms[k.val]'k.isLt) 2 ++ [3] ++
          List.replicate (ms[k.val]'k.isLt) 2, rfl, ?_, by simp [ceBlock, List.append_assoc]⟩
        rw [Concretization.evalPure_concat_eq_some]
        refine ⟨List.replicate (ms[k.val]'k.isLt) 2, [3] ++ List.replicate (ms[k.val]'k.isLt) 2,
          by simpa [C] using evalPure_star_char C 2 (2 : Fin 4) (some k), ?_,
          by simp [List.append_assoc]⟩
        rw [Concretization.evalPure_concat_eq_some]
        exact ⟨[3], List.replicate (ms[k.val]'k.isLt) 2, rfl,
          by simpa [C] using evalPure_star_char C 2 (2 : Fin 4) (some k), rfl⟩
      change C.evalPure (.star 1 ceBody) C.init = some (ms.map ceBlock).flatten
      rw [evalPure_star_eq]
      have hst : C.star 1 C.init = (List.finRange ms.length).map some := by simp [C]
      rw [hst]
      have hgo : ∀ ks : List (Fin ms.length),
          (ks.map some).mapM (C.evalPure ceBody) =
            some (ks.map fun k => ceBlock (ms[k.val]'k.isLt)) := by
        intro ks
        induction ks with
        | nil => rfl
        | cons k ks ihks =>
          rw [List.map_cons, List.mapM_cons, hbody k, ihks]
          rfl
      rw [hgo (List.finRange ms.length)]
      simp only [Option.map_some, Option.some.injEq]
      congr 1
      refine List.ext_getElem (by simp) fun i hi₁ hi₂ => by simp

private theorem ce_counts_and_altSum {w : List (Fin 4)}
    (hw : w ∈ pumpingCounterexampleRegex.lang) :
    w.count 0 = w.count 1 ∧ w.count 1 = w.count 3 ∧ altSum2 false w = 0 := by
  rw [mem_pumpingCounterexampleRegex_lang_iff] at hw
  rcases hw with ⟨ms, rfl⟩
  have hblocks : ∀ (ls : List ℕ) (b : Bool),
      (ls.map ceBlock).flatten.count 0 = 0 ∧
      (ls.map ceBlock).flatten.count 1 = ls.length ∧
      (ls.map ceBlock).flatten.count 3 = ls.length ∧
      altSum2 b (ls.map ceBlock).flatten = 0 := by
    intro ls
    induction ls with
    | nil => intro _; simp [altSum2]
    | cons m ls ih =>
      intro b
      have h0 : (ceBlock m).count 0 = 0 := by
        simp [ceBlock, List.count_append, List.count_replicate]
      have h1 : (ceBlock m).count 1 = 1 := by
        simp [ceBlock, List.count_append, List.count_replicate]
      have h3 : (ceBlock m).count 3 = 1 := by
        simp [ceBlock, List.count_append, List.count_replicate]
      have ⟨hs, hf⟩ := altSum2_ceBlock b m
      have ⟨i0, i1, i3, isum⟩ := ih false
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [List.count_append, h0, i0]
      · simp [List.count_append, h1, i1]; omega
      · simp [List.count_append, h3, i3]; omega
      · simp [altSum2_append, hs, hf, isum]
  have ⟨b0, b1, b3, bsum⟩ := hblocks ms false
  refine ⟨?_, ?_, ?_⟩
  · simp [List.count_append, List.count_replicate, b0, b1]
  · simp [List.count_append, List.count_replicate, b1, b3]
  · rw [altSum2_append, altSum2_replicate_zero, altFlag_replicate_zero, bsum, zero_add]

/-- Every label occurs at most `2` times in `pumpingCounterexampleRegex`. -/
theorem pumpingCounterexampleRegex_maxLabelCount :
    pumpingCounterexampleRegex.maxLabelCount = 2 :=
  rfl

/-- **Counterexample to the literal multiplicity refinement (`main.tex:520-521`,
`arXiv:2608.18007`)**: `pumpingCounterexampleRegex = a^{*_1} (b c^{*_2} d c^{*_2})^{*_1}` has
`q = 2`, yet for EVERY `p : ℕ` (including `p = s.size`) there exists a word `w ∈ s.lang` with
`w.length > p` that admits NO decomposition `w = x₀ y₁ x₁ y₂ x₂` (`q = 2`) satisfying all three
conditions of Theorem `thm:pumping`. -/
theorem pumping_literal_multiplicity_counterexample :
    pumpingCounterexampleRegex.maxLabelCount = 2 ∧
    ∀ p : ℕ, ∃ w ∈ pumpingCounterexampleRegex.lang, p < w.length ∧
      ¬ ∃ (x₀ : List (Fin 4)) (y x : Fin 2 → List (Fin 4)),
          pumpWord x₀ y x 1 = w ∧
          1 ≤ (pumpFactors y).length ∧
          x₀.length + (pumpFactors y).length ≤ p ∧
          ∀ k : ℕ, pumpWord x₀ y x k ∈ pumpingCounterexampleRegex.lang := by
  refine ⟨pumpingCounterexampleRegex_maxLabelCount, fun p => ?_⟩
  let m := p + 1
  let w : List (Fin 4) := List.replicate m 0 ++ (List.replicate m (ceBlock m)).flatten
  have hw_mem : w ∈ pumpingCounterexampleRegex.lang := by
    rw [mem_pumpingCounterexampleRegex_lang_iff]
    refine ⟨List.replicate m m, ?_⟩
    simp [w, List.map_replicate]
  have hw_len : p < w.length := by
    simp only [w, List.length_append, List.length_replicate]
    omega
  refine ⟨w, hw_mem, hw_len, ?_⟩
  rintro ⟨x₀, y, x, hpw1, hpos, hle_p, hpk⟩
  have hu0 := ce_counts_and_altSum (hpk 0)
  have hu1 := ce_counts_and_altSum (hpk 1)
  have hu2 := ce_counts_and_altSum (hpk 2)
  have hc01 : (pumpFactors y).count 0 = (pumpFactors y).count 1 := by
    have h1 := pumpWord_count x₀ y x 1 0
    have h2 := pumpWord_count x₀ y x 1 1
    omega
  have hc13 : (pumpFactors y).count 1 = (pumpFactors y).count 3 := by
    have h1 := pumpWord_count x₀ y x 1 1
    have h2 := pumpWord_count x₀ y x 1 3
    omega
  have hy_all_eq : pumpFactors y = y 0 ++ y 1 := pumpFactors_two y
  have hpw_eq : ∀ k : ℕ, pumpWord x₀ y x k =
      x₀ ++ (List.replicate k (y 0)).flatten ++ x 0 ++
        (List.replicate k (y 1)).flatten ++ x 1 := pumpWord_two x₀ y x
  have hw_decomp : w = x₀ ++ y 0 ++ x 0 ++ y 1 ++ x 1 := by
    have := hpw1.symm
    rw [hpw_eq 1] at this
    simpa [List.append_assoc] using this
  have hxy0_len : (x₀ ++ y 0).length ≤ p := by
    rw [hy_all_eq, List.length_append] at hle_p
    rw [List.length_append]
    omega
  have hxy0_all0 : ∀ c ∈ x₀ ++ y 0, c = 0 := by
    intro c hc
    rw [List.mem_iff_getElem] at hc
    rcases hc with ⟨i, hi, rfl⟩
    have hi_w : i < w.length := by omega
    have hget : (x₀ ++ y 0)[i]'hi = w[i]'hi_w := by
      have heq : w = (x₀ ++ y 0) ++ (x 0 ++ y 1 ++ x 1) := by
        simp [hw_decomp, List.append_assoc]
      simp only [heq, List.getElem_append_left hi]
    rw [hget]
    have him : i < (List.replicate m (0 : Fin 4)).length := by simp [m]; omega
    simp only [w, List.getElem_append_left him, List.getElem_replicate]
  have hy0_all0 : ∀ c ∈ y 0, c = 0 := fun c hc => hxy0_all0 c (List.mem_append_right _ hc)
  have hy0_c1 : (y 0).count 1 = 0 :=
    List.count_eq_zero.mpr (fun h => absurd (hy0_all0 1 h) (by decide))
  have hy0_c3 : (y 0).count 3 = 0 :=
    List.count_eq_zero.mpr (fun h => absurd (hy0_all0 3 h) (by decide))
  by_cases hy1_1 : 1 ≤ (y 1).count 1
  · have hy1_3 : 1 ≤ (y 1).count 3 := by
      rw [hy_all_eq, List.count_append, List.count_append, hy0_c1, hy0_c3] at hc13
      omega
    have hmem1 : (1 : Fin 4) ∈ y 1 := List.count_pos_iff.mp (by omega)
    have hmem3 : (3 : Fin 4) ∈ y 1 := List.count_pos_iff.mp (by omega)
    rw [List.mem_iff_getElem] at hmem1 hmem3
    rcases hmem1 with ⟨i1, hi1, hget1⟩
    rcases hmem3 with ⟨i3, hi3, hget3⟩
    let pre := x₀ ++ y 0 ++ x 0
    have hpos_w : ∀ (i : ℕ) (hi : i < (y 1).length),
        pre.length + i < w.length ∧ w[pre.length + i]'(by
          rw [hw_decomp]; simp [pre, List.length_append]; omega) = (y 1)[i]'hi := by
      intro i hi
      refine ⟨by rw [hw_decomp]; simp [pre, List.length_append]; omega, ?_⟩
      have heq : w = pre ++ (y 1 ++ x 1) := by simp [hw_decomp, pre, List.append_assoc]
      have h1 : pre.length ≤ pre.length + i := Nat.le_add_right _ _
      conv_lhs => simp only [heq]
      rw [List.getElem_append_right h1]
      have hsub : pre.length + i - pre.length = i := Nat.add_sub_cancel_left _ _
      simp only [hsub]
      rw [List.getElem_append_left hi]
    have hw_mod : ∀ (j : ℕ) (hj : j < w.length),
        (w[j]'hj = 1 → m ≤ j ∧ (j - m) % (2 * m + 2) = 0) ∧
        (w[j]'hj = 3 → m ≤ j ∧ (j - m) % (2 * m + 2) = m + 1) := by
      intro j hj
      have hblock_len : (ceBlock m).length = 2 * m + 2 := by
        simp [ceBlock, List.length_append, List.length_replicate]; omega
      have hrep_get : ∀ (r t : ℕ) (ht : t < (List.replicate r (ceBlock m)).flatten.length),
          ((List.replicate r (ceBlock m)).flatten[t]'ht = 1 → t % (2 * m + 2) = 0) ∧
          ((List.replicate r (ceBlock m)).flatten[t]'ht = 3 → t % (2 * m + 2) = m + 1) := by
        intro r
        induction r with
        | zero => intro t ht; simp at ht
        | succ r ihr =>
          intro t ht
          simp only [List.replicate_succ, List.flatten_cons] at ht ⊢
          by_cases hlt : t < (ceBlock m).length
          · rw [List.getElem_append_left hlt]
            have ht_mod : t % (2 * m + 2) = t := Nat.mod_eq_of_lt (by omega)
            rw [ht_mod]
            have hce_get : ∀ (k : ℕ) (hk : k < (ceBlock m).length),
                (ceBlock m)[k]'hk =
                  if k = 0 then 1
                  else if k ≤ m then 2
                  else if k = m + 1 then 3
                  else 2 := by
              intro k hk
              cases k with
              | zero => rfl
              | succ k' =>
                have hce_eq : ceBlock m = 1 :: (List.replicate m 2 ++ 3 :: List.replicate m 2) := by
                  simp [ceBlock, List.append_assoc]
                have hk' :
                    k' < (List.replicate m (2 : Fin 4) ++ 3 :: List.replicate m 2).length := by
                  simp [ceBlock] at hk ⊢; omega
                simp only [hce_eq, List.getElem_cons_succ]
                by_cases h1 : k' < m
                · rw [List.getElem_append_left (by simp [h1]), List.getElem_replicate]
                  have hle : k' + 1 ≤ m := by omega
                  simp [hle]
                · rw [List.getElem_append_right (by simp; omega)]
                  have hnotle : ¬ (k' + 1 ≤ m) := by omega
                  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hnotle]
                  by_cases h2 : k' = m
                  · subst h2
                    simp
                  · have hsub_pos : 1 ≤ k' - m := by omega
                    have hne : k' + 1 ≠ m + 1 := by omega
                    have hkm : ∀ (n : ℕ) (hn : 1 ≤ n)
                        (hlt : n < (3 :: List.replicate m (2 : Fin 4)).length),
                        (3 :: List.replicate m (2 : Fin 4))[n]'hlt =
                          (List.replicate m (2 : Fin 4))[n - 1]'(by simp at hlt ⊢; omega) := by
                      intro n hn hlt
                      cases n with
                      | zero => omega
                      | succ d => rfl
                    simp only [hne, ↓reduceIte, List.length_replicate]
                    rw [hkm (k' - m) hsub_pos _, List.getElem_replicate]
            rw [hce_get t hlt]
            constructor <;> intro hval <;> split_ifs at hval <;> omega
          · rw [List.getElem_append_right (by omega)]
            have hge : 2 * m + 2 ≤ t := by omega
            have hmod_sub : (t - (ceBlock m).length) % (2 * m + 2) = t % (2 * m + 2) := by
              rw [hblock_len]
              have hdiv := Nat.add_mod_right (t - (2 * m + 2)) (2 * m + 2)
              rw [Nat.sub_add_cancel hge] at hdiv
              exact hdiv.symm
            have hrec := ihr (t - (ceBlock m).length) (by
              simp only [List.length_append] at ht; omega)
            exact ⟨fun h => hmod_sub.symm.trans (hrec.1 h),
              fun h => hmod_sub.symm.trans (hrec.2 h)⟩
      by_cases hjm : j < m
      · have h0 : w[j]'hj = 0 := by
          have him : j < (List.replicate m (0 : Fin 4)).length := by simp [hjm]
          simp only [w, List.getElem_append_left him, List.getElem_replicate]
        exact ⟨fun h => absurd (h0.symm.trans h) (by decide),
          fun h => absurd (h0.symm.trans h) (by decide)⟩
      · have hge : (List.replicate m (0 : Fin 4)).length ≤ j := by simp; omega
        have heq_j : w[j]'hj = (List.replicate m (ceBlock m)).flatten[j - m]'(by
            simp only [w, List.length_append, List.length_replicate] at hj; omega) := by
          simp only [w]
          rw [List.getElem_append_right hge]
          simp
        rw [heq_j]
        have hrr := hrep_get m (j - m) (by
          simp only [w, List.length_append, List.length_replicate] at hj; omega)
        exact ⟨fun h => ⟨by omega, hrr.1 h⟩, fun h => ⟨by omega, hrr.2 h⟩⟩
    have hp1 := hpos_w i1 hi1
    have hp3 := hpos_w i3 hi3
    have hm1 := (hw_mod _ hp1.1).1 (hp1.2.trans hget1)
    have hm3 := (hw_mod _ hp3.1).2 (hp3.2.trans hget3)
    have hy1_le : (y 1).length ≤ p := by
      rw [hy_all_eq, List.length_append] at hle_p; omega
    have hdiff : (pre.length + i1 - m) + (m + 1) ≤ (pre.length + i3 - m) ∨
        (pre.length + i3 - m) + (m + 1) ≤ (pre.length + i1 - m) := by
      set a := pre.length + i1 - m
      set b := pre.length + i3 - m
      have ha : a = (2 * m + 2) * (a / (2 * m + 2)) := by
        have := Nat.div_add_mod a (2 * m + 2); omega
      have hb : b = (2 * m + 2) * (b / (2 * m + 2)) + (m + 1) := by
        have := Nat.div_add_mod b (2 * m + 2); omega
      by_cases hq : a / (2 * m + 2) ≤ b / (2 * m + 2)
      · left
        have := Nat.mul_le_mul_left (2 * m + 2) hq
        omega
      · right
        have hq' : b / (2 * m + 2) + 1 ≤ a / (2 * m + 2) := by omega
        have hmul := Nat.mul_le_mul_left (2 * m + 2) hq'
        rw [Nat.mul_add, Nat.mul_one] at hmul
        omega
    omega
  · have hy1_c1 : (y 1).count 1 = 0 := by omega
    have hy1_c3 : (y 1).count 3 = 0 := by
      rw [hy_all_eq, List.count_append, List.count_append, hy0_c1, hy0_c3] at hc13
      omega
    have hy0_c0 : (y 0).count 0 = 0 := by
      rw [hy_all_eq, List.count_append, List.count_append, hy0_c1, hy1_c1] at hc01
      omega
    have hy1_c0 : (y 1).count 0 = 0 := by
      rw [hy_all_eq, List.count_append, List.count_append, hy0_c1, hy1_c1] at hc01
      omega
    have hy0_nil : y 0 = [] := by
      cases h0 : y 0 with
      | nil => rfl
      | cons c cs =>
        have hc0 : c = 0 := hy0_all0 c (by rw [h0]; exact List.mem_cons_self ..)
        subst hc0
        rw [h0, List.count_cons_self] at hy0_c0
        omega
    have hy1_all2 : ∀ c ∈ y 1, c = 2 := by
      intro c hc
      fin_cases c
      · change (0 : Fin 4) ∈ y 1 at hc; exact absurd (List.count_pos_iff.mpr hc) (by omega)
      · change (1 : Fin 4) ∈ y 1 at hc; exact absurd (List.count_pos_iff.mpr hc) (by omega)
      · rfl
      · change (3 : Fin 4) ∈ y 1 at hc; exact absurd (List.count_pos_iff.mpr hc) (by omega)
    have hy1_rep : y 1 = List.replicate (y 1).length 2 :=
      List.eq_replicate_iff.mpr ⟨rfl, hy1_all2⟩
    have ht_pos : 1 ≤ (y 1).length := by
      rw [hy_all_eq, hy0_nil, List.nil_append] at hpos
      exact hpos
    have hu1_alt : altSum2 false (x₀ ++ x 0 ++ y 1 ++ x 1) = 0 := by
      have h1 := hu1.2.2
      rw [hpw_eq 1, hy0_nil] at h1
      simpa [List.append_assoc] using h1
    have hu2_alt : altSum2 false (x₀ ++ x 0 ++ y 1 ++ y 1 ++ x 1) = 0 := by
      have h2 := hu2.2.2
      rw [hpw_eq 2, hy0_nil] at h2
      simpa [List.append_assoc] using h2
    let pre := x₀ ++ x 0
    have hsum1 : altSum2 false (pre ++ y 1 ++ x 1) =
        altSum2 false pre +
          (if altFlag false pre then ((y 1).length : ℤ) else -((y 1).length : ℤ)) +
          altSum2 (altFlag false pre) (x 1) := by
      conv_lhs => rw [hy1_rep]
      simp only [altSum2_append, altFlag_append, altSum2_replicate_two, altFlag_replicate_two]
    have hsum2 : altSum2 false (pre ++ y 1 ++ y 1 ++ x 1) =
        altSum2 false pre +
          (if altFlag false pre then ((y 1).length : ℤ) else -((y 1).length : ℤ)) +
          (if altFlag false pre then ((y 1).length : ℤ) else -((y 1).length : ℤ)) +
          altSum2 (altFlag false pre) (x 1) := by
      conv_lhs => rw [hy1_rep]
      simp only [altSum2_append, altFlag_append, altSum2_replicate_two, altFlag_replicate_two]
    have heq0 : (if altFlag false pre then ((y 1).length : ℤ) else -((y 1).length : ℤ)) = 0 := by
      have h1' : altSum2 false (pre ++ y 1 ++ x 1) = 0 := hu1_alt
      have h2' : altSum2 false (pre ++ y 1 ++ y 1 ++ x 1) = 0 := hu2_alt
      omega
    cases hfl : altFlag false pre
    · simp only [hfl, Bool.false_eq_true, ↓reduceIte] at heq0; omega
    · simp only [hfl, ↓reduceIte] at heq0; omega

end Counterexample

/-! ### Non-Pure Languages and Full-SRegex Separation (`lem:pumproof1`, `lem:pumproof2`, Sec 4) -/

section NonPureLanguages

variable {α : Type u}

/-- **Proposition `lem:pumproof1` (`main.tex:553-558`)**: for any symbol `a : α` and any label type
`L`, the square-length language `{a^{n^2} | n ∈ ℕ}` is not pure synchronized. -/
theorem not_isPureSynchronized_squares {L : Type v} (a : α) :
    ¬ IsPureSynchronized L
        ({ w : List α | ∃ n : ℕ, w = List.replicate (n * n) a } : Language α) := by
  intro hL
  obtain ⟨p, q, hpump⟩ := pumping_lemma_pure hL
  let w : List α := List.replicate ((p + 1) * (p + 1)) a
  have hw_mem : w ∈ ({ w : List α | ∃ n : ℕ, w = List.replicate (n * n) a } : Language α) :=
    ⟨p + 1, rfl⟩
  have hw_len : p < w.length := by
    simp only [w, List.length_replicate]
    nlinarith
  obtain ⟨x₀, y, x, hpw1, hpos, hle_p, hpk⟩ := hpump w hw_mem hw_len
  rcases hpk 0 with ⟨n, hn⟩
  have hlen1 := pumpWord_length x₀ y x 1
  rw [hpw1, one_mul] at hlen1
  have hw_eq : w.length = (p + 1) * (p + 1) := List.length_replicate
  have h0_eq : (pumpWord x₀ y x 0).length = n * n := by rw [hn, List.length_replicate]
  have hy_le : (pumpFactors y).length ≤ p := by omega
  have hlt : n * n < (p + 1) * (p + 1) := by omega
  have hgt : p * p < n * n := by nlinarith
  have hn_gt : p < n := by nlinarith
  have hn_lt : n < p + 1 := by nlinarith
  omega

/-- **Proposition `lem:pumproof2` (`main.tex:560-565`)**: for any distinct symbols `a ≠ b : α` and
any label type `L`, the language `{(a b^m)^n | n, m ∈ ℕ}` is not pure synchronized. -/
theorem not_isPureSynchronized_ab_pow {L : Type v} {a b : α} (hab : a ≠ b) :
    ¬ IsPureSynchronized L
      ({ w : List α | ∃ n m : ℕ, w = (List.replicate n (a :: List.replicate m b)).flatten } :
        Language α) := by
  classical
  intro hL
  obtain ⟨p, q, hpump⟩ := pumping_lemma_pure hL
  let w : List α := (List.replicate (p + 1) (a :: List.replicate (p + 1) b)).flatten
  have hcount_ab : ∀ (n m : ℕ),
      ((List.replicate n (a :: List.replicate m b)).flatten).count a = n ∧
      ((List.replicate n (a :: List.replicate m b)).flatten).count b = n * m := by
    intro n m
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [List.replicate_succ, List.flatten_cons, List.count_cons, List.count_append,
        List.count_replicate, beq_self_eq_true, ↓reduceIte, beq_iff_eq, hab, hab.symm,
        ih.1, ih.2, Nat.succ_mul]
      omega
  have hw_mem : w ∈ ({ w : List α | ∃ n m : ℕ,
      w = (List.replicate n (a :: List.replicate m b)).flatten } : Language α) :=
    ⟨p + 1, p + 1, rfl⟩
  have hw_len : p < w.length := by
    have hlen : w.length = (p + 1) * (p + 2) := by
      simp [w, List.length_replicate]
    nlinarith
  obtain ⟨x₀, y, x, hpw1, hpos, hle_p, hpk⟩ := hpump w hw_mem hw_len
  have hdiv : ∀ k : ℕ, (pumpWord x₀ y x k).count a ∣ (pumpWord x₀ y x k).count b := by
    intro k
    rcases hpk k with ⟨nk, mk, hk⟩
    rw [hk, (hcount_ab nk mk).1, (hcount_ab nk mk).2]
    exact dvd_mul_right nk mk
  have hwa : (pumpWord x₀ y x 1).count a = p + 1 := by
    rw [hpw1]; exact (hcount_ab (p + 1) (p + 1)).1
  have hwb : (pumpWord x₀ y x 1).count b = (p + 1) * (p + 1) := by
    rw [hpw1]; exact (hcount_ab (p + 1) (p + 1)).2
  have hy_all_ab : ∀ c ∈ pumpFactors y, c = a ∨ c = b := by
    intro c hc
    have hmem_w : c ∈ w := by
      rw [← hpw1]
      have hc_pos : 0 < (pumpFactors y).count c := List.count_pos_iff.mpr hc
      have hcnt := pumpWord_count x₀ y x 1 c
      exact List.count_pos_iff.mp (by omega)
    simp only [w, List.mem_flatten, List.mem_replicate] at hmem_w
    rcases hmem_w with ⟨u, ⟨_, rfl⟩, hcu⟩
    rcases List.mem_cons.mp hcu with rfl | hcb
    · exact Or.inl rfl
    · exact Or.inr (List.eq_of_mem_replicate hcb)
  have hy_sum : (pumpFactors y).count a + (pumpFactors y).count b = (pumpFactors y).length := by
    have hgo : ∀ l : List α, (∀ c ∈ l, c = a ∨ c = b) → l.count a + l.count b = l.length := by
      intro l hl
      induction l with
      | nil => rfl
      | cons c cs ihcs =>
        have hih := ihcs (fun z hz => hl z (List.mem_cons_of_mem _ hz))
        rcases hl c (List.mem_cons_self ..) with rfl | rfl
        · simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, beq_iff_eq, hab,
            List.length_cons]
          omega
        · simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, beq_iff_eq, hab.symm,
            List.length_cons]
          omega
    exact hgo _ hy_all_ab
  set A₀ := (pumpWord x₀ y x 0).count a
  set dA := (pumpFactors y).count a
  set B₀ := (pumpWord x₀ y x 0).count b
  set dB := (pumpFactors y).count b
  have hA1 : A₀ + dA = p + 1 := by
    have := pumpWord_count x₀ y x 1 a; omega
  have hB1 : B₀ + dB = (p + 1) * (p + 1) := by
    have := pumpWord_count x₀ y x 1 b; omega
  by_cases hdA : dA = 0
  · have hdB_pos : 1 ≤ dB := by omega
    have hdB_le : dB ≤ p := by omega
    have hdvd2 := hdiv 2
    rw [pumpWord_count x₀ y x 2 a, pumpWord_count x₀ y x 2 b] at hdvd2
    have hA2 : A₀ + 2 * dA = p + 1 := by omega
    have hB2 : B₀ + 2 * dB = (p + 1) * (p + 1) + dB := by omega
    rw [hA2, hB2] at hdvd2
    have hdvd_dB : (p + 1) ∣ dB := (Nat.dvd_add_right (dvd_mul_right (p + 1) (p + 1))).mp hdvd2
    have hle := Nat.le_of_dvd (by omega) hdvd_dB
    omega
  · have hdA_pos : 1 ≤ dA := by omega
    have hdB_lt : dB < p + 1 := by omega
    have hcross : ∀ k : ℕ,
        ((A₀ + k * dA : ℕ) : ℤ) ∣ ((dA : ℤ) * (B₀ : ℤ) - (A₀ : ℤ) * (dB : ℤ)) := by
      intro k
      have hk := hdiv k
      rw [pumpWord_count x₀ y x k a, pumpWord_count x₀ y x k b] at hk
      rcases hk with ⟨m, hm⟩
      refine ⟨(dA : ℤ) * (m : ℤ) - (dB : ℤ), ?_⟩
      have hmZ : (B₀ : ℤ) + (k : ℤ) * (dB : ℤ) = ((A₀ : ℤ) + (k : ℤ) * (dA : ℤ)) * (m : ℤ) := by
        exact_mod_cast hm
      push_cast
      nlinarith
    have hdet0 : (dA : ℤ) * (B₀ : ℤ) - (A₀ : ℤ) * (dB : ℤ) = 0 := by
      by_contra hne
      let M : ℕ := ((dA : ℤ) * (B₀ : ℤ) - (A₀ : ℤ) * (dB : ℤ)).natAbs
      have hM_pos : 0 < M := Int.natAbs_pos.mpr hne
      have hdvdM : (A₀ + (M + 1) * dA) ∣ M := by
        have h1 := hcross (M + 1)
        exact Int.ofNat_dvd.mp (Int.dvd_natAbs.mpr h1)
      have hleM := Nat.le_of_dvd hM_pos hdvdM
      have hgtM : M < A₀ + (M + 1) * dA := by nlinarith
      omega
    have hmul_eq : dA * (p + 1) * (p + 1) = (p + 1) * dB := by
      have hZ : (dA : ℤ) * ((p + 1 : ℕ) : ℤ) * ((p + 1 : ℕ) : ℤ) =
          ((p + 1 : ℕ) : ℤ) * (dB : ℤ) := by
        have hA1Z : (A₀ : ℤ) + (dA : ℤ) = ((p + 1 : ℕ) : ℤ) := by exact_mod_cast hA1
        have hB1Z : (B₀ : ℤ) + (dB : ℤ) = ((p + 1 : ℕ) : ℤ) * ((p + 1 : ℕ) : ℤ) := by
          exact_mod_cast hB1
        nlinarith
      exact_mod_cast hZ
    have hcancel : dA * (p + 1) = dB := by nlinarith
    nlinarith

private theorem evalFull_star_eq {J : Type*} (C : Concretization J ℕ) (hfull : C.IsFull)
    (l : ℕ) (r : FullSRegex α ℕ) (i : J) :
    C.evalFull hfull (.star l r) i = ((C.star l i).mapM (C.evalFull hfull r)).map List.flatten := by
  cases h : C.evalFull hfull (.star l r) i with
  | some w =>
    obtain ⟨ws, hws, rfl⟩ := (Concretization.evalFull_star_eq_some C hfull l r i w).mp h
    simp [hws]
  | none =>
    cases hmap : (C.star l i).mapM (C.evalFull hfull r) with
    | none => rfl
    | some ws =>
      have := (Concretization.evalFull_star_eq_some C hfull l r i ws.flatten).mpr ⟨ws, hmap, rfl⟩
      rw [h] at this
      cases this

private theorem evalFull_concat_char_eq {J : Type*} (C : Concretization J ℕ) (hfull : C.IsFull)
    (a : α) (r : FullSRegex α ℕ) (i : J) :
    C.evalFull hfull (.concat (.char a) r) i = (C.evalFull hfull r i).map (a :: ·) := by
  cases h : C.evalFull hfull r i with
  | some w =>
    exact (Concretization.evalFull_concat_eq_some C hfull (.char a) r i (a :: w)).mpr
      ⟨[a], w, Concretization.evalFull_char C hfull a i, h, rfl⟩
  | none =>
    cases h2 : C.evalFull hfull (.concat (.char a) r) i with
    | none => rfl
    | some w =>
      obtain ⟨_, _, _, hr, _⟩ :=
        (Concretization.evalFull_concat_eq_some C hfull (.char a) r i w).mp h2
      rw [h] at hr
      cases hr

private theorem evalFull_star_char {J : Type*} (C : Concretization J ℕ) (hfull : C.IsFull)
    (l : ℕ) (c : α) (i : J) :
    C.evalFull hfull (.star l (.char c)) i = some (List.replicate (C.star l i).length c) := by
  rw [evalFull_star_eq]
  have hgo : ∀ js : List J,
      js.mapM (C.evalFull hfull (.char c)) = some (List.replicate js.length [c]) := by
    intro js
    induction js with
    | nil => rfl
    | cons z zs ihzs =>
      rw [List.mapM_cons, Concretization.evalFull_char, ihzs]
      rfl
  rw [hgo]
  simp [List.flatten_replicate_singleton]

private theorem mapM_const_eq_some {β γ : Type*} (f : β → Option γ) (v : γ) (js : List β)
    (h : ∀ j ∈ js, f j = some v) :
    js.mapM f = some (List.replicate js.length v) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [List.mapM_cons, h j (List.mem_cons_self ..),
      ih (fun z hz => h z (List.mem_cons_of_mem _ hz))]
    rfl

/-- **Section 4 (`main.tex:567`)**: `{a^{n^2} | n ∈ ℕ}` IS full synchronized, generated by
`((a^{*_1})_↑)^{*_1}`. -/
theorem isFullSynchronized_squares (a : α) :
    (FullSRegex.star 1 (.up (.star 1 (.char a)))).lang =
      ({ w : List α | ∃ n : ℕ, w = List.replicate (n * n) a } : Language α) ∧
    IsFullSynchronized ℕ ({ w : List α | ∃ n : ℕ, w = List.replicate (n * n) a } : Language α) := by
  have hrep : ∀ k n : ℕ, (List.replicate k (List.replicate n a)).flatten =
      List.replicate (k * n) a := by
    intro k n
    induction k with
    | zero => simp
    | succ k ihk =>
      rw [List.replicate_succ, List.flatten_cons, ihk, ← List.replicate_add]
      congr 1
      rw [Nat.succ_mul, Nat.add_comm]
  have hlang : (FullSRegex.star 1 (.up (.star 1 (.char a)))).lang =
      ({ w : List α | ∃ n : ℕ, w = List.replicate (n * n) a } : Language α) := by
    ext w
    rw [FullSRegex.mem_lang_iff]
    constructor
    · rintro ⟨I, C, hfull, hinj, hC⟩
      rw [evalFull_star_eq] at hC
      have hchild : ∀ j ∈ C.star 1 C.init,
          C.evalFull hfull (.up (.star 1 (.char a))) j =
            some (List.replicate (C.star 1 C.init).length a) := by
        intro j hj
        rw [Concretization.evalFull_up,
          C.parent_eq_of_edge hfull hinj
            (by rw [Concretization.edge_iff]; exact ⟨1, hj⟩),
          evalFull_star_char]
      rw [mapM_const_eq_some _ _ _ hchild] at hC
      simp only [Option.map_some, Option.some.injEq] at hC
      exact ⟨(C.star 1 C.init).length, hC.symm.trans (hrep _ _)⟩
    · rintro ⟨n, rfl⟩
      let Cbase : Concretization Unit ℕ := ⟨(), fun _ _ => .left, fun _ _ => List.replicate n ()⟩
      let C := Cbase.toFullInjective 0
      refine ⟨FullWorld Cbase, C, Cbase.isFull_toFullInjective 0,
        Cbase.isInjective_toFullInjective 0, ?_⟩
      rw [evalFull_star_eq]
      have hlen : (C.star 1 C.init).length = n := by
        simp [C, Cbase]
      have hchild : ∀ j ∈ C.star 1 C.init,
          C.evalFull (Cbase.isFull_toFullInjective 0) (.up (.star 1 (.char a))) j =
            some (List.replicate n a) := by
        intro j hj
        rw [Concretization.evalFull_up,
          C.parent_eq_of_edge (Cbase.isFull_toFullInjective 0)
            (Cbase.isInjective_toFullInjective 0)
            (by rw [Concretization.edge_iff]; exact ⟨1, hj⟩),
          evalFull_star_char, hlen]
      rw [mapM_const_eq_some _ _ _ hchild, hlen]
      simp [hrep]
  refine ⟨hlang, (isFullSynchronized_iff ℕ _).mpr
    ⟨FullSRegex.star 1 (.up (.star 1 (.char a))), hlang⟩⟩

/-- **Section 4 (`main.tex:567, 664`)**: `{(a b^m)^n | n, m ∈ ℕ}` IS full synchronized, generated
by `(a (b^{*_1})_↑)^{*_3}` (and equivalently by `(a b^{*_1})_↑^{*_2}`). -/
theorem isFullSynchronized_ab_pow (a b : α) :
    (FullSRegex.star 3 (.concat (.char a) (.up (.star 1 (.char b))))).lang =
      ({ w : List α | ∃ n m : ℕ, w = (List.replicate n (a :: List.replicate m b)).flatten } :
        Language α) ∧
    (FullSRegex.star 2 (.up (.concat (.char a) (.star 1 (.char b))))).lang =
      ({ w : List α | ∃ n m : ℕ, w = (List.replicate n (a :: List.replicate m b)).flatten } :
        Language α) ∧
    IsFullSynchronized ℕ
      ({ w : List α | ∃ n m : ℕ, w = (List.replicate n (a :: List.replicate m b)).flatten } :
        Language α) := by
  have hlang1 : (FullSRegex.star 3 (.concat (.char a) (.up (.star 1 (.char b))))).lang =
      ({ w : List α | ∃ n m : ℕ, w = (List.replicate n (a :: List.replicate m b)).flatten } :
        Language α) := by
    ext w
    rw [FullSRegex.mem_lang_iff]
    constructor
    · rintro ⟨I, C, hfull, hinj, hC⟩
      rw [evalFull_star_eq] at hC
      have hchild : ∀ j ∈ C.star 3 C.init,
          C.evalFull hfull (.concat (.char a) (.up (.star 1 (.char b)))) j =
            some (a :: List.replicate (C.star 1 C.init).length b) := by
        intro j hj
        rw [evalFull_concat_char_eq, Concretization.evalFull_up,
          C.parent_eq_of_edge hfull hinj
            (by rw [Concretization.edge_iff]; exact ⟨3, hj⟩),
          evalFull_star_char]
        rfl
      rw [mapM_const_eq_some _ _ _ hchild] at hC
      simp only [Option.map_some, Option.some.injEq] at hC
      exact ⟨(C.star 3 C.init).length, (C.star 1 C.init).length, hC.symm⟩
    · rintro ⟨n, m, rfl⟩
      let Cbase : Concretization Unit ℕ :=
        ⟨(), fun _ _ => .left,
          fun l _ => if l = 3 then List.replicate n () else List.replicate m ()⟩
      let C := Cbase.toFullInjective 0
      refine ⟨FullWorld Cbase, C, Cbase.isFull_toFullInjective 0,
        Cbase.isInjective_toFullInjective 0, ?_⟩
      rw [evalFull_star_eq]
      have hlen3 : (C.star 3 C.init).length = n := by
        simp [C, Cbase]
      have hlen1 : (C.star 1 C.init).length = m := by
        simp [C, Cbase]
      have hchild : ∀ j ∈ C.star 3 C.init,
          C.evalFull (Cbase.isFull_toFullInjective 0)
            (.concat (.char a) (.up (.star 1 (.char b)))) j =
            some (a :: List.replicate m b) := by
        intro j hj
        rw [evalFull_concat_char_eq, Concretization.evalFull_up,
          C.parent_eq_of_edge (Cbase.isFull_toFullInjective 0)
            (Cbase.isInjective_toFullInjective 0)
            (by rw [Concretization.edge_iff]; exact ⟨3, hj⟩),
          evalFull_star_char, hlen1]
        rfl
      rw [mapM_const_eq_some _ _ _ hchild, hlen3]
      rfl
  have hlang2 : (FullSRegex.star 2 (.up (.concat (.char a) (.star 1 (.char b))))).lang =
      ({ w : List α | ∃ n m : ℕ, w = (List.replicate n (a :: List.replicate m b)).flatten } :
        Language α) := by
    ext w
    rw [FullSRegex.mem_lang_iff]
    constructor
    · rintro ⟨I, C, hfull, hinj, hC⟩
      rw [evalFull_star_eq] at hC
      have hchild : ∀ j ∈ C.star 2 C.init,
          C.evalFull hfull (.up (.concat (.char a) (.star 1 (.char b)))) j =
            some (a :: List.replicate (C.star 1 C.init).length b) := by
        intro j hj
        rw [Concretization.evalFull_up,
          C.parent_eq_of_edge hfull hinj
            (by rw [Concretization.edge_iff]; exact ⟨2, hj⟩),
          evalFull_concat_char_eq, evalFull_star_char]
        rfl
      rw [mapM_const_eq_some _ _ _ hchild] at hC
      simp only [Option.map_some, Option.some.injEq] at hC
      exact ⟨(C.star 2 C.init).length, (C.star 1 C.init).length, hC.symm⟩
    · rintro ⟨n, m, rfl⟩
      let Cbase : Concretization Unit ℕ :=
        ⟨(), fun _ _ => .left,
          fun l _ => if l = 2 then List.replicate n () else List.replicate m ()⟩
      let C := Cbase.toFullInjective 0
      refine ⟨FullWorld Cbase, C, Cbase.isFull_toFullInjective 0,
        Cbase.isInjective_toFullInjective 0, ?_⟩
      rw [evalFull_star_eq]
      have hlen2 : (C.star 2 C.init).length = n := by
        simp [C, Cbase]
      have hlen1 : (C.star 1 C.init).length = m := by
        simp [C, Cbase]
      have hchild : ∀ j ∈ C.star 2 C.init,
          C.evalFull (Cbase.isFull_toFullInjective 0)
            (.up (.concat (.char a) (.star 1 (.char b)))) j =
            some (a :: List.replicate m b) := by
        intro j hj
        rw [Concretization.evalFull_up,
          C.parent_eq_of_edge (Cbase.isFull_toFullInjective 0)
            (Cbase.isInjective_toFullInjective 0)
            (by rw [Concretization.edge_iff]; exact ⟨2, hj⟩),
          evalFull_concat_char_eq, evalFull_star_char, hlen1]
        rfl
      rw [mapM_const_eq_some _ _ _ hchild, hlen2]
      rfl
  exact ⟨hlang1, hlang2, (isFullSynchronized_iff ℕ _).mpr
    ⟨FullSRegex.star 3 (.concat (.char a) (.up (.star 1 (.char b)))), hlang1⟩⟩

/-- Note on the Section 4 prose (`main.tex:664`): repeating the same label `1` in
`(a b^{*_1})_↑^{*_1}` forces `m = n`, yielding `{(a b^n)^n | n ∈ ℕ}` rather than
`{(a b^m)^n | n, m ∈ ℕ}`. -/
theorem example_ab_pow_same_label_lang (a b : α) :
    (FullSRegex.star 1 (.up (.concat (.char a) (.star 1 (.char b))))).lang =
      ({ w : List α | ∃ n : ℕ, w = (List.replicate n (a :: List.replicate n b)).flatten } :
        Language α) := by
  ext w
  rw [FullSRegex.mem_lang_iff]
  constructor
  · rintro ⟨I, C, hfull, hinj, hC⟩
    rw [evalFull_star_eq] at hC
    have hchild : ∀ j ∈ C.star 1 C.init,
        C.evalFull hfull (.up (.concat (.char a) (.star 1 (.char b)))) j =
          some (a :: List.replicate (C.star 1 C.init).length b) := by
      intro j hj
      rw [Concretization.evalFull_up,
        C.parent_eq_of_edge hfull hinj
          (by rw [Concretization.edge_iff]; exact ⟨1, hj⟩),
        evalFull_concat_char_eq, evalFull_star_char]
      rfl
    rw [mapM_const_eq_some _ _ _ hchild] at hC
    simp only [Option.map_some, Option.some.injEq] at hC
    exact ⟨(C.star 1 C.init).length, hC.symm⟩
  · rintro ⟨n, rfl⟩
    let Cbase : Concretization Unit ℕ := ⟨(), fun _ _ => .left, fun _ _ => List.replicate n ()⟩
    let C := Cbase.toFullInjective 0
    refine ⟨FullWorld Cbase, C, Cbase.isFull_toFullInjective 0,
      Cbase.isInjective_toFullInjective 0, ?_⟩
    rw [evalFull_star_eq]
    have hlen1 : (C.star 1 C.init).length = n := by
      simp [C, Cbase]
    have hchild : ∀ j ∈ C.star 1 C.init,
        C.evalFull (Cbase.isFull_toFullInjective 0)
          (.up (.concat (.char a) (.star 1 (.char b)))) j =
          some (a :: List.replicate n b) := by
      intro j hj
      rw [Concretization.evalFull_up,
        C.parent_eq_of_edge (Cbase.isFull_toFullInjective 0)
          (Cbase.isInjective_toFullInjective 0)
          (by rw [Concretization.edge_iff]; exact ⟨1, hj⟩),
        evalFull_concat_char_eq, evalFull_star_char, hlen1]
      rfl
    rw [mapM_const_eq_some _ _ _ hchild, hlen1]
    rfl

end NonPureLanguages

end

end Papers.arxiv_2608_18007
