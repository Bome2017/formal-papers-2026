module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni Pighizzini, "Turn Complexity and
   Bounded Languages", arXiv:2608.24259, https://arxiv.org/abs/2608.24259, DOI:
   https://doi.org/10.4204/EPTCS.451.18. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_24259.CFG
public import Papers.arxiv_2608_24259.PumpCFG
public import Papers.arxiv_2608_24259.WordCombinatorics

import CslibFrontier.Foundations.Computability.ContextFreeGrammar
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith

/-!
# Ginsburg–Spanier (1964) Theorem 5.2: Effective Word-Boundedness Decidability for CFGs

This module completes the self-contained, computable, unconditional proof of Ginsburg and
Spanier's decidability theorem (`main.tex:721–722`, Ginsburg–Spanier 1964, Theorem 5.2): given
a finite context-free grammar `G` over a finite ordered alphabet `T`, it is decidable whether
`L(G)` is word-bounded, and whenever it is, one can effectively compute words `w₁, …, wₘ` with
`L(G) ⊆ w₁* ⋯ wₘ*`.

- `sccOf`, `strictBelow`, `isBranchingSCC`, `wsOfNT`: fuel-bounded SCC construction handling
  branching SCCs (prefix-of-power characterization) and linear SCCs (loop-shortcutting
  factorization via `LinearChain`).
- `decideWordBoundedWithWords`, `decideWordBoundedCFG`: computable decision procedure with
  constructive witness extraction (`decideWordBoundedWithWords_sound`,
  `decideWordBoundedWithWords_eq_none_imp_not`, `decideWordBoundedCFG_eq_true_iff`).
-/

public section

namespace Papers.arxiv_2608_24259

/-! ### Helper lemmas for word-bounded languages and nonterminal counts -/

private lemma wordBoundedLang_le_of_mem_flatten {T : Type} {ws : List (List T)}
    {ls : List (List (List T))} (hmem : ws ∈ ls) :
    wordBoundedLang ws ≤ wordBoundedLang ls.flatten := by
  rcases List.append_of_mem hmem with ⟨l₁, l₂, rfl⟩
  rw [List.flatten_append, List.flatten_cons]
  exact (wordBoundedLang_le_append_left ws l₂.flatten).trans
    (wordBoundedLang_le_append_right l₁.flatten _)

private lemma kstar_singleton_le_wordBoundedLang_of_mem {T : Type} {w : List T} {ws : List (List T)}
    (hmem : w ∈ ws) : KStar.kstar ({w} : Language T) ≤ wordBoundedLang ws := by
  rcases List.append_of_mem hmem with ⟨l₁, l₂, rfl⟩
  refine le_trans ?_ (wordBoundedLang_le_append_right l₁ (w :: l₂))
  intro x hx
  change x ∈ KStar.kstar ({w} : Language T) * wordBoundedLang l₂
  rw [Language.mem_mul]
  exact ⟨x, hx, [], nil_mem_wordBoundedLang l₂, List.append_nil x⟩

private lemma wordBoundedLang_le_replicate_flatten {T : Type} (ws : List (List T)) {k : ℕ}
    (hk : 1 ≤ k) : wordBoundedLang ws ≤ wordBoundedLang (List.replicate k ws).flatten := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [List.replicate_succ, List.flatten_cons]
  exact wordBoundedLang_le_append_left ws _

/-- Count of occurrences of nonterminals belonging to `C` in a symbol list `s`. -/
def countNTIn {T NT : Type} [DecidableEq NT] (C : Finset NT) (s : List (Symbol T NT)) : ℕ :=
  s.countP fun sym ↦
    match sym with
    | .terminal _ => false
    | .nonterminal B => decide (B ∈ C)

private lemma countNTIn_append {T NT : Type} [DecidableEq NT] (C : Finset NT)
    (s₁ s₂ : List (Symbol T NT)) :
    countNTIn C (s₁ ++ s₂) = countNTIn C s₁ + countNTIn C s₂ :=
  List.countP_append

private lemma not_mem_of_countNTIn_eq_zero {T NT : Type} [DecidableEq NT] {C : Finset NT}
    {s : List (Symbol T NT)} (h : countNTIn C s = 0) {B : NT} (hB : .nonterminal B ∈ s) :
    B ∉ C := by
  rw [countNTIn, List.countP_eq_zero] at h
  intro hBC
  have := h (.nonterminal B) hB
  simp [hBC] at this

private lemma exists_two_nt_split {T NT : Type} [DecidableEq NT] {C : Finset NT}
    {s : List (Symbol T NT)} (h : 2 ≤ countNTIn C s) :
    ∃ s₁ C₁ s₂ C₂ s₃, C₁ ∈ C ∧ C₂ ∈ C ∧
      s = s₁ ++ .nonterminal C₁ :: (s₂ ++ .nonterminal C₂ :: s₃) := by
  induction s with
  | nil => simp [countNTIn] at h
  | cons sym rest ih =>
    cases sym with
    | terminal a =>
      have h' : 2 ≤ countNTIn C rest := by simpa [countNTIn] using h
      rcases ih h' with ⟨s₁, C₁, s₂, C₂, s₃, hC₁, hC₂, rfl⟩
      exact ⟨.terminal a :: s₁, C₁, s₂, C₂, s₃, hC₁, hC₂, rfl⟩
    | nonterminal B =>
      by_cases hB : B ∈ C
      · have h1 : 1 ≤ countNTIn C rest := by
          rw [countNTIn, List.countP_cons] at h
          simp only [decide_eq_true hB, ↓reduceIte] at h
          change 2 ≤ countNTIn C rest + 1 at h
          omega
        have hex : ∃ D ∈ C, .nonterminal D ∈ rest := by
          have hpos : 0 < countNTIn C rest := by omega
          rw [countNTIn, List.countP_pos_iff] at hpos
          rcases hpos with ⟨sym', hmem', hpred'⟩
          cases sym' with
          | terminal _ => simp at hpred'
          | nonterminal D => exact ⟨D, of_decide_eq_true hpred', hmem'⟩
        rcases hex with ⟨D, hD, hDmem⟩
        rcases List.append_of_mem hDmem with ⟨s₂, s₃, rfl⟩
        exact ⟨[], B, s₂, D, s₃, hB, hD, rfl⟩
      · have h' : 2 ≤ countNTIn C rest := by
          rw [countNTIn, List.countP_cons] at h
          simp only [decide_eq_false hB, Bool.false_eq_true, ↓reduceIte] at h
          exact h
        rcases ih h' with ⟨s₁, C₁, s₂, C₂, s₃, hC₁, hC₂, rfl⟩
        exact ⟨.nonterminal B :: s₁, C₁, s₂, C₂, s₃, hC₁, hC₂, rfl⟩

private lemma linear_scc_split_one {T NT : Type} [DecidableEq NT] {C : Finset NT}
    {s : List (Symbol T NT)} (hle : countNTIn C s ≤ 1) :
    (∀ B, .nonterminal B ∈ s → B ∉ C) ∨
      ∃ pre B suf, B ∈ C ∧ s = pre ++ .nonterminal B :: suf ∧
        (∀ D, .nonterminal D ∈ pre → D ∉ C) ∧ (∀ D, .nonterminal D ∈ suf → D ∉ C) := by
  by_cases h0 : countNTIn C s = 0
  · exact Or.inl fun B hB ↦ not_mem_of_countNTIn_eq_zero h0 hB
  · have hpos : 0 < countNTIn C s := by omega
    rw [countNTIn, List.countP_pos_iff] at hpos
    rcases hpos with ⟨sym, hmem, hpred⟩
    cases sym with
    | terminal _ => simp at hpred
    | nonterminal B =>
      have hBC : B ∈ C := of_decide_eq_true hpred
      rcases List.append_of_mem hmem with ⟨pre, suf, rfl⟩
      have hsum : countNTIn C pre + 1 + countNTIn C suf ≤ 1 := by
        rw [countNTIn_append] at hle
        simp only [countNTIn, List.countP_cons, decide_eq_true hBC, ↓reduceIte] at hle
        change countNTIn C pre + (countNTIn C suf + 1) ≤ 1 at hle
        omega
      right
      exact ⟨pre, B, suf, hBC, rfl,
        fun D hD ↦ not_mem_of_countNTIn_eq_zero (by omega) hD,
        fun D hD ↦ not_mem_of_countNTIn_eq_zero (by omega) hD⟩

/-! ### Linear derivation spines inside a non-branching SCC -/

/-- A linear derivation spine inside a non-branching SCC `C`, with all visited `C`-nonterminals
lying in `S ⊆ C` and all off-spine terminal words lying in `wordBoundedLang rhsBlock`. -/
inductive LinearChain {T NT : Type} (R : FinCFG T NT) (S : Finset NT) (rhsBlock : List (List T)) :
    NT → List T → Prop
  /-- Exit step with no further `C`-nonterminal. -/
  | exit {B : NT} {w : List T} (hB : B ∈ S) (hw : w ∈ wordBoundedLang rhsBlock) :
      LinearChain R S rhsBlock B w
  /-- One spine step from `B ∈ S` to `D` with off-spine flanking words `l, r`. -/
  | step {B D : NT} {l mid r : List T} (hB : B ∈ S)
      (hl : l ∈ wordBoundedLang rhsBlock) (hr : r ∈ wordBoundedLang rhsBlock)
      (hder : R.toCFG.Derives [.nonterminal B]
        (l.map .terminal ++ [.nonterminal D] ++ r.map .terminal))
      (hrest : LinearChain R S rhsBlock D mid) :
      LinearChain R S rhsBlock B (l ++ mid ++ r)

private lemma linearChain_of_derivesN {T NT : Type} [DecidableEq NT] {C : Finset NT}
    (R : FinCFG T NT) (rhsBlock : List (List T))
    (hlin : ∀ r ∈ R.rules, r.input ∈ C → countNTIn C r.output ≤ 1)
    (hstep_rhs : ∀ r ∈ R.rules, r.input ∈ C → ∀ (s : List (Symbol T NT)),
      (∀ sym ∈ s, sym ∈ r.output) → s.length ≤ r.output.length →
      (∀ D, .nonterminal D ∈ s → D ∉ C) →
      ∀ w, R.toCFG.Derives s (w.map .terminal) → w ∈ wordBoundedLang rhsBlock) :
    ∀ (n : ℕ) (B : NT) (w : List T), B ∈ C →
      R.DerivesN n [.nonterminal B] (w.map .terminal) →
      LinearChain R C rhsBlock B w := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro B w hBC hn
    generalize hsrc : [Symbol.nonterminal B] = src at hn
    generalize htgt : w.map Symbol.terminal = tgt at hn
    cases hn with
    | refl =>
      rw [← hsrc] at htgt
      cases w <;> simp at htgt
    | @step m _ mid _ h1 h2 =>
      subst hsrc htgt
      rcases h1 with ⟨r, hr, hrw⟩
      rcases hrw.exists_parts with ⟨l₁, l₂, hEq, hOut⟩
      cases l₁ with
      | nil =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq,
          Symbol.nonterminal.injEq] at hEq
        rcases hEq with ⟨hrin, hnil⟩
        have hl2 : l₂ = [] := hnil.symm
        subst hl2
        simp only [List.nil_append, List.append_nil] at hOut
        rw [hOut] at h2
        have hrC : r.input ∈ C := hrin.symm ▸ hBC
        rcases linear_scc_split_one (hlin r hr hrC) with
          hall | ⟨pre, D, suf, hDC, hsplit, hpre_no, hsuf_no⟩
        · exact .exit hBC (hstep_rhs r hr hrC r.output (fun _ h ↦ h) le_rfl hall w h2.derives)
        · rw [hsplit] at h2
          rcases FinCFG.derivesN_append_split h2 with ⟨n₁, n₂, x, y, hsum, hxy, hx, hy⟩
          obtain ⟨l, restw, rfl, rfl, rfl⟩ := List.map_eq_append_iff.1 hxy
          have hcons : Symbol.nonterminal D :: suf = [Symbol.nonterminal D] ++ suf := rfl
          rw [hcons] at hy
          rcases FinCFG.derivesN_append_split hy with ⟨n₂₁, n₂₂, x₂, y₂, hsum2, hxy2, hx₂, hy₂⟩
          obtain ⟨midw, rw_, rfl, rfl, rfl⟩ := List.map_eq_append_iff.1 hxy2
          have hl_mem : l ∈ wordBoundedLang rhsBlock :=
            hstep_rhs r hr hrC pre (fun sym h ↦ hsplit ▸ List.mem_append_left _ h)
              (by rw [hsplit, List.length_append, List.length_cons]; omega) hpre_no l hx.derives
          have hr_mem : rw_ ∈ wordBoundedLang rhsBlock :=
            hstep_rhs r hr hrC suf
              (fun sym h ↦ hsplit ▸ List.mem_append_right _ (List.mem_cons_of_mem _ h))
              (by rw [hsplit, List.length_append, List.length_cons]; omega) hsuf_no rw_ hy₂.derives
          have hder : R.toCFG.Derives [.nonterminal B]
              (l.map .terminal ++ [.nonterminal D] ++ rw_.map .terminal) := by
            have hstepR : R.toCFG.Derives [.nonterminal B] r.output := by
              rw [hrin]
              exact Relation.ReflTransGen.single ⟨r, hr, ContextFreeRule.Rewrites.input_output⟩
            rw [hsplit] at hstepR
            have h1' := ContextFreeGrammar.Derives.append hx.derives (.refl [.nonterminal D])
            have h2' := ContextFreeGrammar.Derives.append h1' hy₂.derives
            exact hstepR.trans (by simpa [List.append_assoc] using h2')
          have hch : LinearChain R C rhsBlock D midw := ih n₂₁ (by omega) D midw hDC hx₂
          have hEqw : l ++ (midw ++ rw_) = l ++ midw ++ rw_ := (List.append_assoc _ _ _).symm
          rw [hEqw]
          exact .step hBC hl_mem hr_mem hder hch
      | cons _ xs =>
        simp only [List.cons_append, List.cons.injEq] at hEq
        have : xs ++ [Symbol.nonterminal r.input] ++ l₂ = [] := hEq.2.symm
        simp at this

private lemma linearChain_split_last {T NT : Type} [DecidableEq NT] {R : FinCFG T NT}
    {S : Finset NT} {rhsBlock : List (List T)}
    (X : NT) {B : NT} {w : List T} (ch : LinearChain R S rhsBlock B w) :
    LinearChain R (S.erase X) rhsBlock B w ∨
    (∃ u v w_mid : List T, w = u ++ w_mid ++ v ∧
      R.toCFG.Derives [.nonterminal B] (u.map .terminal ++ [.nonterminal X] ++ v.map .terminal) ∧
      w_mid ∈ wordBoundedLang rhsBlock) ∨
    (∃ u l w' r v : List T, ∃ D : NT, w = u ++ l ++ w' ++ r ++ v ∧
      R.toCFG.Derives [.nonterminal B] (u.map .terminal ++ [.nonterminal X] ++ v.map .terminal) ∧
      l ∈ wordBoundedLang rhsBlock ∧ r ∈ wordBoundedLang rhsBlock ∧
      LinearChain R (S.erase X) rhsBlock D w') := by
  induction ch with
  | @exit B w hB hw =>
    by_cases hBX : B = X
    · subst hBX
      right; left
      exact ⟨[], [], w, by simp, by simpa using Relation.ReflTransGen.refl, hw⟩
    · left
      exact .exit (Finset.mem_erase.2 ⟨hBX, hB⟩) hw
  | @step B D l mid r hB hl hr hder hrest ih =>
    rcases ih with hno | ⟨u, v, w_mid, rfl, hDu, hmid⟩ |
        ⟨u, l', w', r', v, E, rfl, hDu, hl', hr', hch⟩
    · by_cases hBX : B = X
      · subst hBX
        right; right
        exact ⟨[], l, mid, r, [], D, by simp,
          by simpa using Relation.ReflTransGen.refl, hl, hr, hno⟩
      · left
        exact .step (Finset.mem_erase.2 ⟨hBX, hB⟩) hl hr hder hno
    · right; left
      have hBtoX : R.toCFG.Derives [.nonterminal B]
          ((l ++ u).map .terminal ++ [.nonterminal X] ++ (v ++ r).map .terminal) := by
        have h1 := ContextFreeGrammar.Derives.append (.refl (l.map Symbol.terminal)) hDu
        have h2 := ContextFreeGrammar.Derives.append h1 (.refl (r.map Symbol.terminal))
        exact hder.trans (by simpa [List.map_append, List.append_assoc] using h2)
      exact ⟨l ++ u, v ++ r, w_mid, by simp [List.append_assoc], hBtoX, hmid⟩
    · right; right
      have hBtoX : R.toCFG.Derives [.nonterminal B]
          ((l ++ u).map .terminal ++ [.nonterminal X] ++ (v ++ r).map .terminal) := by
        have h1 := ContextFreeGrammar.Derives.append (.refl (l.map Symbol.terminal)) hDu
        have h2 := ContextFreeGrammar.Derives.append h1 (.refl (r.map Symbol.terminal))
        exact hder.trans (by simpa [List.map_append, List.append_assoc] using h2)
      exact ⟨l ++ u, l', w', r', v ++ r, E, by simp [List.append_assoc], hBtoX, hl', hr', hch⟩

private lemma linearChain_mem_wordBoundedLang {T NT : Type} {C : Finset NT}
    {R : FinCFG T NT} {pBlock qBlock rhsBlock : List (List T)}
    (hp : ∀ X ∈ C, ∀ u : List T, (∃ v : List T, R.toCFG.Derives [.nonterminal X]
      (u.map .terminal ++ [.nonterminal X] ++ v.map .terminal)) →
      u ∈ wordBoundedLang pBlock)
    (hq : ∀ X ∈ C, ∀ v : List T, (∃ u : List T, R.toCFG.Derives [.nonterminal X]
      (u.map .terminal ++ [.nonterminal X] ++ v.map .terminal)) →
      v ∈ wordBoundedLang qBlock) :
    ∀ (k : ℕ) (S : Finset NT), S ⊆ C → S.card ≤ k →
      ∀ {B : NT} {w : List T}, LinearChain R S rhsBlock B w →
        w ∈ wordBoundedLang
          ((List.replicate k (pBlock ++ rhsBlock)).flatten ++ rhsBlock ++
            (List.replicate k (rhsBlock ++ qBlock)).flatten) := by
  classical
  intro k
  induction k with
  | zero =>
    intro S _ hcard B w ch
    have hBS : B ∈ S := by cases ch <;> assumption
    have hpos : 0 < S.card := Finset.card_pos.2 ⟨B, hBS⟩
    omega
  | succ k ih =>
    intro S hSC hcard B w ch
    have hBS : B ∈ S := by cases ch <;> assumption
    have hBC : B ∈ C := hSC hBS
    have hcard_erase : (S.erase B).card ≤ k := by
      have := Finset.card_erase_of_mem hBS
      omega
    have hsub_erase : S.erase B ⊆ C := (Finset.erase_subset B S).trans hSC
    rcases linearChain_split_last B ch with hno | ⟨u, v, w_mid, rfl, hloop, hmid⟩ |
      ⟨u, l, w', r, v, D, rfl, hloop, hl, hr, hrest⟩
    · have hB_in : B ∈ S.erase B := by cases hno <;> assumption
      exact absurd hB_in (Finset.notMem_erase B S)
    · have hu : u ∈ wordBoundedLang pBlock := hp B hBC u ⟨v, hloop⟩
      have hv : v ∈ wordBoundedLang qBlock := hq B hBC v ⟨u, hloop⟩
      have hu' : u ∈ wordBoundedLang (List.replicate (k + 1) (pBlock ++ rhsBlock)).flatten :=
        wordBoundedLang_le_replicate_flatten (pBlock ++ rhsBlock) (by omega)
          (wordBoundedLang_le_append_left pBlock rhsBlock hu)
      have hv' : v ∈ wordBoundedLang (List.replicate (k + 1) (rhsBlock ++ qBlock)).flatten :=
        wordBoundedLang_le_replicate_flatten (rhsBlock ++ qBlock) (by omega)
          (wordBoundedLang_le_append_right rhsBlock qBlock hv)
      rw [wordBoundedLang_append, wordBoundedLang_append]
      change u ++ w_mid ++ v ∈ _ * _ * _
      rw [Language.mem_mul]
      refine ⟨u ++ w_mid, ?_, v, hv', rfl⟩
      rw [Language.mem_mul]
      exact ⟨u, hu', w_mid, hmid, rfl⟩
    · have hu : u ∈ wordBoundedLang pBlock := hp B hBC u ⟨v, hloop⟩
      have hv : v ∈ wordBoundedLang qBlock := hq B hBC v ⟨u, hloop⟩
      have hw' := ih (S.erase B) hsub_erase hcard_erase hrest
      have hul : u ++ l ∈ wordBoundedLang (pBlock ++ rhsBlock) := by
        rw [wordBoundedLang_append, Language.mem_mul]
        exact ⟨u, hu, l, hl, rfl⟩
      have hrv : r ++ v ∈ wordBoundedLang (rhsBlock ++ qBlock) := by
        rw [wordBoundedLang_append, Language.mem_mul]
        exact ⟨r, hr, v, hv, rfl⟩
      have hrepL : (List.replicate (k + 1) (pBlock ++ rhsBlock)).flatten =
          (pBlock ++ rhsBlock) ++ (List.replicate k (pBlock ++ rhsBlock)).flatten := by
        rw [List.replicate_succ, List.flatten_cons]
      have hrepR : (List.replicate (k + 1) (rhsBlock ++ qBlock)).flatten =
          (List.replicate k (rhsBlock ++ qBlock)).flatten ++ (rhsBlock ++ qBlock) := by
        rw [List.replicate_succ', List.flatten_append, List.flatten_singleton]
      rw [hrepL, hrepR]
      have hassoc : u ++ l ++ w' ++ r ++ v = (u ++ l) ++ w' ++ (r ++ v) := by
        simp [List.append_assoc]
      rw [hassoc]
      have hlist : (pBlock ++ rhsBlock) ++ (List.replicate k (pBlock ++ rhsBlock)).flatten ++
          rhsBlock ++ ((List.replicate k (rhsBlock ++ qBlock)).flatten ++ (rhsBlock ++ qBlock)) =
          (pBlock ++ rhsBlock) ++
          ((List.replicate k (pBlock ++ rhsBlock)).flatten ++ rhsBlock ++
            (List.replicate k (rhsBlock ++ qBlock)).flatten) ++
          (rhsBlock ++ qBlock) := by
        simp [List.append_assoc]
      rw [hlist, wordBoundedLang_append, wordBoundedLang_append]
      change (u ++ l) ++ w' ++ (r ++ v) ∈ _ * _ * _
      rw [Language.mem_mul]
      refine ⟨(u ++ l) ++ w', ?_, r ++ v, hrv, rfl⟩
      rw [Language.mem_mul]
      exact ⟨u ++ l, hul, w', hw', rfl⟩

/-! ### SCC decomposition and constructive sufficiency proof -/

section SCC

variable {T NT : Type} [Fintype NT] [DecidableEq NT] [LinearOrder T]

/-- Strongly connected component of `A` inside `Act` with respect to `FinCFG.directDep R`. -/
def sccOf (R : FinCFG T NT) (Act : Finset NT) (A : NT) : Finset NT :=
  let reach := Relation.reflTransGenFinset (FinCFG.directDep R)
  Act.filter fun B ↦ (A, B) ∈ reach ∧ (B, A) ∈ reach

/-- Active nonterminals strictly below `A` in the SCC DAG of `R`. -/
def strictBelow (R : FinCFG T NT) (Act : Finset NT) (A : NT) : Finset NT :=
  let reach := Relation.reflTransGenFinset (FinCFG.directDep R)
  Act.filter fun B ↦ (A, B) ∈ reach ∧ (B, A) ∉ reach

/-- A strongly connected component `C` is branching if some rule from `C` contains at least two
occurrences of nonterminals in `C`. -/
def isBranchingSCC (R : FinCFG T NT) (C : Finset NT) : Bool :=
  decide (∃ r ∈ R.rules, r.input ∈ C ∧ 2 ≤ countNTIn C r.output)

/-- Extract the finite set of singleton terminal words `[a]` occurring on the RHS of rules in `C`.
-/
def termsInSCC (R : FinCFG T NT) (C : Finset NT) : Finset (List T) :=
  (R.rules.filter fun r ↦ r.input ∈ C).biUnion fun r ↦
    r.output.toFinset.biUnion fun sym ↦
      match sym with
      | .terminal a => {[a]}
      | .nonterminal _ => ∅

/-- Fuel-bounded recursive construction of bounding word lists `wsOfNT` per active nonterminal. -/
def wsOfNT (R : FinCFG T NT) (Act : Finset NT) (p q : NT → List T) : ℕ → NT → List (List T)
  | 0, _ => []
  | fuel + 1, A =>
      let C := sccOf R Act A
      if isBranchingSCC R C then
        p A :: (List.range (p A).length).map (p A).take
      else
        let lowerLists : Finset (List (List T)) :=
          (strictBelow R Act A).image (wsOfNT R Act p q fuel)
        let lowerBlock : List (List T) := (lowerLists.sort (· ≤ ·)).flatten
        let termBlock : List (List T) := (termsInSCC R C).sort (· ≤ ·)
        let maxLen : ℕ := (R.rules.filter fun r ↦ r.input ∈ C).sup fun r ↦ r.output.length
        let rhsBlock : List (List T) := (List.replicate maxLen (termBlock ++ lowerBlock)).flatten
        let pBlock : List (List T) := (C.image p).sort (· ≤ ·)
        let qBlock : List (List T) := (C.image q).sort (· ≤ ·)
        (List.replicate C.card (pBlock ++ rhsBlock)).flatten ++ rhsBlock ++
          (List.replicate C.card (rhsBlock ++ qBlock)).flatten

private lemma derives_of_reach_active (G : FinCFG T NT) {X Y : NT}
    (hXY : Relation.ReflTransGen (FinCFG.directDep G.reduceCFG) X Y) :
    ∃ u v : List T, G.reduceCFG.toCFG.Derives [.nonterminal X]
      (u.map .terminal ++ [.nonterminal Y] ++ v.map .terminal) := by
  let R := G.reduceCFG
  induction hXY with
  | refl => exact ⟨[], [], by simpa using Relation.ReflTransGen.refl⟩
  | @tail B C _ hstep ih =>
    rcases ih with ⟨u₁, v₁, hd₁⟩
    rcases hstep with ⟨r, hr, rfl, hCmem⟩
    rcases List.append_of_mem hCmem with ⟨pre, suf, hsplit⟩
    have hpre_prod : ∀ D, .nonterminal D ∈ pre → (R.langFrom D : Set (List T)).Nonempty :=
      fun D hD ↦ FinCFG.reduceCFG_active_productive G <|
        (FinCFG.reduceCFG_rule_mem_active G hr).2 D (hsplit ▸ List.mem_append_left _ hD)
    have hsuf_prod : ∀ D, .nonterminal D ∈ suf → (R.langFrom D : Set (List T)).Nonempty :=
      fun D hD ↦ FinCFG.reduceCFG_active_productive G <|
        (FinCFG.reduceCFG_rule_mem_active G hr).2 D
          (hsplit ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hD))
    rcases R.exists_derives_of_forall_langFrom pre hpre_prod with ⟨u₂, hu₂⟩
    rcases R.exists_derives_of_forall_langFrom suf hsuf_prod with ⟨v₂, hv₂⟩
    have hstep_red : R.toCFG.Derives [.nonterminal r.input] r.output :=
      Relation.ReflTransGen.single ⟨r, hr, ContextFreeRule.Rewrites.input_output⟩
    have hmid : R.toCFG.Derives r.output
        (u₂.map .terminal ++ [.nonterminal C] ++ v₂.map .terminal) := by
      rw [hsplit]
      have h1 := ContextFreeGrammar.Derives.append hu₂ (.refl [.nonterminal C])
      have h2 := ContextFreeGrammar.Derives.append h1 hv₂
      simpa [List.append_assoc] using h2
    have hBC : R.toCFG.Derives [.nonterminal r.input]
        (u₂.map .terminal ++ [.nonterminal C] ++ v₂.map .terminal) := hstep_red.trans hmid
    have htotal := hd₁.trans <| by
      have hL := ContextFreeGrammar.Derives.append (.refl (u₁.map Symbol.terminal)) hBC
      have hLR := ContextFreeGrammar.Derives.append hL (.refl (v₁.map Symbol.terminal))
      simpa [List.append_assoc] using hLR
    refine ⟨u₁ ++ u₂, v₂ ++ v₁, ?_⟩
    simpa [List.map_append, List.append_assoc] using htotal

private lemma derives_rhs_mem_rhsBlock (G : FinCFG T NT) {A : NT}
    {C : Finset NT} (hC_eq : C = sccOf G.reduceCFG G.activeNT A)
    {lowerBlock termBlock : List (List T)}
    (hlower : ∀ B ∈ strictBelow G.reduceCFG G.activeNT A,
      G.reduceCFG.langFrom B ≤ wordBoundedLang lowerBlock)
    (hterm : ∀ a, [a] ∈ termsInSCC G.reduceCFG C → [a] ∈ termBlock)
    {r : ContextFreeRule T NT} (hr : r ∈ G.reduceCFG.rules) (hrC : r.input ∈ C)
    {maxLen : ℕ} (hmax : r.output.length ≤ maxLen)
    {s : List (Symbol T NT)} (hs_sub : ∀ sym ∈ s, sym ∈ r.output)
    (hs_len : s.length ≤ r.output.length)
    (hs_noC : ∀ B, .nonterminal B ∈ s → B ∉ C)
    {w : List T} (hw : G.reduceCFG.toCFG.Derives s (w.map .terminal)) :
    w ∈ wordBoundedLang (List.replicate maxLen (termBlock ++ lowerBlock)).flatten := by
  let R := G.reduceCFG
  have haux : ∀ (s : List (Symbol T NT)) (w : List T),
      (∀ sym ∈ s, sym ∈ r.output) → (∀ B, .nonterminal B ∈ s → B ∉ C) →
      R.toCFG.Derives s (w.map .terminal) →
      w ∈ wordBoundedLang (List.replicate s.length (termBlock ++ lowerBlock)).flatten := by
    intro s
    induction s with
    | nil =>
      intro w _ _ hd
      have hw0 := (ContextFreeGrammar.derives_map_terminal_iff (g := R.toCFG) (w := [])).1 hd
      have hnil : w = [] := List.map_injective_iff.2 (fun _ _ ↦ Symbol.terminal.inj) hw0
      subst hnil
      exact nil_mem_wordBoundedLang _
    | cons sym rest ih =>
      intro w hsub hnoC hd
      have hcons : sym :: rest = [sym] ++ rest := rfl
      rw [hcons, ContextFreeGrammar.derives_append_iff] at hd
      rcases hd with ⟨x, y, hx, hy, hxy⟩
      obtain ⟨u, v, rfl, rfl, rfl⟩ := List.map_eq_append_iff.1 hxy
      have hv := ih v (fun sym' h ↦ hsub sym' (List.mem_cons_of_mem _ h))
        (fun B h ↦ hnoC B (List.mem_cons_of_mem _ h)) hy
      have hu : u ∈ wordBoundedLang (termBlock ++ lowerBlock) := by
        cases sym with
        | terminal a =>
          have hua : u = [a] := List.map_injective_iff.2 (fun _ _ ↦ Symbol.terminal.inj)
            ((ContextFreeGrammar.derives_map_terminal_iff (g := R.toCFG) (w := [a])).1 hx)
          subst hua
          have ha_in : [a] ∈ termsInSCC R C := by
            simp only [termsInSCC, Finset.mem_biUnion, Finset.mem_filter, List.mem_toFinset]
            exact ⟨r, ⟨hr, hrC⟩, .terminal a, hsub _ List.mem_cons_self,
              Finset.mem_singleton_self _⟩
          refine wordBoundedLang_le_append_left termBlock lowerBlock ?_
          exact kstar_singleton_le_wordBoundedLang_of_mem (hterm a ha_in)
            (mem_kstar_singleton_iff.2 ⟨1, by simp⟩)
        | nonterminal B =>
          have hB_in_r : .nonterminal B ∈ r.output := hsub _ List.mem_cons_self
          have hB_act : B ∈ G.activeNT := (FinCFG.reduceCFG_rule_mem_active G hr).2 B hB_in_r
          have hA_reach_r : Relation.ReflTransGen (FinCFG.directDep R) A r.input := by
            rw [hC_eq] at hrC
            simp only [sccOf, Finset.mem_filter, Relation.mem_reflTransGenFinset] at hrC
            exact hrC.2.1
          have hA_reach_B : Relation.ReflTransGen (FinCFG.directDep R) A B :=
            hA_reach_r.tail ⟨r, hr, rfl, hB_in_r⟩
          have hB_not_A : ¬ Relation.ReflTransGen (FinCFG.directDep R) B A := by
            intro hBA
            apply hnoC B List.mem_cons_self
            rw [hC_eq]
            simp only [sccOf, Finset.mem_filter, Relation.mem_reflTransGenFinset]
            exact ⟨hB_act, hA_reach_B, hBA⟩
          have hB_below : B ∈ strictBelow R G.activeNT A := by
            simp only [strictBelow, Finset.mem_filter, Relation.mem_reflTransGenFinset]
            exact ⟨hB_act, hA_reach_B, hB_not_A⟩
          exact wordBoundedLang_le_append_right termBlock lowerBlock
            (hlower B hB_below ((FinCFG.mem_langFrom_iff R B u).2 hx))
      rw [List.length_cons, List.replicate_succ, List.flatten_cons, wordBoundedLang_append]
      change u ++ v ∈ wordBoundedLang (termBlock ++ lowerBlock) * _
      rw [Language.mem_mul]
      exact ⟨u, hu, v, hv, rfl⟩
  have h1 := haux s w hs_sub hs_noC hw
  have hle : s.length ≤ maxLen := le_trans hs_len hmax
  have hrep : List.replicate maxLen (termBlock ++ lowerBlock) =
      List.replicate s.length (termBlock ++ lowerBlock) ++
        List.replicate (maxLen - s.length) (termBlock ++ lowerBlock) := by
    rw [← List.replicate_add, Nat.add_sub_of_le hle]
  rw [hrep, List.flatten_append]
  exact wordBoundedLang_le_append_left _ _ h1

private lemma branching_scc_mem_wordBoundedLang (G : FinCFG T NT) {A : NT} (hA : A ∈ G.activeNT)
    {p : NT → List T}
    (hpA : (leftPumpCFG G.reduceCFG A).toCFG.language ≤ KStar.kstar ({p A} : Language T))
    (hbranch : isBranchingSCC G.reduceCFG (sccOf G.reduceCFG G.activeNT A) = true) :
    G.reduceCFG.langFrom A ≤ wordBoundedLang (p A :: (List.range (p A).length).map (p A).take) := by
  let R := G.reduceCFG
  simp only [isBranchingSCC, decide_eq_true_eq] at hbranch
  rcases hbranch with ⟨r, hr, hrC, hcnt⟩
  rcases exists_two_nt_split hcnt with ⟨s₁, C₁, s₂, C₂, s₃, hC₁, hC₂, hsplit⟩
  have hreach_in : Relation.ReflTransGen (FinCFG.directDep R) A r.input := by
    simp only [sccOf, Finset.mem_filter, Relation.mem_reflTransGenFinset] at hrC
    exact hrC.2.1
  have hC₁_to_A : Relation.ReflTransGen (FinCFG.directDep R) C₁ A := by
    simp only [sccOf, Finset.mem_filter, Relation.mem_reflTransGenFinset] at hC₁
    exact hC₁.2.2
  have hC₂_to_A : Relation.ReflTransGen (FinCFG.directDep R) C₂ A := by
    simp only [sccOf, Finset.mem_filter, Relation.mem_reflTransGenFinset] at hC₂
    exact hC₂.2.2
  rcases derives_of_reach_active G hreach_in with ⟨u₀, v₀, hd₀⟩
  rcases derives_of_reach_active G hC₁_to_A with ⟨u₁, v₁, hd₁⟩
  rcases derives_of_reach_active G hC₂_to_A with ⟨u₂, v₂, hd₂⟩
  have hs₁_prod : ∀ D, .nonterminal D ∈ s₁ → (R.langFrom D : Set (List T)).Nonempty := fun D hD ↦
    FinCFG.reduceCFG_active_productive G <| (FinCFG.reduceCFG_rule_mem_active G hr).2 D <|
      hsplit ▸ List.mem_append_left _ hD
  have hs₂_prod : ∀ D, .nonterminal D ∈ s₂ → (R.langFrom D : Set (List T)).Nonempty := fun D hD ↦
    FinCFG.reduceCFG_active_productive G <| (FinCFG.reduceCFG_rule_mem_active G hr).2 D <|
      hsplit ▸ List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ hD))
  have hs₃_prod : ∀ D, .nonterminal D ∈ s₃ → (R.langFrom D : Set (List T)).Nonempty := fun D hD ↦
    FinCFG.reduceCFG_active_productive G <| (FinCFG.reduceCFG_rule_mem_active G hr).2 D <|
      hsplit ▸ List.mem_append_right _ (List.mem_cons_of_mem _
        (List.mem_append_right _ (List.mem_cons_of_mem _ hD)))
  rcases R.exists_derives_of_forall_langFrom s₁ hs₁_prod with ⟨t₁, ht₁⟩
  rcases R.exists_derives_of_forall_langFrom s₂ hs₂_prod with ⟨t₂, ht₂⟩
  rcases R.exists_derives_of_forall_langFrom s₃ hs₃_prod with ⟨t₃, ht₃⟩
  let x₀ := u₀ ++ t₁ ++ u₁
  let x₁ := v₁ ++ t₂ ++ u₂
  let x₂ := v₂ ++ t₃ ++ v₀
  have hfork : R.toCFG.Derives [.nonterminal A]
      (x₀.map .terminal ++ [.nonterminal A] ++ x₁.map .terminal ++ [.nonterminal A] ++
        x₂.map .terminal) := by
    have hstep : R.toCFG.Derives [.nonterminal r.input] r.output :=
      Relation.ReflTransGen.single ⟨r, hr, ContextFreeRule.Rewrites.input_output⟩
    have hmid : R.toCFG.Derives r.output
        ((t₁ ++ u₁).map .terminal ++ [.nonterminal A] ++ (v₁ ++ t₂ ++ u₂).map .terminal ++
          [.nonterminal A] ++ (v₂ ++ t₃).map .terminal) := by
      rw [hsplit]
      have h1 := ContextFreeGrammar.Derives.append ht₁ hd₁
      have h2 := ContextFreeGrammar.Derives.append h1 ht₂
      have h3 := ContextFreeGrammar.Derives.append h2 hd₂
      have h4 := ContextFreeGrammar.Derives.append h3 ht₃
      simpa [List.map_append, List.append_assoc] using h4
    have hr_to := hstep.trans hmid
    have hL := ContextFreeGrammar.Derives.append (.refl (u₀.map Symbol.terminal)) hr_to
    have hLR := ContextFreeGrammar.Derives.append hL (.refl (v₀.map Symbol.terminal))
    exact hd₀.trans (by simpa [x₀, x₁, x₂, List.map_append, List.append_assoc] using hLR)
  rcases FinCFG.reduceCFG_active_productive G hA with ⟨w₀, hw₀⟩
  have hx₀_mem : x₀ ∈ KStar.kstar ({p A} : Language T) := by
    refine hpA ?_
    change x₀ ∈ (leftPumpCFG G.reduceCFG A).toCFG.language
    rw [FinCFG.mem_language_iff_mem_langFrom, leftPumpCFG_initial]
    exact (leftPumpCFG_langFrom_spine_iff G A A x₀).2 ⟨x₁ ++ w₀ ++ x₂, by
      have h1 := ContextFreeGrammar.Derives.append
        (.refl (x₀.map Symbol.terminal ++ [.nonterminal A] ++ x₁.map Symbol.terminal))
        ((FinCFG.mem_langFrom_iff R A w₀).1 hw₀)
      have h2 := ContextFreeGrammar.Derives.append h1 (.refl (x₂.map Symbol.terminal))
      exact hfork.trans (by simpa [List.map_append, List.append_assoc] using h2)⟩
  rcases mem_kstar_singleton_iff.1 hx₀_mem with ⟨a, hx₀_eq⟩
  intro w hw
  have hxw_mem : x₀ ++ w ++ x₁ ∈ KStar.kstar ({p A} : Language T) := by
    refine hpA ?_
    change x₀ ++ w ++ x₁ ∈ (leftPumpCFG G.reduceCFG A).toCFG.language
    rw [FinCFG.mem_language_iff_mem_langFrom, leftPumpCFG_initial]
    exact (leftPumpCFG_langFrom_spine_iff G A A (x₀ ++ w ++ x₁)).2 ⟨x₂, by
      have h1 := ContextFreeGrammar.Derives.append (.refl (x₀.map Symbol.terminal))
        ((FinCFG.mem_langFrom_iff R A w).1 hw)
      have h2 := ContextFreeGrammar.Derives.append h1
        (.refl (x₁.map Symbol.terminal ++ [.nonterminal A] ++ x₂.map Symbol.terminal))
      exact hfork.trans (by simpa [List.map_append, List.append_assoc] using h2)⟩
  rcases mem_kstar_singleton_iff.1 hxw_mem with ⟨b, hxw_eq⟩
  change x₀ = wordPow (p A) a at hx₀_eq
  change x₀ ++ w ++ x₁ = wordPow (p A) b at hxw_eq
  by_cases hp0 : p A = []
  · rw [hp0] at hxw_eq
    have hnil : x₀ ++ w ++ x₁ = [] :=
      List.eq_nil_of_length_eq_zero (by rw [hxw_eq, length_wordPow]; simp)
    have hw_nil : w = [] := (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 hnil).1).2
    subst hw_nil
    exact nil_mem_wordBoundedLang _
  · have hp_pos : 0 < (p A).length := List.length_pos_of_ne_nil hp0
    have hab : a ≤ b := by
      have hlen_a : x₀.length = a * (p A).length := by rw [hx₀_eq, length_wordPow]
      have hlen_b : (x₀ ++ w ++ x₁).length = b * (p A).length := by rw [hxw_eq, length_wordPow]
      have hle : a * (p A).length ≤ b * (p A).length := by
        simp only [List.length_append] at hlen_b; omega
      exact Nat.le_of_mul_le_mul_right hle hp_pos
    have hcancel : w ++ x₁ = wordPow (p A) (b - a) := by
      have h1 : wordPow (p A) a ++ (w ++ x₁) = wordPow (p A) a ++ wordPow (p A) (b - a) := by
        rw [← wordPow_add, Nat.add_sub_of_le hab, ← hxw_eq, ← hx₀_eq]
        simp only [x₀, List.append_assoc]
      exact List.append_cancel_left h1
    exact prefix_wordPow_mem_wordBoundedLang hcancel

private lemma wsOfNT_sound (G : FinCFG T NT) (p q : NT → List T)
    (hp : ∀ B ∈ G.activeNT,
      (leftPumpCFG G.reduceCFG B).toCFG.language ≤ KStar.kstar ({p B} : Language T))
    (hq : ∀ B ∈ G.activeNT,
      (rightPumpCFG G.reduceCFG B).toCFG.language ≤ KStar.kstar ({q B} : Language T)) :
    ∀ (fuel : ℕ) (A : NT), A ∈ G.activeNT → (strictBelow G.reduceCFG G.activeNT A).card < fuel →
      G.reduceCFG.langFrom A ≤ wordBoundedLang (wsOfNT G.reduceCFG G.activeNT p q fuel A) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ hlt; omega
  | succ fuel ih =>
    intro A hA hcard
    let R := G.reduceCFG
    let Act := G.activeNT
    let C := sccOf R Act A
    unfold wsOfNT
    dsimp only
    split_ifs with hbr
    · exact branching_scc_mem_wordBoundedLang G hA (hp A hA) hbr
    · let lowerLists : Finset (List (List T)) := (strictBelow R Act A).image (wsOfNT R Act p q fuel)
      let lowerBlock : List (List T) := (lowerLists.sort (· ≤ ·)).flatten
      let termBlock : List (List T) := (termsInSCC R C).sort (· ≤ ·)
      let maxLen : ℕ := (R.rules.filter fun r ↦ r.input ∈ C).sup fun r ↦ r.output.length
      let rhsBlock : List (List T) := (List.replicate maxLen (termBlock ++ lowerBlock)).flatten
      let pBlock : List (List T) := (C.image p).sort (· ≤ ·)
      let qBlock : List (List T) := (C.image q).sort (· ≤ ·)
      have hlower : ∀ B ∈ strictBelow R Act A, R.langFrom B ≤ wordBoundedLang lowerBlock := by
        intro B hB
        have hB_act : B ∈ Act := (Finset.mem_filter.1 hB).1
        have hB_strict : strictBelow R Act B ⊂ strictBelow R Act A := by
          rw [Finset.ssubset_iff_subset_ne]
          simp only [strictBelow, Finset.mem_filter, Relation.mem_reflTransGenFinset] at hB
          refine ⟨fun D hD ↦ ?_, fun hEq ↦ ?_⟩
          · simp only [strictBelow, Finset.mem_filter, Relation.mem_reflTransGenFinset] at hD ⊢
            refine ⟨hD.1, hB.2.1.trans hD.2.1, fun hDA ↦ hD.2.2 (hDA.trans hB.2.1)⟩
          · have hB_in : B ∈ strictBelow R Act B := hEq ▸ (Finset.mem_filter.2 ⟨hB.1, by
              simp [Relation.mem_reflTransGenFinset, hB.2.1, hB.2.2]⟩)
            simp only [strictBelow, Finset.mem_filter, Relation.mem_reflTransGenFinset] at hB_in
            exact hB_in.2.2 .refl
        have hB_card : (strictBelow G.reduceCFG G.activeNT B).card < fuel := by
          have hlt := Finset.card_lt_card hB_strict
          change (strictBelow G.reduceCFG G.activeNT B).card <
            (strictBelow G.reduceCFG G.activeNT A).card at hlt
          omega
        refine (ih B hB_act hB_card).trans ?_
        refine wordBoundedLang_le_of_mem_flatten ?_
        rw [Finset.mem_sort]
        exact Finset.mem_image_of_mem _ hB
      have hterm : ∀ a, [a] ∈ termsInSCC R C → [a] ∈ termBlock := fun a ha ↦
        (Finset.mem_sort (· ≤ ·)).2 ha
      have hlin : ∀ r ∈ R.rules, r.input ∈ C → countNTIn C r.output ≤ 1 := by
        intro r hr hrC
        by_contra hgt
        apply hbr
        simp only [isBranchingSCC, decide_eq_true_eq]
        exact ⟨r, hr, hrC, Nat.le_of_not_lt (fun hlt ↦ hgt (Nat.le_of_lt_succ hlt))⟩
      have hstep_rhs : ∀ r ∈ R.rules, r.input ∈ C → ∀ (s : List (Symbol T NT)),
          (∀ sym ∈ s, sym ∈ r.output) → s.length ≤ r.output.length →
          (∀ D, .nonterminal D ∈ s → D ∉ C) →
          ∀ w, R.toCFG.Derives s (w.map .terminal) → w ∈ wordBoundedLang rhsBlock := by
        intro r hr hrC s hs_sub hs_len hs_noC w hw
        have hmax : r.output.length ≤ maxLen :=
          Finset.le_sup (f := fun r : ContextFreeRule T NT ↦ r.output.length)
            (Finset.mem_filter.2 ⟨hr, hrC⟩)
        exact derives_rhs_mem_rhsBlock G rfl hlower hterm hr hrC hmax hs_sub hs_len hs_noC hw
      have hpC : ∀ X ∈ C, ∀ u : List T, (∃ v : List T, R.toCFG.Derives [.nonterminal X]
          (u.map .terminal ++ [.nonterminal X] ++ v.map .terminal)) →
          u ∈ wordBoundedLang pBlock := by
        intro X hXC u hu
        have hX_act : X ∈ Act := (Finset.mem_filter.1 hXC).1
        have hu_mem : u ∈ KStar.kstar ({p X} : Language T) := by
          refine hp X hX_act ?_
          change u ∈ (leftPumpCFG G.reduceCFG X).toCFG.language
          rw [FinCFG.mem_language_iff_mem_langFrom, leftPumpCFG_initial]
          exact (leftPumpCFG_langFrom_spine_iff G X X u).2 hu
        exact kstar_singleton_le_wordBoundedLang_of_mem
          ((Finset.mem_sort (· ≤ ·)).2 (Finset.mem_image_of_mem p hXC)) hu_mem
      have hqC : ∀ X ∈ C, ∀ v : List T, (∃ u : List T, R.toCFG.Derives [.nonterminal X]
          (u.map .terminal ++ [.nonterminal X] ++ v.map .terminal)) →
          v ∈ wordBoundedLang qBlock := by
        intro X hXC v hv
        have hX_act : X ∈ Act := (Finset.mem_filter.1 hXC).1
        have hv_mem : v ∈ KStar.kstar ({q X} : Language T) := by
          refine hq X hX_act ?_
          change v ∈ (rightPumpCFG G.reduceCFG X).toCFG.language
          rw [FinCFG.mem_language_iff_mem_langFrom, rightPumpCFG_initial]
          exact (rightPumpCFG_langFrom_spine_iff G X X v).2 hv
        exact kstar_singleton_le_wordBoundedLang_of_mem
          ((Finset.mem_sort (· ≤ ·)).2 (Finset.mem_image_of_mem q hXC)) hv_mem
      intro w hw
      change w ∈ G.reduceCFG.langFrom A at hw
      rw [FinCFG.mem_langFrom_iff, FinCFG.derives_iff_exists_derivesN] at hw
      rcases hw with ⟨n, hn⟩
      have hAC : A ∈ C := by
        simp only [C, sccOf, Finset.mem_filter, Relation.mem_reflTransGenFinset]
        exact ⟨hA, .refl, .refl⟩
      have hch := linearChain_of_derivesN R rhsBlock hlin hstep_rhs n A w hAC hn
      exact linearChain_mem_wordBoundedLang hpC hqC C.card C Finset.Subset.rfl le_rfl hch

/-! ### Effective Ginsburg–Spanier (1964) Theorem 5.2 -/

/-- **Ginsburg–Spanier (1964) Theorem 5.2 (constructive witness version)**: computably decides
whether `L(G)` is word-bounded, returning `some ws` with `L(G) ⊆ wordBoundedLang ws` when
word-bounded and `none` otherwise. -/
def decideWordBoundedWithWords (G : FinCFG T NT) : Option (List (List T)) :=
  if FinCFG.isEmptyCFG G then
    some []
  else
    let R := G.reduceCFG
    let Act := G.activeNT
    let pOpt : NT → Option (List T) := fun A ↦ findCyclicRoot (leftPumpCFG R A)
    let qOpt : NT → Option (List T) := fun A ↦ findCyclicRoot (rightPumpCFG R A)
    if decide (∀ A ∈ Act, (pOpt A).isSome ∧ (qOpt A).isSome) then
      some (wsOfNT R Act (fun A ↦ (pOpt A).getD []) (fun A ↦ (qOpt A).getD [])
        (Fintype.card NT + 1) G.initial)
    else
      none

/-- Computable Boolean decision procedure for word-boundedness of a CFG. -/
def decideWordBoundedCFG (G : FinCFG T NT) : Bool :=
  (decideWordBoundedWithWords G).isSome

/-- Soundness of `decideWordBoundedWithWords`: any returned word list bounds `L(G)`. -/
theorem decideWordBoundedWithWords_sound (G : FinCFG T NT) {ws : List (List T)}
    (h : decideWordBoundedWithWords G = some ws) :
    G.toCFG.language ≤ wordBoundedLang ws := by
  unfold decideWordBoundedWithWords at h
  by_cases hemp : FinCFG.isEmptyCFG G = true
  · simp only [hemp, ↓reduceIte, Option.some.injEq] at h
    subst h
    rw [(FinCFG.isEmptyCFG_eq_true_iff G).1 hemp]
    exact bot_le
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at h
    split_ifs at h with hall
    · simp only [Option.some.injEq] at h
      subst h
      simp only [decide_eq_true_eq] at hall
      have hprod : G.initial ∈ FinCFG.productiveNT G := by
        by_contra hnot
        refine hemp ((FinCFG.isEmptyCFG_eq_true_iff G).2 ?_)
        ext w
        simp only [Language.notMem_zero, iff_false]
        intro hw
        exact hnot ((FinCFG.mem_productiveNT_iff G G.initial).2
          ⟨w, (FinCFG.mem_language_iff_mem_langFrom G w).1 hw⟩)
      have hinit_act : G.initial ∈ G.activeNT :=
        Finset.mem_inter.2 ⟨(FinCFG.mem_reachableNT_iff _ _).2 .refl, hprod⟩
      have hp : ∀ B ∈ G.activeNT,
          (leftPumpCFG G.reduceCFG B).toCFG.language ≤
            KStar.kstar ({(findCyclicRoot (leftPumpCFG G.reduceCFG B)).getD []} : Language T) := by
        intro B hB
        rcases Option.isSome_iff_exists.1 (hall B hB).1 with ⟨w, hw⟩
        rw [hw, Option.getD_some]
        exact findCyclicRoot_sound _ hw
      have hq : ∀ B ∈ G.activeNT,
          (rightPumpCFG G.reduceCFG B).toCFG.language ≤
            KStar.kstar ({(findCyclicRoot (rightPumpCFG G.reduceCFG B)).getD []} : Language T) := by
        intro B hB
        rcases Option.isSome_iff_exists.1 (hall B hB).2 with ⟨w, hw⟩
        rw [hw, Option.getD_some]
        exact findCyclicRoot_sound _ hw
      have hcard : (strictBelow G.reduceCFG G.activeNT G.initial).card < Fintype.card NT + 1 :=
        Nat.lt_succ_of_le (Finset.card_le_univ _)
      have hle := wsOfNT_sound G _ _ hp hq (Fintype.card NT + 1) G.initial hinit_act hcard
      rw [← FinCFG.reduceCFG_language G]
      intro w hw
      exact hle ((FinCFG.mem_language_iff_mem_langFrom G.reduceCFG w).1 hw)

/-- Completeness of `decideWordBoundedWithWords`: if it returns `none`, then `L(G)` is NOT
word-bounded. -/
theorem decideWordBoundedWithWords_eq_none_imp_not (G : FinCFG T NT)
    (h : decideWordBoundedWithWords G = none) :
    ¬ IsWordBounded G.toCFG.language := by
  unfold decideWordBoundedWithWords at h
  by_cases hemp : FinCFG.isEmptyCFG G = true
  · simp [hemp] at h
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hall : decide (∀ A ∈ G.activeNT,
        (findCyclicRoot (leftPumpCFG G.reduceCFG A)).isSome ∧
        (findCyclicRoot (rightPumpCFG G.reduceCFG A)).isSome) = true
    · simp only [hall, ↓reduceIte] at h
      cases h
    · have hnot : ¬ ∀ A ∈ G.activeNT,
          (findCyclicRoot (leftPumpCFG G.reduceCFG A)).isSome ∧
          (findCyclicRoot (rightPumpCFG G.reduceCFG A)).isSome := by
        intro ha
        exact hall (decide_eq_true ha)
      push Not at hnot
      rcases hnot with ⟨A, hA, hbad⟩
      by_cases hp : (findCyclicRoot (leftPumpCFG G.reduceCFG A)).isSome
      · have hq_none : findCyclicRoot (rightPumpCFG G.reduceCFG A) = none :=
          Option.not_isSome_iff_eq_none.1 (hbad hp)
        rcases findCyclicRoot_none_exists_noncomm _ hq_none with ⟨v₀, v₁, hv₀, hv₁, hnc⟩
        exact not_isWordBounded_of_noncomm_rightPump G hA hv₀ hv₁ hnc
      · have hp_none : findCyclicRoot (leftPumpCFG G.reduceCFG A) = none :=
          Option.not_isSome_iff_eq_none.1 hp
        rcases findCyclicRoot_none_exists_noncomm _ hp_none with ⟨w₀, w₁, hw₀, hw₁, hnc⟩
        exact not_isWordBounded_of_noncomm_leftPump G hA hw₀ hw₁ hnc

/-- **Ginsburg–Spanier (1964) Theorem 5.2**: exact soundness and completeness of
`decideWordBoundedCFG`. -/
theorem decideWordBoundedCFG_eq_true_iff (G : FinCFG T NT) :
    decideWordBoundedCFG G = true ↔ IsWordBounded G.toCFG.language := by
  unfold decideWordBoundedCFG
  constructor
  · intro h
    rw [isWordBounded_iff]
    rcases Option.isSome_iff_exists.1 h with ⟨ws, hws⟩
    exact ⟨ws, decideWordBoundedWithWords_sound G hws⟩
  · intro hwb
    by_contra hnot
    have hnone : decideWordBoundedWithWords G = none :=
      Option.not_isSome_iff_eq_none.1 (by simpa using hnot)
    exact decideWordBoundedWithWords_eq_none_imp_not G hnone hwb

end SCC

end Papers.arxiv_2608_24259
