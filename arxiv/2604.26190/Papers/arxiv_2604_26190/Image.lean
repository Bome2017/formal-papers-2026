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

import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic

/-!
# Flashback: Image Characterisation

This module formalizes Section 6.5 and Appendix A.3 (`thm:image`, `app:image_proof`) of
Thomas Konstantinovsky and Gur Yaari, *Flashback: A Reversible Bilateral Run-Peeling Decomposition
of Strings* (`arXiv:2604.26190`).

## Main definitions

- `IsSingleRun`: predicate asserting that a string is a single non-empty constant run `a^m`.
- `IsOneOrTwoRuns`: predicate asserting that a string is one constant run `a^m` or two adjacent
  distinct runs `a^ℓ c^b` (`a ≠ c`).
- `IsValidTokenSeq`: explicit local characterization of valid Flashback token sequences of length
  `k ≥ 2` (conditions (1)--(3) of Theorem 6.9, `thm:image`), equipped with a computable
  `Decidable` instance.

## Main results

- `isSingleRun_iff_exists_replicate`, `isOneOrTwoRuns_iff_exists_runs`: explicit run-structure
  characterizations.
- `isValidTokenSeq_decompose`: necessity direction of Theorem 6.9 (`ℱ(s)` is valid for every
  non-empty `s`).
- `decompose_reverse_of_isValidTokenSeq`: sufficiency and right-inverse property
  `ℱ(ℱ⁻¹(T)) = T` for every valid token sequence `T` (Theorem 6.9, `thm:image`).
- `mem_range_decompose_iff`: **Theorem 6.9 (Valid token sequences, `thm:image`)** —
  `(∃ s, ℱ(s) = T) ↔ IsValidTokenSeq T` for every candidate sequence `T` of length `k ≥ 2`.
-/

public section

namespace Papers.arxiv_2604_26190

section ImageCharacterisation

variable {α : Type*} [DecidableEq α]

/-- Predicate asserting that a list is a single non-empty constant run `a^m` (`m ≥ 1`). -/
@[expose] def IsSingleRun {β : Type*} [DecidableEq β] (w : List β) : Prop :=
  w ≠ [] ∧ leadingRunLen w = w.length

instance instDecidableIsSingleRun {β : Type*} [DecidableEq β] (w : List β) :
    Decidable (IsSingleRun w) :=
  inferInstanceAs (Decidable (w ≠ [] ∧ leadingRunLen w = w.length))

/-- Predicate asserting that a list is either a single run `a^m` (`m ≥ 1`) or two adjacent
distinct runs `a^ℓ c^b` (`ℓ, b ≥ 1`, `a ≠ c`). -/
@[expose] def IsOneOrTwoRuns {β : Type*} [DecidableEq β] (w : List β) : Prop :=
  w ≠ [] ∧ numRuns w ≤ 2

instance instDecidableIsOneOrTwoRuns {β : Type*} [DecidableEq β] (w : List β) :
    Decidable (IsOneOrTwoRuns w) :=
  inferInstanceAs (Decidable (w ≠ [] ∧ numRuns w ≤ 2))

/-- Explicit equivalence between `IsSingleRun w` and `∃ a m, 1 ≤ m ∧ w = List.replicate m a`. -/
theorem isSingleRun_iff_exists_replicate {β : Type*} [DecidableEq β] {w : List β} :
    IsSingleRun w ↔ ∃ a m, 1 ≤ m ∧ w = List.replicate m a := by
  constructor
  · rintro ⟨hw, hℓ⟩
    exact ⟨w.head hw, w.length, List.length_pos_of_ne_nil hw,
      eq_replicate_of_leadingRunLen_eq_length hw hℓ⟩
  · rintro ⟨a, m, hm, rfl⟩
    refine ⟨?_, by simp⟩
    intro h
    have := congrArg List.length h
    simp at this; omega

/-- Explicit equivalence between `IsOneOrTwoRuns w` and being either `a^m` (`m ≥ 1`) or
`a^ℓ c^b` (`ℓ, b ≥ 1`, `a ≠ c`). -/
theorem isOneOrTwoRuns_iff_exists_runs {β : Type*} [DecidableEq β] {w : List β} :
    IsOneOrTwoRuns w ↔
      (∃ a m, 1 ≤ m ∧ w = List.replicate m a) ∨
      (∃ a c ℓ b, 1 ≤ ℓ ∧ 1 ≤ b ∧ a ≠ c ∧ w = List.replicate ℓ a ++ List.replicate b c) := by
  constructor
  · rintro ⟨hw, hle⟩
    have hvalid := isValidRle_rle w
    have hexp := expandRle_rle w
    simp only [numRuns_eq_length_rle] at hle
    match hR : rle w with
    | [] => exact absurd (rle_eq_nil_iff.mp hR) hw
    | [r] =>
      left
      rw [hR] at hvalid hexp
      exact ⟨r.symbol, r.len, hvalid.1 r (by simp), by simpa using hexp.symm⟩
    | [r₁, r₂] =>
      right
      rw [hR] at hvalid hexp
      exact ⟨r₁.symbol, r₂.symbol, r₁.len, r₂.len,
        hvalid.1 r₁ (by simp), hvalid.1 r₂ (by simp),
        (List.isChain_cons_cons.mp hvalid.2).1, by simpa using hexp.symm⟩
    | _ :: _ :: _ :: _ =>
      rw [hR] at hle; simp at hle
  · rintro (⟨a, m, hm, rfl⟩ | ⟨a, c, ℓ, b, hℓ, hb, hac, rfl⟩)
    · have hvalid : IsValidRle [⟨a, m⟩] := ⟨by simp [hm], List.IsChain.singleton _⟩
      have hexp : expandRle [⟨a, m⟩] = List.replicate m a := by simp
      refine ⟨fun h => by have := congrArg List.length h; simp at this; omega, ?_⟩
      simp only [numRuns_eq_length_rle]; rw [← hexp, rle_expandRle hvalid]; simp
    · have hvalid : IsValidRle [⟨a, ℓ⟩, ⟨c, b⟩] :=
        ⟨fun r hr => by
          rcases List.mem_cons.mp hr with rfl | hr'
          · exact hℓ
          · rcases List.mem_singleton.mp hr' with rfl; exact hb,
          List.isChain_cons_cons.mpr ⟨hac, List.IsChain.singleton _⟩⟩
      have hexp : expandRle [⟨a, ℓ⟩, ⟨c, b⟩] = List.replicate ℓ a ++ List.replicate b c := by
        simp
      refine ⟨fun h => by have := congrArg List.length h; simp at this; omega, ?_⟩
      simp only [numRuns_eq_length_rle]; rw [← hexp, rle_expandRle hvalid]; simp

/-- **Theorem 6.9 (Valid token sequence predicate, `thm:image`)**:
explicit local characterization of candidate token sequences `T` of length `k ≥ 2` with
`T[0] = (@$, 1)` and all non-sentinel characters in `Σ`:
(1) Token form for `1 ≤ d ≤ k - 2`,
(2) Terminal form for `d = k - 1`,
(3) Interior and boundary alternation (when `k ≥ 3`). -/
@[expose] def IsValidTokenSeq (T : List (BilateralToken (SentinelChar α))) : Prop :=
  2 ≤ T.length ∧
  T[0]? = some BilateralToken.sentinelNonTerminal ∧
  (∀ d, 1 ≤ d → d < T.length →
    ∀ c ∈ (T[d]?.getD ⟨[], 0⟩).symbols, c.isSym) ∧
  -- (1) Token form for non-terminal content depths 1 ≤ d ≤ k - 2
  (∀ d (hd1 : 1 ≤ d) (hd2 : d + 1 < T.length),
    let τ := T[d]'(by omega)
    1 ≤ τ.split ∧ τ.split < τ.symbols.length ∧
    IsSingleRun τ.front ∧ IsSingleRun τ.back) ∧
  -- (2) Terminal form for depth k - 1
  (∀ (hk : 1 ≤ T.length),
    let τ := T[T.length - 1]'(by omega)
    τ.isTerminal ∧ IsOneOrTwoRuns τ.symbols) ∧
  -- (3a) Interior alternation for 1 ≤ d ≤ k - 3
  (∀ d (hd1 : 1 ≤ d) (hd2 : d + 2 < T.length),
    (T[d + 1]'(by omega)).symbols.head? ≠ (T[d]'(by omega)).symbols.head? ∧
    (T[d + 1]'(by omega)).symbols.getLast? ≠ (T[d]'(by omega)).symbols.getLast?) ∧
  -- (3b) Boundary alternation when k ≥ 3
  (∀ (hk : 3 ≤ T.length),
    (T[T.length - 1]'(by omega)).symbols.head? ≠ (T[T.length - 2]'(by omega)).symbols.head? ∧
    (T[T.length - 1]'(by omega)).symbols.getLast? ≠ (T[T.length - 2]'(by omega)).symbols.getLast?)

instance instDecidableIsValidTokenSeq (T : List (BilateralToken (SentinelChar α))) :
    Decidable (IsValidTokenSeq T) := by
  unfold IsValidTokenSeq
  have hdec1 : Decidable (∀ d, 1 ≤ d → d < T.length →
      ∀ c ∈ (T[d]?.getD ⟨[], 0⟩).symbols, c.isSym) :=
    decidable_of_iff (∀ d ∈ List.range T.length, 1 ≤ d →
        ∀ c ∈ (T[d]?.getD ⟨[], 0⟩).symbols, c.isSym)
      (by simp only [List.mem_range]; constructor <;> intro h d h1 h2 <;> exact h d h2 h1)
  have hdec2 : Decidable (∀ d (hd1 : 1 ≤ d) (hd2 : d + 1 < T.length),
      let τ := T[d]'(by omega)
      1 ≤ τ.split ∧ τ.split < τ.symbols.length ∧
      IsSingleRun τ.front ∧ IsSingleRun τ.back) :=
    decidable_of_iff
      (∀ d : Fin T.length, 1 ≤ d.val → d.val + 1 < T.length →
        let τ := T[d.val]'d.isLt
        1 ≤ τ.split ∧ τ.split < τ.symbols.length ∧
        IsSingleRun τ.front ∧ IsSingleRun τ.back)
      ⟨fun h d h1 h2 => h ⟨d, by omega⟩ h1 h2, fun h d h1 h2 => h d.val h1 h2⟩
  have hdec3 : Decidable (∀ d (hd1 : 1 ≤ d) (hd2 : d + 2 < T.length),
      (T[d + 1]'(by omega)).symbols.head? ≠ (T[d]'(by omega)).symbols.head? ∧
      (T[d + 1]'(by omega)).symbols.getLast? ≠ (T[d]'(by omega)).symbols.getLast?) :=
    decidable_of_iff
      (∀ d : Fin T.length, 1 ≤ d.val → (h2 : d.val + 2 < T.length) →
        (T[d.val + 1]'(by omega)).symbols.head? ≠ (T[d.val]'d.isLt).symbols.head? ∧
        (T[d.val + 1]'(by omega)).symbols.getLast? ≠ (T[d.val]'d.isLt).symbols.getLast?)
      ⟨fun h d h1 h2 => h ⟨d, by omega⟩ h1 h2, fun h d h1 h2 => h d.val h1 h2⟩
  infer_instance

private theorem head?_replicate_of_pos {β : Type*} {m : ℕ} (hm : 1 ≤ m) (a : β) :
    (List.replicate m a).head? = some a := by
  cases m with
  | zero => omega
  | succ k => rw [List.replicate_succ, List.head?_cons]

private theorem getLast?_replicate_of_pos {β : Type*} {m : ℕ} (hm : 1 ≤ m) (a : β) :
    (List.replicate m a).getLast? = some a := by
  cases m with
  | zero => omega
  | succ k => simp [List.getLast?_replicate]

private theorem head?_replicate_append {β : Type*} {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (a b : β) :
    (List.replicate m₁ a ++ List.replicate m₂ b).head? = some a := by
  cases m₁ with
  | zero => omega
  | succ k => rw [List.replicate_succ, List.cons_append, List.head?_cons]

private theorem getLast?_replicate_append {β : Type*} {m₁ m₂ : ℕ} (hm₂ : 1 ≤ m₂) (a b : β) :
    (List.replicate m₁ a ++ List.replicate m₂ b).getLast? = some b := by
  have hne : List.replicate m₂ b ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  rw [List.getLast?_append_of_ne_nil _ hne, getLast?_replicate_of_pos hm₂]

/-- Necessity direction of Theorem 6.9 (`thm:image`): for every non-empty `s`, `decompose s`
satisfies `IsValidTokenSeq`. -/
theorem isValidTokenSeq_decompose {s : List α} (hs : s ≠ []) :
    IsValidTokenSeq (decompose s) := by
  have hlen := length_decompose_eq_one_add_ceil_half_numRuns hs
  have hrpos := numRuns_pos hs
  have hvalid := isValidRle_rle s
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [decompose_of_ne_nil hs]; rfl
  · intro d hd1 hd2 c hc
    rw [List.getElem?_eq_getElem hd2, Option.getD_some] at hc
    cases d with
    | zero => omega
    | succ i =>
      simp only [decompose_of_ne_nil hs, List.getElem_cons_succ, List.getElem_map,
        BilateralToken.mapSymbols_symbols, List.mem_map] at hc
      rcases hc with ⟨a, _, rfl⟩
      trivial
  · intro d hd1 hd2
    have hdlt : d < (numRuns s + 1) / 2 := by omega
    rw [decompose_content_token_eq hs hd1 hdlt]
    set rL := (rle s)[d - 1]'(by simp only [numRuns_eq_length_rle] at hdlt; omega)
    set rR := (rle s)[numRuns s - d]'(by simp only [numRuns_eq_length_rle] at hdlt ⊢; omega)
    have hLpos : 1 ≤ rL.len := hvalid.1 rL (List.getElem_mem _)
    have hRpos : 1 ≤ rR.len := hvalid.1 rR (List.getElem_mem _)
    simp only [BilateralToken.mapSymbols_mk, BilateralToken.front_eq_take,
      BilateralToken.back_eq_drop, List.map_append, List.map_replicate, List.length_append,
      List.length_replicate]
    rw [List.take_left' (by simp), List.drop_left' (by simp)]
    refine ⟨hLpos, by omega,
      isSingleRun_iff_exists_replicate.mpr ⟨.sym rL.symbol, rL.len, hLpos, rfl⟩,
      isSingleRun_iff_exists_replicate.mpr ⟨.sym rR.symbol, rR.len, hRpos, rfl⟩⟩
  · intro hk
    refine ⟨(isTerminal_iff_last_decompose s (by omega)).mpr rfl, ?_⟩
    rcases Nat.even_or_odd (numRuns s) with hev | hodd
    · rw [decompose_terminal_token_even hs hev]
      simp only [BilateralToken.mapSymbols_mk, List.map_append, List.map_replicate]
      apply isOneOrTwoRuns_iff_exists_runs.mpr
      right
      have h1 : 1 ≤ ((rle s)[numRuns s / 2 - 1]'(by
          simp only [numRuns_eq_length_rle] at hrpos ⊢; omega)).len :=
        hvalid.1 _ (List.getElem_mem _)
      have h2 : 1 ≤ ((rle s)[numRuns s / 2]'(by
          simp only [numRuns_eq_length_rle] at hrpos ⊢; omega)).len :=
        hvalid.1 _ (List.getElem_mem _)
      have hne : ((rle s)[numRuns s / 2 - 1]'(by
            simp only [numRuns_eq_length_rle] at hrpos ⊢; omega)).symbol ≠
          ((rle s)[numRuns s / 2]'(by
            simp only [numRuns_eq_length_rle] at hrpos ⊢; omega)).symbol := by
        rcases hev with ⟨m, hm⟩
        have hch := List.isChain_iff_getElem.mp hvalid.2 (numRuns s / 2 - 1)
          (by simp only [numRuns_eq_length_rle] at hm hrpos ⊢; omega)
        have hst : numRuns s / 2 - 1 + 1 = numRuns s / 2 := by
          simp only [numRuns_eq_length_rle] at hm hrpos ⊢; omega
        simpa only [hst] using hch
      exact ⟨_, _, _, _, h1, h2, fun h => hne (SentinelChar.sym.inj h), rfl⟩
    · rw [decompose_terminal_token_odd hs hodd]
      simp only [BilateralToken.mapSymbols_mk, List.map_replicate]
      apply isOneOrTwoRuns_iff_exists_runs.mpr
      left
      have h1 : 1 ≤ ((rle s)[numRuns s / 2]'(by
          simp only [numRuns_eq_length_rle] at hrpos ⊢; omega)).len :=
        hvalid.1 _ (List.getElem_mem _)
      exact ⟨_, _, h1, rfl⟩
  · intro d hd1 hd2
    have hlt1 : d < (numRuns s + 1) / 2 := by omega
    have hlt2 : d + 1 < (numRuns s + 1) / 2 := by omega
    rw [decompose_content_token_eq hs (by omega) hlt2,
      decompose_content_token_eq hs hd1 hlt1]
    simp only [BilateralToken.mapSymbols_mk, List.map_append, List.map_replicate]
    rw [head?_replicate_append (hvalid.1 _ (List.getElem_mem _)),
      head?_replicate_append (hvalid.1 _ (List.getElem_mem _)),
      getLast?_replicate_append (hvalid.1 _ (List.getElem_mem _)),
      getLast?_replicate_append (hvalid.1 _ (List.getElem_mem _))]
    constructor
    · intro heq
      have hsym := SentinelChar.sym.inj (Option.some.inj heq)
      have hch := List.isChain_iff_getElem.mp hvalid.2 (d - 1)
        (by simp only [numRuns_eq_length_rle] at hlt2; omega)
      have hst : d - 1 + 1 = d := by omega
      simp only [hst, Nat.add_sub_cancel] at hch hsym
      exact hch hsym.symm
    · intro heq
      have hsym := SentinelChar.sym.inj (Option.some.inj heq)
      have hch := List.isChain_iff_getElem.mp hvalid.2 (numRuns s - (d + 1))
        (by simp only [numRuns_eq_length_rle] at hlt2 ⊢; omega)
      have hst : numRuns s - (d + 1) + 1 = numRuns s - d := by omega
      simp only [hst] at hch
      exact hch hsym
  · intro hk
    have hlt_prev : (decompose s).length - 2 < (numRuns s + 1) / 2 := by omega
    have hge_prev : 1 ≤ (decompose s).length - 2 := by omega
    rw [decompose_content_token_eq hs hge_prev hlt_prev]
    rcases Nat.even_or_odd (numRuns s) with hev | hodd
    · rw [decompose_terminal_token_even hs hev]
      simp only [BilateralToken.mapSymbols_mk, List.map_append, List.map_replicate]
      rw [head?_replicate_append (hvalid.1 _ (List.getElem_mem _)),
        head?_replicate_append (hvalid.1 _ (List.getElem_mem _)),
        getLast?_replicate_append (hvalid.1 _ (List.getElem_mem _)),
        getLast?_replicate_append (hvalid.1 _ (List.getElem_mem _))]
      rcases hev with ⟨m, hm⟩
      have hidx1 : (decompose s).length - 2 - 1 = m - 2 := by omega
      have hidx2 : numRuns s / 2 - 1 = m - 1 := by omega
      have hidx3 : numRuns s / 2 = m := by omega
      have hidx4 : numRuns s - ((decompose s).length - 2) = m + 1 := by omega
      constructor
      · intro heq
        have hsym := SentinelChar.sym.inj (Option.some.inj heq)
        have hch := List.isChain_iff_getElem.mp hvalid.2 (m - 2)
          (by simp only [numRuns_eq_length_rle] at hm; omega)
        have hst : m - 2 + 1 = m - 1 := by omega
        simp only [hidx1, hidx2] at hsym
        simp only [hst] at hch
        exact hch hsym.symm
      · intro heq
        have hsym := SentinelChar.sym.inj (Option.some.inj heq)
        have hch := List.isChain_iff_getElem.mp hvalid.2 m
          (by simp only [numRuns_eq_length_rle] at hm hlen; omega)
        simp only [hidx3, hidx4] at hsym
        exact hch hsym
    · rw [decompose_terminal_token_odd hs hodd]
      simp only [BilateralToken.mapSymbols_mk, List.map_append, List.map_replicate]
      rw [head?_replicate_append (hvalid.1 _ (List.getElem_mem _)),
        getLast?_replicate_append (hvalid.1 _ (List.getElem_mem _)),
        head?_replicate_of_pos (hvalid.1 _ (List.getElem_mem _)),
        getLast?_replicate_of_pos (hvalid.1 _ (List.getElem_mem _))]
      rcases hodd with ⟨m, hm⟩
      have hidx1 : (decompose s).length - 2 - 1 = m - 1 := by omega
      have hidx2 : numRuns s / 2 = m := by omega
      have hidx4 : numRuns s - ((decompose s).length - 2) = m + 1 := by omega
      constructor
      · intro heq
        have hsym := SentinelChar.sym.inj (Option.some.inj heq)
        have hch := List.isChain_iff_getElem.mp hvalid.2 (m - 1)
          (by simp only [numRuns_eq_length_rle] at hm; omega)
        have hst : m - 1 + 1 = m := by omega
        simp only [hidx1, hidx2] at hsym
        simp only [hst] at hch
        exact hch hsym.symm
      · intro heq
        have hsym := SentinelChar.sym.inj (Option.some.inj heq)
        have hch := List.isChain_iff_getElem.mp hvalid.2 m
          (by simp only [numRuns_eq_length_rle] at hm hlen; omega)
        simp only [hidx2, hidx4] at hsym
        exact hch hsym

/-- Helper: reassembling a valid content token list `C` directly via induction on `C` yields
`peel (nest C) = C`. -/
private theorem peel_nest_of_valid_content (C : List (BilateralToken (SentinelChar α)))
    (hCne : C ≠ [])
    (hform : ∀ i (hi : i + 1 < C.length),
      let τ := C[i]'(by omega)
      1 ≤ τ.split ∧ τ.split < τ.symbols.length ∧
      IsSingleRun τ.front ∧ IsSingleRun τ.back)
    (hterm : (C[C.length - 1]'(by have := List.length_pos_of_ne_nil hCne; omega)).isTerminal ∧
      IsOneOrTwoRuns
        (C[C.length - 1]'(by have := List.length_pos_of_ne_nil hCne; omega)).symbols)
    (halt : ∀ i (hi : i + 1 < C.length),
      (C[i + 1]'hi).symbols.head? ≠ (C[i]'(by omega)).symbols.head? ∧
      (C[i + 1]'hi).symbols.getLast? ≠ (C[i]'(by omega)).symbols.getLast?) :
    peel (nest C) = C ∧
    (nest C).head? = (C[0]'(List.length_pos_of_ne_nil hCne)).symbols.head? ∧
    (nest C).getLast? = (C[0]'(List.length_pos_of_ne_nil hCne)).symbols.getLast? := by
  induction C with
  | nil => contradiction
  | cons τ rest ih =>
    cases rest with
    | nil =>
      simp only [List.length_singleton, Nat.sub_self, List.getElem_cons_zero] at hterm
      rcases hterm with ⟨htsp, h12⟩
      rw [nest_singleton]
      have hterm_eq : τ = ⟨τ.symbols, 0⟩ := BilateralToken.ext rfl htsp
      refine ⟨?_, rfl, rfl⟩
      rcases isOneOrTwoRuns_iff_exists_runs.mp h12 with
        ⟨a, m, hm, hsym⟩ | ⟨a, c, ℓ, b, hℓ, hb, hac, hsym⟩
      · rw [hsym,
          peel_of_leadingRunLen_eq
            (by intro h; have := congrArg List.length h; simp at this; omega) (by simp)]
        rw [← hsym, ← hterm_eq]
      · have hL : leadingRunLen (List.replicate ℓ a ++ List.replicate b c) = ℓ :=
          leadingRunLen_replicate_append (by omega) a (by
            intro x hx
            rw [head?_replicate_of_pos hb] at hx
            exact (Option.some.inj hx ▸ Ne.symm hac))
        have hR : trailingRunLen (List.replicate ℓ a ++ List.replicate b c) = b :=
          trailingRunLen_append_replicate (by omega) c (by
            intro x hx
            rw [getLast?_replicate_of_pos hℓ] at hx
            exact (Option.some.inj hx ▸ hac))
        rw [hsym, peel_of_two_runs (by simp [hL]; omega) (by simp [hL, hR])]
        rw [← hsym, ← hterm_eq]
    | cons τ' rest' =>
      have hrest_ne : τ' :: rest' ≠ [] := List.cons_ne_nil _ _
      have hform_rest : ∀ i (hi : i + 1 < (τ' :: rest').length),
          let τ₀ := (τ' :: rest')[i]'(by omega)
          1 ≤ τ₀.split ∧ τ₀.split < τ₀.symbols.length ∧
          IsSingleRun τ₀.front ∧ IsSingleRun τ₀.back := fun i hi =>
        hform (i + 1) (by simp only [List.length_cons] at hi ⊢; omega)
      have hterm_rest :
          ((τ' :: rest')[(τ' :: rest').length - 1]'(by simp)).isTerminal ∧
          IsOneOrTwoRuns ((τ' :: rest')[(τ' :: rest').length - 1]'(by simp)).symbols := by
        have hidx : (τ :: τ' :: rest').length - 1 = (τ' :: rest').length - 1 + 1 := by simp
        simp_rw [hidx, List.getElem_cons_succ] at hterm
        exact hterm
      have halt_rest : ∀ i (hi : i + 1 < (τ' :: rest').length),
          ((τ' :: rest')[i + 1]'hi).symbols.head? ≠
            ((τ' :: rest')[i]'(by omega)).symbols.head? ∧
          ((τ' :: rest')[i + 1]'hi).symbols.getLast? ≠
            ((τ' :: rest')[i]'(by omega)).symbols.getLast? := fun i hi =>
        halt (i + 1) (by simp only [List.length_cons] at hi ⊢; omega)
      obtain ⟨hpeel_rest, hhead_rest, hlast_rest⟩ := ih hrest_ne hform_rest hterm_rest halt_rest
      have hτ_form := hform 0 (by simp)
      simp only [List.getElem_cons_zero] at hτ_form
      rcases hτ_form with ⟨hsp1, hsplt, hfr, hbk⟩
      obtain ⟨a, p, hp, hfr_eq⟩ := isSingleRun_iff_exists_replicate.mp hfr
      obtain ⟨c, q, hq, hbk_eq⟩ := isSingleRun_iff_exists_replicate.mp hbk
      have hp_eq : p = τ.split := by
        have := congrArg List.length hfr_eq
        simp only [BilateralToken.front_eq_take, List.length_take, List.length_replicate] at this
        omega
      subst hp_eq
      have hτ_head : τ.symbols.head? = some a := by
        rw [← τ.front_append_back, hfr_eq, hbk_eq, head?_replicate_append hp]
      have hτ_last : τ.symbols.getLast? = some c := by
        rw [← τ.front_append_back, hfr_eq, hbk_eq, getLast?_replicate_append hq]
      have halt0 := halt 0 (by simp)
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at halt0
      have hnest_ne : nest (τ' :: rest') ≠ [] := by
        intro h
        have := congrArg List.length hpeel_rest
        rw [h, peel_nil] at this
        simp at this
      have hmid_head_ne : ∀ b, (nest (τ' :: rest')).head? = some b → b ≠ a := by
        intro b hb
        rw [hhead_rest] at hb
        intro hba
        subst hba
        exact halt0.1 (hb.trans hτ_head.symm)
      have hmid_last_ne : ∀ b, (nest (τ' :: rest')).getLast? = some b → b ≠ c := by
        intro b hb
        rw [hlast_rest] at hb
        intro hbc
        subst hbc
        exact halt0.2 (hb.trans hτ_last.symm)
      rw [nest_cons_cons, hfr_eq, hbk_eq]
      have hL : leadingRunLen (List.replicate τ.split a ++ nest (τ' :: rest') ++
          List.replicate q c) = τ.split := by
        rw [List.append_assoc]
        apply leadingRunLen_replicate_append (by omega) a
        intro b hb
        rw [List.head?_append_of_ne_nil _ hnest_ne] at hb
        exact hmid_head_ne b hb
      have hR : trailingRunLen (List.replicate τ.split a ++ nest (τ' :: rest') ++
          List.replicate q c) = q := by
        apply trailingRunLen_append_replicate (by omega) c
        intro b hb
        rw [List.getLast?_append_of_ne_nil _ hnest_ne] at hb
        exact hmid_last_ne b hb
      have hnest_pos : 0 < (nest (τ' :: rest')).length := List.length_pos_of_ne_nil hnest_ne
      have hlen_all : (List.replicate τ.split a ++ nest (τ' :: rest') ++
          List.replicate q c).length = τ.split + (nest (τ' :: rest')).length + q := by
        simp [Nat.add_assoc]
      have hpeel_step : peel (List.replicate τ.split a ++ nest (τ' :: rest') ++
          List.replicate q c) = τ :: τ' :: rest' := by
        rw [peel_of_three_or_more_runs (by omega), hL, hR, hlen_all]
        have htake : (List.replicate τ.split a ++ nest (τ' :: rest') ++
            List.replicate q c).take τ.split = τ.front := by
          rw [List.append_assoc, List.take_left' (by simp), hfr_eq]
        have hdrop : (List.replicate τ.split a ++ nest (τ' :: rest') ++
            List.replicate q c).drop (τ.split + (nest (τ' :: rest')).length + q - q) = τ.back := by
          have hsub : τ.split + (nest (τ' :: rest')).length + q - q =
              (List.replicate τ.split a ++ nest (τ' :: rest')).length := by simp
          rw [hsub, List.drop_left, hbk_eq]
        have hmid_sl : ((List.replicate τ.split a ++ nest (τ' :: rest') ++
            List.replicate q c).drop τ.split).take
            (τ.split + (nest (τ' :: rest')).length + q - τ.split - q) = nest (τ' :: rest') := by
          rw [List.append_assoc, List.drop_left' (by simp)]
          have hsub : τ.split + (nest (τ' :: rest')).length + q - τ.split - q =
              (nest (τ' :: rest')).length := by omega
          rw [hsub, List.take_left]
        rw [htake, hdrop, hmid_sl, τ.front_append_back, hpeel_rest]
      refine ⟨hpeel_step, ?_, ?_⟩
      · simp only [List.getElem_cons_zero, hτ_head]
        rw [List.append_assoc, List.head?_append_of_ne_nil _ (by
          intro h; have := congrArg List.length h; simp at this; omega),
          head?_replicate_of_pos hp]
      · simp only [List.getElem_cons_zero, hτ_last]
        rw [List.getLast?_append_of_ne_nil _ (by
          intro h; have := congrArg List.length h; simp at this; omega),
          getLast?_replicate_of_pos hq]

/-- **Theorem 6.9 (Right-inverse property, `thm:image`)**:
for every valid token sequence `T` (`IsValidTokenSeq T`), `ℱ(ℱ⁻¹(T)) = T`. -/
theorem decompose_reverse_of_isValidTokenSeq
    {T : List (BilateralToken (SentinelChar α))} (hT : IsValidTokenSeq T) :
    decompose (reverse T) = T := by
  rcases hT with ⟨hlen2, hhead0, hsyms, hform, hterm, hint, hbd⟩
  match T with
  | [] => simp at hlen2
  | [_] => simp at hlen2
  | τ₀ :: τ₁ :: rest =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hhead0
    subst hhead0
    set C := τ₁ :: rest with hC_def
    have hC_ne : C ≠ [] := List.cons_ne_nil _ _
    have hC_len : (BilateralToken.sentinelNonTerminal :: C).length = C.length + 1 := rfl
    have hC_form : ∀ i (hi : i + 1 < C.length),
        let τ := C[i]'(by omega)
        1 ≤ τ.split ∧ τ.split < τ.symbols.length ∧
        IsSingleRun τ.front ∧ IsSingleRun τ.back := fun i hi => by
      have h := hform (i + 1) (by omega) (by rw [hC_len]; omega)
      simpa only [List.getElem_cons_succ, hC_def] using h
    have hC_term :
        (C[C.length - 1]'(by have := List.length_pos_of_ne_nil hC_ne; omega)).isTerminal ∧
        IsOneOrTwoRuns
          (C[C.length - 1]'(by have := List.length_pos_of_ne_nil hC_ne; omega)).symbols := by
      have h := hterm (by simp)
      simpa only [List.length_cons, Nat.add_sub_cancel,
        show C.length = C.length - 1 + 1 by simp [hC_def],
        List.getElem_cons_succ, hC_def] using h
    have hC_alt : ∀ i (hi : i + 1 < C.length),
        (C[i + 1]'hi).symbols.head? ≠ (C[i]'(by omega)).symbols.head? ∧
        (C[i + 1]'hi).symbols.getLast? ≠ (C[i]'(by omega)).symbols.getLast? := by
      intro i hi
      by_cases hlast : i + 2 < C.length
      · have h := hint (i + 1) (by omega) (by rw [hC_len]; omega)
        simpa only [List.getElem_cons_succ, hC_def] using h
      · have hlen3 : 3 ≤ (BilateralToken.sentinelNonTerminal :: C).length := by
          rw [hC_len]; omega
        have h := hbd hlen3
        have hi_eq1 : (BilateralToken.sentinelNonTerminal :: C).length - 1 = i + 1 + 1 := by
          rw [hC_len]; omega
        have hi_eq2 : (BilateralToken.sentinelNonTerminal :: C).length - 2 = i + 1 := by
          rw [hC_len]; omega
        simp only [hi_eq1, hi_eq2, List.getElem_cons_succ] at h
        exact h
    obtain ⟨hpeel_C, _, _⟩ := peel_nest_of_valid_content C hC_ne hC_form hC_term hC_alt
    have hnest_T : nest (BilateralToken.sentinelNonTerminal :: C) =
        SentinelChar.left :: nest C ++ [SentinelChar.right] := by
      rw [hC_def, nest_cons_cons]
      simp
    have hstrip : stripSentinels (nest (BilateralToken.sentinelNonTerminal :: C)) = nest C := by
      rw [hnest_T]
      simp
    have hC_syms : ∀ c ∈ nest C, c.isSym := by
      intro c hc
      have hmem_flat : c ∈ C.flatMap BilateralToken.symbols := by
        have hmult := multiset_symbols_peel (nest C)
        rw [hpeel_C] at hmult
        exact Multiset.mem_coe.mp (hmult ▸ Multiset.mem_coe.mpr hc)
      rw [List.mem_flatMap] at hmem_flat
      rcases hmem_flat with ⟨τ, hτ_mem, hc_τ⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ_mem
      have h := hsyms (i + 1) (by omega) (by rw [hC_len]; omega)
      rw [List.getElem?_eq_getElem (by rw [hC_len]; omega),
        Option.getD_some, List.getElem_cons_succ] at h
      exact h c hc_τ
    have hrev_map : (reverse (BilateralToken.sentinelNonTerminal :: C)).map SentinelChar.sym =
        nest C := by
      rw [reverse_eq_filterMap_stripSentinels_nest, hstrip]
      exact SentinelChar.map_sym_filterMap_toOption hC_syms
    have hrev_ne : reverse (BilateralToken.sentinelNonTerminal :: C) ≠ [] := by
      intro hemp
      rw [hemp, List.map_nil] at hrev_map
      have := congrArg List.length hpeel_C
      rw [← hrev_map, peel_nil] at this
      simp [hC_def] at this
    rw [decompose_of_ne_nil hrev_ne]
    congr 1
    have hinj : Function.Injective (SentinelChar.sym (α := α)) :=
      fun _ _ h => SentinelChar.sym.inj h
    rw [← peel_map_injective hinj, hrev_map, hpeel_C]

/-- **Theorem 6.9 (Image characterisation, `thm:image`)**:
for any candidate token sequence `T` with `2 ≤ T.length`, `T` lies in the image of `ℱ`
(`∃ s : List α, decompose s = T`) if and only if `IsValidTokenSeq T`. -/
theorem mem_range_decompose_iff {T : List (BilateralToken (SentinelChar α))}
    (hlen : 2 ≤ T.length) :
    (∃ s : List α, decompose s = T) ↔ IsValidTokenSeq T := by
  constructor
  · rintro ⟨s, rfl⟩
    have hs : s ≠ [] := by
      intro h; subst h; simp at hlen
    exact isValidTokenSeq_decompose hs
  · intro hT
    exact ⟨reverse T, decompose_reverse_of_isValidTokenSeq hT⟩

end ImageCharacterisation

end Papers.arxiv_2604_26190

end
