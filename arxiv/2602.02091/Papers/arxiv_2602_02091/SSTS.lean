module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Dudenhefner, "Mechanized
   Undecidability of Higher-order beta-Matching (Extended Version)", arXiv:2602.02091,
   https://arxiv.org/abs/2602.02091. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.Primrec.List
public import Mathlib.Logic.Relation

/-!
# Simple Semi-Thue Systems and Problem $\mathbf{0}^+ \Rightarrow^* \mathbf{1}^+$

This module formalizes simple semi-Thue systems (Definition `def:ssts`), the rewriting problem
$\mathbf{0}^+ \Rightarrow^* \mathbf{1}^+$ (Problem `prb:ssts01`), and the positive and negative
examples (Examples `xmp:ssts` and `xmp:neg-ssts`) from Andrej Dudenhefner, *Mechanized
Undecidability of Higher-order beta-Matching (Extended Version)* (`arXiv:2602.02091`).

## Main definitions

* `Papers.arxiv_2602_02091.SSTSRule`: a rewrite rule $ab \Rightarrow cd$ over $\mathbb{N}$.
* `Papers.arxiv_2602_02091.SSTS`: a finite list of simple semi-Thue rewrite rules.
* `Papers.arxiv_2602_02091.SSTSStep`: single-step rewriting $\Rightarrow_{\mathfrak{R}}$.
* `Papers.arxiv_2602_02091.SSTSRewrites`: multi-step rewriting $\Rightarrow_{\mathfrak{R}}^*$.
* `Papers.arxiv_2602_02091.SSTS01`: Problem $\mathbf{0}^+ \Rightarrow^* \mathbf{1}^+$.
* `Papers.arxiv_2602_02091.maxSymbol`: upper bound $K \ge 1$ on all symbols in a system.

## Main results

* `Papers.arxiv_2602_02091.ssts01_iff_exists_succ`: equivalence with
  $\exists n \in \mathbb{N},\; \mathbf{0}^{n+1} \Rightarrow_{\mathfrak{R}}^* \mathbf{1}^{n+1}$.
* `Papers.arxiv_2602_02091.ssts01_iff_exists_pos_succ`: equivalence with words of length $m + 1$
  for $m > 0$.
* `Papers.arxiv_2602_02091.ssts01_exampleSSTS`,
  `Papers.arxiv_2602_02091.not_ssts01_exampleNegSSTS`: concrete positive and negative instances
  (Examples `xmp:ssts` and `xmp:neg-ssts`).
-/

public section

namespace Papers.arxiv_2602_02091

/-- A rewrite rule `a b ⇒ c d` in a simple semi-Thue system over `ℕ` (Definition `def:ssts`). -/
@[ext]
public structure SSTSRule where
  /-- First left-hand symbol. -/
  a : ℕ
  /-- Second left-hand symbol. -/
  b : ℕ
  /-- First right-hand symbol. -/
  c : ℕ
  /-- Second right-hand symbol. -/
  d : ℕ
  deriving DecidableEq, Repr

/-- Equivalence between `SSTSRule` and `(ℕ × ℕ) × (ℕ × ℕ)` for primitive recursive encoding. -/
@[expose] def SSTSRule.equivProd : SSTSRule ≃ (ℕ × ℕ) × (ℕ × ℕ) where
  toFun r := ((r.a, r.b), (r.c, r.d))
  invFun p := ⟨p.1.1, p.1.2, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable SSTSRule := Primcodable.ofEquiv _ SSTSRule.equivProd

/-- A simple semi-Thue system is a finite list of rules of shape `a b ⇒ c d`
(Definition `def:ssts`). -/
public abbrev SSTS := List SSTSRule

/-- Single-step rewriting `u ⇒_R v` in a simple semi-Thue system `R`. -/
@[expose] def SSTSStep (R : SSTS) (u v : List ℕ) : Prop :=
  ∃ r ∈ R, ∃ p s : List ℕ, u = p ++ [r.a, r.b] ++ s ∧ v = p ++ [r.c, r.d] ++ s

/-- Reflexive-transitive closure `u ⇒_R^* v` of simple semi-Thue rewriting. -/
public abbrev SSTSRewrites (R : SSTS) : List ℕ → List ℕ → Prop :=
  Relation.ReflTransGen (SSTSStep R)

/-- Problem `0^+ ⇒^* 1^+` (Problem `prb:ssts01`): whether `0^n ⇒_R^* 1^n` for some `n > 0`. -/
@[expose] def SSTS01 (R : SSTS) : Prop :=
  ∃ n : ℕ, 0 < n ∧ SSTSRewrites R (List.replicate n 0) (List.replicate n 1)

/-- Maximum symbol appearing in a single rule. -/
@[expose] def SSTSRule.maxSym (r : SSTSRule) : ℕ :=
  max (max r.a r.b) (max r.c r.d)

@[simp] theorem SSTSRule.maxSym_mk (a b c d : ℕ) :
    (SSTSRule.mk a b c d).maxSym = max (max a b) (max c d) := rfl

/-- Upper bound `K ≥ 1` on all symbols occurring in a simple semi-Thue system `R`. -/
@[expose] def maxSymbol : SSTS → ℕ
  | [] => 1
  | r :: R => max r.maxSym (maxSymbol R)

@[simp] theorem maxSymbol_nil : maxSymbol [] = 1 := rfl
@[simp] theorem maxSymbol_cons (r : SSTSRule) (R : SSTS) :
    maxSymbol (r :: R) = max r.maxSym (maxSymbol R) := rfl

/-- `maxSymbol R` is always at least `1` (so `{0, 1}` is contained in `{0, ..., maxSymbol R}`). -/
theorem one_le_maxSymbol (R : SSTS) : 1 ≤ maxSymbol R := by
  induction R with
  | nil => exact le_rfl
  | cons r R ih => exact le_trans ih (le_max_right _ _)

/-- Every symbol of every rule in `R` is bounded by `maxSymbol R`. -/
theorem le_maxSymbol_of_mem {R : SSTS} {r : SSTSRule} (hr : r ∈ R) :
    r.a ≤ maxSymbol R ∧ r.b ≤ maxSymbol R ∧ r.c ≤ maxSymbol R ∧ r.d ≤ maxSymbol R := by
  induction R with
  | nil => cases hr
  | cons r' R ih =>
    simp only [List.mem_cons] at hr
    rcases hr with rfl | hr
    · have h1 : r.a ≤ r.maxSym := le_trans (le_max_left _ _) (le_max_left _ _)
      have h2 : r.b ≤ r.maxSym := le_trans (le_max_right _ _) (le_max_left _ _)
      have h3 : r.c ≤ r.maxSym := le_trans (le_max_left _ _) (le_max_right _ _)
      have h4 : r.d ≤ r.maxSym := le_trans (le_max_right _ _) (le_max_right _ _)
      exact ⟨le_trans h1 (le_max_left _ _), le_trans h2 (le_max_left _ _),
        le_trans h3 (le_max_left _ _), le_trans h4 (le_max_left _ _)⟩
    · obtain ⟨ha, hb, hc, hd⟩ := ih hr
      exact ⟨le_trans ha (le_max_right _ _), le_trans hb (le_max_right _ _),
        le_trans hc (le_max_right _ _), le_trans hd (le_max_right _ _)⟩

/-- `SSTSRule.mk` is primitive recursive. -/
theorem primrec_sstsRule_mk :
    Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦ SSTSRule.mk p.1.1 p.1.2 p.2.1 p.2.2) := by
  exact (Primrec.of_equiv_symm (e := SSTSRule.equivProd)).of_eq fun _ ↦ rfl

/-- Accessors on `SSTSRule` are primitive recursive. -/
theorem primrec_sstsRule_a : Primrec SSTSRule.a :=
  (Primrec.fst.comp (Primrec.fst.comp (Primrec.of_equiv (e := SSTSRule.equivProd)))).of_eq
    fun _ ↦ rfl

/-- Second left-hand symbol projection is primitive recursive. -/
theorem primrec_sstsRule_b : Primrec SSTSRule.b :=
  (Primrec.snd.comp (Primrec.fst.comp (Primrec.of_equiv (e := SSTSRule.equivProd)))).of_eq
    fun _ ↦ rfl

/-- First right-hand symbol projection is primitive recursive. -/
theorem primrec_sstsRule_c : Primrec SSTSRule.c :=
  (Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv (e := SSTSRule.equivProd)))).of_eq
    fun _ ↦ rfl

/-- Second right-hand symbol projection is primitive recursive. -/
theorem primrec_sstsRule_d : Primrec SSTSRule.d :=
  (Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (e := SSTSRule.equivProd)))).of_eq
    fun _ ↦ rfl

private theorem primrec_max : Primrec₂ (max : ℕ → ℕ → ℕ) := by
  have hle : PrimrecRel (· ≤ · : ℕ → ℕ → Prop) := Primrec.nat_le
  exact (Primrec.ite hle Primrec.snd Primrec.fst).of_eq fun ⟨a, b⟩ ↦ by
    dsimp only
    split_ifs with h
    · exact (max_eq_right h).symm
    · exact (max_eq_left (le_of_not_ge h)).symm

/-- `SSTSRule.maxSym` is primitive recursive. -/
theorem primrec_sstsRule_maxSym : Primrec SSTSRule.maxSym :=
  primrec_max.comp
    (primrec_max.comp primrec_sstsRule_a primrec_sstsRule_b)
    (primrec_max.comp primrec_sstsRule_c primrec_sstsRule_d)

/-- `maxSymbol` is primitive recursive. -/
theorem primrec_maxSymbol : Primrec maxSymbol := by
  have hstep : Primrec₂ (fun (_ : SSTS) (p : SSTSRule × SSTS × ℕ) ↦ max p.1.maxSym p.2.2) :=
    primrec_max.comp
      (primrec_sstsRule_maxSym.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hrec := Primrec.list_rec (Primrec.id (α := SSTS)) (Primrec.const 1) hstep
  refine hrec.of_eq fun R ↦ ?_
  induction R with
  | nil => rfl
  | cons r R ih => exact congrArg (max r.maxSym) ih

/-- A single simple semi-Thue step preserves word length. -/
theorem SSTSStep.length_eq {R : SSTS} {u v : List ℕ} (h : SSTSStep R u v) :
    u.length = v.length := by
  obtain ⟨_, _, p, s, rfl, rfl⟩ := h
  simp

/-- Multi-step simple semi-Thue rewriting preserves word length. -/
theorem SSTSRewrites.length_eq {R : SSTS} {u v : List ℕ} (h : SSTSRewrites R u v) :
    u.length = v.length := by
  induction h with
  | refl => rfl
  | tail _ step ih => exact ih.trans step.length_eq

/-- Left context closure for a single simple semi-Thue step. -/
theorem SSTSStep.append_left {R : SSTS} {u v : List ℕ} (w : List ℕ) (h : SSTSStep R u v) :
    SSTSStep R (w ++ u) (w ++ v) := by
  obtain ⟨r, hr, p, s, rfl, rfl⟩ := h
  exact ⟨r, hr, w ++ p, s, by simp [List.append_assoc], by simp [List.append_assoc]⟩

/-- Right context closure for a single simple semi-Thue step. -/
theorem SSTSStep.append_right {R : SSTS} {u v : List ℕ} (w : List ℕ) (h : SSTSStep R u v) :
    SSTSStep R (u ++ w) (v ++ w) := by
  obtain ⟨r, hr, p, s, rfl, rfl⟩ := h
  exact ⟨r, hr, p, s ++ w, by simp [List.append_assoc], by simp [List.append_assoc]⟩

/-- Left context closure for multi-step simple semi-Thue rewriting. -/
theorem SSTSRewrites.append_left {R : SSTS} {u v : List ℕ} (w : List ℕ) (h : SSTSRewrites R u v) :
    SSTSRewrites R (w ++ u) (w ++ v) := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail (step.append_left w)

/-- Right context closure for multi-step simple semi-Thue rewriting. -/
theorem SSTSRewrites.append_right {R : SSTS} {u v : List ℕ} (w : List ℕ)
    (h : SSTSRewrites R u v) : SSTSRewrites R (u ++ w) (v ++ w) := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail (step.append_right w)

/-- Monotonicity of rewriting with respect to rule-set inclusion. -/
theorem SSTSRewrites.mono {R₁ R₂ : SSTS} (hsub : ∀ r ∈ R₁, r ∈ R₂) {u v : List ℕ}
    (h : SSTSRewrites R₁ u v) : SSTSRewrites R₂ u v :=
  Relation.ReflTransGen.mono
    (fun _ _ ⟨r, hr, p, s, hu, hv⟩ ↦ ⟨r, hsub r hr, p, s, hu, hv⟩) u v h

/-- No rule applies to a word of length at most `1`. -/
theorem not_sstsStep_of_length_le_one {R : SSTS} {u v : List ℕ} (hu : u.length ≤ 1) :
    ¬ SSTSStep R u v := by
  rintro ⟨_, _, p, s, rfl, _⟩
  simp only [List.length_append, List.length_cons, List.length_nil] at hu
  omega

/-- Rewriting from a singleton word must be reflexive. -/
theorem eq_of_sstsRewrites_singleton {R : SSTS} {a : ℕ} {v : List ℕ}
    (h : SSTSRewrites R [a] v) : [a] = v := by
  cases h using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | head step _ => exact absurd step (not_sstsStep_of_length_le_one (by simp))

/-- Problem `0^+ ⇒^* 1^+` is equivalent to `∃ n, 0^{n+1} ⇒_R^* 1^{n+1}`. -/
theorem ssts01_iff_exists_succ (R : SSTS) :
    SSTS01 R ↔ ∃ n : ℕ, SSTSRewrites R (List.replicate (n + 1) 0) (List.replicate (n + 1) 1) := by
  constructor
  · rintro ⟨n, hn, h⟩
    cases n with
    | zero => omega
    | succ k => exact ⟨k, h⟩
  · rintro ⟨n, h⟩
    exact ⟨n + 1, Nat.succ_pos n, h⟩

/-- Problem `0^+ ⇒^* 1^+` is equivalent to `∃ m > 0, 0^{m+1} ⇒_R^* 1^{m+1}` (length at least `2`),
because no rule applies to the length-1 word `[0]`. -/
theorem ssts01_iff_exists_pos_succ (R : SSTS) :
    SSTS01 R ↔
      ∃ m : ℕ, 0 < m ∧ SSTSRewrites R (List.replicate (m + 1) 0) (List.replicate (m + 1) 1) := by
  rw [ssts01_iff_exists_succ]
  constructor
  · rintro ⟨n, h⟩
    cases n with
    | zero =>
      have heq := eq_of_sstsRewrites_singleton h
      simp at heq
    | succ k => exact ⟨k + 1, Nat.succ_pos k, h⟩
  · rintro ⟨m, _, h⟩
    exact ⟨m, h⟩

/-- Single-step characterization by index `j < u.length - 1`. -/
theorem sstsStep_iff_index {R : SSTS} {u v : List ℕ} :
    SSTSStep R u v ↔
      u.length = v.length ∧ ∃ r ∈ R, ∃ j : ℕ, j + 1 < u.length ∧
        u[j]? = some r.a ∧ u[j + 1]? = some r.b ∧
        v[j]? = some r.c ∧ v[j + 1]? = some r.d ∧
        ∀ i : ℕ, i ≠ j → i ≠ j + 1 → u[i]? = v[i]? := by
  constructor
  · intro h
    obtain ⟨r, hr, p, s, rfl, rfl⟩ := h
    refine ⟨by simp, r, hr, p.length, by simp, ?_, ?_, ?_, ?_, ?_⟩
    · simp
    · rw [List.append_assoc, List.getElem?_append_right (by omega)]
      simp
    · simp
    · rw [List.append_assoc, List.getElem?_append_right (by omega)]
      simp
    · intro i hi1 hi2
      by_cases hlt : i < p.length
      · rw [List.append_assoc, List.append_assoc,
          List.getElem?_append_left hlt, List.getElem?_append_left hlt]
      · have hge : p.length + 2 ≤ i := by omega
        have hlen1 : (p ++ [r.a, r.b]).length ≤ i := by simp; omega
        have hlen2 : (p ++ [r.c, r.d]).length ≤ i := by simp; omega
        rw [List.getElem?_append_right hlen1, List.getElem?_append_right hlen2]
        simp
  · rintro ⟨hlen, r, hr, j, hj, hua, hub, hvc, hvd, hrest⟩
    refine ⟨r, hr, u.take j, u.drop (j + 2), ?_, ?_⟩
    · apply List.ext_getElem?
      intro i
      have htake : (u.take j).length = j := by simp; omega
      by_cases h1 : i < j
      · rw [List.append_assoc, List.getElem?_append_left (by omega),
          List.getElem?_take_of_lt h1]
      · by_cases h2 : i = j
        · subst h2
          rw [List.append_assoc, List.getElem?_append_right (by omega), htake]
          simp [hua]
        · by_cases h3 : i = j + 1
          · subst h3
            rw [List.append_assoc, List.getElem?_append_right (by omega), htake]
            simp [hub]
          · rw [List.append_assoc, List.getElem?_append_right (by omega), htake]
            have hsub : i - j = (i - (j + 2)) + 2 := by omega
            rw [hsub]
            simp only [List.cons_append, List.getElem?_cons_succ, List.nil_append,
              List.getElem?_drop]
            congr 1
            omega
    · apply List.ext_getElem?
      intro i
      have htake : (u.take j).length = j := by simp; omega
      by_cases h1 : i < j
      · rw [List.append_assoc, List.getElem?_append_left (by omega),
          List.getElem?_take_of_lt h1, hrest i (by omega) (by omega)]
      · by_cases h2 : i = j
        · subst h2
          rw [List.append_assoc, List.getElem?_append_right (by omega), htake]
          simp [hvc]
        · by_cases h3 : i = j + 1
          · subst h3
            rw [List.append_assoc, List.getElem?_append_right (by omega), htake]
            simp [hvd]
          · rw [List.append_assoc, List.getElem?_append_right (by omega), htake]
            have hsub : i - j = (i - (j + 2)) + 2 := by omega
            rw [hsub]
            simp only [List.cons_append, List.getElem?_cons_succ, List.nil_append,
              List.getElem?_drop]
            have hidx : j + 2 + (i - (j + 2)) = i := by omega
            rw [hidx, hrest i (by omega) (by omega)]

/-! ### Examples from Section 2 -/

/-- The positive simple semi-Thue system from Example `xmp:ssts`:
`{00 ⇒ 22, 02 ⇒ 11, 20 ⇒ 11}`. -/
@[expose] def exampleSSTS : SSTS :=
  [⟨0, 0, 2, 2⟩, ⟨0, 2, 1, 1⟩, ⟨2, 0, 1, 1⟩]

/-- Example `xmp:ssts`: `0000 ⇒ 0220 ⇒ 1120 ⇒ 1111`, hence `SSTS01 exampleSSTS` holds. -/
theorem ssts01_exampleSSTS : SSTS01 exampleSSTS := by
  refine ⟨4, by omega, ?_⟩
  have s1 : SSTSStep exampleSSTS [0, 0, 0, 0] [0, 2, 2, 0] :=
    ⟨⟨0, 0, 2, 2⟩, by simp [exampleSSTS], [0], [0], rfl, rfl⟩
  have s2 : SSTSStep exampleSSTS [0, 2, 2, 0] [1, 1, 2, 0] :=
    ⟨⟨0, 2, 1, 1⟩, by simp [exampleSSTS], [], [2, 0], rfl, rfl⟩
  have s3 : SSTSStep exampleSSTS [1, 1, 2, 0] [1, 1, 1, 1] :=
    ⟨⟨2, 0, 1, 1⟩, by simp [exampleSSTS], [1, 1], [], rfl, rfl⟩
  exact Relation.ReflTransGen.head s1 (Relation.ReflTransGen.head s2
    (Relation.ReflTransGen.single s3))

/-- The negative simple semi-Thue system from Example `xmp:neg-ssts`:
`{00 ⇒ 10, 01 ⇒ 11}`. -/
@[expose] def exampleNegSSTS : SSTS :=
  [⟨0, 0, 1, 0⟩, ⟨0, 1, 1, 1⟩]

private theorem exampleNegSSTS_preserves_last_zero {u v : List ℕ}
    (hstep : SSTSStep exampleNegSSTS u v) (hu : u.getLast? = some 0) :
    v.getLast? = some 0 := by
  obtain ⟨r, hr, p, s, rfl, rfl⟩ := hstep
  cases s with
  | nil =>
    simp only [List.append_nil, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hu ⊢
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hu ⊢
    simp only [exampleNegSSTS, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rfl
    · omega
  | cons x xs =>
    have hne : x :: xs ≠ [] := List.cons_ne_nil x xs
    rw [List.getLast?_append_of_ne_nil _ hne] at hu ⊢
    exact hu

/-- Example `xmp:neg-ssts`: after any number of steps from `0^n` (`n > 0`), the last symbol
remains `0`, so `¬ SSTS01 exampleNegSSTS`. -/
theorem not_ssts01_exampleNegSSTS : ¬ SSTS01 exampleNegSSTS := by
  rintro ⟨n, hn, hrew⟩
  have hlast0 : (List.replicate n 0).getLast? = some 0 := by
    cases n with
    | zero => omega
    | succ k => simp [List.getLast?_replicate]
  have hlast1 : (List.replicate n 1).getLast? = some 0 := by
    have haux : ∀ v, SSTSRewrites exampleNegSSTS (List.replicate n 0) v →
        v.getLast? = some 0 := by
      intro v hv
      induction hv with
      | refl => exact hlast0
      | tail _ step ih => exact exampleNegSSTS_preserves_last_zero step ih
    exact haux _ hrew
  cases n with
  | zero => omega
  | succ k => simp [List.getLast?_replicate] at hlast1

end Papers.arxiv_2602_02091
