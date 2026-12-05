module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Shibata, Yuto Fujie, "Sensitivity
   and Size Relationships of the Lempel-Ziv Factorization", arXiv:2608.03351,
   https://arxiv.org/abs/2608.03351. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Basic
public import Papers.arxiv_2608_03351.Sensitivity

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lex-Parse Separation Construction: Alphabet `Σ'`, Strings `U`, `V`, and Distinguishing Substrings

This module formalizes the string construction and core structural results of Section 4.2 of
Shibata and Fujie (`arXiv:2608.03351`): the ordered alphabet `Σ'`, the blocks `P_x` and `Q_x`,
the strings `U` and `V`, the LZ upper bound `z(UV) ≤ 8 * 2 ^ α - 8` (Theorem `thm:z_UV`), and
the distinguishing-substring comparison (Lemma `lem:lex_large_occurrences`).

## Main definitions

* `Papers.arxiv_2608_03351.LexAlpha`: the totally ordered alphabet `Σ'` of size `3 * m + 2`.
* `Papers.arxiv_2608_03351.blockP`, `Papers.arxiv_2608_03351.blockQ`: blocks `P_x`, `Q_x`.
* `Papers.arxiv_2608_03351.strU`, `Papers.arxiv_2608_03351.strV`: strings `U`, `V`.
* `Papers.arxiv_2608_03351.IsValidLexPair`, `Papers.arxiv_2608_03351.lexD`,
  `Papers.arxiv_2608_03351.lexK`, `Papers.arxiv_2608_03351.subH`: valid `(x, j)` pairs and
  distinguishing substrings `H_{x, j}`.

## Main results

* `Papers.arxiv_2608_03351.z_UV` (Theorem `thm:z_UV`): `z(U ++ V) ≤ 8 * 2 ^ α - 8`.
* `Papers.arxiv_2608_03351.lex_large_occurrences` (Lemma `lem:lex_large_occurrences`).
-/

public section

namespace Papers.arxiv_2608_03351

/-! ## Alphabet `Σ'`, Blocks `P_x`, `Q_x`, and Strings `U`, `V` -/

section LexConstruction

/-- Alphabet `Σ' = {*, b} ∪ {a_0, ..., a_{m-1}} ∪ {$_{V,i}, $_{U,i} | i < m}` used in
Section 4.2 (`$_{V,0}` and `$_{U,0}` are unused). -/
inductive LexAlpha (m : ℕ) where
  | star
  | b
  | a (i : Fin m)
  | dollarV (x : Fin m)
  | dollarU (x : Fin m)

/-- Rank function implementing the total order
`* < b < a_0 < ... < a_{m-1} < $_{V,0} < ... < $_{V,m-1} < $_{U,0} < ... < $_{U,m-1}`. -/
def lexRank (m : ℕ) : LexAlpha m → ℕ
  | .star => 0
  | .b => 1
  | .a i => 2 + i.val
  | .dollarV x => 2 + m + x.val
  | .dollarU x => 2 + 2 * m + x.val

/-- Every symbol of `LexAlpha m` has rank strictly below `3 * m + 2`. -/
theorem lexRank_lt (m : ℕ) (c : LexAlpha m) : lexRank m c < 3 * m + 2 := by
  cases c with
  | star => simp [lexRank]
  | b => simp [lexRank]
  | a i => simp [lexRank]; omega
  | dollarV x => simp [lexRank]; omega
  | dollarU x => simp [lexRank]; omega

/-- The rank function on `LexAlpha m` is injective. -/
theorem lexRank_injective (m : ℕ) : Function.Injective (lexRank m) := by
  intro c₁ c₂ h
  cases c₁ with
  | star =>
    cases c₂ with
    | star => rfl
    | b => simp [lexRank] at h
    | a _ => simp [lexRank] at h; omega
    | dollarV _ => simp [lexRank] at h; omega
    | dollarU _ => simp [lexRank] at h; omega
  | b =>
    cases c₂ with
    | star => simp [lexRank] at h
    | b => rfl
    | a _ => simp [lexRank] at h; omega
    | dollarV _ => simp [lexRank] at h; omega
    | dollarU _ => simp [lexRank] at h; omega
  | a i =>
    cases c₂ with
    | star => simp [lexRank] at h
    | b => simp [lexRank] at h; omega
    | a j => simp only [lexRank] at h; exact congrArg LexAlpha.a (Fin.ext (by omega))
    | dollarV x => simp [lexRank] at h; have := i.isLt; omega
    | dollarU x => simp [lexRank] at h; have := i.isLt; omega
  | dollarV x =>
    cases c₂ with
    | star => simp [lexRank] at h
    | b => simp [lexRank] at h; omega
    | a i => simp [lexRank] at h; have := i.isLt; omega
    | dollarV y => simp only [lexRank] at h; exact congrArg LexAlpha.dollarV (Fin.ext (by omega))
    | dollarU y => simp [lexRank] at h; have := x.isLt; omega
  | dollarU x =>
    cases c₂ with
    | star => simp [lexRank] at h
    | b => simp [lexRank] at h; omega
    | a i => simp [lexRank] at h; have := i.isLt; omega
    | dollarV y => simp [lexRank] at h; have := y.isLt; omega
    | dollarU y => simp only [lexRank] at h; exact congrArg LexAlpha.dollarU (Fin.ext (by omega))

/-- Canonical linear order on `LexAlpha m` induced by `lexRank m`. -/
instance instLinearOrderLexAlpha (m : ℕ) : LinearOrder (LexAlpha m) :=
  LinearOrder.lift' (lexRank m) (lexRank_injective m)

/-- Strict comparison on `LexAlpha m` reduces to comparison of `lexRank m`. -/
theorem lexAlpha_lt_iff {m : ℕ} {c₁ c₂ : LexAlpha m} :
    c₁ < c₂ ↔ lexRank m c₁ < lexRank m c₂ := by
  rfl

/-- Non-strict comparison on `LexAlpha m` reduces to comparison of `lexRank m`. -/
theorem lexAlpha_le_iff {m : ℕ} {c₁ c₂ : LexAlpha m} :
    c₁ ≤ c₂ ↔ lexRank m c₁ ≤ lexRank m c₂ := by
  rfl

/-- Shared length-`2 ^ α` prefix of `P_x` and `Q_x`. -/
def lexBody (α x : ℕ) : List (LexAlpha (2 ^ α)) :=
  (List.finRange (2 ^ α)).map fun i =>
    if bitRev α i.val < x then LexAlpha.a i
    else if bitRev α i.val = x then LexAlpha.star
    else LexAlpha.b

/-- Block `P_x` of length `2 ^ α + 1` (used in `U`). -/
def blockP (α x : ℕ) : List (LexAlpha (2 ^ α)) :=
  lexBody α x ++ [LexAlpha.dollarU ⟨x % 2 ^ α, Nat.mod_lt _ (Nat.two_pow_pos α)⟩]

/-- Block `Q_x` of length `2 ^ α + 1` (used in `V`). -/
def blockQ (α x : ℕ) : List (LexAlpha (2 ^ α)) :=
  lexBody α x ++ [LexAlpha.dollarV ⟨x % 2 ^ α, Nat.mod_lt _ (Nat.two_pow_pos α)⟩]

/-- The string `U = P_1 P_2 ⋯ P_{2^α - 1}` of length `(2^α - 1)(2^α + 1) = 4^α - 1`. -/
def strU (α : ℕ) : List (LexAlpha (2 ^ α)) :=
  ((sOrder α).map (blockP α)).flatten

/-- The string `V = Q_{p_1} Q_{p_2} ⋯ Q_{p_{2^α - 1}}` in the block order of `T`. -/
def strV (α : ℕ) : List (LexAlpha (2 ^ α)) :=
  ((tOrder α).map (blockQ α)).flatten

/-- Definitional expansion of `strU`. -/
theorem strU_eq (α : ℕ) : strU α = ((sOrder α).map (blockP α)).flatten := by rfl

/-- Definitional expansion of `strV`. -/
theorem strV_eq (α : ℕ) : strV α = ((tOrder α).map (blockQ α)).flatten := by rfl

/-- Length of `lexBody α x`. -/
@[simp] theorem length_lexBody (α x : ℕ) : (lexBody α x).length = 2 ^ α := by
  simp [lexBody]

/-- Length of `blockP α x`. -/
@[simp] theorem length_blockP (α x : ℕ) : (blockP α x).length = 2 ^ α + 1 := by
  simp [blockP]

/-- Length of `blockQ α x`. -/
@[simp] theorem length_blockQ (α x : ℕ) : (blockQ α x).length = 2 ^ α + 1 := by
  simp [blockQ]

/-- Character at index `i < 2 ^ α` in `lexBody α x`. -/
theorem getElem_lexBody {α x i : ℕ} (hi : i < 2 ^ α) :
    (lexBody α x)[i]'(by rw [length_lexBody]; exact hi) =
      if bitRev α i < x then LexAlpha.a ⟨i, hi⟩
      else if bitRev α i = x then LexAlpha.star
      else LexAlpha.b := by
  simp [lexBody]

/-- Character at index `i < 2 ^ α` in `blockP α x`. -/
theorem getElem_blockP_lt {α x i : ℕ} (hi : i < 2 ^ α) :
    (blockP α x)[i]'(by rw [length_blockP]; omega) =
      (lexBody α x)[i]'(by rw [length_lexBody]; exact hi) := by
  simp only [blockP]
  rw [List.getElem_append_left (by rw [length_lexBody]; exact hi)]

/-- Character at index `i < 2 ^ α` in `blockQ α x`. -/
theorem getElem_blockQ_lt {α x i : ℕ} (hi : i < 2 ^ α) :
    (blockQ α x)[i]'(by rw [length_blockQ]; omega) =
      (lexBody α x)[i]'(by rw [length_lexBody]; exact hi) := by
  simp only [blockQ]
  rw [List.getElem_append_left (by rw [length_lexBody]; exact hi)]

/-- Trailing sentinel `$_{U, x}` of `blockP α x`. -/
theorem getElem_blockP_last {α x : ℕ} (hx : x < 2 ^ α) :
    (blockP α x)[2 ^ α]'(by rw [length_blockP]; omega) = LexAlpha.dollarU ⟨x, hx⟩ := by
  simp only [blockP]
  rw [List.getElem_append_right (by rw [length_lexBody])]
  simp only [length_lexBody, Nat.sub_self, List.getElem_singleton]
  congr 1
  exact Fin.ext (Nat.mod_eq_of_lt hx)

/-- Trailing sentinel `$_{V, x}` of `blockQ α x`. -/
theorem getElem_blockQ_last {α x : ℕ} (hx : x < 2 ^ α) :
    (blockQ α x)[2 ^ α]'(by rw [length_blockQ]; omega) = LexAlpha.dollarV ⟨x, hx⟩ := by
  simp only [blockQ]
  rw [List.getElem_append_right (by rw [length_lexBody])]
  simp only [length_lexBody, Nat.sub_self, List.getElem_singleton]
  congr 1
  exact Fin.ext (Nat.mod_eq_of_lt hx)

/-- Taking the first `2 ^ α` characters of `blockP α x` recovers `lexBody α x`. -/
theorem take_blockP_eq_lexBody (α x : ℕ) : (blockP α x).take (2 ^ α) = lexBody α x := by
  simp [blockP]

/-- Taking the first `2 ^ α` characters of `blockQ α x` recovers `lexBody α x`. -/
theorem take_blockQ_eq_lexBody (α x : ℕ) : (blockQ α x).take (2 ^ α) = lexBody α x := by
  simp [blockQ]

/-- Characterization of occurrences of `a_j` inside `blockP α x`. -/
theorem blockP_getElem_eq_a_iff {α x i : ℕ} {j : Fin (2 ^ α)}
    (hi : i < (blockP α x).length) :
    (blockP α x)[i] = LexAlpha.a j ↔ i = j.val ∧ bitRev α j.val < x := by
  rw [length_blockP] at hi
  by_cases hil : i < 2 ^ α
  · rw [getElem_blockP_lt hil, getElem_lexBody hil]
    split_ifs with hlt heq
    · simp only [LexAlpha.a.injEq, Fin.ext_iff]
      exact ⟨fun h => ⟨h, h ▸ hlt⟩, fun ⟨h, _⟩ => h⟩
    · simp only [false_iff, not_and]
      intro h; rw [← h]; exact hlt
    · simp only [false_iff, not_and]
      intro h; rw [← h]; exact hlt
  · have hi_eq : i = 2 ^ α := by omega
    subst hi_eq
    have hdol : (blockP α x)[2 ^ α]'(by rw [length_blockP]; omega) =
        LexAlpha.dollarU ⟨x % 2 ^ α, Nat.mod_lt _ (Nat.two_pow_pos α)⟩ := by
      simp only [blockP]
      rw [List.getElem_append_right (by rw [length_lexBody])]
      simp
    rw [hdol]
    simp only [reduceCtorEq, false_iff, not_and]
    intro h; have := j.isLt; omega

/-- Characterization of occurrences of `a_j` inside `blockQ α x`. -/
theorem blockQ_getElem_eq_a_iff {α x i : ℕ} {j : Fin (2 ^ α)}
    (hi : i < (blockQ α x).length) :
    (blockQ α x)[i] = LexAlpha.a j ↔ i = j.val ∧ bitRev α j.val < x := by
  rw [length_blockQ] at hi
  by_cases hil : i < 2 ^ α
  · rw [getElem_blockQ_lt hil, getElem_lexBody hil]
    split_ifs with hlt heq
    · simp only [LexAlpha.a.injEq, Fin.ext_iff]
      exact ⟨fun h => ⟨h, h ▸ hlt⟩, fun ⟨h, _⟩ => h⟩
    · simp only [false_iff, not_and]
      intro h; rw [← h]; exact hlt
    · simp only [false_iff, not_and]
      intro h; rw [← h]; exact hlt
  · have hi_eq : i = 2 ^ α := by omega
    subst hi_eq
    have hdol : (blockQ α x)[2 ^ α]'(by rw [length_blockQ]; omega) =
        LexAlpha.dollarV ⟨x % 2 ^ α, Nat.mod_lt _ (Nat.two_pow_pos α)⟩ := by
      simp only [blockQ]
      rw [List.getElem_append_right (by rw [length_lexBody])]
      simp
    rw [hdol]
    simp only [reduceCtorEq, false_iff, not_and]
    intro h; have := j.isLt; omega

/-- Length of `strU α`. -/
@[simp] theorem length_strU (α : ℕ) : (strU α).length = (2 ^ α - 1) * (2 ^ α + 1) := by
  rw [strU, length_flatten_uniform (L := 2 ^ α + 1)]
  · simp
  · intro b hb; rw [List.mem_map] at hb; rcases hb with ⟨x, _, rfl⟩; exact length_blockP α x

/-- Length of `strV α`. -/
@[simp] theorem length_strV (α : ℕ) : (strV α).length = (2 ^ α - 1) * (2 ^ α + 1) := by
  rw [strV, length_flatten_uniform (L := 2 ^ α + 1)]
  · simp
  · intro b hb; rw [List.mem_map] at hb; rcases hb with ⟨x, _, rfl⟩; exact length_blockQ α x

/-- Length of `strU α` in closed form `4 ^ α - 1`. -/
theorem length_strU_eq_four_pow_sub_one (α : ℕ) : (strU α).length = 4 ^ α - 1 := by
  rw [length_strU, ← length_strS, length_strS_eq_four_pow_sub_one]

/-- Length of `strV α` in closed form `4 ^ α - 1`. -/
theorem length_strV_eq_four_pow_sub_one (α : ℕ) : (strV α).length = 4 ^ α - 1 := by
  rw [length_strV, ← length_strT, length_strT_eq_four_pow_sub_one]

end LexConstruction

/-! ## Theorem `thm:z_UV` -/

section BoundZUV

private theorem lzSize_blockP_one_le {α : ℕ} (hα : 2 ≤ α) :
    lzSize (blockP α 1) ≤ 6 := by
  set m := 2 ^ α
  set half := 2 ^ (α - 1)
  have hm_eq : m = 2 * half := by
    change 2 ^ α = 2 * 2 ^ (α - 1)
    conv_lhs => rw [show α = (α - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have hhalf2 : 2 ≤ half := by
    calc 2 = 2 ^ 1 := by ring
      _ ≤ 2 ^ (α - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hrev1 : bitRev α half = 1 := by
    have h1 := bitRev_one (k := α) (by omega)
    have h2 := congrArg (bitRev α) h1
    rw [bitRev_involutive (by omega : 1 < 2 ^ α)] at h2
    exact h2.symm
  have hP1 : blockP α 1 =
      [LexAlpha.a ⟨0, by omega⟩] ++ List.replicate (half - 1) LexAlpha.b ++
        [LexAlpha.star] ++ List.replicate (half - 1) LexAlpha.b ++
        [LexAlpha.dollarU ⟨1, by omega⟩] := by
    apply List.ext_getElem
    · simp only [length_blockP, List.length_append, List.length_singleton, List.length_replicate]
      omega
    · intro i hi _
      rw [length_blockP] at hi
      by_cases hi0 : i = 0
      · subst hi0
        rw [getElem_blockP_lt (by omega), getElem_lexBody (by omega)]
        simp
      · by_cases hih : i < half
        · rw [getElem_blockP_lt (by omega), getElem_lexBody (by omega)]
          have hne0 : bitRev α i ≠ 0 := fun h0 => hi0 ((bitRev_zero_iff (by omega)).mp h0)
          have hne1 : bitRev α i ≠ 1 := fun h1 => by
            have := bitRev_injective (by omega : i < 2 ^ α) (by omega : half < 2 ^ α)
              (h1.trans hrev1.symm)
            omega
          simp only [show ¬ bitRev α i < 1 by omega, ↓reduceIte, hne1]
          rw [List.getElem_append_left (by simp; omega),
            List.getElem_append_left (by simp; omega),
            List.getElem_append_left (by simp; omega),
            List.getElem_append_right (by simp; omega)]
          simp
        · by_cases hieh : i = half
          · subst hieh
            rw [getElem_blockP_lt (by omega), getElem_lexBody (by omega), hrev1]
            simp only [lt_self_iff_false, ↓reduceIte]
            rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_left (by simp; omega),
              List.getElem_append_right (by simp; omega)]
            simp
          · by_cases him : i < m
            · rw [getElem_blockP_lt him, getElem_lexBody him]
              have hne0 : bitRev α i ≠ 0 := fun h0 => hi0 ((bitRev_zero_iff him).mp h0)
              have hne1 : bitRev α i ≠ 1 := fun h1 => by
                have := bitRev_injective him (by omega : half < 2 ^ α) (h1.trans hrev1.symm)
                omega
              simp only [show ¬ bitRev α i < 1 by omega, ↓reduceIte, hne1]
              rw [List.getElem_append_left (by simp; omega),
                List.getElem_append_right (by simp; omega)]
              simp
            · have hi_eq : i = m := by omega
              subst hi_eq
              rw [getElem_blockP_last (by omega : 1 < m)]
              rw [List.getElem_append_right (by simp; omega)]
              simp
  -- Construct an explicit LZ-like factorization of size `≤ 6`:
  -- `[a_0]`, `lzParse (b^(half-1))` (≤ 2), `[star]`, `b^(half-1)` (1 copy), `[dollarU 1]`.
  set run := List.replicate (half - 1) (LexAlpha.b (m := m))
  have hrun_ne : run ≠ [] := List.ne_nil_of_length_pos (by simp [run]; omega)
  set ws_run := lzParse run
  have hws_run_fl : ws_run.flatten = run := flatten_lzParse run
  have hws_run_lz : IsLZLikeFrom [] ws_run := (isLZLike_iff.mp (isLZLike_lzParse run)).2
  have hws_run_len : ws_run.length ≤ 2 := by
    rw [← lzSize_eq_length_lzParse]
    exact lzSize_replicate_le_two _ _
  set ws : List (List (LexAlpha m)) :=
    [[LexAlpha.a ⟨0, by omega⟩]] ++ ws_run ++
      [[LexAlpha.star], run, [LexAlpha.dollarU ⟨1, by omega⟩]]
  have hws_fl : ws.flatten = blockP α 1 := by
    rw [hP1]
    simp only [ws, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
      hws_run_fl, List.append_assoc]
  have hws_lz : IsLZLikeFrom [] ws := by
    simp only [ws, List.append_assoc]
    refine isLZLikeFrom_append
      (by rw [isLZLikeFrom_cons]; exact ⟨by simp, Or.inl rfl, isLZLikeFrom_nil _⟩) ?_
    rw [List.nil_append, List.flatten_singleton]
    refine isLZLikeFrom_append
      (by simpa using isLZLikeFrom_prepend_history [LexAlpha.a ⟨0, by omega⟩] hws_run_lz) ?_
    rw [hws_run_fl, isLZLikeFrom_cons]
    refine ⟨by simp, Or.inl rfl, ?_⟩
    rw [isLZLikeFrom_cons]
    refine ⟨hrun_ne, Or.inr ?_, ?_⟩
    · apply hasEarlierOcc_of_infix
      have h1 : run <:+: [LexAlpha.a ⟨0, by omega⟩] ++ run := (List.suffix_append _ _).isInfix
      exact h1.trans (List.prefix_append _ _).isInfix
    · rw [isLZLikeFrom_cons]
      exact ⟨by simp, Or.inl rfl, isLZLikeFrom_nil _⟩
  have hle := lzSize_le_of_isLZLike (isLZLike_iff.mpr ⟨hws_fl, hws_lz⟩)
  simp only [ws, List.length_append, List.length_cons, List.length_nil] at hle
  omega

private theorem exists_isLZLike_strU_prefix {α : ℕ} (hα : 2 ≤ α) :
    ∀ k, 1 ≤ k → k < 2 ^ α →
      ∃ ws : List (List (LexAlpha (2 ^ α))),
        ws.flatten = (((List.range k).map (· + 1)).map (blockP α)).flatten ∧
        IsLZLikeFrom [] ws ∧ ws.length ≤ 6 * k := by
  intro k hk1 hkm
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨lzParse (blockP α 1), by simp, (isLZLike_iff.mp (isLZLike_lzParse _)).2, ?_⟩
      have := lzSize_blockP_one_le hα
      rwa [lzSize_eq_length_lzParse] at this
    · obtain ⟨ws, hflat, hlz, hlen⟩ := ih (by omega) (by omega)
      set prev := (((List.range k).map (· + 1)).map (blockP α)).flatten
      have hPk_in : blockP α k <:+: prev := by
        apply mem_isInfix_flatten
        rw [List.mem_map]
        refine ⟨k, ?_, rfl⟩
        rw [List.mem_map]
        exact ⟨k - 1, List.mem_range.mpr (by omega), by omega⟩
      have hbody_in : lexBody α k <:+: prev :=
        (List.prefix_append _ _).isInfix.trans hPk_in
      obtain ⟨ws_body, hbody_fl, hbody_lz, hbody_len⟩ :=
        exists_lzLikeFrom_of_agree_except_two (h := prev)
          (u := lexBody α (k + 1)) (v := lexBody α k) hbody_in (by simp)
          (bitRev α k) (bitRev α (k + 1)) (fun i hi hne1 hne2 => by
            rw [length_lexBody] at hi
            rw [getElem_lexBody hi, getElem_lexBody hi]
            have hne_rev1 : bitRev α i ≠ k := fun hrev =>
              hne1 (by have := congrArg (bitRev α) hrev; rwa [bitRev_involutive hi] at this)
            have hne_rev2 : bitRev α i ≠ k + 1 := fun hrev =>
              hne2 (by have := congrArg (bitRev α) hrev; rwa [bitRev_involutive hi] at this)
            have hiff : bitRev α i < k + 1 ↔ bitRev α i < k := by omega
            simp [hiff, hne_rev1, hne_rev2])
      have hPsucc_eq :
          blockP α (k + 1) = lexBody α (k + 1) ++ [LexAlpha.dollarU ⟨k + 1, hkm⟩] := by
        simp only [blockP]
        congr 3
        exact Fin.ext (Nat.mod_eq_of_lt hkm)
      have hnext_flat :
          (((List.range (k + 1)).map (· + 1)).map (blockP α)).flatten =
            prev ++ blockP α (k + 1) := by
        rw [List.range_succ, List.map_append, List.map_append, List.flatten_append]
        simp [prev]
      refine ⟨ws ++ ws_body ++ [[LexAlpha.dollarU ⟨k + 1, hkm⟩]], ?_, ?_, ?_⟩
      · rw [List.flatten_append, List.flatten_append, hflat, hbody_fl, List.flatten_singleton,
          hnext_flat, hPsucc_eq, List.append_assoc]
      · rw [List.append_assoc]
        refine isLZLikeFrom_append hlz ?_
        rw [List.nil_append, hflat]
        refine isLZLikeFrom_append hbody_lz ?_
        rw [isLZLikeFrom_cons]
        exact ⟨by simp, Or.inl rfl, isLZLikeFrom_nil _⟩
      · simp only [List.length_append, List.length_singleton]
        omega

/-- **Theorem `thm:z_UV`** (`main.tex` lines 713--731):
For every `α ≥ 2` (in particular `α ≥ 3`), `z(U ++ V) ≤ 8 * 2 ^ α - 8`. -/
theorem z_UV {α : ℕ} (hα : 2 ≤ α) :
    lzSize (strU α ++ strV α) ≤ 8 * 2 ^ α - 8 := by
  have hm4 : 4 ≤ 2 ^ α := by
    calc 4 = 2 ^ 2 := by ring
      _ ≤ 2 ^ α := Nat.pow_le_pow_right (by omega) hα
  obtain ⟨wsU, hU_fl, hU_lz, hU_len⟩ :=
    exists_isLZLike_strU_prefix hα (2 ^ α - 1) (by omega) (by omega)
  have hU_eq : (((List.range (2 ^ α - 1)).map (· + 1)).map (blockP α)).flatten = strU α := by
    rw [strU, sOrder_eq]
  rw [hU_eq] at hU_fl
  -- Each block `Q_x` in `V` uses 2 phrases: `lexBody α x` (copied from `P_x`) and `dollarV x`.
  let pairOf : ℕ → List (List (LexAlpha (2 ^ α))) := fun x =>
    [lexBody α x, [LexAlpha.dollarV ⟨x % 2 ^ α, Nat.mod_lt _ (Nat.two_pow_pos α)⟩]]
  set wsV : List (List (LexAlpha (2 ^ α))) := ((tOrder α).map pairOf).flatten
  have hV_fl : wsV.flatten = strV α := by
    have hgen : ∀ l : List ℕ, ((l.map pairOf).flatten).flatten = (l.map (blockQ α)).flatten := by
      intro l
      induction l with
      | nil => rfl
      | cons x rest ih =>
        simp only [List.map_cons, List.flatten_cons, List.flatten_append, ih, pairOf, blockQ,
          List.flatten_nil, List.append_nil]
    exact hgen (tOrder α)
  have hV_lz : ∀ l : List ℕ, (∀ x ∈ l, x ∈ sOrder α) →
      ∀ h, strU α <+: h → IsLZLikeFrom h ((l.map pairOf).flatten) := by
    intro l
    induction l with
    | nil => intro _ _ _; exact isLZLikeFrom_nil _
    | cons x rest ih =>
      intro hl h hh
      have hx : x ∈ sOrder α := hl x List.mem_cons_self
      have hbody_in : lexBody α x <:+: strU α := by
        have hPx : blockP α x <:+: strU α := mem_isInfix_flatten (List.mem_map.mpr ⟨x, hx, rfl⟩)
        exact (List.prefix_append _ _).isInfix.trans hPx
      simp only [List.map_cons, List.flatten_cons, pairOf, List.cons_append, List.nil_append]
      rw [isLZLikeFrom_cons]
      refine ⟨List.ne_nil_of_length_pos (by rw [length_lexBody]; omega),
        Or.inr (hasEarlierOcc_of_infix (hbody_in.trans hh.isInfix)), ?_⟩
      rw [isLZLikeFrom_cons]
      refine ⟨by simp, Or.inl rfl, ?_⟩
      exact ih (fun y hy => hl y (List.mem_cons_of_mem x hy)) _
        ((hh.trans (List.prefix_append _ _)).trans (List.prefix_append _ _))
  have hwsV_lz : IsLZLikeFrom (strU α) wsV :=
    hV_lz (tOrder α) (fun x hx => mem_sOrder_iff.mpr (mem_tOrder_iff.mp hx))
      (strU α) List.prefix_rfl
  have hUV : IsLZLike (strU α ++ strV α) (wsU ++ wsV) := by
    rw [isLZLike_iff]
    refine ⟨by rw [List.flatten_append, hU_fl, hV_fl], ?_⟩
    refine isLZLikeFrom_append hU_lz ?_
    rwa [List.nil_append, hU_fl]
  have hle := lzSize_le_of_isLZLike hUV
  have hV_len : wsV.length = 2 * (2 ^ α - 1) := by
    rw [length_flatten_uniform (L := 2)]
    · simp; ring
    · intro b hb; rw [List.mem_map] at hb; rcases hb with ⟨x, _, rfl⟩; simp [pairOf]
  rw [List.length_append, hV_len] at hle
  omega

end BoundZUV

/-! ## Valid Pairs `(x, j)` and Lemma `lem:lex_large_occurrences` -/

section ValidPairsAndOccs

/-- Valid pair `(x, j) ∈ P`: `x < 2 ^ α`, `j + 2 ≤ α`, and bits `(j+1, j)` of `x` are `01`
(i.e. `bin_α(x) = A 01 B` with `|A| = α - j - 2` and `|B| = j`). -/
def IsValidLexPair (α x j : ℕ) : Prop :=
  x < 2 ^ α ∧ j + 2 ≤ α ∧ (x / 2 ^ j) % 4 = 1

/-- Definitional characterization of `IsValidLexPair`. -/
theorem isValidLexPair_iff {α x j : ℕ} :
    IsValidLexPair α x j ↔ x < 2 ^ α ∧ j + 2 ≤ α ∧ (x / 2 ^ j) % 4 = 1 := by
  rfl

/-- Step length `d_j = 2 ^ (α - j - 2)`. -/
def lexD (α j : ℕ) : ℕ := 2 ^ (α - j - 2)

/-- Definitional expansion of `lexD`. -/
theorem lexD_eq (α j : ℕ) : lexD α j = 2 ^ (α - j - 2) := by rfl

/-- Positivity of `lexD`. -/
theorem lexD_pos (α j : ℕ) : 0 < lexD α j := Nat.two_pow_pos _

/-- Lower bound `1 ≤ lexD α j`. -/
theorem one_le_lexD (α j : ℕ) : 1 ≤ lexD α j := Nat.one_le_two_pow

/-- Starting offset `k_{x, j} = int(B^R 00 A^R)` inside block `Q_x`. -/
def lexK (α x j : ℕ) : ℕ :=
  bitRev j (x % 2 ^ j) * 2 ^ (α - j) + bitRev (α - j - 2) (x / 2 ^ (j + 2))

/-- The distinguishing substring `H_{x, j} = Q_x[k_{x, j} .. k_{x, j} + d_j]`. -/
def subH (α x j : ℕ) : List (LexAlpha (2 ^ α)) :=
  ((blockQ α x).drop (lexK α x j)).take (lexD α j + 1)

/-- Definitional expansion of `subH`. -/
theorem subH_eq (α x j : ℕ) :
    subH α x j = ((blockQ α x).drop (lexK α x j)).take (lexD α j + 1) := by rfl

/-- Arithmetic and bit-reversal identities for a valid pair `(x, j) ∈ P` (`main.tex` L752--756). -/
theorem validLexPair_props {α x j : ℕ} (h : IsValidLexPair α x j) :
    1 ≤ x ∧
    lexK α x j + 2 * lexD α j < 2 ^ α ∧
    bitRev α (lexK α x j) = x - 2 ^ j ∧
    bitRev α (lexK α x j + lexD α j) = x + 2 ^ j ∧
    bitRev α (lexK α x j + 2 * lexD α j) = x ∧
    lexK α x j + 2 * lexD α j = bitRev α x ∧
    2 ^ j ≤ x ∧ x + 2 ^ j < 2 ^ α := by
  rcases h with ⟨hx_lt, hj_le, hmod4⟩
  set q := α - j - 2
  set A := x / 2 ^ (j + 2)
  set B := x % 2 ^ j
  have h2j_pos : 0 < 2 ^ j := Nat.two_pow_pos j
  have h2q_pos : 0 < 2 ^ q := Nat.two_pow_pos q
  have hB_lt : B < 2 ^ j := Nat.mod_lt x h2j_pos
  have hdiv_eq : x / 2 ^ j = 4 * A + 1 := by
    have hpow : 2 ^ (j + 2) = 2 ^ j * 4 := by rw [Nat.pow_add]
    have hA_eq : A = (x / 2 ^ j) / 4 := by
      change x / 2 ^ (j + 2) = (x / 2 ^ j) / 4
      rw [hpow, Nat.div_div_eq_div_mul]
    omega
  have hx_decomp : x = A * 2 ^ (j + 2) + 2 ^ j + B := by
    have h1 := Nat.div_add_mod x (2 ^ j)
    rw [hdiv_eq] at h1
    have hpow : 2 ^ (j + 2) = 2 ^ j * 4 := by rw [Nat.pow_add]
    calc
      x = 2 ^ j * (4 * A + 1) + B := h1.symm
      _ = A * (2 ^ j * 4) + 2 ^ j + B := by ring
      _ = A * 2 ^ (j + 2) + 2 ^ j + B := by rw [hpow]
  have hpow_α : 2 ^ α = 2 ^ q * 2 ^ (j + 2) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hA_lt : A < 2 ^ q := by
    have : A * 2 ^ (j + 2) < 2 ^ q * 2 ^ (j + 2) := by omega
    exact Nat.lt_of_mul_lt_mul_right this
  have hrevA_lt : bitRev q A < 2 ^ q := bitRev_lt q A
  have hrevB_lt : bitRev j B < 2 ^ j := bitRev_lt j B
  have hpow_aj : 2 ^ (α - j) = 4 * 2 ^ q := by
    rw [show α - j = q + 2 by omega, Nat.pow_add]; ring
  have hk_decomp (t : ℕ) :
      lexK α x j + t * lexD α j = (4 * bitRev j B + t) * 2 ^ q + bitRev q A := by
    change bitRev j B * 2 ^ (α - j) + bitRev q A + t * 2 ^ q =
      (4 * bitRev j B + t) * 2 ^ q + bitRev q A
    rw [hpow_aj]; ring
  have hrev_t (t : ℕ) (ht : t < 4) :
      bitRev α (lexK α x j + t * lexD α j) = A * 2 ^ (j + 2) + bitRev 2 t * 2 ^ j + B := by
    rw [hk_decomp t]
    have hα_split : α = q + (2 + j) := by omega
    conv_lhs => rw [hα_split]
    rw [bitRev_mul_pow_add hrevA_lt, bitRev_involutive hA_lt]
    have h2j : bitRev (2 + j) (bitRev j B * 2 ^ 2 + t) = bitRev 2 t * 2 ^ j + B := by
      rw [bitRev_mul_pow_add (by omega : t < 2 ^ 2), bitRev_involutive hB_lt]
    rw [show 4 * bitRev j B + t = bitRev j B * 2 ^ 2 + t by ring, h2j,
      show 2 + j = j + 2 by omega, Nat.add_assoc]
  have hrev0 : bitRev α (lexK α x j) = x - 2 ^ j := by
    have := hrev_t 0 (by omega)
    rw [Nat.zero_mul, Nat.add_zero, bitRev_two_bits 0 (by omega)] at this
    simp only [Nat.zero_mod, Nat.zero_mul, Nat.zero_div, Nat.add_zero, Nat.add_zero] at this
    omega
  have hrev1 : bitRev α (lexK α x j + lexD α j) = x + 2 ^ j := by
    have := hrev_t 1 (by omega)
    rw [Nat.one_mul, bitRev_two_bits 1 (by omega)] at this
    simp only [Nat.one_mod, Nat.one_mul, show 1 / 2 = 0 from rfl, Nat.add_zero] at this
    omega
  have hrev2 : bitRev α (lexK α x j + 2 * lexD α j) = x := by
    have := hrev_t 2 (by omega)
    rw [bitRev_two_bits 2 (by omega)] at this
    simp only [show 2 % 2 = 0 from rfl, Nat.zero_mul, show 2 / 2 = 1 from rfl, Nat.zero_add,
      Nat.one_mul] at this
    omega
  have hk2d_lt : lexK α x j + 2 * lexD α j < 2 ^ α := by
    rw [hk_decomp 2]
    have hpow_α' : 2 ^ α = 4 * 2 ^ j * 2 ^ q := by
      rw [hpow_α, Nat.pow_add]; ring
    have hle_b : 4 * bitRev j B + 3 ≤ 4 * 2 ^ j := by omega
    calc
      (4 * bitRev j B + 2) * 2 ^ q + bitRev q A
        < (4 * bitRev j B + 2) * 2 ^ q + 2 ^ q := by omega
      _ = (4 * bitRev j B + 3) * 2 ^ q := by ring
      _ ≤ 4 * 2 ^ j * 2 ^ q := Nat.mul_le_mul_right _ hle_b
      _ = 2 ^ α := hpow_α'.symm
  have hk2d_eq : lexK α x j + 2 * lexD α j = bitRev α x := by
    have := congrArg (bitRev α) hrev2
    rwa [bitRev_involutive hk2d_lt] at this
  have hx_add_lt : x + 2 ^ j < 2 ^ α := by
    have hle : (A + 1) * 2 ^ (j + 2) ≤ 2 ^ q * 2 ^ (j + 2) := Nat.mul_le_mul_right _ (by omega)
    have hpow2 : 2 ^ (j + 2) = 4 * 2 ^ j := by rw [Nat.pow_add]; ring
    rw [Nat.add_mul, Nat.one_mul, hpow2] at hle
    rw [hpow2] at hpow_α hx_decomp
    omega
  exact ⟨by omega, hk2d_lt, hrev0, hrev1, hrev2, hk2d_eq, by omega, hx_add_lt⟩

/-- Strict lexicographic inequality of equal-length prefixes extends to arbitrary suffixes. -/
theorem append_lt_append_of_lt_of_length_eq {β : Type*} [LinearOrder β]
    {u₁ u₂ r₁ r₂ : List β} (hlen : u₁.length = u₂.length) (hlt : u₁ < u₂) :
    u₁ ++ r₁ < u₂ ++ r₂ := by
  induction u₁ generalizing u₂ with
  | nil =>
    cases u₂ with
    | nil => exact (lt_irrefl _ hlt).elim
    | cons _ _ => simp at hlen
  | cons a u₁ ih =>
    cases u₂ with
    | nil => simp at hlen
    | cons b u₂ =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      change List.Lex (· < ·) (a :: u₁) (b :: u₂) at hlt
      rw [List.cons_lex_cons_iff] at hlt
      simp only [List.cons_append]
      change List.Lex (· < ·) (a :: (u₁ ++ r₁)) (b :: (u₂ ++ r₂))
      rw [List.cons_lex_cons_iff]
      rcases hlt with hab | ⟨rfl, htail⟩
      · exact Or.inl hab
      · exact Or.inr ⟨rfl, ih hlen htail⟩

/-- Comparing two equal-length lists at their first differing index `c`. -/
private theorem list_lt_of_first_diff {β : Type*} [LinearOrder β] {u v : List β}
    (hlen : u.length = v.length) {c : ℕ} (hc : c < u.length)
    (hpre : ∀ i (hi : i < c), u[i]'(by omega) = v[i]'(by omega))
    (hlt : u[c]'hc < v[c]'(by omega)) : u < v := by
  induction u generalizing v c with
  | nil => simp at hc
  | cons a u ih =>
    cases v with
    | nil => simp at hlen
    | cons b v =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      change List.Lex (· < ·) (a :: u) (b :: v)
      rw [List.cons_lex_cons_iff]
      cases c with
      | zero => exact Or.inl hlt
      | succ c =>
        have hab : a = b := hpre 0 (Nat.zero_lt_succ c)
        refine Or.inr ⟨hab, ih hlen (by simp at hc; omega) (fun i hi => ?_) (by simpa using hlt)⟩
        simpa using hpre (i + 1) (Nat.succ_lt_succ hi)

/-- **Lemma `lem:lex_large_occurrences`** (`main.tex` lines 786--825):
For every valid pair `(x, j)` and every `1 ≤ y < 2 ^ α`, no suffix of `P_y` or `Q_y` that starts
with `H_{x, j}` is lexicographically smaller than `Q_x[k_{x, j} .. m]`. In fact:
- if `subH α x j <+: (blockQ α y).drop p` and `y ≠ x`, then `p = lexK α x j` and
  `(blockQ α x).drop (lexK α x j) < (blockQ α y).drop p`;
- if `subH α x j <+: (blockP α y).drop p` (for any `1 ≤ y < 2 ^ α`), then `p = lexK α x j` and
  `(blockQ α x).drop (lexK α x j) < (blockP α y).drop p`. -/
theorem lex_large_occurrences {α x j y p : ℕ} (hvalid : IsValidLexPair α x j)
    (hy : y < 2 ^ α) :
    (subH α x j <+: (blockQ α y).drop p → y ≠ x →
      p = lexK α x j ∧ (blockQ α x).drop (lexK α x j) < (blockQ α y).drop p) ∧
    (subH α x j <+: (blockP α y).drop p →
      p = lexK α x j ∧ (blockQ α x).drop (lexK α x j) < (blockP α y).drop p) := by
  obtain ⟨hx1, hk2d_lt, hrev_k, hrev_kd, hrev_k2d, _, h2j_le, hx_add_lt⟩ :=
    validLexPair_props hvalid
  rcases hvalid with ⟨hx_lt, hj_le, hmod4⟩
  set k := lexK α x j
  set d := lexD α j
  have hd_pos : 0 < d := Nat.two_pow_pos _
  have h2j_pos : 0 < 2 ^ j := Nat.two_pow_pos j
  have hk_lt : k < 2 ^ α := by omega
  have hkd_lt : k + d < 2 ^ α := by omega
  have hH_len : (subH α x j).length = d + 1 := by
    simp only [subH, List.length_take, List.length_drop, length_blockQ]
    omega
  -- Character values in `Q_x` at `k`, `k + d`, `k + 2d`.
  have hQx_k : (blockQ α x)[k]'(by rw [length_blockQ]; omega) = LexAlpha.a ⟨k, hk_lt⟩ := by
    rw [getElem_blockQ_lt hk_lt, getElem_lexBody hk_lt]
    simp only [show bitRev α k < x by omega, ↓reduceIte]
  have hQx_kd : (blockQ α x)[k + d]'(by rw [length_blockQ]; omega) = LexAlpha.b := by
    rw [getElem_blockQ_lt hkd_lt, getElem_lexBody hkd_lt]
    simp only [show ¬ bitRev α (k + d) < x by omega,
      show bitRev α (k + d) ≠ x by omega, ↓reduceIte]
  have hQx_k2d : (blockQ α x)[k + 2 * d]'(by rw [length_blockQ]; omega) = LexAlpha.star := by
    rw [getElem_blockQ_lt hk2d_lt, getElem_lexBody hk2d_lt]
    simp only [hrev_k2d, lt_self_iff_false, ↓reduceIte]
  -- Core comparison for `y ≠ x` on `lexBody` (shared by both `Q_y` and `P_y`).
  have hcore_body : ∀ (B : List (LexAlpha (2 ^ α))) (hBlen : B.length = 2 ^ α + 1),
      (∀ i (hi : i < 2 ^ α),
        B[i]'(by omega) = (lexBody α y)[i]'(by rw [length_lexBody]; exact hi)) →
      ∀ (hpre : subH α x j <+: B.drop p),
      (B[p]'(by
        have hlen_p := hpre.length_le
        rw [hH_len, List.length_drop] at hlen_p; omega) = LexAlpha.a ⟨k, hk_lt⟩ → p = k) →
      y ≠ x →
      p = k ∧ (blockQ α x).drop k < B.drop p := by
    intro B hBlen hBbody hpre hp_only hne_yx
    have hplen : d + 1 ≤ B.length - p := by
      have := hpre.length_le; rwa [hH_len, List.length_drop] at this
    have htake : (B.drop p).take (d + 1) = subH α x j := by
      rw [← hH_len]; exact (List.prefix_iff_eq_take.mp hpre).symm
    have hget_at : ∀ t (ht : t < d + 1),
        B[p + t]'(by omega) = (blockQ α x)[k + t]'(by rw [length_blockQ]; omega) := by
      intro t ht
      have h := congrArg (fun l => l[t]?) htake
      simp only [subH, List.getElem?_take, List.getElem?_drop] at h
      simp only [ht, show t < lexD α j + 1 from ht, ↓reduceIte] at h
      change B[p + t]? = (blockQ α x)[k + t]? at h
      rw [List.getElem?_eq_getElem (by omega : p + t < B.length),
        List.getElem?_eq_getElem (by rw [length_blockQ]; omega : k + t < (blockQ α x).length),
        Option.some.injEq] at h
      exact h
    have hp_eq : p = k := hp_only (by simpa [hQx_k] using hget_at 0 (by omega))
    refine ⟨hp_eq, ?_⟩
    subst hp_eq
    -- From `B[k] = a_k` and `B[k + d] = b`, deduce `x - 2 ^ j < y < x + 2 ^ j`.
    have hBk : B[k]'(by omega) = LexAlpha.a ⟨k, hk_lt⟩ := by
      simpa [hQx_k] using hget_at 0 (by omega)
    have hBkd : B[k + d]'(by omega) = LexAlpha.b := by
      simpa [hQx_kd] using hget_at d (by omega)
    rw [hBbody k hk_lt, getElem_lexBody hk_lt] at hBk
    have hrev_k_lt_y : bitRev α k < y := by
      by_contra hnot
      simp only [hnot, ↓reduceIte] at hBk
      split_ifs at hBk
    rw [hBbody (k + d) hkd_lt, getElem_lexBody hkd_lt] at hBkd
    have hy_lt_rev_kd : y < bitRev α (k + d) := by
      by_contra hnot
      have hle : bitRev α (k + d) ≤ y := by omega
      rcases lt_or_eq_of_le hle with hlt | heq
      · simp only [hlt, ↓reduceIte] at hBkd; cases hBkd
      · simp only [heq, lt_self_iff_false, ↓reduceIte] at hBkd; cases hBkd
    -- Key fact: `blockQ α x` and `B` agree on every position `c` with `k + d < c < k + 2 * d`.
    have hmid_agree : ∀ c (hlo : k + d < c) (hhi : c < k + 2 * d),
        (blockQ α x)[c]'(by rw [length_blockQ]; omega) = B[c]'(by omega) := by
      intro c hlo hhi
      have hc_lt : c < 2 ^ α := by omega
      have hnot_in : bitRev α c < x - 2 ^ j ∨ x + 2 ^ j ≤ bitRev α c := by
        by_contra hmid
        push Not at hmid
        set q := α - j - 2
        set A := x / 2 ^ (j + 2)
        set B_low := x % 2 ^ j
        have hpow : 2 ^ (j + 2) = 4 * 2 ^ j := by rw [Nat.pow_add]; ring
        have hx_lo : A * 2 ^ (j + 2) ≤ x - 2 ^ j := by
          have h1 := Nat.div_add_mod x (2 ^ j)
          have hdiv : x / 2 ^ j = 4 * A + 1 := by
            have hA : A = (x / 2 ^ j) / 4 := by
              change x / 2 ^ (j + 2) = (x / 2 ^ j) / 4
              rw [show 2 ^ (j + 2) = 2 ^ j * 4 by rw [Nat.pow_add], Nat.div_div_eq_div_mul]
            omega
          rw [hdiv] at h1
          have : A * 2 ^ (j + 2) + 2 ^ j + x % 2 ^ j = x := by
            rw [hpow]; linarith
          omega
        have hx_hi : x + 2 ^ j < (A + 1) * 2 ^ (j + 2) := by
          have h1 := Nat.div_add_mod x (2 ^ j)
          have hdiv : x / 2 ^ j = 4 * A + 1 := by
            have hA : A = (x / 2 ^ j) / 4 := by
              change x / 2 ^ (j + 2) = (x / 2 ^ j) / 4
              rw [show 2 ^ (j + 2) = 2 ^ j * 4 by rw [Nat.pow_add], Nat.div_div_eq_div_mul]
            omega
          rw [hdiv] at h1
          have hmod_lt : x % 2 ^ j < 2 ^ j := Nat.mod_lt x h2j_pos
          rw [Nat.add_mul, Nat.one_mul, hpow]
          linarith
        have hc_div : bitRev α c / 2 ^ (j + 2) = A := by
          have hge : A * 2 ^ (j + 2) ≤ bitRev α c := le_trans hx_lo hmid.1
          have hlt : bitRev α c < (A + 1) * 2 ^ (j + 2) := lt_trans hmid.2 hx_hi
          have h1 : A ≤ bitRev α c / 2 ^ (j + 2) :=
            (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr hge
          have h2 : bitRev α c / 2 ^ (j + 2) < A + 1 :=
            (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr hlt
          omega
        set rem := bitRev α c % 2 ^ (j + 2)
        have hrem_lt : rem < 2 ^ (j + 2) := Nat.mod_lt _ (Nat.two_pow_pos _)
        have hrev_decomp : bitRev α c = A * 2 ^ (j + 2) + rem := by
          have := Nat.div_add_mod (bitRev α c) (2 ^ (j + 2))
          rw [hc_div, Nat.mul_comm] at this
          exact this.symm
        have hc_decomp : c = bitRev (j + 2) rem * d + bitRev q A := by
          have h1 := congrArg (bitRev α) hrev_decomp
          rw [bitRev_involutive hc_lt] at h1
          have hα_split : α = (j + 2) + q := by omega
          conv_rhs at h1 => rw [hα_split]
          rw [bitRev_mul_pow_add hrem_lt] at h1
          exact h1
        have hkd_decomp : k + d = (4 * bitRev j B_low + 1) * d + bitRev q A := by
          have hpow_aj : 2 ^ (α - j) = 4 * d := by
            change 2 ^ (α - j) = 4 * 2 ^ q
            rw [show α - j = q + 2 by omega, Nat.pow_add]; ring
          change bitRev j B_low * 2 ^ (α - j) + bitRev q A + d = _
          rw [hpow_aj]; ring
        have hrevA_lt_d : bitRev q A < d := bitRev_lt q A
        have hmod_c : c % d = bitRev q A := by
          rw [hc_decomp, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hrevA_lt_d]
        have hmod_kd : (k + d) % d = bitRev q A := by
          rw [hkd_decomp, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hrevA_lt_d]
        have hsub_mod : (c - (k + d)) % d = 0 := by
          have hq1 := Nat.div_add_mod c d
          have hq2 := Nat.div_add_mod (k + d) d
          rw [hmod_c] at hq1
          rw [hmod_kd] at hq2
          have hdiv_lt : (k + d) / d < c / d := by
            by_contra hge
            have hle : c / d ≤ (k + d) / d := by omega
            have := Nat.mul_le_mul_left d hle
            omega
          have hdiff : c - (k + d) = d * (c / d - (k + d) / d) := by
            rw [Nat.mul_sub_left_distrib]; omega
          rw [hdiff, Nat.mul_mod_right]
        rw [Nat.mod_eq_of_lt (by omega : c - (k + d) < d)] at hsub_mod
        omega
      rw [getElem_blockQ_lt hc_lt, getElem_lexBody hc_lt, hBbody c hc_lt, getElem_lexBody hc_lt]
      rcases hnot_in with hlt | hge
      · simp only [show bitRev α c < x by omega, show bitRev α c < y by omega, ↓reduceIte]
      · simp only [show ¬ bitRev α c < x by omega, show bitRev α c ≠ x by omega,
          show ¬ bitRev α c < y by omega, show bitRev α c ≠ y by omega, ↓reduceIte]
    -- `Q_x.drop k` and `B.drop k` agree on all `i < 2 * d`, and at `2 * d`: `* < B[k + 2d]`.
    refine list_lt_of_first_diff (by simp [hBlen]) (c := 2 * d)
      (by simp only [List.length_drop, length_blockQ]; omega) (fun i hi => ?_) ?_
    · simp only [List.getElem_drop]
      by_cases hid : i < d + 1
      · exact (hget_at i hid).symm
      · exact hmid_agree (k + i) (by omega) (by omega)
    · simp only [List.getElem_drop]
      rw [hQx_k2d, hBbody (k + 2 * d) hk2d_lt, getElem_lexBody hk2d_lt, hrev_k2d]
      rw [lexAlpha_lt_iff]
      split_ifs with hlt heq
      · simp [lexRank]
      · exact absurd heq.symm hne_yx
      · simp [lexRank]
  -- Apply `hcore_body` to `Q_y` and `P_y`.
  constructor
  · intro hpre hne_yx
    exact hcore_body (blockQ α y) (length_blockQ α y) (fun i hi => getElem_blockQ_lt hi) hpre
      (fun h => ((blockQ_getElem_eq_a_iff _).mp h).1) hne_yx
  · intro hpre
    by_cases hne_yx : y ≠ x
    · exact hcore_body (blockP α y) (length_blockP α y) (fun i hi => getElem_blockP_lt hi) hpre
        (fun h => ((blockP_getElem_eq_a_iff _).mp h).1) hne_yx
    · push Not at hne_yx
      subst hne_yx
      -- `y = x`: `p = k`, `Q_x[k..m-1] = P_x[k..m-1]`, and `dollarV x < dollarU x`.
      have hplen : d + 1 ≤ (blockP α y).length - p := by
        have := hpre.length_le; rwa [hH_len, List.length_drop] at this
      have h0 : (blockP α y)[p]'(by omega) = LexAlpha.a ⟨k, hk_lt⟩ := by
        have htake : ((blockP α y).drop p).take (d + 1) = subH α y j := by
          rw [← hH_len]; exact (List.prefix_iff_eq_take.mp hpre).symm
        have h := congrArg (fun l => l[0]?) htake
        simp only [subH, List.getElem?_take, Nat.zero_lt_succ, ↓reduceIte, List.getElem?_drop,
          Nat.add_zero] at h
        change (blockP α y)[p]? = (blockQ α y)[k]? at h
        rw [List.getElem?_eq_getElem (by omega : p < (blockP α y).length),
          List.getElem?_eq_getElem (by rw [length_blockQ]; omega : k < (blockQ α y).length),
          Option.some.injEq] at h
        exact h.trans hQx_k
      have hp_eq : p = k := ((blockP_getElem_eq_a_iff _).mp h0).1
      refine ⟨hp_eq, ?_⟩
      subst hp_eq
      refine list_lt_of_first_diff (by simp) (c := 2 ^ α - k)
        (by simp only [List.length_drop, length_blockQ]; omega) (fun i hi => ?_) ?_
      · simp only [List.getElem_drop]
        rw [getElem_blockQ_lt (by omega), getElem_blockP_lt (by omega)]
      · simp only [List.getElem_drop, show k + (2 ^ α - k) = 2 ^ α by omega]
        rw [getElem_blockQ_last hy, getElem_blockP_last hy, lexAlpha_lt_iff]
        simp only [lexRank]
        omega

end ValidPairsAndOccs

end Papers.arxiv_2608_03351
