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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2608_03351.BitRev
public import Papers.arxiv_2608_03351.UpperBounds

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sensitivity of the Lempel--Ziv Factorization to Deletions and Cyclic Rotation

This module formalizes Section 3.1 of Shibata and Fujie (`arXiv:2608.03351`), constructing the
strings `S` and `T` from the bit-reversal permutation and establishing tight `Θ(log n)` bounds on
the multiplicative sensitivity of the LZ factorization under prefix deletion, cyclic rotation, and
substring deletion.

## Main definitions

* `Papers.arxiv_2608_03351.SensAlpha`: the alphabet
  `Σ = {a_0, ..., a_{m-1}, b, $_1, ..., $_{m-1}}`.
* `Papers.arxiv_2608_03351.blockR`: the block `R_x` of length `2 ^ α + 1`.
* `Papers.arxiv_2608_03351.sOrder`, `Papers.arxiv_2608_03351.tOrder`: block index orders for
  `S` and `T` (reused in `ReversalCollage`, `LexParse`, and `HeightBounded`).
* `Papers.arxiv_2608_03351.strS`, `Papers.arxiv_2608_03351.strT`: the strings `S` and `T`.

## Main results

* `Papers.arxiv_2608_03351.equal_substring_offsets` (Observation `obs:equal_substring_offsets`).
* `Papers.arxiv_2608_03351.z_ST` (Theorem `thm:z_ST`): `z(ST) ≤ 5 * 2 ^ α - 5`.
* `Papers.arxiv_2608_03351.T_unique_occs` (Lemma `lem:T_unique_occs`).
* `Papers.arxiv_2608_03351.z_T` (Theorem `thm:z_T`): `z(T) ≥ 2 ^ α * α / 2 + 1`.
* `Papers.arxiv_2608_03351.truncate_sensitivity_lowerbound`
  (Theorem `thm:truncate_sensitivity_lowerbound`).
* `Papers.arxiv_2608_03351.dPre_z_isTheta`, `Papers.arxiv_2608_03351.rot_z_isTheta`,
  `Papers.arxiv_2608_03351.dSub_z_isTheta` (Section 3.1 Corollaries).
-/

public section

namespace Papers.arxiv_2608_03351

open Asymptotics Filter

/-! ## Uniform Block-Concatenation Helpers -/

section UniformBlocks

/-- Length of the flattening of a list of uniform-length blocks. -/
theorem length_flatten_uniform {β : Type*} {blocks : List (List β)} {L : ℕ}
    (hL : ∀ b ∈ blocks, b.length = L) :
    blocks.flatten.length = blocks.length * L := by
  induction blocks with
  | nil => simp
  | cons b rest ih =>
    simp only [List.flatten_cons, List.length_append, List.length_cons]
    rw [hL b List.mem_cons_self, ih (fun b' hb' => hL b' (List.mem_cons_of_mem b hb'))]
    ring

/-- Indexing into the flattening of uniform-length blocks via quotient and remainder. -/
theorem getElem_flatten_uniform {β : Type*} {blocks : List (List β)} {L p : ℕ}
    (hL_pos : 0 < L) (hL : ∀ b ∈ blocks, b.length = L) (hp : p < blocks.flatten.length) :
    blocks.flatten[p] =
      (blocks[p / L]'(by
        rw [length_flatten_uniform hL, Nat.mul_comm] at hp
        exact Nat.div_lt_of_lt_mul hp))[
        p % L]'(by rw [hL _ (List.getElem_mem _)]; exact Nat.mod_lt p hL_pos) := by
  induction blocks generalizing p with
  | nil => simp at hp
  | cons b rest ih =>
    have hbL : b.length = L := hL b List.mem_cons_self
    have hrest : ∀ b' ∈ rest, b'.length = L := fun b' hb' => hL b' (List.mem_cons_of_mem b hb')
    simp only [List.flatten_cons] at hp ⊢
    by_cases hpL : p < L
    · rw [List.getElem_append_left (by omega)]
      have hdiv : p / L = 0 := Nat.div_eq_of_lt hpL
      have hmod : p % L = p := Nat.mod_eq_of_lt hpL
      simp [hdiv, hmod]
    · rw [List.getElem_append_right (by omega)]
      have hp' : p - b.length < rest.flatten.length := by
        rw [List.length_append] at hp; omega
      have hih := ih hrest hp'
      have hdiv : p / L = (p - L) / L + 1 := by
        conv_lhs => rw [show p = (p - L) + L by omega]
        exact Nat.add_div_right (p - L) hL_pos
      have hmod : p % L = (p - L) % L := by
        conv_lhs => rw [show p = (p - L) + L by omega]
        exact Nat.add_mod_right (p - L) L
      simp only [hbL] at hih ⊢
      rw [hih]
      simp only [hdiv, hmod, List.getElem_cons_succ]

/-- Slicing out the `idx`-th block from a uniform-length block concatenation. -/
theorem drop_take_flatten_uniform {β : Type*} {blocks : List (List β)} {L idx : ℕ}
    (hL_pos : 0 < L) (hL : ∀ b ∈ blocks, b.length = L) (hidx : idx < blocks.length) :
    (blocks.flatten.drop (idx * L)).take L = blocks[idx] := by
  have hlen_flat := length_flatten_uniform hL
  have hbL : blocks[idx].length = L := hL _ (List.getElem_mem hidx)
  apply List.ext_getElem
  · rw [List.length_take, List.length_drop, hlen_flat, hbL]
    have : idx * L + L ≤ blocks.length * L := by
      calc idx * L + L = (idx + 1) * L := by ring
        _ ≤ blocks.length * L := Nat.mul_le_mul_right L (by omega)
    omega
  · intro i hi _
    rw [List.length_take, List.length_drop, hlen_flat] at hi
    have hiL : i < L := by omega
    rw [List.getElem_take, List.getElem_drop]
    have hp : idx * L + i < blocks.flatten.length := by
      rw [hlen_flat]
      calc idx * L + i < idx * L + L := by omega
        _ = (idx + 1) * L := by ring
        _ ≤ blocks.length * L := Nat.mul_le_mul_right L (by omega)
    rw [getElem_flatten_uniform hL_pos hL hp]
    have hdiv : (idx * L + i) / L = idx := by
      rw [Nat.mul_comm, Nat.mul_add_div hL_pos, Nat.div_eq_of_lt hiL, Nat.add_zero]
    have hmod : (idx * L + i) % L = i := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hiL]
    simp [hdiv, hmod]

/-- Every member of `blocks` is an infix of `blocks.flatten`. -/
theorem mem_isInfix_flatten {β : Type*} {blocks : List (List β)} {b : List β} (hb : b ∈ blocks) :
    b <:+: blocks.flatten := by
  induction blocks with
  | nil => simp at hb
  | cons a rest ih =>
    rw [List.flatten_cons]
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact (List.prefix_append b rest.flatten).isInfix
    · exact (ih hb').trans (List.suffix_append a rest.flatten).isInfix

end UniformBlocks

/-! ## Alphabet, Blocks `R_x`, and Strings `S` and `T` -/

section Construction

/-- Alphabet `Σ = {a_0, ..., a_{m-1}, b, $_0, ..., $_{m-1}}` used in Section 3
(`$_0` is unused; blocks `R_x` use `1 ≤ x < m`). -/
inductive SensAlpha (m : ℕ) where
  | a (i : Fin m)
  | b
  | dollar (x : Fin m)
  deriving DecidableEq

/-- Block `R_x` of length `2 ^ α + 1` (for `1 ≤ x < 2 ^ α`). -/
def blockR (α x : ℕ) : List (SensAlpha (2 ^ α)) :=
  (List.finRange (2 ^ α)).map
    (fun i => if bitRev α i.val < x then SensAlpha.a i else SensAlpha.b) ++
    [SensAlpha.dollar ⟨x % 2 ^ α, Nat.mod_lt _ (Nat.two_pow_pos α)⟩]

/-- Order of block indices in `S`: `[1, 2, ..., 2 ^ α - 1]`. -/
def sOrder (α : ℕ) : List ℕ :=
  (List.range (2 ^ α - 1)).map (· + 1)

/-- Indices of blocks in group `G_k`: `{x ∈ {1, ..., 2^α - 1} | lsb x = k}` in increasing order. -/
def groupIndices (α k : ℕ) : List ℕ :=
  (sOrder α).filter (fun x => lsb x = k)

/-- Order of block indices in `T` (and in `V` in Section 4.2): `G_{α-1}, G_{α-2}, ..., G_0`. -/
def tOrder (α : ℕ) : List ℕ :=
  ((List.range α).reverse.map (groupIndices α)).flatten

/-- The string `S = R_1 R_2 ⋯ R_{2^α - 1}` of length `(2^α - 1)(2^α + 1) = 4^α - 1`. -/
def strS (α : ℕ) : List (SensAlpha (2 ^ α)) :=
  ((sOrder α).map (blockR α)).flatten

/-- The string `T = G_{α-1} G_{α-2} ⋯ G_0` of length `(2^α - 1)(2^α + 1) = 4^α - 1`. -/
def strT (α : ℕ) : List (SensAlpha (2 ^ α)) :=
  ((tOrder α).map (blockR α)).flatten

/-! ### Basic Properties of `blockR`, `sOrder`, and `tOrder` -/

@[simp] theorem length_blockR (α x : ℕ) : (blockR α x).length = 2 ^ α + 1 := by
  simp [blockR]

theorem getElem_blockR_lt {α x i : ℕ} (hi : i < 2 ^ α) :
    (blockR α x)[i]'(by rw [length_blockR]; omega) =
      if bitRev α i < x then SensAlpha.a ⟨i, hi⟩ else SensAlpha.b := by
  simp only [blockR]
  rw [List.getElem_append_left (by simp [hi])]
  simp

theorem getElem_blockR_last {α x : ℕ} (hx : x < 2 ^ α) :
    (blockR α x)[2 ^ α]'(by rw [length_blockR]; omega) = SensAlpha.dollar ⟨x, hx⟩ := by
  simp only [blockR]
  rw [List.getElem_append_right (by simp)]
  simp only [List.length_map, List.length_finRange, Nat.sub_self, List.getElem_singleton]
  congr 1
  exact Fin.ext (Nat.mod_eq_of_lt hx)

theorem blockR_eq_take_append_dollar {α x : ℕ} (hx : x < 2 ^ α) :
    blockR α x = (blockR α x).take (2 ^ α) ++ [SensAlpha.dollar ⟨x, hx⟩] := by
  conv_lhs => rw [← List.take_append_drop (2 ^ α) (blockR α x)]
  congr 1
  rw [List.drop_eq_getElem_cons (by rw [length_blockR]; omega), getElem_blockR_last hx,
    List.drop_eq_nil_of_le (by rw [length_blockR])]

theorem blockR_getElem_eq_a_iff {α x i : ℕ} {j : Fin (2 ^ α)}
    (hi : i < (blockR α x).length) :
    (blockR α x)[i] = SensAlpha.a j ↔ i = j.val ∧ bitRev α j.val < x := by
  rw [length_blockR] at hi
  by_cases hil : i < 2 ^ α
  · rw [getElem_blockR_lt hil]
    split_ifs with hlt
    · simp only [SensAlpha.a.injEq, Fin.ext_iff]
      exact ⟨fun h => ⟨h, h ▸ hlt⟩, fun ⟨h, _⟩ => h⟩
    · simp only [false_iff, not_and]
      intro heq
      rw [← heq]
      exact hlt
  · have hi_eq : i = 2 ^ α := by omega
    subst hi_eq
    have hdol : (blockR α x)[2 ^ α]'(by rw [length_blockR]; omega) =
        SensAlpha.dollar ⟨x % 2 ^ α, Nat.mod_lt _ (Nat.two_pow_pos α)⟩ := by
      simp only [blockR]
      rw [List.getElem_append_right (by simp)]
      simp
    rw [hdol]
    simp only [reduceCtorEq, false_iff, not_and]
    intro heq
    have := j.isLt
    omega

theorem blockR_getElem_eq_dollar_iff {α x i : ℕ} {y : Fin (2 ^ α)}
    (hx : x < 2 ^ α) (hi : i < (blockR α x).length) :
    (blockR α x)[i] = SensAlpha.dollar y ↔ i = 2 ^ α ∧ x = y.val := by
  rw [length_blockR] at hi
  by_cases hil : i < 2 ^ α
  · rw [getElem_blockR_lt hil]
    split_ifs <;> simp [show i ≠ 2 ^ α by omega]
  · have hi_eq : i = 2 ^ α := by omega
    subst hi_eq
    rw [getElem_blockR_last hx]
    simp [Fin.ext_iff]

@[simp] theorem length_sOrder (α : ℕ) : (sOrder α).length = 2 ^ α - 1 := by
  simp [sOrder]

theorem sOrder_eq (α : ℕ) : sOrder α = (List.range (2 ^ α - 1)).map (· + 1) := by
  rfl

theorem strS_eq (α : ℕ) : strS α = ((sOrder α).map (blockR α)).flatten := by
  rfl

theorem strT_eq (α : ℕ) : strT α = ((tOrder α).map (blockR α)).flatten := by
  rfl

theorem getElem_sOrder {α j : ℕ} (hj : j < (sOrder α).length) :
    (sOrder α)[j] = j + 1 := by
  simp [sOrder]

theorem mem_sOrder_iff {α x : ℕ} : x ∈ sOrder α ↔ 1 ≤ x ∧ x < 2 ^ α := by
  simp only [sOrder, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    omega
  · rintro ⟨h1, h2⟩
    exact ⟨x - 1, by omega, by omega⟩

theorem pairwise_lt_sOrder (α : ℕ) : (sOrder α).Pairwise (· < ·) := by
  rw [sOrder, List.pairwise_map]
  exact List.pairwise_lt_range.imp (fun h => by omega)

theorem nodup_sOrder (α : ℕ) : (sOrder α).Nodup :=
  (pairwise_lt_sOrder α).imp (fun h => ne_of_lt h)

theorem mem_groupIndices_iff {α k x : ℕ} :
    x ∈ groupIndices α k ↔ 1 ≤ x ∧ x < 2 ^ α ∧ lsb x = k := by
  simp only [groupIndices, List.mem_filter, mem_sOrder_iff, decide_eq_true_eq]
  tauto

theorem mem_tOrder_iff {α x : ℕ} : x ∈ tOrder α ↔ 1 ≤ x ∧ x < 2 ^ α := by
  simp only [tOrder, List.mem_flatten, List.mem_map, List.mem_reverse, List.mem_range]
  constructor
  · rintro ⟨l, ⟨k, _, rfl⟩, hx⟩
    have := mem_groupIndices_iff.mp hx
    exact ⟨this.1, this.2.1⟩
  · rintro ⟨h1, h2⟩
    refine ⟨groupIndices α (lsb x), ⟨lsb x, lsb_lt_of_lt_two_pow h1 h2, rfl⟩, ?_⟩
    exact mem_groupIndices_iff.mpr ⟨h1, h2, rfl⟩

/-- The strict block-precedence relation in `T` (and `V`): larger `lsb` first, ties broken by
smaller index `x`. -/
def tPrecedes (x y : ℕ) : Prop :=
  lsb y < lsb x ∨ (lsb x = lsb y ∧ x < y)

theorem tPrecedes_iff {x y : ℕ} :
    tPrecedes x y ↔ lsb y < lsb x ∨ (lsb x = lsb y ∧ x < y) := by
  rfl

theorem pairwise_tPrecedes_tOrder (α : ℕ) : (tOrder α).Pairwise tPrecedes := by
  rw [tOrder, List.pairwise_flatten]
  constructor
  · intro l hl
    rw [List.mem_map] at hl
    rcases hl with ⟨k, _, rfl⟩
    have hlt : (groupIndices α k).Pairwise (· < ·) := (pairwise_lt_sOrder α).filter _
    rw [List.pairwise_iff_getElem] at hlt ⊢
    intro i j hi hj hij
    have hxi := (mem_groupIndices_iff.mp (List.getElem_mem hi)).2.2
    have hxj := (mem_groupIndices_iff.mp (List.getElem_mem hj)).2.2
    exact Or.inr ⟨hxi.trans hxj.symm, hlt i j hi hj hij⟩
  · rw [List.pairwise_map]
    have hrev : (List.range α).reverse.Pairwise (· > ·) := by
      rw [List.pairwise_reverse]
      exact List.pairwise_lt_range
    refine hrev.imp ?_
    intro k₁ k₂ hk x hx y hy
    have hx' := (mem_groupIndices_iff.mp hx).2.2
    have hy' := (mem_groupIndices_iff.mp hy).2.2
    exact Or.inl (by omega)

theorem nodup_tOrder (α : ℕ) : (tOrder α).Nodup := by
  refine (pairwise_tPrecedes_tOrder α).imp ?_
  intro x y h hxy
  subst hxy
  rcases h with h | ⟨_, h⟩ <;> omega

theorem tOrder_perm_sOrder (α : ℕ) : (tOrder α).Perm (sOrder α) := by
  rw [List.perm_ext_iff_of_nodup (nodup_tOrder α) (nodup_sOrder α)]
  intro x
  rw [mem_tOrder_iff, mem_sOrder_iff]

@[simp] theorem length_tOrder (α : ℕ) : (tOrder α).length = 2 ^ α - 1 := by
  rw [(tOrder_perm_sOrder α).length_eq, length_sOrder]

/-- Index order in `tOrder α` matches `tPrecedes` exactly. -/
theorem tOrder_index_lt_iff {α i j : ℕ} (hi : i < (tOrder α).length) (hj : j < (tOrder α).length) :
    i < j ↔ tPrecedes (tOrder α)[i] (tOrder α)[j] := by
  have hp := List.pairwise_iff_getElem.mp (pairwise_tPrecedes_tOrder α)
  constructor
  · exact hp i j hi hj
  · intro hprec
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact hlt
    · rcases hprec with h | ⟨_, h⟩ <;> omega
    · have hrev := hp j i hj hi hgt
      rcases hprec with h1 | ⟨h1, h2⟩ <;> rcases hrev with h3 | ⟨h3, h4⟩ <;> omega

@[simp] theorem length_strS (α : ℕ) : (strS α).length = (2 ^ α - 1) * (2 ^ α + 1) := by
  rw [strS, length_flatten_uniform (L := 2 ^ α + 1)]
  · simp
  · intro b hb
    rw [List.mem_map] at hb
    rcases hb with ⟨x, _, rfl⟩
    exact length_blockR α x

@[simp] theorem length_strT (α : ℕ) : (strT α).length = (2 ^ α - 1) * (2 ^ α + 1) := by
  rw [strT, length_flatten_uniform (L := 2 ^ α + 1)]
  · simp
  · intro b hb
    rw [List.mem_map] at hb
    rcases hb with ⟨x, _, rfl⟩
    exact length_blockR α x

theorem length_strS_eq_four_pow_sub_one (α : ℕ) : (strS α).length = 4 ^ α - 1 := by
  rw [length_strS]
  have h4 : 4 ^ α = 2 ^ α * 2 ^ α := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, Nat.mul_pow]
  have h1 : 1 ≤ 2 ^ α := Nat.one_le_two_pow
  have h4_ge : 1 ≤ 4 ^ α := Nat.one_le_pow α 4 (by omega)
  rw [h4]
  zify [h1, show 1 ≤ 2 ^ α * 2 ^ α by nlinarith]
  ring

theorem length_strT_eq_four_pow_sub_one (α : ℕ) : (strT α).length = 4 ^ α - 1 := by
  rw [length_strT, ← length_strS, length_strS_eq_four_pow_sub_one]

end Construction

/-! ## Observation `obs:equal_substring_offsets` -/

section EqualSubstringOffsets

/-- General form of Observation `obs:equal_substring_offsets` for any concatenation of distinct
blocks `R_x` (`1 ≤ x < 2 ^ α`). -/
theorem blockR_concat_equal_substring_offsets {α : ℕ} {order : List ℕ}
    (hnodup : order.Nodup) (hmem : ∀ x ∈ order, 1 ≤ x ∧ x < 2 ^ α)
    {p₁ p₂ len : ℕ} (hne : p₁ ≠ p₂) (hlen_pos : 0 < len)
    (hp₁ : p₁ + len ≤ (order.map (blockR α)).flatten.length)
    (hp₂ : p₂ + len ≤ (order.map (blockR α)).flatten.length)
    (heq : ((order.map (blockR α)).flatten.drop p₁).take len =
      ((order.map (blockR α)).flatten.drop p₂).take len) :
    p₁ % (2 ^ α + 1) + len ≤ 2 ^ α ∧
    p₂ % (2 ^ α + 1) + len ≤ 2 ^ α ∧
    (∀ i : Fin (2 ^ α), SensAlpha.a i ∈ ((order.map (blockR α)).flatten.drop p₁).take len →
      p₁ % (2 ^ α + 1) = p₂ % (2 ^ α + 1)) := by
  set L := 2 ^ α + 1
  set blocks := order.map (blockR α)
  set X := blocks.flatten
  have hL_pos : 0 < L := Nat.succ_pos _
  have hL : ∀ b ∈ blocks, b.length = L := by
    intro b hb
    rw [List.mem_map] at hb
    rcases hb with ⟨x, _, rfl⟩
    exact length_blockR α x
  have hX_len : X.length = order.length * L := by
    rw [length_flatten_uniform hL, List.length_map]
  have hget : ∀ q (hq : q < X.length),
      X[q] = (blockR α (order[q / L]'(by
        rw [hX_len, Nat.mul_comm] at hq
        exact Nat.div_lt_of_lt_mul hq)))[
        q % L]'(by rw [length_blockR]; exact Nat.mod_lt q hL_pos) := by
    intro q hq
    rw [getElem_flatten_uniform hL_pos hL hq]
    simp [blocks]
  -- No position inside the equal substrings can be a terminal `$`-character (offset `2 ^ α`).
  have hno_end : ∀ t < len, (p₁ + t) % L ≠ 2 ^ α ∧ (p₂ + t) % L ≠ 2 ^ α := by
    intro t ht
    have h1 : p₁ + t < X.length := by omega
    have h2 : p₂ + t < X.length := by omega
    have hch : X[p₁ + t] = X[p₂ + t] := by
      have htake := congrArg (fun l => l[t]?) heq
      simp only [List.getElem?_take, ht, ↓reduceIte, List.getElem?_drop,
        List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.some.injEq] at htake
      exact htake
    rw [hget (p₁ + t) h1, hget (p₂ + t) h2] at hch
    have hidx1 : (p₁ + t) / L < order.length := by
      rw [hX_len, Nat.mul_comm] at h1; exact Nat.div_lt_of_lt_mul h1
    have hidx2 : (p₂ + t) / L < order.length := by
      rw [hX_len, Nat.mul_comm] at h2; exact Nat.div_lt_of_lt_mul h2
    have hx1 : order[(p₁ + t) / L] < 2 ^ α := (hmem _ (List.getElem_mem hidx1)).2
    have hx2 : order[(p₂ + t) / L] < 2 ^ α := (hmem _ (List.getElem_mem hidx2)).2
    constructor
    · intro hmod1
      have hd1 : (blockR α order[(p₁ + t) / L])[(p₁ + t) % L]'(by rw [length_blockR]; omega) =
          SensAlpha.dollar ⟨order[(p₁ + t) / L], hx1⟩ := by
        simp only [hmod1]
        exact getElem_blockR_last hx1
      rw [hd1] at hch
      have hd2 := (blockR_getElem_eq_dollar_iff hx2 _).mp hch.symm
      have heq_idx : (p₁ + t) / L = (p₂ + t) / L :=
        (List.Nodup.getElem_inj_iff hnodup).mp hd2.2.symm
      have hq1 : p₁ + t = L * ((p₁ + t) / L) + (p₁ + t) % L := (Nat.div_add_mod (p₁ + t) L).symm
      have hq2 : p₂ + t = L * ((p₂ + t) / L) + (p₂ + t) % L := (Nat.div_add_mod (p₂ + t) L).symm
      rw [heq_idx, hmod1] at hq1
      rw [hd2.1] at hq2
      omega
    · intro hmod2
      have hd2 : (blockR α order[(p₂ + t) / L])[(p₂ + t) % L]'(by rw [length_blockR]; omega) =
          SensAlpha.dollar ⟨order[(p₂ + t) / L], hx2⟩ := by
        simp only [hmod2]
        exact getElem_blockR_last hx2
      rw [hd2] at hch
      have hd1 := (blockR_getElem_eq_dollar_iff hx1 _).mp hch
      have heq_idx : (p₁ + t) / L = (p₂ + t) / L :=
        (List.Nodup.getElem_inj_iff hnodup).mp hd1.2
      have hq1 : p₁ + t = L * ((p₁ + t) / L) + (p₁ + t) % L := (Nat.div_add_mod (p₁ + t) L).symm
      have hq2 : p₂ + t = L * ((p₂ + t) / L) + (p₂ + t) % L := (Nat.div_add_mod (p₂ + t) L).symm
      rw [heq_idx, hd1.1] at hq1
      rw [hmod2] at hq2
      omega
  have hmod_le (p : ℕ) (hno : ∀ t < len, (p + t) % L ≠ 2 ^ α) : p % L + len ≤ 2 ^ α := by
    by_contra hgt
    have hlt_mod : p % L < L := Nat.mod_lt p hL_pos
    have hne0 : p % L ≠ 2 ^ α := by simpa using hno 0 hlen_pos
    have hlt_m : p % L < 2 ^ α := by omega
    set t := 2 ^ α - p % L
    have ht_lt : t < len := by omega
    have hmod_eq : (p + t) % L = 2 ^ α := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (show t < L by omega),
        show p % L + t = 2 ^ α by omega, Nat.mod_eq_of_lt (by omega)]
    exact hno t ht_lt hmod_eq
  have h1_le := hmod_le p₁ (fun t ht => (hno_end t ht).1)
  have h2_le := hmod_le p₂ (fun t ht => (hno_end t ht).2)
  refine ⟨h1_le, h2_le, ?_⟩
  intro i hi_mem
  rw [List.mem_iff_getElem] at hi_mem
  obtain ⟨t, ht_len, ht_eq⟩ := hi_mem
  rw [List.length_take, List.length_drop] at ht_len
  have ht : t < len := by omega
  have hp1t : p₁ + t < X.length := by omega
  have hp2t : p₂ + t < X.length := by omega
  have hX1 : X[p₁ + t] = SensAlpha.a i := by
    simpa [List.getElem_take, List.getElem_drop] using ht_eq
  have hX2 : X[p₂ + t] = SensAlpha.a i := by
    have htake := congrArg (fun l => l[t]?) heq
    simp only [List.getElem?_take, ht, ↓reduceIte, List.getElem?_drop,
      List.getElem?_eq_getElem hp1t, List.getElem?_eq_getElem hp2t, Option.some.injEq] at htake
    exact htake.symm.trans hX1
  rw [hget (p₁ + t) hp1t] at hX1
  rw [hget (p₂ + t) hp2t] at hX2
  have hm1 := ((blockR_getElem_eq_a_iff _).mp hX1).1
  have hm2 := ((blockR_getElem_eq_a_iff _).mp hX2).1
  have hmod1 : (p₁ + t) % L = p₁ % L + t := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show t < L by omega), Nat.mod_eq_of_lt (by omega)]
  have hmod2 : (p₂ + t) % L = p₂ % L + t := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show t < L by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- **Observation `obs:equal_substring_offsets`** (`main.tex` lines 353--365):
Equal substrings with distinct starting positions in `S` or `T` are each contained within a
single block (strictly before the block's terminal `$`), and if they contain `a_i` for some
`i < 2 ^ α`, their starting positions have the same offset modulo `2 ^ α + 1`. -/
theorem equal_substring_offsets {α : ℕ} {X : List (SensAlpha (2 ^ α))}
    (hX : X = strS α ∨ X = strT α) {p₁ p₂ len : ℕ}
    (hne : p₁ ≠ p₂) (hlen_pos : 0 < len)
    (hp₁ : p₁ + len ≤ X.length) (hp₂ : p₂ + len ≤ X.length)
    (heq : (X.drop p₁).take len = (X.drop p₂).take len) :
    p₁ % (2 ^ α + 1) + len ≤ 2 ^ α ∧
    p₂ % (2 ^ α + 1) + len ≤ 2 ^ α ∧
    (∀ i : Fin (2 ^ α), SensAlpha.a i ∈ (X.drop p₁).take len →
      p₁ % (2 ^ α + 1) = p₂ % (2 ^ α + 1)) := by
  rcases hX with rfl | rfl
  · exact blockR_concat_equal_substring_offsets (nodup_sOrder α)
      (fun x hx => mem_sOrder_iff.mp hx) hne hlen_pos hp₁ hp₂ heq
  · exact blockR_concat_equal_substring_offsets (nodup_tOrder α)
      (fun x hx => mem_tOrder_iff.mp hx) hne hlen_pos hp₁ hp₂ heq

end EqualSubstringOffsets

/-! ## Theorem `thm:z_ST`, Lemma `lem:T_unique_occs`, and Theorem `thm:z_T` -/

section BoundsOnST

/-- Helper: `R_1` has an LZ-like factorization of size at most `4`. -/
private theorem lzSize_blockR_one_le (α : ℕ) : lzSize (blockR α 1) ≤ 4 := by
  have hm : 1 ≤ 2 ^ α := Nat.one_le_two_pow
  have hR1 : blockR α 1 =
      [SensAlpha.a ⟨0, hm⟩] ++ List.replicate (2 ^ α - 1) SensAlpha.b ++
        [SensAlpha.dollar ⟨1 % 2 ^ α, Nat.mod_lt _ (Nat.two_pow_pos α)⟩] := by
    apply List.ext_getElem
    · simp only [length_blockR, List.length_append, List.length_singleton, List.length_replicate]
      omega
    · intro i hi _
      rw [length_blockR] at hi
      by_cases hi0 : i = 0
      · subst hi0
        rw [getElem_blockR_lt hm]
        simp
      · by_cases him : i < 2 ^ α
        · rw [getElem_blockR_lt him]
          have hne0 : bitRev α i ≠ 0 := by
            intro h0
            exact hi0 ((bitRev_zero_iff him).mp h0)
          have hnot : ¬ bitRev α i < 1 := by omega
          simp only [hnot, ↓reduceIte]
          rw [List.getElem_append_left (by simp; omega),
            List.getElem_append_right (by simp; omega)]
          simp
        · have hi_eq : i = 2 ^ α := by omega
          subst hi_eq
          have hdol : (blockR α 1)[2 ^ α]'(by rw [length_blockR]; omega) =
              SensAlpha.dollar ⟨1 % 2 ^ α, Nat.mod_lt _ (Nat.two_pow_pos α)⟩ := by
            simp only [blockR]
            rw [List.getElem_append_right (by simp)]
            simp
          rw [hdol, List.getElem_append_right (by simp)]
          simp
  rw [hR1]
  have h1 := lzSize_append_le ([SensAlpha.a ⟨0, hm⟩] ++ List.replicate (2 ^ α - 1) SensAlpha.b)
    [SensAlpha.dollar ⟨1 % 2 ^ α, Nat.mod_lt _ (Nat.two_pow_pos α)⟩]
  have h2 := lzSize_append_le [SensAlpha.a ⟨0, hm⟩] (List.replicate (2 ^ α - 1) SensAlpha.b)
  have h3 := lzSize_le_length [SensAlpha.a ⟨0, hm⟩]
  have h4 := lzSize_replicate_le_two (2 ^ α - 1) (SensAlpha.b (m := 2 ^ α))
  have h5 := lzSize_le_length [SensAlpha.dollar ⟨1 % 2 ^ α, Nat.mod_lt _ (Nat.two_pow_pos α)⟩]
  simp only [List.length_singleton] at h3 h5
  omega

/-- Helper: `R_1 ⋯ R_k` (`1 ≤ k < 2 ^ α`) admits an LZ-like factorization of size `≤ 4 * k`. -/
private theorem exists_isLZLike_strS_prefix (α : ℕ) :
    ∀ k, 1 ≤ k → k < 2 ^ α →
      ∃ ws : List (List (SensAlpha (2 ^ α))),
        ws.flatten = (((List.range k).map (· + 1)).map (blockR α)).flatten ∧
        IsLZLikeFrom [] ws ∧ ws.length ≤ 4 * k := by
  intro k hk1 hkm
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨lzParse (blockR α 1), ?_, (isLZLike_iff.mp (isLZLike_lzParse _)).2, ?_⟩
      · simp
      · have := lzSize_blockR_one_le α
        rwa [lzSize_eq_length_lzParse] at this
    · obtain ⟨ws, hflat, hlz, hlen⟩ := ih (by omega) (by omega)
      set prev := (((List.range k).map (· + 1)).map (blockR α)).flatten
      have hRk_in : blockR α k <:+: prev := by
        apply mem_isInfix_flatten
        rw [List.mem_map]
        refine ⟨k, ?_, rfl⟩
        rw [List.mem_map]
        exact ⟨k - 1, List.mem_range.mpr (by omega), by omega⟩
      have hRk_pref_in : (blockR α k).take (2 ^ α) <:+: prev :=
        (List.take_prefix _ _).isInfix.trans hRk_in
      -- `R_{k+1}.take (2^α)` agrees with `R_k.take (2^α)` except at `bitRev α k`.
      obtain ⟨ws_body, hbody_flat, hbody_lz, hbody_len⟩ :=
        exists_lzLikeFrom_of_agree_except_one (h := prev)
          (u := (blockR α (k + 1)).take (2 ^ α)) (v := (blockR α k).take (2 ^ α))
          hRk_pref_in (by simp) (bitRev α k) (fun i hi hne => by
            simp only [List.length_take, length_blockR] at hi
            have hi_lt : i < 2 ^ α := by omega
            simp only [List.getElem_take]
            rw [getElem_blockR_lt hi_lt, getElem_blockR_lt hi_lt]
            have hne_rev : bitRev α i ≠ k := by
              intro hrev
              apply hne
              have := congrArg (bitRev α) hrev
              rwa [bitRev_involutive hi_lt] at this
            have hiff : bitRev α i < k + 1 ↔ bitRev α i < k := by omega
            simp [hiff])
      have hRsucc_split : blockR α (k + 1) =
          (blockR α (k + 1)).take (2 ^ α) ++ [SensAlpha.dollar ⟨k + 1, hkm⟩] :=
        blockR_eq_take_append_dollar hkm
      have hnext_flat :
          (((List.range (k + 1)).map (· + 1)).map (blockR α)).flatten =
            prev ++ blockR α (k + 1) := by
        rw [List.range_succ, List.map_append, List.map_append, List.flatten_append]
        simp [prev]
      refine ⟨ws ++ ws_body ++ [[SensAlpha.dollar ⟨k + 1, hkm⟩]], ?_, ?_, ?_⟩
      · rw [List.flatten_append, List.flatten_append, hflat, hbody_flat, List.flatten_singleton,
          hnext_flat]
        conv_rhs => rw [hRsucc_split]
        rw [List.append_assoc]
      · rw [List.append_assoc]
        refine isLZLikeFrom_append hlz ?_
        rw [List.nil_append, hflat]
        refine isLZLikeFrom_append hbody_lz ?_
        rw [isLZLikeFrom_cons]
        exact ⟨by simp, Or.inl rfl, isLZLikeFrom_nil _⟩
      · simp only [List.length_append, List.length_singleton]
        omega

/-- **Theorem `thm:z_ST`** (`main.tex` lines 391--411):
For every `α ≥ 1` (in particular `α ≥ 3`), `z(S ++ T) ≤ 5 * 2 ^ α - 5`. -/
theorem z_ST {α : ℕ} (hα : 1 ≤ α) :
    lzSize (strS α ++ strT α) ≤ 5 * 2 ^ α - 5 := by
  have hm2 : 2 ≤ 2 ^ α := by
    calc 2 = 2 ^ 1 := by ring
      _ ≤ 2 ^ α := Nat.pow_le_pow_right (by omega) hα
  obtain ⟨wsS, hS_flat, hS_lz, hS_len⟩ :=
    exists_isLZLike_strS_prefix α (2 ^ α - 1) (by omega) (by omega)
  have hS_eq : (((List.range (2 ^ α - 1)).map (· + 1)).map (blockR α)).flatten = strS α := rfl
  rw [hS_eq] at hS_flat
  -- Every block of `T` already appears in `S`, so `T` takes `2 ^ α - 1` single-block copy phrases.
  set wsT : List (List (SensAlpha (2 ^ α))) := (tOrder α).map (blockR α)
  have hT_lz : ∀ l : List (List (SensAlpha (2 ^ α))),
      (∀ b ∈ l, b ≠ [] ∧ b <:+: strS α) → ∀ h, strS α <+: h → IsLZLikeFrom h l := by
    intro l
    induction l with
    | nil => intro _ _ _; exact isLZLikeFrom_nil _
    | cons b rest ih =>
      intro hb h hh
      have hb0 := hb b List.mem_cons_self
      rw [isLZLikeFrom_cons]
      refine ⟨hb0.1, Or.inr (hasEarlierOcc_of_infix (hb0.2.trans hh.isInfix)), ?_⟩
      exact ih (fun b' hb' => hb b' (List.mem_cons_of_mem b hb')) (h ++ b)
        (hh.trans (List.prefix_append h b))
  have hwsT_lz : IsLZLikeFrom (strS α) wsT := by
    refine hT_lz wsT ?_ (strS α) List.prefix_rfl
    intro b hb
    rw [List.mem_map] at hb
    rcases hb with ⟨x, hx, rfl⟩
    refine ⟨List.ne_nil_of_length_pos (by rw [length_blockR]; omega), ?_⟩
    apply mem_isInfix_flatten
    rw [List.mem_map]
    exact ⟨x, mem_sOrder_iff.mpr (mem_tOrder_iff.mp hx), rfl⟩
  have hST : IsLZLike (strS α ++ strT α) (wsS ++ wsT) := by
    rw [isLZLike_iff]
    refine ⟨by rw [List.flatten_append, hS_flat]; rfl, ?_⟩
    refine isLZLikeFrom_append hS_lz ?_
    rwa [List.nil_append, hS_flat]
  have hle := lzSize_le_of_isLZLike hST
  have hT_len : wsT.length = 2 ^ α - 1 := by simp [wsT]
  rw [List.length_append, hT_len] at hle
  omega

/-- **Lemma `lem:T_unique_occs`** (`main.tex` lines 415--448):
For `1 ≤ x < 2 ^ α`, `k = lsb x`, `d = α - k - 1`, `u = x / 2 ^ (k + 1)`, and `i < 2 ^ k`,
the substring of length `2 ^ d + 1` starting at `l = i * 2 ^ (d + 1) + bitRev d u` in `R_x`
does not occur at any other position in any block `R_y` with `lsb y ≥ k` (in particular any
`R_y ∈ ⋃_{j = k}^{α - 1} G_j`). -/
theorem T_unique_occs {α x i y p : ℕ} (hx0 : 1 ≤ x) (hx : x < 2 ^ α)
    (hi : i < 2 ^ lsb x) (hky : lsb x ≤ lsb y)
    (hp : p + (2 ^ (α - lsb x - 1) + 1) ≤ (blockR α y).length)
    (heq : ((blockR α y).drop p).take (2 ^ (α - lsb x - 1) + 1) =
      ((blockR α x).drop (i * 2 ^ (α - lsb x) + bitRev (α - lsb x - 1) (x / 2 ^ (lsb x + 1)))).take
        (2 ^ (α - lsb x - 1) + 1)) :
    y = x ∧ p = i * 2 ^ (α - lsb x) + bitRev (α - lsb x - 1) (x / 2 ^ (lsb x + 1)) := by
  set k := lsb x
  set d := α - k - 1
  set u := x / 2 ^ (k + 1)
  set v := bitRev d u
  set l := i * 2 ^ (α - k) + v
  set r := l + 2 ^ d
  have hk_lt : k < α := lsb_lt_of_lt_two_pow hx0 hx
  have hd1 : d + 1 = α - k := by omega
  have hα_eq : α = d + (k + 1) := by omega
  have hx_decomp : x = u * 2 ^ (k + 1) + 2 ^ k := eq_div_mul_pow_succ_add_pow_lsb (by omega)
  have hu_lt : u < 2 ^ d := by
    have hpow : 2 ^ α = 2 ^ d * 2 ^ (k + 1) := by rw [← Nat.pow_add, ← hα_eq]
    have hmul : u * 2 ^ (k + 1) < 2 ^ d * 2 ^ (k + 1) := by omega
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hv_lt : v < 2 ^ d := bitRev_lt d u
  have hl_decomp : l = (2 * i) * 2 ^ d + v := by
    have hpow : 2 ^ (α - k) = 2 * 2 ^ d := by rw [← hd1, Nat.pow_succ, Nat.mul_comm]
    rw [show l = i * 2 ^ (α - k) + v from rfl, hpow]
    ring
  have hr_decomp : r = (2 * i + 1) * 2 ^ d + v := by
    rw [show r = l + 2 ^ d from rfl, hl_decomp]
    ring
  have hr_lt : r < 2 ^ α := by
    have hpow : 2 ^ α = 2 ^ (k + 1) * 2 ^ d := by
      rw [← Nat.pow_add]; congr 1; omega
    have h2i : 2 * i + 2 ≤ 2 ^ (k + 1) := by
      rw [Nat.pow_succ]; omega
    calc
      r = (2 * i + 1) * 2 ^ d + v := hr_decomp
      _ < (2 * i + 1) * 2 ^ d + 2 ^ d := by omega
      _ = (2 * i + 2) * 2 ^ d := by ring
      _ ≤ 2 ^ (k + 1) * 2 ^ d := Nat.mul_le_mul_right _ h2i
      _ = 2 ^ α := hpow.symm
  have hl_lt : l < 2 ^ α := by omega
  -- Compute `bitRev α l` and `bitRev α r` via `bitRev_mul_pow_add`.
  have hrev_l : bitRev α l = u * 2 ^ (k + 1) + bitRev k i := by
    conv_lhs => rw [hα_eq, hl_decomp]
    rw [bitRev_mul_pow_add hv_lt, bitRev_involutive hu_lt]
    have h2i : bitRev (1 + k) (i * 2 ^ 1 + 0) = bitRev k i := by
      rw [bitRev_mul_pow_add (by omega : 0 < 2 ^ 1), bitRev_zero, Nat.zero_mul, Nat.zero_add]
    have hcomm : k + 1 = 1 + k := by omega
    rw [hcomm, show 2 * i = i * 2 ^ 1 + 0 by omega, h2i]
  have hrev_r : bitRev α r = u * 2 ^ (k + 1) + 2 ^ k + bitRev k i := by
    conv_lhs => rw [hα_eq, hr_decomp]
    rw [bitRev_mul_pow_add hv_lt, bitRev_involutive hu_lt]
    have h2i1 : bitRev (1 + k) (i * 2 ^ 1 + 1) = 2 ^ k + bitRev k i := by
      rw [bitRev_mul_pow_add (by omega : 1 < 2 ^ 1), bitRev_one_bit]
      simp
    have hcomm : k + 1 = 1 + k := by omega
    rw [hcomm, show 2 * i + 1 = i * 2 ^ 1 + 1 by omega, h2i1, Nat.add_assoc]
  have hrevi_lt : bitRev k i < 2 ^ k := bitRev_lt k i
  have hRx_l : (blockR α x)[l]'(by rw [length_blockR]; omega) = SensAlpha.a ⟨l, hl_lt⟩ := by
    rw [getElem_blockR_lt hl_lt]
    simp only [show bitRev α l < x by omega, ↓reduceIte]
  have hRx_r : (blockR α x)[r]'(by rw [length_blockR]; omega) = SensAlpha.b := by
    rw [getElem_blockR_lt hr_lt]
    simp only [show ¬ bitRev α r < x by omega, ↓reduceIte]
  -- Compare at index `0` to deduce `p = l` and `bitRev α l < y`.
  have h0 : (blockR α y)[p]'(by omega) = (blockR α x)[l]'(by rw [length_blockR]; omega) := by
    have h := congrArg (fun s => s[0]?) heq
    simp only [List.getElem?_take, Nat.zero_lt_succ, ↓reduceIte, List.getElem?_drop, Nat.add_zero,
      List.getElem?_eq_getElem (by omega : p < (blockR α y).length),
      List.getElem?_eq_getElem (by rw [length_blockR]; omega : l < (blockR α x).length),
      Option.some.injEq] at h
    exact h
  rw [hRx_l] at h0
  obtain ⟨hp_eq, hrev_l_lt_y⟩ := (blockR_getElem_eq_a_iff (by omega)).mp h0
  dsimp only at hp_eq hrev_l_lt_y
  -- Compare at index `2 ^ d` to deduce `y ≤ bitRev α r`.
  have hlast : (blockR α y)[r]'(by rw [length_blockR]; omega) =
      (blockR α x)[r]'(by rw [length_blockR]; omega) := by
    have h := congrArg (fun s => s[2 ^ d]?) heq
    have hlt_d : 2 ^ d < 2 ^ d + 1 := by omega
    have hpy : p + 2 ^ d = r := by omega
    simp only [List.getElem?_take, hlt_d, ↓reduceIte, List.getElem?_drop, hpy] at h
    change (blockR α y)[r]? = (blockR α x)[r]? at h
    rw [List.getElem?_eq_getElem (by rw [length_blockR]; omega),
      List.getElem?_eq_getElem (by rw [length_blockR]; omega), Option.some.injEq] at h
    exact h
  rw [hRx_r] at hlast
  have hRy_r : ¬ bitRev α r < y := by
    rw [getElem_blockR_lt hr_lt] at hlast
    split_ifs at hlast with hlt
    exact hlt
  -- Now `x - 2 ^ k < y < x + 2 ^ k` and `2 ^ k ∣ x, y`, forcing `y = x`.
  have hdvd_x : 2 ^ k ∣ x := pow_lsb_dvd x
  have hdvd_y : 2 ^ k ∣ y := (Nat.pow_dvd_pow 2 hky).trans (pow_lsb_dvd y)
  rcases hdvd_x with ⟨qx, hqx⟩
  rcases hdvd_y with ⟨qy, hqy⟩
  have h2k_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hqx_lt : qx * 2 ^ k < (qy + 1) * 2 ^ k := by
    rw [Nat.add_mul, Nat.one_mul]
    nlinarith
  have hqy_lt : qy * 2 ^ k < (qx + 1) * 2 ^ k := by
    rw [Nat.add_mul, Nat.one_mul]
    nlinarith
  have h1 : qx < qy + 1 := Nat.lt_of_mul_lt_mul_right hqx_lt
  have h2 : qy < qx + 1 := Nat.lt_of_mul_lt_mul_right hqy_lt
  have hq_eq : qy = qx := by omega
  exact ⟨by rw [hqy, hqx, hq_eq], hp_eq⟩

/-- **Theorem `thm:z_T`** (`main.tex` lines 450--483):
For every `α ≥ 1` (in particular `α ≥ 3`), `z(T) ≥ 2 ^ α * α / 2 + 1`. -/
theorem z_T {α : ℕ} (hα : 1 ≤ α) :
    2 ^ α * α / 2 + 1 ≤ lzSize (strT α) := by
  classical
  rw [lzSize_eq_length_lzParse]
  set ws := lzParse (strT α)
  have hflat : ws.flatten = strT α := flatten_lzParse (strT α)
  have hlz : IsLZLike (strT α) ws := isLZLike_lzParse (strT α)
  have hne : ∀ u ∈ ws, u ≠ [] := ne_nil_of_isLZLikeFrom (isLZLike_iff.mp hlz).2
  set L := 2 ^ α + 1
  have hL_pos : 0 < L := Nat.succ_pos _
  have hblocks_L : ∀ b ∈ (tOrder α).map (blockR α), b.length = L := by
    intro b hb
    rw [List.mem_map] at hb
    rcases hb with ⟨x, _, rfl⟩
    exact length_blockR α x
  have hT_ne : strT α ≠ [] := by
    apply List.ne_nil_of_length_pos
    rw [length_strT]
    have : 2 ≤ 2 ^ α := by
      calc 2 = 2 ^ 1 := by ring
        _ ≤ 2 ^ α := Nat.pow_le_pow_right (by omega) hα
    exact Nat.mul_pos (by omega) (by omega)
  have hws_pos : 1 ≤ ws.length := by
    rw [← lzSize_eq_length_lzParse]
    exact lzSize_pos hT_ne
  -- Index set of intervals `I_{idx, i}` for `idx < (tOrder α).length` and `i < 2 ^ lsb x`.
  let xAt : ℕ → ℕ := fun idx => (tOrder α).getD idx 1
  let intervals : Finset (Σ _idx : ℕ, ℕ) :=
    (Finset.range (tOrder α).length).sigma (fun idx => Finset.range (2 ^ lsb (xAt idx)))
  let lo : (Σ _idx : ℕ, ℕ) → ℕ := fun p =>
    let x := xAt p.1
    let k := lsb x
    p.1 * L + p.2 * 2 ^ (α - k) + bitRev (α - k - 1) (x / 2 ^ (k + 1))
  let hi : (Σ _idx : ℕ, ℕ) → ℕ := fun p =>
    lo p + 2 ^ (α - lsb (xAt p.1) - 1)
  have hvalid : ∀ p ∈ intervals,
      ∃ hidx : p.1 < (tOrder α).length,
        xAt p.1 = (tOrder α)[p.1] ∧
        1 ≤ xAt p.1 ∧ xAt p.1 < 2 ^ α ∧
        p.2 < 2 ^ lsb (xAt p.1) ∧
        p.1 * L ≤ lo p ∧ lo p < hi p ∧ hi p < p.1 * L + 2 ^ α ∧
        hi p + 1 < (strT α).length := by
    intro p hp
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hp
    have hidx : p.1 < (tOrder α).length := hp.1
    have hx_eq : xAt p.1 = (tOrder α)[p.1] := by
      simp [xAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
    have hx_mem := mem_tOrder_iff.mp (hx_eq ▸ List.getElem_mem hidx)
    set x := xAt p.1
    set k := lsb x
    set d := α - k - 1
    have hk_lt : k < α := lsb_lt_of_lt_two_pow hx_mem.1 hx_mem.2
    have hpow_ak : 2 ^ (α - k) = 2 * 2 ^ d := by
      rw [show α - k = d + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    have hv_lt : bitRev d (x / 2 ^ (k + 1)) < 2 ^ d := bitRev_lt d _
    have hpow_tot : 2 ^ α = 2 ^ (k + 1) * 2 ^ d := by
      rw [← Nat.pow_add]; congr 1; omega
    have h2i : 2 * p.2 + 2 ≤ 2 ^ (k + 1) := by
      rw [Nat.pow_succ]; have := hp.2; omega
    have hr_lt : p.2 * 2 ^ (α - k) + bitRev d (x / 2 ^ (k + 1)) + 2 ^ d < 2 ^ α := by
      calc
        p.2 * 2 ^ (α - k) + bitRev d (x / 2 ^ (k + 1)) + 2 ^ d
          = (2 * p.2 + 1) * 2 ^ d + bitRev d (x / 2 ^ (k + 1)) := by rw [hpow_ak]; ring
        _ < (2 * p.2 + 1) * 2 ^ d + 2 ^ d := by omega
        _ = (2 * p.2 + 2) * 2 ^ d := by ring
        _ ≤ 2 ^ (k + 1) * 2 ^ d := Nat.mul_le_mul_right _ h2i
        _ = 2 ^ α := hpow_tot.symm
    have h2d_pos : 0 < 2 ^ d := Nat.two_pow_pos d
    have hlo_hi_blk : hi p < p.1 * L + 2 ^ α := by
      change p.1 * L + p.2 * 2 ^ (α - k) + bitRev d (x / 2 ^ (k + 1)) + 2 ^ d < p.1 * L + 2 ^ α
      omega
    have hhi_lt_T : hi p + 1 < (strT α).length := by
      rw [length_strT]
      have hidx_le : p.1 + 1 ≤ 2 ^ α - 1 := by rw [length_tOrder] at hidx; omega
      have hmul : (p.1 + 1) * L ≤ (2 ^ α - 1) * L := Nat.mul_le_mul_right L hidx_le
      have hL_eq : (2 ^ α - 1) * (2 ^ α + 1) = (2 ^ α - 1) * L := rfl
      have hstep : p.1 * L + 2 ^ α + 1 = (p.1 + 1) * L := by ring
      omega
    refine ⟨hidx, hx_eq, hx_mem.1, hx_mem.2, hp.2, ?_, ?_, hlo_hi_blk, hhi_lt_T⟩
    · dsimp only [lo]; omega
    · dsimp only [lo, hi]; exact Nat.lt_add_of_pos_right (Nat.two_pow_pos _)
  -- For each interval `p`, choose the phrase containing `lo p`; its end lies in `[lo p, hi p)`.
  have hphrase_exists : ∀ p ∈ intervals,
      ∃ j, ∃ hj : j < ws.length - 1,
        lo p ≤ phraseStart ws j + (ws[j]'(by omega)).length - 1 ∧
        phraseStart ws j + (ws[j]'(by omega)).length - 1 < hi p := by
    intro p hp
    obtain ⟨hidx, hx_eq, hx1, hxm, hi_lt, _, hlo_hi, hhi_blk, hhi_T⟩ := hvalid p hp
    have hlo_lt : lo p < ws.flatten.length := by rw [hflat]; omega
    obtain ⟨j, hj, hj_lo, hj_hi⟩ := exists_phrase_containing hlo_lt
    set e := phraseStart ws j + ws[j].length - 1
    have hpos_j : 1 ≤ ws[j].length := List.length_pos_of_ne_nil (hne _ (List.getElem_mem hj))
    have he_lt_hi : e < hi p := by
      by_contra hge
      have hhi_le_e : hi p ≤ e := by omega
      have hlen2 : 2 ≤ ws[j].length := by omega
      obtain ⟨s, hs_lt, hsrc_eq⟩ := isLZLike_getElem_hasEarlierOcc hlz hj hlen2
      set b := phraseStart ws j
      have hwsj_eq : ws[j] = ((strT α).drop b).take ws[j].length := by
        rw [← hflat]
        exact getElem_eq_take_drop_flatten ws hj
      have hsrc_eq' : ((strT α).drop s).take ws[j].length = ((strT α).drop b).take ws[j].length :=
        hsrc_eq.trans hwsj_eq
      set Δ := lo p - b
      set q := s + Δ
      set subLen := 2 ^ (α - lsb (xAt p.1) - 1) + 1
      have hsubLen_pos : 0 < subLen := Nat.succ_pos _
      have hsubLen_le : subLen ≤ ws[j].length - Δ := by
        dsimp only [hi, subLen, Δ, e] at hhi_le_e ⊢; omega
      have hq_lt : q < lo p := by omega
      have hsub_eq : ((strT α).drop q).take subLen = ((strT α).drop (lo p)).take subLen := by
        have hslice := congrArg (fun l => (l.drop Δ).take subLen) hsrc_eq'
        rw [List.drop_take, List.drop_take, List.take_take, List.take_take,
          List.drop_drop, List.drop_drop, Nat.min_eq_left hsubLen_le,
          show b + Δ = lo p by omega] at hslice
        exact hslice
      have hlo_len : lo p + subLen ≤ (strT α).length := by
        dsimp only [lo, hi, subLen] at hhi_T ⊢; omega
      have hq_len : q + subLen ≤ (strT α).length := by omega
      have hobs := equal_substring_offsets (Or.inr rfl) (ne_of_lt hq_lt) (by omega)
        hq_len hlo_len hsub_eq
      set l_off := p.2 * 2 ^ (α - lsb (xAt p.1)) +
        bitRev (α - lsb (xAt p.1) - 1) (xAt p.1 / 2 ^ (lsb (xAt p.1) + 1))
      have hlo_eq : lo p = p.1 * L + l_off := Nat.add_assoc _ _ _
      have hl_off_hi : l_off + subLen ≤ 2 ^ α := by
        dsimp only [lo, hi, subLen] at hhi_blk ⊢
        omega
      have hlo_mod : lo p % L = l_off := by
        rw [hlo_eq, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hlo_div : lo p / L = p.1 := by
        rw [hlo_eq, Nat.mul_comm, Nat.mul_add_div hL_pos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      -- Show `a_{l_off}` is the first character of `T[lo p .. hi p]`.
      have ha_mem : SensAlpha.a ⟨l_off, by omega⟩ ∈ ((strT α).drop (lo p)).take subLen := by
        rw [List.mem_iff_getElem]
        refine ⟨0, by rw [List.length_take, List.length_drop]; omega, ?_⟩
        simp only [List.getElem_take, List.getElem_drop, Nat.add_zero]
        have hget_lo := getElem_flatten_uniform hL_pos hblocks_L (p := lo p) (by
          change lo p < (strT α).length; omega)
        change (strT α)[lo p]'(by omega) = _ at hget_lo
        rw [hget_lo]
        simp only [List.getElem_map, hlo_div, hlo_mod, ← hx_eq]
        rw [getElem_blockR_lt (by omega)]
        set x := xAt p.1
        set k := lsb x
        set d := α - k - 1
        set u := x / 2 ^ (k + 1)
        have hk_lt : k < α := lsb_lt_of_lt_two_pow hx1 hxm
        have hα_eq : α = d + (k + 1) := by omega
        have hx_decomp : x = u * 2 ^ (k + 1) + 2 ^ k := eq_div_mul_pow_succ_add_pow_lsb (by omega)
        have hu_lt : u < 2 ^ d := by
          have hpow : 2 ^ α = 2 ^ d * 2 ^ (k + 1) := by rw [← Nat.pow_add, ← hα_eq]
          exact Nat.lt_of_mul_lt_mul_right (by omega : u * 2 ^ (k + 1) < 2 ^ d * 2 ^ (k + 1))
        have hv_lt : bitRev d u < 2 ^ d := bitRev_lt d u
        have hl_decomp : l_off = (2 * p.2) * 2 ^ d + bitRev d u := by
          have hpow : 2 ^ (α - k) = 2 * 2 ^ d := by
            rw [show α - k = d + 1 by omega, Nat.pow_succ, Nat.mul_comm]
          change p.2 * 2 ^ (α - k) + bitRev d u = (2 * p.2) * 2 ^ d + bitRev d u
          rw [hpow]; ring
        have hrev_l : bitRev α l_off = u * 2 ^ (k + 1) + bitRev k p.2 := by
          conv_lhs => rw [hα_eq, hl_decomp]
          rw [bitRev_mul_pow_add hv_lt, bitRev_involutive hu_lt]
          have h2i : bitRev (1 + k) (p.2 * 2 ^ 1 + 0) = bitRev k p.2 := by
            rw [bitRev_mul_pow_add (by omega : 0 < 2 ^ 1), bitRev_zero, Nat.zero_mul,
              Nat.zero_add]
          rw [show k + 1 = 1 + k by omega, show 2 * p.2 = p.2 * 2 ^ 1 + 0 by omega, h2i]
        have hrevi_lt : bitRev k p.2 < 2 ^ k := bitRev_lt k p.2
        simp only [show bitRev α l_off < x by omega, ↓reduceIte]
      have hq_mod : q % L = l_off := (hobs.2.2 ⟨l_off, by omega⟩ (hsub_eq ▸ ha_mem)).trans hlo_mod
      set idx' := q / L
      have hidx'_lt : idx' < p.1 := by
        have h1 : q = L * idx' + l_off := by
          have := Nat.div_add_mod q L
          rw [hq_mod] at this
          exact this.symm
        have h2 : lo p = L * p.1 + l_off := by rw [hlo_eq, Nat.mul_comm]
        exact Nat.lt_of_mul_lt_mul_left (by omega : L * idx' < L * p.1)
      have hidx'_bound : idx' < (tOrder α).length := lt_trans hidx'_lt hidx
      set y := (tOrder α)[idx']
      have hprec : tPrecedes y (xAt p.1) := by
        rw [hx_eq]
        exact (tOrder_index_lt_iff hidx'_bound hidx).mp hidx'_lt
      have hky : lsb (xAt p.1) ≤ lsb y := by
        rcases hprec with h | ⟨h, _⟩ <;> omega
      have hy_ne_x : y ≠ xAt p.1 := by
        rw [hx_eq]
        intro heq_yx
        exact ne_of_lt hidx'_lt ((List.Nodup.getElem_inj_iff (nodup_tOrder α)).mp heq_yx)
      have hslice_y : ((strT α).drop q).take subLen = ((blockR α y).drop l_off).take subLen := by
        have hblk := drop_take_flatten_uniform hL_pos hblocks_L (idx := idx')
          (by simpa using hidx'_bound)
        simp only [List.getElem_map] at hblk
        have hq_eq : q = idx' * L + l_off := by
          have := Nat.div_add_mod q L
          rw [hq_mod, Nat.mul_comm] at this
          exact this.symm
        rw [← hblk, List.drop_take, List.take_take, List.drop_drop,
          Nat.min_eq_left (by omega : subLen ≤ L - l_off), strT, ← hq_eq]
      have hslice_x : ((strT α).drop (lo p)).take subLen =
          ((blockR α (xAt p.1)).drop l_off).take subLen := by
        have hblk := drop_take_flatten_uniform hL_pos hblocks_L (idx := p.1)
          (by simpa using hidx)
        simp only [List.getElem_map, ← hx_eq] at hblk
        rw [← hblk, List.drop_take, List.take_take, List.drop_drop,
          Nat.min_eq_left (by omega : subLen ≤ L - l_off), strT, ← hlo_eq]
      rw [hslice_y, hslice_x] at hsub_eq
      have huniq := T_unique_occs hx1 hxm hi_lt hky
        (by rw [length_blockR]; omega) hsub_eq
      exact hy_ne_x huniq.1
    have hj_not_last : j < ws.length - 1 := by
      by_contra hge
      have hj_eq : j = ws.length - 1 := by omega
      have hsum : phraseStart ws j + ws[j].length = (strT α).length := by
        rw [← hflat, ← phraseStart_succ ws hj, show j + 1 = ws.length by omega,
          phraseStart_of_length_le ws le_rfl]
      omega
    exact ⟨j, hj_not_last, by omega, he_lt_hi⟩
  -- Choose `f p` as the phrase index `< ws.length - 1` ending in `[lo p, hi p)`.
  choose f hf_lt hf_lo hf_hi using fun p (hp : p ∈ intervals) => hphrase_exists p hp
  have hinj : Set.InjOn (fun p => if hp : p ∈ intervals then f p hp else 0) intervals := by
    intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.mem_coe] at hp₁ hp₂
    simp only [hp₁, hp₂, ↓reduceDIte] at heq
    set j := f p₁ hp₁
    have hj_lt : j < ws.length := by have := hf_lt p₁ hp₁; omega
    set e := phraseStart ws j + ws[j].length - 1
    have h1_lo : lo p₁ ≤ e := hf_lo p₁ hp₁
    have h1_hi : e < hi p₁ := hf_hi p₁ hp₁
    have h2_lo : lo p₂ ≤ e := by
      have h := hf_lo p₂ hp₂
      simpa only [← heq, j, e] using h
    have h2_hi : e < hi p₂ := by
      have h := hf_hi p₂ hp₂
      simpa only [← heq, j, e] using h
    obtain ⟨_, _, _, _, _, hp1_lo, _, hp1_hi, _⟩ := hvalid p₁ hp₁
    obtain ⟨_, _, _, _, _, hp2_lo, _, hp2_hi, _⟩ := hvalid p₂ hp₂
    by_contra hne_p
    rcases lt_trichotomy p₁.1 p₂.1 with hlt1 | heq1 | hgt1
    · have : p₁.1 * L + 2 ^ α ≤ p₂.1 * L := by
        calc p₁.1 * L + 2 ^ α ≤ (p₁.1 + 1) * L := by ring_nf; omega
          _ ≤ p₂.1 * L := Nat.mul_le_mul_right L (by omega)
      omega
    · cases p₁ with | mk idx₁ i₁ =>
      cases p₂ with | mk idx₂ i₂ =>
      dsimp only at heq1 h1_lo h1_hi h2_lo h2_hi
      subst heq1
      have hi_ne : i₁ ≠ i₂ := fun h => hne_p (by subst h; rfl)
      set k := lsb (xAt idx₁)
      set d := α - k - 1
      have hpow : 2 ^ (α - k) = 2 * 2 ^ d := by
        obtain ⟨_, _, hx1, hxm, _, _, _, _, _⟩ := hvalid ⟨idx₁, i₁⟩ hp₁
        have hk_lt : k < α := lsb_lt_of_lt_two_pow hx1 hxm
        rw [show α - k = d + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      rcases lt_or_gt_of_ne hi_ne with hlt2 | hgt2
      · have hdisj : hi ⟨idx₁, i₁⟩ ≤ lo ⟨idx₁, i₂⟩ := by
          change idx₁ * L + i₁ * 2 ^ (α - k) + bitRev d (xAt idx₁ / 2 ^ (k + 1)) + 2 ^ d ≤
            idx₁ * L + i₂ * 2 ^ (α - k) + bitRev d (xAt idx₁ / 2 ^ (k + 1))
          have hmul : (i₁ + 1) * 2 ^ (α - k) ≤ i₂ * 2 ^ (α - k) :=
            Nat.mul_le_mul_right _ (by omega)
          have hstep : i₁ * 2 ^ (α - k) + 2 ^ d ≤ (i₁ + 1) * 2 ^ (α - k) := by
            rw [hpow, Nat.add_mul, Nat.one_mul]; omega
          omega
        omega
      · have hdisj : hi ⟨idx₁, i₂⟩ ≤ lo ⟨idx₁, i₁⟩ := by
          change idx₁ * L + i₂ * 2 ^ (α - k) + bitRev d (xAt idx₁ / 2 ^ (k + 1)) + 2 ^ d ≤
            idx₁ * L + i₁ * 2 ^ (α - k) + bitRev d (xAt idx₁ / 2 ^ (k + 1))
          have hmul : (i₂ + 1) * 2 ^ (α - k) ≤ i₁ * 2 ^ (α - k) :=
            Nat.mul_le_mul_right _ (by omega)
          have hstep : i₂ * 2 ^ (α - k) + 2 ^ d ≤ (i₂ + 1) * 2 ^ (α - k) := by
            rw [hpow, Nat.add_mul, Nat.one_mul]; omega
          omega
        omega
    · have : p₂.1 * L + 2 ^ α ≤ p₁.1 * L := by
        calc p₂.1 * L + 2 ^ α ≤ (p₂.1 + 1) * L := by ring_nf; omega
          _ ≤ p₁.1 * L := Nat.mul_le_mul_right L (by omega)
      omega
  have hcard_le : intervals.card ≤ ws.length - 1 := by
    rw [← Finset.card_range (ws.length - 1)]
    refine Finset.card_le_card_of_injOn (fun p => if hp : p ∈ intervals then f p hp else 0) ?_ hinj
    intro p hp
    rw [Finset.mem_coe] at hp ⊢
    simp only [hp, ↓reduceDIte, Finset.mem_range]
    exact hf_lt p hp
  -- Compute `intervals.card = 2 ^ α * α / 2`.
  have hcard_eq : intervals.card = 2 ^ α * α / 2 := by
    rw [Finset.card_sigma]
    have hsum1 : ∑ idx ∈ Finset.range (tOrder α).length, (Finset.range (2 ^ lsb (xAt idx))).card =
        ((tOrder α).map (fun x => 2 ^ lsb x)).sum := by
      simp only [Finset.card_range]
      have hgen : ∀ (l : List ℕ) (g : ℕ → ℕ),
          ∑ idx ∈ Finset.range l.length, g (l.getD idx 1) = (l.map g).sum := by
        intro l g
        induction l with
        | nil => simp
        | cons a r ih =>
          rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons]
          simp only [List.getD_cons_zero, List.getD_cons_succ, ih, Nat.add_comm]
      exact hgen (tOrder α) (fun x => 2 ^ lsb x)
    rw [hsum1, ((tOrder_perm_sOrder α).map (fun x => 2 ^ lsb x)).sum_eq]
    have hsum_Ico : ((sOrder α).map (fun x => 2 ^ lsb x)).sum =
        ∑ x ∈ Finset.Ico 1 (2 ^ α), 2 ^ lsb x := by
      have htoFinset : (sOrder α).toFinset = Finset.Ico 1 (2 ^ α) := by
        ext x; simp [mem_sOrder_iff]
      rw [← htoFinset, List.sum_toFinset _ (nodup_sOrder α)]
    rw [hsum_Ico]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.Ico 1 (2 ^ α))
      (t := Finset.range α) (g := lsb) (f := fun x => 2 ^ lsb x) (fun x hx => by
        rw [Finset.mem_Ico] at hx
        rw [Finset.mem_range]
        exact lsb_lt_of_lt_two_pow hx.1 hx.2)
    rw [← hfib]
    have hterm : ∀ k ∈ Finset.range α,
        ∑ x ∈ (Finset.Ico 1 (2 ^ α)).filter (fun x => lsb x = k), 2 ^ lsb x = 2 ^ (α - 1) := by
      intro k hk
      rw [Finset.mem_range] at hk
      have hconst : ∑ x ∈ (Finset.Ico 1 (2 ^ α)).filter (fun x => lsb x = k), 2 ^ lsb x =
          ∑ _x ∈ (Finset.Ico 1 (2 ^ α)).filter (fun x => lsb x = k), 2 ^ k := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [(Finset.mem_filter.mp hx).2]
      rw [hconst, Finset.sum_const, smul_eq_mul, card_filter_lsb_eq hk, ← Nat.pow_add]
      congr 1; omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hpow : 2 ^ α = 2 * 2 ^ (α - 1) := by
      conv_lhs => rw [show α = (α - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    have : 2 * 2 ^ (α - 1) * α = 2 * (α * 2 ^ (α - 1)) := by ring
    rw [this, Nat.mul_div_right _ (by omega)]
  omega

end BoundsOnST

/-! ## Lower Bounds for Prefix Deletion, Cyclic Rotation, and Substring Deletion -/

section PrefixDeletionLowerBounds

private def sensAlphaToFin (m : ℕ) : Option (SensAlpha m) → Fin (2 * m + 2)
  | none => ⟨0, by omega⟩
  | some SensAlpha.b => ⟨1, by omega⟩
  | some (SensAlpha.a i) => ⟨2 + i.val, by omega⟩
  | some (SensAlpha.dollar x) => ⟨2 + m + x.val, by omega⟩

private theorem sensAlphaToFin_injective (m : ℕ) : Function.Injective (sensAlphaToFin m) := by
  intro c₁ c₂ h
  cases c₁ with
  | none =>
    cases c₂ with
    | none => rfl
    | some x =>
      cases x with
      | a _ => simp [sensAlphaToFin, Fin.ext_iff] at h; omega
      | b => simp [sensAlphaToFin] at h
      | dollar _ => simp [sensAlphaToFin, Fin.ext_iff] at h; omega
  | some x₁ =>
    cases c₂ with
    | none =>
      cases x₁ with
      | a _ => simp [sensAlphaToFin] at h
      | b => simp [sensAlphaToFin] at h
      | dollar _ => simp [sensAlphaToFin] at h
    | some x₂ =>
      cases x₁ <;> cases x₂ <;> simp [sensAlphaToFin, Fin.ext_iff] at h <;> try omega
      · congr 1; congr 1; exact Fin.ext (by omega)
      · rfl
      · congr 1; congr 1; exact Fin.ext (by omega)

/-- Embedding `Option (SensAlpha m)` injectively into any infinite alphabet `γ`. -/
theorem exists_inj_option_sensAlpha (γ : Type*) [Infinite γ] (m : ℕ) :
    ∃ f : Option (SensAlpha m) → γ, Function.Injective f := by
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq γ (2 * m + 2)
  let e := (s.equivFinOfCardEq hs).symm
  refine ⟨fun c => (e (sensAlphaToFin m c)).val, ?_⟩
  intro c₁ c₂ h
  exact sensAlphaToFin_injective m (e.injective (Subtype.ext h))

/-- Helper to combine `f =O[atTop] log` with a pointwise `c * log n ≤ f n` lower bound into
`f =Θ[atTop] log`. -/
theorem isTheta_log_of_isBigO_and_lower {f : ℕ → ℝ}
    (hO : f =O[atTop] (fun n : ℕ => Real.log (n : ℝ)))
    (hΩ : ∃ c > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, c * Real.log (n : ℝ) ≤ f n) :
    f =Θ[atTop] (fun n : ℕ => Real.log (n : ℝ)) := by
  refine ⟨hO, ?_⟩
  obtain ⟨c, hc, N, hN⟩ := hΩ
  refine IsBigO.of_bound c⁻¹ (eventually_atTop.mpr ⟨max N 2, fun n hn => ?_⟩)
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hf_ge : c * Real.log (n : ℝ) ≤ f n := hN n (le_trans (le_max_left _ _) hn)
  have hf_nn : 0 ≤ f n := le_trans (by positivity) hf_ge
  rw [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg hf_nn]
  have hinv : c⁻¹ * (c * Real.log (n : ℝ)) = Real.log (n : ℝ) := by field_simp
  calc
    Real.log (n : ℝ) = c⁻¹ * (c * Real.log (n : ℝ)) := hinv.symm
    _ ≤ c⁻¹ * f n := mul_le_mul_of_nonneg_left hf_ge (by positivity)

/-- **Theorem `thm:truncate_sensitivity_lowerbound`** (`main.tex` lines 486--509):
For every infinite alphabet `γ`, there exist `c > 0` and `N` such that for every `n ≥ N`,
there exist strings `S, T : List γ` with `|ST| = n` and `z(T) / z(ST) ≥ c * log n`. -/
theorem truncate_sensitivity_lowerbound {γ : Type*} [Infinite γ] :
    ∃ c > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N,
      ∃ S T : List γ, (S ++ T).length = n ∧
        c * Real.log (n : ℝ) ≤ (lzSize T : ℝ) / (lzSize (S ++ T) : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨1 / (30 * Real.log 2), by positivity, 126, fun n hn => ?_⟩
  set α := Nat.log 4 (n / 2 + 1)
  have hα3 : 3 ≤ α := Nat.le_log_of_pow_le (by omega) (by omega)
  have hpow_le : 4 ^ α ≤ n / 2 + 1 := Nat.pow_log_le_self 4 (by omega)
  have hpow_gt : n / 2 + 1 < 4 ^ (α + 1) := Nat.lt_pow_succ_log_self (by omega) _
  set nα := 2 * (4 ^ α - 1)
  have hnα_le : nα ≤ n := by omega
  set ℓ := n - nα
  obtain ⟨f, hf⟩ := exists_inj_option_sensAlpha γ (2 ^ α)
  set S₀ : List (Option (SensAlpha (2 ^ α))) := (strS α).map some
  set T₀ : List (Option (SensAlpha (2 ^ α))) := (strT α).map some ++ List.replicate ℓ none
  refine ⟨S₀.map f, T₀.map f, ?_, ?_⟩
  · simp only [List.length_append, List.length_map, List.length_replicate, S₀, T₀,
      length_strS_eq_four_pow_sub_one, length_strT_eq_four_pow_sub_one]
    omega
  · have hm : 8 ≤ 2 ^ α := by
      calc 8 = 2 ^ 3 := by ring
        _ ≤ 2 ^ α := Nat.pow_le_pow_right (by omega) hα3
    have hT_lb : 2 ^ α * α / 2 + 1 ≤ lzSize (T₀.map f) := by
      rw [lzSize_map_injective hf]
      calc 2 ^ α * α / 2 + 1 ≤ lzSize (strT α) := z_T (by omega)
        _ = lzSize ((strT α).map some) := (lzSize_map_injective (Option.some_injective _) _).symm
        _ ≤ lzSize T₀ := lzSize_le_append_right _ _
    have hST_ub : lzSize (S₀.map f ++ T₀.map f) ≤ 5 * 2 ^ α - 3 := by
      rw [← List.map_append, lzSize_map_injective hf]
      have hsplit : S₀ ++ T₀ = (strS α ++ strT α).map some ++ List.replicate ℓ none := by
        simp [S₀, T₀, List.append_assoc]
      rw [hsplit]
      have h1 := lzSize_append_le ((strS α ++ strT α).map some) (List.replicate ℓ none)
      rw [lzSize_map_injective (Option.some_injective _)] at h1
      have h2 := z_ST (α := α) (by omega)
      have h3 := lzSize_replicate_le_two ℓ (none : Option (SensAlpha (2 ^ α)))
      omega
    have hST_pos : (0 : ℝ) < (lzSize (S₀.map f ++ T₀.map f) : ℝ) := by
      have hne : S₀.map f ++ T₀.map f ≠ [] := List.ne_nil_of_length_pos (by
        simp only [List.length_append, List.length_map, List.length_replicate, S₀, T₀,
          length_strS_eq_four_pow_sub_one, length_strT_eq_four_pow_sub_one]
        omega)
      exact_mod_cast lzSize_pos hne
    -- Show `n < 2 ^ (3 * α)` so `Real.log n ≤ 3 * α * Real.log 2`.
    have hn_lt : n < 2 ^ (3 * α) := by
      have h1 : 4 ^ (α + 1) = 2 ^ (2 * α + 2) := by
        rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← Nat.pow_mul, show 2 * (α + 1) = 2 * α + 2 by ring]
      have h2 : 2 * 4 ^ (α + 1) = 2 ^ (2 * α + 3) := by
        rw [h1]
        conv_rhs => rw [show 2 * α + 3 = (2 * α + 2) + 1 by omega, Nat.pow_succ]
        ring
      have h3 : 2 ^ (2 * α + 3) ≤ 2 ^ (3 * α) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hlog_le : Real.log (n : ℝ) ≤ 3 * (α : ℝ) * Real.log 2 := by
      have hle : (n : ℝ) ≤ (2 : ℝ) ^ (3 * α) := by exact_mod_cast hn_lt.le
      have h := Real.log_le_log (by positivity) hle
      rw [Real.log_pow] at h
      push_cast at h
      linarith
    have hT_real : (2 ^ α : ℝ) * (α : ℝ) / 2 ≤ (lzSize (T₀.map f) : ℝ) := by
      have hdiv : 2 * (2 ^ α * α / 2) = 2 ^ α * α := by
        have h2dvd : 2 ∣ 2 ^ α := dvd_pow_self 2 (by omega)
        rcases h2dvd with ⟨q, hq⟩
        rw [hq, show 2 * q * α = 2 * (q * α) by ring, Nat.mul_div_right _ (by omega)]
      have hnat : 2 ^ α * α ≤ 2 * lzSize (T₀.map f) := by omega
      have hcast : (2 ^ α : ℝ) * (α : ℝ) ≤ 2 * (lzSize (T₀.map f) : ℝ) := by exact_mod_cast hnat
      linarith
    have hST_real : (lzSize (S₀.map f ++ T₀.map f) : ℝ) ≤ 5 * (2 ^ α : ℝ) := by
      have hnat : lzSize (S₀.map f ++ T₀.map f) ≤ 5 * 2 ^ α := by omega
      exact_mod_cast hnat
    rw [le_div_iff₀ hST_pos]
    have hcoeff : 1 / (30 * Real.log 2) * Real.log (n : ℝ) ≤ (α : ℝ) / 10 := by
      have hmul : 1 / (30 * Real.log 2) * Real.log (n : ℝ) ≤
          1 / (30 * Real.log 2) * (3 * (α : ℝ) * Real.log 2) :=
        mul_le_mul_of_nonneg_left hlog_le (by positivity)
      have hsimp : 1 / (30 * Real.log 2) * (3 * (α : ℝ) * Real.log 2) = (α : ℝ) / 10 := by
        field_simp
        ring
      linarith
    calc
      1 / (30 * Real.log 2) * Real.log (n : ℝ) * (lzSize (S₀.map f ++ T₀.map f) : ℝ)
        ≤ ((α : ℝ) / 10) * (lzSize (S₀.map f ++ T₀.map f) : ℝ) :=
          mul_le_mul_of_nonneg_right hcoeff hST_pos.le
      _ ≤ ((α : ℝ) / 10) * (5 * (2 ^ α : ℝ)) :=
          mul_le_mul_of_nonneg_left hST_real (by positivity)
      _ = (2 ^ α : ℝ) * (α : ℝ) / 2 := by ring
      _ ≤ (lzSize (T₀.map f) : ℝ) := hT_real

/-- **Corollary (Sensitivity to Prefix Deletion)** (`main.tex` lines 512--514):
`DPre_z(n) ∈ Θ(log n)`. -/
theorem dPre_z_isTheta {γ : Type*} [Infinite γ] :
    (fun n : ℕ => dPre (fun S : List γ => (lzSize S : ℝ)) n) =Θ[atTop]
      (fun n : ℕ => Real.log (n : ℝ)) := by
  refine isTheta_log_of_isBigO_and_lower (upper_bounds (α := γ)).1 ?_
  obtain ⟨c, hc, N, hN⟩ := truncate_sensitivity_lowerbound (γ := γ)
  refine ⟨c, hc, max N 2, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨S, T, hlen, hratio⟩ := hN n (le_trans (le_max_left _ _) hn)
  refine hratio.trans (le_dPre (f := fun X : List γ => (lzSize X : ℝ))
    (M := (21 / Real.log 2) * Real.log (n : ℝ)) (fun S' T' hlen' => ?_) hlen)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hST_ne : S' ++ T' ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hz_pos : (0 : ℝ) < (lzSize (S' ++ T') : ℝ) := by exact_mod_cast lzSize_pos hST_ne
  rw [div_le_iff₀ hz_pos]
  have hT_len : T'.length ≤ n := by rw [List.length_append] at hlen'; omega
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hcoeff : 0 ≤ (21 / Real.log 2) * Real.log (n : ℝ) := by positivity
  calc
    (lzSize T' : ℝ)
      ≤ (21 / Real.log 2) * substringComplexity T' * Real.log (n : ℝ) :=
        lzSize_le_delta_log_of_length_le hn2 hT_len
    _ ≤ (21 / Real.log 2) * substringComplexity (S' ++ T') * Real.log (n : ℝ) := by
        have := substringComplexity_mono_infix (List.suffix_append S' T').isInfix; nlinarith
    _ ≤ (21 / Real.log 2) * (lzSize (S' ++ T') : ℝ) * Real.log (n : ℝ) := by
        have := substringComplexity_le_lzSize (S' ++ T'); nlinarith
    _ = (21 / Real.log 2) * Real.log (n : ℝ) * (lzSize (S' ++ T') : ℝ) := by ring

/-- **Corollary (Sensitivity to Cyclic Rotation)** (`main.tex` lines 517--532):
`Rot_z(n) ∈ Θ(log n)`. -/
theorem rot_z_isTheta {γ : Type*} [Infinite γ] :
    (fun n : ℕ => rotSens (fun S : List γ => (lzSize S : ℝ)) n) =Θ[atTop]
      (fun n : ℕ => Real.log (n : ℝ)) := by
  refine isTheta_log_of_isBigO_and_lower (upper_bounds (α := γ)).2.2.2 ?_
  obtain ⟨c, hc, N, hN⟩ := truncate_sensitivity_lowerbound (γ := γ)
  refine ⟨c, hc, max N 2, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨S, T, hlen, hratio⟩ := hN n (le_trans (le_max_left _ _) hn)
  have hmono : (lzSize T : ℝ) / (lzSize (S ++ T) : ℝ) ≤
      (lzSize (T ++ S) : ℝ) / (lzSize (S ++ T) : ℝ) := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast lzSize_le_append_right T S
  refine (hratio.trans hmono).trans
    (le_rotSens (f := fun X : List γ => (lzSize X : ℝ))
      (M := (63 / Real.log 2) * Real.log (n : ℝ)) (fun S' T' hlen' => ?_) hlen)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hST_ne : S' ++ T' ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hz_pos : (0 : ℝ) < (lzSize (S' ++ T') : ℝ) := by exact_mod_cast lzSize_pos hST_ne
  rw [div_le_iff₀ hz_pos]
  have hTS_len : (T' ++ S').length ≤ n := by simp only [List.length_append] at hlen' ⊢; omega
  have hδS := substringComplexity_mono_infix (List.prefix_append S' T').isInfix
  have hδT := substringComplexity_mono_infix (List.suffix_append S' T').isInfix
  have hδ1 := one_le_substringComplexity hST_ne
  have hδTS : substringComplexity (T' ++ S') ≤ 3 * substringComplexity (S' ++ T') := by
    linarith [delta_concatenation T' S']
  have hδz := substringComplexity_le_lzSize (S' ++ T')
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hcoeff : 0 ≤ (21 / Real.log 2) * Real.log (n : ℝ) := by positivity
  calc
    (lzSize (T' ++ S') : ℝ)
      ≤ (21 / Real.log 2) * substringComplexity (T' ++ S') * Real.log (n : ℝ) :=
        lzSize_le_delta_log_of_length_le hn2 hTS_len
    _ ≤ (21 / Real.log 2) * (3 * (lzSize (S' ++ T') : ℝ)) * Real.log (n : ℝ) := by nlinarith
    _ = (63 / Real.log 2) * Real.log (n : ℝ) * (lzSize (S' ++ T') : ℝ) := by ring

/-- **Corollary (Sensitivity to Substring Deletion)** (`main.tex` lines 534--548):
`DSub_z(n) ∈ Θ(log n)`. -/
theorem dSub_z_isTheta {γ : Type*} [Infinite γ] :
    (fun n : ℕ => dSub (fun S : List γ => (lzSize S : ℝ)) n) =Θ[atTop]
      (fun n : ℕ => Real.log (n : ℝ)) := by
  refine isTheta_log_of_isBigO_and_lower (upper_bounds (α := γ)).2.1 ?_
  obtain ⟨c, hc, N, hN⟩ := truncate_sensitivity_lowerbound (γ := γ)
  refine ⟨c, hc, max N 2, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨S, T, hlen, hratio⟩ := hN n (le_trans (le_max_left _ _) hn)
  have hle := le_dSub (f := fun X : List γ => (lzSize X : ℝ))
    (M := (63 / Real.log 2) * Real.log (n : ℝ)) (A := []) (B := S) (C := T) (fun A B C hlen' => ?_)
    (by simpa using hlen)
  · simpa using hratio.trans hle
  · have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hABC_ne : A ++ B ++ C ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hz_pos : (0 : ℝ) < (lzSize (A ++ B ++ C) : ℝ) := by exact_mod_cast lzSize_pos hABC_ne
    rw [div_le_iff₀ hz_pos]
    have hAC_len : (A ++ C).length ≤ n := by simp only [List.length_append] at hlen' ⊢; omega
    have hδA := substringComplexity_mono_infix
      ((List.prefix_append A B).trans (List.prefix_append _ C)).isInfix
    have hδC := substringComplexity_mono_infix (List.suffix_append (A ++ B) C).isInfix
    have hδ1 := one_le_substringComplexity hABC_ne
    have hδAC : substringComplexity (A ++ C) ≤ 3 * substringComplexity (A ++ B ++ C) := by
      linarith [delta_concatenation A C]
    have hδz := substringComplexity_le_lzSize (A ++ B ++ C)
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hcoeff : 0 ≤ (21 / Real.log 2) * Real.log (n : ℝ) := by positivity
    calc
      (lzSize (A ++ C) : ℝ)
        ≤ (21 / Real.log 2) * substringComplexity (A ++ C) * Real.log (n : ℝ) :=
          lzSize_le_delta_log_of_length_le hn2 hAC_len
      _ ≤ (21 / Real.log 2) * (3 * (lzSize (A ++ B ++ C) : ℝ)) * Real.log (n : ℝ) := by nlinarith
      _ = (63 / Real.log 2) * Real.log (n : ℝ) * (lzSize (A ++ B ++ C) : ℝ) := by ring

end PrefixDeletionLowerBounds

end Papers.arxiv_2608_03351
