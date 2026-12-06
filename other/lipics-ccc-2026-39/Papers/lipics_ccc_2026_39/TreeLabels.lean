module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalev Ben-David, M. H. Ebtehaj, "Faux
   Determinism", lipics-ccc-2026-39, DOI: https://doi.org/10.4230/LIPIcs.CCC.2026.39. Original
   paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.Weight
public import Mathlib.Algebra.Order.ZeroLEOne
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.OfMap
public import Mathlib.Order.PiLex
public import Mathlib.Order.Basic
public import Mathlib.Order.Hom.Basic
import Papers.lipics_ccc_2026_39.Defs
import Mathlib.Data.Fintype.Pi

/-!
# Complete Binary Tree Labels and In-Order Traversal

This module formalizes the binary tree label alphabet `{1, *, 0}`, lexicographic order,
in-order rank equivalence, and Proposition 12(i) for the Tree of ORs construction in Section 3.1
of Shalev Ben-David and M. H. Ebtehaj, *Faux Determinism* (LIPIcs CCC 2026,
DOI `10.4230/LIPIcs.CCC.2026.39`), on standard Lean axioms.

## Main definitions

- `TreeSym`, `TreeLabel`, `LeafLabel`, `InternalLabel`: complete binary tree labels in
  `{0,1}^r *^{d-r}` (`0 ≤ r ≤ d`), lexicographic linear order extending `1 < * < 0`,
  in-order rank `inOrderRank : TreeLabel d ≃o Fin (2 ^ (d + 1) - 1)`, `nthLeaf`, `nthInternal`,
  `leafEquiv`, `internalEquiv`, and `rightmostLeaf`.

## Main results

- `prop_12_between_leaves`, `prop_12_internal_between`: Proposition 12(i).
-/

public section

namespace Papers.lipics_ccc_2026_39

open Cslib Cslib.BitString QueryComplexity

/-! ### Tree symbols and labels (Definition 11, Proposition 12) -/

/-- The three-letter alphabet `{1, *, 0}` ordered by `1 < * < 0` for in-order traversal of the
complete binary tree of depth `d` (Proposition 12). -/
inductive TreeSym : Type
  | one | star | zero
  deriving DecidableEq, Repr

attribute [nolint defsWithUnderscore] instDecidableEqTreeSym instReprTreeSym instReprTreeSym.repr

/-- Ordinal code of `TreeSym` realizing `1 < * < 0`. -/
@[nolint defsWithUnderscore]
def TreeSym.toFin : TreeSym → Fin 3
  | .one => 0
  | .star => 1
  | .zero => 2

lemma TreeSym.toFin_injective : Function.Injective TreeSym.toFin := by
  intro a b h; cases a <;> cases b <;> simp_all [TreeSym.toFin]

@[nolint defsWithUnderscore]
instance : LinearOrder TreeSym := LinearOrder.lift' TreeSym.toFin TreeSym.toFin_injective

@[simp] lemma TreeSym.one_lt_star : TreeSym.one < TreeSym.star := by
  change TreeSym.toFin .one < TreeSym.toFin .star; decide

@[simp] lemma TreeSym.star_lt_zero : TreeSym.star < TreeSym.zero := by
  change TreeSym.toFin .star < TreeSym.toFin .zero; decide

@[simp] lemma TreeSym.one_lt_zero : TreeSym.one < TreeSym.zero :=
  TreeSym.one_lt_star.trans TreeSym.star_lt_zero

/-- Convert a boolean (`true` = `1`, `false` = `0`) into `TreeSym`. -/
@[nolint defsWithUnderscore]
def TreeSym.ofBool : Bool → TreeSym
  | true => .one
  | false => .zero

@[simp] lemma TreeSym.ofBool_true : TreeSym.ofBool true = TreeSym.one := by
  unfold TreeSym.ofBool; rfl

@[simp] lemma TreeSym.ofBool_false : TreeSym.ofBool false = TreeSym.zero := by
  unfold TreeSym.ofBool; rfl

lemma TreeSym.ofBool_injective : Function.Injective TreeSym.ofBool := by
  intro a b h; cases a <;> cases b <;> simp_all [TreeSym.ofBool]

lemma TreeSym.ofBool_ne_star (b : Bool) : TreeSym.ofBool b ≠ TreeSym.star := by cases b <;> simp

/-- A vertex label `z ∈ {0,1}^r *^{d-r}` (`0 ≤ r ≤ d`) in the complete binary tree of depth `d`:
`len` is the depth `r` and `bits` stores the branch bits (`true` = left/`1`, `false` = right/`0`)
padded canonically with `false` at positions `≥ r`. -/
@[ext]
structure TreeLabel (d : ℕ) : Type where
  /-- Depth `r ≤ d` of the vertex. -/
  len : Fin (d + 1)
  /-- Branch bits `b₁, …, b_r` padded with `false` for indices `≥ r`. -/
  bits : Fin d → Bool
  /-- Canonical padding condition beyond depth `len`. -/
  bits_pad : ∀ i : Fin d, len.1 ≤ i.1 → bits i = false
  deriving DecidableEq

attribute [nolint defsWithUnderscore] TreeLabel.len TreeLabel.bits
  instDecidableEqTreeLabel instDecidableEqTreeLabel.decEq

/-- Symbol at coordinate `i : Fin d` of `z ∈ {0,1}^r *^{d-r}`: `bits i` if `i < r`, else `*`. -/
@[nolint defsWithUnderscore]
def TreeLabel.symAt {d : ℕ} (z : TreeLabel d) (i : Fin d) : TreeSym :=
  if i.1 < z.len.1 then TreeSym.ofBool (z.bits i) else .star

lemma TreeLabel.symAt_of_lt {d : ℕ} (z : TreeLabel d) {i : Fin d} (h : i.1 < z.len.1) :
    z.symAt i = TreeSym.ofBool (z.bits i) := by
  change (if i.1 < z.len.1 then TreeSym.ofBool (z.bits i) else .star) = _
  split_ifs
  rfl

lemma TreeLabel.symAt_of_ge {d : ℕ} (z : TreeLabel d) {i : Fin d} (h : z.len.1 ≤ i.1) :
    z.symAt i = .star := by
  change (if i.1 < z.len.1 then TreeSym.ofBool (z.bits i) else .star) = _
  split_ifs with hlt
  · omega
  · rfl

lemma TreeLabel.symAt_injective {d : ℕ} : Function.Injective (fun z : TreeLabel d => z.symAt) := by
  intro z₁ z₂ h
  have hle : ∀ a b : TreeLabel d, a.symAt = b.symAt → a.len.1 ≤ b.len.1 := fun a b hab => by
    by_contra hlt; have hlt' : b.len.1 < a.len.1 := not_le.mp hlt
    have hi : b.len.1 < d := lt_of_lt_of_le hlt' (Nat.le_of_lt_succ a.len.2)
    have h1 : a.symAt ⟨b.len.1, hi⟩ = b.symAt ⟨b.len.1, hi⟩ := congrFun hab _
    rw [TreeLabel.symAt_of_lt a hlt', TreeLabel.symAt_of_ge b le_rfl] at h1
    exact TreeSym.ofBool_ne_star _ h1
  have hlen : z₁.len = z₂.len := Fin.ext (le_antisymm (hle z₁ z₂ h) (hle z₂ z₁ h.symm))
  refine TreeLabel.ext hlen (funext fun i => ?_)
  by_cases hi : i.1 < z₁.len.1
  · have h1 : z₁.symAt i = z₂.symAt i := congrFun h i
    rw [TreeLabel.symAt_of_lt z₁ hi, TreeLabel.symAt_of_lt z₂ (hlen ▸ hi)] at h1
    exact TreeSym.ofBool_injective h1
  · rw [z₁.bits_pad i (le_of_not_gt hi), z₂.bits_pad i (hlen ▸ le_of_not_gt hi)]

/-- Equivalence between `TreeLabel d` and `Σ r : Fin (d + 1), Fin r.1 → Bool`. -/
@[nolint defsWithUnderscore]
def TreeLabel.equivSigma (d : ℕ) :
    TreeLabel d ≃ Σ r : Fin (d + 1), Fin r.1 → Bool where
  toFun z := ⟨z.len, fun j => z.bits ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_lt_succ z.len.2)⟩⟩
  invFun p :=
    ⟨p.1, fun i => if h : i.1 < p.1.1 then p.2 ⟨i.1, h⟩ else false,
      fun i hi => by simp [not_lt.mpr hi]⟩
  left_inv z := by
    dsimp only; apply TreeLabel.ext
    · rfl
    · funext i
      by_cases h : i.1 < z.len.1
      · simp [h]
      · simp [h, z.bits_pad i (le_of_not_gt h)]
  right_inv p := by refine Sigma.ext rfl (heq_of_eq ?_); funext j; simp [j.2]

@[nolint defsWithUnderscore]
instance (d : ℕ) : Fintype (TreeLabel d) :=
  Fintype.ofEquiv _ (TreeLabel.equivSigma d).symm

/-- Number of vertices in the complete binary tree of depth `d`: `2^(d + 1) - 1`. -/
lemma card_treeLabel (d : ℕ) : Fintype.card (TreeLabel d) = 2 ^ (d + 1) - 1 := by
  rw [Fintype.card_congr (TreeLabel.equivSigma d), Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hsum : ∀ m : ℕ, (∑ r : Fin (m + 1), 2 ^ r.1) = 2 ^ (m + 1) - 1 := by
    intro m; induction m with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last, ih]
      have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
      have : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
      omega
  exact hsum d

/-- Lexicographic linear order on `TreeLabel d` extending `1 < * < 0` on `TreeSym`. -/
@[nolint defsWithUnderscore]
noncomputable instance (d : ℕ) : LinearOrder (TreeLabel d) :=
  LinearOrder.lift' (fun z : TreeLabel d => toLex z.symAt)
    (fun _ _ h => TreeLabel.symAt_injective (by simpa using h))

lemma TreeLabel.lt_iff_lex {d : ℕ} {z₁ z₂ : TreeLabel d} :
    z₁ < z₂ ↔ ∃ i : Fin d, (∀ j : Fin d, j < i → z₁.symAt j = z₂.symAt j) ∧
      z₁.symAt i < z₂.symAt i := Iff.rfl

/-- Prefix of a tree label `z` of length `k ≤ z.len.1`. -/
@[nolint defsWithUnderscore]
def TreeLabel.take {d : ℕ} (z : TreeLabel d) (k : ℕ) (hk : k ≤ z.len.1) : TreeLabel d where
  len := ⟨k, lt_of_le_of_lt hk z.len.2⟩
  bits := fun i => if i.1 < k then z.bits i else false
  bits_pad := fun i hi => by dsimp only at hi; simp [not_lt.mpr hi]

@[simp] lemma TreeLabel.len_take {d : ℕ} (z : TreeLabel d) (k : ℕ) (hk : k ≤ z.len.1) :
    (z.take k hk).len.1 = k := by cases z; unfold TreeLabel.take; rfl

@[simp] lemma TreeLabel.bits_take {d : ℕ} (z : TreeLabel d) (k : ℕ) (hk : k ≤ z.len.1)
    (i : Fin d) : (z.take k hk).bits i = if i.1 < k then z.bits i else false := by
  cases z; unfold TreeLabel.take; rfl

/-- The root vertex `*^{d}` of depth `0`. -/
@[nolint defsWithUnderscore]
def TreeLabel.root (d : ℕ) : TreeLabel d where
  len := ⟨0, Nat.zero_lt_succ d⟩
  bits := fun _ => false
  bits_pad := fun _ _ => rfl

@[simp] lemma TreeLabel.len_root (d : ℕ) : (TreeLabel.root d).len.1 = 0 := by
  unfold TreeLabel.root; rfl

@[simp] lemma TreeLabel.bits_root (d : ℕ) (i : Fin d) : (TreeLabel.root d).bits i = false := by
  unfold TreeLabel.root; rfl

/-- Leaves of the depth-`d` tree: vertices at depth `d`. -/
@[nolint defsWithUnderscore]
abbrev LeafLabel (d : ℕ) : Type := { z : TreeLabel d // z.len.1 = d }

/-- Internal vertices of the depth-`d` tree: vertices at depth `< d`. -/
@[nolint defsWithUnderscore]
abbrev InternalLabel (d : ℕ) : Type := { z : TreeLabel d // z.len.1 < d }

/-- Child of an internal vertex `z` on branch `b` (`true` = left/`1`, `false` = right/`0`). -/
@[nolint defsWithUnderscore]
def InternalLabel.child {d : ℕ} (z : InternalLabel d) (b : Bool) : TreeLabel d where
  len := ⟨z.1.len.1 + 1, Nat.succ_lt_succ z.2⟩
  bits := fun i => if i.1 = z.1.len.1 then b else z.1.bits i
  bits_pad := fun i hi => by
    dsimp only at hi
    have hne : i.1 ≠ z.1.len.1 := by omega
    simp [hne, z.1.bits_pad i (by omega)]

@[simp] lemma InternalLabel.len_child {d : ℕ} (z : InternalLabel d) (b : Bool) :
    (z.child b).len.1 = z.1.len.1 + 1 := by unfold InternalLabel.child; rfl

@[simp] lemma InternalLabel.bits_child {d : ℕ} (z : InternalLabel d) (b : Bool) (i : Fin d) :
    (z.child b).bits i = if i.1 = z.1.len.1 then b else z.1.bits i := by
  unfold InternalLabel.child; rfl

/-! ### In-order rank isomorphism and Proposition 12(i) -/

/-- Natural-number in-order rank `0, …, 2^(d+1) - 2` of `z ∈ {0,1}^r *^{d-r}`:
`rankNat(z) = (∑_{j < r, b_j = 0} 2^{d - j}) + (2^{d - r} - 1)`. -/
@[nolint defsWithUnderscore]
def TreeLabel.rankNat {d : ℕ} (z : TreeLabel d) : ℕ :=
  (∑ j : Fin d, if j.1 < z.len.1 ∧ z.bits j = false then 2 ^ (d - j.1) else 0) +
    (2 ^ (d - z.len.1) - 1)

private lemma rankNat_tail_bound (d m r : ℕ) (hrm : m ≤ r) (hr : r ≤ d) (b : Fin d → Bool) :
    (∑ j : Fin d, if m ≤ j.1 ∧ j.1 < r ∧ b j = false then 2 ^ (d - j.1) else 0) +
      2 ^ (d - r + 1) ≤ 2 ^ (d - m + 1) := by
  induction r with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0
    rw [Finset.sum_eq_zero (fun j _ => ite_eq_right_iff.mpr fun h => by omega), zero_add]
  | succ k ih =>
    by_cases hmk : m = k + 1
    · subst hmk
      rw [Finset.sum_eq_zero (fun j _ => ite_eq_right_iff.mpr fun h => by omega), zero_add]
    · have hmle : m ≤ k := by omega
      have ihk := ih hmle (by omega)
      have hsplit :
          (∑ j : Fin d, if m ≤ j.1 ∧ j.1 < k + 1 ∧ b j = false then 2 ^ (d - j.1) else 0) =
          (∑ j : Fin d, if m ≤ j.1 ∧ j.1 < k ∧ b j = false then 2 ^ (d - j.1) else 0) +
          (if b ⟨k, by omega⟩ = false then 2 ^ (d - k) else 0) := by
        have hpt : ∀ j : Fin d,
            (if m ≤ j.1 ∧ j.1 < k + 1 ∧ b j = false then 2 ^ (d - j.1) else 0) =
            (if m ≤ j.1 ∧ j.1 < k ∧ b j = false then 2 ^ (d - j.1) else 0) +
            (if j = ⟨k, by omega⟩ then (if b j = false then 2 ^ (d - j.1) else 0) else 0) := by
          intro j; by_cases hj : j = ⟨k, by omega⟩
          · subst hj; simp [hmle]
          · have hne : j.1 ≠ k := fun h => hj (Fin.ext h)
            simp [hj, show j.1 < k + 1 ↔ j.1 < k by omega]
        simp_rw [hpt, Finset.sum_add_distrib]; congr 1; simp
      rw [hsplit]
      have hsub1 : d - k = d - (k + 1) + 1 := by omega
      have hsub2 : d - k + 1 = (d - (k + 1) + 1) + 1 := by omega
      have hpow : 2 ^ (d - k + 1) = 2 ^ (d - (k + 1) + 1) + 2 ^ (d - (k + 1) + 1) := by
        rw [hsub2, pow_succ]; ring
      by_cases hb : b ⟨k, by omega⟩ = false
      · rw [ite_eq_left_iff.mpr (fun h => (h hb).elim), hsub1]; linarith [ihk, hpow]
      · rw [ite_eq_right_iff.mpr (fun h => (hb h).elim), add_zero]
        linarith [ihk, hpow, Nat.zero_le (2 ^ (d - (k + 1) + 1))]

lemma TreeLabel.rankNat_lt {d : ℕ} (z : TreeLabel d) : z.rankNat < 2 ^ (d + 1) - 1 := by
  unfold TreeLabel.rankNat
  have hb := rankNat_tail_bound d 0 z.len.1 (Nat.zero_le _) (Nat.le_of_lt_succ z.len.2) z.bits
  have h0 : (∑ j : Fin d, if 0 ≤ j.1 ∧ j.1 < z.len.1 ∧ z.bits j = false then 2 ^ (d - j.1) else 0) =
      ∑ j : Fin d, if j.1 < z.len.1 ∧ z.bits j = false then 2 ^ (d - j.1) else 0 :=
    Finset.sum_congr rfl fun j _ => by simp
  rw [h0, Nat.sub_zero] at hb
  have h1 : 1 ≤ 2 ^ (d - z.len.1) := Nat.one_le_pow _ _ (by omega)
  have : 2 ^ (d - z.len.1 + 1) = 2 ^ (d - z.len.1) + 2 ^ (d - z.len.1) := by
    rw [pow_succ]; ring
  omega

private lemma rankNat_split {d : ℕ} (z : TreeLabel d) (m : ℕ) :
    z.rankNat =
      (∑ j : Fin d, if j.1 < m ∧ j.1 < z.len.1 ∧ z.bits j = false then 2 ^ (d - j.1) else 0) +
      ((∑ j : Fin d, if m ≤ j.1 ∧ j.1 < z.len.1 ∧ z.bits j = false then 2 ^ (d - j.1) else 0) +
        (2 ^ (d - z.len.1) - 1)) := by
  unfold TreeLabel.rankNat; rw [← add_assoc]; congr 1; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : j.1 < m
  · simp [h, not_le.mpr h]
  · simp [h, le_of_not_gt h]

private lemma lex_diff_le_len {d : ℕ} {a b : TreeLabel d} {i : Fin d}
    (hpref : ∀ j : Fin d, j < i → a.symAt j = b.symAt j) (hne : a.symAt i ≠ b.symAt i) :
    i.1 ≤ a.len.1 := by
  by_contra hgt; have h1 : a.len.1 < i.1 := not_le.mp hgt
  have hsame := hpref ⟨a.len.1, lt_trans h1 i.2⟩ h1
  rw [TreeLabel.symAt_of_ge a le_rfl] at hsame
  have hb : b.len.1 ≤ a.len.1 := by
    by_contra h2; rw [TreeLabel.symAt_of_lt b (not_le.mp h2)] at hsame
    exact TreeSym.ofBool_ne_star _ hsame.symm
  rw [TreeLabel.symAt_of_ge a (le_of_lt h1),
    TreeLabel.symAt_of_ge b (le_trans hb (le_of_lt h1))] at hne
  exact hne rfl

/-- `rankNat` is strictly monotone with respect to the lexicographic order on `TreeLabel d`. -/
lemma TreeLabel.rankNat_strictMono {d : ℕ} : StrictMono (TreeLabel.rankNat (d := d)) := by
  intro z₁ z₂ hlt; rw [TreeLabel.lt_iff_lex] at hlt; obtain ⟨i, hpref, hlt_i⟩ := hlt
  have hi₁ : i.1 ≤ z₁.len.1 := lex_diff_le_len hpref (ne_of_lt hlt_i)
  have hi₂ : i.1 ≤ z₂.len.1 := lex_diff_le_len (fun j hj => (hpref j hj).symm) (ne_of_gt hlt_i)
  have hpref_eq :
      (∑ j : Fin d, if j.1 < i.1 ∧ j.1 < z₁.len.1 ∧ z₁.bits j = false then 2 ^ (d - j.1) else 0) =
      (∑ j : Fin d, if j.1 < i.1 ∧ j.1 < z₂.len.1 ∧ z₂.bits j = false then 2 ^ (d - j.1) else 0) :=
    Finset.sum_congr rfl fun j _ => by
      by_cases hj : j.1 < i.1
      · have hj₁ := lt_of_lt_of_le hj hi₁; have hj₂ := lt_of_lt_of_le hj hi₂
        have hsym := hpref j hj
        rw [TreeLabel.symAt_of_lt z₁ hj₁, TreeLabel.symAt_of_lt z₂ hj₂] at hsym
        rw [TreeSym.ofBool_injective hsym]; simp [hj, hj₁, hj₂]
      · simp [hj]
  rw [rankNat_split z₁ i.1, rankNat_split z₂ i.1, hpref_eq]
  apply Nat.add_lt_add_left
  have htail_split : ∀ (z : TreeLabel d) (hi : i.1 < z.len.1),
      (∑ j : Fin d, if i.1 ≤ j.1 ∧ j.1 < z.len.1 ∧ z.bits j = false then 2 ^ (d - j.1) else 0) +
        (2 ^ (d - z.len.1) - 1) =
      (if z.bits i = false then 2 ^ (d - i.1) else 0) +
      ((∑ j : Fin d,
          if i.1 + 1 ≤ j.1 ∧ j.1 < z.len.1 ∧ z.bits j = false then 2 ^ (d - j.1) else 0) +
        (2 ^ (d - z.len.1) - 1)) := by
    intro z hi; rw [← add_assoc]; congr 1
    have hpt : ∀ j : Fin d,
        (if i.1 ≤ j.1 ∧ j.1 < z.len.1 ∧ z.bits j = false then 2 ^ (d - j.1) else 0) =
        (if j = i then (if z.bits j = false then 2 ^ (d - j.1) else 0) else 0) +
        (if i.1 + 1 ≤ j.1 ∧ j.1 < z.len.1 ∧ z.bits j = false then 2 ^ (d - j.1) else 0) := by
      intro j; by_cases hj : j = i
      · subst hj; simp [hi]
      · have hne : j.1 ≠ i.1 := fun h => hj (Fin.ext h)
        simp [hj, show i.1 ≤ j.1 ↔ i.1 + 1 ≤ j.1 by omega]
    simp_rw [hpt, Finset.sum_add_distrib]; congr 1; simp
  have htail_ge : ∀ (z : TreeLabel d) (hi : z.len.1 = i.1),
      (∑ j : Fin d, if i.1 ≤ j.1 ∧ j.1 < z.len.1 ∧ z.bits j = false then 2 ^ (d - j.1) else 0) +
        (2 ^ (d - z.len.1) - 1) = 2 ^ (d - i.1) - 1 := fun z hi => by
    rw [Finset.sum_eq_zero (fun j _ => ite_eq_right_iff.mpr fun h => by omega), zero_add, hi]
  have htail_lt : ∀ (z : TreeLabel d) (hi : i.1 < z.len.1),
      (∑ j : Fin d,
        if i.1 + 1 ≤ j.1 ∧ j.1 < z.len.1 ∧ z.bits j = false then 2 ^ (d - j.1) else 0) +
        (2 ^ (d - z.len.1) - 1) < 2 ^ (d - i.1) - 1 := fun z hi => by
    have hb := rankNat_tail_bound d (i.1 + 1) z.len.1 hi (Nat.le_of_lt_succ z.len.2) z.bits
    rw [show d - (i.1 + 1) + 1 = d - i.1 by omega] at hb
    have h1 : 1 ≤ 2 ^ (d - z.len.1) := Nat.one_le_pow _ _ (by omega)
    have : 2 ^ (d - z.len.1 + 1) = 2 ^ (d - z.len.1) + 2 ^ (d - z.len.1) := by
      rw [pow_succ]; ring
    omega
  by_cases h1 : i.1 < z₁.len.1
  · by_cases h2 : i.1 < z₂.len.1
    · rw [TreeLabel.symAt_of_lt z₁ h1, TreeLabel.symAt_of_lt z₂ h2] at hlt_i
      cases hb1 : z₁.bits i <;> cases hb2 : z₂.bits i
      · rw [hb1, hb2] at hlt_i; exact (lt_irrefl _ hlt_i).elim
      · rw [hb1, hb2, TreeSym.ofBool_false, TreeSym.ofBool_true] at hlt_i
        exact (not_lt_of_gt TreeSym.one_lt_zero hlt_i).elim
      · rw [htail_split z₁ h1, htail_split z₂ h2, hb1, hb2]
        simp only [Bool.true_eq_false, ↓reduceIte, zero_add]; have := htail_lt z₁ h1; omega
      · rw [hb1, hb2] at hlt_i; exact (lt_irrefl _ hlt_i).elim
    · rw [TreeLabel.symAt_of_lt z₁ h1, TreeLabel.symAt_of_ge z₂ (by omega)] at hlt_i
      cases hb1 : z₁.bits i
      · rw [hb1, TreeSym.ofBool_false] at hlt_i
        exact (not_lt_of_gt TreeSym.star_lt_zero hlt_i).elim
      · rw [htail_split z₁ h1, htail_ge z₂ (by omega), hb1]
        simp only [Bool.true_eq_false, ↓reduceIte, zero_add]; exact htail_lt z₁ h1
  · have h2 : i.1 < z₂.len.1 := by
      by_contra h2'
      rw [TreeLabel.symAt_of_ge z₁ (by omega), TreeLabel.symAt_of_ge z₂ (not_lt.mp h2')] at hlt_i
      exact lt_irrefl _ hlt_i
    rw [TreeLabel.symAt_of_ge z₁ (by omega), TreeLabel.symAt_of_lt z₂ h2] at hlt_i
    cases hb2 : z₂.bits i
    · rw [htail_ge z₁ (by omega), htail_split z₂ h2, hb2]; simp only [↓reduceIte]
      have hpos : 1 ≤ 2 ^ (d - i.1) := Nat.one_le_pow _ _ (by omega); omega
    · rw [hb2, TreeSym.ofBool_true] at hlt_i
      exact (not_lt_of_gt TreeSym.one_lt_star hlt_i).elim

/-- The in-order rank isomorphism `TreeLabel d ≃o Fin (2 ^ (d + 1) - 1)` induced by the
lexicographic order extending `1 < * < 0` (Proposition 12). -/
@[nolint defsWithUnderscore]
noncomputable def inOrderRank (d : ℕ) : TreeLabel d ≃o Fin (2 ^ (d + 1) - 1) := by
  let f : TreeLabel d → Fin (2 ^ (d + 1) - 1) := fun z => ⟨z.rankNat, z.rankNat_lt⟩
  have hsm : StrictMono f := fun _ _ hab => TreeLabel.rankNat_strictMono hab
  have hsurj : Function.Surjective f := by
    have hcard : Fintype.card (TreeLabel d) = Fintype.card (Fin (2 ^ (d + 1) - 1)) := by
      rw [card_treeLabel, Fintype.card_fin]
    exact (Fintype.bijective_iff_injective_and_card f).mpr ⟨hsm.injective, hcard⟩ |>.2
  exact StrictMono.orderIsoOfSurjective f hsm hsurj

@[simp] lemma inOrderRank_val {d : ℕ} (z : TreeLabel d) : (inOrderRank d z).1 = z.rankNat := by
  cases z; unfold inOrderRank; rfl

/-- Parity characterization of `rankNat`: leaves have even rank, internal nodes have odd rank. -/
lemma TreeLabel.rankNat_mod_two {d : ℕ} (z : TreeLabel d) :
    z.rankNat % 2 = if z.len.1 = d then 0 else 1 := by
  unfold TreeLabel.rankNat
  have hsum_even :
      2 ∣ ∑ j : Fin d, if j.1 < z.len.1 ∧ z.bits j = false then 2 ^ (d - j.1) else 0 := by
    apply Finset.dvd_sum; intro j _
    split_ifs
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 1 ≤ d - j.1 by omega)
      rw [hk, add_comm, pow_succ]; exact dvd_mul_left 2 _
    · exact dvd_zero 2
  obtain ⟨q, hq⟩ := hsum_even; rw [hq]
  by_cases hd : z.len.1 = d
  · simp [hd]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 1 ≤ d - z.len.1 by have := z.len.2; omega)
    have hpow : 2 ^ (d - z.len.1) = 2 * 2 ^ k := by rw [hk, add_comm, pow_succ, mul_comm]
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by omega)
    simp only [hd, ↓reduceIte]; omega

private lemma two_mul_lt_pow_succ {d a : ℕ} (h : a < 2 ^ d) : 2 * a < 2 ^ (d + 1) - 1 := by
  have : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ, mul_comm]
  omega

private lemma two_mul_add_one_lt_pow_succ {d a : ℕ} (h : a < 2 ^ d - 1) :
    2 * a + 1 < 2 ^ (d + 1) - 1 := by
  have : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ, mul_comm]
  have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by omega)
  omega

/-- The `ℓ`-th leaf (0-based, `ℓ : Fin (2 ^ d)`) in the `1 < * < 0` order (`⟨ℓ + 1⟩` in 1-based
notation): its in-order rank is `2 * ℓ`. -/
@[nolint defsWithUnderscore]
noncomputable def nthLeaf {d : ℕ} (ℓ : Fin (2 ^ d)) : LeafLabel d :=
  ⟨(inOrderRank d).symm ⟨2 * ℓ.1, two_mul_lt_pow_succ ℓ.2⟩, by
    have hmod := TreeLabel.rankNat_mod_two
      ((inOrderRank d).symm ⟨2 * ℓ.1, two_mul_lt_pow_succ ℓ.2⟩)
    have hval : ((inOrderRank d).symm ⟨2 * ℓ.1, two_mul_lt_pow_succ ℓ.2⟩).rankNat = 2 * ℓ.1 := by
      rw [← inOrderRank_val, (inOrderRank d).apply_symm_apply]
    rw [hval] at hmod
    by_contra hne; rw [ite_eq_right_iff.mpr fun h => (hne h).elim] at hmod; omega⟩

/-- The `ℓ`-th internal vertex (0-based, `ℓ : Fin (2 ^ d - 1)`) in the `1 < * < 0` order: its
in-order rank is `2 * ℓ + 1`. -/
@[nolint defsWithUnderscore]
noncomputable def nthInternal {d : ℕ} (ℓ : Fin (2 ^ d - 1)) : InternalLabel d :=
  ⟨(inOrderRank d).symm ⟨2 * ℓ.1 + 1, two_mul_add_one_lt_pow_succ ℓ.2⟩, by
    have hmod := TreeLabel.rankNat_mod_two
      ((inOrderRank d).symm ⟨2 * ℓ.1 + 1, two_mul_add_one_lt_pow_succ ℓ.2⟩)
    have hval : ((inOrderRank d).symm
        ⟨2 * ℓ.1 + 1, two_mul_add_one_lt_pow_succ ℓ.2⟩).rankNat = 2 * ℓ.1 + 1 := by
      rw [← inOrderRank_val, (inOrderRank d).apply_symm_apply]
    rw [hval] at hmod
    have hle := Nat.le_of_lt_succ
      ((inOrderRank d).symm ⟨2 * ℓ.1 + 1, two_mul_add_one_lt_pow_succ ℓ.2⟩).len.2
    by_contra hlt
    have heq : ((inOrderRank d).symm
        ⟨2 * ℓ.1 + 1, two_mul_add_one_lt_pow_succ ℓ.2⟩).len.1 = d := by omega
    rw [ite_eq_left_iff.mpr fun h => (h heq).elim] at hmod; omega⟩

lemma inOrderRank_nthLeaf {d : ℕ} (ℓ : Fin (2 ^ d)) :
    (inOrderRank d (nthLeaf ℓ).1).1 = 2 * ℓ.1 := by
  unfold nthLeaf; dsimp only; rw [(inOrderRank d).apply_symm_apply]

lemma inOrderRank_nthInternal {d : ℕ} (ℓ : Fin (2 ^ d - 1)) :
    (inOrderRank d (nthInternal ℓ).1).1 = 2 * ℓ.1 + 1 := by
  unfold nthInternal; dsimp only; rw [(inOrderRank d).apply_symm_apply]

/-- Order isomorphism `Fin (2 ^ d) ≃o LeafLabel d` sending `ℓ` to `nthLeaf ℓ`. -/
@[nolint defsWithUnderscore]
noncomputable def leafEquiv (d : ℕ) : Fin (2 ^ d) ≃o LeafLabel d :=
  StrictMono.orderIsoOfSurjective nthLeaf
    (fun a b hab => by
      change (nthLeaf a).1 < (nthLeaf b).1
      rw [← (inOrderRank d).lt_iff_lt, Fin.lt_def, inOrderRank_nthLeaf, inOrderRank_nthLeaf]
      exact Nat.mul_lt_mul_of_pos_left hab (by omega))
    (fun ⟨z, hz⟩ => by
      have hmod := z.rankNat_mod_two; rw [ite_eq_left_iff.mpr fun h => (h hz).elim] at hmod
      have hlt : z.rankNat / 2 < 2 ^ d := by
        have := z.rankNat_lt; have : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ, mul_comm]
        omega
      refine ⟨⟨z.rankNat / 2, hlt⟩, Subtype.ext ?_⟩
      apply (inOrderRank d).injective; apply Fin.ext
      rw [inOrderRank_nthLeaf, inOrderRank_val]; dsimp only; omega)

/-- Order isomorphism `Fin (2 ^ d - 1) ≃o InternalLabel d` sending `ℓ` to `nthInternal ℓ`. -/
@[nolint defsWithUnderscore]
noncomputable def internalEquiv (d : ℕ) : Fin (2 ^ d - 1) ≃o InternalLabel d :=
  StrictMono.orderIsoOfSurjective nthInternal
    (fun a b hab => by
      change (nthInternal a).1 < (nthInternal b).1
      rw [← (inOrderRank d).lt_iff_lt, Fin.lt_def, inOrderRank_nthInternal, inOrderRank_nthInternal]
      omega)
    (fun ⟨z, hz⟩ => by
      have hmod := z.rankNat_mod_two
      rw [ite_eq_right_iff.mpr fun h => (ne_of_lt hz h).elim] at hmod
      have hlt : z.rankNat / 2 < 2 ^ d - 1 := by
        have := z.rankNat_lt; have : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ, mul_comm]
        omega
      refine ⟨⟨z.rankNat / 2, hlt⟩, Subtype.ext ?_⟩
      apply (inOrderRank d).injective; apply Fin.ext
      rw [inOrderRank_nthInternal, inOrderRank_val]; dsimp only; omega)

@[simp] lemma leafEquiv_apply {d : ℕ} (ℓ : Fin (2 ^ d)) : leafEquiv d ℓ = nthLeaf ℓ := by
  unfold leafEquiv; rfl

@[simp] lemma internalEquiv_apply {d : ℕ} (ℓ : Fin (2 ^ d - 1)) :
    internalEquiv d ℓ = nthInternal ℓ := by unfold internalEquiv; rfl

lemma nthInternal_symm_eq {d : ℕ} (z : InternalLabel d) :
    nthInternal ((internalEquiv d).symm z) = z := by
  have h := (internalEquiv d).apply_symm_apply z; rw [internalEquiv_apply] at h; exact h

lemma card_leafLabel (d : ℕ) : Fintype.card (LeafLabel d) = 2 ^ d := by
  rw [← Fintype.card_fin (2 ^ d)]; exact Fintype.card_congr (leafEquiv d).toEquiv.symm

lemma card_internalLabel (d : ℕ) : Fintype.card (InternalLabel d) = 2 ^ d - 1 := by
  rw [← Fintype.card_fin (2 ^ d - 1)]; exact Fintype.card_congr (internalEquiv d).toEquiv.symm

/-- Equivalence between `LeafLabel d` and `BitString d`. -/
@[nolint defsWithUnderscore]
def leafLabelEquivBitString (d : ℕ) : LeafLabel d ≃ BitString d where
  toFun z := z.1.bits
  invFun b := ⟨⟨⟨d, Nat.lt_succ_self d⟩, b, fun i hi => (not_lt_of_ge hi i.2).elim⟩, rfl⟩
  left_inv z := Subtype.ext (TreeLabel.ext (Fin.ext z.2.symm) rfl)
  right_inv _ := rfl

/-- The rightmost leaf `0^d = ⟨2^d⟩` (0-based index `2^d - 1`). -/
@[expose, nolint defsWithUnderscore]
def rightmostLeaf (d : ℕ) : LeafLabel d :=
  ⟨⟨⟨d, Nat.lt_succ_self d⟩, fun _ => false, fun _ _ => rfl⟩, rfl⟩

lemma rightmostLeaf_bits (d : ℕ) (i : Fin d) : (rightmostLeaf d).1.bits i = false := rfl

private lemma geom_sum_two_pow (m : ℕ) : (∑ j : Fin m, 2 ^ (m - j.1)) = 2 * (2 ^ m - 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub, ih]
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by omega)
    have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
    omega

lemma rightmostLeaf_eq_nthLeaf (d : ℕ) :
    rightmostLeaf d = nthLeaf ⟨2 ^ d - 1, Nat.sub_lt (Nat.one_le_pow d 2 (by omega)) one_pos⟩ := by
  apply Subtype.ext; apply (inOrderRank d).injective; apply Fin.ext
  rw [inOrderRank_nthLeaf, inOrderRank_val]
  unfold rightmostLeaf TreeLabel.rankNat
  simp only [Nat.sub_self, pow_zero, add_zero]
  have hcongr :
      (∑ j : Fin d, if j.1 < d ∧ true then 2 ^ (d - j.1) else 0) = ∑ j : Fin d, 2 ^ (d - j.1) :=
    Finset.sum_congr rfl fun j _ => by simp [j.2]
  simpa using hcongr.trans (geom_sum_two_pow d)

/-- **Proposition 12(i), forward direction**: between consecutive leaves `nthLeaf ℓ` and
`nthLeaf (ℓ + 1)`, there is a unique tree label strictly between them, namely `nthInternal ℓ`. -/
theorem prop_12_between_leaves {d : ℕ} (ℓ : Fin (2 ^ d - 1)) :
    let l₁ : LeafLabel d := nthLeaf ⟨ℓ.1, lt_of_lt_of_le ℓ.2 (Nat.sub_le _ _)⟩
    let l₂ : LeafLabel d := nthLeaf ⟨ℓ.1 + 1, by
      have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by omega); omega⟩
    let z : InternalLabel d := nthInternal ℓ
    (l₁.1 < z.1 ∧ z.1 < l₂.1) ∧ ∀ w : TreeLabel d, l₁.1 < w → w < l₂.1 → w = z.1 := by
  dsimp only; refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [← (inOrderRank d).lt_iff_lt, Fin.lt_def, inOrderRank_nthLeaf, inOrderRank_nthInternal]
    dsimp only; omega
  · rw [← (inOrderRank d).lt_iff_lt, Fin.lt_def, inOrderRank_nthInternal, inOrderRank_nthLeaf]
    dsimp only; omega
  · intro w h₁ h₂
    rw [← (inOrderRank d).lt_iff_lt, Fin.lt_def, inOrderRank_nthLeaf] at h₁ h₂
    dsimp only at h₁ h₂
    apply (inOrderRank d).injective; apply Fin.ext; rw [inOrderRank_nthInternal]; omega

/-- **Proposition 12(i), converse**: every internal node `z` lies strictly between two consecutive
leaves `z⁻ = nthLeaf k` and `z⁺ = nthLeaf (k + 1)`. -/
theorem prop_12_internal_between {d : ℕ} (z : InternalLabel d) :
    ∃ k : Fin (2 ^ d - 1),
      z = nthInternal k ∧
      (nthLeaf ⟨k.1, lt_of_lt_of_le k.2 (Nat.sub_le _ _)⟩).1 < z.1 ∧
      z.1 < (nthLeaf ⟨k.1 + 1, by
        have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by omega); omega⟩).1 := by
  let k := (internalEquiv d).symm z
  have hz : nthInternal k = z := nthInternal_symm_eq z
  have h := (prop_12_between_leaves k).1
  exact ⟨k, hz.symm, by simpa [hz] using h.1, by simpa [hz] using h.2⟩

/-- Key rank identity for Proposition 12(iii): if leaf `l` has `1` at position `k < d` and `0` at
all positions `j > k`, then `l.take k` is the immediate in-order successor of `l`. -/
lemma rankNat_take_eq_succ_of_last_one {d : ℕ} (l : LeafLabel d) {k : ℕ} (hk : k < d)
    (h1 : l.1.bits ⟨k, hk⟩ = true) (h0 : ∀ j : Fin d, k < j.1 → l.1.bits j = false) :
    (l.1.take k (by rw [l.2]; exact le_of_lt hk)).rankNat = l.1.rankNat + 1 := by
  have hk_le : k ≤ l.1.len.1 := by rw [l.2]; exact le_of_lt hk
  have hpref :
      (∑ j : Fin d, if j.1 < k ∧ j.1 < l.1.len.1 ∧ l.1.bits j = false then 2 ^ (d - j.1) else 0) =
      ∑ j : Fin d, if j.1 < (l.1.take k hk_le).len.1 ∧ (l.1.take k hk_le).bits j = false
        then 2 ^ (d - j.1) else 0 := Finset.sum_congr rfl fun j _ => by
    by_cases hj : j.1 < k
    · simp [hj, lt_of_lt_of_le hj hk_le]
    · simp [hj]
  have htail :
      (∑ j : Fin d, if k ≤ j.1 ∧ j.1 < l.1.len.1 ∧ l.1.bits j = false then 2 ^ (d - j.1) else 0) =
      2 ^ (d - k) - 2 := by
    have hcongr :
        (∑ j : Fin d, if k ≤ j.1 ∧ j.1 < l.1.len.1 ∧ l.1.bits j = false then 2 ^ (d - j.1) else 0) =
        ∑ j : Fin d, if k + 1 ≤ j.1 then 2 ^ (d - j.1) else 0 := Finset.sum_congr rfl fun j _ => by
      by_cases hjk : k < j.1
      · have hjl : j.1 < l.1.len.1 := by rw [l.2]; exact j.2
        simp [show k ≤ j.1 by omega, show k + 1 ≤ j.1 by omega, hjl, h0 j hjk]
      · by_cases heq : j.1 = k
        · have hj : j = ⟨k, hk⟩ := Fin.ext heq; subst hj; simp [h1]
        · rw [ite_eq_right_iff.mpr fun h => by omega, ite_eq_right_iff.mpr fun h => by omega]
    rw [hcongr, ← Finset.sum_filter]
    have hbij :
        (∑ j ∈ Finset.univ.filter (fun j : Fin d => k + 1 ≤ j.1), 2 ^ (d - j.1)) =
        ∑ m : Fin (d - (k + 1)), 2 ^ ((d - (k + 1)) - m.1) :=
      Finset.sum_bij (fun j hj => ⟨j.1 - (k + 1), by have := (Finset.mem_filter.mp hj).2; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun j₁ hj₁ j₂ hj₂ heq => by
          have := (Finset.mem_filter.mp hj₁).2; have := (Finset.mem_filter.mp hj₂).2
          have hv : j₁.1 - (k + 1) = j₂.1 - (k + 1) := congrArg Fin.val heq
          exact Fin.ext (by omega))
        (fun m _ => ⟨⟨k + 1 + m.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          dsimp only; omega⟩, Fin.ext (by dsimp only; omega)⟩)
        (fun j hj => by have := (Finset.mem_filter.mp hj).2; dsimp only; congr 1; omega)
    rw [hbij, geom_sum_two_pow, show d - k = (d - (k + 1)) + 1 by omega, pow_succ]
    have := Nat.one_le_pow (d - (k + 1)) 2 (by omega); omega
  rw [rankNat_split l.1 k, hpref, htail]; unfold TreeLabel.rankNat
  simp only [TreeLabel.len_take, l.2, Nat.sub_self, pow_zero, add_zero]
  have hge2 : 2 ≤ 2 ^ (d - k) := by
    rw [show d - k = (d - k - 1) + 1 by omega, pow_succ]
    have := Nat.one_le_pow (d - k - 1) 2 (by omega); omega
  omega

/-- Every leaf other than `rightmostLeaf d` has a deepest (largest-index) `true` bit. -/
lemma exists_last_one_of_ne_rightmost {d : ℕ} {l : LeafLabel d} (hl : l ≠ rightmostLeaf d) :
    ∃ k : ℕ, ∃ hk : k < d,
      l.1.bits ⟨k, hk⟩ = true ∧ ∀ j : Fin d, k < j.1 → l.1.bits j = false := by
  let S : Finset (Fin d) := Finset.univ.filter fun j : Fin d => l.1.bits j = true
  have hS : S.Nonempty := by
    by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne; apply hl
    apply Subtype.ext; apply TreeLabel.ext (Fin.ext (by simp [rightmostLeaf, l.2]))
    funext i
    have hnot : i ∉ S := by simp [hne]
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true] at hnot
    exact hnot
  let m := S.max' hS
  refine ⟨m.1, m.2, (Finset.mem_filter.mp (Finset.max'_mem S hS)).2, ?_⟩
  intro j hj; by_contra hne
  have ht : l.1.bits j = true := by
    cases hb : l.1.bits j
    · exact (hne hb).elim
    · rfl
  exact not_lt_of_ge (Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)) hj


end Papers.lipics_ccc_2026_39

end
