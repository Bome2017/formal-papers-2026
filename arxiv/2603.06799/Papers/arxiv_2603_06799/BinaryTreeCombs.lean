module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Basu, Daniel Dobak, Vojtěch Rödl,
   Marcelo Sales, "On Ramsey numbers of Steiner systems", arXiv:2603.06799,
   https://arxiv.org/abs/2603.06799. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_06799.Defs
public import TauCeti.Data.List.CommonPrefix
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Binary Trees, Leaf-Set Shapes, and Stepping-Up Coloring Rules

This module formalizes Subsection 2.1 (`\label{subsec:prelim}`, lines 356–741) and the
order-reversing symmetry argument (lines 2971–2979) of Ayush Basu, Daniel Dobak, Vojtěch Rödl,
and Marcelo Sales, *"On Ramsey numbers of Steiner systems"* (`arXiv:2603.06799`):

- The height-$N$ binary tree $T(N)$ (`TreeVertex N`) with $2^{N+1} - 1$ vertices, levels in
  $\{1, \ldots, N + 1\}$ (`treeLevel`), ancestor and left/right descendant relations
  (`IsAncestor`, `IsLeftDesc`, `IsRightDesc`), leaf bit-strings (`leafBits`, `leafVertex`),
  greatest common ancestors (`gca`), and common-ancestor levels (`delta`, `deltaFin`), together
  with the partition $X = X_L(u_X) \sqcup X_R(u_X)$ (`\label{eqn: XLXR}`) and the min-level
  identities (`\label{eqn: mindelta}`).
- Left and right combs (`IsLeftComb`, `IsRightComb`), ancestor and level projections (`ancSet`,
  `projFinSet`), $(\ell, r)$-splits and balanced splits (`IsSplit`, `IsBalancedSplit`), the
  3-element comb dichotomy, the 5-way shape classification for $k$-element leaf sets ($k \ge 4$),
  and subcomb/projection structure (`\label{fact: combstructure}`).
- The stepping-up edge-coloring rules $\chi_c$ for $k = 3$ (`chi3`, `\label{eqn: coloring3}`) and
  $k \ge 4$ (`chi4`, `\label{eqn: coloring4}`), together with the leaf-reversing involution
  `Fin.rev` swapping colors $\{2, 3\}$ with $\{1, 0\}$ and reversed ordered hypergraph copies.

## Main declarations

- `Papers.«arxiv-2603.06799».TreeVertex`: vertices of the binary tree $T(N)$ of height $N$.
- `Papers.«arxiv-2603.06799».gca`, `delta`, `deltaFin`: greatest common ancestor and its level.
- `Papers.«arxiv-2603.06799».leftPart`, `rightPart`: partition $X_L(u_X)$ and $X_R(u_X)$.
- `Papers.«arxiv-2603.06799».IsLeftComb`, `IsRightComb`: left and right combs in `Fin (2 ^ N)`.
- `Papers.«arxiv-2603.06799».ancSet`, `projFinSet`: ancestor set $a(X)$ and projection $\pi(X)$.
- `Papers.«arxiv-2603.06799».IsSplit`, `IsBalancedSplit`: $(\ell, r)$-splits and balanced splits.
- `Papers.«arxiv-2603.06799».chi3`, `chi4`: stepping-up coloring rules for $k = 3$ and $k \ge 4$.

## Source correspondence

- `ramsey_steiner.tex`, lines 358–449 (`\label{eqn: XLXR}`): `TreeVertex`, `treeLevel`,
  `IsAncestor`, `IsLeftDesc`, `IsRightDesc`, `leafBits`, `leafVertex`, `gca`, `delta`, `deltaFin`,
  `leftPart`, `rightPart`.
- `ramsey_steiner.tex`, lines 537–665 (`\label{def: comb}`, `\label{eqn: mindelta}`,
  `\label{fact: combstructure}`): `IsLeftComb`, `IsRightComb`, `ancSet`, `projFinSet`, `IsSplit`,
  `IsBalancedSplit`, subcomb and projection formulas.
- `ramsey_steiner.tex`, lines 717–741 & 2971–2979 (`\label{eqn: coloring3}`,
  `\label{eqn: coloring4}`): `chi3`, `chi4`, `Fin.rev` symmetry lemmas.
-/

public section

namespace Papers.arxiv_2603_06799

open Finset

universe u

/-! ### 1. Binary tree $T(N)$, ancestors, descendants, and leaf bit-strings -/

/-- A vertex of the binary tree $T(N)$ of height $N$, represented as a binary word of length at
most $N$. -/
abbrev TreeVertex (N : ℕ) : Type :=
  {w : List Bool // w.length ≤ N}

/-- Finite set of binary words of length at most `N`, enumerating `TreeVertex N`. -/
def treeWords : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n + 1 =>
    insert []
      ((treeWords n).map ⟨List.cons false, List.cons_injective⟩ ∪
        (treeWords n).map ⟨List.cons true, List.cons_injective⟩)

lemma mem_treeWords_iff {N : ℕ} {w : List Bool} : w ∈ treeWords N ↔ w.length ≤ N := by
  induction N generalizing w with
  | zero => simp only [treeWords, Finset.mem_singleton, Nat.le_zero, List.length_eq_zero_iff]
  | succ n ih =>
    cases w with
    | nil => simp [treeWords]
    | cons b tl => cases b <;> simp [treeWords, ih]

private lemma card_treeWords (N : ℕ) : #(treeWords N) = 2 ^ (N + 1) - 1 := by
  induction N with
  | zero => rfl
  | succ n ih =>
    have hnil : ([] : List Bool) ∉
        (treeWords n).map ⟨List.cons false, List.cons_injective⟩ ∪
          (treeWords n).map ⟨List.cons true, List.cons_injective⟩ := by simp
    have hdisj : Disjoint ((treeWords n).map ⟨List.cons false, List.cons_injective⟩)
        ((treeWords n).map ⟨List.cons true, List.cons_injective⟩) := by
      rw [Finset.disjoint_left]; intro w hw₁ hw₂
      rcases Finset.mem_map.mp hw₁ with ⟨u, _, hEq₁⟩
      rcases Finset.mem_map.mp hw₂ with ⟨v, _, hEq₂⟩
      exact Bool.false_ne_true (List.cons.inj (hEq₁.trans hEq₂.symm)).1
    rw [treeWords, Finset.card_insert_of_notMem hnil, Finset.card_union_of_disjoint hdisj,
      Finset.card_map, Finset.card_map, ih]
    have hpow : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow _ _ (by decide)
    have hpow2 : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by ring
    omega

/-- Scoped `Fintype` instance for the vertices of $T(N)$. -/
scoped instance instFintypeTreeVertex (N : ℕ) : Fintype (TreeVertex N) :=
  Fintype.ofFinset (p := {w : List Bool | w.length ≤ N}) (treeWords N) fun _ ↦ mem_treeWords_iff

/-- The binary tree $T(N)$ of height $N$ has $2^{N+1} - 1$ vertices. -/
@[simp] theorem card_treeVertex (N : ℕ) : Fintype.card (TreeVertex N) = 2 ^ (N + 1) - 1 := by
  change #(Finset.univ : Finset (TreeVertex N)) = 2 ^ (N + 1) - 1
  have hcard : #(Finset.univ : Finset (TreeVertex N)) = #(treeWords N) := by
    rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
    congr 1; ext w; simp [mem_treeWords_iff]
  rw [hcard, card_treeWords]

/-- The root vertex `[]` of $T(N)$ at level $1$. -/
def treeRoot (N : ℕ) : TreeVertex N := ⟨[], Nat.zero_le N⟩

@[simp] lemma treeRoot_val (N : ℕ) : (treeRoot N).1 = [] := by rfl

/-- The 1-indexed level $\pi(u) \in \{1, \ldots, N + 1\}$ of a vertex $u \in V(T(N))$. -/
def treeLevel {N : ℕ} (u : TreeVertex N) : ℕ := u.1.length + 1

lemma treeLevel_def {N : ℕ} (u : TreeVertex N) : treeLevel u = u.1.length + 1 := by rfl
@[simp] lemma treeLevel_root (N : ℕ) : treeLevel (treeRoot N) = 1 := by rfl
lemma one_le_treeLevel {N : ℕ} (u : TreeVertex N) : 1 ≤ treeLevel u :=
  Nat.succ_le_succ u.1.length.zero_le
lemma treeLevel_le {N : ℕ} (u : TreeVertex N) : treeLevel u ≤ N + 1 := Nat.succ_le_succ u.2

/-- `IsAncestor u v` holds when `u` is a strict prefix of `v` in $T(N)$. -/
def IsAncestor {N : ℕ} (u v : TreeVertex N) : Prop := u.1 <+: v.1 ∧ u.1.length < v.1.length
@[simp] lemma isAncestor_iff {N : ℕ} {u v : TreeVertex N} :
    IsAncestor u v ↔ u.1 <+: v.1 ∧ u.1.length < v.1.length := Iff.rfl
instance instDecidableRelIsAncestor (N : ℕ) : DecidableRel (@IsAncestor N) :=
  fun u v ↦ inferInstanceAs (Decidable (u.1 <+: v.1 ∧ u.1.length < v.1.length))

/-- `IsLeftDesc u v` ($v \in L(u)$) holds when the path from `u` to `v` passes through the left
child `u ++ [false]`. -/
def IsLeftDesc {N : ℕ} (u v : TreeVertex N) : Prop := u.1 ++ [false] <+: v.1
@[simp] lemma isLeftDesc_iff {N : ℕ} {u v : TreeVertex N} :
    IsLeftDesc u v ↔ u.1 ++ [false] <+: v.1 := Iff.rfl
instance instDecidableRelIsLeftDesc (N : ℕ) : DecidableRel (@IsLeftDesc N) :=
  fun u v ↦ inferInstanceAs (Decidable (u.1 ++ [false] <+: v.1))

/-- `IsRightDesc u v` ($v \in R(u)$) holds when the path from `u` to `v` passes through the right
child `u ++ [true]`. -/
def IsRightDesc {N : ℕ} (u v : TreeVertex N) : Prop := u.1 ++ [true] <+: v.1
@[simp] lemma isRightDesc_iff {N : ℕ} {u v : TreeVertex N} :
    IsRightDesc u v ↔ u.1 ++ [true] <+: v.1 := Iff.rfl
instance instDecidableRelIsRightDesc (N : ℕ) : DecidableRel (@IsRightDesc N) :=
  fun u v ↦ inferInstanceAs (Decidable (u.1 ++ [true] <+: v.1))

lemma IsLeftDesc.isAncestor {N : ℕ} {u v : TreeVertex N} (h : IsLeftDesc u v) : IsAncestor u v := by
  rcases h with ⟨w, hw⟩; refine ⟨⟨false :: w, by simpa using hw⟩, ?_⟩
  have hlen := congrArg List.length hw
  simp only [List.length_append, List.length_singleton] at hlen; omega

lemma IsRightDesc.isAncestor {N : ℕ} {u v : TreeVertex N} (h : IsRightDesc u v) :
    IsAncestor u v := by
  rcases h with ⟨w, hw⟩; refine ⟨⟨true :: w, by simpa using hw⟩, ?_⟩
  have hlen := congrArg List.length hw
  simp only [List.length_append, List.length_singleton] at hlen; omega

lemma IsLeftDesc.not_isRightDesc {N : ℕ} {u v : TreeVertex N} (hL : IsLeftDesc u v) :
    ¬ IsRightDesc u v := by
  rintro ⟨w₂, hw₂⟩; rcases hL with ⟨w₁, hw₁⟩
  have hcons := List.append_cancel_left (by simpa using hw₁.trans hw₂.symm :
    u.1 ++ false :: w₁ = u.1 ++ true :: w₂)
  exact Bool.false_ne_true (List.cons.inj hcons).1

lemma isAncestor_iff_isLeftDesc_or_isRightDesc {N : ℕ} {u v : TreeVertex N} :
    IsAncestor u v ↔ IsLeftDesc u v ∨ IsRightDesc u v := by
  refine ⟨fun ⟨⟨w, hw⟩, hlen⟩ ↦ ?_, fun h ↦ h.elim IsLeftDesc.isAncestor IsRightDesc.isAncestor⟩
  cases w with
  | nil => simp only [List.append_nil] at hw; rw [← hw] at hlen; exact absurd hlen (lt_irrefl _)
  | cons b tl => cases b; exacts [Or.inl ⟨tl, by simpa using hw⟩, Or.inr ⟨tl, by simpa using hw⟩]

/-- Most-significant-bit-first binary representation of length `N` for a leaf `x : Fin (2 ^ N)`. -/
def leafBits : (N : ℕ) → Fin (2 ^ N) → List Bool
  | 0, _ => []
  | m + 1, x =>
    decide (2 ^ m ≤ x.val) :: leafBits m ⟨x.val % 2 ^ m, Nat.mod_lt _ (by positivity)⟩

@[simp] lemma leafBits_zero (x : Fin (2 ^ 0)) : leafBits 0 x = [] := by rfl

@[simp] lemma leafBits_succ (m : ℕ) (x : Fin (2 ^ (m + 1))) :
    leafBits (m + 1) x =
      decide (2 ^ m ≤ x.val) :: leafBits m ⟨x.val % 2 ^ m, Nat.mod_lt _ (by positivity)⟩ := by rfl

@[simp] lemma length_leafBits (N : ℕ) (x : Fin (2 ^ N)) : (leafBits N x).length = N := by
  induction N with | zero => rfl | succ _ ih => simp [ih]

lemma leafBits_injective (N : ℕ) : Function.Injective (leafBits N) := by
  induction N with
  | zero => intro x y _; ext; have := x.isLt; have := y.isLt; omega
  | succ m ih =>
    intro x y hEq; obtain ⟨hb, htl⟩ := List.cons.injEq _ _ _ _ |>.mp hEq
    have hmod : x.val % 2 ^ m = y.val % 2 ^ m := congrArg Fin.val (ih htl)
    have hxlt : x.val < 2 * 2 ^ m := by simpa [Nat.pow_succ, Nat.mul_comm] using x.isLt
    have hylt : y.val < 2 * 2 ^ m := by simpa [Nat.pow_succ, Nat.mul_comm] using y.isLt
    by_cases hx : 2 ^ m ≤ x.val
    · have hy : 2 ^ m ≤ y.val := by simpa [hx] using hb
      rw [Nat.mod_eq_sub_mod hx, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_sub_mod hy, Nat.mod_eq_of_lt (by omega)] at hmod
      ext; omega
    · have hy : ¬ 2 ^ m ≤ y.val := by simpa [hx] using hb
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; exact Fin.ext hmod

/-- The leaf vertex of $T(N)$ corresponding to `x : Fin (2 ^ N)`. -/
def leafVertex (N : ℕ) (x : Fin (2 ^ N)) : TreeVertex N := ⟨leafBits N x, (length_leafBits N x).le⟩

@[simp] lemma leafVertex_val (N : ℕ) (x : Fin (2 ^ N)) : (leafVertex N x).1 = leafBits N x := by rfl
@[simp] lemma treeLevel_leafVertex (N : ℕ) (x : Fin (2 ^ N)) :
    treeLevel (leafVertex N x) = N + 1 := by simp [treeLevel]

/-- The greatest common ancestor $a(x, y) \in V(T(N))$ of two leaves $x, y \in \mathrm{Fin}(2^N)$,
defined as the longest common prefix of their binary strings. -/
def gca {N : ℕ} (x y : Fin (2 ^ N)) : TreeVertex N :=
  ⟨(leafBits N x).take (List.commonPrefixLength (leafBits N x) (leafBits N y)),
    (List.length_take_le' _ _).trans (length_leafBits N x).le⟩

lemma gca_val {N : ℕ} (x y : Fin (2 ^ N)) :
    (gca x y).1 =
      (leafBits N x).take (List.commonPrefixLength (leafBits N x) (leafBits N y)) := by rfl

@[simp] lemma length_gca {N : ℕ} (x y : Fin (2 ^ N)) :
    (gca x y).1.length = List.commonPrefixLength (leafBits N x) (leafBits N y) := by
  rw [gca_val, List.length_take]; exact Nat.min_eq_left (List.commonPrefixLength_le_length_left _ _)

lemma gca_comm {N : ℕ} (x y : Fin (2 ^ N)) : gca x y = gca y x := by
  ext1; rw [gca_val, gca_val, List.take_commonPrefixLength_eq, List.commonPrefixLength_comm]

@[simp] lemma gca_self {N : ℕ} (x : Fin (2 ^ N)) : gca x x = leafVertex N x := by
  ext1; rw [gca_val, List.commonPrefixLength_self, List.take_length, leafVertex_val]

lemma gca_prefix_left {N : ℕ} (x y : Fin (2 ^ N)) : (gca x y).1 <+: leafBits N x :=
  List.take_prefix _ _

lemma gca_prefix_right {N : ℕ} (x y : Fin (2 ^ N)) : (gca x y).1 <+: leafBits N y :=
  gca_comm x y ▸ gca_prefix_left y x

lemma length_gca_lt_of_ne {N : ℕ} {x y : Fin (2 ^ N)} (hxy : x ≠ y) :
    (gca x y).1.length < N := by
  refine lt_of_le_of_ne (gca x y).2 fun hEq ↦ hxy (leafBits_injective N ?_)
  have hcp : List.commonPrefixLength (leafBits N x) (leafBits N y) = N := by rwa [length_gca] at hEq
  have h1 : (gca x y).1 = leafBits N x := by
    rw [gca_val, hcp, List.take_of_length_le (length_leafBits N x).le]
  have h2 : (gca x y).1 = leafBits N y := by
    rw [gca_comm, gca_val, List.commonPrefixLength_comm, hcp,
      List.take_of_length_le (length_leafBits N y).le]
  exact h1.symm.trans h2

/-- The 1-indexed common-ancestor level $\delta(x, y) := \pi(a(x, y)) \in \{1, \ldots, N + 1\}$. -/
def delta {N : ℕ} (x y : Fin (2 ^ N)) : ℕ := treeLevel (gca x y)

lemma delta_def {N : ℕ} (x y : Fin (2 ^ N)) : delta x y = treeLevel (gca x y) := by rfl
lemma delta_eq_length_gca_add_one {N : ℕ} (x y : Fin (2 ^ N)) :
    delta x y = (gca x y).1.length + 1 := by rfl
lemma delta_comm {N : ℕ} (x y : Fin (2 ^ N)) : delta x y = delta y x := by
  rw [delta_def, delta_def, gca_comm]
@[simp] lemma delta_self {N : ℕ} (x : Fin (2 ^ N)) : delta x x = N + 1 := by simp [delta, treeLevel]
lemma one_le_delta {N : ℕ} (x y : Fin (2 ^ N)) : 1 ≤ delta x y := one_le_treeLevel (gca x y)
lemma delta_le {N : ℕ} (x y : Fin (2 ^ N)) : delta x y ≤ N + 1 := treeLevel_le (gca x y)
lemma delta_le_of_ne {N : ℕ} {x y : Fin (2 ^ N)} (hxy : x ≠ y) : delta x y ≤ N :=
  length_gca_lt_of_ne hxy

/-- For distinct leaves `x ≠ y` in `Fin (2 ^ N)`, the 0-indexed common-ancestor level in `Fin N`
representing $\delta(x, y) \in [N]$. -/
def deltaFin {N : ℕ} {x y : Fin (2 ^ N)} (hxy : x ≠ y) : Fin N :=
  ⟨(gca x y).1.length, length_gca_lt_of_ne hxy⟩

@[simp] lemma val_deltaFin {N : ℕ} {x y : Fin (2 ^ N)} (hxy : x ≠ y) :
    (deltaFin hxy).val = (gca x y).1.length := by rfl
lemma val_deltaFin_add_one {N : ℕ} {x y : Fin (2 ^ N)} (hxy : x ≠ y) :
    (deltaFin hxy).val + 1 = delta x y := by rfl
lemma deltaFin_comm {N : ℕ} {x y : Fin (2 ^ N)} (hxy : x ≠ y) :
    deltaFin hxy = deltaFin hxy.symm := by ext; simp [gca_comm]

@[simp] lemma deltaFin_lt_deltaFin_iff {N : ℕ} {x₁ y₁ x₂ y₂ : Fin (2 ^ N)}
    (h₁ : x₁ ≠ y₁) (h₂ : x₂ ≠ y₂) : deltaFin h₁ < deltaFin h₂ ↔ delta x₁ y₁ < delta x₂ y₂ := by
  rw [Fin.lt_def, val_deltaFin, val_deltaFin, delta_eq_length_gca_add_one,
    delta_eq_length_gca_add_one]; omega

@[simp] lemma deltaFin_le_deltaFin_iff {N : ℕ} {x₁ y₁ x₂ y₂ : Fin (2 ^ N)}
    (h₁ : x₁ ≠ y₁) (h₂ : x₂ ≠ y₂) : deltaFin h₁ ≤ deltaFin h₂ ↔ delta x₁ y₁ ≤ delta x₂ y₂ := by
  rw [Fin.le_def, val_deltaFin, val_deltaFin, delta_eq_length_gca_add_one,
    delta_eq_length_gca_add_one]; omega

lemma deltaFin_eq_deltaFin_iff {N : ℕ} {x₁ y₁ x₂ y₂ : Fin (2 ^ N)}
    (h₁ : x₁ ≠ y₁) (h₂ : x₂ ≠ y₂) : deltaFin h₁ = deltaFin h₂ ↔ delta x₁ y₁ = delta x₂ y₂ := by
  rw [Fin.ext_iff, val_deltaFin, val_deltaFin, delta_eq_length_gca_add_one,
    delta_eq_length_gca_add_one]; omega

/-! ### 2. Uniqueness of `gca`, order convexity, and Equations
(`\label{eqn: XLXR}`, `\label{eqn: mindelta}`) -/

private lemma gca_isLeftDesc_isRightDesc_of_lt {N : ℕ} {x y : Fin (2 ^ N)} (hxy : x < y) :
    IsLeftDesc (gca x y) (leafVertex N x) ∧ IsRightDesc (gca x y) (leafVertex N y) := by
  induction N with
  | zero => have := x.isLt; have := y.isLt; omega
  | succ m ih =>
    rw [Fin.lt_def] at hxy
    have hxlt : x.val < 2 * 2 ^ m := by simpa [Nat.pow_succ, Nat.mul_comm] using x.isLt
    have hylt : y.val < 2 * 2 ^ m := by simpa [Nat.pow_succ, Nat.mul_comm] using y.isLt
    by_cases hx : 2 ^ m ≤ x.val
    · have hy : 2 ^ m ≤ y.val := le_trans hx hxy.le
      let x' : Fin (2 ^ m) := ⟨x.val % 2 ^ m, Nat.mod_lt _ (by positivity)⟩
      let y' : Fin (2 ^ m) := ⟨y.val % 2 ^ m, Nat.mod_lt _ (by positivity)⟩
      have hlt' : x' < y' := Fin.lt_def.mpr (by
        dsimp [x', y']; rw [Nat.mod_eq_sub_mod hx, Nat.mod_eq_sub_mod hy,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)
      obtain ⟨hL, hR⟩ := ih hlt'
      have hgca : (gca x y).1 = true :: (gca x' y').1 := by
        simp [gca_val, leafBits_succ, hx, hy, List.commonPrefixLength_cons_cons, x', y']
      simp only [isLeftDesc_iff, isRightDesc_iff, leafVertex_val, leafBits_succ, hx, hy,
        decide_true, hgca, List.cons_append, List.cons_prefix_cons, true_and]; exact ⟨hL, hR⟩
    · by_cases hy : 2 ^ m ≤ y.val
      · have hgca : (gca x y).1 = [] := by
          simp [gca_val, leafBits_succ, hx, hy, List.commonPrefixLength_cons_cons]
        simp [isLeftDesc_iff, isRightDesc_iff, leafVertex_val, leafBits_succ, hx, hy, hgca]
      · let x' : Fin (2 ^ m) := ⟨x.val % 2 ^ m, Nat.mod_lt _ (by positivity)⟩
        let y' : Fin (2 ^ m) := ⟨y.val % 2 ^ m, Nat.mod_lt _ (by positivity)⟩
        have hlt' : x' < y' := Fin.lt_def.mpr (by
          dsimp [x', y']; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hxy)
        obtain ⟨hL, hR⟩ := ih hlt'
        have hgca : (gca x y).1 = false :: (gca x' y').1 := by
          simp [gca_val, leafBits_succ, hx, hy, List.commonPrefixLength_cons_cons, x', y']
        simp only [isLeftDesc_iff, isRightDesc_iff, leafVertex_val, leafBits_succ, hx, hy,
          decide_false, hgca, List.cons_append, List.cons_prefix_cons, true_and]; exact ⟨hL, hR⟩

private lemma lt_and_eq_gca_of_isLeftDesc_isRightDesc {N : ℕ} {u : TreeVertex N}
    {x y : Fin (2 ^ N)} (hL : IsLeftDesc u (leafVertex N x))
    (hR : IsRightDesc u (leafVertex N y)) : x < y ∧ u = gca x y := by
  rcases u with ⟨w, hw⟩; induction w generalizing N with
  | nil =>
    cases N with
    | zero =>
      simp only [isLeftDesc_iff, leafVertex_val, leafBits_zero, List.nil_append] at hL
      rcases hL with ⟨_, hEq⟩; cases hEq
    | succ m =>
      simp only [isLeftDesc_iff, isRightDesc_iff, leafVertex_val, leafBits_succ,
        List.nil_append] at hL hR
      rcases hL with ⟨_, hEqL⟩; rcases hR with ⟨_, hEqR⟩
      injection hEqL with hbx _; injection hEqR with hby _
      have hx : ¬ 2 ^ m ≤ x.val := by simpa using hbx.symm
      have hy : 2 ^ m ≤ y.val := by simpa using hby.symm
      refine ⟨Fin.lt_def.mpr (by omega), ?_⟩
      ext1; simp [gca_val, leafBits_succ, hx, hy, List.commonPrefixLength_cons_cons]
  | cons b tl ih =>
    cases N with
    | zero => simp at hw
    | succ m =>
      simp only [isLeftDesc_iff, isRightDesc_iff, leafVertex_val, leafBits_succ,
        List.cons_append] at hL hR
      obtain ⟨hb₁, hL'⟩ := List.cons_prefix_cons.mp hL
      obtain ⟨hb₂, hR'⟩ := List.cons_prefix_cons.mp hR
      let x' : Fin (2 ^ m) := ⟨x.val % 2 ^ m, Nat.mod_lt _ (by positivity)⟩
      let y' : Fin (2 ^ m) := ⟨y.val % 2 ^ m, Nat.mod_lt _ (by positivity)⟩
      obtain ⟨hlt', hEq'⟩ := ih (by simpa using hw) hL' hR'
      have htlEq : tl = (gca x' y').1 := congrArg Subtype.val hEq'
      have hxlt : x.val < 2 * 2 ^ m := by simpa [Nat.pow_succ, Nat.mul_comm] using x.isLt
      have hylt : y.val < 2 * 2 ^ m := by simpa [Nat.pow_succ, Nat.mul_comm] using y.isLt
      rw [Fin.lt_def] at hlt'; dsimp [x', y'] at hlt'
      cases b
      · have hx : ¬ 2 ^ m ≤ x.val := by simpa using hb₁.symm
        have hy : ¬ 2 ^ m ≤ y.val := by simpa using hb₂.symm
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hlt'
        refine ⟨Fin.lt_def.mpr hlt', ?_⟩; ext1
        simp only [gca_val, leafBits_succ, hx, hy, decide_false, List.commonPrefixLength_cons_cons,
          ↓reduceIte, List.take_succ_cons, List.cons.injEq, true_and]; exact htlEq
      · have hx : 2 ^ m ≤ x.val := by simpa using hb₁.symm
        have hy : 2 ^ m ≤ y.val := by simpa using hb₂.symm
        rw [Nat.mod_eq_sub_mod hx, Nat.mod_eq_sub_mod hy,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hlt'
        refine ⟨Fin.lt_def.mpr (by omega), ?_⟩; ext1
        simp only [gca_val, leafBits_succ, hx, hy, decide_true, List.commonPrefixLength_cons_cons,
          ↓reduceIte, List.take_succ_cons, List.cons.injEq, true_and]; exact htlEq

/-- For leaves `x < y`, `gca x y` has `x` as a left descendant and `y` as a right descendant. -/
theorem isLeftDesc_gca_and_isRightDesc_gca {N : ℕ} {x y : Fin (2 ^ N)} (hxy : x < y) :
    IsLeftDesc (gca x y) (leafVertex N x) ∧ IsRightDesc (gca x y) (leafVertex N y) :=
  gca_isLeftDesc_isRightDesc_of_lt hxy

/-- Any leaf in $L(u)$ is strictly less than any leaf in $R(u)$. -/
theorem lt_of_isLeftDesc_of_isRightDesc {N : ℕ} {u : TreeVertex N} {x y : Fin (2 ^ N)}
    (hL : IsLeftDesc u (leafVertex N x)) (hR : IsRightDesc u (leafVertex N y)) : x < y :=
  (lt_and_eq_gca_of_isLeftDesc_isRightDesc hL hR).1

/-- For `x < y`, `u = gca x y` is the unique vertex in $V(T(N))$ with `x ∈ L(u)` and `y ∈ R(u)`. -/
theorem eq_gca_iff_isLeftDesc_and_isRightDesc {N : ℕ} {u : TreeVertex N} {x y : Fin (2 ^ N)}
    (hxy : x < y) :
    u = gca x y ↔ IsLeftDesc u (leafVertex N x) ∧ IsRightDesc u (leafVertex N y) :=
  ⟨fun h ↦ h ▸ gca_isLeftDesc_isRightDesc_of_lt hxy,
   fun ⟨hL, hR⟩ ↦ (lt_and_eq_gca_of_isLeftDesc_isRightDesc hL hR).2⟩

/-- Order-convexity of subtrees in $T(N)$: if `w` is a prefix of both `leafBits N x` and
`leafBits N z` and `x ≤ y ≤ z`, then `w` is a prefix of `leafBits N y`. -/
theorem prefix_leafBits_of_le {N : ℕ} {w : List Bool} {x y z : Fin (2 ^ N)}
    (hx : w <+: leafBits N x) (hz : w <+: leafBits N z) (hxy : x ≤ y) (hyz : y ≤ z) :
    w <+: leafBits N y := by
  induction w generalizing N with
  | nil => exact List.nil_prefix
  | cons b tl ih =>
    cases N with
    | zero => rw [leafBits_zero] at hx; rcases hx with ⟨_, hEq⟩; cases hEq
    | succ m =>
      rw [leafBits_succ] at hx hz ⊢
      obtain ⟨hbx, htlx⟩ := List.cons_prefix_cons.mp hx
      obtain ⟨hbz, htlz⟩ := List.cons_prefix_cons.mp hz
      rw [Fin.le_def] at hxy hyz
      have hxlt : x.val < 2 * 2 ^ m := by simpa [Nat.pow_succ, Nat.mul_comm] using x.isLt
      have hylt : y.val < 2 * 2 ^ m := by simpa [Nat.pow_succ, Nat.mul_comm] using y.isLt
      have hzlt : z.val < 2 * 2 ^ m := by simpa [Nat.pow_succ, Nat.mul_comm] using z.isLt
      let x' : Fin (2 ^ m) := ⟨x.val % 2 ^ m, Nat.mod_lt _ (by positivity)⟩
      let y' : Fin (2 ^ m) := ⟨y.val % 2 ^ m, Nat.mod_lt _ (by positivity)⟩
      let z' : Fin (2 ^ m) := ⟨z.val % 2 ^ m, Nat.mod_lt _ (by positivity)⟩
      cases b
      · have hxm : ¬ 2 ^ m ≤ x.val := by simpa using hbx.symm
        have hzm : ¬ 2 ^ m ≤ z.val := by simpa using hbz.symm
        have hym : ¬ 2 ^ m ≤ y.val := by omega
        refine List.cons_prefix_cons.mpr ⟨by simp [hym], ih htlx htlz ?_ ?_⟩ <;>
          { rw [Fin.le_def]; dsimp [x', y', z']
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega }
      · have hxm : 2 ^ m ≤ x.val := by simpa using hbx.symm
        have hzm : 2 ^ m ≤ z.val := by simpa using hbz.symm
        have hym : 2 ^ m ≤ y.val := by omega
        refine List.cons_prefix_cons.mpr ⟨by simp [hym], ih htlx htlz ?_ ?_⟩
        · rw [Fin.le_def]; dsimp [x', y']; rw [Nat.mod_eq_sub_mod hxm, Nat.mod_eq_sub_mod hym,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        · rw [Fin.le_def]; dsimp [y', z']; rw [Nat.mod_eq_sub_mod hym, Nat.mod_eq_sub_mod hzm,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

lemma isLeftDesc_of_le {N : ℕ} {u : TreeVertex N} {x y z : Fin (2 ^ N)}
    (hx : IsLeftDesc u (leafVertex N x)) (hz : IsLeftDesc u (leafVertex N z))
    (hxy : x ≤ y) (hyz : y ≤ z) : IsLeftDesc u (leafVertex N y) :=
  prefix_leafBits_of_le hx hz hxy hyz

lemma isRightDesc_of_le {N : ℕ} {u : TreeVertex N} {x y z : Fin (2 ^ N)}
    (hx : IsRightDesc u (leafVertex N x)) (hz : IsRightDesc u (leafVertex N z))
    (hxy : x ≤ y) (hyz : y ≤ z) : IsRightDesc u (leafVertex N y) :=
  prefix_leafBits_of_le hx hz hxy hyz

/-- For a nonempty leaf subset `X`, its root ancestor $u_X := a(\min X, \max X)$ (returning the
leaf itself when `#X = 1` and `treeRoot N` when `X = ∅`). -/
def setGca {N : ℕ} (X : Finset (Fin (2 ^ N))) : TreeVertex N :=
  if h : X.Nonempty then gca (X.min' h) (X.max' h) else treeRoot N

@[simp] lemma setGca_of_nonempty {N : ℕ} {X : Finset (Fin (2 ^ N))} (h : X.Nonempty) :
    setGca X = gca (X.min' h) (X.max' h) := by simp [setGca, h]

/-- Left part $X_L(u_X) := \{x \in X : x \in L(u_X)\}$ of a leaf subset $X \subseteq [2^N]$. -/
def leftPart {N : ℕ} (X : Finset (Fin (2 ^ N))) : Finset (Fin (2 ^ N)) :=
  X.filter (fun x ↦ IsLeftDesc (setGca X) (leafVertex N x))

/-- Right part $X_R(u_X) := \{x \in X : x \in R(u_X)\}$ of a leaf subset $X \subseteq [2^N]$. -/
def rightPart {N : ℕ} (X : Finset (Fin (2 ^ N))) : Finset (Fin (2 ^ N)) :=
  X.filter (fun x ↦ IsRightDesc (setGca X) (leafVertex N x))

@[simp] lemma mem_leftPart_iff {N : ℕ} {X : Finset (Fin (2 ^ N))} {x : Fin (2 ^ N)} :
    x ∈ leftPart X ↔ x ∈ X ∧ IsLeftDesc (setGca X) (leafVertex N x) := Finset.mem_filter
@[simp] lemma mem_rightPart_iff {N : ℕ} {X : Finset (Fin (2 ^ N))} {x : Fin (2 ^ N)} :
    x ∈ rightPart X ↔ x ∈ X ∧ IsRightDesc (setGca X) (leafVertex N x) := Finset.mem_filter
lemma leftPart_subset {N : ℕ} (X : Finset (Fin (2 ^ N))) : leftPart X ⊆ X :=
  Finset.filter_subset _ _
lemma rightPart_subset {N : ℕ} (X : Finset (Fin (2 ^ N))) : rightPart X ⊆ X :=
  Finset.filter_subset _ _

lemma disjoint_leftPart_rightPart {N : ℕ} (X : Finset (Fin (2 ^ N))) :
    Disjoint (leftPart X) (rightPart X) :=
  Finset.disjoint_left.mpr fun _ hxL hxR ↦
    (mem_leftPart_iff.mp hxL).2.not_isRightDesc (mem_rightPart_iff.mp hxR).2

/-- For `#X ≥ 2`, $\min X \in X_L(u_X)$ and $\max X \in X_R(u_X)$. -/
theorem min'_mem_leftPart_and_max'_mem_rightPart {N : ℕ} {X : Finset (Fin (2 ^ N))}
    (hX : 2 ≤ #X) (hne : X.Nonempty := Finset.card_pos.mp (by omega)) :
    X.min' hne ∈ leftPart X ∧ X.max' hne ∈ rightPart X := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < #X)
  have hlt : X.min' hne < X.max' hne := by
    rcases lt_trichotomy a b with h1 | h1 | h1
    · exact lt_of_le_of_lt (X.min'_le a ha) (lt_of_lt_of_le h1 (X.le_max' b hb))
    · exact absurd h1 hab
    · exact lt_of_le_of_lt (X.min'_le b hb) (lt_of_lt_of_le h1 (X.le_max' a ha))
  obtain ⟨hL, hR⟩ := isLeftDesc_gca_and_isRightDesc_gca hlt
  rw [mem_leftPart_iff, mem_rightPart_iff, setGca_of_nonempty hne]
  exact ⟨⟨X.min'_mem hne, hL⟩, ⟨X.max'_mem hne, hR⟩⟩

lemma leftPart_nonempty {N : ℕ} {X : Finset (Fin (2 ^ N))} (hX : 2 ≤ #X) : (leftPart X).Nonempty :=
  let hne : X.Nonempty := Finset.card_pos.mp (by omega)
  ⟨X.min' hne, (min'_mem_leftPart_and_max'_mem_rightPart hX hne).1⟩
lemma rightPart_nonempty {N : ℕ} {X : Finset (Fin (2 ^ N))} (hX : 2 ≤ #X) :
    (rightPart X).Nonempty :=
  let hne : X.Nonempty := Finset.card_pos.mp (by omega)
  ⟨X.max' hne, (min'_mem_leftPart_and_max'_mem_rightPart hX hne).2⟩

/-- Partition identity $X = X_L(u_X) \sqcup X_R(u_X)$ and strict separation
$\max X_L(u_X) < \min X_R(u_X)$. -/
theorem leftPart_union_rightPart_and_max_lt_min {N : ℕ} {X : Finset (Fin (2 ^ N))} (hX : 2 ≤ #X) :
    leftPart X ∪ rightPart X = X ∧
      (leftPart X).max' (leftPart_nonempty hX) < (rightPart X).min' (rightPart_nonempty hX) := by
  have hne : X.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨hminL, hmaxR⟩ := min'_mem_leftPart_and_max'_mem_rightPart hX hne
  have hlt : X.min' hne < X.max' hne :=
    lt_of_isLeftDesc_of_isRightDesc (mem_leftPart_iff.mp hminL).2 (mem_rightPart_iff.mp hmaxR).2
  refine ⟨?_, lt_of_isLeftDesc_of_isRightDesc
    (mem_leftPart_iff.mp ((leftPart X).max'_mem (leftPart_nonempty hX))).2
    (mem_rightPart_iff.mp ((rightPart X).min'_mem (rightPart_nonempty hX))).2⟩
  ext x; simp only [Finset.mem_union, mem_leftPart_iff, mem_rightPart_iff]
  refine ⟨fun h ↦ h.elim And.left And.left, fun hx ↦ ?_⟩; rw [setGca_of_nonempty hne]
  have hpref := prefix_leafBits_of_le (gca_prefix_left _ _) (gca_prefix_right _ _)
    (X.min'_le x hx) (X.le_max' x hx)
  have hanc : IsAncestor (gca (X.min' hne) (X.max' hne)) (leafVertex N x) :=
    isAncestor_iff.mpr ⟨hpref, by
      rw [leafVertex_val, length_leafBits]; exact length_gca_lt_of_ne hlt.ne⟩
  exact (isAncestor_iff_isLeftDesc_or_isRightDesc.mp hanc).imp (⟨hx, ·⟩) (⟨hx, ·⟩)

lemma card_leftPart_add_card_rightPart {N : ℕ} {X : Finset (Fin (2 ^ N))} (hX : 2 ≤ #X) :
    #(leftPart X) + #(rightPart X) = #X := by
  rw [← Finset.card_union_of_disjoint (disjoint_leftPart_rightPart X),
    (leftPart_union_rightPart_and_max_lt_min hX).1]

lemma mem_leftPart_of_le {N : ℕ} {X : Finset (Fin (2 ^ N))} {x y z : Fin (2 ^ N)}
    (hx : x ∈ leftPart X) (hz : z ∈ leftPart X) (hyX : y ∈ X) (hxy : x ≤ y) (hyz : y ≤ z) :
    y ∈ leftPart X :=
  mem_leftPart_iff.mpr ⟨hyX, isLeftDesc_of_le (mem_leftPart_iff.mp hx).2
    (mem_leftPart_iff.mp hz).2 hxy hyz⟩
lemma mem_rightPart_of_le {N : ℕ} {X : Finset (Fin (2 ^ N))} {x y z : Fin (2 ^ N)}
    (hx : x ∈ rightPart X) (hz : z ∈ rightPart X) (hyX : y ∈ X) (hxy : x ≤ y) (hyz : y ≤ z) :
    y ∈ rightPart X :=
  mem_rightPart_iff.mpr ⟨hyX, isRightDesc_of_le (mem_rightPart_iff.mp hx).2
    (mem_rightPart_iff.mp hz).2 hxy hyz⟩

/-- Strict ultrametric dichotomy for three ordered leaves `x < y < z`: either
`delta y z < delta x y` with `gca x z = gca y z` and `y ∈ L(gca x z)`, or
`delta x y < delta y z` with `gca x z = gca x y` and `y ∈ R(gca x z)`. -/
theorem delta_trichotomy_of_lt {N : ℕ} {x y z : Fin (2 ^ N)} (hxy : x < y) (hyz : y < z) :
    (delta y z < delta x y ∧ gca x z = gca y z ∧ IsLeftDesc (gca x z) (leafVertex N y)) ∨
      (delta x y < delta y z ∧ gca x z = gca x y ∧ IsRightDesc (gca x z) (leafVertex N y)) := by
  have hxz : x < z := hxy.trans hyz
  obtain ⟨hLx, hRz⟩ := isLeftDesc_gca_and_isRightDesc_gca hxz
  have hpref := prefix_leafBits_of_le (gca_prefix_left x z) (gca_prefix_right x z) hxy.le hyz.le
  have hanc : IsAncestor (gca x z) (leafVertex N y) :=
    isAncestor_iff.mpr ⟨hpref, by
      rw [leafVertex_val, length_leafBits]; exact length_gca_lt_of_ne hxz.ne⟩
  rcases isAncestor_iff_isLeftDesc_or_isRightDesc.mp hanc with hLy | hRy
  · left
    have hgcaEq : gca x z = gca y z := (eq_gca_iff_isLeftDesc_and_isRightDesc hyz).mpr ⟨hLy, hRz⟩
    have hp₁ : (gca x z).1 ++ [false] <+: leafBits N x := hLx
    have hp₂ : (gca x z).1 ++ [false] <+: leafBits N y := hLy
    have hlen : (gca x z).1.length + 1 ≤ (gca x y).1.length := by
      rw [length_gca x y, List.le_commonPrefixLength_iff]
      have h1 := hp₁.length_le; have h2 := hp₂.length_le
      simp only [List.length_append, List.length_singleton] at h1 h2
      rcases hp₁ with ⟨w₁, hw₁⟩; rcases hp₂ with ⟨w₂, hw₂⟩
      refine ⟨h1, h2, ?_⟩
      rw [← hw₁, List.take_left' (by simp), ← hw₂, List.take_left' (by simp)]
    refine ⟨?_, hgcaEq, hLy⟩
    rw [delta_eq_length_gca_add_one, delta_eq_length_gca_add_one, ← hgcaEq]; omega
  · right
    have hgcaEq : gca x z = gca x y := (eq_gca_iff_isLeftDesc_and_isRightDesc hxy).mpr ⟨hLx, hRy⟩
    have hp₁ : (gca x z).1 ++ [true] <+: leafBits N y := hRy
    have hp₂ : (gca x z).1 ++ [true] <+: leafBits N z := hRz
    have hlen : (gca x z).1.length + 1 ≤ (gca y z).1.length := by
      rw [length_gca y z, List.le_commonPrefixLength_iff]
      have h1 := hp₁.length_le; have h2 := hp₂.length_le
      simp only [List.length_append, List.length_singleton] at h1 h2
      rcases hp₁ with ⟨w₁, hw₁⟩; rcases hp₂ with ⟨w₂, hw₂⟩
      refine ⟨h1, h2, ?_⟩
      rw [← hw₁, List.take_left' (by simp), ← hw₂, List.take_left' (by simp)]
    refine ⟨?_, hgcaEq, hRy⟩
    rw [delta_eq_length_gca_add_one, delta_eq_length_gca_add_one, ← hgcaEq]; omega

/-- For `x < y < z`, consecutive common-ancestor levels are distinct: `delta x y ≠ delta y z`. -/
theorem delta_ne_of_lt {N : ℕ} {x y z : Fin (2 ^ N)} (hxy : x < y) (hyz : y < z) :
    delta x y ≠ delta y z := by
  rcases delta_trichotomy_of_lt hxy hyz with ⟨hlt, _, _⟩ | ⟨hlt, _, _⟩ <;> omega

/-- For `x ≤ y ≤ z`, `delta x z = min (delta x y) (delta y z)`. -/
theorem delta_eq_min_of_le {N : ℕ} {x y z : Fin (2 ^ N)} (hxy : x ≤ y) (hyz : y ≤ z) :
    delta x z = min (delta x y) (delta y z) := by
  rcases eq_or_lt_of_le hxy with rfl | hxy'
  · rw [delta_self, Nat.min_eq_right (delta_le x z)]
  · rcases eq_or_lt_of_le hyz with rfl | hyz'
    · rw [delta_self, Nat.min_eq_left (delta_le x y)]
    · rcases delta_trichotomy_of_lt hxy' hyz' with ⟨hlt, hEq, _⟩ | ⟨hlt, hEq, _⟩
      · rw [delta_def x z, hEq, ← delta_def y z]; omega
      · rw [delta_def x z, hEq, ← delta_def x y]; omega

/-- Interval monotonicity of `delta`: if `x ≤ x' ≤ y' ≤ y`, then `delta x y ≤ delta x' y'`. -/
theorem delta_le_delta_of_interval {N : ℕ} {x x' y' y : Fin (2 ^ N)}
    (hxx' : x ≤ x') (hx'y' : x' ≤ y') (hy'y : y' ≤ y) :
    delta x y ≤ delta x' y' := by
  have h1 := delta_eq_min_of_le hxx' (hx'y'.trans hy'y)
  have h2 := delta_eq_min_of_le hx'y' hy'y; omega

/-- Minimum common-ancestor level formula for strictly increasing sequences
$x_0 < x_1 < \cdots < x_{t-1}$ ($t \ge 2$): both the consecutive minimum
$\min_{0 \le i < t - 1} \delta(x_i, x_{i+1})$ and the suffix minimum
$\min_{0 \le i < t - 1} \delta(x_i, x_{t-1})$ equal $\delta(x_0, x_{t-1})$. -/
theorem delta_first_last_eq_inf' {N t : ℕ} (ht : 2 ≤ t) (x : Fin t ↪o Fin (2 ^ N))
    (hne : (Finset.univ : Finset (Fin (t - 1))).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩) :
    delta (x ⟨0, by omega⟩) (x ⟨t - 1, by omega⟩) =
      (Finset.univ : Finset (Fin (t - 1))).inf' hne
        (fun i ↦ delta (x ⟨i.1, by omega⟩) (x ⟨i.1 + 1, by omega⟩)) ∧
    delta (x ⟨0, by omega⟩) (x ⟨t - 1, by omega⟩) =
      (Finset.univ : Finset (Fin (t - 1))).inf' hne
        (fun i ↦ delta (x ⟨i.1, by omega⟩) (x ⟨t - 1, by omega⟩)) := by
  refine ⟨le_antisymm (Finset.le_inf' hne _ fun i _ ↦ delta_le_delta_of_interval
      (x.monotone (by simp)) (x.monotone (by simp [Fin.le_def]))
      (x.monotone (Fin.le_def.mpr (by dsimp; have := i.2; omega)))) ?_,
    le_antisymm (Finset.le_inf' hne _ fun i _ ↦ delta_le_delta_of_interval
      (x.monotone (by simp)) (x.monotone (Fin.le_def.mpr (by dsimp; have := i.2; omega))) le_rfl)
      (Finset.inf'_le (f := fun i : Fin (t - 1) ↦ delta (x ⟨i.1, by omega⟩) (x ⟨t - 1, by omega⟩))
        (Finset.mem_univ ⟨0, by omega⟩))⟩
  by_contra! hlt; rw [Finset.lt_inf'_iff] at hlt
  have haux : ∀ m : ℕ, (hm : m < t) →
      delta (x ⟨0, by omega⟩) (x ⟨t - 1, by omega⟩) < delta (x ⟨0, by omega⟩) (x ⟨m, hm⟩) := by
    intro m; induction m with
    | zero =>
      intro _; rw [delta_self]
      exact Nat.lt_succ_of_le (delta_le_of_ne
        (x.strictMono (Fin.lt_def.mpr (by dsimp; omega))).ne)
    | succ m ih =>
      intro hm
      have hmin := delta_eq_min_of_le (x := x ⟨0, by omega⟩) (y := x ⟨m, by omega⟩)
        (z := x ⟨m + 1, hm⟩) (x.monotone (by simp)) (x.monotone (Fin.le_def.mpr (by dsimp; omega)))
      have h1 := ih (by omega); have h2 := hlt ⟨m, by omega⟩ (Finset.mem_univ _)
      dsimp at h2; omega
  exact (lt_irrefl _) (haux (t - 1) (by omega))

/-! ### 3. Combs, projections, splits, and subcomb structure -/

private lemma fin_strictMono_of_lt_succ {m : ℕ} {β : Type*} [Preorder β] {g : Fin m → β}
    (h : ∀ (i : ℕ) (hi : i + 1 < m), g ⟨i, by omega⟩ < g ⟨i + 1, hi⟩) : StrictMono g := by
  intro a b hab; rw [Fin.lt_def] at hab
  obtain ⟨d, hd⟩ : ∃ d, b.1 = a.1 + 1 + d := ⟨b.1 - a.1 - 1, by omega⟩
  induction d generalizing b with
  | zero => rw [show b = ⟨a.1 + 1, by omega⟩ from Fin.ext (by dsimp; omega)]; exact h a.1 (by omega)
  | succ d ih =>
    have hprev := ih (b := ⟨a.1 + 1 + d, by omega⟩) (by dsimp; omega) (by dsimp)
    rw [show b = ⟨(a.1 + 1 + d) + 1, by omega⟩ from Fin.ext (by dsimp; omega)]
    exact hprev.trans (h (a.1 + 1 + d) (by omega))

private lemma fin_strictAnti_of_lt_succ {m : ℕ} {β : Type*} [Preorder β] {g : Fin m → β}
    (h : ∀ (i : ℕ) (hi : i + 1 < m), g ⟨i + 1, hi⟩ < g ⟨i, by omega⟩) : StrictAnti g :=
  fin_strictMono_of_lt_succ (β := βᵒᵈ) h

private lemma univ_image_orderEmbOfFin {N : ℕ} (X : Finset (Fin (2 ^ N))) :
    Finset.univ.image (X.orderEmbOfFin rfl) = X := by
  ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ Finset.orderEmbOfFin_mem X rfl i, fun hz ↦ ?_⟩
  change z ∈ Set.range (X.orderEmbOfFin rfl); rwa [Finset.range_orderEmbOfFin]

/-- A leaf subset `X` of size at least `3` forms a *left comb* if its consecutive common-ancestor
levels strictly decrease. -/
def IsLeftComb {N : ℕ} (X : Finset (Fin (2 ^ N))) : Prop :=
  3 ≤ #X ∧ ∀ (i : ℕ) (hi : i + 2 < #X),
    delta (X.orderEmbOfFin rfl ⟨i + 1, by omega⟩) (X.orderEmbOfFin rfl ⟨i + 2, hi⟩) <
      delta (X.orderEmbOfFin rfl ⟨i, by omega⟩) (X.orderEmbOfFin rfl ⟨i + 1, by omega⟩)

/-- A leaf subset `X` of size at least `3` forms a *right comb* if its consecutive common-ancestor
levels strictly increase. -/
def IsRightComb {N : ℕ} (X : Finset (Fin (2 ^ N))) : Prop :=
  3 ≤ #X ∧ ∀ (i : ℕ) (hi : i + 2 < #X),
    delta (X.orderEmbOfFin rfl ⟨i, by omega⟩) (X.orderEmbOfFin rfl ⟨i + 1, by omega⟩) <
      delta (X.orderEmbOfFin rfl ⟨i + 1, by omega⟩) (X.orderEmbOfFin rfl ⟨i + 2, hi⟩)

lemma isLeftComb_iff {N : ℕ} {X : Finset (Fin (2 ^ N))} :
    IsLeftComb X ↔ 3 ≤ #X ∧ ∀ (i : ℕ) (hi : i + 2 < #X),
      delta (X.orderEmbOfFin rfl ⟨i + 1, by omega⟩) (X.orderEmbOfFin rfl ⟨i + 2, hi⟩) <
        delta (X.orderEmbOfFin rfl ⟨i, by omega⟩) (X.orderEmbOfFin rfl ⟨i + 1, by omega⟩) := Iff.rfl

lemma isRightComb_iff {N : ℕ} {X : Finset (Fin (2 ^ N))} :
    IsRightComb X ↔ 3 ≤ #X ∧ ∀ (i : ℕ) (hi : i + 2 < #X),
      delta (X.orderEmbOfFin rfl ⟨i, by omega⟩) (X.orderEmbOfFin rfl ⟨i + 1, by omega⟩) <
        delta (X.orderEmbOfFin rfl ⟨i + 1, by omega⟩) (X.orderEmbOfFin rfl ⟨i + 2, hi⟩) := Iff.rfl

instance instDecidablePredIsLeftComb (N : ℕ) : DecidablePred (@IsLeftComb N) := fun X ↦ by
  refine decidable_of_iff (3 ≤ #X ∧ ∀ j : Fin (#X - 2),
      delta (X.orderEmbOfFin rfl ⟨j.1 + 1, by omega⟩) (X.orderEmbOfFin rfl ⟨j.1 + 2, by omega⟩) <
        delta (X.orderEmbOfFin rfl ⟨j.1, by omega⟩) (X.orderEmbOfFin rfl ⟨j.1 + 1, by omega⟩))
    ⟨?_, fun h ↦ ⟨(isLeftComb_iff.mp h).1, fun j ↦ (isLeftComb_iff.mp h).2 j.1 (by omega)⟩⟩
  rintro ⟨h3, h⟩; exact isLeftComb_iff.mpr ⟨h3, fun i hi ↦ h ⟨i, by omega⟩⟩

instance instDecidablePredIsRightComb (N : ℕ) : DecidablePred (@IsRightComb N) := fun X ↦ by
  refine decidable_of_iff (3 ≤ #X ∧ ∀ j : Fin (#X - 2),
      delta (X.orderEmbOfFin rfl ⟨j.1, by omega⟩) (X.orderEmbOfFin rfl ⟨j.1 + 1, by omega⟩) <
        delta (X.orderEmbOfFin rfl ⟨j.1 + 1, by omega⟩) (X.orderEmbOfFin rfl ⟨j.1 + 2, by omega⟩))
    ⟨?_, fun h ↦ ⟨(isRightComb_iff.mp h).1, fun j ↦ (isRightComb_iff.mp h).2 j.1 (by omega)⟩⟩
  rintro ⟨h3, h⟩; exact isRightComb_iff.mpr ⟨h3, fun i hi ↦ h ⟨i, by omega⟩⟩

lemma IsLeftComb.three_le_card {N : ℕ} {X : Finset (Fin (2 ^ N))} (h : IsLeftComb X) : 3 ≤ #X :=
  (isLeftComb_iff.mp h).1
lemma IsRightComb.three_le_card {N : ℕ} {X : Finset (Fin (2 ^ N))} (h : IsRightComb X) : 3 ≤ #X :=
  (isRightComb_iff.mp h).1

lemma IsLeftComb.not_isRightComb {N : ℕ} {X : Finset (Fin (2 ^ N))} (hL : IsLeftComb X) :
    ¬ IsRightComb X := fun hR ↦ by
  have h1 := (isLeftComb_iff.mp hL).2 0 (by have := hL.three_le_card; omega)
  have h2 := (isRightComb_iff.mp hR).2 0 (by have := hR.three_le_card; omega); omega

private lemma orderEmbOfFin_image_eq {N t : ℕ} {f : Fin t → Fin (2 ^ N)} (hf : StrictMono f)
    {k : ℕ} (hk : k < #(Finset.univ.image f)) (hkt : k < t) :
    (Finset.univ.image f).orderEmbOfFin rfl ⟨k, hk⟩ = f ⟨k, hkt⟩ := by
  have hcard : #(Finset.univ.image f) = t :=
    (Finset.card_image_of_injective _ hf.injective).trans (Finset.card_fin t)
  let f' : Fin #(Finset.univ.image f) → Fin (2 ^ N) := fun j ↦ f ⟨j.1, by have := j.2; omega⟩
  have hf' : StrictMono f' := fun a b hab ↦ hf (Fin.lt_def.mpr (Fin.lt_def.mp hab))
  have hEq := Finset.orderEmbOfFin_unique (rfl : #(Finset.univ.image f) = #(Finset.univ.image f))
    (fun j ↦ Finset.mem_image_of_mem f (Finset.mem_univ ⟨j.1, by have := j.2; omega⟩)) hf'
  exact (congrArg (fun g ↦ g ⟨k, hk⟩) hEq).symm

/-- Characterization of `IsLeftComb` on the image of `f : Fin t → Fin (2 ^ N)`. -/
theorem isLeftComb_image_iff_of_strictMono {N t : ℕ} {f : Fin t → Fin (2 ^ N)}
    (hf : StrictMono f) : IsLeftComb (Finset.univ.image f) ↔ 3 ≤ t ∧ ∀ (i : ℕ) (hi : i + 2 < t),
      delta (f ⟨i + 1, by omega⟩) (f ⟨i + 2, hi⟩) <
        delta (f ⟨i, by omega⟩) (f ⟨i + 1, by omega⟩) := by
  have hcard := (Finset.card_image_of_injective Finset.univ hf.injective).trans (Finset.card_fin t)
  rw [isLeftComb_iff]; constructor
  · rintro ⟨h3, h⟩; refine ⟨hcard ▸ h3, fun i hi ↦ ?_⟩; have h' := h i (by omega)
    rwa [orderEmbOfFin_image_eq hf (by omega) (by omega), orderEmbOfFin_image_eq hf (by omega) hi,
      orderEmbOfFin_image_eq hf (by omega) (by omega)] at h'
  · rintro ⟨h3, h⟩; refine ⟨hcard.symm ▸ h3, fun i hi ↦ ?_⟩; have h' := h i (by omega)
    rwa [← orderEmbOfFin_image_eq hf (by omega) (by omega : i + 1 < t),
      ← orderEmbOfFin_image_eq hf hi (by omega : i + 2 < t),
      ← orderEmbOfFin_image_eq hf (by omega) (by omega : i < t)] at h'

/-- Characterization of `IsRightComb` on the image of `f : Fin t → Fin (2 ^ N)`. -/
theorem isRightComb_image_iff_of_strictMono {N t : ℕ} {f : Fin t → Fin (2 ^ N)}
    (hf : StrictMono f) : IsRightComb (Finset.univ.image f) ↔ 3 ≤ t ∧ ∀ (i : ℕ) (hi : i + 2 < t),
      delta (f ⟨i, by omega⟩) (f ⟨i + 1, by omega⟩) <
        delta (f ⟨i + 1, by omega⟩) (f ⟨i + 2, hi⟩) := by
  have hcard := (Finset.card_image_of_injective Finset.univ hf.injective).trans (Finset.card_fin t)
  rw [isRightComb_iff]; constructor
  · rintro ⟨h3, h⟩; refine ⟨hcard ▸ h3, fun i hi ↦ ?_⟩; have h' := h i (by omega)
    rwa [orderEmbOfFin_image_eq hf (by omega) (by omega), orderEmbOfFin_image_eq hf (by omega) hi,
      orderEmbOfFin_image_eq hf (by omega) (by omega)] at h'
  · rintro ⟨h3, h⟩; refine ⟨hcard.symm ▸ h3, fun i hi ↦ ?_⟩; have h' := h i (by omega)
    rwa [← orderEmbOfFin_image_eq hf (by omega) (by omega : i + 1 < t),
      ← orderEmbOfFin_image_eq hf hi (by omega : i + 2 < t),
      ← orderEmbOfFin_image_eq hf (by omega) (by omega : i < t)] at h'

/-- Ancestor set $a(X) := \{a(x_i, x_{i+1}) : 0 \le i < |X| - 1\} \subseteq V(T(N))$. -/
def ancSet {N : ℕ} (X : Finset (Fin (2 ^ N))) : Finset (TreeVertex N) :=
  (Finset.univ : Finset (Fin (#X - 1))).image (fun i ↦
    gca (X.orderEmbOfFin rfl ⟨i.1, by omega⟩) (X.orderEmbOfFin rfl ⟨i.1 + 1, by omega⟩))

/-- Projection
$\pi(X) := \{\delta(x_i, x_{i+1}) : 0 \le i < |X| - 1\} \subseteq \mathrm{Fin}\,N$. -/
def projFinSet {N : ℕ} (X : Finset (Fin (2 ^ N))) : Finset (Fin N) :=
  (Finset.univ : Finset (Fin (#X - 1))).image (fun i ↦ deltaFin (((X.orderEmbOfFin rfl).strictMono
    (Fin.lt_def.mpr (by dsimp; omega) : (⟨i.1, by omega⟩ : Fin #X) < ⟨i.1 + 1, by omega⟩)).ne))

/-- The `m`-th consecutive common-ancestor level $\delta(f(m), f(m+1)) \in \mathrm{Fin}\,N$ of a
strictly increasing sequence `f : Fin t → Fin (2 ^ N)`. -/
def stepDeltaFin {N t : ℕ} {f : Fin t → Fin (2 ^ N)} (hf : StrictMono f) (m : Fin (t - 1)) :
    Fin N :=
  deltaFin (hf (Fin.lt_def.mpr (by dsimp; omega) :
    (⟨m.1, by omega⟩ : Fin t) < ⟨m.1 + 1, by omega⟩)).ne

lemma val_stepDeltaFin_add_one {N t : ℕ} {f : Fin t → Fin (2 ^ N)} (hf : StrictMono f)
    (m : Fin (t - 1)) :
    (stepDeltaFin hf m).val + 1 = delta (f ⟨m.1, by omega⟩) (f ⟨m.1 + 1, by omega⟩) := by rfl

lemma projFinSet_image_eq_stepDeltaFin {N t : ℕ} {f : Fin t → Fin (2 ^ N)} (hf : StrictMono f) :
    projFinSet (Finset.univ.image f) = Finset.univ.image (stepDeltaFin hf) := by
  have hcard := (Finset.card_image_of_injective Finset.univ hf.injective).trans (Finset.card_fin t)
  ext d; simp only [projFinSet, stepDeltaFin, Finset.mem_image, Finset.mem_univ, true_and]
  constructor <;> rintro ⟨i, rfl⟩ <;> refine ⟨⟨i.1, by omega⟩, (deltaFin_eq_deltaFin_iff _ _).mpr
    (by dsimp; rw [orderEmbOfFin_image_eq hf (by omega) (by omega),
      orderEmbOfFin_image_eq hf (by omega) (by omega)])⟩

lemma IsLeftComb.stepDeltaFin_strictAnti {N t : ℕ} {f : Fin t → Fin (2 ^ N)} (hf : StrictMono f)
    (hX : IsLeftComb (Finset.univ.image f)) : StrictAnti (stepDeltaFin hf) :=
  fin_strictAnti_of_lt_succ fun m hm ↦ (deltaFin_lt_deltaFin_iff _ _).mpr
    (((isLeftComb_image_iff_of_strictMono hf).mp hX).2 m (by omega))

lemma IsRightComb.stepDeltaFin_strictMono {N t : ℕ} {f : Fin t → Fin (2 ^ N)} (hf : StrictMono f)
    (hX : IsRightComb (Finset.univ.image f)) : StrictMono (stepDeltaFin hf) :=
  fin_strictMono_of_lt_succ fun m hm ↦ (deltaFin_lt_deltaFin_iff _ _).mpr
    (((isRightComb_image_iff_of_strictMono hf).mp hX).2 m (by omega))

/-- Whenever `X` is a left or right comb, `#(projFinSet X) = #X - 1`. -/
theorem card_projFinSet_of_comb {N : ℕ} {X : Finset (Fin (2 ^ N))}
    (h : IsLeftComb X ∨ IsRightComb X) : #(projFinSet X) = #X - 1 := by
  have hximg := univ_image_orderEmbOfFin X; set x := X.orderEmbOfFin rfl
  conv_lhs => rw [← hximg]
  rw [projFinSet_image_eq_stepDeltaFin x.strictMono, Finset.card_image_of_injective,
    Finset.card_fin]
  rcases h with hL | hR
  · exact (IsLeftComb.stepDeltaFin_strictAnti x.strictMono (hximg.symm ▸ hL)).injective
  · exact (IsRightComb.stepDeltaFin_strictMono x.strictMono (hximg.symm ▸ hR)).injective

/-- In a left comb $X = \{x_0 < \cdots < x_{t-1}\}$, for all $0 \le i < j < t$,
$a(x_i, x_j) = a(x_{j-1}, x_j)$ and $\delta(x_i, x_j) = \delta(x_{j-1}, x_j)$. -/
theorem IsLeftComb.gca_eq_pred {N t : ℕ} {f : Fin t → Fin (2 ^ N)} (hf : StrictMono f)
    (hX : IsLeftComb (Finset.univ.image f)) {i j : Fin t} (hij : i < j) :
    gca (f i) (f j) = gca (f ⟨j.1 - 1, by omega⟩) (f j) ∧
      delta (f i) (f j) = delta (f ⟨j.1 - 1, by omega⟩) (f j) := by
  obtain ⟨_, hdec⟩ := (isLeftComb_image_iff_of_strictMono hf).mp hX
  have haux : ∀ d b : ℕ, (hb : b < t) → b = i.1 + 1 + d →
      gca (f i) (f ⟨b, hb⟩) = gca (f ⟨b - 1, by omega⟩) (f ⟨b, hb⟩) ∧
        delta (f i) (f ⟨b, hb⟩) = delta (f ⟨b - 1, by omega⟩) (f ⟨b, hb⟩) := by
    intro d; induction d with
    | zero =>
      intro b hb _; rw [← (Fin.ext (by dsimp; omega) : i = ⟨b - 1, by omega⟩)]; exact ⟨rfl, rfl⟩
    | succ d ih =>
      intro b hb _; obtain ⟨_, hdel'⟩ := ih (b - 1) (by omega) (by omega)
      have hlt : delta (f ⟨b - 1, by omega⟩) (f ⟨b, hb⟩) < delta (f i) (f ⟨b - 1, by omega⟩) := by
        rw [hdel']; have hstep := hdec (b - 2) (by omega)
        have h1 : (⟨b - 2 + 1, by omega⟩ : Fin t) = ⟨b - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have h2 : (⟨b - 2 + 2, by omega⟩ : Fin t) = ⟨b, hb⟩ := Fin.ext (by dsimp; omega)
        rwa [h1, h2] at hstep
      have hlt1 : f i < f ⟨b - 1, by omega⟩ := hf (Fin.lt_def.mpr (by dsimp; omega))
      have hlt2 : f ⟨b - 1, by omega⟩ < f ⟨b, hb⟩ := hf (Fin.lt_def.mpr (by dsimp; omega))
      rcases delta_trichotomy_of_lt hlt1 hlt2 with ⟨_, hgcaEq, _⟩ | ⟨_, _, _⟩
      · exact ⟨hgcaEq, by rw [delta_def, hgcaEq, ← delta_def]⟩
      · omega
  have := Fin.lt_def.mp hij; exact haux (j.1 - i.1 - 1) j.1 j.2 (by omega)

/-- In a right comb $X = \{x_0 < \cdots < x_{t-1}\}$, for all $0 \le i < j < t$,
$a(x_i, x_j) = a(x_i, x_{i+1})$ and $\delta(x_i, x_j) = \delta(x_i, x_{i+1})$. -/
theorem IsRightComb.gca_eq_succ {N t : ℕ} {f : Fin t → Fin (2 ^ N)} (hf : StrictMono f)
    (hX : IsRightComb (Finset.univ.image f)) {i j : Fin t} (hij : i < j) :
    gca (f i) (f j) = gca (f i) (f ⟨i.1 + 1, by omega⟩) ∧
      delta (f i) (f j) = delta (f i) (f ⟨i.1 + 1, by omega⟩) := by
  obtain ⟨_, hinc⟩ := (isRightComb_image_iff_of_strictMono hf).mp hX
  have haux : ∀ d a : ℕ, (ha : a + 1 < t) → j.1 = a + 1 + d →
      gca (f ⟨a, by omega⟩) (f j) = gca (f ⟨a, by omega⟩) (f ⟨a + 1, ha⟩) ∧
        delta (f ⟨a, by omega⟩) (f j) = delta (f ⟨a, by omega⟩) (f ⟨a + 1, ha⟩) := by
    intro d; induction d with
    | zero =>
      intro a ha _; rw [← (Fin.ext (by dsimp; omega) : j = ⟨a + 1, ha⟩)]; exact ⟨rfl, rfl⟩
    | succ d ih =>
      intro a ha _; have := j.2; obtain ⟨_, hdel'⟩ := ih (a + 1) (by omega) (by omega)
      have hlt : delta (f ⟨a, by omega⟩) (f ⟨a + 1, ha⟩) < delta (f ⟨a + 1, ha⟩) (f j) := by
        rw [hdel']; exact hinc a (by omega)
      have hlt1 : f ⟨a, by omega⟩ < f ⟨a + 1, ha⟩ := hf (Fin.lt_def.mpr (by dsimp; omega))
      have hlt2 : f ⟨a + 1, ha⟩ < f j := hf (Fin.lt_def.mpr (by dsimp; omega))
      rcases delta_trichotomy_of_lt hlt1 hlt2 with ⟨_, _, _⟩ | ⟨_, hgcaEq, _⟩
      · omega
      · exact ⟨hgcaEq, by rw [delta_def, hgcaEq, ← delta_def]⟩
  have := Fin.lt_def.mp hij; have := j.2; exact haux (j.1 - i.1 - 1) i.1 (by omega) (by omega)

/-- Subcomb closure for left combs: any subset `Y ⊆ X` of size at least `3` inside a left comb `X`
is also a left comb. -/
theorem IsLeftComb.subset {N : ℕ} {X Y : Finset (Fin (2 ^ N))} (hX : IsLeftComb X)
    (hYX : Y ⊆ X) (hY : 3 ≤ #Y) : IsLeftComb Y := by
  rw [isLeftComb_iff]; refine ⟨hY, fun i hi ↦ ?_⟩
  have hximg := univ_image_orderEmbOfFin X
  have hyMem : ∀ k : Fin #Y, Y.orderEmbOfFin rfl k ∈ X :=
    fun k ↦ hYX (Finset.orderEmbOfFin_mem Y rfl k)
  set x := X.orderEmbOfFin rfl; set y := Y.orderEmbOfFin rfl
  have hmem : ∀ k : Fin #Y, ∃ idx : Fin #X, x idx = y k := fun k ↦ by
    rcases Finset.mem_image.mp (hximg.symm ▸ hyMem k) with ⟨idx, _, hEq⟩; exact ⟨idx, hEq⟩
  obtain ⟨i₀, hi₀⟩ := hmem ⟨i, by omega⟩
  obtain ⟨i₁, hi₁⟩ := hmem ⟨i + 1, by omega⟩
  obtain ⟨i₂, hi₂⟩ := hmem ⟨i + 2, hi⟩
  have h01 : i₀ < i₁ := x.lt_iff_lt.mp (by
    rw [hi₀, hi₁]; exact y.strictMono (Fin.lt_def.mpr (by dsimp; omega)))
  have h12 : i₁ < i₂ := x.lt_iff_lt.mp (by
    rw [hi₁, hi₂]; exact y.strictMono (Fin.lt_def.mpr (by dsimp; omega)))
  have hX' : IsLeftComb (Finset.univ.image x) := hximg.symm ▸ hX
  rw [← hi₀, ← hi₁, ← hi₂, (IsLeftComb.gca_eq_pred x.strictMono hX' h01).2,
    (IsLeftComb.gca_eq_pred x.strictMono hX' h12).2]
  have := Fin.lt_def.mp h01; have := Fin.lt_def.mp h12; have := i₂.2
  have hanti := IsLeftComb.stepDeltaFin_strictAnti x.strictMono hX'
    (Fin.lt_def.mpr (by dsimp; omega) :
      (⟨i₁.1 - 1, by omega⟩ : Fin (#X - 1)) < ⟨i₂.1 - 1, by omega⟩)
  rw [stepDeltaFin, stepDeltaFin, deltaFin_lt_deltaFin_iff] at hanti
  have he1 : (⟨i₁.1 - 1 + 1, by omega⟩ : Fin #X) = i₁ := Fin.ext (by dsimp; omega)
  have he2 : (⟨i₂.1 - 1 + 1, by omega⟩ : Fin #X) = i₂ := Fin.ext (by dsimp; omega)
  rwa [he1, he2] at hanti

/-- Subcomb closure for right combs: any subset `Y ⊆ X` of size at least `3` inside a right comb `X`
is also a right comb. -/
theorem IsRightComb.subset {N : ℕ} {X Y : Finset (Fin (2 ^ N))} (hX : IsRightComb X)
    (hYX : Y ⊆ X) (hY : 3 ≤ #Y) : IsRightComb Y := by
  rw [isRightComb_iff]; refine ⟨hY, fun i hi ↦ ?_⟩
  have hximg := univ_image_orderEmbOfFin X
  have hyMem : ∀ k : Fin #Y, Y.orderEmbOfFin rfl k ∈ X :=
    fun k ↦ hYX (Finset.orderEmbOfFin_mem Y rfl k)
  set x := X.orderEmbOfFin rfl; set y := Y.orderEmbOfFin rfl
  have hmem : ∀ k : Fin #Y, ∃ idx : Fin #X, x idx = y k := fun k ↦ by
    rcases Finset.mem_image.mp (hximg.symm ▸ hyMem k) with ⟨idx, _, hEq⟩; exact ⟨idx, hEq⟩
  obtain ⟨i₀, hi₀⟩ := hmem ⟨i, by omega⟩
  obtain ⟨i₁, hi₁⟩ := hmem ⟨i + 1, by omega⟩
  obtain ⟨i₂, hi₂⟩ := hmem ⟨i + 2, hi⟩
  have h01 : i₀ < i₁ := x.lt_iff_lt.mp (by
    rw [hi₀, hi₁]; exact y.strictMono (Fin.lt_def.mpr (by dsimp; omega)))
  have h12 : i₁ < i₂ := x.lt_iff_lt.mp (by
    rw [hi₁, hi₂]; exact y.strictMono (Fin.lt_def.mpr (by dsimp; omega)))
  have hX' : IsRightComb (Finset.univ.image x) := hximg.symm ▸ hX
  rw [← hi₀, ← hi₁, ← hi₂, (IsRightComb.gca_eq_succ x.strictMono hX' h01).2,
    (IsRightComb.gca_eq_succ x.strictMono hX' h12).2]
  have := Fin.lt_def.mp h01; have := Fin.lt_def.mp h12; have := i₂.2
  have hmono := IsRightComb.stepDeltaFin_strictMono x.strictMono hX'
    (Fin.lt_def.mpr (by dsimp; omega) : (⟨i₀.1, by omega⟩ : Fin (#X - 1)) < ⟨i₁.1, by omega⟩)
  rwa [stepDeltaFin, stepDeltaFin, deltaFin_lt_deltaFin_iff] at hmono

/-- Subcomb projection formula for left combs: for a left comb $X = \{f(0) < \cdots < f(t-1)\}$ and
strictly increasing indices $g : \mathrm{Fin}\,k \to \mathrm{Fin}\,t$,
$\pi(\{f(g(r)) : r\}) = \{\delta_{g(r) - 1} : 1 \le r < k\}$. -/
theorem IsLeftComb.projFinSet_comp {N t k : ℕ} {f : Fin t → Fin (2 ^ N)} (hf : StrictMono f)
    (hX : IsLeftComb (Finset.univ.image f)) {g : Fin k → Fin t} (hg : StrictMono g) :
    projFinSet (Finset.univ.image (f ∘ g)) =
      (Finset.univ : Finset (Fin (k - 1))).image (fun r ↦
        stepDeltaFin hf ⟨(g ⟨r.1 + 1, by have := r.2; omega⟩).1 - 1, by
          have := r.2; have := (g ⟨r.1 + 1, by omega⟩).2
          have := Fin.lt_def.mp (hg (Fin.lt_def.mpr (by dsimp; omega) :
            (⟨0, by omega⟩ : Fin k) < ⟨r.1 + 1, by omega⟩)); omega⟩) := by
  rw [projFinSet_image_eq_stepDeltaFin (hf.comp hg)]
  ext d; simp only [Finset.mem_image, Finset.mem_univ, true_and]; refine exists_congr fun r ↦ ?_
  have := r.2
  have hlt : g ⟨r.1, by omega⟩ < g ⟨r.1 + 1, by omega⟩ := hg (Fin.lt_def.mpr (by dsimp; omega))
  have := Fin.lt_def.mp hlt; have hd := (IsLeftComb.gca_eq_pred hf hX hlt).2
  have hEq : stepDeltaFin (hf.comp hg) r =
      stepDeltaFin hf ⟨(g ⟨r.1 + 1, by omega⟩).1 - 1, by
        have := (g ⟨r.1 + 1, by omega⟩).2; omega⟩ := by
    rw [stepDeltaFin, stepDeltaFin, deltaFin_eq_deltaFin_iff]
    change delta (f (g ⟨r.1, _⟩)) (f (g ⟨r.1 + 1, _⟩)) =
      delta (f ⟨(g ⟨r.1 + 1, _⟩).1 - 1, _⟩) (f ⟨(g ⟨r.1 + 1, _⟩).1 - 1 + 1, _⟩)
    have he : (⟨(g ⟨r.1 + 1, by omega⟩).1 - 1 + 1, by
        have := (g ⟨r.1 + 1, by omega⟩).2; omega⟩ : Fin t) = g ⟨r.1 + 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [he]; exact hd
  rw [hEq]

/-- Subcomb projection formula for right combs: for a right comb $X = \{f(0) < \cdots < f(t-1)\}$
and strictly increasing indices $g : \mathrm{Fin}\,k \to \mathrm{Fin}\,t$,
$\pi(\{f(g(r)) : r\}) = \{\delta_{g(r)} : 0 \le r < k - 1\}$. -/
theorem IsRightComb.projFinSet_comp {N t k : ℕ} {f : Fin t → Fin (2 ^ N)} (hf : StrictMono f)
    (hX : IsRightComb (Finset.univ.image f)) {g : Fin k → Fin t} (hg : StrictMono g) :
    projFinSet (Finset.univ.image (f ∘ g)) =
      (Finset.univ : Finset (Fin (k - 1))).image (fun r ↦
        stepDeltaFin hf ⟨(g ⟨r.1, by have := r.2; omega⟩).1, by
          have := r.2; have := (g ⟨r.1 + 1, by omega⟩).2
          have := Fin.lt_def.mp (hg (Fin.lt_def.mpr (by dsimp; omega) :
            (⟨r.1, by omega⟩ : Fin k) < ⟨r.1 + 1, by omega⟩)); omega⟩) := by
  rw [projFinSet_image_eq_stepDeltaFin (hf.comp hg)]
  ext d; simp only [Finset.mem_image, Finset.mem_univ, true_and]; refine exists_congr fun r ↦ ?_
  have := r.2
  have hlt : g ⟨r.1, by omega⟩ < g ⟨r.1 + 1, by omega⟩ := hg (Fin.lt_def.mpr (by dsimp; omega))
  have hd := (IsRightComb.gca_eq_succ hf hX hlt).2
  have hEq : stepDeltaFin (hf.comp hg) r =
      stepDeltaFin hf ⟨(g ⟨r.1, by omega⟩).1, by
        have := Fin.lt_def.mp hlt; have := (g ⟨r.1 + 1, by omega⟩).2; omega⟩ := by
    rw [stepDeltaFin, stepDeltaFin, deltaFin_eq_deltaFin_iff]; exact hd
  rw [hEq]

/-- For a left comb `X`, `rightPart X = {max X}` and `leftPart X = X \ {max X}`. -/
theorem IsLeftComb.leftPart_and_rightPart {N : ℕ} {X : Finset (Fin (2 ^ N))} (hX : IsLeftComb X)
    (hne : X.Nonempty := Finset.card_pos.mp (by have := hX.three_le_card; omega)) :
    leftPart X = X.erase (X.max' hne) ∧ rightPart X = {X.max' hne} ∧
      #(leftPart X) = #X - 1 ∧ #(rightPart X) = 1 := by
  have h3 := hX.three_le_card; have hximg := univ_image_orderEmbOfFin X
  have hmin0 : X.min' hne = X.orderEmbOfFin rfl ⟨0, by omega⟩ :=
    (Finset.orderEmbOfFin_zero rfl (by omega)).symm
  have hmax0 : X.max' hne = X.orderEmbOfFin rfl ⟨#X - 1, by omega⟩ :=
    (Finset.orderEmbOfFin_last rfl (by omega)).symm
  have hxMem : ∀ idx : Fin #X, X.orderEmbOfFin rfl idx ∈ X := Finset.orderEmbOfFin_mem X rfl
  set x := X.orderEmbOfFin rfl
  have hgca : setGca X = gca (x ⟨#X - 2, by omega⟩) (x ⟨#X - 1, by omega⟩) := by
    rw [setGca_of_nonempty hne, hmin0, hmax0]
    have h := (IsLeftComb.gca_eq_pred x.strictMono (hximg.symm ▸ hX)
      (Fin.lt_def.mpr (by dsimp; omega) : (⟨0, by omega⟩ : Fin #X) < ⟨#X - 1, by omega⟩)).1
    have he : (⟨(#X - 1) - 1, by omega⟩ : Fin #X) = ⟨#X - 2, by omega⟩ := Fin.ext (by dsimp; omega)
    exact h.trans (by rw [he])
  obtain ⟨hLpen, _⟩ := isLeftDesc_gca_and_isRightDesc_gca (x.strictMono
    (Fin.lt_def.mpr (by dsimp; omega) : (⟨#X - 2, by omega⟩ : Fin #X) < ⟨#X - 1, by omega⟩))
  have hpenMemL : x ⟨#X - 2, by omega⟩ ∈ leftPart X := mem_leftPart_iff.mpr ⟨hxMem _, hgca ▸ hLpen⟩
  obtain ⟨hminL, hmaxR⟩ := min'_mem_leftPart_and_max'_mem_rightPart (by omega : 2 ≤ #X) hne
  have hdisj := Finset.disjoint_left.mp (disjoint_leftPart_rightPart X)
  have hL_eq : leftPart X = X.erase (X.max' hne) := by
    ext z; simp only [Finset.mem_erase]
    refine ⟨fun hz ↦ ⟨fun hEq ↦ hdisj hz (hEq ▸ hmaxR), leftPart_subset X hz⟩,
      fun ⟨hneMax, hzX⟩ ↦ ?_⟩
    rcases Finset.mem_image.mp (hximg ▸ hzX) with ⟨idx, _, rfl⟩
    have hneIdx : idx.1 ≠ #X - 1 := fun hEq ↦ hneMax (by rw [hmax0]; congr 1; exact Fin.ext hEq)
    exact mem_leftPart_of_le hminL hpenMemL hzX (X.min'_le _ hzX)
      (x.monotone (Fin.le_def.mpr (by dsimp; have := idx.2; omega)))
  have hR_eq : rightPart X = {X.max' hne} := by
    ext z; simp only [Finset.mem_singleton]; refine ⟨fun hz ↦ ?_, fun hEq ↦ hEq ▸ hmaxR⟩
    by_contra hneMax; exact hdisj (hL_eq ▸ Finset.mem_erase.mpr ⟨hneMax, rightPart_subset X hz⟩) hz
  exact ⟨hL_eq, hR_eq, by rw [hL_eq, Finset.card_erase_of_mem (X.max'_mem hne)], by simp [hR_eq]⟩

/-- For a right comb `X`, `leftPart X = {min X}` and `rightPart X = X \ {min X}`. -/
theorem IsRightComb.leftPart_and_rightPart {N : ℕ} {X : Finset (Fin (2 ^ N))} (hX : IsRightComb X)
    (hne : X.Nonempty := Finset.card_pos.mp (by have := hX.three_le_card; omega)) :
    leftPart X = {X.min' hne} ∧ rightPart X = X.erase (X.min' hne) ∧
      #(leftPart X) = 1 ∧ #(rightPart X) = #X - 1 := by
  have h3 := hX.three_le_card; have hximg := univ_image_orderEmbOfFin X
  have hmin0 : X.min' hne = X.orderEmbOfFin rfl ⟨0, by omega⟩ :=
    (Finset.orderEmbOfFin_zero rfl (by omega)).symm
  have hmax0 : X.max' hne = X.orderEmbOfFin rfl ⟨#X - 1, by omega⟩ :=
    (Finset.orderEmbOfFin_last rfl (by omega)).symm
  have hxMem : ∀ idx : Fin #X, X.orderEmbOfFin rfl idx ∈ X := Finset.orderEmbOfFin_mem X rfl
  set x := X.orderEmbOfFin rfl
  have hgca : setGca X = gca (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) := by
    rw [setGca_of_nonempty hne, hmin0, hmax0]
    exact (IsRightComb.gca_eq_succ x.strictMono (hximg.symm ▸ hX)
      (Fin.lt_def.mpr (by dsimp; omega) : (⟨0, by omega⟩ : Fin #X) < ⟨#X - 1, by omega⟩)).1
  obtain ⟨_, hRsec⟩ := isLeftDesc_gca_and_isRightDesc_gca
    (x.strictMono (Fin.lt_def.mpr (by dsimp; omega) : (⟨0, by omega⟩ : Fin #X) < ⟨1, by omega⟩))
  have hsecMemR : x ⟨1, by omega⟩ ∈ rightPart X := mem_rightPart_iff.mpr ⟨hxMem _, hgca ▸ hRsec⟩
  obtain ⟨hminL, hmaxR⟩ := min'_mem_leftPart_and_max'_mem_rightPart (by omega : 2 ≤ #X) hne
  have hdisj := Finset.disjoint_left.mp (disjoint_leftPart_rightPart X)
  have hR_eq : rightPart X = X.erase (X.min' hne) := by
    ext z; simp only [Finset.mem_erase]
    refine ⟨fun hz ↦ ⟨fun hEq ↦ hdisj (hEq ▸ hminL) hz, rightPart_subset X hz⟩,
      fun ⟨hneMin, hzX⟩ ↦ ?_⟩
    rcases Finset.mem_image.mp (hximg ▸ hzX) with ⟨idx, _, rfl⟩
    have hneIdx : idx.1 ≠ 0 := fun hEq ↦ hneMin (by rw [hmin0]; congr 1; exact Fin.ext hEq)
    exact mem_rightPart_of_le hsecMemR hmaxR hzX
      (x.monotone (Fin.le_def.mpr (by dsimp; omega))) (X.le_max' _ hzX)
  have hL_eq : leftPart X = {X.min' hne} := by
    ext z; simp only [Finset.mem_singleton]; refine ⟨fun hz ↦ ?_, fun hEq ↦ hEq ▸ hminL⟩
    by_contra hneMin; exact hdisj hz (hR_eq ▸ Finset.mem_erase.mpr ⟨hneMin, leftPart_subset X hz⟩)
  exact ⟨hL_eq, hR_eq, by simp [hL_eq], by rw [hR_eq, Finset.card_erase_of_mem (X.min'_mem hne)]⟩

/-- Every 3-element leaf set is either a left comb or a right comb. -/
theorem isLeftComb_or_isRightComb_of_card_three {N : ℕ} {X : Finset (Fin (2 ^ N))}
    (hX : #X = 3) : IsLeftComb X ∨ IsRightComb X := by
  have h01 : X.orderEmbOfFin rfl ⟨0, by omega⟩ < X.orderEmbOfFin rfl ⟨1, by omega⟩ :=
    (X.orderEmbOfFin rfl).strictMono (Fin.lt_def.mpr (by dsimp; omega))
  have h12 : X.orderEmbOfFin rfl ⟨1, by omega⟩ < X.orderEmbOfFin rfl ⟨2, by omega⟩ :=
    (X.orderEmbOfFin rfl).strictMono (Fin.lt_def.mpr (by dsimp; omega))
  rcases lt_or_gt_of_ne (delta_ne_of_lt h01 h12) with hlt | hgt
  · right; refine isRightComb_iff.mpr ⟨by omega, fun i hi ↦ ?_⟩
    have hi0 : i = 0 := by omega
    subst hi0; exact hlt
  · left; refine isLeftComb_iff.mpr ⟨by omega, fun i hi ↦ ?_⟩
    have hi0 : i = 0 := by omega
    subst hi0; exact hgt

private lemma image_fin_three_eq_triple {α : Type*} [DecidableEq α] {x y z : α} :
    Finset.univ.image (![x, y, z] : Fin 3 → α) = ({x, y, z} : Finset α) := by
  ext a; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp
  · rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]

/-- Characterization of 3-element left and right combs on `{x, y, z}` for `x < y < z`. -/
theorem isLeftComb_and_isRightComb_triple_iff {N : ℕ} {x y z : Fin (2 ^ N)}
    (hxy : x < y) (hyz : y < z) :
    (IsLeftComb ({x, y, z} : Finset (Fin (2 ^ N))) ↔ delta y z < delta x y) ∧
      (IsRightComb ({x, y, z} : Finset (Fin (2 ^ N))) ↔ delta x y < delta y z) := by
  have hf : StrictMono (![x, y, z] : Fin 3 → Fin (2 ^ N)) :=
    fin_strictMono_of_lt_succ fun i hi ↦ by rcases i with _ | _ | _; exacts [hxy, hyz, by omega]
  rw [← image_fin_three_eq_triple, isLeftComb_image_iff_of_strictMono hf,
    isRightComb_image_iff_of_strictMono hf]
  constructor
  · refine ⟨fun ⟨_, h⟩ ↦ by simpa using h 0 (by omega), fun h ↦ ⟨by omega, fun i hi ↦ ?_⟩⟩
    have hi0 : i = 0 := by omega
    subst hi0; simpa using h
  · refine ⟨fun ⟨_, h⟩ ↦ by simpa using h 0 (by omega), fun h ↦ ⟨by omega, fun i hi ↦ ?_⟩⟩
    have hi0 : i = 0 := by omega
    subst hi0; simpa using h

/-- A leaf subset `X` forms an *$(\ell, r)$-split* if `#X ≥ 3`, `ℓ > 0`, `r > 0`, `X` is neither a
left comb nor a right comb, and `#(leftPart X) = ℓ`, `#(rightPart X) = r`. -/
def IsSplit {N : ℕ} (ℓ r : ℕ) (X : Finset (Fin (2 ^ N))) : Prop :=
  3 ≤ #X ∧ 0 < ℓ ∧ 0 < r ∧ ¬ IsLeftComb X ∧ ¬ IsRightComb X ∧
    #(leftPart X) = ℓ ∧ #(rightPart X) = r

lemma isSplit_iff {N ℓ r : ℕ} {X : Finset (Fin (2 ^ N))} :
    IsSplit ℓ r X ↔ 3 ≤ #X ∧ 0 < ℓ ∧ 0 < r ∧ ¬ IsLeftComb X ∧ ¬ IsRightComb X ∧
      #(leftPart X) = ℓ ∧ #(rightPart X) = r := Iff.rfl

instance instDecidablePredIsSplit (N ℓ r : ℕ) : DecidablePred (@IsSplit N ℓ r) := fun X ↦
  inferInstanceAs (Decidable (3 ≤ #X ∧ 0 < ℓ ∧ 0 < r ∧ ¬ IsLeftComb X ∧ ¬ IsRightComb X ∧
    #(leftPart X) = ℓ ∧ #(rightPart X) = r))

/-- A leaf subset `X` forms a *balanced split* if it is an $(\ell, r)$-split with $\ell \ge 2$ and
$r \ge 2$. -/
def IsBalancedSplit {N : ℕ} (X : Finset (Fin (2 ^ N))) : Prop := ∃ ℓ ≥ 2, ∃ r ≥ 2, IsSplit ℓ r X

theorem isBalancedSplit_iff {N : ℕ} {X : Finset (Fin (2 ^ N))} :
    IsBalancedSplit X ↔
      3 ≤ #X ∧ ¬ IsLeftComb X ∧ ¬ IsRightComb X ∧ 2 ≤ #(leftPart X) ∧ 2 ≤ #(rightPart X) := by
  refine ⟨fun ⟨ℓ, hℓ, r, hr, hsp⟩ ↦ ?_, fun ⟨h3, hnL, hnR, hL2, hR2⟩ ↦ ⟨#(leftPart X), hL2,
      #(rightPart X), hR2, isSplit_iff.mpr ⟨h3, by omega, by omega, hnL, hnR, rfl, rfl⟩⟩⟩
  obtain ⟨h3, _, _, hnL, hnR, hL, hR⟩ := isSplit_iff.mp hsp
  exact ⟨h3, hnL, hnR, by omega, by omega⟩

instance instDecidablePredIsBalancedSplit (N : ℕ) : DecidablePred (@IsBalancedSplit N) :=
  fun _ ↦ decidable_of_iff _ isBalancedSplit_iff.symm

lemma IsBalancedSplit.not_isLeftComb {N : ℕ} {X : Finset (Fin (2 ^ N))} (h : IsBalancedSplit X) :
    ¬ IsLeftComb X := (isBalancedSplit_iff.mp h).2.1
lemma IsBalancedSplit.not_isRightComb {N : ℕ} {X : Finset (Fin (2 ^ N))} (h : IsBalancedSplit X) :
    ¬ IsRightComb X := (isBalancedSplit_iff.mp h).2.2.1
lemma IsSplit.not_isLeftComb {N ℓ r : ℕ} {X : Finset (Fin (2 ^ N))} (h : IsSplit ℓ r X) :
    ¬ IsLeftComb X := (isSplit_iff.mp h).2.2.2.1
lemma IsSplit.not_isRightComb {N ℓ r : ℕ} {X : Finset (Fin (2 ^ N))} (h : IsSplit ℓ r X) :
    ¬ IsRightComb X := (isSplit_iff.mp h).2.2.2.2.1

lemma IsSplit.eq_of_isSplit {N ℓ₁ r₁ ℓ₂ r₂ : ℕ} {X : Finset (Fin (2 ^ N))}
    (h₁ : IsSplit ℓ₁ r₁ X) (h₂ : IsSplit ℓ₂ r₂ X) : ℓ₁ = ℓ₂ ∧ r₁ = r₂ :=
  ⟨(isSplit_iff.mp h₁).2.2.2.2.2.1.symm.trans (isSplit_iff.mp h₂).2.2.2.2.2.1,
   (isSplit_iff.mp h₁).2.2.2.2.2.2.symm.trans (isSplit_iff.mp h₂).2.2.2.2.2.2⟩

lemma IsSplit.not_isBalancedSplit_of_left_one {N r : ℕ} {X : Finset (Fin (2 ^ N))}
    (h : IsSplit 1 r X) : ¬ IsBalancedSplit X := fun hb ↦ by
  have hL := (isSplit_iff.mp h).2.2.2.2.2.1; have h2 := (isBalancedSplit_iff.mp hb).2.2.2.1; omega

lemma IsSplit.not_isBalancedSplit_of_right_one {N ℓ : ℕ} {X : Finset (Fin (2 ^ N))}
    (h : IsSplit ℓ 1 X) : ¬ IsBalancedSplit X := fun hb ↦ by
  have hR := (isSplit_iff.mp h).2.2.2.2.2.2; have h2 := (isBalancedSplit_iff.mp hb).2.2.2.2; omega

/-- Exhaustive 5-way shape classification for leaf sets of cardinality `k ≥ 4`: every `k`-element
subset is a left comb, a right comb, a balanced split, a `(k - 1, 1)`-split, or a
`(1, k - 1)`-split. -/
theorem shape_classification_of_card_eq {N k : ℕ} (hk : 4 ≤ k) {X : Finset (Fin (2 ^ N))}
    (hX : #X = k) : IsLeftComb X ∨ IsRightComb X ∨ IsBalancedSplit X ∨
      IsSplit (k - 1) 1 X ∨ IsSplit 1 (k - 1) X := by
  by_cases hL : IsLeftComb X
  · exact Or.inl hL
  · by_cases hR : IsRightComb X
    · exact Or.inr (Or.inl hR)
    · have hsum := card_leftPart_add_card_rightPart (X := X) (by omega)
      have hposL : 1 ≤ #(leftPart X) := Finset.card_pos.mpr (leftPart_nonempty (by omega))
      have hposR : 1 ≤ #(rightPart X) := Finset.card_pos.mpr (rightPart_nonempty (by omega))
      by_cases hL1 : #(leftPart X) = 1
      · exact Or.inr (Or.inr (Or.inr (Or.inr
          (isSplit_iff.mpr ⟨by omega, by omega, by omega, hL, hR, hL1, by omega⟩))))
      · by_cases hR1 : #(rightPart X) = 1
        · exact Or.inr (Or.inr (Or.inr (Or.inl
            (isSplit_iff.mpr ⟨by omega, by omega, by omega, hL, hR, by omega, hR1⟩))))
        · exact Or.inr (Or.inr (Or.inl
            (isBalancedSplit_iff.mpr ⟨by omega, hL, hR, by omega, by omega⟩)))

/-! ### 4. Stepping-up coloring rules `chi3`, `chi4`, and `Fin.rev` reversing symmetry
(`\label{eqn: coloring3}`, `\label{eqn: coloring4}`, lines 717–741 & 2971–2979) -/

/-- Stepping-up 4-coloring rule $\chi_c : [2^N]^{(3)} \to \mathbb{Z}_4$ for $3$-element leaf sets
induced by a 2-coloring $c : [N]^{(2)} \to \mathrm{Fin}\,2$. -/
def chi3 {N : ℕ} (c : {e : Finset (Fin N) // #e = 2} → Fin 2)
    (e : {e : Finset (Fin (2 ^ N)) // #e = 3}) : ZMod 4 :=
  let p : {s : Finset (Fin N) // #s = 2} :=
    ⟨projFinSet e.1,
      (card_projFinSet_of_comb (isLeftComb_or_isRightComb_of_card_three e.2)).trans (by rw [e.2])⟩
  if IsLeftComb e.1 then ((c p : ℕ) : ZMod 4) else 3 - ((c p : ℕ) : ZMod 4)

@[simp] theorem chi3_of_isLeftComb {N : ℕ} (c : {e : Finset (Fin N) // #e = 2} → Fin 2)
    (e : {e : Finset (Fin (2 ^ N)) // #e = 3}) (hL : IsLeftComb e.1) :
    chi3 c e =
      ((c ⟨projFinSet e.1, (card_projFinSet_of_comb (Or.inl hL)).trans (by rw [e.2])⟩ : ℕ) :
        ZMod 4) := by simp [chi3, hL]

@[simp] theorem chi3_of_isRightComb {N : ℕ} (c : {e : Finset (Fin N) // #e = 2} → Fin 2)
    (e : {e : Finset (Fin (2 ^ N)) // #e = 3}) (hR : IsRightComb e.1) :
    chi3 c e =
      3 - ((c ⟨projFinSet e.1, (card_projFinSet_of_comb (Or.inr hR)).trans (by rw [e.2])⟩ : ℕ) :
        ZMod 4) := by
  have hnL : ¬ IsLeftComb e.1 := fun hL ↦ hL.not_isRightComb hR; simp [chi3, hnL]

theorem isLeftComb_of_chi3_mem_zero_one {N : ℕ} {c : {e : Finset (Fin N) // #e = 2} → Fin 2}
    {e : {e : Finset (Fin (2 ^ N)) // #e = 3}} (h : chi3 c e = 0 ∨ chi3 c e = 1) :
    IsLeftComb e.1 := by
  rcases isLeftComb_or_isRightComb_of_card_three e.2 with hL | hR
  · exact hL
  · rw [chi3_of_isRightComb c e hR] at h
    generalize c ⟨projFinSet e.1, _⟩ = v at h
    fin_cases v <;> exact absurd h (by decide)

/-- Stepping-up 4-coloring rule $\chi_c : [2^N]^{(k)} \to \mathbb{Z}_4$ for $k \ge 4$ induced by a
4-coloring $c : [N]^{(k-1)} \to \mathbb{Z}_4$. -/
def chi4 {N k : ℕ} (_hk : 4 ≤ k) (c : {e : Finset (Fin N) // #e = k - 1} → ZMod 4)
    (e : {e : Finset (Fin (2 ^ N)) // #e = k}) : ZMod 4 :=
  if hL : IsLeftComb e.1 then
    3 - c ⟨projFinSet e.1, (card_projFinSet_of_comb (Or.inl hL)).trans (by rw [e.2])⟩
  else if hR : IsRightComb e.1 then
    c ⟨projFinSet e.1, (card_projFinSet_of_comb (Or.inr hR)).trans (by rw [e.2])⟩
  else if IsBalancedSplit e.1 then 0
  else if IsSplit (k - 1) 1 e.1 then 1
  else 2

@[simp] theorem chi4_of_isLeftComb {N k : ℕ} (hk : 4 ≤ k)
    (c : {e : Finset (Fin N) // #e = k - 1} → ZMod 4)
    (e : {e : Finset (Fin (2 ^ N)) // #e = k}) (hL : IsLeftComb e.1) :
    chi4 hk c e =
      3 - c ⟨projFinSet e.1, (card_projFinSet_of_comb (Or.inl hL)).trans (by rw [e.2])⟩ := by
  simp [chi4, hL]

@[simp] theorem chi4_of_isRightComb {N k : ℕ} (hk : 4 ≤ k)
    (c : {e : Finset (Fin N) // #e = k - 1} → ZMod 4)
    (e : {e : Finset (Fin (2 ^ N)) // #e = k}) (hR : IsRightComb e.1) :
    chi4 hk c e =
      c ⟨projFinSet e.1, (card_projFinSet_of_comb (Or.inr hR)).trans (by rw [e.2])⟩ := by
  have hnL : ¬ IsLeftComb e.1 := fun hL ↦ hL.not_isRightComb hR; simp [chi4, hnL, hR]

@[simp] theorem chi4_of_isBalancedSplit {N k : ℕ} (hk : 4 ≤ k)
    (c : {e : Finset (Fin N) // #e = k - 1} → ZMod 4)
    (e : {e : Finset (Fin (2 ^ N)) // #e = k}) (hB : IsBalancedSplit e.1) :
    chi4 hk c e = 0 := by simp [chi4, hB.not_isLeftComb, hB.not_isRightComb, hB]

@[simp] theorem chi4_of_isSplit_sub_one_one {N k : ℕ} (hk : 4 ≤ k)
    (c : {e : Finset (Fin N) // #e = k - 1} → ZMod 4)
    (e : {e : Finset (Fin (2 ^ N)) // #e = k}) (hS : IsSplit (k - 1) 1 e.1) :
    chi4 hk c e = 1 := by
  simp [chi4, hS.not_isLeftComb, hS.not_isRightComb, hS.not_isBalancedSplit_of_right_one, hS]

@[simp] theorem chi4_of_isSplit_one_sub_one {N k : ℕ} (hk : 4 ≤ k)
    (c : {e : Finset (Fin N) // #e = k - 1} → ZMod 4)
    (e : {e : Finset (Fin (2 ^ N)) // #e = k}) (hS : IsSplit 1 (k - 1) e.1) :
    chi4 hk c e = 2 := by
  have hnS : ¬ IsSplit (k - 1) 1 e.1 := fun h' ↦ by have := (hS.eq_of_isSplit h').1; omega
  simp [chi4, hS.not_isLeftComb, hS.not_isRightComb, hS.not_isBalancedSplit_of_left_one, hnS]

theorem not_isSplit_one_sub_one_of_chi4_mem_zero_one {N k : ℕ} {hk : 4 ≤ k}
    {c : {e : Finset (Fin N) // #e = k - 1} → ZMod 4}
    {e : {e : Finset (Fin (2 ^ N)) // #e = k}} (h : chi4 hk c e = 0 ∨ chi4 hk c e = 1) :
    ¬ IsSplit 1 (k - 1) e.1 := fun hS ↦ by
  rw [chi4_of_isSplit_one_sub_one hk c e hS] at h; revert h; decide

private lemma commonPrefixLength_map_not (l₁ l₂ : List Bool) :
    List.commonPrefixLength (l₁.map Bool.not) (l₂.map Bool.not) =
      List.commonPrefixLength l₁ l₂ := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a tl₁ ih =>
    cases l₂ with
    | nil => simp
    | cons b tl₂ =>
      simp only [List.map_cons, List.commonPrefixLength_cons_cons]
      cases a <;> cases b <;> simp [ih]

/-- Reversing leaf indices via `Fin.rev` complements every bit of `leafBits N x`. -/
theorem leafBits_rev (N : ℕ) (x : Fin (2 ^ N)) :
    leafBits N (Fin.rev x) = (leafBits N x).map Bool.not := by
  induction N with
  | zero => rfl
  | succ m ih =>
    have h2m : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    have hxlt : x.val < 2 * 2 ^ m := h2m ▸ x.isLt
    let xv := x.val
    have hrev : (Fin.rev x).val = 2 * 2 ^ m - (x.val + 1) :=
      (Fin.val_rev x).trans (by change 2 ^ (m + 1) - (xv + 1) = 2 * 2 ^ m - (xv + 1); rw [h2m])
    let x' : Fin (2 ^ m) := ⟨x.val % 2 ^ m, Nat.mod_lt _ (by positivity)⟩
    let rx' : Fin (2 ^ m) := ⟨(Fin.rev x).val % 2 ^ m, Nat.mod_lt _ (by positivity)⟩
    rw [leafBits_succ, leafBits_succ, List.map_cons, List.cons.injEq]
    by_cases hx : 2 ^ m ≤ x.val
    · have hrx : ¬ 2 ^ m ≤ (Fin.rev x).val := by omega
      have hEq : rx' = Fin.rev x' := by
        rw [Fin.ext_iff, Fin.val_rev]; change (Fin.rev x).val % 2 ^ m = 2 ^ m - (x.val % 2 ^ m + 1)
        rw [hrev, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_sub_mod hx,
          Nat.mod_eq_of_lt (by omega)]; omega
      exact ⟨by rw [decide_eq_false hrx, decide_eq_true hx]; rfl,
        by rw [show ⟨(Fin.rev x).val % 2 ^ m, _⟩ = Fin.rev x' from hEq, ih]⟩
    · have hrx : 2 ^ m ≤ (Fin.rev x).val := by omega
      have hEq : rx' = Fin.rev x' := by
        rw [Fin.ext_iff, Fin.val_rev]; change (Fin.rev x).val % 2 ^ m = 2 ^ m - (x.val % 2 ^ m + 1)
        rw [hrev, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]; omega
      exact ⟨by rw [decide_eq_true hrx, decide_eq_false hx]; rfl,
        by rw [show ⟨(Fin.rev x).val % 2 ^ m, _⟩ = Fin.rev x' from hEq, ih]⟩

theorem gca_rev_val {N : ℕ} (x y : Fin (2 ^ N)) :
    (gca (Fin.rev x) (Fin.rev y)).1 = (gca x y).1.map Bool.not := by
  rw [gca_val, gca_val, leafBits_rev, leafBits_rev, commonPrefixLength_map_not, ← List.map_take]

@[simp] theorem delta_rev {N : ℕ} (x y : Fin (2 ^ N)) :
    delta (Fin.rev x) (Fin.rev y) = delta x y := by
  rw [delta_eq_length_gca_add_one, delta_eq_length_gca_add_one, gca_rev_val, List.length_map]

private lemma orderEmbOfFin_map_revPerm {N : ℕ} (X : Finset (Fin (2 ^ N)))
    (i : Fin #(X.map Fin.revPerm.toEmbedding)) :
    (X.map Fin.revPerm.toEmbedding).orderEmbOfFin rfl i =
      Fin.rev (X.orderEmbOfFin rfl (Fin.rev
        ⟨i.1, by have := i.2; have := X.card_map Fin.revPerm.toEmbedding; omega⟩)) := by
  let g : Fin #(X.map Fin.revPerm.toEmbedding) → Fin (2 ^ N) := fun j ↦
    Fin.rev (X.orderEmbOfFin rfl (Fin.rev
      ⟨j.1, by have := j.2; have := X.card_map Fin.revPerm.toEmbedding; omega⟩))
  have hg : StrictMono g := fun a b hab ↦ Fin.rev_lt_rev.mpr
    ((X.orderEmbOfFin rfl).strictMono (Fin.rev_lt_rev.mpr (Fin.lt_def.mpr (Fin.lt_def.mp hab))))
  have hmem : ∀ j, g j ∈ X.map Fin.revPerm.toEmbedding := fun j ↦ by
    simp [g, Finset.orderEmbOfFin_mem]
  exact (congrArg (fun h ↦ h i) (Finset.orderEmbOfFin_unique rfl hmem hg)).symm

private lemma delta_step_map_revPerm {N : ℕ} (X : Finset (Fin (2 ^ N))) {i : ℕ}
    (hi : i + 1 < #(X.map Fin.revPerm.toEmbedding)) :
    delta ((X.map Fin.revPerm.toEmbedding).orderEmbOfFin rfl ⟨i, by omega⟩)
        ((X.map Fin.revPerm.toEmbedding).orderEmbOfFin rfl ⟨i + 1, hi⟩) =
      delta (X.orderEmbOfFin rfl
          ⟨#X - 2 - i, by have := X.card_map Fin.revPerm.toEmbedding; omega⟩)
        (X.orderEmbOfFin rfl
          ⟨#X - 2 - i + 1, by have := X.card_map Fin.revPerm.toEmbedding; omega⟩) := by
  have hcard := X.card_map Fin.revPerm.toEmbedding
  rw [orderEmbOfFin_map_revPerm, orderEmbOfFin_map_revPerm, delta_rev, delta_comm]
  congr 1 <;> exact congrArg _ (Fin.ext (by rw [Fin.val_rev]; dsimp; omega))

/-- The reversing map `Fin.revPerm` preserves projections: $\pi(\theta(X)) = \pi(X)$. -/
@[simp] theorem projFinSet_map_revPerm {N : ℕ} (X : Finset (Fin (2 ^ N))) :
    projFinSet (X.map Fin.revPerm.toEmbedding) = projFinSet X := by
  have hcard : #(X.map Fin.revPerm.toEmbedding) = #X := Finset.card_map _
  ext d; simp only [projFinSet, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩; have := i.2
    exact ⟨⟨#X - 2 - i.1, by omega⟩,
      (deltaFin_eq_deltaFin_iff _ _).mpr (delta_step_map_revPerm X (by omega)).symm⟩
  · rintro ⟨j, rfl⟩; have := j.2
    refine ⟨⟨#X - 2 - j.1, by omega⟩, (deltaFin_eq_deltaFin_iff _ _).mpr ?_⟩
    have hstep := delta_step_map_revPerm X (i := #X - 2 - j.1) (by omega)
    dsimp; rw [hstep]; congr 1 <;> exact congrArg _ (Fin.ext (by dsimp; omega))

private lemma map_revPerm_map_revPerm {N : ℕ} (X : Finset (Fin (2 ^ N))) :
    (X.map Fin.revPerm.toEmbedding).map Fin.revPerm.toEmbedding = X := by ext z; simp

@[simp] theorem isLeftComb_map_revPerm_iff {N : ℕ} {X : Finset (Fin (2 ^ N))} :
    IsLeftComb (X.map Fin.revPerm.toEmbedding) ↔ IsRightComb X := by
  have hcard : #(X.map Fin.revPerm.toEmbedding) = #X := Finset.card_map _
  rw [isLeftComb_iff, isRightComb_iff]; constructor
  · rintro ⟨h3, h⟩; refine ⟨hcard ▸ h3, fun j hj ↦ ?_⟩
    have hstep := h (#X - 3 - j) (by omega)
    rw [delta_step_map_revPerm X (by omega), delta_step_map_revPerm X (by omega)] at hstep
    convert hstep using 2 <;> exact congrArg _ (Fin.ext (by dsimp; omega))
  · rintro ⟨h3, h⟩; refine ⟨hcard.symm ▸ h3, fun i hi ↦ ?_⟩
    rw [delta_step_map_revPerm X (by omega), delta_step_map_revPerm X (by omega)]
    have hstep := h (#X - 3 - i) (by omega)
    convert hstep using 2 <;> exact congrArg _ (Fin.ext (by dsimp; omega))

@[simp] theorem isRightComb_map_revPerm_iff {N : ℕ} {X : Finset (Fin (2 ^ N))} :
    IsRightComb (X.map Fin.revPerm.toEmbedding) ↔ IsLeftComb X := by
  rw [← isLeftComb_map_revPerm_iff, map_revPerm_map_revPerm]

private lemma leftPart_map_revPerm {N : ℕ} (X : Finset (Fin (2 ^ N))) :
    leftPart (X.map Fin.revPerm.toEmbedding) = (rightPart X).map Fin.revPerm.toEmbedding := by
  by_cases hne : X.Nonempty
  · have hne' : (X.map Fin.revPerm.toEmbedding).Nonempty := hne.map
    have hmemMax : Fin.rev (X.max' hne) ∈ X.map Fin.revPerm.toEmbedding := by
      simpa using Finset.mem_map_of_mem Fin.revPerm.toEmbedding (X.max'_mem hne)
    have hmemMin : Fin.rev (X.min' hne) ∈ X.map Fin.revPerm.toEmbedding := by
      simpa using Finset.mem_map_of_mem Fin.revPerm.toEmbedding (X.min'_mem hne)
    have hmin' : (X.map Fin.revPerm.toEmbedding).min' hne' = Fin.rev (X.max' hne) := by
      refine le_antisymm (Finset.min'_le _ _ hmemMax) (Finset.le_min' _ _ _ fun y hy ↦ ?_)
      rcases Finset.mem_map.mp hy with ⟨z, hz, rfl⟩; exact Fin.rev_le_rev.mpr (X.le_max' z hz)
    have hmax' : (X.map Fin.revPerm.toEmbedding).max' hne' = Fin.rev (X.min' hne) := by
      refine le_antisymm (Finset.max'_le _ _ _ fun y hy ↦ ?_) (Finset.le_max' _ _ hmemMin)
      rcases Finset.mem_map.mp hy with ⟨z, hz, rfl⟩; exact Fin.rev_le_rev.mpr (X.min'_le z hz)
    have hgca : (setGca (X.map Fin.revPerm.toEmbedding)).1 = (setGca X).1.map Bool.not := by
      rw [setGca_of_nonempty hne', setGca_of_nonempty hne, hmin', hmax', gca_comm, gca_rev_val]
    have hnotInj : Function.Injective Bool.not :=
      fun a b h ↦ by cases a <;> cases b <;> cases h <;> rfl
    ext y; simp only [mem_leftPart_iff, Finset.mem_map, mem_rightPart_iff, isLeftDesc_iff,
      isRightDesc_iff, leafVertex_val, hgca]
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, w, hw⟩
      refine ⟨z, ⟨hz, w.map Bool.not, List.map_injective_iff.mpr hnotInj ?_⟩, rfl⟩
      rw [show (Fin.revPerm.toEmbedding z) = Fin.rev z from rfl, leafBits_rev] at hw
      rw [← hw]; simp [List.map_append, Function.comp_def]
    · rintro ⟨z, ⟨hz, w, hw⟩, rfl⟩; refine ⟨⟨z, hz, rfl⟩, w.map Bool.not, ?_⟩
      change (setGca X).1.map Bool.not ++ [false] ++ w.map Bool.not = leafBits N (Fin.rev z)
      rw [leafBits_rev, ← hw]; simp [List.map_append]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp [leftPart, rightPart]

private lemma rightPart_map_revPerm {N : ℕ} (X : Finset (Fin (2 ^ N))) :
    rightPart (X.map Fin.revPerm.toEmbedding) = (leftPart X).map Fin.revPerm.toEmbedding := by
  have h := congrArg (Finset.map Fin.revPerm.toEmbedding)
    (leftPart_map_revPerm (X.map Fin.revPerm.toEmbedding))
  rwa [map_revPerm_map_revPerm, map_revPerm_map_revPerm, eq_comm] at h

@[simp] theorem isSplit_map_revPerm_iff {N ℓ r : ℕ} {X : Finset (Fin (2 ^ N))} :
    IsSplit ℓ r (X.map Fin.revPerm.toEmbedding) ↔ IsSplit r ℓ X := by
  rw [isSplit_iff, isSplit_iff, Finset.card_map, isLeftComb_map_revPerm_iff,
    isRightComb_map_revPerm_iff, leftPart_map_revPerm, rightPart_map_revPerm,
    Finset.card_map, Finset.card_map]; tauto

@[simp] theorem isBalancedSplit_map_revPerm_iff {N : ℕ} {X : Finset (Fin (2 ^ N))} :
    IsBalancedSplit (X.map Fin.revPerm.toEmbedding) ↔ IsBalancedSplit X := by
  rw [isBalancedSplit_iff, isBalancedSplit_iff, Finset.card_map, isLeftComb_map_revPerm_iff,
    isRightComb_map_revPerm_iff, leftPart_map_revPerm, rightPart_map_revPerm,
    Finset.card_map, Finset.card_map]; tauto

private lemma apply_projFinSet_map_revPerm {N m : ℕ} {α : Type*}
    (c : {s : Finset (Fin N) // #s = m} → α) {X : Finset (Fin (2 ^ N))}
    (h₁ : #(projFinSet (X.map Fin.revPerm.toEmbedding)) = m) (h₂ : #(projFinSet X) = m) :
    c ⟨projFinSet (X.map Fin.revPerm.toEmbedding), h₁⟩ = c ⟨projFinSet X, h₂⟩ :=
  congrArg c (Subtype.ext (projFinSet_map_revPerm X))

theorem chi3_map_revPerm {N : ℕ} (c : {e : Finset (Fin N) // #e = 2} → Fin 2)
    (e : {e : Finset (Fin (2 ^ N)) // #e = 3}) :
    chi3 c ⟨e.1.map Fin.revPerm.toEmbedding, (Finset.card_map _).trans e.2⟩ = 3 - chi3 c e := by
  rcases isLeftComb_or_isRightComb_of_card_three e.2 with hL | hR
  · rw [chi3_of_isRightComb _ _ (isRightComb_map_revPerm_iff.mpr hL), chi3_of_isLeftComb _ _ hL,
      apply_projFinSet_map_revPerm c _ _]
  · rw [chi3_of_isLeftComb _ _ (isLeftComb_map_revPerm_iff.mpr hR), chi3_of_isRightComb _ _ hR,
      sub_sub_cancel, apply_projFinSet_map_revPerm c _ _]

theorem chi4_map_revPerm_of_eq_two {N k : ℕ} (hk : 4 ≤ k)
    (c : {e : Finset (Fin N) // #e = k - 1} → ZMod 4)
    (e : {e : Finset (Fin (2 ^ N)) // #e = k}) (he : chi4 hk c e = 2) :
    chi4 hk c ⟨e.1.map Fin.revPerm.toEmbedding, (Finset.card_map _).trans e.2⟩ = 1 := by
  rcases shape_classification_of_card_eq hk e.2 with hL | hR | hB | hS1 | hS2
  · rw [chi4_of_isLeftComb hk c e hL] at he
    rw [chi4_of_isRightComb hk c _ (isRightComb_map_revPerm_iff.mpr hL),
      apply_projFinSet_map_revPerm c _ ((card_projFinSet_of_comb (Or.inl hL)).trans (by rw [e.2])),
      ← sub_sub_cancel 3 (c _), he]; decide
  · rw [chi4_of_isRightComb hk c e hR] at he
    rw [chi4_of_isLeftComb hk c _ (isLeftComb_map_revPerm_iff.mpr hR),
      apply_projFinSet_map_revPerm c _ ((card_projFinSet_of_comb (Or.inr hR)).trans (by rw [e.2])),
      he]; decide
  · rw [chi4_of_isBalancedSplit hk c e hB] at he; exact absurd he (by decide)
  · rw [chi4_of_isSplit_sub_one_one hk c e hS1] at he; exact absurd he (by decide)
  · exact chi4_of_isSplit_sub_one_one hk c _ (isSplit_map_revPerm_iff.mpr hS2)

theorem chi4_map_revPerm_of_eq_three {N k : ℕ} (hk : 4 ≤ k)
    (c : {e : Finset (Fin N) // #e = k - 1} → ZMod 4)
    (e : {e : Finset (Fin (2 ^ N)) // #e = k}) (he : chi4 hk c e = 3) :
    chi4 hk c ⟨e.1.map Fin.revPerm.toEmbedding, (Finset.card_map _).trans e.2⟩ = 0 := by
  rcases shape_classification_of_card_eq hk e.2 with hL | hR | hB | hS1 | hS2
  · rw [chi4_of_isLeftComb hk c e hL] at he
    rw [chi4_of_isRightComb hk c _ (isRightComb_map_revPerm_iff.mpr hL),
      apply_projFinSet_map_revPerm c _ ((card_projFinSet_of_comb (Or.inl hL)).trans (by rw [e.2])),
      ← sub_sub_cancel 3 (c _), he]; decide
  · rw [chi4_of_isRightComb hk c e hR] at he
    rw [chi4_of_isLeftComb hk c _ (isLeftComb_map_revPerm_iff.mpr hR),
      apply_projFinSet_map_revPerm c _ ((card_projFinSet_of_comb (Or.inr hR)).trans (by rw [e.2])),
      he]; decide
  · rw [chi4_of_isBalancedSplit hk c e hB] at he; exact absurd he (by decide)
  · rw [chi4_of_isSplit_sub_one_one hk c e hS1] at he; exact absurd he (by decide)
  · rw [chi4_of_isSplit_one_sub_one hk c e hS2] at he; exact absurd he (by decide)

private def finRevOrderEmb (N : ℕ) : (Fin (2 ^ N))ᵒᵈ ↪o Fin (2 ^ N) where
  toFun u := Fin.rev (OrderDual.ofDual u)
  inj' _ _ h := OrderDual.ofDual.injective (Fin.rev_injective h)
  map_rel_iff' := Fin.rev_le_rev

private def revLeafOrderEmb {N k : ℕ} (F : OrderedHypergraph.{u} k)
    (f : F.V ↪o Fin (2 ^ N)) : F.rev.V ↪o Fin (2 ^ N) := f.dual.trans (finRevOrderEmb N)

private lemma map_revLeafOrderEmb {N k : ℕ} (F : OrderedHypergraph.{u} k)
    (f : F.V ↪o Fin (2 ^ N)) (e : Finset F.rev.V) :
    e.map (revLeafOrderEmb F f).toEmbedding =
      ((e.map F.revEquiv.toEmbedding).map f.toEmbedding).map Fin.revPerm.toEmbedding := by
  rw [Finset.map_map, Finset.map_map]; rfl

theorem ContainsMonoOrdCopy.rev_of_chi3 {N : ℕ} {F : OrderedHypergraph.{u} 3}
    {c : {e : Finset (Fin N) // #e = 2} → Fin 2} {α : ZMod 4}
    (h : ContainsMonoOrdCopy F (chi3 c) α) : ContainsMonoOrdCopy F.rev (chi3 c) (3 - α) := by
  rcases containsMonoOrdCopy_iff.mp h with ⟨f, hf⟩; rw [isMonoOrdCopy_iff] at hf
  refine containsMonoOrdCopy_iff.mpr ⟨revLeafOrderEmb F f, isMonoOrdCopy_iff.mpr fun e he ↦ ?_⟩
  have heF := (OrderedHypergraph.mem_rev_edges_iff F e).mp he
  exact (congrArg (chi3 c) (Subtype.ext (map_revLeafOrderEmb F f e))).trans
    ((chi3_map_revPerm c _).trans (by rw [hf _ heF]))

theorem ContainsMonoOrdCopy.rev_of_chi3_eq_two {N : ℕ} {F : OrderedHypergraph.{u} 3}
    {c : {e : Finset (Fin N) // #e = 2} → Fin 2}
    (h : ContainsMonoOrdCopy F (chi3 c) 2) : ContainsMonoOrdCopy F.rev (chi3 c) 1 := by
  have h' := h.rev_of_chi3; rwa [show (3 - 2 : ZMod 4) = 1 by decide] at h'

theorem ContainsMonoOrdCopy.rev_of_chi3_eq_three {N : ℕ} {F : OrderedHypergraph.{u} 3}
    {c : {e : Finset (Fin N) // #e = 2} → Fin 2}
    (h : ContainsMonoOrdCopy F (chi3 c) 3) : ContainsMonoOrdCopy F.rev (chi3 c) 0 := by
  have h' := h.rev_of_chi3; rwa [show (3 - 3 : ZMod 4) = 0 by decide] at h'

theorem ContainsMonoOrdCopy.rev_of_chi4_eq_two {N k : ℕ} (hk : 4 ≤ k)
    {F : OrderedHypergraph.{u} k} {c : {e : Finset (Fin N) // #e = k - 1} → ZMod 4}
    (h : ContainsMonoOrdCopy F (chi4 hk c) 2) : ContainsMonoOrdCopy F.rev (chi4 hk c) 1 := by
  rcases containsMonoOrdCopy_iff.mp h with ⟨f, hf⟩; rw [isMonoOrdCopy_iff] at hf
  refine containsMonoOrdCopy_iff.mpr ⟨revLeafOrderEmb F f, isMonoOrdCopy_iff.mpr fun e he ↦ ?_⟩
  exact (congrArg (chi4 hk c) (Subtype.ext (map_revLeafOrderEmb F f e))).trans
    (chi4_map_revPerm_of_eq_two hk c _ (hf _ ((OrderedHypergraph.mem_rev_edges_iff F e).mp he)))

theorem ContainsMonoOrdCopy.rev_of_chi4_eq_three {N k : ℕ} (hk : 4 ≤ k)
    {F : OrderedHypergraph.{u} k} {c : {e : Finset (Fin N) // #e = k - 1} → ZMod 4}
    (h : ContainsMonoOrdCopy F (chi4 hk c) 3) : ContainsMonoOrdCopy F.rev (chi4 hk c) 0 := by
  rcases containsMonoOrdCopy_iff.mp h with ⟨f, hf⟩; rw [isMonoOrdCopy_iff] at hf
  refine containsMonoOrdCopy_iff.mpr ⟨revLeafOrderEmb F f, isMonoOrdCopy_iff.mpr fun e he ↦ ?_⟩
  exact (congrArg (chi4 hk c) (Subtype.ext (map_revLeafOrderEmb F f e))).trans
    (chi4_map_revPerm_of_eq_three hk c _ (hf _ ((OrderedHypergraph.mem_rev_edges_iff F e).mp he)))

end Papers.arxiv_2603_06799
