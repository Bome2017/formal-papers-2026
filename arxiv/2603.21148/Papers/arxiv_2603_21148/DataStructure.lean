module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Krauthgamer, Nir Petruschka, "Fast
   Nearest Neighbor Search for $\ell_p$ Metrics", arXiv:2603.21148 (v1),
   https://arxiv.org/abs/2603.21148. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_21148.Defs
public import Mathlib.Basic.Real.Sign
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Log
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Order.PiLex
public import Mathlib.Probability.Distributions.Uniform

/-!
# Concrete Real-RAM ANN Data Structure and Probability API

This module formalizes the concrete real-RAM Approximate Near Neighbor (ANN) data structure and
measure-theoretic probability primitives used throughout `arXiv:2603.21148v1` under standard Lean
axioms:
1. A balanced binary search tree `KeyTree K V` constructed from sorted lists or finite sets, with
   exact size, logarithmic height bound $\lfloor \log_2 n \rfloor + 1$, and complete lookup
   correctness.
2. The concrete inductive ANN data structure `ConcreteANN d` covering shifted grid tables,
   Johnson--Lindenstrauss projected grid tables, independent repetition amplification, Mazur
   sparse-cover chains, and Hölder wrappers, together with its evaluation semantics `eval` /
   `evalLp` and structural `space`, `queryTime`, and `preprocTime` functions.
3. Measure-theoretic randomized ANN specifications `IsMeasurableRandomizedANNWithProb` and
   `IsMeasurableRandomizedANN`, finite-uniform equivalence with `uniformProb`, product-space
   amplification and chain-rule lower bounds, and the concrete `buildRepeatAmplify` amplification
   construction.

## Main declarations

* `Papers.arxiv_2603_21148.KeyTree`: balanced binary search tree over ordered keys.
* `Papers.arxiv_2603_21148.KeyTree.ofSortedList`, `Papers.arxiv_2603_21148.KeyTree.ofFinset`:
  balanced tree constructors with exact size, height, and lookup theorems.
* `Papers.arxiv_2603_21148.ConcreteANN`: concrete real-RAM ANN data structure.
* `Papers.arxiv_2603_21148.ConcreteANN.eval`, `Papers.arxiv_2603_21148.ConcreteANN.evalLp`:
  deterministic query evaluation on $\mathbb{R}^d$ and $\ell_p^d$.
* `Papers.arxiv_2603_21148.ConcreteANN.space`,
  `Papers.arxiv_2603_21148.ConcreteANN.queryTime`,
  `Papers.arxiv_2603_21148.ConcreteANN.preprocTime`: structural resource measures.
* `Papers.arxiv_2603_21148.IsMeasurableRandomizedANNWithProb`,
  `Papers.arxiv_2603_21148.IsMeasurableRandomizedANN`: measure-theoretic randomized ANN
  specifications.
* `Papers.arxiv_2603_21148.measureReal_uniformOfFintype_eq_uniformProb`,
  `Papers.arxiv_2603_21148.measureReal_pi_exists`,
  `Papers.arxiv_2603_21148.measureReal_prod_chain`: probability bridge and composition lemmas.
* `Papers.arxiv_2603_21148.buildRepeatAmplify`,
  `Papers.arxiv_2603_21148.isMeasurableRandomizedANNWithProb_repeatAmplify`: concrete $m$-fold
  repetition amplification and resource bounds.

## Source correspondence

* Query model and randomized $(c, r)$-ANN (`intro.tex:15-31`): `ConcreteANN`,
  `IsMeasurableRandomizedANNWithProb`, `IsMeasurableRandomizedANN`
* Probability amplification (`ANN.tex:105-106`, `ANN.tex:167-168`): `buildRepeatAmplify`,
  `isMeasurableRandomizedANNWithProb_repeatAmplify`
-/

public section

namespace Papers.arxiv_2603_21148

open scoped ENNReal NNReal BigOperators
open MeasureTheory

/-! ### 1. Balanced Binary Search Tree `KeyTree` -/

/-- A binary search tree storing key-value pairs `(key : K, val : V)`. -/
inductive KeyTree (K V : Type) where
  | leaf
  | node (key : K) (val : V) (left right : KeyTree K V)

/-- Number of key-value entries stored in a `KeyTree`. -/
def KeyTree.size {K V : Type} : KeyTree K V → ℕ
  | .leaf => 0
  | .node _ _ l r => 1 + l.size + r.size

@[simp]
theorem KeyTree.size_leaf {K V : Type} : (KeyTree.leaf : KeyTree K V).size = 0 := by
  rfl

@[simp]
theorem KeyTree.size_node {K V : Type} (k : K) (v : V) (l r : KeyTree K V) :
    (KeyTree.node k v l r).size = 1 + l.size + r.size := by
  rfl

/-- Height (longest root-to-leaf path length) of a `KeyTree`. -/
def KeyTree.height {K V : Type} : KeyTree K V → ℕ
  | .leaf => 0
  | .node _ _ l r => 1 + max l.height r.height

@[simp]
theorem KeyTree.height_leaf {K V : Type} : (KeyTree.leaf : KeyTree K V).height = 0 := by
  rfl

@[simp]
theorem KeyTree.height_node {K V : Type} (k : K) (v : V) (l r : KeyTree K V) :
    (KeyTree.node k v l r).height = 1 + max l.height r.height := by
  rfl

/-- Standard binary search tree lookup by key `k`. -/
def KeyTree.lookup {K V : Type} [LinearOrder K] (k : K) : KeyTree K V → Option V
  | .leaf => none
  | .node key val l r =>
      if k < key then l.lookup k
      else if key < k then r.lookup k
      else some val

@[simp]
theorem KeyTree.lookup_leaf {K V : Type} [LinearOrder K] (k : K) :
    (KeyTree.leaf : KeyTree K V).lookup k = none := by
  rfl

@[simp]
theorem KeyTree.lookup_node {K V : Type} [LinearOrder K] (k key : K) (val : V)
    (l r : KeyTree K V) :
    (KeyTree.node key val l r).lookup k =
      if k < key then l.lookup k
      else if key < k then r.lookup k
      else some val := by
  rfl

/-- Construct a balanced `KeyTree` from a list of key-value pairs by splitting at the midpoint. -/
def KeyTree.ofSortedList {K V : Type} (l : List (K × V)) : KeyTree K V :=
  let mid := l.length / 2
  match h : l.drop mid with
  | [] => .leaf
  | (k, v) :: right =>
      have htake : (l.take mid).length < l.length := by
        have hlen := congrArg List.length h
        simp only [List.length_drop, List.length_cons] at hlen
        rw [List.length_take]
        omega
      have hright : right.length < l.length := by
        have hlen := congrArg List.length h
        simp only [List.length_drop, List.length_cons] at hlen
        omega
      .node k v (KeyTree.ofSortedList (l.take mid)) (KeyTree.ofSortedList right)
termination_by l.length

@[simp]
theorem KeyTree.ofSortedList_nil {K V : Type} :
    KeyTree.ofSortedList ([] : List (K × V)) = .leaf := by
  rw [KeyTree.ofSortedList]
  dsimp only
  split
  · rfl
  · rename_i h
    simp at h

/-- The number of entries in `KeyTree.ofSortedList l` equals `l.length`. -/
theorem KeyTree.size_ofSortedList {K V : Type} (l : List (K × V)) :
    (KeyTree.ofSortedList l).size = l.length := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | ind n ih =>
    rw [KeyTree.ofSortedList]
    dsimp only
    split
    · rename_i hdrop
      have hlen := congrArg List.length hdrop
      simp only [List.length_drop, List.length_nil] at hlen
      rw [KeyTree.size_leaf]
      omega
    · rename_i k v right hdrop
      have hlen := congrArg List.length hdrop
      simp only [List.length_drop, List.length_cons] at hlen
      have hlt1 : (l.take (l.length / 2)).length < n := by
        rw [List.length_take]
        omega
      have hlt2 : right.length < n := by omega
      rw [KeyTree.size_node, ih _ hlt1 _ rfl, ih _ hlt2 _ rfl, List.length_take]
      omega

/-- The height of `KeyTree.ofSortedList l` is at most $\lfloor \log_2 |l| \rfloor + 1$. -/
theorem KeyTree.height_ofSortedList_le {K V : Type} (l : List (K × V)) :
    (KeyTree.ofSortedList l).height ≤ Nat.log 2 l.length + 1 := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | ind n ih =>
    rw [KeyTree.ofSortedList]
    dsimp only
    split
    · simp
    · rename_i k v right hdrop
      have hlen := congrArg List.length hdrop
      simp only [List.length_drop, List.length_cons] at hlen
      have hpos : 0 < l.length := by omega
      by_cases h1 : l.length = 1
      · have htake : l.take (l.length / 2) = [] := by
          simp [h1]
        have hright : right = [] := by
          have : right.length = 0 := by omega
          exact List.eq_nil_of_length_eq_zero this
        rw [htake, hright, KeyTree.ofSortedList_nil]
        simp
      · have hge2 : 2 ≤ l.length := by omega
        have hlog : Nat.log 2 (l.length / 2) + 1 = Nat.log 2 l.length := by
          symm
          rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩)]
          have hdiv_ne : l.length / 2 ≠ 0 := by omega
          have hdiv1 := Nat.pow_log_le_self 2 hdiv_ne
          have hdiv2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (l.length / 2)
          constructor
          · calc
              2 ^ (Nat.log 2 (l.length / 2) + 1) = 2 ^ Nat.log 2 (l.length / 2) * 2 := by
                rw [pow_succ]
              _ ≤ (l.length / 2) * 2 := Nat.mul_le_mul_right 2 hdiv1
              _ ≤ l.length := Nat.div_mul_le_self l.length 2
          · calc
              l.length < (l.length / 2 + 1) * 2 := by omega
              _ ≤ 2 ^ (Nat.log 2 (l.length / 2) + 1) * 2 :=
                Nat.mul_le_mul_right 2 hdiv2
              _ = 2 ^ (Nat.log 2 (l.length / 2) + 1 + 1) := by ring
        have hlt1 : (l.take (l.length / 2)).length < n := by
          rw [List.length_take]
          omega
        have hlt2 : right.length < n := by omega
        have hl : (KeyTree.ofSortedList (l.take (l.length / 2))).height ≤ Nat.log 2 l.length := by
          have hih := ih _ hlt1 _ rfl
          rw [List.length_take, Nat.min_eq_left (Nat.div_le_self _ _)] at hih
          omega
        have hr : (KeyTree.ofSortedList right).height ≤ Nat.log 2 l.length := by
          have hih := ih _ hlt2 _ rfl
          have hmono : Nat.log 2 right.length ≤ Nat.log 2 (l.length / 2) :=
            Nat.log_mono_right (by omega)
          omega
        rw [KeyTree.height_node, ← hn]
        omega

/-- If `l` is strictly key-sorted and `(k, v) ∈ l`, then looking up `k` in
`KeyTree.ofSortedList l` returns `some v`. -/
theorem KeyTree.lookup_ofSortedList {K V : Type} [LinearOrder K] {l : List (K × V)}
    (hsorted : l.Pairwise (fun a b ↦ a.1 < b.1)) (k : K) (v : V) (hmem : (k, v) ∈ l) :
    (KeyTree.ofSortedList l).lookup k = some v := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | ind n ih =>
    rw [KeyTree.ofSortedList]
    dsimp only
    split
    · rename_i hdrop
      have hlen := congrArg List.length hdrop
      simp only [List.length_drop, List.length_nil] at hlen
      have hnil : l = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      simp at hmem
    · rename_i k₀ v₀ right hdrop
      have hlen := congrArg List.length hdrop
      simp only [List.length_drop, List.length_cons] at hlen
      have hsplit : l = l.take (l.length / 2) ++ (k₀, v₀) :: right := by
        rw [← hdrop, List.take_append_drop]
      have hpw : (l.take (l.length / 2) ++ (k₀, v₀) :: right).Pairwise (fun a b ↦ a.1 < b.1) := by
        rwa [← hsplit]
      rw [List.pairwise_append] at hpw
      obtain ⟨hpwL, hpwR, hLR⟩ := hpw
      rw [List.pairwise_cons] at hpwR
      obtain ⟨hk₀R, hpwRight⟩ := hpwR
      have hlt1 : (l.take (l.length / 2)).length < n := by
        rw [List.length_take]
        omega
      have hlt2 : right.length < n := by omega
      rw [hsplit, List.mem_append, List.mem_cons] at hmem
      rw [KeyTree.lookup_node]
      rcases hmem with hmemL | hmemEq | hmemR
      · have hlt : k < k₀ := hLR (k, v) hmemL (k₀, v₀) (List.mem_cons_self ..)
        simp only [hlt, ↓reduceIte]
        exact ih _ hlt1 hpwL hmemL rfl
      · cases hmemEq
        simp
      · have hgt : k₀ < k := hk₀R (k, v) hmemR
        simp only [not_lt_of_gt hgt, hgt, ↓reduceIte]
        exact ih _ hlt2 hpwRight hmemR rfl

/-- Any successful lookup in `KeyTree.ofSortedList l` returns a pair present in `l`. -/
theorem KeyTree.lookup_mem_ofSortedList {K V : Type} [LinearOrder K] {l : List (K × V)}
    (k : K) (v : V) (h : (KeyTree.ofSortedList l).lookup k = some v) :
    (k, v) ∈ l := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | ind n ih =>
    rw [KeyTree.ofSortedList] at h
    dsimp only at h
    split at h
    · simp at h
    · rename_i k₀ v₀ right hdrop
      have hlen := congrArg List.length hdrop
      simp only [List.length_drop, List.length_cons] at hlen
      have hsplit : l = l.take (l.length / 2) ++ (k₀, v₀) :: right := by
        rw [← hdrop, List.take_append_drop]
      have hlt1 : (l.take (l.length / 2)).length < n := by
        rw [List.length_take]
        omega
      have hlt2 : right.length < n := by omega
      rw [KeyTree.lookup_node] at h
      split_ifs at h with hlt hgt
      · have hmemL := ih _ hlt1 h rfl
        rw [hsplit]
        exact List.mem_append_left _ hmemL
      · have hmemR := ih _ hlt2 h rfl
        rw [hsplit]
        exact List.mem_append_right _ (List.mem_cons_of_mem _ hmemR)
      · have hk : k = k₀ := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
        have hv : v₀ = v := Option.some.inj h
        subst hk
        subst hv
        rw [hsplit]
        exact List.mem_append_right _ (List.mem_cons_self ..)

/-- If no entry in `l` has key `k`, then looking up `k` in `KeyTree.ofSortedList l` returns
`none`. -/
theorem KeyTree.lookup_none_of_not_mem {K V : Type} [LinearOrder K] {l : List (K × V)}
    (k : K) (hnot : ∀ v, (k, v) ∉ l) :
    (KeyTree.ofSortedList l).lookup k = none := by
  cases h : (KeyTree.ofSortedList l).lookup k with
  | none => rfl
  | some v => exact absurd (KeyTree.lookup_mem_ofSortedList k v h) (hnot v)

/-- Build a balanced `KeyTree` storing `(k, f k)` for all `k` in a finite set `s`. -/
noncomputable def KeyTree.ofFinset {K V : Type} [LinearOrder K]
    (s : Finset K) (f : K → V) : KeyTree K V :=
  KeyTree.ofSortedList ((s.sort (· ≤ ·)).map fun k ↦ (k, f k))

theorem KeyTree.ofFinset_def {K V : Type} [LinearOrder K] (s : Finset K) (f : K → V) :
    KeyTree.ofFinset s f = KeyTree.ofSortedList ((s.sort (· ≤ ·)).map fun k ↦ (k, f k)) := by
  rfl

private theorem pairwise_lt_sort {K : Type} [LinearOrder K] (s : Finset K) :
    (s.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hle : (s.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort s (· ≤ ·)
  have hnd : (s.sort (· ≤ ·)).Nodup := Finset.sort_nodup s (· ≤ ·)
  exact (List.Pairwise.and hle hnd).imp fun {a b} h ↦ lt_of_le_of_ne h.1 h.2

/-- The number of entries in `KeyTree.ofFinset s f` equals `s.card`. -/
@[simp]
theorem KeyTree.size_ofFinset {K V : Type} [LinearOrder K] (s : Finset K) (f : K → V) :
    (KeyTree.ofFinset s f).size = s.card := by
  rw [KeyTree.ofFinset_def, KeyTree.size_ofSortedList, List.length_map, Finset.length_sort]

/-- The height of `KeyTree.ofFinset s f` is at most $\lfloor \log_2 |s| \rfloor + 1$. -/
theorem KeyTree.height_ofFinset_le {K V : Type} [LinearOrder K] (s : Finset K) (f : K → V) :
    (KeyTree.ofFinset s f).height ≤ Nat.log 2 s.card + 1 := by
  rw [KeyTree.ofFinset_def]
  have h := KeyTree.height_ofSortedList_le ((s.sort (· ≤ ·)).map fun k ↦ (k, f k))
  rwa [List.length_map, Finset.length_sort] at h

/-- Looking up a member `k ∈ s` in `KeyTree.ofFinset s f` returns `some (f k)`. -/
theorem KeyTree.lookup_ofFinset_of_mem {K V : Type} [LinearOrder K] {s : Finset K}
    (f : K → V) {k : K} (hk : k ∈ s) :
    (KeyTree.ofFinset s f).lookup k = some (f k) := by
  rw [KeyTree.ofFinset_def]
  have hpw : ((s.sort (· ≤ ·)).map fun a ↦ (a, f a)).Pairwise (fun a b ↦ a.1 < b.1) := by
    rw [List.pairwise_map]
    exact pairwise_lt_sort s
  have hmem : (k, f k) ∈ (s.sort (· ≤ ·)).map fun a ↦ (a, f a) :=
    List.mem_map.mpr ⟨k, (Finset.mem_sort (· ≤ ·)).mpr hk, rfl⟩
  exact KeyTree.lookup_ofSortedList hpw k (f k) hmem

/-- Looking up a non-member `k ∉ s` in `KeyTree.ofFinset s f` returns `none`. -/
theorem KeyTree.lookup_ofFinset_of_not_mem {K V : Type} [LinearOrder K] {s : Finset K}
    (f : K → V) {k : K} (hk : k ∉ s) :
    (KeyTree.ofFinset s f).lookup k = none := by
  rw [KeyTree.ofFinset_def]
  refine KeyTree.lookup_none_of_not_mem k fun v hv ↦ ?_
  obtain ⟨a, ha, heq⟩ := List.mem_map.mp hv
  have hak : a = k := congrArg Prod.fst heq
  subst hak
  exact hk ((Finset.mem_sort (· ≤ ·)).mp ha)

/-! ### 2. Coordinatewise Mazur Map Helpers and `ConcreteANN` -/

/-- Coordinatewise normalized Mazur map $M_{p,t,C_0}(x)_i =
\frac{\mathrm{sign}(x_i) |x_i|^{p/t}}{(p/t) C_0^{p/t - 1}}$ on $\mathbb{R}^d$. -/
noncomputable def rawMazurMap (p t C₀ : ℝ) {d : ℕ} (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ Real.sign (x i) * |x i| ^ (p / t) / ((p / t) * C₀ ^ (p / t - 1))

theorem rawMazurMap_def (p t C₀ : ℝ) {d : ℕ} (x : Fin d → ℝ) :
    rawMazurMap p t C₀ x =
      fun i ↦ Real.sign (x i) * |x i| ^ (p / t) / ((p / t) * C₀ ^ (p / t - 1)) := by
  rfl

@[simp]
theorem rawMazurMap_apply (p t C₀ : ℝ) {d : ℕ} (x : Fin d → ℝ) (i : Fin d) :
    rawMazurMap p t C₀ x i =
      Real.sign (x i) * |x i| ^ (p / t) / ((p / t) * C₀ ^ (p / t - 1)) := by
  rfl

/-- Coordinatewise inverse normalized Mazur map on $\mathbb{R}^d$. -/
noncomputable def rawMazurInv (p t C₀ : ℝ) {d : ℕ} (u : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦
    let v := ((p / t) * C₀ ^ (p / t - 1)) * u i
    Real.sign v * |v| ^ (t / p)

theorem rawMazurInv_def (p t C₀ : ℝ) {d : ℕ} (u : Fin d → ℝ) :
    rawMazurInv p t C₀ u =
      fun i ↦
        let v := ((p / t) * C₀ ^ (p / t - 1)) * u i
        Real.sign v * |v| ^ (t / p) := by
  rfl

@[simp]
theorem rawMazurInv_apply (p t C₀ : ℝ) {d : ℕ} (u : Fin d → ℝ) (i : Fin d) :
    rawMazurInv p t C₀ u i =
      Real.sign (((p / t) * C₀ ^ (p / t - 1)) * u i) *
        |((p / t) * C₀ ^ (p / t - 1)) * u i| ^ (t / p) := by
  rfl

/-- Concrete real-RAM data structure for Approximate Near Neighbor search in $\mathbb{R}^d$.
Every stored field is actively used in query evaluation or structural complexity accounting. -/
inductive ConcreteANN (d : ℕ) where
  | gridTable (shift : Fin d → ℕ) (shiftStep cellLen : ℝ) (defaultPt : Fin d → ℝ)
      (table : KeyTree (Lex (Fin d → ℤ)) (Fin d → ℝ))
  | jlGrid (k : ℕ) (G : Fin k → Fin d → ℝ) (step : ℝ) (defaultPt : Fin d → ℝ)
      (table : KeyTree (Lex (Fin k → ℤ)) (Fin d → ℝ))
  | repeatAmplify (p c r : ℝ) (defaultPt : Fin d → ℝ) (subs : List (ConcreteANN d))
  | mazurCoverChain (p t : ℝ) (kCov : ℕ) (defaultPt : Fin d → ℝ)
      (init : ConcreteANN d)
      (layers : List (KeyTree (Lex (Fin d → ℝ)) ℕ ×
        List ((Fin d → ℝ) × ℝ × ConcreteANN d)))
  | holderWrap (sub : ConcreteANN d)

private theorem sizeOf_lt_of_mem_list {α : Type*} [SizeOf α] {a : α} {l : List α}
    (h : a ∈ l) : sizeOf a < sizeOf l := by
  induction l with
  | nil => cases h
  | cons b t ih =>
    rcases List.mem_cons.mp h with rfl | ht
    · simp only [List.cons.sizeOf_spec]
      omega
    · have := ih ht
      simp only [List.cons.sizeOf_spec]
      omega

private theorem sizeOf_sub_lt_layer {d : ℕ} {ptrs : KeyTree (Lex (Fin d → ℝ)) ℕ}
    {cls : List ((Fin d → ℝ) × ℝ × ConcreteANN d)}
    {y : Fin d → ℝ} {C₀ : ℝ} {sub : ConcreteANN d}
    (hmem : (y, C₀, sub) ∈ cls) :
    sizeOf sub < sizeOf (ptrs, cls) := by
  have h1 := sizeOf_lt_of_mem_list hmem
  simp only [Prod.mk.sizeOf_spec] at h1 ⊢
  omega

private theorem map_attach_eq_map {α β : Type*} (l : List α) (f : α → β) :
    (l.attach.map fun x ↦ f x.1) = l.map f := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.attach_cons, List.map_cons, List.map_map]
    exact congrArg (f a :: ·) ih

private theorem foldl_attach_eq_foldl {α β : Type*} (l : List α) (f : β → α → β) (init : β) :
    l.attach.foldl (fun acc x ↦ f acc x.1) init = l.foldl f init := by
  induction l generalizing init with
  | nil => rfl
  | cons a t ih =>
    simp only [List.attach_cons, List.foldl_cons, List.foldl_map]
    exact ih (f init a)

/-- Deterministic query evaluation of a `ConcreteANN d` data structure on $q \in \mathbb{R}^d$. -/
noncomputable def ConcreteANN.eval {d : ℕ} : ConcreteANN d → (Fin d → ℝ) → (Fin d → ℝ)
  | .gridTable shift shiftStep cellLen defaultPt table, q =>
      let key : Lex (Fin d → ℤ) :=
        toLex fun i ↦ Int.floor ((q i + (shift i : ℝ) * shiftStep) / cellLen)
      (table.lookup key).getD defaultPt
  | .jlGrid k G step defaultPt table, q =>
      let key : Lex (Fin k → ℤ) :=
        toLex fun i ↦
          Int.floor (((1 / Real.sqrt (k : ℝ)) * ∑ j : Fin d, G i j * q j) / step)
      (table.lookup key).getD defaultPt
  | .repeatAmplify p c r defaultPt subs, q =>
      ((subs.attach.map fun ⟨s, hs⟩ ↦
        have _hterm : sizeOf s < sizeOf subs := sizeOf_lt_of_mem_list hs
        s.eval q).find? fun x ↦
        @decide ((∑ i : Fin d, |q i - x i| ^ p) ^ (1 / p) ≤ c * r)
          (Classical.propDecidable _)).getD defaultPt
  | .mazurCoverChain p t _ defaultPt init layers, q =>
      let x₀ := init.eval q
      layers.attach.foldl (fun x ⟨(ptrs, cls), hlayer⟩ ↦
        match ptrs.lookup (toLex x) with
        | some idx =>
            match hcls : cls[idx]? with
            | some (y, C₀, sub) =>
                have _hterm : sizeOf sub < sizeOf layers :=
                  lt_trans (sizeOf_sub_lt_layer (ptrs := ptrs) (List.mem_of_getElem? hcls))
                    (sizeOf_lt_of_mem_list hlayer)
                let q' := rawMazurMap p t C₀ fun i ↦ q i - y i
                let w := sub.eval q'
                fun i ↦ rawMazurInv p t C₀ w i + y i
            | none => defaultPt
        | none => defaultPt) x₀
  | .holderWrap sub, q => sub.eval q
termination_by T _ => sizeOf T

@[simp]
theorem ConcreteANN.eval_gridTable {d : ℕ} (shift : Fin d → ℕ) (shiftStep cellLen : ℝ)
    (defaultPt : Fin d → ℝ) (table : KeyTree (Lex (Fin d → ℤ)) (Fin d → ℝ)) (q : Fin d → ℝ) :
    (ConcreteANN.gridTable shift shiftStep cellLen defaultPt table).eval q =
      (table.lookup (toLex fun i ↦ Int.floor ((q i + (shift i : ℝ) * shiftStep) / cellLen))).getD
        defaultPt := by
  rw [ConcreteANN.eval]

@[simp]
theorem ConcreteANN.eval_jlGrid {d : ℕ} (k : ℕ) (G : Fin k → Fin d → ℝ) (step : ℝ)
    (defaultPt : Fin d → ℝ) (table : KeyTree (Lex (Fin k → ℤ)) (Fin d → ℝ)) (q : Fin d → ℝ) :
    (ConcreteANN.jlGrid k G step defaultPt table).eval q =
      (table.lookup (toLex fun i ↦
        Int.floor (((1 / Real.sqrt (k : ℝ)) * ∑ j : Fin d, G i j * q j) / step))).getD
        defaultPt := by
  rw [ConcreteANN.eval]

@[simp]
theorem ConcreteANN.eval_repeatAmplify {d : ℕ} (p c r : ℝ) (defaultPt : Fin d → ℝ)
    (subs : List (ConcreteANN d)) (q : Fin d → ℝ) :
    (ConcreteANN.repeatAmplify p c r defaultPt subs).eval q =
      ((subs.map fun s ↦ s.eval q).find? fun x ↦
        @decide ((∑ i : Fin d, |q i - x i| ^ p) ^ (1 / p) ≤ c * r)
          (Classical.propDecidable _)).getD defaultPt := by
  rw [ConcreteANN.eval]
  have hmap :
      (subs.attach.map fun s : { s // s ∈ subs } ↦ s.1.eval q) = subs.map fun s ↦ s.eval q :=
    map_attach_eq_map subs fun s ↦ s.eval q
  dsimp only
  congr 2

@[simp]
theorem ConcreteANN.eval_mazurCoverChain {d : ℕ} (p t : ℝ) (kCov : ℕ) (defaultPt : Fin d → ℝ)
    (init : ConcreteANN d)
    (layers : List (KeyTree (Lex (Fin d → ℝ)) ℕ ×
      List ((Fin d → ℝ) × ℝ × ConcreteANN d)))
    (q : Fin d → ℝ) :
    (ConcreteANN.mazurCoverChain p t kCov defaultPt init layers).eval q =
      layers.foldl (fun x layer ↦
        match layer.1.lookup (toLex x) with
        | some idx =>
            match layer.2[idx]? with
            | some (y, C₀, sub) =>
                let q' := rawMazurMap p t C₀ fun i ↦ q i - y i
                let w := sub.eval q'
                fun i ↦ rawMazurInv p t C₀ w i + y i
            | none => defaultPt
        | none => defaultPt) (init.eval q) := by
  rw [ConcreteANN.eval]
  refine Eq.trans ?_ (foldl_attach_eq_foldl layers _ (init.eval q))
  congr 1
  funext x ⟨(ptrs, cls), _⟩
  cases hlook : ptrs.lookup (toLex x) with
  | none => simp [hlook]
  | some idx =>
    simp only [hlook]
    split
    · rename_i y C₀ sub hcls
      simp [hcls]
    · rename_i hcls
      simp [hcls]

@[simp]
theorem ConcreteANN.eval_holderWrap {d : ℕ} (sub : ConcreteANN d) (q : Fin d → ℝ) :
    (ConcreteANN.holderWrap sub).eval q = sub.eval q := by
  rw [ConcreteANN.eval]

/-- Query evaluation of a `ConcreteANN d` data structure lifted to the canonical $\ell_p^d$ space
`LpSpace p d`. -/
noncomputable def ConcreteANN.evalLp {d : ℕ} (p : ℝ) (T : ConcreteANN d)
    (q : LpSpace p d) : LpSpace p d :=
  WithLp.toLp (ENNReal.ofReal p) (T.eval (WithLp.ofLp q))

theorem ConcreteANN.evalLp_def {d : ℕ} (p : ℝ) (T : ConcreteANN d) (q : LpSpace p d) :
    T.evalLp p q = WithLp.toLp (ENNReal.ofReal p) (T.eval (WithLp.ofLp q)) := by
  rfl

@[simp]
theorem ConcreteANN.ofLp_evalLp {d : ℕ} (p : ℝ) (T : ConcreteANN d) (q : LpSpace p d) :
    WithLp.ofLp (T.evalLp p q) = T.eval (WithLp.ofLp q) := by
  rfl

@[simp]
theorem ConcreteANN.evalLp_holderWrap {d : ℕ} (p : ℝ) (sub : ConcreteANN d) (q : LpSpace p d) :
    (ConcreteANN.holderWrap sub).evalLp p q = sub.evalLp p q := by
  simp [ConcreteANN.evalLp_def]

/-- Structural space complexity (in real-RAM words) of a `ConcreteANN d` data structure. -/
def ConcreteANN.space {d : ℕ} : ConcreteANN d → ℕ
  | .gridTable _ _ _ _ table => d + table.size * (2 * d) + d
  | .jlGrid k _ _ _ table => k * d + table.size * (k + d) + d
  | .repeatAmplify _ _ _ _ subs =>
      d + (subs.attach.map fun ⟨s, hs⟩ ↦
        have _hterm : sizeOf s < sizeOf subs := sizeOf_lt_of_mem_list hs
        s.space).sum
  | .mazurCoverChain _ _ _ _ init layers =>
      d + init.space +
        (layers.attach.map fun ⟨(ptrs, cls), hlayer⟩ ↦
          ptrs.size * (d + 1) +
            (cls.attach.map fun ⟨(y, C₀, s), hs⟩ ↦
              have _hterm : sizeOf s < sizeOf layers :=
                lt_trans (sizeOf_sub_lt_layer (ptrs := ptrs) hs) (sizeOf_lt_of_mem_list hlayer)
              d + 1 + s.space).sum).sum
  | .holderWrap sub => sub.space
termination_by T => sizeOf T

@[simp]
theorem ConcreteANN.space_gridTable {d : ℕ} (shift : Fin d → ℕ) (shiftStep cellLen : ℝ)
    (defaultPt : Fin d → ℝ) (table : KeyTree (Lex (Fin d → ℤ)) (Fin d → ℝ)) :
    (ConcreteANN.gridTable shift shiftStep cellLen defaultPt table).space =
      d + table.size * (2 * d) + d := by
  rw [ConcreteANN.space]

@[simp]
theorem ConcreteANN.space_jlGrid {d : ℕ} (k : ℕ) (G : Fin k → Fin d → ℝ) (step : ℝ)
    (defaultPt : Fin d → ℝ) (table : KeyTree (Lex (Fin k → ℤ)) (Fin d → ℝ)) :
    (ConcreteANN.jlGrid k G step defaultPt table).space =
      k * d + table.size * (k + d) + d := by
  rw [ConcreteANN.space]

@[simp]
theorem ConcreteANN.space_repeatAmplify {d : ℕ} (p c r : ℝ) (defaultPt : Fin d → ℝ)
    (subs : List (ConcreteANN d)) :
    (ConcreteANN.repeatAmplify p c r defaultPt subs).space =
      d + (subs.map ConcreteANN.space).sum := by
  rw [ConcreteANN.space]
  congr 2
  exact map_attach_eq_map subs ConcreteANN.space

@[simp]
theorem ConcreteANN.space_mazurCoverChain {d : ℕ} (p t : ℝ) (kCov : ℕ) (defaultPt : Fin d → ℝ)
    (init : ConcreteANN d)
    (layers : List (KeyTree (Lex (Fin d → ℝ)) ℕ ×
      List ((Fin d → ℝ) × ℝ × ConcreteANN d))) :
    (ConcreteANN.mazurCoverChain p t kCov defaultPt init layers).space =
      d + init.space +
        (layers.map fun (ptrs, cls) ↦
          ptrs.size * (d + 1) + (cls.map fun (_, _, s) ↦ d + 1 + s.space).sum).sum := by
  rw [ConcreteANN.space]
  congr 2
  rw [← map_attach_eq_map layers]
  refine List.map_congr_left fun ⟨(ptrs, cls), _⟩ _ ↦ ?_
  dsimp only
  congr 2
  exact map_attach_eq_map cls fun (_, _, s) ↦ d + 1 + s.space

@[simp]
theorem ConcreteANN.space_holderWrap {d : ℕ} (sub : ConcreteANN d) :
    (ConcreteANN.holderWrap sub).space = sub.space := by
  rw [ConcreteANN.space]

/-- Structural worst-case query time (in real-RAM operations) of a `ConcreteANN d` data
structure. -/
def ConcreteANN.queryTime {d : ℕ} : ConcreteANN d → ℕ
  | .gridTable _ _ _ _ table => d + d * (table.height + 1)
  | .jlGrid k _ _ _ table => k * d + k + k * (table.height + 1)
  | .repeatAmplify _ _ _ _ subs =>
      (subs.attach.map fun ⟨s, hs⟩ ↦
        have _hterm : sizeOf s < sizeOf subs := sizeOf_lt_of_mem_list hs
        s.queryTime + d + 1).sum
  | .mazurCoverChain _ _ _ _ init layers =>
      init.queryTime +
        (layers.attach.map fun ⟨(ptrs, cls), hlayer⟩ ↦
          d * (ptrs.height + 1) + 2 * d +
            (cls.attach.map fun ⟨(_, _, s), hs⟩ ↦
              have _hterm : sizeOf s < sizeOf layers :=
                lt_trans (sizeOf_sub_lt_layer (ptrs := ptrs) hs) (sizeOf_lt_of_mem_list hlayer)
              s.queryTime).foldl max 0).sum
  | .holderWrap sub => sub.queryTime
termination_by T => sizeOf T

@[simp]
theorem ConcreteANN.queryTime_gridTable {d : ℕ} (shift : Fin d → ℕ) (shiftStep cellLen : ℝ)
    (defaultPt : Fin d → ℝ) (table : KeyTree (Lex (Fin d → ℤ)) (Fin d → ℝ)) :
    (ConcreteANN.gridTable shift shiftStep cellLen defaultPt table).queryTime =
      d + d * (table.height + 1) := by
  rw [ConcreteANN.queryTime]

@[simp]
theorem ConcreteANN.queryTime_jlGrid {d : ℕ} (k : ℕ) (G : Fin k → Fin d → ℝ) (step : ℝ)
    (defaultPt : Fin d → ℝ) (table : KeyTree (Lex (Fin k → ℤ)) (Fin d → ℝ)) :
    (ConcreteANN.jlGrid k G step defaultPt table).queryTime =
      k * d + k + k * (table.height + 1) := by
  rw [ConcreteANN.queryTime]

@[simp]
theorem ConcreteANN.queryTime_repeatAmplify {d : ℕ} (p c r : ℝ) (defaultPt : Fin d → ℝ)
    (subs : List (ConcreteANN d)) :
    (ConcreteANN.repeatAmplify p c r defaultPt subs).queryTime =
      (subs.map fun s ↦ s.queryTime + d + 1).sum := by
  rw [ConcreteANN.queryTime]
  congr 1
  exact map_attach_eq_map subs fun s : ConcreteANN d ↦ s.queryTime + d + 1

@[simp]
theorem ConcreteANN.queryTime_mazurCoverChain {d : ℕ} (p t : ℝ) (kCov : ℕ)
    (defaultPt : Fin d → ℝ) (init : ConcreteANN d)
    (layers : List (KeyTree (Lex (Fin d → ℝ)) ℕ ×
      List ((Fin d → ℝ) × ℝ × ConcreteANN d))) :
    (ConcreteANN.mazurCoverChain p t kCov defaultPt init layers).queryTime =
      init.queryTime +
        (layers.map fun (ptrs, cls) ↦
          d * (ptrs.height + 1) + 2 * d +
            (cls.map fun (_, _, s) ↦ s.queryTime).foldl max 0).sum := by
  rw [ConcreteANN.queryTime]
  congr 2
  rw [← map_attach_eq_map layers]
  refine List.map_congr_left fun ⟨(ptrs, cls), _⟩ _ ↦ ?_
  dsimp only
  congr 2
  exact map_attach_eq_map cls fun (_, _, s) ↦ s.queryTime

@[simp]
theorem ConcreteANN.queryTime_holderWrap {d : ℕ} (sub : ConcreteANN d) :
    (ConcreteANN.holderWrap sub).queryTime = sub.queryTime := by
  rw [ConcreteANN.queryTime]

/-- Structural preprocessing time (in real-RAM operations) of a `ConcreteANN d` data
structure. -/
def ConcreteANN.preprocTime {d : ℕ} : ConcreteANN d → ℕ
  | .gridTable _ _ _ _ table => table.size * (d + d * (table.height + 1)) + d
  | .jlGrid k _ _ _ table => table.size * (k * d + k * (table.height + 1)) + k * d
  | .repeatAmplify _ _ _ _ subs =>
      (subs.attach.map fun ⟨s, hs⟩ ↦
        have _hterm : sizeOf s < sizeOf subs := sizeOf_lt_of_mem_list hs
        s.preprocTime).sum
  | .mazurCoverChain _ _ kCov _ init layers =>
      init.preprocTime +
        (layers.attach.map fun ⟨(ptrs, cls), hlayer⟩ ↦
          kCov * ptrs.size ^ 3 * (d + 1) + ptrs.size * d * (ptrs.height + 1) +
            (cls.attach.map fun ⟨(_, _, s), hs⟩ ↦
              have _hterm : sizeOf s < sizeOf layers :=
                lt_trans (sizeOf_sub_lt_layer (ptrs := ptrs) hs) (sizeOf_lt_of_mem_list hlayer)
              d + s.preprocTime).sum).sum
  | .holderWrap sub => sub.preprocTime
termination_by T => sizeOf T

@[simp]
theorem ConcreteANN.preprocTime_gridTable {d : ℕ} (shift : Fin d → ℕ) (shiftStep cellLen : ℝ)
    (defaultPt : Fin d → ℝ) (table : KeyTree (Lex (Fin d → ℤ)) (Fin d → ℝ)) :
    (ConcreteANN.gridTable shift shiftStep cellLen defaultPt table).preprocTime =
      table.size * (d + d * (table.height + 1)) + d := by
  rw [ConcreteANN.preprocTime]

@[simp]
theorem ConcreteANN.preprocTime_jlGrid {d : ℕ} (k : ℕ) (G : Fin k → Fin d → ℝ) (step : ℝ)
    (defaultPt : Fin d → ℝ) (table : KeyTree (Lex (Fin k → ℤ)) (Fin d → ℝ)) :
    (ConcreteANN.jlGrid k G step defaultPt table).preprocTime =
      table.size * (k * d + k * (table.height + 1)) + k * d := by
  rw [ConcreteANN.preprocTime]

@[simp]
theorem ConcreteANN.preprocTime_repeatAmplify {d : ℕ} (p c r : ℝ) (defaultPt : Fin d → ℝ)
    (subs : List (ConcreteANN d)) :
    (ConcreteANN.repeatAmplify p c r defaultPt subs).preprocTime =
      (subs.map ConcreteANN.preprocTime).sum := by
  rw [ConcreteANN.preprocTime]
  congr 1
  exact map_attach_eq_map subs ConcreteANN.preprocTime

@[simp]
theorem ConcreteANN.preprocTime_mazurCoverChain {d : ℕ} (p t : ℝ) (kCov : ℕ)
    (defaultPt : Fin d → ℝ) (init : ConcreteANN d)
    (layers : List (KeyTree (Lex (Fin d → ℝ)) ℕ ×
      List ((Fin d → ℝ) × ℝ × ConcreteANN d))) :
    (ConcreteANN.mazurCoverChain p t kCov defaultPt init layers).preprocTime =
      init.preprocTime +
        (layers.map fun (ptrs, cls) ↦
          kCov * ptrs.size ^ 3 * (d + 1) + ptrs.size * d * (ptrs.height + 1) +
            (cls.map fun (_, _, s) ↦ d + s.preprocTime).sum).sum := by
  rw [ConcreteANN.preprocTime]
  congr 2
  rw [← map_attach_eq_map layers]
  refine List.map_congr_left fun ⟨(ptrs, cls), _⟩ _ ↦ ?_
  dsimp only
  congr 2
  exact map_attach_eq_map cls fun (_, _, s) ↦ d + s.preprocTime

@[simp]
theorem ConcreteANN.preprocTime_holderWrap {d : ℕ} (sub : ConcreteANN d) :
    (ConcreteANN.holderWrap sub).preprocTime = sub.preprocTime := by
  rw [ConcreteANN.preprocTime]

/-! ### 3. Measure-Theoretic Randomized ANN and Probability Lemmas -/

/-- Measure-theoretic randomized $(c, r)$-ANN specification for a concrete builder
`build : Ω → ConcreteANN d` on a measurable probability space `(Ω, μ)` with success probability at
least `pSucc`:
1. $1 \le c$ and $0 < r$;
2. for every coin realization $\omega \in \Omega$ and query $q \in \ell_p^d$, the evaluated answer
   lies in $X$;
3. for every query $q$ and candidate $x$, the output fiber $\{\omega : \mathrm{eval}(q) = x\}$ is
   measurable;
4. whenever $d_{\ell_p}(q, X) \le r$, the event that the evaluated answer lies in $X$ and is within
   distance $c r$ of $q$ has probability at least `pSucc`. -/
def IsMeasurableRandomizedANNWithProb {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {p : ℝ} {d : ℕ} [Fact (1 ≤ ENNReal.ofReal p)]
    (X : Finset (LpSpace p d)) (c r pSucc : ℝ) (build : Ω → ConcreteANN d) : Prop :=
  1 ≤ c ∧ 0 < r ∧
  (∀ ω q, (build ω).evalLp p q ∈ X) ∧
  (∀ q x, MeasurableSet {ω | (build ω).evalLp p q = x}) ∧
  (∀ q : LpSpace p d, HasNearNeighborIn X q r →
    pSucc ≤ μ.real {ω | (build ω).evalLp p q ∈ X ∧ dist q ((build ω).evalLp p q) ≤ c * r})

@[simp]
theorem isMeasurableRandomizedANNWithProb_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {p : ℝ} {d : ℕ} [Fact (1 ≤ ENNReal.ofReal p)]
    (X : Finset (LpSpace p d)) (c r pSucc : ℝ) (build : Ω → ConcreteANN d) :
    IsMeasurableRandomizedANNWithProb μ X c r pSucc build ↔
      1 ≤ c ∧ 0 < r ∧
      (∀ ω q, (build ω).evalLp p q ∈ X) ∧
      (∀ q x, MeasurableSet {ω | (build ω).evalLp p q = x}) ∧
      (∀ q : LpSpace p d, HasNearNeighborIn X q r →
        pSucc ≤ μ.real {ω | (build ω).evalLp p q ∈ X ∧ dist q ((build ω).evalLp p q) ≤ c * r}) :=
  Iff.rfl

/-- Measure-theoretic randomized $(c, r)$-ANN specification with standard success probability at
least $2/3$. -/
def IsMeasurableRandomizedANN {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {p : ℝ} {d : ℕ} [Fact (1 ≤ ENNReal.ofReal p)]
    (X : Finset (LpSpace p d)) (c r : ℝ) (build : Ω → ConcreteANN d) : Prop :=
  IsMeasurableRandomizedANNWithProb μ X c r (2 / 3) build

@[simp]
theorem isMeasurableRandomizedANN_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {p : ℝ} {d : ℕ} [Fact (1 ≤ ENNReal.ofReal p)]
    (X : Finset (LpSpace p d)) (c r : ℝ) (build : Ω → ConcreteANN d) :
    IsMeasurableRandomizedANN μ X c r build ↔
      IsMeasurableRandomizedANNWithProb μ X c r (2 / 3) build :=
  Iff.rfl

/-- Weakening the approximation factor or success probability preserves
`IsMeasurableRandomizedANNWithProb`. -/
theorem IsMeasurableRandomizedANNWithProb.mono {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {p : ℝ} {d : ℕ} [Fact (1 ≤ ENNReal.ofReal p)]
    {X : Finset (LpSpace p d)} {c₁ c₂ r p₁ p₂ : ℝ} {build : Ω → ConcreteANN d}
    (h : IsMeasurableRandomizedANNWithProb μ X c₁ r p₁ build)
    (hc : c₁ ≤ c₂) (hp : p₂ ≤ p₁) :
    IsMeasurableRandomizedANNWithProb μ X c₂ r p₂ build := by
  refine ⟨h.1.trans hc, h.2.1, h.2.2.1, h.2.2.2.1, fun q hq ↦ ?_⟩
  refine hp.trans ((h.2.2.2.2 q hq).trans ?_)
  refine measureReal_mono fun ω hω ↦ ?_
  exact ⟨hω.1, hω.2.trans (mul_le_mul_of_nonneg_right hc h.2.1.le)⟩

/-- Wrapping a builder in `ConcreteANN.holderWrap` preserves
`IsMeasurableRandomizedANNWithProb`. -/
theorem IsMeasurableRandomizedANNWithProb.holderWrap {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : ℝ} {d : ℕ} [Fact (1 ≤ ENNReal.ofReal p)]
    {X : Finset (LpSpace p d)} {c r pSucc : ℝ} {build : Ω → ConcreteANN d}
    (h : IsMeasurableRandomizedANNWithProb μ X c r pSucc build) :
    IsMeasurableRandomizedANNWithProb μ X c r pSucc (fun ω ↦ ConcreteANN.holderWrap (build ω)) := by
  simpa only [isMeasurableRandomizedANNWithProb_iff, ConcreteANN.evalLp_holderWrap] using h

/-- For a measurable randomized ANN builder whose outputs always lie in `X`, any predicate of the
output defines a measurable event. -/
theorem IsMeasurableRandomizedANNWithProb.measurableSet_pred {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : ℝ} {d : ℕ} [Fact (1 ≤ ENNReal.ofReal p)]
    {X : Finset (LpSpace p d)} {c r pSucc : ℝ} {build : Ω → ConcreteANN d}
    (h : IsMeasurableRandomizedANNWithProb μ X c r pSucc build)
    (q : LpSpace p d) (P : LpSpace p d → Prop) :
    MeasurableSet {ω | (build ω).evalLp p q ∈ X ∧ P ((build ω).evalLp p q)} := by
  classical
  have heq :
      {ω | (build ω).evalLp p q ∈ X ∧ P ((build ω).evalLp p q)} =
        ⋃ x ∈ X.filter P, {ω | (build ω).evalLp p q = x} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, exists_prop]
    constructor
    · rintro ⟨hx, hP⟩
      exact ⟨(build ω).evalLp p q, ⟨hx, hP⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hP⟩, heqx⟩
      rw [heqx]
      exact ⟨hx, hP⟩
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun x _ ↦ h.2.2.2.1 q x

/-- The uniform measure on `Finset.univ : Finset Ω` is a probability measure whenever `Ω` is
finite and nonempty. -/
theorem isProbabilityMeasure_uniformOfFinset_univ {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset Ω)) := by
  refine ⟨?_⟩
  rw [Measure.uniformOfFinset_apply]
  have hne : (Fintype.card Ω : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [ENNReal.div_self hne (ENNReal.natCast_ne_top _)]

/-- On a finite sample space `Ω`, the real-valued uniform measure
`Measure.uniformOfFinset Finset.univ` agrees with `uniformProb`. -/
theorem measureReal_uniformOfFintype_eq_uniformProb {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (P : Ω → Prop) :
    (Measure.uniformOfFinset (Finset.univ : Finset Ω)).real {ω | P ω} = uniformProb P := by
  classical
  rw [Measure.real_def, Measure.uniformOfFinset_apply, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, uniformProb_def]
  congr 2

/-- Probability amplification on an $m$-fold product measure: if a measurable event $E$ has
probability at least $p$, then the event that at least one of $m$ independent draws falls in $E$
has probability at least $1 - (1 - p)^m$. -/
theorem measureReal_pi_exists {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (m : ℕ) {E : Set Ω} (hE : MeasurableSet E) {p : ℝ}
    (hp : p ≤ μ.real E) :
    1 - (1 - p) ^ m ≤
      (Measure.pi fun _ : Fin m ↦ μ).real {ωs : Fin m → Ω | ∃ j : Fin m, ωs j ∈ E} := by
  let S : Set (Fin m → Ω) := {ωs : Fin m → Ω | ∃ j : Fin m, ωs j ∈ E}
  have hSc_eq : Sᶜ = Set.univ.pi (fun _ : Fin m ↦ Eᶜ) := by
    ext ωs
    simp [S]
  have hSc_meas : MeasurableSet Sᶜ := by
    rw [hSc_eq]
    exact MeasurableSet.univ_pi fun _ ↦ hE.compl
  have hS_meas : MeasurableSet S := MeasurableSet.of_compl hSc_meas
  have hcompl : (Measure.pi fun _ : Fin m ↦ μ).real S =
      1 - (Measure.pi fun _ : Fin m ↦ μ).real Sᶜ := by
    have h1 := probReal_compl_eq_one_sub (μ := Measure.pi fun _ : Fin m ↦ μ) hS_meas
    linarith
  have hpi : (Measure.pi fun _ : Fin m ↦ μ).real Sᶜ = (1 - μ.real E) ^ m := by
    rw [hSc_eq, Measure.real_def, Measure.pi_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ENNReal.toReal_pow]
    change (μ.real Eᶜ) ^ m = (1 - μ.real E) ^ m
    rw [probReal_compl_eq_one_sub hE]
  rw [hcompl, hpi]
  have hle1 : μ.real E ≤ 1 := by simp
  have hsub : 1 - μ.real E ≤ 1 - p := by linarith
  have hnonneg : 0 ≤ 1 - μ.real E := by linarith
  have hpow : (1 - μ.real E) ^ m ≤ (1 - p) ^ m := pow_le_pow_left₀ hnonneg hsub m
  linarith

/-- Product-measure chain rule for a discrete finite-valued first-stage output `ans : Ω₁ → α`:
if $\Pr[ans(\omega_1) \in X \wedge A(ans(\omega_1))] \ge p_A$ and for every $x \in X$ with $A(x)$
we have $\Pr[\omega_2 \in B(x)] \ge p_B \ge 0$, then
$\Pr[ans(\omega_1) \in X \wedge A(ans(\omega_1)) \wedge \omega_2 \in B(ans(\omega_1))] \ge
p_A p_B$. -/
theorem measureReal_prod_chain {Ω₁ Ω₂ α : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (X : Finset α) (ans : Ω₁ → α)
    (hm₁ : ∀ x ∈ X, MeasurableSet {ω₁ | ans ω₁ = x})
    (A : α → Prop) (B : α → Set Ω₂)
    (hm₂ : ∀ x ∈ X, A x → MeasurableSet (B x))
    {pA pB : ℝ} (hpB0 : 0 ≤ pB)
    (hpA : pA ≤ μ₁.real {ω₁ | ans ω₁ ∈ X ∧ A (ans ω₁)})
    (hpB : ∀ x ∈ X, A x → pB ≤ μ₂.real (B x)) :
    pA * pB ≤ (μ₁.prod μ₂).real {ω : Ω₁ × Ω₂ | ans ω.1 ∈ X ∧ A (ans ω.1) ∧ ω.2 ∈ B (ans ω.1)} := by
  classical
  let XA : Finset α := X.filter A
  have hdisj₁ : Set.PairwiseDisjoint (XA : Set α) (fun x ↦ {ω₁ : Ω₁ | ans ω₁ = x}) := by
    intro x _ y _ hxy
    refine Set.disjoint_left.mpr fun ω₁ h1 h2 ↦ hxy ?_
    exact h1.symm.trans h2
  have hdisj₁₂ :
      Set.PairwiseDisjoint (XA : Set α) (fun x ↦ {ω₁ : Ω₁ | ans ω₁ = x} ×ˢ B x) := by
    intro x _ y _ hxy
    refine Set.disjoint_left.mpr fun ω h1 h2 ↦ hxy ?_
    exact h1.1.symm.trans h2.1
  have hset₁ : {ω₁ : Ω₁ | ans ω₁ ∈ X ∧ A (ans ω₁)} = ⋃ x ∈ XA, {ω₁ : Ω₁ | ans ω₁ = x} := by
    ext ω₁
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, XA, exists_prop]
    constructor
    · rintro ⟨hx, hA⟩
      exact ⟨ans ω₁, ⟨hx, hA⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hA⟩, heq⟩
      rw [heq]
      exact ⟨hx, hA⟩
  have hset₁₂ :
      {ω : Ω₁ × Ω₂ | ans ω.1 ∈ X ∧ A (ans ω.1) ∧ ω.2 ∈ B (ans ω.1)} =
        ⋃ x ∈ XA, ({ω₁ : Ω₁ | ans ω₁ = x} ×ˢ B x) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, Finset.mem_filter, XA, exists_prop]
    constructor
    · rintro ⟨hx, hA, hB⟩
      exact ⟨ans ω.1, ⟨hx, hA⟩, rfl, hB⟩
    · rintro ⟨x, ⟨hx, hA⟩, heq, hB⟩
      rw [heq]
      exact ⟨hx, hA, hB⟩
  have hm₁' : ∀ x ∈ XA, MeasurableSet {ω₁ : Ω₁ | ans ω₁ = x} := fun x hx ↦
    hm₁ x (Finset.mem_filter.mp hx).1
  have hm₁₂ : ∀ x ∈ XA, MeasurableSet ({ω₁ : Ω₁ | ans ω₁ = x} ×ˢ B x) := fun x hx ↦
    (hm₁ x (Finset.mem_filter.mp hx).1).prod
      (hm₂ x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2)
  have hμ₁ :
      μ₁.real {ω₁ : Ω₁ | ans ω₁ ∈ X ∧ A (ans ω₁)} =
        ∑ x ∈ XA, μ₁.real {ω₁ : Ω₁ | ans ω₁ = x} := by
    rw [hset₁, measureReal_biUnion_finset hdisj₁ hm₁']
  have hμ₁₂ :
      (μ₁.prod μ₂).real {ω : Ω₁ × Ω₂ | ans ω.1 ∈ X ∧ A (ans ω.1) ∧ ω.2 ∈ B (ans ω.1)} =
        ∑ x ∈ XA, μ₁.real {ω₁ : Ω₁ | ans ω₁ = x} * μ₂.real (B x) := by
    rw [hset₁₂, measureReal_biUnion_finset hdisj₁₂ hm₁₂]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    exact measureReal_prod_prod _ _
  calc
    pA * pB
        ≤ μ₁.real {ω₁ : Ω₁ | ans ω₁ ∈ X ∧ A (ans ω₁)} * pB :=
          mul_le_mul_of_nonneg_right hpA hpB0
    _ = (∑ x ∈ XA, μ₁.real {ω₁ : Ω₁ | ans ω₁ = x}) * pB := by rw [hμ₁]
    _ = ∑ x ∈ XA, μ₁.real {ω₁ : Ω₁ | ans ω₁ = x} * pB := Finset.sum_mul ..
    _ ≤ ∑ x ∈ XA, μ₁.real {ω₁ : Ω₁ | ans ω₁ = x} * μ₂.real (B x) := by
          refine Finset.sum_le_sum fun x hx ↦ ?_
          have hx' := Finset.mem_filter.mp hx
          exact mul_le_mul_of_nonneg_left (hpB x hx'.1 hx'.2) measureReal_nonneg
    _ = (μ₁.prod μ₂).real {ω : Ω₁ × Ω₂ | ans ω.1 ∈ X ∧ A (ans ω.1) ∧ ω.2 ∈ B (ans ω.1)} :=
          hμ₁₂.symm

/-! ### 4. Concrete Repetition Amplification -/

/-- Build an $m$-fold independent repetition `ConcreteANN.repeatAmplify` from a base randomized
builder `build : Ω → ConcreteANN d`. -/
noncomputable def buildRepeatAmplify {Ω : Type*} {p : ℝ} {d : ℕ}
    (c r : ℝ) (defaultPt : LpSpace p d) (m : ℕ) (build : Ω → ConcreteANN d)
    (ωs : Fin m → Ω) : ConcreteANN d :=
  ConcreteANN.repeatAmplify p c r (WithLp.ofLp defaultPt)
    ((List.finRange m).map fun j ↦ build (ωs j))

theorem buildRepeatAmplify_def {Ω : Type*} {p : ℝ} {d : ℕ}
    (c r : ℝ) (defaultPt : LpSpace p d) (m : ℕ) (build : Ω → ConcreteANN d)
    (ωs : Fin m → Ω) :
    buildRepeatAmplify c r defaultPt m build ωs =
      ConcreteANN.repeatAmplify p c r (WithLp.ofLp defaultPt)
        ((List.finRange m).map fun j ↦ build (ωs j)) := by
  rfl

private theorem lpSpace_dist_eq_sum_rpow {p : ℝ} {d : ℕ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 0 < p) (x y : LpSpace p d) :
    dist x y = (∑ i : Fin d, |WithLp.ofLp x i - WithLp.ofLp y i| ^ p) ^ (1 / p) := by
  have h1 := lpSpace_dist_rpow hp x y
  have hnonneg : 0 ≤ dist x y := dist_nonneg
  calc
    dist x y = (dist x y ^ p) ^ (1 / p) := by
      rw [← Real.rpow_mul hnonneg, mul_one_div_cancel hp.ne', Real.rpow_one]
    _ = (∑ i : Fin d, |WithLp.ofLp x i - WithLp.ofLp y i| ^ p) ^ (1 / p) := by
      rw [h1]

/-- Concrete $m$-fold repetition amplification preserves measurability and outputs in `X`, and
boosts the success probability from `pSucc` to $1 - (1 - p_{\mathrm{succ}})^m$. -/
theorem isMeasurableRandomizedANNWithProb_repeatAmplify {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ℝ} {d : ℕ} (hp : 1 ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] {X : Finset (LpSpace p d)} {c r pSucc : ℝ}
    {defaultPt : LpSpace p d} (hdef : defaultPt ∈ X) (m : ℕ) {build : Ω → ConcreteANN d}
    (h : IsMeasurableRandomizedANNWithProb μ X c r pSucc build) :
    IsMeasurableRandomizedANNWithProb (Measure.pi fun _ : Fin m ↦ μ) X c r
      (1 - (1 - pSucc) ^ m) (buildRepeatAmplify c r defaultPt m build) := by
  classical
  have hpPos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let pred : (Fin d → ℝ) → (Fin d → ℝ) → Bool := fun qRaw xRaw ↦
    @decide ((∑ i : Fin d, |qRaw i - xRaw i| ^ p) ^ (1 / p) ≤ c * r) (Classical.propDecidable _)
  have heval :
      ∀ (ωs : Fin m → Ω) (q : LpSpace p d),
        (buildRepeatAmplify c r defaultPt m build ωs).evalLp p q =
          WithLp.toLp (ENNReal.ofReal p)
            ((((List.finRange m).map fun j ↦ WithLp.ofLp ((build (ωs j)).evalLp p q)).find?
              (pred (WithLp.ofLp q))).getD (WithLp.ofLp defaultPt)) := by
    intro ωs q
    rw [buildRepeatAmplify_def, ConcreteANN.evalLp_def, ConcreteANN.eval_repeatAmplify,
      List.map_map]
    rfl
  refine ⟨h.1, h.2.1, ?_, ?_, ?_⟩
  · intro ωs q
    rw [heval ωs q]
    cases hfind :
        ((List.finRange m).map fun j ↦ WithLp.ofLp ((build (ωs j)).evalLp p q)).find?
          (pred (WithLp.ofLp q)) with
    | none => simpa using hdef
    | some xRaw =>
      have hmem := List.mem_of_find?_eq_some hfind
      obtain ⟨j, _, hj⟩ := List.mem_map.mp hmem
      change WithLp.toLp (ENNReal.ofReal p) xRaw ∈ X
      rw [← hj]
      exact h.2.2.1 (ωs j) q
  · intro q y
    let evalVec : (Fin m → LpSpace p d) → LpSpace p d := fun v ↦
      WithLp.toLp (ENNReal.ofReal p)
        ((((List.finRange m).map fun j ↦ WithLp.ofLp (v j)).find?
          (pred (WithLp.ofLp q))).getD (WithLp.ofLp defaultPt))
    have hset :
        {ωs : Fin m → Ω | (buildRepeatAmplify c r defaultPt m build ωs).evalLp p q = y} =
          ⋃ v ∈ (Fintype.piFinset fun _ : Fin m ↦ X).filter (fun v ↦ evalVec v = y),
            Set.univ.pi fun j : Fin m ↦ {ω : Ω | (build ω).evalLp p q = v j} := by
      ext ωs
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Fintype.mem_piFinset,
        Set.mem_pi, Set.mem_univ, true_implies, exists_prop]
      constructor
      · intro hωs
        refine ⟨fun j ↦ (build (ωs j)).evalLp p q, ⟨fun j ↦ h.2.2.1 (ωs j) q, ?_⟩, fun _ ↦ rfl⟩
        dsimp only [evalVec]
        rw [← heval ωs q]
        exact hωs
      · rintro ⟨v, ⟨_, hv⟩, hmatch⟩
        rw [heval ωs q]
        have hfun : (fun j ↦ (build (ωs j)).evalLp p q) = v := funext hmatch
        change evalVec (fun j ↦ (build (ωs j)).evalLp p q) = y
        rwa [hfun]
    rw [hset]
    exact Finset.measurableSet_biUnion _ fun v _ ↦
      MeasurableSet.univ_pi fun j ↦ h.2.2.2.1 q (v j)
  · intro q hq
    let E : Set Ω := {ω | (build ω).evalLp p q ∈ X ∧ dist q ((build ω).evalLp p q) ≤ c * r}
    have hE_meas : MeasurableSet E := h.measurableSet_pred q (fun x ↦ dist q x ≤ c * r)
    have hE_prob : pSucc ≤ μ.real E := h.2.2.2.2 q hq
    have hpi := measureReal_pi_exists μ m hE_meas hE_prob
    refine hpi.trans (measureReal_mono ?_)
    rintro ωs ⟨j, hj⟩
    change (buildRepeatAmplify c r defaultPt m build ωs).evalLp p q ∈ X ∧
      dist q ((buildRepeatAmplify c r defaultPt m build ωs).evalLp p q) ≤ c * r
    rw [heval ωs q]
    cases hfind :
        ((List.finRange m).map fun i ↦ WithLp.ofLp ((build (ωs i)).evalLp p q)).find?
          (pred (WithLp.ofLp q)) with
    | none =>
      exfalso
      have hfalse :=
        List.find?_eq_none.mp hfind (WithLp.ofLp ((build (ωs j)).evalLp p q))
          (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
      have hdist :
          (∑ i : Fin d, |WithLp.ofLp q i - WithLp.ofLp ((build (ωs j)).evalLp p q) i| ^ p) ^
            (1 / p) ≤ c * r := by
        rw [← lpSpace_dist_eq_sum_rpow hpPos q ((build (ωs j)).evalLp p q)]
        exact hj.2
      exact hfalse (decide_eq_true hdist)
    | some xRaw =>
      have hmem := List.mem_of_find?_eq_some hfind
      have hpred := List.find?_some hfind
      obtain ⟨j', _, hj'⟩ := List.mem_map.mp hmem
      have hxX : WithLp.toLp (ENNReal.ofReal p) xRaw ∈ X := by
        rw [← hj']
        exact h.2.2.1 (ωs j') q
      have hdist : dist q (WithLp.toLp (ENNReal.ofReal p) xRaw) ≤ c * r := by
        rw [lpSpace_dist_eq_sum_rpow hpPos]
        exact of_decide_eq_true hpred
      exact ⟨hxX, hdist⟩

/-- Two independent repetitions amplify a $2/3$-success measurable randomized ANN builder to
success probability $5/6$ (in fact $8/9 \ge 5/6$). -/
theorem isMeasurableRandomizedANNWithProb_five_sixths_of_repeat_two {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ℝ} {d : ℕ} (hp : 1 ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] {X : Finset (LpSpace p d)} {c r : ℝ}
    {defaultPt : LpSpace p d} (hdef : defaultPt ∈ X) {build : Ω → ConcreteANN d}
    (h : IsMeasurableRandomizedANN μ X c r build) :
    IsMeasurableRandomizedANNWithProb (Measure.pi fun _ : Fin 2 ↦ μ) X c r (5 / 6)
      (buildRepeatAmplify c r defaultPt 2 build) :=
  (isMeasurableRandomizedANNWithProb_repeatAmplify hp hdef 2 h).mono le_rfl (by norm_num)

private theorem list_sum_map_le_mul {α : Type*} (l : List α) (f : α → ℕ) (B : ℕ)
    (h : ∀ a ∈ l, f a ≤ B) : (l.map f).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    have ha := h a (List.mem_cons_self ..)
    have ht := ih fun b hb ↦ h b (List.mem_cons_of_mem _ hb)
    omega

/-- Exact space complexity of `buildRepeatAmplify`. -/
theorem space_buildRepeatAmplify {Ω : Type*} {p : ℝ} {d : ℕ}
    (c r : ℝ) (defaultPt : LpSpace p d) (m : ℕ) (build : Ω → ConcreteANN d)
    (ωs : Fin m → Ω) :
    (buildRepeatAmplify c r defaultPt m build ωs).space =
      d + ((List.finRange m).map fun j ↦ (build (ωs j)).space).sum := by
  rw [buildRepeatAmplify_def, ConcreteANN.space_repeatAmplify, List.map_map]
  rfl

/-- Space complexity upper bound for `buildRepeatAmplify`. -/
theorem space_buildRepeatAmplify_le {Ω : Type*} {p : ℝ} {d : ℕ}
    (c r : ℝ) (defaultPt : LpSpace p d) (m : ℕ) (build : Ω → ConcreteANN d)
    (S : ℕ) (hS : ∀ ω, (build ω).space ≤ S) (ωs : Fin m → Ω) :
    (buildRepeatAmplify c r defaultPt m build ωs).space ≤ d + m * S := by
  rw [space_buildRepeatAmplify]
  have h := list_sum_map_le_mul (List.finRange m) (fun j ↦ (build (ωs j)).space) S
    fun j _ ↦ hS (ωs j)
  rw [List.length_finRange] at h
  omega

/-- Exact query time of `buildRepeatAmplify`. -/
theorem queryTime_buildRepeatAmplify {Ω : Type*} {p : ℝ} {d : ℕ}
    (c r : ℝ) (defaultPt : LpSpace p d) (m : ℕ) (build : Ω → ConcreteANN d)
    (ωs : Fin m → Ω) :
    (buildRepeatAmplify c r defaultPt m build ωs).queryTime =
      ((List.finRange m).map fun j ↦ (build (ωs j)).queryTime + d + 1).sum := by
  rw [buildRepeatAmplify_def, ConcreteANN.queryTime_repeatAmplify, List.map_map]
  rfl

/-- Query time upper bound for `buildRepeatAmplify`. -/
theorem queryTime_buildRepeatAmplify_le {Ω : Type*} {p : ℝ} {d : ℕ}
    (c r : ℝ) (defaultPt : LpSpace p d) (m : ℕ) (build : Ω → ConcreteANN d)
    (T : ℕ) (hT : ∀ ω, (build ω).queryTime ≤ T) (ωs : Fin m → Ω) :
    (buildRepeatAmplify c r defaultPt m build ωs).queryTime ≤ m * (T + d + 1) := by
  rw [queryTime_buildRepeatAmplify]
  have h := list_sum_map_le_mul (List.finRange m) (fun j ↦ (build (ωs j)).queryTime + d + 1)
    (T + d + 1) fun j _ ↦ by have := hT (ωs j); omega
  rwa [List.length_finRange] at h

/-- Exact preprocessing time of `buildRepeatAmplify`. -/
theorem preprocTime_buildRepeatAmplify {Ω : Type*} {p : ℝ} {d : ℕ}
    (c r : ℝ) (defaultPt : LpSpace p d) (m : ℕ) (build : Ω → ConcreteANN d)
    (ωs : Fin m → Ω) :
    (buildRepeatAmplify c r defaultPt m build ωs).preprocTime =
      ((List.finRange m).map fun j ↦ (build (ωs j)).preprocTime).sum := by
  rw [buildRepeatAmplify_def, ConcreteANN.preprocTime_repeatAmplify, List.map_map]
  rfl

/-- Preprocessing time upper bound for `buildRepeatAmplify`. -/
theorem preprocTime_buildRepeatAmplify_le {Ω : Type*} {p : ℝ} {d : ℕ}
    (c r : ℝ) (defaultPt : LpSpace p d) (m : ℕ) (build : Ω → ConcreteANN d)
    (P : ℕ) (hP : ∀ ω, (build ω).preprocTime ≤ P) (ωs : Fin m → Ω) :
    (buildRepeatAmplify c r defaultPt m build ωs).preprocTime ≤ m * P := by
  rw [preprocTime_buildRepeatAmplify]
  have h := list_sum_map_le_mul (List.finRange m) (fun j ↦ (build (ωs j)).preprocTime) P
    fun j _ ↦ hP (ωs j)
  rwa [List.length_finRange] at h

end Papers.arxiv_2603_21148
