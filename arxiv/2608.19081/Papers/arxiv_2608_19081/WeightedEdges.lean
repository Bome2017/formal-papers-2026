module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Grigorescu, Ziad Ismaili Alaoui,
   Tamio-Vesa Nakajima, Shayan Shirazi Mofrad, Sebastian Wild, "Space-Efficient Hierholzer for
   Undirected Graphs", arXiv:2608.19081, https://arxiv.org/abs/2608.19081. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19081.Subtraction

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-!
# Weighted Sparse Edge Lists, Encodings, and Virtual-Edge Compression

This module defines the weighted and edge-indexed sparse multigraph representations shared by
iterative Hierholzer's algorithm (`SparseHierholzer`) and the linear-time batched virtual-edge
phase (`MainPhase`, `main.tex` Section 3.3):

- `WeightedEdge n`, `IncEntry n`, `IdEdge n`, `stripWeights`, `stripIds`, `stripIdWeights`,
  `idEdgeIds`, and `buildInc`: edge-indexed sparse multigraph representations and prefix-free
  word encodings.
- `compressMult`: Section 3.3 virtual-edge compression replacing multiplicity `c > 0` by `1`
  odd-weight virtual edge (for odd `c`) or `2` odd-weight virtual edges of weights `1` and `c - 1`
  (for even `c`), preserving total weight and unweighted degree parity modulo `2`.
- `expandEdge`, `expandWeightedWalk`: Section 3.3 expansion of odd-weight virtual edges into
  back-and-forth edge traversals (`(u, v), (v, u), ..., (u, v)` or `w` copies of `(u, u)` for
  self-loops), preserving walk endpoints, exact total length, and undirected edge multiplicities.
-/

public section

open Set
open scoped Graph Sym2 BigOperators

namespace Papers.arxiv_2608_19081

/-! ### 1. Weighted Edge Lists, Incidence Lists, and Prefix-Free Encodings -/

section WeightedEdges

/-- A weighted undirected/oriented edge `(u, v, w)` where `w` is its multiplicity weight
(`w = 1` for unweighted edges, odd `w ≥ 1` for virtual edges in Section 3.3). -/
abbrev WeightedEdge (n : ℕ) := Fin n × Fin n × ℕ

/-- An edge-indexed incidence entry `(eid, neighbor, weight)` stored in a vertex's incidence list.
-/
abbrev IncEntry (n : ℕ) := ℕ × Fin n × ℕ

/-- An oriented edge carrying its original edge index `eid` and multiplicity weight `wt`. -/
abbrev IdEdge (n : ℕ) := Fin n × Fin n × ℕ × ℕ

/-- Strip weights from a list of `WeightedEdge n` to obtain plain endpoint pairs. -/
def stripWeights {n : ℕ} (l : List (WeightedEdge n)) : List (Fin n × Fin n) :=
  l.map fun e ↦ (e.1, e.2.1)

/-- Strip edge indices from a list of `IdEdge n` to obtain `WeightedEdge n`. -/
def stripIds {n : ℕ} (l : List (IdEdge n)) : List (WeightedEdge n) :=
  l.map fun e ↦ (e.1, e.2.1, e.2.2.2)

/-- Strip both edge indices and weights from `IdEdge n` to obtain plain oriented edges. -/
def stripIdWeights {n : ℕ} (l : List (IdEdge n)) : List (Fin n × Fin n) :=
  l.map fun e ↦ (e.1, e.2.1)

/-- Extract the edge indices `eid : ℕ` from a list of `IdEdge n`. -/
def idEdgeIds {n : ℕ} (l : List (IdEdge n)) : List ℕ :=
  l.map fun e ↦ e.2.2.1

/-- `stripWeights` on `[]`. -/
@[simp]
theorem stripWeights_nil {n : ℕ} : stripWeights ([] : List (WeightedEdge n)) = [] := by rfl

/-- `stripWeights` on a cons step. -/
@[simp]
theorem stripWeights_cons {n : ℕ} (e : WeightedEdge n) (l : List (WeightedEdge n)) :
    stripWeights (e :: l) = (e.1, e.2.1) :: stripWeights l := by rfl

/-- `stripWeights` distributes over append. -/
@[simp]
theorem stripWeights_append {n : ℕ} (l₁ l₂ : List (WeightedEdge n)) :
    stripWeights (l₁ ++ l₂) = stripWeights l₁ ++ stripWeights l₂ :=
  List.map_append

/-- Length of `stripWeights l` equals `l.length`. -/
@[simp]
theorem length_stripWeights {n : ℕ} (l : List (WeightedEdge n)) :
    (stripWeights l).length = l.length :=
  List.length_map _

/-- Membership in `stripWeights l`. -/
theorem mem_stripWeights_iff {n : ℕ} {l : List (WeightedEdge n)} {p : Fin n × Fin n} :
    p ∈ stripWeights l ↔ ∃ e ∈ l, (e.1, e.2.1) = p :=
  List.mem_map

/-- `stripIdWeights` on `[]`. -/
@[simp]
theorem stripIdWeights_nil {n : ℕ} : stripIdWeights ([] : List (IdEdge n)) = [] := by rfl

/-- `stripIdWeights` on a cons step. -/
@[simp]
theorem stripIdWeights_cons {n : ℕ} (e : IdEdge n) (l : List (IdEdge n)) :
    stripIdWeights (e :: l) = (e.1, e.2.1) :: stripIdWeights l := by rfl

/-- `stripIdWeights` distributes over append. -/
@[simp]
theorem stripIdWeights_append {n : ℕ} (l₁ l₂ : List (IdEdge n)) :
    stripIdWeights (l₁ ++ l₂) = stripIdWeights l₁ ++ stripIdWeights l₂ :=
  List.map_append

/-- Length of `stripIdWeights l` equals `l.length`. -/
@[simp]
theorem length_stripIdWeights {n : ℕ} (l : List (IdEdge n)) :
    (stripIdWeights l).length = l.length :=
  List.length_map _

/-- `idEdgeIds` on `[]`. -/
@[simp]
theorem idEdgeIds_nil {n : ℕ} : idEdgeIds ([] : List (IdEdge n)) = [] := by rfl

/-- `idEdgeIds` on a cons step. -/
@[simp]
theorem idEdgeIds_cons {n : ℕ} (e : IdEdge n) (l : List (IdEdge n)) :
    idEdgeIds (e :: l) = e.2.2.1 :: idEdgeIds l := by rfl

/-- `idEdgeIds` distributes over append. -/
@[simp]
theorem idEdgeIds_append {n : ℕ} (l₁ l₂ : List (IdEdge n)) :
    idEdgeIds (l₁ ++ l₂) = idEdgeIds l₁ ++ idEdgeIds l₂ :=
  List.map_append

/-- Length of `idEdgeIds l` equals `l.length`. -/
@[simp]
theorem length_idEdgeIds {n : ℕ} (l : List (IdEdge n)) :
    (idEdgeIds l).length = l.length :=
  List.length_map _

/-- Membership in `stripIdWeights l`. -/
theorem mem_stripIdWeights_iff {n : ℕ} {l : List (IdEdge n)} {p : Fin n × Fin n} :
    p ∈ stripIdWeights l ↔ ∃ e ∈ l, (e.1, e.2.1) = p :=
  List.mem_map

/-- Membership in `idEdgeIds l`. -/
theorem mem_idEdgeIds_iff {n : ℕ} {l : List (IdEdge n)} {x : ℕ} :
    x ∈ idEdgeIds l ↔ ∃ e ∈ l, e.2.2.1 = x :=
  List.mem_map

/-- `stripWeights` on `List.ofFn`. -/
theorem stripWeights_ofFn {n m : ℕ} (f : Fin m → WeightedEdge n) :
    stripWeights (List.ofFn f) = List.ofFn fun i ↦ ((f i).1, (f i).2.1) := by
  simp only [stripWeights, List.map_ofFn]
  rfl

/-- `stripIds` on `[]`. -/
@[simp]
theorem stripIds_nil {n : ℕ} : stripIds ([] : List (IdEdge n)) = [] := by rfl

/-- `stripIds` on a cons step. -/
@[simp]
theorem stripIds_cons {n : ℕ} (e : IdEdge n) (l : List (IdEdge n)) :
    stripIds (e :: l) = (e.1, e.2.1, e.2.2.2) :: stripIds l := by rfl

/-- `stripIds` distributes over append. -/
@[simp]
theorem stripIds_append {n : ℕ} (l₁ l₂ : List (IdEdge n)) :
    stripIds (l₁ ++ l₂) = stripIds l₁ ++ stripIds l₂ :=
  List.map_append

/-- Length of `stripIds l` equals `l.length`. -/
@[simp]
theorem length_stripIds {n : ℕ} (l : List (IdEdge n)) :
    (stripIds l).length = l.length :=
  List.length_map _

/-- Membership in `stripIds l`. -/
theorem mem_stripIds_iff {n : ℕ} {l : List (IdEdge n)} {e : WeightedEdge n} :
    e ∈ stripIds l ↔ ∃ e' ∈ l, (e'.1, e'.2.1, e'.2.2.2) = e :=
  List.mem_map

/-- `stripWeights (stripIds l) = stripIdWeights l`. -/
@[simp]
theorem stripWeights_stripIds {n : ℕ} (l : List (IdEdge n)) :
    stripWeights (stripIds l) = stripIdWeights l := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp only [stripIds_cons, stripWeights_cons, stripIdWeights_cons, ih]

/-- Build vertex-indexed incidence lists from an edge-indexed list `edges` starting at index `base`.
Non-loop edge `(a, b, w)` with id `eid` is inserted as `(eid, b, w)` at `a` and `(eid, a, w)` at
`b`; self-loop `(a, a, w)` is inserted once as `(eid, a, w)` at `a`. -/
def buildIncAux {n : ℕ} : ℕ → List (WeightedEdge n) → (Fin n → List (IncEntry n)) →
    (Fin n → List (IncEntry n))
  | _, [], inc => inc
  | eid, (a, b, w) :: rest, inc =>
    if a = b then
      buildIncAux (eid + 1) rest (Function.update inc a ((eid, a, w) :: inc a))
    else
      let inc1 := Function.update inc a ((eid, b, w) :: inc a)
      let inc2 := Function.update inc1 b ((eid, a, w) :: inc1 b)
      buildIncAux (eid + 1) rest inc2

/-- Vertex-indexed incidence lists for `edges : List (WeightedEdge n)`. -/
def buildInc {n : ℕ} (edges : List (WeightedEdge n)) : Fin n → List (IncEntry n) :=
  buildIncAux 0 edges (fun _ ↦ [])

/-- `buildIncAux` on `[]`. -/
@[simp]
theorem buildIncAux_nil {n : ℕ} (base : ℕ) (inc : Fin n → List (IncEntry n)) :
    buildIncAux base [] inc = inc := by rfl

/-- `buildIncAux` on a cons step. -/
theorem buildIncAux_cons {n : ℕ} (base : ℕ) (a b : Fin n) (w : ℕ)
    (rest : List (WeightedEdge n)) (inc : Fin n → List (IncEntry n)) :
    buildIncAux base ((a, b, w) :: rest) inc =
      if a = b then
        buildIncAux (base + 1) rest (Function.update inc a ((base, a, w) :: inc a))
      else
        let inc1 := Function.update inc a ((base, b, w) :: inc a)
        buildIncAux (base + 1) rest (Function.update inc1 b ((base, a, w) :: inc1 b)) := by rfl

/-- `buildInc` expansion to `buildIncAux 0`. -/
theorem buildInc_eq {n : ℕ} (edges : List (WeightedEdge n)) :
    buildInc edges = buildIncAux 0 edges (fun _ ↦ []) := by rfl

private theorem buildIncAux_mono {n : ℕ} (base : ℕ) (rs : List (WeightedEdge n))
    (ic : Fin n → List (IncEntry n)) (x : Fin n) (y : IncEntry n) (hy : y ∈ ic x) :
    y ∈ buildIncAux base rs ic x := by
  induction rs generalizing base ic with
  | nil => exact hy
  | cons e' rs' ih' =>
    rcases e' with ⟨p, q, wt⟩
    simp only [buildIncAux]
    split_ifs with hpq
    · refine ih' _ _ ?_
      by_cases hxp : x = p
      · subst hxp; rw [Function.update_self]; exact List.mem_cons_of_mem _ hy
      · rw [Function.update_of_ne hxp]; exact hy
    · refine ih' _ _ ?_
      by_cases hxq : x = q
      · subst hxq
        rw [Function.update_self]
        refine List.mem_cons_of_mem _ ?_
        rw [Function.update_of_ne (Ne.symm hpq)]; exact hy
      · rw [Function.update_of_ne hxq]
        by_cases hxp : x = p
        · subst hxp; rw [Function.update_self]; exact List.mem_cons_of_mem _ hy
        · rw [Function.update_of_ne hxp]; exact hy

/-- Incidence-list correctness for `buildIncAux`. -/
theorem buildIncAux_spec {n : ℕ} (base : ℕ) (edges : List (WeightedEdge n))
    (inc0 : Fin n → List (IncEntry n)) :
    let inc := buildIncAux base edges inc0
    (∑ v : Fin n, (inc v).length) ≤ (∑ v : Fin n, (inc0 v).length) + 2 * edges.length ∧
    (∀ v : Fin n, ∀ e ∈ inc v,
      e ∈ inc0 v ∨
        ∃ k : ℕ, ∃ hk : k < edges.length,
          e.1 = base + k ∧ e.2.2 = (edges[k]'hk).2.2 ∧
          s(v, e.2.1) = s((edges[k]'hk).1, (edges[k]'hk).2.1)) ∧
    (∀ k : ℕ, ∀ hk : k < edges.length,
      let ed := edges[k]'hk
      (base + k, ed.2.1, ed.2.2) ∈ inc ed.1 ∧ (base + k, ed.1, ed.2.2) ∈ inc ed.2.1) := by
  induction edges generalizing base inc0 with
  | nil =>
    refine ⟨by simp [buildIncAux], fun v e he ↦ Or.inl he, fun k hk ↦ (Nat.not_lt_zero k hk).elim⟩
  | cons ed rest ih =>
    rcases ed with ⟨a, b, w⟩
    by_cases hab : a = b
    · subst hab
      let inc1 := Function.update inc0 a ((base, a, w) :: inc0 a)
      have hsum1 : (∑ v : Fin n, (inc1 v).length) = (∑ v : Fin n, (inc0 v).length) + 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
          ← Finset.add_sum_erase _ (fun v ↦ (inc0 v).length) (Finset.mem_univ a)]
        have hrest : (∑ v ∈ Finset.univ.erase a, (inc1 v).length) =
            ∑ v ∈ Finset.univ.erase a, (inc0 v).length :=
          Finset.sum_congr rfl fun v hv ↦ by
            simp only [inc1, Function.update_of_ne (Finset.ne_of_mem_erase hv)]
        rw [hrest]; simp only [inc1, Function.update_self, List.length_cons]
        omega
      obtain ⟨hsumR, hmemR, hcovR⟩ := ih (base + 1) inc1
      have hbuild :
          buildIncAux base ((a, a, w) :: rest) inc0 = buildIncAux (base + 1) rest inc1 := by
        simp [buildIncAux, inc1]
      rw [hbuild]
      refine ⟨by rw [List.length_cons]; omega, fun v e he ↦ ?_, fun k hk ↦ ?_⟩
      · rcases hmemR v e he with h1 | ⟨k, hk, h1, h2, h3⟩
        · by_cases hva : v = a
          · subst hva
            simp only [inc1, Function.update_self] at h1
            rcases List.mem_cons.mp h1 with rfl | h0
            · exact Or.inr ⟨0, Nat.zero_lt_succ _, by simp, rfl, rfl⟩
            · exact Or.inl h0
          · simp only [inc1, Function.update_of_ne hva] at h1; exact Or.inl h1
        · exact Or.inr ⟨k + 1, Nat.succ_lt_succ hk, by omega, h2, h3⟩
      · cases k with
        | zero =>
          have hmem1 : (base, a, w) ∈ inc1 a := by simp [inc1, Function.update_self]
          have h1 := buildIncAux_mono (base + 1) rest inc1 a (base, a, w) hmem1
          exact ⟨by simpa using h1, by simpa using h1⟩
        | succ k' =>
          simpa [Nat.add_assoc, Nat.add_comm 1 k'] using hcovR k' (Nat.lt_of_succ_lt_succ hk)
    · let inc1 := Function.update inc0 a ((base, b, w) :: inc0 a)
      let inc2 := Function.update inc1 b ((base, a, w) :: inc1 b)
      have hsum2 : (∑ v : Fin n, (inc2 v).length) = (∑ v : Fin n, (inc0 v).length) + 2 := by
        have hsum1 : (∑ v : Fin n, (inc1 v).length) = (∑ v : Fin n, (inc0 v).length) + 1 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
            ← Finset.add_sum_erase _ (fun v ↦ (inc0 v).length) (Finset.mem_univ a)]
          have hr : (∑ v ∈ Finset.univ.erase a, (inc1 v).length) =
              ∑ v ∈ Finset.univ.erase a, (inc0 v).length :=
            Finset.sum_congr rfl fun v hv ↦ by
              simp only [inc1, Function.update_of_ne (Finset.ne_of_mem_erase hv)]
          rw [hr]; simp only [inc1, Function.update_self, List.length_cons]; omega
        have hsum21 : (∑ v : Fin n, (inc2 v).length) = (∑ v : Fin n, (inc1 v).length) + 1 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b),
            ← Finset.add_sum_erase _ (fun v ↦ (inc1 v).length) (Finset.mem_univ b)]
          have hr : (∑ v ∈ Finset.univ.erase b, (inc2 v).length) =
              ∑ v ∈ Finset.univ.erase b, (inc1 v).length :=
            Finset.sum_congr rfl fun v hv ↦ by
              simp only [inc2, Function.update_of_ne (Finset.ne_of_mem_erase hv)]
          rw [hr]; simp only [inc2, Function.update_self, List.length_cons]; omega
        omega
      obtain ⟨hsumR, hmemR, hcovR⟩ := ih (base + 1) inc2
      have hbuild :
          buildIncAux base ((a, b, w) :: rest) inc0 = buildIncAux (base + 1) rest inc2 := by
        simp [buildIncAux, hab, inc1, inc2]
      rw [hbuild]
      refine ⟨by rw [List.length_cons]; omega, fun v e he ↦ ?_, fun k hk ↦ ?_⟩
      · rcases hmemR v e he with h2 | ⟨k, hk, h1, h2', h3⟩
        · by_cases hvb : v = b
          · subst hvb
            simp only [inc2, Function.update_self] at h2
            rcases List.mem_cons.mp h2 with rfl | h1
            · exact Or.inr ⟨0, Nat.zero_lt_succ _, by simp, rfl, Sym2.eq_swap⟩
            · simp only [inc1, Function.update_of_ne (Ne.symm hab)] at h1; exact Or.inl h1
          · simp only [inc2, Function.update_of_ne hvb] at h2
            by_cases hva : v = a
            · subst hva
              simp only [inc1, Function.update_self] at h2
              rcases List.mem_cons.mp h2 with rfl | h0
              · exact Or.inr ⟨0, Nat.zero_lt_succ _, by simp, rfl, rfl⟩
              · exact Or.inl h0
            · simp only [inc1, Function.update_of_ne hva] at h2; exact Or.inl h2
        · exact Or.inr ⟨k + 1, Nat.succ_lt_succ hk, by omega, h2', h3⟩
      · cases k with
        | zero =>
          have hmemA : (base, b, w) ∈ inc2 a := by
            simp only [inc2, inc1, Function.update_of_ne hab, Function.update_self]
            exact List.mem_cons_self
          have hmemB : (base, a, w) ∈ inc2 b := by
            simp only [inc2, Function.update_self]; exact List.mem_cons_self
          exact ⟨by simpa using buildIncAux_mono (base + 1) rest inc2 a (base, b, w) hmemA,
            by simpa using buildIncAux_mono (base + 1) rest inc2 b (base, a, w) hmemB⟩
        | succ k' =>
          simpa [Nat.add_assoc, Nat.add_comm 1 k'] using hcovR k' (Nat.lt_of_succ_lt_succ hk)

/-- Encoding of `List (IncEntry n)` into `3 * l.length` words. -/
def encodeIncList {n : ℕ} (l : List (IncEntry n)) : List ℕ :=
  l.flatMap fun e ↦ [e.1, e.2.1.val, e.2.2]

/-- Length of `encodeIncList l` is `3 * l.length`. -/
@[simp]
theorem length_encodeIncList {n : ℕ} (l : List (IncEntry n)) :
    (encodeIncList l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons _ _ ih =>
    simp only [encodeIncList, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    omega

/-- `encodeIncList` is injective. -/
theorem encodeIncList_injective {n : ℕ} : Function.Injective (@encodeIncList n) := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ h
    cases l₂ with
    | nil => rfl
    | cons _ _ => simp [encodeIncList] at h
  | cons e₁ t₁ ih =>
    intro l₂ h
    cases l₂ with
    | nil => simp [encodeIncList] at h
    | cons e₂ t₂ =>
      simp only [encodeIncList, List.flatMap_cons, List.cons_append, List.nil_append,
        List.cons.injEq] at h
      have he : e₁ = e₂ := Prod.ext h.1 (Prod.ext (Fin.ext h.2.1) h.2.2.1)
      exact congrArg₂ List.cons he (ih h.2.2.2)

/-- Prefix-free encoding of `Fin n → List (IncEntry n)`. -/
def encodeFinInc {n : ℕ} (f : Fin n → List (IncEntry n)) : List ℕ :=
  (List.finRange n).flatMap fun v ↦ encodeList (encodeIncList (f v))

private theorem length_encodeFinInc_aux {n : ℕ} (vs : List (Fin n))
    (f : Fin n → List (IncEntry n)) :
    (vs.flatMap fun v ↦ encodeList (encodeIncList (f v))).length =
      (vs.map fun v ↦ 3 * (f v).length + 1).sum := by
  induction vs with
  | nil => rfl
  | cons v t ih =>
    simp only [List.flatMap_cons, List.length_append, length_encodeList, length_encodeIncList,
      List.map_cons, List.sum_cons, ih]

/-- Word length of `encodeFinInc f` is `3 * (∑ v, (f v).length) + n`. -/
theorem length_encodeFinInc {n : ℕ} (f : Fin n → List (IncEntry n)) :
    (encodeFinInc f).length = 3 * (∑ v : Fin n, (f v).length) + n := by
  rw [encodeFinInc, length_encodeFinInc_aux, sum_map_finRange, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  simp

private theorem encodeFinInc_aux_inj {n : ℕ} (vs : List (Fin n))
    {f₁ f₂ : Fin n → List (IncEntry n)} {r₁ r₂ : List ℕ}
    (h : (vs.flatMap fun v ↦ encodeList (encodeIncList (f₁ v))) ++ r₁ =
      (vs.flatMap fun v ↦ encodeList (encodeIncList (f₂ v))) ++ r₂) :
    (∀ v ∈ vs, f₁ v = f₂ v) ∧ r₁ = r₂ := by
  induction vs with
  | nil =>
    simp only [List.flatMap_nil, List.nil_append] at h
    exact ⟨fun _ hv ↦ (List.not_mem_nil hv).elim, h⟩
  | cons v t ih =>
    simp only [List.flatMap_cons, List.append_assoc] at h
    obtain ⟨hh, htail⟩ := encodeList_append_inj h
    have hv : f₁ v = f₂ v := encodeIncList_injective hh
    obtain ⟨ht, hr⟩ := ih htail
    refine ⟨fun w hw ↦ ?_, hr⟩
    rcases List.mem_cons.mp hw with rfl | hwt
    · exact hv
    · exact ht w hwt

/-- `encodeFinInc` is prefix-free. -/
theorem encodeFinInc_append_inj {n : ℕ} {f₁ f₂ : Fin n → List (IncEntry n)} {r₁ r₂ : List ℕ}
    (h : encodeFinInc f₁ ++ r₁ = encodeFinInc f₂ ++ r₂) :
    f₁ = f₂ ∧ r₁ = r₂ := by
  obtain ⟨hf, hr⟩ := encodeFinInc_aux_inj (List.finRange n) h
  exact ⟨funext fun v ↦ hf v (List.mem_finRange v), hr⟩

/-- Encoding of `List (IdEdge n)` into `4 * l.length` words. -/
def encodeIdEdgeList {n : ℕ} (l : List (IdEdge n)) : List ℕ :=
  l.flatMap fun e ↦ [e.1.val, e.2.1.val, e.2.2.1, e.2.2.2]

/-- Length of `encodeIdEdgeList l` is `4 * l.length`. -/
@[simp]
theorem length_encodeIdEdgeList {n : ℕ} (l : List (IdEdge n)) :
    (encodeIdEdgeList l).length = 4 * l.length := by
  induction l with
  | nil => rfl
  | cons _ _ ih =>
    simp only [encodeIdEdgeList, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    omega

/-- `encodeIdEdgeList` is injective. -/
theorem encodeIdEdgeList_injective {n : ℕ} : Function.Injective (@encodeIdEdgeList n) := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ h
    cases l₂ with
    | nil => rfl
    | cons _ _ => simp [encodeIdEdgeList] at h
  | cons e₁ t₁ ih =>
    intro l₂ h
    cases l₂ with
    | nil => simp [encodeIdEdgeList] at h
    | cons e₂ t₂ =>
      simp only [encodeIdEdgeList, List.flatMap_cons, List.cons_append, List.nil_append,
        List.cons.injEq] at h
      have he : e₁ = e₂ :=
        Prod.ext (Fin.ext h.1) (Prod.ext (Fin.ext h.2.1) (Prod.ext h.2.2.1 h.2.2.2.1))
      exact congrArg₂ List.cons he (ih h.2.2.2.2)

/-- Encoding of a Hierholzer stack frame `(v, Option (prevV, eid, wt))` into 5 fixed words. -/
def encodeStackFrame {n : ℕ} : Fin n × Option (Fin n × ℕ × ℕ) → List ℕ
  | (v, none) => [v.val, 0, 0, 0, 0]
  | (v, some (p, eid, wt)) => [v.val, 1, p.val, eid, wt]

/-- Encoding of a Hierholzer stack into `5 * st.length` words. -/
def encodeHierStack {n : ℕ} (st : List (Fin n × Option (Fin n × ℕ × ℕ))) : List ℕ :=
  st.flatMap encodeStackFrame

/-- Length of `encodeHierStack st` is `5 * st.length`. -/
@[simp]
theorem length_encodeHierStack {n : ℕ} (st : List (Fin n × Option (Fin n × ℕ × ℕ))) :
    (encodeHierStack st).length = 5 * st.length := by
  induction st with
  | nil => rfl
  | cons f _ ih =>
    rcases f with ⟨v, _ | ⟨p, eid, wt⟩⟩ <;>
      simp only [encodeHierStack, List.flatMap_cons, encodeStackFrame, List.length_append,
        List.length_cons, List.length_nil] at ih ⊢ <;> omega

/-- `encodeHierStack` is injective. -/
theorem encodeHierStack_injective {n : ℕ} : Function.Injective (@encodeHierStack n) := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ h
    cases l₂ with
    | nil => rfl
    | cons f₂ _ =>
      rcases f₂ with ⟨v, _ | ⟨p, eid, wt⟩⟩ <;> simp [encodeHierStack, encodeStackFrame] at h
  | cons f₁ t₁ ih =>
    intro l₂ h
    cases l₂ with
    | nil =>
      rcases f₁ with ⟨v, _ | ⟨p, eid, wt⟩⟩ <;> simp [encodeHierStack, encodeStackFrame] at h
    | cons f₂ t₂ =>
      rcases f₁ with ⟨v₁, _ | ⟨p₁, eid₁, wt₁⟩⟩ <;> rcases f₂ with ⟨v₂, _ | ⟨p₂, eid₂, wt₂⟩⟩ <;>
        simp only [encodeHierStack, List.flatMap_cons, encodeStackFrame, List.cons_append,
          List.nil_append, List.cons.injEq] at h
      · exact congrArg₂ List.cons (Prod.ext (Fin.ext h.1) rfl) (ih h.2.2.2.2.2)
      · exact absurd h.2.1 (by decide)
      · exact absurd h.2.1 (by decide)
      · have hf : (v₁, some (p₁, eid₁, wt₁)) = (v₂, some (p₂, eid₂, wt₂)) :=
          Prod.ext (Fin.ext h.1) (congrArg some (Prod.ext (Fin.ext h.2.2.1)
            (Prod.ext h.2.2.2.1 h.2.2.2.2.1)))
        exact congrArg₂ List.cons hf (ih h.2.2.2.2.2)

/-- Encoding of a list of circuits `List (Fin n × List (IdEdge n))` using length-prefixed
sub-lists. -/
def encodeCircuitList {n : ℕ} (cs : List (Fin n × List (IdEdge n))) : List ℕ :=
  cs.flatMap fun c ↦ c.1.val :: encodeList (encodeIdEdgeList c.2)

/-- Word length of `encodeCircuitList cs`. -/
theorem length_encodeCircuitList {n : ℕ} (cs : List (Fin n × List (IdEdge n))) :
    (encodeCircuitList cs).length =
      4 * (cs.map fun c ↦ c.2.length).sum + 2 * cs.length := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    simp only [encodeCircuitList, List.flatMap_cons, List.length_append, List.length_cons,
      length_encodeList, length_encodeIdEdgeList, List.map_cons, List.sum_cons] at ih ⊢
    omega

/-- `encodeCircuitList` is injective. -/
theorem encodeCircuitList_injective {n : ℕ} : Function.Injective (@encodeCircuitList n) := by
  intro cs₁
  induction cs₁ with
  | nil =>
    intro cs₂ h
    cases cs₂ with
    | nil => rfl
    | cons _ _ =>
      simp only [encodeCircuitList, List.flatMap_nil, List.flatMap_cons, List.cons_append] at h
      cases h
  | cons c₁ t₁ ih =>
    intro cs₂ h
    cases cs₂ with
    | nil =>
      simp only [encodeCircuitList, List.flatMap_nil, List.flatMap_cons, List.cons_append] at h
      cases h
    | cons c₂ t₂ =>
      simp only [encodeCircuitList, List.flatMap_cons, List.cons_append, List.cons.injEq] at h
      obtain ⟨hv, hrest⟩ := h
      obtain ⟨hce, htail⟩ := encodeList_append_inj hrest
      have hc : c₁ = c₂ := Prod.ext (Fin.ext hv) (encodeIdEdgeList_injective hce)
      exact congrArg₂ List.cons hc (ih htail)

end WeightedEdges

/-! ### 2. Section 3.3 Virtual-Edge Compression and Expansion -/

section VirtualEdges

/-- Virtual-edge compression of multiplicity `c` between `u` and `v` (`main.tex` Section 3.3):
- `c = 0`: no edges;
- `c` odd: `1` virtual edge `(u, v, c)` of odd weight `c`;
- `c > 0` even: `2` virtual edges `(u, v, 1)` and `(u, v, c - 1)`, both of odd weight. -/
def compressMult {n : ℕ} (u v : Fin n) (c : ℕ) : List (WeightedEdge n) :=
  if c = 0 then []
  else if c % 2 = 1 then [(u, v, c)]
  else [(u, v, 1), (u, v, c - 1)]

/-- `compressMult` produces at most `2` virtual edges. -/
theorem length_compressMult_le {n : ℕ} (u v : Fin n) (c : ℕ) :
    (compressMult u v c).length ≤ 2 := by
  simp only [compressMult]
  split_ifs <;> simp

/-- Every virtual edge produced by `compressMult u v c` connects `(u, v)` and has positive odd
weight. -/
theorem mem_compressMult {n : ℕ} (u v : Fin n) (c : ℕ) {e : WeightedEdge n}
    (he : e ∈ compressMult u v c) :
    e.1 = u ∧ e.2.1 = v ∧ Odd e.2.2 ∧ 0 < e.2.2 := by
  simp only [compressMult] at he
  split_ifs at he with h0 hodd
  · exact (List.not_mem_nil he).elim
  · rw [List.mem_singleton] at he; subst he
    dsimp only; exact ⟨rfl, rfl, Nat.odd_iff.mpr hodd, by omega⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨rfl, rfl, Nat.odd_iff.mpr rfl, Nat.zero_lt_one⟩
    · dsimp only; exact ⟨rfl, rfl, Nat.odd_iff.mpr (by omega), by omega⟩

/-- Total weight of `compressMult u v c` equals `c`. -/
theorem sum_weight_compressMult {n : ℕ} (u v : Fin n) (c : ℕ) :
    ((compressMult u v c).map fun e ↦ e.2.2).sum = c := by
  simp only [compressMult]
  split_ifs with h0 hodd
  · simp [h0]
  · simp
  · simp; omega

/-- Unweighted length of `compressMult u v c` has the same parity as `c`. -/
theorem length_compressMult_mod_two {n : ℕ} (u v : Fin n) (c : ℕ) :
    (compressMult u v c).length % 2 = c % 2 := by
  simp only [compressMult]
  split_ifs with h0 hodd <;> simp <;> omega

/-- Back-and-forth expansion of an oriented virtual edge `(u, v, w)` (`main.tex` Section 3.3):
a self-loop expands to `w` copies of `(u, u)`, while a non-loop with odd weight `w = 2k + 1`
expands to `(u, v)` followed by `k` alternating pairs `[(v, u), (u, v)]`. -/
def expandEdge {n : ℕ} (u v : Fin n) (w : ℕ) : List (Fin n × Fin n) :=
  if u = v then List.replicate w (u, u)
  else if w = 0 then []
  else (u, v) :: (List.replicate (w / 2) [(v, u), (u, v)]).flatten

private theorem isValidWalk_replicate_loop {n : ℕ} (u : Fin n) (k : ℕ) :
    IsValidWalk (List.replicate k (u, u)) u u := by
  induction k with
  | zero => exact IsValidWalk.nil u
  | succ k ih => exact IsValidWalk.cons ih

private theorem isValidWalk_alt_pairs {n : ℕ} (u v : Fin n) (k : ℕ) :
    IsValidWalk (List.replicate k [(v, u), (u, v)]).flatten v v := by
  induction k with
  | zero => exact IsValidWalk.nil v
  | succ k ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.cons_append, List.nil_append]
    exact IsValidWalk.cons (IsValidWalk.cons ih)

/-- For odd weight `w`, `expandEdge u v w` is a valid walk from `u` to `v`. -/
theorem isValidWalk_expandEdge {n : ℕ} (u v : Fin n) {w : ℕ} (hw : Odd w) :
    IsValidWalk (expandEdge u v w) u v := by
  simp only [expandEdge]
  split_ifs with huv h0
  · subst huv; exact isValidWalk_replicate_loop u w
  · rw [Nat.odd_iff] at hw; omega
  · exact IsValidWalk.cons (isValidWalk_alt_pairs u v (w / 2))

/-- Self-loop evaluation of `expandEdge`. -/
theorem expandEdge_self {n : ℕ} (u : Fin n) (w : ℕ) :
    expandEdge u u w = List.replicate w (u, u) := by
  simp [expandEdge]

/-- Non-loop odd-weight evaluation of `expandEdge`. -/
theorem expandEdge_odd_ne {n : ℕ} {u v : Fin n} (huv : u ≠ v) (q : ℕ) :
    expandEdge u v (2 * q + 1) =
      (u, v) :: (List.replicate q [(v, u), (u, v)]).flatten := by
  simp only [expandEdge, ite_eq_right huv, show 2 * q + 1 ≠ 0 by omega, ↓reduceIte,
    show (2 * q + 1) / 2 = q by omega]

private theorem length_alt_pairs {n : ℕ} (u v : Fin n) (k : ℕ) :
    (List.replicate k [(v, u), (u, v)]).flatten.length = 2 * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.length_append, List.length_cons,
      List.length_nil, ih]
    omega

/-- For odd weight `w`, `expandEdge u v w` has exact length `w`. -/
theorem length_expandEdge {n : ℕ} (u v : Fin n) {w : ℕ} (hw : Odd w) :
    (expandEdge u v w).length = w := by
  rw [Nat.odd_iff] at hw
  simp only [expandEdge]
  split_ifs with huv h0
  · simp
  · omega
  · simp only [List.length_cons, length_alt_pairs]; omega

private theorem edgeCount_replicate_loop {n : ℕ} (u x y : Fin n) (k : ℕ) :
    edgeCount (List.replicate k (u, u)) x y = if s(x, y) = s(u, u) then k else 0 := by
  induction k with
  | zero => simp [edgeCount_nil]
  | succ k ih =>
    rw [List.replicate_succ, edgeCount_cons, ih]
    by_cases h : s(x, y) = s(u, u)
    · simp only [h, ↓reduceIte]
    · simp only [h, Ne.symm h, ↓reduceIte, add_zero]

private theorem edgeCount_alt_pairs {n : ℕ} (u v x y : Fin n) (k : ℕ) :
    edgeCount (List.replicate k [(v, u), (u, v)]).flatten x y =
      if s(x, y) = s(u, v) then 2 * k else 0 := by
  induction k with
  | zero => simp [edgeCount_nil]
  | succ k ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.cons_append, List.nil_append,
      edgeCount_cons, ih]
    by_cases h : s(x, y) = s(u, v)
    · simp only [h, Sym2.eq_swap, ↓reduceIte]; omega
    · have h1 : s(v, u) ≠ s(x, y) := by rw [Sym2.eq_swap]; exact Ne.symm h
      simp only [h, Ne.symm h, h1, ↓reduceIte, add_zero]

/-- For odd weight `w`, `expandEdge u v w` contributes exactly `w` edges to `s(u, v)` and `0` to
all other unordered pairs. -/
theorem edgeCount_expandEdge {n : ℕ} (u v x y : Fin n) {w : ℕ} (hw : Odd w) :
    edgeCount (expandEdge u v w) x y = if s(x, y) = s(u, v) then w else 0 := by
  rw [Nat.odd_iff] at hw
  by_cases huv : u = v
  · subst huv; rw [expandEdge_self]; exact edgeCount_replicate_loop u x y w
  · have h0 : w ≠ 0 := by omega
    simp only [expandEdge, huv, h0, ↓reduceIte, edgeCount_cons, edgeCount_alt_pairs]
    by_cases h : s(x, y) = s(u, v)
    · simp only [h, ↓reduceIte]; omega
    · simp only [h, Ne.symm h, ↓reduceIte, add_zero]

/-- Expand a list of weighted oriented edges into plain oriented edges (`main.tex` Section 3.3). -/
def expandWeightedWalk {n : ℕ} (l : List (WeightedEdge n)) : List (Fin n × Fin n) :=
  l.flatMap fun e ↦ expandEdge e.1 e.2.1 e.2.2

/-- `expandWeightedWalk` on `[]`. -/
@[simp]
theorem expandWeightedWalk_nil {n : ℕ} :
    expandWeightedWalk ([] : List (WeightedEdge n)) = [] := by rfl

/-- `expandWeightedWalk` on a cons step. -/
@[simp]
theorem expandWeightedWalk_cons {n : ℕ} (e : WeightedEdge n) (l : List (WeightedEdge n)) :
    expandWeightedWalk (e :: l) = expandEdge e.1 e.2.1 e.2.2 ++ expandWeightedWalk l := by rfl

/-- `expandWeightedWalk` distributes over append. -/
@[simp]
theorem expandWeightedWalk_append {n : ℕ} (l₁ l₂ : List (WeightedEdge n)) :
    expandWeightedWalk (l₁ ++ l₂) = expandWeightedWalk l₁ ++ expandWeightedWalk l₂ :=
  List.flatMap_append

/-- Expanding an odd-weight valid walk yields a valid walk with the same endpoints. -/
theorem isValidWalk_expandWeightedWalk {n : ℕ} {l : List (WeightedEdge n)} {s t : Fin n}
    (hw : IsValidWalk (stripWeights l) s t) (hodd : ∀ e ∈ l, Odd e.2.2) :
    IsValidWalk (expandWeightedWalk l) s t := by
  induction l generalizing s with
  | nil =>
    rw [stripWeights_nil] at hw
    cases hw
    exact IsValidWalk.nil _
  | cons e rest ih =>
    rcases e with ⟨a, b, w⟩
    rw [stripWeights_cons] at hw
    cases hw with
    | cons hwRest =>
      rw [expandWeightedWalk_cons]
      have h1 : IsValidWalk (expandEdge a b w) a b :=
        isValidWalk_expandEdge a b (hodd (a, b, w) List.mem_cons_self)
      exact h1.append (ih hwRest fun x hx ↦ hodd x (List.mem_cons_of_mem _ hx))

/-- Exact total length of `expandWeightedWalk l` when every edge has odd weight. -/
theorem length_expandWeightedWalk {n : ℕ} {l : List (WeightedEdge n)}
    (hodd : ∀ e ∈ l, Odd e.2.2) :
    (expandWeightedWalk l).length = (l.map fun e ↦ e.2.2).sum := by
  induction l with
  | nil => rfl
  | cons e rest ih =>
    rcases e with ⟨a, b, w⟩
    rw [expandWeightedWalk_cons, List.length_append,
      length_expandEdge a b (hodd (a, b, w) List.mem_cons_self),
      ih (fun x hx ↦ hodd x (List.mem_cons_of_mem _ hx)), List.map_cons, List.sum_cons]

/-- Total weight of edges in `l` with unordered endpoints `s(x, y)`. -/
def weightedEdgeCount {n : ℕ} (l : List (WeightedEdge n)) (x y : Fin n) : ℕ :=
  ((l.filter fun e ↦ decide (s(e.1, e.2.1) = s(x, y))).map fun e ↦ e.2.2).sum

/-- `weightedEdgeCount` on `[]`. -/
@[simp]
theorem weightedEdgeCount_nil {n : ℕ} (x y : Fin n) :
    weightedEdgeCount ([] : List (WeightedEdge n)) x y = 0 := by rfl

/-- `weightedEdgeCount` on a cons step. -/
@[simp]
theorem weightedEdgeCount_cons {n : ℕ} (e : WeightedEdge n) (l : List (WeightedEdge n))
    (x y : Fin n) :
    weightedEdgeCount (e :: l) x y =
      (if s(e.1, e.2.1) = s(x, y) then e.2.2 else 0) + weightedEdgeCount l x y := by
  simp only [weightedEdgeCount, List.filter_cons]
  by_cases h : s(e.1, e.2.1) = s(x, y)
  · simp [h]
  · simp [h]

/-- `weightedEdgeCount` distributes over append. -/
@[simp]
theorem weightedEdgeCount_append {n : ℕ} (l₁ l₂ : List (WeightedEdge n)) (x y : Fin n) :
    weightedEdgeCount (l₁ ++ l₂) x y =
      weightedEdgeCount l₁ x y + weightedEdgeCount l₂ x y := by
  induction l₁ with
  | nil => simp
  | cons e t ih =>
    rw [List.cons_append, weightedEdgeCount_cons, weightedEdgeCount_cons, ih]
    omega

/-- `edgeCount` of `expandWeightedWalk l` equals `weightedEdgeCount l` whenever all weights are
odd. -/
theorem edgeCount_expandWeightedWalk {n : ℕ} {l : List (WeightedEdge n)}
    (hodd : ∀ e ∈ l, Odd e.2.2) (x y : Fin n) :
    edgeCount (expandWeightedWalk l) x y = weightedEdgeCount l x y := by
  induction l with
  | nil => simp [weightedEdgeCount]
  | cons e rest ih =>
    rcases e with ⟨a, b, w⟩
    rw [expandWeightedWalk_cons, edgeCount_append, weightedEdgeCount_cons,
      edgeCount_expandEdge a b x y (hodd (a, b, w) List.mem_cons_self),
      ih (fun z hz ↦ hodd z (List.mem_cons_of_mem _ hz))]
    by_cases h : s(a, b) = s(x, y)
    · rw [ite_eq_left h.symm, ite_eq_left h]
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h]

/-- Expanding an odd-weight edge preserves vertex degree modulo `2`. -/
theorem edgeListDegree_expandEdge_mod_two {n : ℕ} (u v z : Fin n) {w : ℕ} (hw : Odd w) :
    edgeListDegree (expandEdge u v w) z % 2 = edgeListDegree [(u, v)] z % 2 := by
  have hwalk := isValidWalk_expandEdge u v hw
  have h1 := hwalk.edgeListDegree_mod_two z
  have h2 :=
    (IsValidWalk.cons (IsValidWalk.nil v) : IsValidWalk [(u, v)] u v).edgeListDegree_mod_two z
  rw [h1, h2]

/-- Expanding an odd-weight edge list preserves vertex degree modulo `2`. -/
theorem edgeListDegree_expandWeightedWalk_mod_two {n : ℕ} {l : List (WeightedEdge n)}
    (hodd : ∀ e ∈ l, Odd e.2.2) (z : Fin n) :
    edgeListDegree (expandWeightedWalk l) z % 2 = edgeListDegree (stripWeights l) z % 2 := by
  induction l with
  | nil => simp
  | cons e rest ih =>
    rcases e with ⟨a, b, w⟩
    rw [expandWeightedWalk_cons, edgeListDegree_append, stripWeights_cons,
      show (a, b) :: stripWeights rest = [(a, b)] ++ stripWeights rest from rfl,
      edgeListDegree_append]
    have h1 := edgeListDegree_expandEdge_mod_two a b z (hodd (a, b, w) List.mem_cons_self)
    have h2 := ih fun x hx ↦ hodd x (List.mem_cons_of_mem _ hx)
    rw [Nat.add_mod, h1, h2, ← Nat.add_mod]

/-- Even-degree equivalence between an odd-weight virtual edge list and its unweighted skeleton. -/
theorem even_edgeListDegree_expand_iff {n : ℕ} {l : List (WeightedEdge n)}
    (hodd : ∀ e ∈ l, Odd e.2.2) (z : Fin n) :
    Even (edgeListDegree (expandWeightedWalk l) z) ↔
      Even (edgeListDegree (stripWeights l) z) := by
  rw [Nat.even_iff, Nat.even_iff, edgeListDegree_expandWeightedWalk_mod_two hodd z]

/-- The starting vertex of any walk belongs to `walkVertices`. -/
theorem mem_walkVertices_self {n : ℕ} (s : Fin n) (w : List (Fin n × Fin n)) :
    s ∈ walkVertices s w := by
  cases w with
  | nil => rw [walkVertices_nil]; exact List.mem_singleton_self s
  | cons e _ => rcases e with ⟨a, b⟩; rw [walkVertices_cons]; exact List.mem_cons_self

/-- Every vertex in `walkVertices s w` of a valid walk is either `s` or the target `e.2` of some
edge `e ∈ w`. -/
theorem mem_walkVertices_imp_eq_or_snd {n : ℕ} {w : List (Fin n × Fin n)} {s t u : Fin n}
    (hw : IsValidWalk w s t) (hu : u ∈ walkVertices s w) :
    u = s ∨ ∃ e ∈ w, e.2 = u := by
  induction hw with
  | nil v =>
    rw [walkVertices_nil, List.mem_singleton] at hu
    exact Or.inl hu
  | @cons a b c rest hwRest ih =>
    rw [walkVertices_cons, List.mem_cons] at hu
    rcases hu with rfl | hu'
    · exact Or.inl rfl
    · rcases ih hu' with hEq | ⟨e, he, h2⟩
      · exact Or.inr ⟨(a, b), List.mem_cons_self, hEq.symm⟩
      · exact Or.inr ⟨e, List.mem_cons_of_mem _ he, h2⟩

/-- Every vertex in `walkVertices s w` of a non-empty valid walk is an endpoint of some edge
`e ∈ w`. -/
theorem mem_walkVertices_imp_endpoint {n : ℕ} {w : List (Fin n × Fin n)} {s t u : Fin n}
    (hw : IsValidWalk w s t) (hne : w ≠ []) (hu : u ∈ walkVertices s w) :
    ∃ e ∈ w, e.1 = u ∨ e.2 = u := by
  cases hw with
  | nil => exact (hne rfl).elim
  | @cons _ b c rest hwRest =>
    rcases mem_walkVertices_imp_eq_or_snd (IsValidWalk.cons hwRest) hu with hEq | ⟨e, he, h2⟩
    · exact ⟨(s, b), List.mem_cons_self, Or.inl hEq.symm⟩
    · exact ⟨e, he, Or.inr h2⟩

/-- Both endpoints of any edge `e ∈ w` of a valid walk lie in `walkVertices s w`. -/
theorem endpoints_mem_walkVertices {n : ℕ} {w : List (Fin n × Fin n)} {s t : Fin n}
    (hw : IsValidWalk w s t) {e : Fin n × Fin n} (he : e ∈ w) :
    e.1 ∈ walkVertices s w ∧ e.2 ∈ walkVertices s w := by
  induction hw with
  | nil _ => exact (List.not_mem_nil he).elim
  | @cons a b c rest hwRest ih =>
    rw [walkVertices_cons]
    rcases List.mem_cons.mp he with rfl | he'
    · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ (mem_walkVertices_self b rest)⟩
    · obtain ⟨h1, h2⟩ := ih he'
      exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩

/-- The terminal vertex `t` of a valid walk from `s` to `t` belongs to `walkVertices s w`. -/
theorem target_mem_walkVertices {n : ℕ} {w : List (Fin n × Fin n)} {s t : Fin n}
    (hw : IsValidWalk w s t) :
    t ∈ walkVertices s w := by
  induction hw with
  | nil v => rw [walkVertices_nil]; exact List.mem_singleton_self v
  | @cons a b c rest _ ih => rw [walkVertices_cons]; exact List.mem_cons_of_mem _ ih

/-- Membership in `walkVertices` of an appended valid walk. -/
theorem mem_walkVertices_append {n : ℕ} {w₁ w₂ : List (Fin n × Fin n)} {s m u : Fin n}
    (hw₁ : IsValidWalk w₁ s m) :
    u ∈ walkVertices s (w₁ ++ w₂) ↔ u ∈ walkVertices s w₁ ∨ u ∈ walkVertices m w₂ := by
  induction hw₁ with
  | nil v =>
    simp only [List.nil_append, walkVertices_nil, List.mem_singleton]
    exact ⟨fun h ↦ Or.inr h, fun h ↦ h.elim (fun hEq ↦ hEq ▸ mem_walkVertices_self v w₂) id⟩
  | @cons a b c rest _ ih =>
    simp only [List.cons_append, walkVertices_cons, List.mem_cons, ih, or_assoc]

end VirtualEdges

end Papers.arxiv_2608_19081
