module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Korsky, "Long Lattice Paths with No
   Three Collinear Vertices", arXiv:2608.07906, https://arxiv.org/abs/2608.07906. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.List.OfFn
import Mathlib.Tactic

/-!
# Standard-Basis Paths, 3-Free Words, and Periodic Reduction

This module formalizes Section 1 (standard-basis path setup and $L(d)$) and Section 2 (words,
Parikh-vector averages, bad pairs, marked 3-free words, the seed construction, and the periodic
reduction) of Samuel Korsky's *Long Lattice Paths with No Three Collinear Vertices*
(`arXiv:2608.07906`).

## Main declarations

- `StandardBasisPath`, `StandardBasisPath.realVertex`, `StandardBasisPath.realVertexSet`,
  `HasNoCollinearTriple`, `maxThreeFreePathLength`, `log2Log2ENat`, `le_log2Log2ENat_of_le`:
  standard-basis paths in $\mathbb{Z}^d$, collinearity-freeness, the extremal length
  $L(d) \in \mathbb{N} \cup \{\infty\}$, and the iterated base-2 logarithm $\log_2 \log_2 L(d)$.
- `prefixCount`, `intervalCount`, `intervalCount_eq_prefixCount_sub`, `intervalAvg`, `IsBadPair`,
  `IsThreeFree`, `isBadPair_iff_intervalAvg`, `isThreeFree_take`,
  `isThreeFree_map_of_injective`, `IsBadPair.map`: prefix and interval letter counts, normalized
  Parikh averages, bad pairs, and 3-free words.
- `pathOfWord`, `wordOfPath`, `standardBasisPathEquiv`, `hasNoCollinearTriple_pathOfWord_iff`,
  `isThreeFree_wordOfPath_iff`, `natCast_le_maxThreeFreePathLength_of_exists_threeFree`,
  `exists_threeFree_of_natCast_le_maxThreeFreePathLength`: equivalence between 3-free words over
  `Fin d` and collinearity-free standard-basis paths in $\mathbb{Z}^d$.
- `periodicWord`, `infIntervalCount`, `IsInfBadPair`, `isInfBadPair_periodicWord_iff`,
  `isBadPair_ofFn_iff`, `infIntervalCount_periodicWord_mul`, `IsInfBadPair.map`: periodic
  extensions with a separator letter and the exact periodic reduction lemma.
- `IsMarkedThreeFree`, `exists_markedThreeFree_half`: marked 3-free words and the density-$1/2$
  seed construction of arbitrary length.

## Source correspondence

- Section 1 (`Lattice.tex`, lines 57–85): `StandardBasisPath`, `HasNoCollinearTriple`,
  `maxThreeFreePathLength`, `log2Log2ENat`.
- Section 2 (`Lattice.tex`, lines 100–202):
  - Equations `(eq:path-from-steps)`, `(eq:average-increment)`, `(eq:bad-pair)`: `prefixCount`,
    `intervalCount`, `intervalAvg`, `IsBadPair`, `IsThreeFree`, `isBadPair_iff_intervalAvg`,
    `hasNoCollinearTriple_pathOfWord_iff`, `isThreeFree_wordOfPath_iff`.
  - Definition `(def:marked-word)` and Proposition `(prop:seed)`: `IsMarkedThreeFree`,
    `exists_markedThreeFree_half`.
  - Lemma `(lem:periodic-reduction)`: `periodicWord`, `infIntervalCount`, `IsInfBadPair`,
    `isInfBadPair_periodicWord_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_07906

/-! ### Standard-basis paths and $L(d)$ -/

/-- A standard-basis path in $\mathbb{Z}^d$ of length $n$ is a sequence of $n + 1$ lattice
points whose successive increments are standard basis vectors $e_i$. -/
@[ext]
structure StandardBasisPath (d n : ℕ) where
  /-- The sequence of vertices $P_0, \ldots, P_n \in \mathbb{Z}^d$. -/
  vertex : Fin (n + 1) → (Fin d → ℤ)
  /-- Each increment $P_{t+1} - P_t$ is a standard basis vector $e_i$. -/
  step : ∀ t : Fin n, ∃ i : Fin d, vertex t.succ - vertex t.castSucc = Pi.single i 1

/-- The $t$-th vertex of a standard-basis path embedded into $\mathbb{R}^d$. -/
def StandardBasisPath.realVertex {d n : ℕ} (P : StandardBasisPath d n) (t : Fin (n + 1)) :
    Fin d → ℝ :=
  fun i => (P.vertex t i : ℝ)

@[simp, grind =]
theorem StandardBasisPath.realVertex_apply {d n : ℕ} (P : StandardBasisPath d n)
    (t : Fin (n + 1)) (i : Fin d) :
    P.realVertex t i = (P.vertex t i : ℝ) :=
  rfl

/-- The set of vertices of a standard-basis path in $\mathbb{R}^d$. -/
def StandardBasisPath.realVertexSet {d n : ℕ} (P : StandardBasisPath d n) : Set (Fin d → ℝ) :=
  Set.range P.realVertex

/-- Definitional expansion of `StandardBasisPath.realVertexSet`. -/
theorem StandardBasisPath.realVertexSet_def {d n : ℕ} (P : StandardBasisPath d n) :
    P.realVertexSet = Set.range P.realVertex :=
  rfl

/-- A set in $\mathbb{R}^d$ has no collinear triple if no three pairwise distinct points in it are
collinear over $\mathbb{R}$. -/
def HasNoCollinearTriple {d : ℕ} (S : Set (Fin d → ℝ)) : Prop :=
  ∀ ⦃a b c : Fin d → ℝ⦄, a ∈ S → b ∈ S → c ∈ S → a ≠ b → b ≠ c → a ≠ c →
    ¬ Collinear ℝ ({a, b, c} : Set (Fin d → ℝ))

/-- Definitional expansion of `HasNoCollinearTriple`. -/
theorem hasNoCollinearTriple_def {d : ℕ} (S : Set (Fin d → ℝ)) :
    HasNoCollinearTriple S ↔
      ∀ ⦃a b c : Fin d → ℝ⦄, a ∈ S → b ∈ S → c ∈ S → a ≠ b → b ≠ c → a ≠ c →
        ¬ Collinear ℝ ({a, b, c} : Set (Fin d → ℝ)) :=
  Iff.rfl

/-- The supremum $L(d) \in \mathbb{N} \cup \{\infty\}$ of lengths of standard-basis paths in
$\mathbb{Z}^d$ whose vertex sets contain no collinear triple. -/
noncomputable def maxThreeFreePathLength (d : ℕ) : ENat :=
  ⨆ (n : ℕ) (_ : ∃ P : StandardBasisPath d n, HasNoCollinearTriple P.realVertexSet), (n : ENat)

/-- Definitional expansion of `maxThreeFreePathLength`. -/
theorem maxThreeFreePathLength_def (d : ℕ) :
    maxThreeFreePathLength d =
      ⨆ (n : ℕ) (_ : ∃ P : StandardBasisPath d n, HasNoCollinearTriple P.realVertexSet),
        (n : ENat) :=
  rfl

/-- Iterated base-2 logarithm $\log_2 \log_2 x$ on $\mathbb{N} \cup \{\infty\}$, sending
$\infty$ to $+\infty$. -/
noncomputable def log2Log2ENat : ENat → EReal
  | ⊤ => ⊤
  | (n : ℕ) => ((Real.logb 2 (Real.logb 2 n) : ℝ) : EReal)

@[simp, grind =]
theorem log2Log2ENat_top : log2Log2ENat ⊤ = ⊤ :=
  rfl

@[simp, grind =]
theorem log2Log2ENat_natCast (n : ℕ) :
    log2Log2ENat (n : ENat) = ((Real.logb 2 (Real.logb 2 n) : ℝ) : EReal) :=
  rfl

/-- Monotonicity lower bound for `log2Log2ENat`: if `2 ≤ N ≤ m` and `r ≤ log₂(log₂ N)`, then
`(r : EReal) ≤ log2Log2ENat m`. -/
lemma le_log2Log2ENat_of_le {N : ℕ} (hN : 2 ≤ N) {m : ENat} (hm : (N : ENat) ≤ m) {r : ℝ}
    (hr : r ≤ Real.logb 2 (Real.logb 2 N)) : (r : EReal) ≤ log2Log2ENat m := by
  cases m with
  | top => simp
  | coe m =>
    have hNm : N ≤ m := ENat.natCast_le_natCast.mp hm
    have h1N : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
    have hlogN_pos : 0 < Real.logb 2 (N : ℝ) := Real.logb_pos (by norm_num) h1N
    have hNmR : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hNm
    have hlog1 : Real.logb 2 (N : ℝ) ≤ Real.logb 2 (m : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by linarith) hNmR
    have hlog2 : Real.logb 2 (Real.logb 2 (N : ℝ)) ≤ Real.logb 2 (Real.logb 2 (m : ℝ)) :=
      Real.logb_le_logb_of_le (by norm_num) hlogN_pos hlog1
    simpa [log2Log2ENat] using EReal.coe_le_coe (hr.trans hlog2)

/-! ### Word Parikh vectors, bad pairs, and 3-freeness -/

/-- The prefix count $|X_{1..t}|_c$ of occurrences of `c` in the first `t` letters of `X`. -/
def prefixCount {α : Type*} [DecidableEq α] (X : List α) (t : ℕ) (c : α) : ℕ :=
  (X.take t).count c

@[simp, grind =]
theorem prefixCount_def {α : Type*} [DecidableEq α] (X : List α) (t : ℕ) (c : α) :
    prefixCount X t c = (X.take t).count c :=
  rfl

/-- The interval count of occurrences of `c` in positions $[a, b)$ (0-indexed) of `X`. -/
def intervalCount {α : Type*} [DecidableEq α] (X : List α) (a b : ℕ) (c : α) : ℕ :=
  ((X.drop a).take (b - a)).count c

@[simp, grind =]
theorem intervalCount_def {α : Type*} [DecidableEq α] (X : List α) (a b : ℕ) (c : α) :
    intervalCount X a b c = ((X.drop a).take (b - a)).count c :=
  rfl

/-- For `a ≤ b`, the prefix count at `a` plus the interval count on `[a, b)` equals the prefix
count at `b`. -/
lemma prefixCount_add_intervalCount {α : Type*} [DecidableEq α] (X : List α) {a b : ℕ}
    (hab : a ≤ b) (c : α) :
    prefixCount X a c + intervalCount X a b c = prefixCount X b c := by
  have htake : X.take b = X.take a ++ (X.drop a).take (b - a) := by
    have hadd : a + (b - a) = b := Nat.add_sub_of_le hab
    conv_lhs => rw [← hadd, List.take_add]
  simp only [prefixCount, intervalCount, htake, List.count_append]

/-- For `a ≤ b`, the interval count on `[a, b)` is the difference of prefix counts at `b` and
`a`. -/
lemma intervalCount_eq_prefixCount_sub {α : Type*} [DecidableEq α] (X : List α) {a b : ℕ}
    (hab : a ≤ b) (c : α) :
    intervalCount X a b c = prefixCount X b c - prefixCount X a c := by
  have h := prefixCount_add_intervalCount X hab c
  omega

/-- The normalized letter-frequency vector $\mathrm{av}_X([a+1, b])$ on `[a, b)`. -/
noncomputable def intervalAvg {α : Type*} [DecidableEq α] (X : List α) (a b : ℕ) (c : α) : ℝ :=
  (intervalCount X a b c : ℝ) / ((b - a : ℕ) : ℝ)

@[simp, grind =]
theorem intervalAvg_def {α : Type*} [DecidableEq α] (X : List α) (a b : ℕ) (c : α) :
    intervalAvg X a b c = (intervalCount X a b c : ℝ) / ((b - a : ℕ) : ℝ) :=
  rfl

/-- Adjacent nonempty intervals `[i, j)` and `[j, k)` form a bad pair in `X` when their
normalized letter-count vectors coincide. -/
def IsBadPair {α : Type*} [DecidableEq α] (X : List α) (i j k : ℕ) : Prop :=
  i < j ∧ j < k ∧ k ≤ X.length ∧
    ∀ c : α, (k - j) * intervalCount X i j c = (j - i) * intervalCount X j k c

/-- Definitional expansion of `IsBadPair`. -/
theorem isBadPair_def {α : Type*} [DecidableEq α] (X : List α) (i j k : ℕ) :
    IsBadPair X i j k ↔
      i < j ∧ j < k ∧ k ≤ X.length ∧
        ∀ c : α, (k - j) * intervalCount X i j c = (j - i) * intervalCount X j k c :=
  Iff.rfl

/-- Characterization of bad pairs in terms of equality of `intervalAvg`. -/
theorem isBadPair_iff_intervalAvg {α : Type*} [DecidableEq α] (X : List α) (i j k : ℕ) :
    IsBadPair X i j k ↔ i < j ∧ j < k ∧ k ≤ X.length ∧ intervalAvg X i j = intervalAvg X j k := by
  constructor
  · rintro ⟨hij, hjk, hk, h⟩
    refine ⟨hij, hjk, hk, ?_⟩
    ext c
    simp only [intervalAvg]
    have hji_ne : ((j - i : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.sub_pos_of_lt hij).ne'
    have hkj_ne : ((k - j : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.sub_pos_of_lt hjk).ne'
    rw [div_eq_div_iff hji_ne hkj_ne]
    have hc := congrArg (Nat.cast (R := ℝ)) (h c)
    push_cast [hij.le, hjk.le] at hc ⊢
    linarith
  · rintro ⟨hij, hjk, hk, h⟩
    refine ⟨hij, hjk, hk, fun c => ?_⟩
    have hc := congrFun h c
    simp only [intervalAvg] at hc
    have hji_ne : ((j - i : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.sub_pos_of_lt hij).ne'
    have hkj_ne : ((k - j : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.sub_pos_of_lt hjk).ne'
    rw [div_eq_div_iff hji_ne hkj_ne] at hc
    have hc_nat : (((k - j) * intervalCount X i j c : ℕ) : ℝ) =
        (((j - i) * intervalCount X j k c : ℕ) : ℝ) := by
      push_cast [hij.le, hjk.le] at hc ⊢
      linarith
    exact Nat.cast_injective hc_nat

/-- A word is 3-free if it contains no bad pair. -/
def IsThreeFree {α : Type*} [DecidableEq α] (X : List α) : Prop :=
  ∀ i j k : ℕ, ¬ IsBadPair X i j k

/-- Definitional expansion of `IsThreeFree`. -/
theorem isThreeFree_def {α : Type*} [DecidableEq α] (X : List α) :
    IsThreeFree X ↔ ∀ i j k : ℕ, ¬ IsBadPair X i j k :=
  Iff.rfl

private lemma intervalCount_take_of_le {α : Type*} [DecidableEq α] (X : List α) {n a b : ℕ}
    (hb : b ≤ n) (c : α) :
    intervalCount (X.take n) a b c = intervalCount X a b c := by
  simp only [intervalCount, List.drop_take, List.take_take]
  have hmin : min (b - a) (n - a) = b - a := min_eq_left (Nat.sub_le_sub_right hb a)
  rw [hmin]

/-- Every prefix of a 3-free word is 3-free. -/
theorem isThreeFree_take {α : Type*} [DecidableEq α] {X : List α} (hX : IsThreeFree X) (n : ℕ) :
    IsThreeFree (X.take n) := by
  intro i j k ⟨hij, hjk, hk, h⟩
  have hkn : k ≤ n := hk.trans (List.length_take_le n X)
  have hkX : k ≤ X.length := hk.trans (by simp)
  apply hX i j k
  refine ⟨hij, hjk, hkX, fun c => ?_⟩
  have hij_le : j ≤ n := hjk.le.trans hkn
  have hc := h c
  rwa [intervalCount_take_of_le X hij_le c, intervalCount_take_of_le X hkn c] at hc

private lemma count_map_eq_sum_of_subset {α β : Type*} [DecidableEq α] [DecidableEq β]
    (l : List α) (f : α → β) (d : β) (S : Finset α) (hS : l.toFinset ⊆ S) :
    (l.map f).count d = ∑ c ∈ S.filter (fun c => f c = d), l.count c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : a ∈ S := hS (by simp)
    have hl : l.toFinset ⊆ S := fun x hx => hS (by simp [List.mem_toFinset.mp hx])
    rw [List.map_cons, List.count_cons, ih hl]
    simp_rw [List.count_cons, Finset.sum_add_distrib]
    congr 1
    by_cases hfa : f a = d
    · have ha_mem : a ∈ S.filter (fun c => f c = d) := Finset.mem_filter.mpr ⟨ha, hfa⟩
      rw [beq_iff_eq.mpr hfa]
      symm
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb
        simp [beq_false_of_ne (Ne.symm hb)]
      · intro h
        exact False.elim (h ha_mem)
    · have hne : (f a == d) = false := beq_false_of_ne hfa
      rw [hne]
      symm
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Finset.sum_eq_zero]
      intro c hc
      have hfc : f c = d := (Finset.mem_filter.mp hc).2
      have hca : c ≠ a := fun h => hfa (h ▸ hfc)
      simp only [beq_iff_eq, hca.symm, ↓reduceIte]

/-- Mapping a bad pair by any function `f` yields a bad pair. -/
theorem IsBadPair.map {α β : Type*} [DecidableEq α] [DecidableEq β] {X : List α} {i j k : ℕ}
    (h : IsBadPair X i j k) (f : α → β) :
    IsBadPair (X.map f) i j k := by
  rcases h with ⟨hij, hjk, hk, hcnt⟩
  refine ⟨hij, hjk, by simpa using hk, fun d => ?_⟩
  let l₁ := (X.drop i).take (j - i)
  let l₂ := (X.drop j).take (k - j)
  let S : Finset α := l₁.toFinset ∪ l₂.toFinset
  have h1 : intervalCount (X.map f) i j d = (l₁.map f).count d := by
    simp [intervalCount, l₁, List.map_take, List.map_drop]
  have h2 : intervalCount (X.map f) j k d = (l₂.map f).count d := by
    simp [intervalCount, l₂, List.map_take, List.map_drop]
  rw [h1, h2]
  rw [count_map_eq_sum_of_subset l₁ f d S Finset.subset_union_left]
  rw [count_map_eq_sum_of_subset l₂ f d S Finset.subset_union_right]
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => hcnt c

/-- Relabeling by an injective function preserves 3-freeness. -/
theorem isThreeFree_map_of_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {X : List α} (hX : IsThreeFree X) {f : α → β} (hf : Function.Injective f) :
    IsThreeFree (X.map f) := by
  intro i j k ⟨hij, hjk, hk, hcnt⟩
  rw [List.length_map] at hk
  apply hX i j k
  refine ⟨hij, hjk, hk, fun c => ?_⟩
  have hc := hcnt (f c)
  simp only [intervalCount, ← List.map_drop, ← List.map_take,
    List.count_map_of_injective _ _ hf] at hc
  exact hc

/-! ### Equivalence between standard-basis paths and words over `Fin d` -/

/-- The standard-basis path starting at `0` determined by a word `X : List (Fin d)`. -/
def pathOfWord {d : ℕ} (X : List (Fin d)) : StandardBasisPath d X.length where
  vertex t i := (prefixCount X t.1 i : ℤ)
  step t := by
    refine ⟨X[t.1], ?_⟩
    ext i
    simp only [Pi.sub_apply, Pi.single_apply]
    have htake : X.take (t.1 + 1) = X.take t.1 ++ [X[t.1]] :=
      (List.take_concat_get' X t.1 t.2).symm
    simp only [prefixCount, Fin.val_succ, Fin.val_castSucc, htake, List.count_append,
      List.count_cons, List.count_nil]
    by_cases hi : X[t.1] = i
    · subst hi
      simp
    · simp [hi, Ne.symm hi]

@[simp, grind =]
theorem pathOfWord_vertex {d : ℕ} (X : List (Fin d)) (t : Fin (X.length + 1)) (i : Fin d) :
    (pathOfWord X).vertex t i = (prefixCount X t.1 i : ℤ) :=
  rfl

/-- The step word extracted from a standard-basis path `P : StandardBasisPath d n`. -/
noncomputable def wordOfPath {d n : ℕ} (P : StandardBasisPath d n) : List (Fin d) :=
  List.ofFn (fun t : Fin n => Classical.choose (P.step t))

/-- Definitional expansion of `wordOfPath`. -/
theorem wordOfPath_def {d n : ℕ} (P : StandardBasisPath d n) :
    wordOfPath P = List.ofFn (fun t : Fin n => Classical.choose (P.step t)) :=
  rfl

@[simp]
theorem length_wordOfPath {d n : ℕ} (P : StandardBasisPath d n) :
    (wordOfPath P).length = n := by
  simp [wordOfPath]

/-- Each step increment `P.vertex t.succ - P.vertex t.castSucc` equals the basis vector for
`(wordOfPath P)[t.1]`. -/
theorem vertex_step_wordOfPath {d n : ℕ} (P : StandardBasisPath d n) (t : Fin n) :
    P.vertex t.succ - P.vertex t.castSucc =
      Pi.single ((wordOfPath P)[t.1]'(by simp [length_wordOfPath])) 1 := by
  simp only [wordOfPath, List.getElem_ofFn]
  exact Classical.choose_spec (P.step t)

private lemma vertex_eq_vertex_zero_add_prefixCount {d n : ℕ} (P : StandardBasisPath d n)
    (t : Fin (n + 1)) (i : Fin d) :
    P.vertex t i = P.vertex 0 i + (prefixCount (wordOfPath P) t.1 i : ℤ) := by
  rcases t with ⟨m, hm⟩
  induction m with
  | zero => simp [prefixCount]
  | succ k ih =>
    have hk : k < n := Nat.lt_of_succ_lt_succ hm
    have hk1 : k < n + 1 := Nat.lt_trans hk (Nat.lt_succ_self n)
    have ihk := ih hk1
    dsimp only [prefixCount] at ihk
    let idx := Classical.choose (P.step ⟨k, hk⟩)
    have hspec : P.vertex ⟨k + 1, hm⟩ - P.vertex ⟨k, hk1⟩ = Pi.single idx 1 :=
      Classical.choose_spec (P.step ⟨k, hk⟩)
    have hcoord := congrFun hspec i
    simp only [Pi.sub_apply, Pi.single_apply] at hcoord
    have htake : (wordOfPath P).take (k + 1) =
        (wordOfPath P).take k ++ [(wordOfPath P)[k]'(by simp [hk])] :=
      (List.take_concat_get' (wordOfPath P) k (by simp [hk])).symm
    have hget : (wordOfPath P)[k]'(by simp [hk]) = idx := by
      simp [wordOfPath, idx]
    rw [prefixCount, htake, hget, List.count_append, List.count_cons, List.count_nil]
    by_cases hi : idx = i
    · subst hi
      simp at hcoord ⊢
      linarith
    · simp [hi, Ne.symm hi] at hcoord ⊢
      linarith

private lemma sum_count_eq_length_of_subset {α : Type*} [DecidableEq α] (S : Finset α)
    (l : List α) (hl : l.toFinset ⊆ S) : ∑ c ∈ S, l.count c = l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : a ∈ S := hl (by simp)
    have hl' : l.toFinset ⊆ S := fun x hx => hl (by simp [List.mem_toFinset.mp hx])
    simp only [List.count_cons, List.length_cons, Finset.sum_add_distrib, ih hl']
    have h1 : ∑ c ∈ S, (if (a == c) = true then 1 else 0) = 1 := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb
        simp [beq_false_of_ne (Ne.symm hb)]
      · intro h
        exact False.elim (h ha)
    linarith

private lemma sum_count_eq_length {α : Type*} [DecidableEq α] [Fintype α] (l : List α) :
    ∑ c : α, l.count c = l.length :=
  sum_count_eq_length_of_subset Finset.univ l (Finset.subset_univ _)

private lemma sum_prefixCount {α : Type*} [DecidableEq α] [Fintype α] (X : List α) {t : ℕ}
    (ht : t ≤ X.length) : ∑ c : α, prefixCount X t c = t := by
  simp only [prefixCount_def, sum_count_eq_length, List.length_take_of_le ht]

private lemma sum_intervalCount {α : Type*} [DecidableEq α] [Fintype α] (X : List α) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ X.length) : ∑ c : α, intervalCount X a b c = b - a := by
  have ha : a ≤ X.length := hab.trans hb
  have h1 := sum_prefixCount X hb
  have h2 := sum_prefixCount X ha
  have hsum : ∑ c : α, (prefixCount X a c + intervalCount X a b c) =
      ∑ c : α, prefixCount X b c :=
    Finset.sum_congr rfl fun c _ => prefixCount_add_intervalCount X hab c
  rw [Finset.sum_add_distrib, h1, h2] at hsum
  omega

private lemma realVertex_injective {d n : ℕ} (P : StandardBasisPath d n) :
    Function.Injective P.realVertex := by
  intro t₁ t₂ h
  have hsum : ∑ i : Fin d, P.realVertex t₁ i = ∑ i : Fin d, P.realVertex t₂ i := by rw [h]
  have hval : ∀ t : Fin (n + 1), ∑ i : Fin d, P.realVertex t i =
      (∑ i : Fin d, (P.vertex 0 i : ℝ)) + (t.1 : ℝ) := by
    intro t
    have hcoord : ∀ i : Fin d, P.realVertex t i =
        (P.vertex 0 i : ℝ) + (prefixCount (wordOfPath P) t.1 i : ℝ) := by
      intro i
      rw [StandardBasisPath.realVertex_apply, vertex_eq_vertex_zero_add_prefixCount P t i]
      push_cast
      rfl
    simp_rw [hcoord, Finset.sum_add_distrib]
    congr 1
    norm_cast
    rw [sum_prefixCount (wordOfPath P) (by simp [Nat.le_of_lt_succ t.2])]
  rw [hval t₁, hval t₂] at hsum
  exact Fin.ext (Nat.cast_injective (add_left_cancel hsum))

private lemma collinear_realVertex_iff_isBadPair {d n : ℕ} (P : StandardBasisPath d n)
    {i j k : Fin (n + 1)} (hij : i < j) (hjk : j < k) :
    Collinear ℝ ({P.realVertex i, P.realVertex j, P.realVertex k} : Set (Fin d → ℝ)) ↔
      IsBadPair (wordOfPath P) i.1 j.1 k.1 := by
  have hi_le_j : i.1 ≤ j.1 := hij.le
  have hj_le_k : j.1 ≤ k.1 := hjk.le
  have hk_le_n : k.1 ≤ (wordOfPath P).length := by
    rw [length_wordOfPath]
    exact Nat.le_of_lt_succ k.2
  have hdiff1 : ∀ c : Fin d, P.realVertex j c - P.realVertex i c =
      (intervalCount (wordOfPath P) i.1 j.1 c : ℝ) := by
    intro c
    simp only [StandardBasisPath.realVertex_apply]
    rw [vertex_eq_vertex_zero_add_prefixCount P j c, vertex_eq_vertex_zero_add_prefixCount P i c,
      intervalCount_eq_prefixCount_sub (wordOfPath P) hi_le_j c]
    have hle : prefixCount (wordOfPath P) i.1 c ≤ prefixCount (wordOfPath P) j.1 c := by
      have hadd := prefixCount_add_intervalCount (wordOfPath P) hi_le_j c
      omega
    push_cast [hle]
    ring
  have hdiff2 : ∀ c : Fin d, P.realVertex k c - P.realVertex j c =
      (intervalCount (wordOfPath P) j.1 k.1 c : ℝ) := by
    intro c
    simp only [StandardBasisPath.realVertex_apply]
    rw [vertex_eq_vertex_zero_add_prefixCount P k c, vertex_eq_vertex_zero_add_prefixCount P j c,
      intervalCount_eq_prefixCount_sub (wordOfPath P) hj_le_k c]
    have hle : prefixCount (wordOfPath P) j.1 c ≤ prefixCount (wordOfPath P) k.1 c := by
      have hadd := prefixCount_add_intervalCount (wordOfPath P) hj_le_k c
      omega
    push_cast [hle]
    ring
  constructor
  · intro hcol
    rw [collinear_iff_of_mem (Set.mem_insert _ _)] at hcol
    rcases hcol with ⟨v, hv⟩
    rcases hv (P.realVertex j) (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) with ⟨r₁, hr₁⟩
    rcases hv (P.realVertex k)
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))) with ⟨r₂, hr₂⟩
    have hj_sub : P.realVertex j - P.realVertex i = r₁ • v := by
      rw [hr₁, vadd_eq_add, add_sub_cancel_right]
    have hk_sub : P.realVertex k - P.realVertex i = r₂ • v := by
      rw [hr₂, vadd_eq_add, add_sub_cancel_right]
    have hkj_sub : P.realVertex k - P.realVertex j = (r₂ - r₁) • v := by
      rw [sub_smul, ← hk_sub, ← hj_sub]
      abel
    have hsum_ji : ∑ c : Fin d, (P.realVertex j c - P.realVertex i c) = ((j.1 - i.1 : ℕ) : ℝ) := by
      simp_rw [hdiff1]
      norm_cast
      exact sum_intervalCount (wordOfPath P) hi_le_j (hj_le_k.trans hk_le_n)
    have hsum_kj : ∑ c : Fin d, (P.realVertex k c - P.realVertex j c) = ((k.1 - j.1 : ℕ) : ℝ) := by
      simp_rw [hdiff2]
      norm_cast
      exact sum_intervalCount (wordOfPath P) hj_le_k hk_le_n
    have hsum_v : r₁ * ∑ c : Fin d, v c = ((j.1 - i.1 : ℕ) : ℝ) := by
      rw [← hsum_ji, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => (congrFun hj_sub c).symm
    have hsum_v2 : (r₂ - r₁) * ∑ c : Fin d, v c = ((k.1 - j.1 : ℕ) : ℝ) := by
      rw [← hsum_kj, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => (congrFun hkj_sub c).symm
    refine ⟨hij, hjk, hk_le_n, fun c => ?_⟩
    have hreal : ((k.1 - j.1 : ℕ) : ℝ) * (intervalCount (wordOfPath P) i.1 j.1 c : ℝ) =
        ((j.1 - i.1 : ℕ) : ℝ) * (intervalCount (wordOfPath P) j.1 k.1 c : ℝ) := by
      rw [← hdiff1 c, ← hdiff2 c]
      have h1 : P.realVertex j c - P.realVertex i c = r₁ * v c := congrFun hj_sub c
      have h2 : P.realVertex k c - P.realVertex j c = (r₂ - r₁) * v c := congrFun hkj_sub c
      rw [h1, h2, ← hsum_v, ← hsum_v2]
      ring
    have hnat : (((k.1 - j.1) * intervalCount (wordOfPath P) i.1 j.1 c : ℕ) : ℝ) =
        (((j.1 - i.1) * intervalCount (wordOfPath P) j.1 k.1 c : ℕ) : ℝ) := by
      push_cast
      exact hreal
    exact Nat.cast_injective hnat
  · rintro ⟨_, _, _, hbad⟩
    rw [collinear_iff_of_mem (Set.mem_insert _ _)]
    let v : Fin d → ℝ := P.realVertex j - P.realVertex i
    have hkj_eq : P.realVertex k - P.realVertex j =
        (((k.1 - j.1 : ℕ) : ℝ) / ((j.1 - i.1 : ℕ) : ℝ)) • v := by
      ext c
      simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, v]
      rw [hdiff1 c, hdiff2 c]
      have hji_ne : ((j.1 - i.1 : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.sub_pos_of_lt hij).ne'
      rw [div_mul_eq_mul_div, eq_div_iff hji_ne]
      have hc := congrArg (Nat.cast (R := ℝ)) (hbad c)
      push_cast [hi_le_j, hj_le_k] at hc ⊢
      linarith
    refine ⟨v, fun p hp => ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp [v]⟩
    · refine ⟨1 + ((k.1 - j.1 : ℕ) : ℝ) / ((j.1 - i.1 : ℕ) : ℝ), ?_⟩
      rw [vadd_eq_add, add_smul, one_smul, ← hkj_eq]
      dsimp only [v]
      abel

/-- A standard-basis path has no collinear triple iff its step word is 3-free. -/
theorem hasNoCollinearTriple_iff_isThreeFree_wordOfPath {d n : ℕ} (P : StandardBasisPath d n) :
    HasNoCollinearTriple P.realVertexSet ↔ IsThreeFree (wordOfPath P) := by
  constructor
  · intro hP i j k hbad
    rcases hbad with ⟨hij, hjk, hk, hcnt⟩
    rw [length_wordOfPath] at hk
    let fi : Fin (n + 1) := ⟨i, by omega⟩
    let fj : Fin (n + 1) := ⟨j, by omega⟩
    let fk : Fin (n + 1) := ⟨k, by omega⟩
    have hinj := realVertex_injective P
    have hcol :
        Collinear ℝ ({P.realVertex fi, P.realVertex fj, P.realVertex fk} : Set (Fin d → ℝ)) :=
      (collinear_realVertex_iff_isBadPair P hij hjk).mpr ⟨hij, hjk, by simpa, hcnt⟩
    exact hP ⟨fi, rfl⟩ ⟨fj, rfl⟩ ⟨fk, rfl⟩
      (fun h => (Fin.mk_lt_mk.mpr hij).ne (hinj h))
      (fun h => (Fin.mk_lt_mk.mpr hjk).ne (hinj h))
      (fun h => (Fin.mk_lt_mk.mpr (hij.trans hjk)).ne (hinj h)) hcol
  · intro hW a b c ha hb hc hab hbc hac hcol
    rcases ha with ⟨ta, rfl⟩
    rcases hb with ⟨tb, rfl⟩
    rcases hc with ⟨tc, rfl⟩
    have htab : ta ≠ tb := fun h => hab (congrArg P.realVertex h)
    have htbc : tb ≠ tc := fun h => hbc (congrArg P.realVertex h)
    have htac : ta ≠ tc := fun h => hac (congrArg P.realVertex h)
    have check_ord : ∀ ⦃u v w : Fin (n + 1)⦄, u < v → v < w →
        Collinear ℝ ({P.realVertex u, P.realVertex v, P.realVertex w} : Set (Fin d → ℝ)) →
        False := by
      intro u v w huv hvw hcol'
      exact hW u.1 v.1 w.1 ((collinear_realVertex_iff_isBadPair P huv hvw).mp hcol')
    rcases lt_or_gt_of_ne htab with h1 | h1
    · rcases lt_or_gt_of_ne htac with h3 | h3
      · rcases lt_or_gt_of_ne htbc with h2 | h2
        · exact check_ord h1 h2 hcol
        · have hs : ({P.realVertex ta, P.realVertex tb, P.realVertex tc} : Set (Fin d → ℝ)) =
              {P.realVertex ta, P.realVertex tc, P.realVertex tb} := by
            ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
          exact check_ord h3 h2 (hs ▸ hcol)
      · have hs : ({P.realVertex ta, P.realVertex tb, P.realVertex tc} : Set (Fin d → ℝ)) =
            {P.realVertex tc, P.realVertex ta, P.realVertex tb} := by
          ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        exact check_ord h3 h1 (hs ▸ hcol)
    · rcases lt_or_gt_of_ne htbc with h2 | h2
      · rcases lt_or_gt_of_ne htac with h3 | h3
        · have hs : ({P.realVertex ta, P.realVertex tb, P.realVertex tc} : Set (Fin d → ℝ)) =
              {P.realVertex tb, P.realVertex ta, P.realVertex tc} := by
            ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
          exact check_ord h1 h3 (hs ▸ hcol)
        · have hs : ({P.realVertex ta, P.realVertex tb, P.realVertex tc} : Set (Fin d → ℝ)) =
              {P.realVertex tb, P.realVertex tc, P.realVertex ta} := by
            ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
          exact check_ord h2 h3 (hs ▸ hcol)
      · have hs : ({P.realVertex ta, P.realVertex tb, P.realVertex tc} : Set (Fin d → ℝ)) =
            {P.realVertex tc, P.realVertex tb, P.realVertex ta} := by
          ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        exact check_ord h2 h1 (hs ▸ hcol)

private lemma choose_step_eq {d n : ℕ} (P : StandardBasisPath d n) (t : Fin n) (i : Fin d)
    (h : P.vertex t.succ - P.vertex t.castSucc = Pi.single i 1) :
    Classical.choose (P.step t) = i := by
  have hspec := Classical.choose_spec (P.step t)
  have heq := hspec.symm.trans h
  have hcoord := congrFun heq i
  simp only [Pi.single_apply, ite_true] at hcoord
  split_ifs at hcoord with heq'
  · exact heq'.symm
  · omega

/-- Extracting the step word from `pathOfWord X` recovers `X`. -/
theorem wordOfPath_pathOfWord {d : ℕ} (X : List (Fin d)) :
    wordOfPath (pathOfWord X) = X := by
  refine List.ext_getElem (by simp) fun k hk1 hk2 => ?_
  simp only [wordOfPath, List.getElem_ofFn]
  refine choose_step_eq (pathOfWord X) ⟨k, by simpa using hk1⟩ X[k] ?_
  ext i
  have htake : X.take (k + 1) = X.take k ++ [X[k]] := (List.take_concat_get' X k hk2).symm
  simp only [pathOfWord, Pi.sub_apply, Pi.single_apply, Fin.val_succ, Fin.val_castSucc,
    prefixCount, htake, List.count_append, List.count_cons, List.count_nil]
  by_cases hi : X[k] = i
  · simp [hi]
  · simp [hi, Ne.symm hi]

/-- Equivalence between `StandardBasisPath d n` and pairs `(x₀, X)` where `x₀ : Fin d → ℤ` is
the starting vertex and `X : List (Fin d)` has length `n`. -/
noncomputable def standardBasisPathEquiv (d n : ℕ) :
    StandardBasisPath d n ≃ (Fin d → ℤ) × {X : List (Fin d) // X.length = n} where
  toFun P := (P.vertex 0, ⟨wordOfPath P, length_wordOfPath P⟩)
  invFun p :=
    { vertex := fun t i => p.1 i + (prefixCount p.2.1 t.1 i : ℤ)
      step := fun t => by
        refine ⟨p.2.1[t.1]'(by rw [p.2.2]; exact t.2), ?_⟩
        ext i
        simp only [Pi.sub_apply, Pi.single_apply]
        have ht : t.1 < p.2.1.length := by rw [p.2.2]; exact t.2
        have htake : p.2.1.take (t.1 + 1) = p.2.1.take t.1 ++ [p.2.1[t.1]] :=
          (List.take_concat_get' p.2.1 t.1 ht).symm
        simp only [prefixCount, Fin.val_succ, Fin.val_castSucc, htake, List.count_append,
          List.count_cons, List.count_nil]
        by_cases hi : p.2.1[t.1] = i
        · simp [hi]
        · simp [hi, Ne.symm hi] }
  left_inv P := by
    ext t i
    simp only
    exact (vertex_eq_vertex_zero_add_prefixCount P t i).symm
  right_inv p := by
    rcases p with ⟨x₀, ⟨X, hX⟩⟩
    refine Prod.ext (by ext i; simp [prefixCount]) (Subtype.ext ?_)
    let P' : StandardBasisPath d n :=
      { vertex := fun t i => x₀ i + (prefixCount X t.1 i : ℤ)
        step := fun t => by
          refine ⟨X[t.1]'(by rw [hX]; exact t.2), ?_⟩
          ext i
          simp only [Pi.sub_apply, Pi.single_apply]
          have ht : t.1 < X.length := by rw [hX]; exact t.2
          have htake : X.take (t.1 + 1) = X.take t.1 ++ [X[t.1]] :=
            (List.take_concat_get' X t.1 ht).symm
          simp only [prefixCount, Fin.val_succ, Fin.val_castSucc, htake, List.count_append,
            List.count_cons, List.count_nil]
          by_cases hi : X[t.1] = i
          · simp [hi]
          · simp [hi, Ne.symm hi] }
    change wordOfPath P' = X
    refine List.ext_getElem (by simp [hX]) fun k hk1 hk2 => ?_
    simp only [wordOfPath, List.getElem_ofFn]
    refine choose_step_eq P' ⟨k, by simpa using hk1⟩ X[k] ?_
    ext i
    have htake : X.take (k + 1) = X.take k ++ [X[k]] := (List.take_concat_get' X k hk2).symm
    simp only [P', Pi.sub_apply, Pi.single_apply, Fin.val_succ, Fin.val_castSucc,
      prefixCount, htake, List.count_append, List.count_cons, List.count_nil]
    by_cases hi : X[k] = i
    · simp [hi]
    · simp [hi, Ne.symm hi]

/-- Forward action of `standardBasisPathEquiv` on a path `P`. -/
@[simp]
theorem standardBasisPathEquiv_apply {d n : ℕ} (P : StandardBasisPath d n) :
    standardBasisPathEquiv d n P = (P.vertex 0, ⟨wordOfPath P, length_wordOfPath P⟩) :=
  rfl

/-- Vertex formula for the inverse equivalence `(standardBasisPathEquiv d n).symm`. -/
@[simp]
theorem standardBasisPathEquiv_symm_apply_vertex {d n : ℕ}
    (p : (Fin d → ℤ) × {X : List (Fin d) // X.length = n}) (t : Fin (n + 1)) (i : Fin d) :
    ((standardBasisPathEquiv d n).symm p).vertex t i = p.1 i + (prefixCount p.2.1 t.1 i : ℤ) :=
  rfl

/-- Extracting the step word from `(standardBasisPathEquiv d n).symm p` recovers `p.2.1`. -/
@[simp]
theorem wordOfPath_standardBasisPathEquiv_symm {d n : ℕ}
    (p : (Fin d → ℤ) × {X : List (Fin d) // X.length = n}) :
    wordOfPath ((standardBasisPathEquiv d n).symm p) = p.2.1 :=
  congrArg Subtype.val (congrArg Prod.snd ((standardBasisPathEquiv d n).apply_symm_apply p))

/-- The path `pathOfWord X` contains no collinear triple iff `X` is 3-free. -/
theorem hasNoCollinearTriple_pathOfWord_iff {d : ℕ} (X : List (Fin d)) :
    HasNoCollinearTriple (pathOfWord X).realVertexSet ↔ IsThreeFree X := by
  rw [hasNoCollinearTriple_iff_isThreeFree_wordOfPath, wordOfPath_pathOfWord]

/-- The step word `wordOfPath P` is 3-free iff `P` contains no collinear triple. -/
theorem isThreeFree_wordOfPath_iff {d n : ℕ} (P : StandardBasisPath d n) :
    IsThreeFree (wordOfPath P) ↔ HasNoCollinearTriple P.realVertexSet :=
  (hasNoCollinearTriple_iff_isThreeFree_wordOfPath P).symm

/-- If there is a 3-free word of length `n` over `Fin d`, then `(n : ENat) ≤ L(d)`. -/
lemma natCast_le_maxThreeFreePathLength_of_exists_threeFree {d n : ℕ}
    (h : ∃ X : List (Fin d), X.length = n ∧ IsThreeFree X) :
    (n : ENat) ≤ maxThreeFreePathLength d := by
  rcases h with ⟨X, rfl, hX⟩
  have hP : HasNoCollinearTriple (pathOfWord X).realVertexSet :=
    (hasNoCollinearTriple_pathOfWord_iff X).mpr hX
  exact le_iSup₂ (f := fun (m : ℕ) (_ : ∃ P : StandardBasisPath d m,
    HasNoCollinearTriple P.realVertexSet) => (m : ENat)) X.length ⟨pathOfWord X, hP⟩

/-- Conversely, if `(n : ENat) ≤ L(d)`, there exists a 3-free word of length `n` over `Fin d`. -/
lemma exists_threeFree_of_natCast_le_maxThreeFreePathLength {d n : ℕ}
    (h : (n : ENat) ≤ maxThreeFreePathLength d) :
    ∃ X : List (Fin d), X.length = n ∧ IsThreeFree X := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨[], rfl, fun i j k ⟨hij, hjk, hk, _⟩ => by simp at hk; omega⟩
  · by_contra hno
    have hbound : maxThreeFreePathLength d ≤ ((n - 1 : ℕ) : ENat) := by
      refine iSup₂_le fun m ⟨P, hP⟩ => ?_
      have hm_lt : m < n := by
        by_contra hge
        have hnm : n ≤ m := Nat.le_of_not_lt hge
        have hW : IsThreeFree (wordOfPath P) := (isThreeFree_wordOfPath_iff P).mpr hP
        have htake : IsThreeFree ((wordOfPath P).take n) := isThreeFree_take hW n
        have hlen : ((wordOfPath P).take n).length = n := by
          rw [List.length_take, length_wordOfPath]
          exact min_eq_left hnm
        exact hno ⟨(wordOfPath P).take n, hlen, htake⟩
      exact ENat.natCast_le_natCast.mpr (Nat.le_pred_of_lt hm_lt)
    have hle := ENat.natCast_le_natCast.mp (h.trans hbound)
    omega

/-! ### Periodic reduction -/

/-- The periodic infinite word $W = (X \#)^\infty$ of period `X.length + 1`, where `none`
represents the separator letter $\#$. -/
def periodicWord {α : Type*} (X : List α) (t : ℕ) : Option α :=
  let r := t % (X.length + 1)
  if h : r < X.length then some X[r] else none

/-- Definitional expansion of `periodicWord`. -/
theorem periodicWord_def {α : Type*} (X : List α) (t : ℕ) :
    periodicWord X t =
      let r := t % (X.length + 1)
      if h : r < X.length then some X[r] else none :=
  rfl

@[simp]
theorem periodicWord_add_mul {α : Type*} (X : List α) (t q : ℕ) :
    periodicWord X (t + q * (X.length + 1)) = periodicWord X t := by
  simp [periodicWord, Nat.add_mul_mod_self_right]

@[simp]
theorem periodicWord_mul_add {α : Type*} (X : List α) (q t : ℕ) :
    periodicWord X (q * (X.length + 1) + t) = periodicWord X t := by
  rw [Nat.add_comm, periodicWord_add_mul]

/-- The number of occurrences of `c` in `W` on the half-open interval `[a, b)`. -/
def infIntervalCount {α : Type*} [DecidableEq α] (W : ℕ → α) (a b : ℕ) (c : α) : ℕ :=
  ((Finset.Ico a b).filter (fun t => W t = c)).card

@[simp, grind =]
theorem infIntervalCount_def {α : Type*} [DecidableEq α] (W : ℕ → α) (a b : ℕ) (c : α) :
    infIntervalCount W a b c = ((Finset.Ico a b).filter (fun t => W t = c)).card :=
  rfl

/-- Additivity of `infIntervalCount` over adjacent half-open intervals `[a, b)` and `[b, m)`. -/
lemma infIntervalCount_add {α : Type*} [DecidableEq α] (W : ℕ → α) {a b m : ℕ}
    (hab : a ≤ b) (hbm : b ≤ m) (c : α) :
    infIntervalCount W a b c + infIntervalCount W b m c = infIntervalCount W a m c := by
  simp only [infIntervalCount]
  have hIco : Finset.Ico a m = Finset.Ico a b ∪ Finset.Ico b m :=
    (Finset.Ico_union_Ico_eq_Ico hab hbm).symm
  rw [hIco, Finset.filter_union, Finset.card_union_of_disjoint]
  refine Finset.disjoint_left.mpr fun t ht1 ht2 => ?_
  simp only [Finset.mem_filter, Finset.mem_Ico] at ht1 ht2
  omega

/-- Adjacent nonempty intervals `[i, j)` and `[j, k)` form a bad pair in an infinite word `W`. -/
def IsInfBadPair {α : Type*} [DecidableEq α] (W : ℕ → α) (i j k : ℕ) : Prop :=
  i < j ∧ j < k ∧ ∀ c : α, (k - j) * infIntervalCount W i j c = (j - i) * infIntervalCount W j k c

/-- Definitional expansion of `IsInfBadPair`. -/
theorem isInfBadPair_def {α : Type*} [DecidableEq α] (W : ℕ → α) (i j k : ℕ) :
    IsInfBadPair W i j k ↔
      i < j ∧ j < k ∧
        ∀ c : α, (k - j) * infIntervalCount W i j c = (j - i) * infIntervalCount W j k c :=
  Iff.rfl

/-- Mapping an infinite bad pair by any function preserves badness. -/
theorem IsInfBadPair.map {α β : Type*} [DecidableEq α] [DecidableEq β] {f : ℕ → α} {i j k : ℕ}
    (h : IsInfBadPair f i j k) (g : α → β) :
    IsInfBadPair (g ∘ f) i j k := by
  rcases h with ⟨hij, hjk, hcnt⟩
  refine ⟨hij, hjk, fun d => ?_⟩
  let S : Finset α := (Finset.Ico i k).image f
  have hcount : ∀ a b : ℕ, i ≤ a → b ≤ k →
      infIntervalCount (g ∘ f) a b d =
        ∑ c ∈ S.filter (fun c => g c = d), infIntervalCount f a b c := by
    intro a b ha hb
    simp only [infIntervalCount]
    rw [← Finset.card_biUnion]
    · congr 1
      ext t
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_biUnion, S, Finset.mem_image]
      constructor
      · rintro ⟨⟨hat, htb⟩, hgt⟩
        exact ⟨f t, ⟨⟨t, ⟨ha.trans hat, htb.trans_le hb⟩, rfl⟩, hgt⟩, ⟨hat, htb⟩, rfl⟩
      · rintro ⟨c, ⟨_, hgc⟩, ⟨hat, htb⟩, rfl⟩
        exact ⟨⟨hat, htb⟩, hgc⟩
    · intro c₁ _ c₂ _ hne
      refine Finset.disjoint_left.mpr fun t ht1 ht2 => ?_
      simp only [Finset.mem_filter] at ht1 ht2
      exact hne (ht1.2.symm.trans ht2.2)
  rw [hcount i j le_rfl hjk.le, hcount j k hij.le le_rfl, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => hcnt c

/-- Compatibility between finite `List.ofFn` bad pairs and infinite bad pairs. -/
theorem isBadPair_ofFn_iff {α : Type*} [DecidableEq α] (N : ℕ) (f : ℕ → α) (i j k : ℕ) :
    IsBadPair (List.ofFn (fun t : Fin N => f t.1)) i j k ↔
      i < j ∧ j < k ∧ k ≤ N ∧ IsInfBadPair f i j k := by
  have hcount : ∀ a b : ℕ, a ≤ b → b ≤ N → ∀ c : α,
      intervalCount (List.ofFn (fun t : Fin N => f t.1)) a b c = infIntervalCount f a b c := by
    intro a b hab hb c
    let Y := List.ofFn (fun t : Fin N => f t.1)
    let l := (Y.drop a).take (b - a)
    have hl_len : l.length = b - a := by
      simp [l, Y, List.length_take, List.length_drop]
      omega
    have hl_eq : l = List.ofFn (fun u : Fin (b - a) => f (a + u.1)) := by
      refine List.ext_getElem (by simp [hl_len]) fun u hu1 hu2 => by
        simp [l, Y, List.getElem_take, List.getElem_drop]
    rw [intervalCount, show (Y.drop a).take (b - a) = l from rfl, hl_eq, List.count_ofFn,
      infIntervalCount]
    refine Finset.card_bij (fun u _ => a + u.1) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] at hu ⊢
      exact ⟨⟨Nat.le_add_right _ _, by omega⟩, hu⟩
    · intro u₁ _ u₂ _ h
      exact Fin.ext (by omega)
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_Ico] at ht
      refine ⟨⟨t - a, by omega⟩, ?_, by dsimp; omega⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hadd : a + (t - a) = t := by omega
      rw [hadd]
      exact ht.2
  constructor
  · rintro ⟨hij, hjk, hk, hcnt⟩
    simp only [List.length_ofFn] at hk
    refine ⟨hij, hjk, hk, hij, hjk, fun c => ?_⟩
    rw [← hcount i j hij.le (hjk.le.trans hk) c, ← hcount j k hjk.le hk c]
    exact hcnt c
  · rintro ⟨hij, hjk, hk, _, _, hcnt⟩
    refine ⟨hij, hjk, by simpa using hk, fun c => ?_⟩
    rw [hcount i j hij.le (hjk.le.trans hk) c, hcount j k hjk.le hk c]
    exact hcnt c

private lemma infIntervalCount_periodic_shift {α : Type*} [DecidableEq α] (X : List α)
    (a b q : ℕ) (c : Option α) :
    infIntervalCount (periodicWord X) (a + q * (X.length + 1)) (b + q * (X.length + 1)) c =
      infIntervalCount (periodicWord X) a b c := by
  simp only [infIntervalCount]
  refine Finset.card_bij (fun t _ => t - q * (X.length + 1)) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_Ico] at ht ⊢
    rcases ht with ⟨⟨h1, h2⟩, hW⟩
    have hsub : t = (t - q * (X.length + 1)) + q * (X.length + 1) :=
      (Nat.sub_add_cancel (by omega)).symm
    rw [hsub, periodicWord_add_mul] at hW
    exact ⟨⟨by omega, by omega⟩, hW⟩
  · intro t₁ ht₁ t₂ ht₂ h
    simp only [Finset.mem_filter, Finset.mem_Ico] at ht₁ ht₂
    omega
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_Ico] at hs
    refine ⟨s + q * (X.length + 1), ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_Ico, periodicWord_add_mul]
    exact ⟨⟨by omega, by omega⟩, hs.2⟩

private lemma infIntervalCount_periodicWord_zero_lt {α : Type*} [DecidableEq α] (X : List α)
    {r : ℕ} (hr : r ≤ X.length) (c : Option α) :
    infIntervalCount (periodicWord X) 0 r c =
      match c with
      | none => 0
      | some σ => prefixCount X r σ := by
  have hrM : r < X.length + 1 := Nat.lt_succ_of_le hr
  cases c with
  | none =>
    simp only [infIntervalCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro t ht
    simp only [Finset.mem_Ico] at ht
    have hmod : t % (X.length + 1) = t := Nat.mod_eq_of_lt (ht.2.trans hrM)
    have hlt : t < X.length := ht.2.trans_le hr
    simp [periodicWord, hmod, hlt]
  | some σ =>
    have hcard : ((Finset.Ico 0 r).filter (fun t => periodicWord X t = some σ)).card =
        ((Finset.univ : Finset (Fin r)).filter (fun t : Fin r =>
          X[t.1]'(t.2.trans_le hr) = σ)).card := by
      refine Finset.card_bij
        (fun t ht => ⟨t, (Finset.mem_Ico.mp (Finset.mem_filter.mp ht).1).2⟩) ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_univ, true_and] at ht ⊢
        have hmod : t % (X.length + 1) = t := Nat.mod_eq_of_lt (ht.1.2.trans hrM)
        have hlt : t < X.length := ht.1.2.trans_le hr
        simpa [periodicWord, hmod, hlt] using ht.2
      · intro t₁ _ t₂ _ h; exact Fin.val_eq_of_eq h
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        refine ⟨s.1, ?_, rfl⟩
        have hmod : s.1 % (X.length + 1) = s.1 := Nat.mod_eq_of_lt (s.2.trans hrM)
        have hlt : s.1 < X.length := s.2.trans_le hr
        simp [periodicWord, hmod, hlt, hs]
    rw [infIntervalCount, hcard]
    have htake : X.take r = List.ofFn (fun t : Fin r => X[t.1]'(t.2.trans_le hr)) := by
      refine List.ext_getElem (by simp [List.length_take, hr]) fun k hk1 hk2 => by
        simp [List.getElem_take]
    dsimp only
    rw [prefixCount_def, htake, List.count_ofFn]

private lemma infIntervalCount_periodicWord_period {α : Type*} [DecidableEq α] (X : List α)
    (c : Option α) :
    infIntervalCount (periodicWord X) 0 (X.length + 1) c =
      match c with
      | none => 1
      | some σ => X.count σ := by
  have hsplit := infIntervalCount_add (periodicWord X) (Nat.zero_le X.length)
    (Nat.le_succ X.length) c
  rw [← hsplit, infIntervalCount_periodicWord_zero_lt X le_rfl c]
  have hsingle : Finset.Ico X.length (X.length + 1) = {X.length} := by
    ext t; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
  have hlast : periodicWord X X.length = none := by
    simp [periodicWord, Nat.mod_eq_of_lt (Nat.lt_succ_self X.length)]
  cases c with
  | none =>
    simp [infIntervalCount, hsingle, Finset.filter_singleton, hlast]
  | some σ =>
    have hpref : prefixCount X X.length σ = X.count σ := by simp [prefixCount]
    simp [infIntervalCount, hsingle, hlast]

private lemma infIntervalCount_periodicWord_zero_mul {α : Type*} [DecidableEq α] (X : List α)
    (a : ℕ) (c : Option α) :
    infIntervalCount (periodicWord X) 0 (a * (X.length + 1)) c =
      a * infIntervalCount (periodicWord X) 0 (X.length + 1) c := by
  induction a with
  | zero => simp [infIntervalCount]
  | succ a ih =>
    have hle : a * (X.length + 1) ≤ (a + 1) * (X.length + 1) :=
      Nat.mul_le_mul_right _ (Nat.le_succ a)
    have hsplit := infIntervalCount_add (periodicWord X) (Nat.zero_le _) hle c
    rw [← hsplit, ih]
    have hshift := infIntervalCount_periodic_shift X 0 (X.length + 1) a c
    have hadd : 0 + a * (X.length + 1) = a * (X.length + 1) := zero_add _
    have hadd2 : X.length + 1 + a * (X.length + 1) = (a + 1) * (X.length + 1) := by ring
    rw [hadd, hadd2] at hshift
    rw [hshift]
    ring

private lemma infIntervalCount_periodicWord_period_shift {α : Type*} [DecidableEq α] (X : List α)
    (u : ℕ) (c : Option α) :
    infIntervalCount (periodicWord X) u (u + (X.length + 1)) c =
      infIntervalCount (periodicWord X) 0 (X.length + 1) c := by
  let M := X.length + 1
  have hM : 0 < M := Nat.succ_pos X.length
  let q := u / M
  let r := u % M
  have hu : u = r + q * M := by
    dsimp only [q, r]
    rw [Nat.add_comm, Nat.mul_comm]
    exact (Nat.div_add_mod u M).symm
  have hr_le : r ≤ M := (Nat.mod_lt u hM).le
  rw [hu]
  have hadd : r + q * M + M = (r + M) + q * M := by ring
  rw [hadd, infIntervalCount_periodic_shift]
  have h0 := infIntervalCount_add (periodicWord X) (Nat.zero_le r) hr_le c
  have h1 := infIntervalCount_add (periodicWord X) hr_le (Nat.le_add_left M r) c
  have hshift := infIntervalCount_periodic_shift X 0 r 1 c
  simp only [zero_add, one_mul] at hshift
  dsimp only [M] at h0 h1 ⊢
  rw [hshift] at h1
  omega

private lemma infIntervalCount_periodicWord_mul_gen {α : Type*} [DecidableEq α] (X : List α)
    (u a : ℕ) (c : Option α) :
    infIntervalCount (periodicWord X) u (u + a * (X.length + 1)) c =
      a * infIntervalCount (periodicWord X) 0 (X.length + 1) c := by
  induction a generalizing u with
  | zero => simp [infIntervalCount]
  | succ a ih =>
    have hle1 : u ≤ u + (X.length + 1) := Nat.le_add_right _ _
    have hle2 : u + (X.length + 1) ≤ u + (a + 1) * (X.length + 1) := by
      have : X.length + 1 ≤ (a + 1) * (X.length + 1) :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos a)
      omega
    have hsplit := infIntervalCount_add (periodicWord X) hle1 hle2 c
    have h2 : u + (a + 1) * (X.length + 1) = (u + (X.length + 1)) + a * (X.length + 1) := by ring
    rw [← hsplit, h2, ih (u + (X.length + 1)), infIntervalCount_periodicWord_period_shift]
    ring

/-- Any interval `[u, u + a * (X.length + 1))` of `a` periods in `periodicWord X` contains
`a * X.count σ` occurrences of `some σ`. -/
theorem infIntervalCount_periodicWord_mul {α : Type*} [DecidableEq α] (X : List α)
    (u a : ℕ) (σ : α) :
    infIntervalCount (periodicWord X) u (u + a * (X.length + 1)) (some σ) = a * X.count σ := by
  rw [infIntervalCount_periodicWord_mul_gen, infIntervalCount_periodicWord_period]

private lemma infIntervalCount_periodicWord_decomp {α : Type*} [DecidableEq α] (X : List α)
    {u v : ℕ} (huv : u ≤ v) (c : Option α) :
    (infIntervalCount (periodicWord X) u v c : ℤ) +
      (infIntervalCount (periodicWord X) 0 (u % (X.length + 1)) c : ℤ) =
        (((v / (X.length + 1) : ℕ) : ℤ) - ((u / (X.length + 1) : ℕ) : ℤ)) *
          (infIntervalCount (periodicWord X) 0 (X.length + 1) c : ℤ) +
          (infIntervalCount (periodicWord X) 0 (v % (X.length + 1)) c : ℤ) := by
  let M := X.length + 1
  let q0 := u / M
  let r := u % M
  let q1 := v / M
  let s := v % M
  have hu : u = r + q0 * M := by
    dsimp only [q0, r]
    rw [Nat.add_comm, Nat.mul_comm]
    exact (Nat.div_add_mod u M).symm
  have hv : v = s + q1 * M := by
    dsimp only [q1, s]
    rw [Nat.add_comm, Nat.mul_comm]
    exact (Nat.div_add_mod v M).symm
  have hq01 : q0 ≤ q1 := Nat.div_le_div_right huv
  have hadd1 := infIntervalCount_add (periodicWord X) (by omega : q0 * M ≤ u) huv c
  have h0u : infIntervalCount (periodicWord X) (q0 * M) u c =
      infIntervalCount (periodicWord X) 0 r c := by
    simpa [hu] using infIntervalCount_periodic_shift X 0 r q0 c
  have h0v : infIntervalCount (periodicWord X) (q0 * M) v c =
      (q1 - q0) * infIntervalCount (periodicWord X) 0 M c +
        infIntervalCount (periodicWord X) 0 s c := by
    have hsplit := infIntervalCount_add (periodicWord X)
      (Nat.mul_le_mul_right M hq01) (by omega : q1 * M ≤ v) c
    have hq_seg : infIntervalCount (periodicWord X) (q0 * M) (q1 * M) c =
        (q1 - q0) * infIntervalCount (periodicWord X) 0 M c := by
      have hs := infIntervalCount_periodic_shift X 0 ((q1 - q0) * M) q0 c
      have heq2 : (q1 - q0) * M + q0 * M = q1 * M := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hq01]
      rw [zero_add, heq2] at hs
      rw [hs, infIntervalCount_periodicWord_zero_mul]
    have hs_seg : infIntervalCount (periodicWord X) (q1 * M) v c =
        infIntervalCount (periodicWord X) 0 s c := by
      simpa [hv] using infIntervalCount_periodic_shift X 0 s q1 c
    rw [← hsplit, hq_seg, hs_seg]
  rw [h0u, h0v] at hadd1
  have hnat : infIntervalCount (periodicWord X) u v c + infIntervalCount (periodicWord X) 0 r c =
      (q1 - q0) * infIntervalCount (periodicWord X) 0 M c +
        infIntervalCount (periodicWord X) 0 s c := by
    omega
  have hz := congrArg (Nat.cast (R := ℤ)) hnat
  push_cast [hq01] at hz
  exact hz

private lemma false_of_prefix_collinear {α : Type*} [DecidableEq α] {X : List α}
    (hX : IsThreeFree X) {u v w : ℕ} (huv : u < v) (hvw : v < w) (hw : w ≤ X.length)
    {a₁ a₂ : ℤ} (ha₁ : a₁ ≠ 0)
    (hcol : ∀ σ : α, a₁ * ((prefixCount X v σ : ℤ) - (prefixCount X u σ : ℤ)) =
      a₂ * ((prefixCount X w σ : ℤ) - (prefixCount X v σ : ℤ)))
    (hlen : a₁ * ((v : ℤ) - u) = a₂ * ((w : ℤ) - v)) : False := by
  apply hX u v w
  refine ⟨huv, hvw, hw, fun σ => ?_⟩
  have hrel : ((w : ℤ) - v) * ((prefixCount X v σ : ℤ) - (prefixCount X u σ : ℤ)) =
      ((v : ℤ) - u) * ((prefixCount X w σ : ℤ) - (prefixCount X v σ : ℤ)) := by
    have hmul : a₁ * (((w : ℤ) - v) * ((prefixCount X v σ : ℤ) - (prefixCount X u σ : ℤ)) -
        ((v : ℤ) - u) * ((prefixCount X w σ : ℤ) - (prefixCount X v σ : ℤ))) = 0 := by
      calc
        a₁ * (((w : ℤ) - v) * ((prefixCount X v σ : ℤ) - (prefixCount X u σ : ℤ)) -
            ((v : ℤ) - u) * ((prefixCount X w σ : ℤ) - (prefixCount X v σ : ℤ)))
          = ((w : ℤ) - v) * (a₁ * ((prefixCount X v σ : ℤ) - (prefixCount X u σ : ℤ))) -
              (a₁ * ((v : ℤ) - u)) * ((prefixCount X w σ : ℤ) - (prefixCount X v σ : ℤ)) := by
                ring
        _ = ((w : ℤ) - v) * (a₂ * ((prefixCount X w σ : ℤ) - (prefixCount X v σ : ℤ))) -
              (a₂ * ((w : ℤ) - v)) * ((prefixCount X w σ : ℤ) - (prefixCount X v σ : ℤ)) := by
                rw [hcol σ, hlen]
        _ = 0 := by ring
    linarith [(mul_eq_zero.mp hmul).resolve_left ha₁]
  rw [intervalCount_eq_prefixCount_sub X huv.le, intervalCount_eq_prefixCount_sub X hvw.le]
  have hle1 : prefixCount X u σ ≤ prefixCount X v σ := by
    have := prefixCount_add_intervalCount X huv.le σ; omega
  have hle2 : prefixCount X v σ ≤ prefixCount X w σ := by
    have := prefixCount_add_intervalCount X hvw.le σ; omega
  have hz : (((w - v) * (prefixCount X v σ - prefixCount X u σ) : ℕ) : ℤ) =
      (((v - u) * (prefixCount X w σ - prefixCount X v σ) : ℕ) : ℤ) := by
    push_cast [hle1, hle2, huv.le, hvw.le]
    exact hrel
  exact Nat.cast_injective hz

/-- Periodic reduction: two adjacent nonempty intervals `[i, j)` and `[j, k)` form
a bad pair in `(X#)^∞` if and only if both lengths are multiples of the period `X.length + 1`. -/
theorem isInfBadPair_periodicWord_iff {α : Type*} [DecidableEq α] {X : List α}
    (hX : IsThreeFree X) {i j k : ℕ} (hij : i < j) (hjk : j < k) :
    IsInfBadPair (periodicWord X) i j k ↔
      (X.length + 1) ∣ (j - i) ∧ (X.length + 1) ∣ (k - j) := by
  let M := X.length + 1
  constructor
  · rintro ⟨_, _, hcnt⟩
    let q0 := i / M; let r := i % M
    let q1 := j / M; let s := j % M
    let q2 := k / M; let t := k % M
    have hM : 0 < M := Nat.succ_pos X.length
    have hr : r ≤ X.length := Nat.lt_succ_iff.mp (Nat.mod_lt i hM)
    have hs : s ≤ X.length := Nat.lt_succ_iff.mp (Nat.mod_lt j hM)
    have ht : t ≤ X.length := Nat.lt_succ_iff.mp (Nat.mod_lt k hM)
    have hq01 : q0 ≤ q1 := Nat.div_le_div_right hij.le
    have hq12 : q1 ≤ q2 := Nat.div_le_div_right hjk.le
    let a₀ : ℤ := (q1 : ℤ) - (q0 : ℤ)
    let b₀ : ℤ := (q2 : ℤ) - (q1 : ℤ)
    have hdecomp_ij := fun c => infIntervalCount_periodicWord_decomp X hij.le c
    have hdecomp_jk := fun c => infIntervalCount_periodicWord_decomp X hjk.le c
    have hnone_ij : infIntervalCount (periodicWord X) i j none = q1 - q0 := by
      have h1 := hdecomp_ij none
      rw [infIntervalCount_periodicWord_zero_lt X hr none,
        infIntervalCount_periodicWord_zero_lt X hs none,
        infIntervalCount_periodicWord_period X none] at h1
      simp only [Nat.cast_zero, add_zero, Nat.cast_one, mul_one] at h1
      dsimp only [q0, q1, M] at h1 ⊢
      omega
    have hnone_jk : infIntervalCount (periodicWord X) j k none = q2 - q1 := by
      have h1 := hdecomp_jk none
      rw [infIntervalCount_periodicWord_zero_lt X hs none,
        infIntervalCount_periodicWord_zero_lt X ht none,
        infIntervalCount_periodicWord_period X none] at h1
      simp only [Nat.cast_zero, add_zero, Nat.cast_one, mul_one] at h1
      dsimp only [q1, q2, M] at h1 ⊢
      omega
    have hnone := hcnt none
    rw [hnone_ij, hnone_jk] at hnone
    have hsep_ratio : ((k - j : ℕ) : ℤ) * a₀ = ((j - i : ℕ) : ℤ) * b₀ := by
      have hz := congrArg (Nat.cast (R := ℤ)) hnone
      push_cast [hq01, hq12] at hz
      exact hz
    have hαβ_pos : 0 < a₀ ∧ 0 < b₀ := by
      by_cases hα0 : a₀ = 0
      · have hβ0 : b₀ = 0 := by
          rw [hα0, mul_zero] at hsep_ratio
          have hji_ne : ((j - i : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (Nat.sub_pos_of_lt hij).ne'
          exact (mul_eq_zero.mp hsep_ratio.symm).resolve_left hji_ne
        have hi : i = M * q0 + r := (Nat.div_add_mod i M).symm
        have hj : j = M * q1 + s := (Nat.div_add_mod j M).symm
        have hk : k = M * q2 + t := (Nat.div_add_mod k M).symm
        have hq0_eq : q0 = q1 := by omega
        have hq1_eq : q1 = q2 := by omega
        have hrs : r < s := by rw [hq0_eq] at hi; omega
        have hst : s < t := by rw [hq1_eq] at hj; omega
        refine False.elim (hX r s t ⟨hrs, hst, ht, fun σ => ?_⟩)
        have h1 := hdecomp_ij (some σ)
        have h2 := hdecomp_jk (some σ)
        rw [infIntervalCount_periodicWord_zero_lt X hr (some σ),
          infIntervalCount_periodicWord_zero_lt X hs (some σ)] at h1
        rw [infIntervalCount_periodicWord_zero_lt X hs (some σ),
          infIntervalCount_periodicWord_zero_lt X ht (some σ)] at h2
        have h1' : (infIntervalCount (periodicWord X) i j (some σ) : ℤ) +
            (prefixCount X r σ : ℤ) =
            a₀ * (infIntervalCount (periodicWord X) 0 M (some σ) : ℤ) +
              (prefixCount X s σ : ℤ) := h1
        have h2' : (infIntervalCount (periodicWord X) j k (some σ) : ℤ) +
            (prefixCount X s σ : ℤ) =
            b₀ * (infIntervalCount (periodicWord X) 0 M (some σ) : ℤ) +
              (prefixCount X t σ : ℤ) := h2
        rw [hα0, zero_mul, zero_add] at h1'
        rw [hβ0, zero_mul, zero_add] at h2'
        have hcnt_ij : intervalCount X r s σ = infIntervalCount (periodicWord X) i j (some σ) := by
          rw [intervalCount_eq_prefixCount_sub X hrs.le]; omega
        have hcnt_jk : intervalCount X s t σ = infIntervalCount (periodicWord X) j k (some σ) := by
          rw [intervalCount_eq_prefixCount_sub X hst.le]; omega
        have hji' : j - i = s - r := by rw [hq0_eq] at hi; omega
        have hkj' : k - j = t - s := by rw [hq1_eq] at hj; omega
        have hcnt' := hcnt (some σ)
        rw [hji', hkj', ← hcnt_ij, ← hcnt_jk] at hcnt'
        exact hcnt'
      · have hα_pos : 0 < a₀ := lt_of_le_of_ne (by omega) (Ne.symm hα0)
        have hβ_pos : 0 < b₀ := by
          by_contra hle
          have hβ0 : b₀ = 0 := by omega
          rw [hβ0, mul_zero] at hsep_ratio
          have hkj_ne : ((k - j : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (Nat.sub_pos_of_lt hjk).ne'
          exact absurd ((mul_eq_zero.mp hsep_ratio).resolve_left hkj_ne) hα0
        exact ⟨hα_pos, hβ_pos⟩
    have hcol_prefix : ∀ σ : α,
        b₀ * ((prefixCount X s σ : ℤ) - (prefixCount X r σ : ℤ)) =
          a₀ * ((prefixCount X t σ : ℤ) - (prefixCount X s σ : ℤ)) := by
      intro σ
      have h1 := hdecomp_ij (some σ)
      have h2 := hdecomp_jk (some σ)
      rw [infIntervalCount_periodicWord_zero_lt X hr (some σ),
        infIntervalCount_periodicWord_zero_lt X hs (some σ),
        infIntervalCount_periodicWord_period X (some σ)] at h1
      rw [infIntervalCount_periodicWord_zero_lt X hs (some σ),
        infIntervalCount_periodicWord_zero_lt X ht (some σ),
        infIntervalCount_periodicWord_period X (some σ)] at h2
      have hσ := congrArg (Nat.cast (R := ℤ)) (hcnt (some σ))
      push_cast at hσ
      have hA : (infIntervalCount (periodicWord X) i j (some σ) : ℤ) =
          a₀ * (X.count σ : ℤ) + (prefixCount X s σ : ℤ) - (prefixCount X r σ : ℤ) := by
        change (infIntervalCount (periodicWord X) i j (some σ) : ℤ) + (prefixCount X r σ : ℤ) =
          a₀ * (X.count σ : ℤ) + (prefixCount X s σ : ℤ) at h1
        linarith
      have hB : (infIntervalCount (periodicWord X) j k (some σ) : ℤ) =
          b₀ * (X.count σ : ℤ) + (prefixCount X t σ : ℤ) - (prefixCount X s σ : ℤ) := by
        change (infIntervalCount (periodicWord X) j k (some σ) : ℤ) + (prefixCount X s σ : ℤ) =
          b₀ * (X.count σ : ℤ) + (prefixCount X t σ : ℤ) at h2
        linarith
      rw [hA, hB] at hσ
      have hkj_pos : (0 : ℤ) < ((k - j : ℕ) : ℤ) := by exact_mod_cast Nat.sub_pos_of_lt hjk
      have hmul : ((k - j : ℕ) : ℤ) * (b₀ * ((prefixCount X s σ : ℤ) - (prefixCount X r σ : ℤ)) -
          a₀ * ((prefixCount X t σ : ℤ) - (prefixCount X s σ : ℤ))) = 0 := by
        have hstep1 : ((k - j : ℕ) : ℤ) * (a₀ * (X.count σ : ℤ)) =
            ((j - i : ℕ) : ℤ) * (b₀ * (X.count σ : ℤ)) := by
          calc
            ((k - j : ℕ) : ℤ) * (a₀ * (X.count σ : ℤ)) =
                (((k - j : ℕ) : ℤ) * a₀) * (X.count σ : ℤ) := by ring
            _ = (((j - i : ℕ) : ℤ) * b₀) * (X.count σ : ℤ) := by rw [hsep_ratio]
            _ = ((j - i : ℕ) : ℤ) * (b₀ * (X.count σ : ℤ)) := by ring
        have hdiff : ((k - j : ℕ) : ℤ) * ((prefixCount X s σ : ℤ) - (prefixCount X r σ : ℤ)) =
            ((j - i : ℕ) : ℤ) * ((prefixCount X t σ : ℤ) - (prefixCount X s σ : ℤ)) := by
          linarith
        calc
          ((k - j : ℕ) : ℤ) * (b₀ * ((prefixCount X s σ : ℤ) - (prefixCount X r σ : ℤ)) -
              a₀ * ((prefixCount X t σ : ℤ) - (prefixCount X s σ : ℤ)))
            = b₀ * (((k - j : ℕ) : ℤ) * ((prefixCount X s σ : ℤ) - (prefixCount X r σ : ℤ))) -
                (((k - j : ℕ) : ℤ) * a₀) * ((prefixCount X t σ : ℤ) - (prefixCount X s σ : ℤ)) := by
                  ring
          _ = b₀ * (((j - i : ℕ) : ℤ) * ((prefixCount X t σ : ℤ) - (prefixCount X s σ : ℤ))) -
                (((j - i : ℕ) : ℤ) * b₀) * ((prefixCount X t σ : ℤ) - (prefixCount X s σ : ℤ)) := by
                  rw [hdiff, hsep_ratio]
          _ = 0 := by ring
      linarith [(mul_eq_zero.mp hmul).resolve_left hkj_pos.ne']
    have hsum_col : b₀ * ((s : ℤ) - r) = a₀ * ((t : ℤ) - s) := by
      let S : Finset α := X.toFinset
      have hsum_pref : ∀ m : ℕ, m ≤ X.length → (∑ σ ∈ S, (prefixCount X m σ : ℤ)) = m := by
        intro m hm
        have htake_sub : (X.take m).toFinset ⊆ S := fun x hx =>
          List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hx))
        have hnat := sum_count_eq_length_of_subset S (X.take m) htake_sub
        rw [List.length_take_of_le hm] at hnat
        exact_mod_cast hnat
      have hS := Finset.sum_congr rfl (fun σ (_ : σ ∈ S) => hcol_prefix σ)
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hS
      rw [hsum_pref r hr, hsum_pref s hs, hsum_pref t ht] at hS
      exact hS
    have hrst : r = s ∧ s = t := by
      rcases lt_trichotomy r s with hrs | hrs | hsr
      · have hpos : 0 < a₀ * ((t : ℤ) - s) := by
          rw [← hsum_col]
          exact mul_pos hαβ_pos.2 (by omega)
        have hts_pos : 0 < (t : ℤ) - s := pos_of_mul_pos_right hpos hαβ_pos.1.le
        have hst : s < t := by omega
        exact False.elim
          (false_of_prefix_collinear hX hrs hst ht hαβ_pos.2.ne' hcol_prefix hsum_col)
      · rw [hrs] at hsum_col
        have h0 : a₀ * ((t : ℤ) - s) = 0 := by linarith
        have hts : (t : ℤ) - s = 0 := (mul_eq_zero.mp h0).resolve_left hαβ_pos.1.ne'
        exact ⟨hrs, by omega⟩
      · have hpos : 0 < a₀ * ((s : ℤ) - t) := by
          have hneg : b₀ * ((s : ℤ) - r) < 0 := mul_neg_of_pos_of_neg hαβ_pos.2 (by omega)
          linarith
        have hst_pos : 0 < (s : ℤ) - t := pos_of_mul_pos_right hpos hαβ_pos.1.le
        have hts : t < s := by omega
        have hcol' : ∀ σ : α, a₀ * ((prefixCount X s σ : ℤ) - (prefixCount X t σ : ℤ)) =
            b₀ * ((prefixCount X r σ : ℤ) - (prefixCount X s σ : ℤ)) := fun σ => by
          linarith [hcol_prefix σ]
        have hsum' : a₀ * ((s : ℤ) - t) = b₀ * ((r : ℤ) - s) := by linarith [hsum_col]
        exact False.elim
          (false_of_prefix_collinear hX hts hsr hr hαβ_pos.1.ne' hcol' hsum')
    have hi : i = M * q0 + r := (Nat.div_add_mod i M).symm
    have hj : j = M * q1 + s := (Nat.div_add_mod j M).symm
    have hk : k = M * q2 + t := (Nat.div_add_mod k M).symm
    have hji_eq : j - i = M * (q1 - q0) := by
      rw [hi, hj, hrst.1]
      have hmul : M * q1 = M * q0 + M * (q1 - q0) := by
        rw [← Nat.mul_add, Nat.add_sub_cancel' hq01]
      omega
    have hkj_eq : k - j = M * (q2 - q1) := by
      rw [hj, hk, hrst.2]
      have hmul : M * q2 = M * q1 + M * (q2 - q1) := by
        rw [← Nat.mul_add, Nat.add_sub_cancel' hq12]
      omega
    exact ⟨⟨q1 - q0, hji_eq⟩, ⟨q2 - q1, hkj_eq⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨hij, hjk, fun c => ?_⟩
    have ha' : j - i = a * (X.length + 1) := by rw [Nat.mul_comm] at ha; exact ha
    have hb' : k - j = b * (X.length + 1) := by rw [Nat.mul_comm] at hb; exact hb
    have hj_eq : j = i + a * (X.length + 1) := by omega
    have hk_eq : k = (i + a * (X.length + 1)) + b * (X.length + 1) := by omega
    rw [hj_eq, hk_eq, infIntervalCount_periodicWord_mul_gen, infIntervalCount_periodicWord_mul_gen]
    have hji_sub : (i + a * (X.length + 1)) - i = a * (X.length + 1) := by omega
    have hkj_sub : (i + a * (X.length + 1) + b * (X.length + 1)) - (i + a * (X.length + 1)) =
        b * (X.length + 1) := by omega
    rw [hji_sub, hkj_sub]
    ring

/-! ### Marked 3-free words and the Seed construction -/

/-- A triple `(X, σ, ρ)` is a marked 3-free word if `0 < ρ ≤ 1`, `X` is 3-free, and at least a
`ρ`-fraction of the letters of `X` equal `σ`. -/
def IsMarkedThreeFree {α : Type*} [DecidableEq α] (X : List α) (σ : α) (ρ : ℝ) : Prop :=
  0 < ρ ∧ ρ ≤ 1 ∧ IsThreeFree X ∧ ρ * (X.length : ℝ) ≤ (X.count σ : ℝ)

/-- Definitional expansion of `IsMarkedThreeFree`. -/
theorem isMarkedThreeFree_def {α : Type*} [DecidableEq α] (X : List α) (σ : α) (ρ : ℝ) :
    IsMarkedThreeFree X σ ρ ↔
      0 < ρ ∧ ρ ≤ 1 ∧ IsThreeFree X ∧ ρ * (X.length : ℝ) ≤ (X.count σ : ℝ) :=
  Iff.rfl

/-- Seed construction: for every `Q ≥ 1`, there is a marked 3-free word
`(X, σ, 1/2)` of length at least `Q`. -/
theorem exists_markedThreeFree_half (Q : ℕ) (hQ : 1 ≤ Q) :
    ∃ (α : Type) (_ : DecidableEq α) (_ : Fintype α) (X : List α) (σ : α),
      IsMarkedThreeFree X σ (1 / 2 : ℝ) ∧ Q ≤ X.length := by
  let α := Option (Fin Q)
  let f : ℕ → α := fun t => if h : t < 2 * Q ∧ t % 2 = 1 then some ⟨t / 2, by omega⟩ else none
  let X : List α := List.ofFn (fun t : Fin (2 * Q) => f t.1)
  refine ⟨α, inferInstance, inferInstance, X, none, ?_, ?_⟩
  · refine ⟨by norm_num, by norm_num, ?_, ?_⟩
    · intro i j k hbad
      rcases (isBadPair_ofFn_iff (2 * Q) f i j k).mp hbad with ⟨hij, hjk, hk, _, _, hcnt⟩
      have hex_odd : ∃ t₀ : ℕ, i ≤ t₀ ∧ t₀ < k ∧ t₀ % 2 = 1 := by
        by_cases hi : i % 2 = 1
        · exact ⟨i, le_rfl, hij.trans hjk, hi⟩
        · exact ⟨i + 1, Nat.le_succ i, by omega, by omega⟩
      rcases hex_odd with ⟨t₀, hit₀, ht₀k, ht₀_odd⟩
      let r : Fin Q := ⟨t₀ / 2, by omega⟩
      have hiff : ∀ t : ℕ, t < 2 * Q → (f t = some r ↔ t = t₀) := by
        intro t ht
        simp only [f]
        split_ifs with hcond
        · constructor
          · intro hsome
            have hdiv : t / 2 = t₀ / 2 := congrArg Fin.val (Option.some.inj hsome)
            omega
          · rintro rfl
            rfl
        · constructor
          · intro hnone; exact absurd hnone (by simp)
          · rintro rfl; exact False.elim (hcond ⟨ht, ht₀_odd⟩)
      have hcount_in : ∀ a b : ℕ, a ≤ b → b ≤ 2 * Q →
          infIntervalCount f a b (some r) = if a ≤ t₀ ∧ t₀ < b then 1 else 0 := by
        intro a b hab hb
        simp only [infIntervalCount]
        split_ifs with hmem
        · rw [Finset.card_eq_one]
          refine ⟨t₀, ?_⟩
          ext t
          simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨hat, htb⟩, hft⟩
            exact (hiff t (htb.trans_le hb)).mp hft
          · rintro rfl
            exact ⟨hmem, (hiff t (hmem.2.trans_le hb)).mpr rfl⟩
        · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro t ht hft
          simp only [Finset.mem_Ico] at ht
          have heq := (hiff t (ht.2.trans_le hb)).mp hft
          subst heq
          exact hmem ht
      have hcr := hcnt (some r)
      rw [hcount_in i j hij.le (hjk.le.trans hk), hcount_in j k hjk.le hk] at hcr
      rcases lt_or_ge t₀ j with ht₀j | hjt₀
      · have h1 : i ≤ t₀ ∧ t₀ < j := ⟨hit₀, ht₀j⟩
        have h2 : ¬ (j ≤ t₀ ∧ t₀ < k) := by omega
        simp only [h1, and_self, ↓reduceIte, h2, mul_one, mul_zero] at hcr
        omega
      · have h1 : ¬ (i ≤ t₀ ∧ t₀ < j) := by omega
        have h2 : j ≤ t₀ ∧ t₀ < k := ⟨hjt₀, ht₀k⟩
        simp only [h1, ↓reduceIte, h2, and_self, mul_zero, mul_one] at hcr
        omega
    · have hcard_none : (Finset.univ.filter fun t : Fin (2 * Q) => f t.1 = none).card = Q := by
        have heq : (Finset.univ.filter fun t : Fin (2 * Q) => f t.1 = none).card =
            (Finset.univ.filter fun t : Fin (2 * Q) => t.1 % 2 = 0).card := by
          congr 1
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
          split_ifs with h
          · constructor
            · intro h'; simp at h'
            · intro h'; omega
          · constructor
            · intro _; omega
            · intro _; rfl
        rw [heq]
        have hbij : (Finset.univ.filter fun t : Fin (2 * Q) => t.1 % 2 = 0).card =
            (Finset.univ : Finset (Fin Q)).card := by
          refine Finset.card_bij (fun t _ => ⟨t.1 / 2, by omega⟩) ?_ ?_ ?_
          · intro t _; exact Finset.mem_univ _
          · intro t₁ ht₁ t₂ ht₂ h
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
            simp only [Fin.mk.injEq] at h
            exact Fin.ext (by omega)
          · intro s _
            refine ⟨⟨2 * s.1, by omega⟩, by simp, Fin.ext (by simp)⟩
        rw [hbij, Finset.card_fin]
      dsimp only [X]
      rw [List.count_ofFn, List.length_ofFn, hcard_none]
      push_cast
      linarith
  · simp [X]
    omega

end Papers.arxiv_2608_07906
