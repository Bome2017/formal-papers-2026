module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walid Abdelaidoum, El-Mehdi Mehiri, Hacène
   Belbachir, "Rotating-Memory Fibonacci Numbers and Periodic Tilings", arXiv:2609.12569,
   https://arxiv.org/abs/2609.12569. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import Papers.arxiv_2609_12569.Basic

import PaperLib.Combinatorics.MatchingEnumeration.DegreeBound

/-!
# Double-Hexagon Strip Tilings and Period-3 Rotating-Memory Fibonacci Numbers (`arXiv:2609.12569`)

Combinatorial realization of the shifted period-$3$ rotating-memory Fibonacci numbers
$A_n^{(3)} = R_{n+1}^{(3)}$ as tilings of a double-hexagon strip of $n$ hexagonal cells by
single and double hexagons, corresponding to Section 7 (up to Corollary `\ref{thm:hexagon-RM}`) of
`main.tex` (`arXiv:2609.12569`).

Each cell $i \in \{0, \ldots, n - 1\}$ is embedded into the dual hexagonal lattice `ℤ × ℤ` at
`(i / 3 + (if i % 3 = 1 then 1 else 0), i / 3 + (if i % 3 = 2 then 1 else 0))`. Two distinct cells
are adjacent in the induced dual graph `doubleHexagonGraph n` if and only if their indices differ
by $1$, or differ by $2$ with the smaller index not congruent to $2 \pmod 3$. Tilings by single
and double hexagons correspond bijectively to matchings in `doubleHexagonGraph n`, so their count
$H_n$ equals `(doubleHexagonGraph n).hosoyaIndex`. Analyzing the terminal neighborhood of the
last cell according to $n \bmod 3$ yields the periodic recurrence
$H_n = H_{n-1} + H_{n-2} + H_{n-3}$ ($n \equiv 0 \pmod 3$), $H_n = H_{n-1} + 2 H_{n-2}$
($n \equiv 1 \pmod 3$), and $H_n = H_{n-1} + H_{n-2}$ ($n \equiv 2 \pmod 3$), which expands to the
same rotating recurrence as $R_{n+1}^{(3)}$ and identifies $H_n = R_{n+1}^{(3)}$ for all $n \ge 0$.

## Main declarations

* `RotatingMemoryFib.hexGridGraph`, `RotatingMemoryFib.hexStripCoord`,
  `RotatingMemoryFib.hexStripCoord_injective`, `RotatingMemoryFib.hexStripEmbed`,
  `RotatingMemoryFib.doubleHexagonGraph`, `RotatingMemoryFib.doubleHexagonGraph_adj_iff`:
  hexagonal lattice dual graph, injective strip embedding, and closed-form adjacency law.
* `RotatingMemoryFib.neighborFinset_last_mod_zero`, `RotatingMemoryFib.neighborFinset_last_one`,
  `RotatingMemoryFib.neighborFinset_last_mod_one`, `RotatingMemoryFib.neighborFinset_last_mod_two`,
  `RotatingMemoryFib.induceNeLastIso`, `RotatingMemoryFib.induceNeLastNePredIso`,
  `RotatingMemoryFib.induceNeLastNeSubThreeIsoOfModOne`,
  `RotatingMemoryFib.induce_ne_last_ne_sub_three_isolated_of_mod_zero`,
  `RotatingMemoryFib.induceNeLastNeSubThreeIsoOfModZero`,
  `RotatingMemoryFib.induceNeLastThreeIso`: terminal neighbor-finset characterizations and
  induced-subgraph isomorphisms under terminal vertex deletion.
* `RotatingMemoryFib.DoubleHexagonTiling`, `RotatingMemoryFib.doubleHexagonCount`,
  `RotatingMemoryFib.doubleHexagonCount_eq_card`, `RotatingMemoryFib.doubleHexagonCountInt`:
  double-hexagon strip tilings, tiling count $H_n$, and zero-extended integer-indexed count.
* `RotatingMemoryFib.doubleHexagonCount_zero`, `RotatingMemoryFib.doubleHexagonCount_one`,
  `RotatingMemoryFib.doubleHexagonCount_mod_zero`,
  `RotatingMemoryFib.doubleHexagonCount_mod_zero_nat`,
  `RotatingMemoryFib.doubleHexagonCount_mod_one`,
  `RotatingMemoryFib.doubleHexagonCount_mod_one_nat`,
  `RotatingMemoryFib.doubleHexagonCount_mod_two`,
  `RotatingMemoryFib.doubleHexagonCount_mod_two_nat`,
  `RotatingMemoryFib.doubleHexagonCountInt_recurrence`: periodic recurrence for $H_n$.
* `RotatingMemoryFib.doubleHexagonCount_mod_one_rotating`,
  `RotatingMemoryFib.doubleHexagonCount_eq_rotatingMemoryFib`,
  `RotatingMemoryFib.doubleHexagonCountInt_eq_rotatingMemoryFibInt`,
  `RotatingMemoryFib.doubleHexagonCount_initial_values`: identification $H_n = R_{n+1}^{(3)}$ and
  verification of the initial values $(H_0, \ldots, H_{11})$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.12569`, Section 7):
* Section `\label{sec:hexagonal}` & Figure `\label{fig:period3-hexagon-cases}`:
  `RotatingMemoryFib.hexGridGraph`, `RotatingMemoryFib.hexStripCoord`,
  `RotatingMemoryFib.hexStripEmbed`, `RotatingMemoryFib.doubleHexagonGraph`,
  `RotatingMemoryFib.doubleHexagonGraph_adj_iff`, `RotatingMemoryFib.DoubleHexagonTiling`,
  `RotatingMemoryFib.doubleHexagonCount`, `RotatingMemoryFib.doubleHexagonCountInt`,
  and the terminal neighborhood / induced-subgraph lemmas.
* Theorem `\label{thm:hexagon-recurrence}`: `RotatingMemoryFib.doubleHexagonCount_zero`,
  `RotatingMemoryFib.doubleHexagonCount_mod_zero`,
  `RotatingMemoryFib.doubleHexagonCount_mod_one`,
  `RotatingMemoryFib.doubleHexagonCount_mod_two`,
  `RotatingMemoryFib.doubleHexagonCountInt_recurrence`.
* Rotating-recurrence equivalence `\eqref{eq:A3-rotating}`:
  `RotatingMemoryFib.doubleHexagonCount_mod_one_rotating`.
* Corollary `\label{thm:hexagon-RM}` & OEIS A354541 initial values:
  `RotatingMemoryFib.doubleHexagonCount_eq_rotatingMemoryFib`,
  `RotatingMemoryFib.doubleHexagonCount_initial_values`.

-/

@[expose] public section

namespace Papers.arxiv_2609_12569.RotatingMemoryFib

/-! ### Hexagonal Lattice Dual Graph and Strip Embedding -/

section HexStripGraph

/-- The dual graph of the regular hexagonal lattice on `ℤ × ℤ`, in which `(x₁, y₁)` and
`(x₂, y₂)` are adjacent iff `(x₁ - x₂, y₁ - y₂)` lies in
`{(1, 0), (-1, 0), (0, 1), (0, -1), (1, -1), (-1, 1)}`. -/
def hexGridGraph : SimpleGraph (ℤ × ℤ) where
  Adj p q :=
    (p.1 - q.1, p.2 - q.2) ∈
      ({(1, 0), (-1, 0), (0, 1), (0, -1), (1, -1), (-1, 1)} : Set (ℤ × ℤ))
  symm := ⟨fun p q h ↦ by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h ⊢
    omega⟩
  loopless := ⟨fun p h ↦ by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
    omega⟩

/-- Definitional unfolding of `hexGridGraph`. -/
theorem hexGridGraph_def :
    hexGridGraph =
      { Adj := fun p q ↦
          (p.1 - q.1, p.2 - q.2) ∈
            ({(1, 0), (-1, 0), (0, 1), (0, -1), (1, -1), (-1, 1)} : Set (ℤ × ℤ))
        symm := ⟨fun p q h ↦ by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h ⊢
          omega⟩
        loopless := ⟨fun p h ↦ by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
          omega⟩ } :=
  rfl

/-- Characterization of adjacency in `hexGridGraph` via membership in the six-step set. -/
theorem hexGridGraph_adj_mem_iff (p q : ℤ × ℤ) :
    hexGridGraph.Adj p q ↔
      (p.1 - q.1, p.2 - q.2) ∈
        ({(1, 0), (-1, 0), (0, 1), (0, -1), (1, -1), (-1, 1)} : Set (ℤ × ℤ)) :=
  Iff.rfl

/-- Explicit coordinate-difference characterization of adjacency in `hexGridGraph`. -/
@[simp, grind =]
theorem hexGridGraph_adj_iff (p q : ℤ × ℤ) :
    hexGridGraph.Adj p q ↔
      (p.1 - q.1 = 1 ∧ p.2 - q.2 = 0) ∨ (p.1 - q.1 = -1 ∧ p.2 - q.2 = 0) ∨
        (p.1 - q.1 = 0 ∧ p.2 - q.2 = 1) ∨ (p.1 - q.1 = 0 ∧ p.2 - q.2 = -1) ∨
        (p.1 - q.1 = 1 ∧ p.2 - q.2 = -1) ∨ (p.1 - q.1 = -1 ∧ p.2 - q.2 = 1) := by
  simp [hexGridGraph_adj_mem_iff]

/-- Decidability of adjacency in `hexGridGraph`. -/
instance instDecidableRelHexGridGraphAdj : DecidableRel hexGridGraph.Adj := fun p q ↦
  decidable_of_iff
    ((p.1 - q.1 = 1 ∧ p.2 - q.2 = 0) ∨ (p.1 - q.1 = -1 ∧ p.2 - q.2 = 0) ∨
      (p.1 - q.1 = 0 ∧ p.2 - q.2 = 1) ∨ (p.1 - q.1 = 0 ∧ p.2 - q.2 = -1) ∨
      (p.1 - q.1 = 1 ∧ p.2 - q.2 = -1) ∨ (p.1 - q.1 = -1 ∧ p.2 - q.2 = 1))
    (hexGridGraph_adj_iff p q).symm

/-- Lattice coordinate of the `i`-th cell (`0`-indexed) in the double-hexagon strip. -/
def hexStripCoord (i : ℕ) : ℤ × ℤ :=
  (((i / 3 : ℕ) : ℤ) + (if i % 3 = 1 then 1 else 0),
    ((i / 3 : ℕ) : ℤ) + (if i % 3 = 2 then 1 else 0))

/-- Explicit formula for `hexStripCoord`. -/
theorem hexStripCoord_def (i : ℕ) :
    hexStripCoord i =
      (((i / 3 : ℕ) : ℤ) + (if i % 3 = 1 then 1 else 0),
        ((i / 3 : ℕ) : ℤ) + (if i % 3 = 2 then 1 else 0)) :=
  rfl

/-- Simplification of `hexStripCoord` to its lattice coordinate pair. -/
@[simp, grind =]
theorem hexStripCoord_eq (i : ℕ) :
    hexStripCoord i =
      (((i / 3 : ℕ) : ℤ) + (if i % 3 = 1 then 1 else 0),
        ((i / 3 : ℕ) : ℤ) + (if i % 3 = 2 then 1 else 0)) :=
  rfl

/-- Distinct cell indices map to distinct lattice coordinates under `hexStripCoord`. -/
theorem hexStripCoord_injective : Function.Injective hexStripCoord := by
  intro i j hij
  simp only [hexStripCoord_eq, Prod.mk.injEq] at hij
  omega

/-- Embedding of the `n` cells `Fin n` of a double-hexagon strip into `ℤ × ℤ`. -/
def hexStripEmbed (n : ℕ) : Fin n ↪ ℤ × ℤ where
  toFun i := hexStripCoord i
  inj' _ _ h := Fin.ext (hexStripCoord_injective h)

/-- Definitional unfolding of `hexStripEmbed`. -/
theorem hexStripEmbed_def (n : ℕ) :
    hexStripEmbed n =
      ⟨fun i ↦ hexStripCoord i, fun _ _ h ↦ Fin.ext (hexStripCoord_injective h)⟩ :=
  rfl

/-- Evaluation of `hexStripEmbed n` at a cell index `i : Fin n`. -/
@[simp, grind =]
theorem hexStripEmbed_apply (n : ℕ) (i : Fin n) :
    hexStripEmbed n i = hexStripCoord i :=
  rfl

/-- The dual graph of the double-hexagon strip on `n` cells (`Fin n`), obtained by pulling back
`hexGridGraph` along `hexStripEmbed n`. -/
def doubleHexagonGraph (n : ℕ) : SimpleGraph (Fin n) :=
  hexGridGraph.comap (hexStripEmbed n)

/-- Definitional unfolding of `doubleHexagonGraph`. -/
theorem doubleHexagonGraph_def (n : ℕ) :
    doubleHexagonGraph n = hexGridGraph.comap (hexStripEmbed n) :=
  rfl

/-- Decidability of adjacency in `doubleHexagonGraph n`. -/
instance instDecidableRelDoubleHexagonGraphAdj (n : ℕ) :
    DecidableRel (doubleHexagonGraph n).Adj := fun i j ↦
  inferInstanceAs (Decidable (hexGridGraph.Adj (hexStripEmbed n i) (hexStripEmbed n j)))

/-- Closed-form adjacency characterization of `doubleHexagonGraph n`: two cells are adjacent iff
their indices differ by `1`, or differ by `2` with the smaller index not congruent to `2 (mod 3)`.
-/
@[simp, grind =]
theorem doubleHexagonGraph_adj_iff (n : ℕ) (i j : Fin n) :
    (doubleHexagonGraph n).Adj i j ↔
      (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i ∨
        ((i : ℕ) + 2 = j ∧ (i : ℕ) % 3 ≠ 2) ∨
        ((j : ℕ) + 2 = i ∧ (j : ℕ) % 3 ≠ 2) := by
  rw [doubleHexagonGraph_def, SimpleGraph.comap_adj, hexStripEmbed_apply, hexStripEmbed_apply,
    hexGridGraph_adj_iff, hexStripCoord_eq, hexStripCoord_eq]
  dsimp only
  omega

end HexStripGraph

/-! ### Terminal Neighborhoods and Vertex-Deletion Isomorphisms -/

section TerminalGeometry

private lemma doubleHexagonGraph_adj_iff_val {n m : ℕ} {i j : Fin n} {i' j' : Fin m}
    (hi : (i : ℕ) = (i' : ℕ)) (hj : (j : ℕ) = (j' : ℕ)) :
    (doubleHexagonGraph n).Adj i j ↔ (doubleHexagonGraph m).Adj i' j' := by
  simp only [doubleHexagonGraph_adj_iff, hi, hj]

private lemma mem_neighborFinset_last_iff {n : ℕ} (hn : 1 ≤ n) (j : Fin n) :
    j ∈ (doubleHexagonGraph n).neighborFinset
        ((Fin.last (n - 1)).cast (Nat.sub_add_cancel hn)) ↔
      (j : ℕ) + 1 = n - 1 ∨ ((j : ℕ) + 2 = n - 1 ∧ (j : ℕ) % 3 ≠ 2) := by
  rw [SimpleGraph.mem_neighborFinset, doubleHexagonGraph_adj_iff]
  have hlast : (((Fin.last (n - 1)).cast (Nat.sub_add_cancel hn) : Fin n) : ℕ) = n - 1 := by
    simp
  rw [hlast]
  have hj : (j : ℕ) < n := j.isLt
  omega

/-- When `1 ≤ n` and `n % 3 = 0`, the last cell of `doubleHexagonGraph n` has exactly the two
neighbors `n - 2` and `n - 3`. -/
theorem neighborFinset_last_mod_zero {n : ℕ} (hn : 1 ≤ n) (hmod : n % 3 = 0) :
    (doubleHexagonGraph n).neighborFinset
        ((Fin.last (n - 1)).cast (Nat.sub_add_cancel hn)) =
      {⟨n - 2, by omega⟩, ⟨n - 3, by omega⟩} := by
  ext j
  rw [mem_neighborFinset_last_iff hn j]
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
  omega

/-- For `n = 1`, the single cell `Fin.last 0` of `doubleHexagonGraph 1` has no neighbors. -/
theorem neighborFinset_last_one :
    (doubleHexagonGraph 1).neighborFinset (Fin.last 0) = ∅ := by
  ext j
  simp only [SimpleGraph.mem_neighborFinset, doubleHexagonGraph_adj_iff, Fin.val_last,
    Finset.notMem_empty, iff_false]
  omega

/-- When `4 ≤ n` and `n % 3 = 1`, the last cell of `doubleHexagonGraph n` has exactly the two
neighbors `n - 2` and `n - 3`. -/
theorem neighborFinset_last_mod_one {n : ℕ} (hn : 4 ≤ n) (hmod : n % 3 = 1) :
    (doubleHexagonGraph n).neighborFinset
        ((Fin.last (n - 1)).cast (Nat.sub_add_cancel (by omega : 1 ≤ n))) =
      {⟨n - 2, by omega⟩, ⟨n - 3, by omega⟩} := by
  ext j
  rw [mem_neighborFinset_last_iff (by omega : 1 ≤ n) j]
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
  omega

/-- When `1 ≤ n` and `n % 3 = 2`, the last cell of `doubleHexagonGraph n` has the unique
neighbor `n - 2`. -/
theorem neighborFinset_last_mod_two {n : ℕ} (hn : 1 ≤ n) (hmod : n % 3 = 2) :
    (doubleHexagonGraph n).neighborFinset
        ((Fin.last (n - 1)).cast (Nat.sub_add_cancel hn)) =
      {⟨n - 2, by omega⟩} := by
  ext j
  rw [mem_neighborFinset_last_iff hn j]
  simp only [Finset.mem_singleton, Fin.ext_iff]
  omega

/-- Removing the last cell `n - 1` from `doubleHexagonGraph n` (`1 ≤ n`) leaves a graph
isomorphic to `doubleHexagonGraph (n - 1)`. -/
def induceNeLastIso {n : ℕ} (hn : 1 ≤ n) :
    (doubleHexagonGraph n).induce {w : Fin n | w ≠ ⟨n - 1, by omega⟩} ≃g
      doubleHexagonGraph (n - 1) where
  toFun u := ⟨u.1.1, by
    have h := u.2
    simp only [Set.mem_ofPred_eq, ne_eq, Fin.ext_iff] at h
    omega⟩
  invFun i := ⟨⟨i.1, by omega⟩, by simp only [Set.mem_ofPred_eq, ne_eq, Fin.ext_iff]; omega⟩
  left_inv _ := Subtype.ext (Fin.ext rfl)
  right_inv _ := Fin.ext rfl
  map_rel_iff' := by
    intro u v
    exact (doubleHexagonGraph_adj_iff_val rfl rfl).symm

/-- Definitional unfolding of `induceNeLastIso`. -/
theorem induceNeLastIso_def {n : ℕ} (hn : 1 ≤ n) :
    (induceNeLastIso hn).toEquiv =
      { toFun := fun u ↦ ⟨u.1.1, by
          have h := u.2
          simp only [Set.mem_ofPred_eq, ne_eq, Fin.ext_iff] at h
          omega⟩
        invFun := fun i ↦
          ⟨⟨i.1, by omega⟩, by simp only [Set.mem_ofPred_eq, ne_eq, Fin.ext_iff]; omega⟩
        left_inv := fun _ ↦ Subtype.ext (Fin.ext rfl)
        right_inv := fun _ ↦ Fin.ext rfl } :=
  rfl

/-- Evaluation of `induceNeLastIso`. -/
@[simp]
theorem induceNeLastIso_apply {n : ℕ} (hn : 1 ≤ n)
    (u : {w : Fin n | w ≠ ⟨n - 1, by omega⟩}) :
    ((induceNeLastIso hn u : Fin (n - 1)) : ℕ) = u.1.1 :=
  rfl

/-- Evaluation of `(induceNeLastIso hn).symm`. -/
@[simp]
theorem induceNeLastIso_symm_apply {n : ℕ} (hn : 1 ≤ n) (i : Fin (n - 1)) :
    (((induceNeLastIso hn).symm i : {w : Fin n | w ≠ ⟨n - 1, by omega⟩}).1 : ℕ) = i.1 :=
  rfl

/-- Removing the last two cells `n - 1` and `n - 2` from `doubleHexagonGraph n` (`2 ≤ n`) leaves a
graph isomorphic to `doubleHexagonGraph (n - 2)`. -/
def induceNeLastNePredIso {n : ℕ} (hn : 2 ≤ n) :
    (doubleHexagonGraph n).induce
        {w : Fin n | w ≠ ⟨n - 1, by omega⟩ ∧ w ≠ ⟨n - 2, by omega⟩} ≃g
      doubleHexagonGraph (n - 2) where
  toFun u := ⟨u.1.1, by
    have h := u.2
    simp only [Set.mem_ofPred_eq, ne_eq, Fin.ext_iff] at h
    omega⟩
  invFun i := ⟨⟨i.1, by omega⟩, by simp only [Set.mem_ofPred_eq, ne_eq, Fin.ext_iff]; omega⟩
  left_inv _ := Subtype.ext (Fin.ext rfl)
  right_inv _ := Fin.ext rfl
  map_rel_iff' := by
    intro u v
    exact (doubleHexagonGraph_adj_iff_val rfl rfl).symm

/-- Definitional unfolding of `induceNeLastNePredIso`. -/
theorem induceNeLastNePredIso_def {n : ℕ} (hn : 2 ≤ n) :
    (induceNeLastNePredIso hn).toEquiv =
      { toFun := fun u ↦ ⟨u.1.1, by
          have h := u.2
          simp only [Set.mem_ofPred_eq, ne_eq, Fin.ext_iff] at h
          omega⟩
        invFun := fun i ↦
          ⟨⟨i.1, by omega⟩, by simp only [Set.mem_ofPred_eq, ne_eq, Fin.ext_iff]; omega⟩
        left_inv := fun _ ↦ Subtype.ext (Fin.ext rfl)
        right_inv := fun _ ↦ Fin.ext rfl } :=
  rfl

/-- Evaluation of `induceNeLastNePredIso`. -/
@[simp]
theorem induceNeLastNePredIso_apply {n : ℕ} (hn : 2 ≤ n)
    (u : {w : Fin n | w ≠ ⟨n - 1, by omega⟩ ∧ w ≠ ⟨n - 2, by omega⟩}) :
    ((induceNeLastNePredIso hn u : Fin (n - 2)) : ℕ) = u.1.1 :=
  rfl

/-- Evaluation of `(induceNeLastNePredIso hn).symm`. -/
@[simp]
theorem induceNeLastNePredIso_symm_apply {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 2)) :
    (((induceNeLastNePredIso hn).symm i :
        {w : Fin n | w ≠ ⟨n - 1, by omega⟩ ∧ w ≠ ⟨n - 2, by omega⟩}).1 : ℕ) = i.1 :=
  rfl

/-- Removing the last three cells `n - 1`, `n - 2`, and `n - 3` from `doubleHexagonGraph n`
(`3 ≤ n`) leaves a graph isomorphic to `doubleHexagonGraph (n - 3)`. -/
def induceNeLastThreeIso {n : ℕ} (hn : 3 ≤ n) :
    (doubleHexagonGraph n).induce
        {w : Fin n |
          w ≠ ⟨n - 1, by omega⟩ ∧ w ≠ ⟨n - 2, by omega⟩ ∧ w ≠ ⟨n - 3, by omega⟩} ≃g
      doubleHexagonGraph (n - 3) where
  toFun u := ⟨u.1.1, by
    have h := u.2
    simp only [Set.mem_ofPred_eq, ne_eq, Fin.ext_iff] at h
    omega⟩
  invFun i := ⟨⟨i.1, by omega⟩, by simp only [Set.mem_ofPred_eq, ne_eq, Fin.ext_iff]; omega⟩
  left_inv _ := Subtype.ext (Fin.ext rfl)
  right_inv _ := Fin.ext rfl
  map_rel_iff' := by
    intro u v
    exact (doubleHexagonGraph_adj_iff_val rfl rfl).symm

/-- Definitional unfolding of `induceNeLastThreeIso`. -/
theorem induceNeLastThreeIso_def {n : ℕ} (hn : 3 ≤ n) :
    (induceNeLastThreeIso hn).toEquiv =
      { toFun := fun u ↦ ⟨u.1.1, by
          have h := u.2
          simp only [Set.mem_ofPred_eq, ne_eq, Fin.ext_iff] at h
          omega⟩
        invFun := fun i ↦
          ⟨⟨i.1, by omega⟩, by simp only [Set.mem_ofPred_eq, ne_eq, Fin.ext_iff]; omega⟩
        left_inv := fun _ ↦ Subtype.ext (Fin.ext rfl)
        right_inv := fun _ ↦ Fin.ext rfl } :=
  rfl

/-- Evaluation of `induceNeLastThreeIso`. -/
@[simp]
theorem induceNeLastThreeIso_apply {n : ℕ} (hn : 3 ≤ n)
    (u : {w : Fin n |
      w ≠ ⟨n - 1, by omega⟩ ∧ w ≠ ⟨n - 2, by omega⟩ ∧ w ≠ ⟨n - 3, by omega⟩}) :
    ((induceNeLastThreeIso hn u : Fin (n - 3)) : ℕ) = u.1.1 :=
  rfl

/-- Evaluation of `(induceNeLastThreeIso hn).symm`. -/
@[simp]
theorem induceNeLastThreeIso_symm_apply {n : ℕ} (hn : 3 ≤ n) (i : Fin (n - 3)) :
    (((induceNeLastThreeIso hn).symm i :
        {w : Fin n |
          w ≠ ⟨n - 1, by omega⟩ ∧ w ≠ ⟨n - 2, by omega⟩ ∧ w ≠ ⟨n - 3, by omega⟩}).1 : ℕ) = i.1 :=
  rfl

/-- When `4 ≤ n` and `n % 3 = 1`, removing cells `n - 1` and `n - 3` from `doubleHexagonGraph n`
leaves a graph isomorphic to `doubleHexagonGraph (n - 2)` (mapping cell `n - 2` to cell `n - 3`
and fixing all earlier cells). -/
def induceNeLastNeSubThreeIsoOfModOne {n : ℕ} (hn : 4 ≤ n) (hmod : n % 3 = 1) :
    (doubleHexagonGraph n).induce
        {w : Fin n | w ≠ ⟨n - 1, by omega⟩ ∧ w ≠ ⟨n - 3, by omega⟩} ≃g
      doubleHexagonGraph (n - 2) where
  toFun u :=
    ⟨if (u.1 : ℕ) = n - 2 then n - 3 else u.1.1, by
      have h := u.2
      simp only [Set.mem_ofPred_eq, ne_eq, Fin.ext_iff] at h
      split_ifs <;> omega⟩
  invFun i :=
    ⟨⟨if (i : ℕ) = n - 3 then n - 2 else i.1, by split_ifs <;> omega⟩, by
      simp only [Set.mem_ofPred_eq, ne_eq, Fin.ext_iff]
      split_ifs <;> omega⟩
  left_inv u := by
    have h := u.2
    simp only [Set.mem_ofPred_eq, ne_eq, Fin.ext_iff] at h
    apply Subtype.ext
    apply Fin.ext
    dsimp only
    split_ifs <;> omega
  right_inv i := by
    apply Fin.ext
    dsimp only
    split_ifs <;> omega
  map_rel_iff' := by
    intro u v
    have hu := u.2
    have hv := v.2
    simp only [Set.mem_ofPred_eq, ne_eq, Fin.ext_iff] at hu hv
    simp only [Equiv.coe_fn_mk, SimpleGraph.induce_adj, doubleHexagonGraph_adj_iff]
    split_ifs <;> omega

/-- Definitional unfolding of `induceNeLastNeSubThreeIsoOfModOne`. -/
theorem induceNeLastNeSubThreeIsoOfModOne_def {n : ℕ} (hn : 4 ≤ n) (hmod : n % 3 = 1) :
    (induceNeLastNeSubThreeIsoOfModOne hn hmod).toEquiv =
      { toFun := fun u ↦ ⟨if (u.1 : ℕ) = n - 2 then n - 3 else u.1.1, by
          have h := u.2
          simp only [Set.mem_ofPred_eq, ne_eq, Fin.ext_iff] at h
          split_ifs <;> omega⟩
        invFun := fun i ↦
          ⟨⟨if (i : ℕ) = n - 3 then n - 2 else i.1, by split_ifs <;> omega⟩, by
            simp only [Set.mem_ofPred_eq, ne_eq, Fin.ext_iff]
            split_ifs <;> omega⟩
        left_inv := (induceNeLastNeSubThreeIsoOfModOne hn hmod).left_inv
        right_inv := (induceNeLastNeSubThreeIsoOfModOne hn hmod).right_inv } :=
  rfl

/-- Evaluation of `induceNeLastNeSubThreeIsoOfModOne`. -/
@[simp]
theorem induceNeLastNeSubThreeIsoOfModOne_apply {n : ℕ} (hn : 4 ≤ n) (hmod : n % 3 = 1)
    (u : {w : Fin n | w ≠ ⟨n - 1, by omega⟩ ∧ w ≠ ⟨n - 3, by omega⟩}) :
    ((induceNeLastNeSubThreeIsoOfModOne hn hmod u : Fin (n - 2)) : ℕ) =
      if (u.1 : ℕ) = n - 2 then n - 3 else u.1.1 :=
  rfl

/-- Evaluation of `(induceNeLastNeSubThreeIsoOfModOne hn hmod).symm`. -/
@[simp]
theorem induceNeLastNeSubThreeIsoOfModOne_symm_apply {n : ℕ} (hn : 4 ≤ n) (hmod : n % 3 = 1)
    (i : Fin (n - 2)) :
    (((induceNeLastNeSubThreeIsoOfModOne hn hmod).symm i :
        {w : Fin n | w ≠ ⟨n - 1, by omega⟩ ∧ w ≠ ⟨n - 3, by omega⟩}).1 : ℕ) =
      if (i : ℕ) = n - 3 then n - 2 else i.1 :=
  rfl

/-- When `3 ≤ n` and `n % 3 = 0`, removing cells `n - 1` and `n - 3` from `doubleHexagonGraph n`
leaves cell `n - 2` isolated from all remaining cells. -/
theorem induce_ne_last_ne_sub_three_isolated_of_mod_zero {n : ℕ} (hn : 3 ≤ n) (hmod : n % 3 = 0)
    (u : {w : Fin n | w ≠ ⟨n - 1, by omega⟩ ∧ w ≠ ⟨n - 3, by omega⟩}) :
    ¬ ((doubleHexagonGraph n).induce
        {w : Fin n | w ≠ ⟨n - 1, by omega⟩ ∧ w ≠ ⟨n - 3, by omega⟩}).Adj
      ⟨⟨n - 2, by omega⟩, by simp only [Set.mem_ofPred_eq, ne_eq, Fin.ext_iff]; omega⟩ u := by
  have hu := u.2
  simp only [Set.mem_ofPred_eq, ne_eq, Fin.ext_iff] at hu
  simp only [SimpleGraph.induce_adj, doubleHexagonGraph_adj_iff]
  omega

/-- When `3 ≤ n` and `n % 3 = 0`, removing cells `n - 1` and `n - 3` from `doubleHexagonGraph n`
yields a graph isomorphic to the disjoint union of `doubleHexagonGraph (n - 3)` and an isolated
vertex `⊥ : SimpleGraph Unit` (corresponding to cell `n - 2`). -/
def induceNeLastNeSubThreeIsoOfModZero {n : ℕ} (hn : 3 ≤ n) (hmod : n % 3 = 0) :
    (doubleHexagonGraph n).induce
        {w : Fin n | w ≠ ⟨n - 1, by omega⟩ ∧ w ≠ ⟨n - 3, by omega⟩} ≃g
      doubleHexagonGraph (n - 3) ⊕g (⊥ : SimpleGraph Unit) where
  toFun u :=
    if h : (u.1 : ℕ) = n - 2 then Sum.inr ()
    else Sum.inl ⟨u.1.1, by
      have hu := u.2
      simp only [Set.mem_ofPred_eq, ne_eq, Fin.ext_iff] at hu
      omega⟩
  invFun x :=
    match x with
    | Sum.inl i => ⟨⟨i.1, by omega⟩, by simp only [Set.mem_ofPred_eq, ne_eq, Fin.ext_iff]; omega⟩
    | Sum.inr () =>
      ⟨⟨n - 2, by omega⟩, by simp only [Set.mem_ofPred_eq, ne_eq, Fin.ext_iff]; omega⟩
  left_inv u := by
    have hu := u.2
    simp only [Set.mem_ofPred_eq, ne_eq, Fin.ext_iff] at hu
    apply Subtype.ext
    apply Fin.ext
    dsimp only
    split_ifs with h <;> simp [h]
  right_inv x := by
    rcases x with i | ⟨⟩
    · have hi : ¬ (i : ℕ) = n - 2 := by omega
      simp [hi]
    · simp
  map_rel_iff' := by
    intro u v
    have hu := u.2
    have hv := v.2
    simp only [Set.mem_ofPred_eq, ne_eq, Fin.ext_iff] at hu hv
    simp only [Equiv.coe_fn_mk, SimpleGraph.induce_adj]
    split_ifs with h1 h2
    · simp [doubleHexagonGraph_adj_iff]
      omega
    · simp [doubleHexagonGraph_adj_iff]
      omega
    · simp [doubleHexagonGraph_adj_iff]
      omega
    · simp only [SimpleGraph.sum_adj_inl, doubleHexagonGraph_adj_iff]

/-- Definitional unfolding of `induceNeLastNeSubThreeIsoOfModZero`. -/
theorem induceNeLastNeSubThreeIsoOfModZero_def {n : ℕ} (hn : 3 ≤ n) (hmod : n % 3 = 0) :
    (induceNeLastNeSubThreeIsoOfModZero hn hmod).toEquiv =
      { toFun := fun u ↦
          if h : (u.1 : ℕ) = n - 2 then Sum.inr ()
          else Sum.inl ⟨u.1.1, by
            have hu := u.2
            simp only [Set.mem_ofPred_eq, ne_eq, Fin.ext_iff] at hu
            omega⟩
        invFun := fun x ↦
          match x with
          | Sum.inl i =>
            ⟨⟨i.1, by omega⟩, by simp only [Set.mem_ofPred_eq, ne_eq, Fin.ext_iff]; omega⟩
          | Sum.inr () =>
            ⟨⟨n - 2, by omega⟩, by simp only [Set.mem_ofPred_eq, ne_eq, Fin.ext_iff]; omega⟩
        left_inv := (induceNeLastNeSubThreeIsoOfModZero hn hmod).left_inv
        right_inv := (induceNeLastNeSubThreeIsoOfModZero hn hmod).right_inv } :=
  rfl

/-- Evaluation of `induceNeLastNeSubThreeIsoOfModZero`. -/
@[simp]
theorem induceNeLastNeSubThreeIsoOfModZero_apply {n : ℕ} (hn : 3 ≤ n) (hmod : n % 3 = 0)
    (u : {w : Fin n | w ≠ ⟨n - 1, by omega⟩ ∧ w ≠ ⟨n - 3, by omega⟩}) :
    induceNeLastNeSubThreeIsoOfModZero hn hmod u =
      if h : (u.1 : ℕ) = n - 2 then Sum.inr ()
      else Sum.inl ⟨u.1.1, by
        have hu := u.2
        simp only [Set.mem_ofPred_eq, ne_eq, Fin.ext_iff] at hu
        omega⟩ :=
  rfl

/-- Evaluation of `(induceNeLastNeSubThreeIsoOfModZero hn hmod).symm` on `Sum.inl`. -/
@[simp]
theorem induceNeLastNeSubThreeIsoOfModZero_symm_inl {n : ℕ} (hn : 3 ≤ n) (hmod : n % 3 = 0)
    (i : Fin (n - 3)) :
    (((induceNeLastNeSubThreeIsoOfModZero hn hmod).symm (Sum.inl i) :
        {w : Fin n | w ≠ ⟨n - 1, by omega⟩ ∧ w ≠ ⟨n - 3, by omega⟩}).1 : ℕ) = i.1 :=
  rfl

/-- Evaluation of `(induceNeLastNeSubThreeIsoOfModZero hn hmod).symm` on `Sum.inr`. -/
@[simp]
theorem induceNeLastNeSubThreeIsoOfModZero_symm_inr {n : ℕ} (hn : 3 ≤ n) (hmod : n % 3 = 0) :
    (((induceNeLastNeSubThreeIsoOfModZero hn hmod).symm (Sum.inr ()) :
        {w : Fin n | w ≠ ⟨n - 1, by omega⟩ ∧ w ≠ ⟨n - 3, by omega⟩}).1 : ℕ) = n - 2 :=
  rfl

end TerminalGeometry

/-! ### Double-Hexagon Strip Tilings and Tiling Counts -/

section TilingsAndCounts

/-- Tilings of a double-hexagon strip of `n` hexagonal cells by single and double hexagons,
represented as matchings of `doubleHexagonGraph n` (each edge in `M` is a double hexagon on
adjacent cells, and each unmatched cell is a single hexagon). -/
def DoubleHexagonTiling (n : ℕ) : Type :=
  {M : Finset (Sym2 (Fin n)) // M ∈ (doubleHexagonGraph n).matchingFinsets}

/-- Definitional unfolding of `DoubleHexagonTiling`. -/
theorem doubleHexagonTiling_def (n : ℕ) :
    DoubleHexagonTiling n =
      {M : Finset (Sym2 (Fin n)) // M ∈ (doubleHexagonGraph n).matchingFinsets} :=
  rfl

/-- Extensionality for `DoubleHexagonTiling n`: two tilings are equal iff their underlying edge
finsets coincide. -/
@[ext]
theorem doubleHexagonTiling_ext {n : ℕ} {T₁ T₂ : DoubleHexagonTiling n} (h : T₁.1 = T₂.1) :
    T₁ = T₂ :=
  Subtype.ext h

/-- Every `T : DoubleHexagonTiling n` has underlying edge set forming a matching in
`doubleHexagonGraph n`. -/
theorem doubleHexagonTiling_isMatchingSet (n : ℕ) (T : DoubleHexagonTiling n) :
    (doubleHexagonGraph n).IsMatchingSet (T.1 : Set (Sym2 (Fin n))) :=
  (SimpleGraph.mem_matchingFinsets (doubleHexagonGraph n) T.1).mp T.2

/-- Every double hexagon `s(i, j)` in a tiling `T : DoubleHexagonTiling n` joins adjacent cells
in `doubleHexagonGraph n`. -/
theorem doubleHexagonTiling_double_adj {n : ℕ} (T : DoubleHexagonTiling n) {i j : Fin n}
    (h : s(i, j) ∈ T.1) : (doubleHexagonGraph n).Adj i j :=
  (doubleHexagonTiling_isMatchingSet n T).1 (Finset.mem_coe.mpr h)

/-- Distinct double hexagons in a tiling `T : DoubleHexagonTiling n` cover disjoint cell sets. -/
theorem doubleHexagonTiling_pairwise_disjoint {n : ℕ} (T : DoubleHexagonTiling n) :
    (T.1 : Set (Sym2 (Fin n))).Pairwise fun e₁ e₂ ↦
      Disjoint (e₁ : Set (Fin n)) (e₂ : Set (Fin n)) :=
  (doubleHexagonTiling_isMatchingSet n T).2

/-- Decidable equality on `DoubleHexagonTiling n`. -/
instance instDecidableEqDoubleHexagonTiling (n : ℕ) : DecidableEq (DoubleHexagonTiling n) :=
  inferInstanceAs
    (DecidableEq {M : Finset (Sym2 (Fin n)) // M ∈ (doubleHexagonGraph n).matchingFinsets})

/-- Finiteness of `DoubleHexagonTiling n`. -/
noncomputable instance instFintypeDoubleHexagonTiling (n : ℕ) : Fintype (DoubleHexagonTiling n) :=
  inferInstanceAs
    (Fintype {M : Finset (Sym2 (Fin n)) // M ∈ (doubleHexagonGraph n).matchingFinsets})

/-- Default inhabitant of `DoubleHexagonTiling n`: the all-single-hexagons tiling `∅`. -/
instance instInhabitedDoubleHexagonTiling (n : ℕ) : Inhabited (DoubleHexagonTiling n) :=
  ⟨⟨∅, SimpleGraph.empty_mem_matchingFinsets (doubleHexagonGraph n)⟩⟩

/-- The underlying matching finset of `(default : DoubleHexagonTiling n)` is `∅`. -/
@[simp]
theorem doubleHexagonTiling_default_val (n : ℕ) :
    (default : DoubleHexagonTiling n).1 = ∅ :=
  rfl

/-- Number `H_n` of single/double-hexagon tilings of a double-hexagon strip of `n` cells, equal
to the Hosoya index `(doubleHexagonGraph n).hosoyaIndex`. -/
noncomputable def doubleHexagonCount (n : ℕ) : ℕ :=
  (doubleHexagonGraph n).hosoyaIndex

/-- Definitional unfolding of `doubleHexagonCount`. -/
theorem doubleHexagonCount_def (n : ℕ) :
    doubleHexagonCount n = (doubleHexagonGraph n).hosoyaIndex :=
  rfl

/-- `doubleHexagonCount n` equals the cardinality of `DoubleHexagonTiling n`. -/
theorem doubleHexagonCount_eq_card (n : ℕ) :
    doubleHexagonCount n = Fintype.card (DoubleHexagonTiling n) := by
  rw [doubleHexagonCount_def, SimpleGraph.hosoyaIndex_def]
  exact (Fintype.card_coe (doubleHexagonGraph n).matchingFinsets).symm.trans
    (Fintype.card_congr (Equiv.refl _))

/-- Every `doubleHexagonCount n` is strictly positive. -/
theorem doubleHexagonCount_pos (n : ℕ) : 0 < doubleHexagonCount n := by
  rw [doubleHexagonCount_def]
  exact (doubleHexagonGraph n).one_le_hosoyaIndex

/-- For `n = 0`, the empty double-hexagon strip has `H_0 = 1` tiling. -/
@[simp, grind =]
theorem doubleHexagonCount_zero : doubleHexagonCount 0 = 1 := by
  rw [doubleHexagonCount_def, Subsingleton.elim (doubleHexagonGraph 0) ⊥]
  exact SimpleGraph.hosoyaIndex_bot

/-- For `n = 1`, the single-cell strip has `H_1 = 1` tiling. -/
@[simp, grind =]
theorem doubleHexagonCount_one : doubleHexagonCount 1 = 1 := by
  rw [doubleHexagonCount_def, Subsingleton.elim (doubleHexagonGraph 1) ⊥]
  exact SimpleGraph.hosoyaIndex_bot

/-- Integer-indexed double-hexagon tiling count `H_m`, returning `0` on negative indices `m < 0`. -/
noncomputable def doubleHexagonCountInt (m : ℤ) : ℕ :=
  if 0 ≤ m then doubleHexagonCount m.toNat else 0

/-- Explicit formula for `doubleHexagonCountInt`. -/
theorem doubleHexagonCountInt_def (m : ℤ) :
    doubleHexagonCountInt m = if 0 ≤ m then doubleHexagonCount m.toNat else 0 :=
  rfl

/-- On nonnegative integers `n : ℕ`, `doubleHexagonCountInt n` coincides with
`doubleHexagonCount n`. -/
@[simp, grind =]
theorem doubleHexagonCountInt_ofNat (n : ℕ) :
    doubleHexagonCountInt (n : ℤ) = doubleHexagonCount n := by
  simp [doubleHexagonCountInt_def]

/-- On negative integers `m < 0`, `doubleHexagonCountInt m = 0`. -/
@[simp, grind =]
theorem doubleHexagonCountInt_of_neg {m : ℤ} (hm : m < 0) :
    doubleHexagonCountInt m = 0 := by
  simp [doubleHexagonCountInt_def, not_le.mpr hm]

end TilingsAndCounts

/-! ### Periodic Recurrence for Double-Hexagon Strip Tilings -/

section PeriodicRecurrence

private lemma doubleHexagonCount_branch_eq {n : ℕ} (hn : 1 ≤ n) :
    doubleHexagonCount n =
      ((doubleHexagonGraph n).induce {w : Fin n | w ≠ ⟨n - 1, by omega⟩}).hosoyaIndex +
        ∑ u ∈ (doubleHexagonGraph n).neighborFinset
            ((Fin.last (n - 1)).cast (Nat.sub_add_cancel hn)),
          ((doubleHexagonGraph n).induce
            {w : Fin n | w ≠ ⟨n - 1, by omega⟩ ∧ w ≠ u}).hosoyaIndex := by
  rw [doubleHexagonCount_def]
  have hv : (Fin.last (n - 1)).cast (Nat.sub_add_cancel hn) = ⟨n - 1, by omega⟩ :=
    Fin.ext (by simp)
  rw [hv]
  exact (doubleHexagonGraph n).hosoyaIndex_eq_induce_add_sum_neighbors ⟨n - 1, by omega⟩

/-- Recurrence in `ℕ` for `n % 3 = 0` (`3 ≤ n`): `H_n = H_{n-1} + H_{n-2} + H_{n-3}`. -/
theorem doubleHexagonCount_mod_zero_nat {n : ℕ} (hn : 3 ≤ n) (hmod : n % 3 = 0) :
    doubleHexagonCount n =
      doubleHexagonCount (n - 1) + doubleHexagonCount (n - 2) + doubleHexagonCount (n - 3) := by
  rw [doubleHexagonCount_branch_eq (by omega : 1 ≤ n),
    neighborFinset_last_mod_zero (by omega : 1 ≤ n) hmod,
    Finset.sum_pair (Fin.ne_of_val_ne (by omega : n - 2 ≠ n - 3)),
    (induceNeLastIso (by omega : 1 ≤ n)).hosoyaIndex_eq,
    (induceNeLastNePredIso (by omega : 2 ≤ n)).hosoyaIndex_eq,
    (induceNeLastNeSubThreeIsoOfModZero hn hmod).hosoyaIndex_eq,
    SimpleGraph.hosoyaIndex_sum, SimpleGraph.hosoyaIndex_bot, mul_one]
  simp only [doubleHexagonCount_def, add_assoc]

/-- Integer-indexed recurrence for `1 ≤ n` and `n % 3 = 0`:
`H_n = H_{n-1} + H_{n-2} + H_{n-3}`. -/
theorem doubleHexagonCount_mod_zero {n : ℕ} (hn : 1 ≤ n) (hmod : n % 3 = 0) :
    doubleHexagonCountInt n =
      doubleHexagonCountInt ((n : ℤ) - 1) + doubleHexagonCountInt ((n : ℤ) - 2) +
        doubleHexagonCountInt ((n : ℤ) - 3) := by
  have hn3 : 3 ≤ n := by omega
  have h1 : (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) := by omega
  have h2 : (n : ℤ) - 2 = ((n - 2 : ℕ) : ℤ) := by omega
  have h3 : (n : ℤ) - 3 = ((n - 3 : ℕ) : ℤ) := by omega
  rw [doubleHexagonCountInt_ofNat, h1, h2, h3, doubleHexagonCountInt_ofNat,
    doubleHexagonCountInt_ofNat, doubleHexagonCountInt_ofNat]
  exact doubleHexagonCount_mod_zero_nat hn3 hmod

/-- Recurrence in `ℕ` for `n % 3 = 1` (`2 ≤ n`): `H_n = H_{n-1} + 2 * H_{n-2}`. -/
theorem doubleHexagonCount_mod_one_nat {n : ℕ} (hn : 2 ≤ n) (hmod : n % 3 = 1) :
    doubleHexagonCount n = doubleHexagonCount (n - 1) + 2 * doubleHexagonCount (n - 2) := by
  have hn4 : 4 ≤ n := by omega
  rw [doubleHexagonCount_branch_eq (by omega : 1 ≤ n),
    neighborFinset_last_mod_one hn4 hmod,
    Finset.sum_pair (Fin.ne_of_val_ne (by omega : n - 2 ≠ n - 3)),
    (induceNeLastIso (by omega : 1 ≤ n)).hosoyaIndex_eq,
    (induceNeLastNePredIso hn).hosoyaIndex_eq,
    (induceNeLastNeSubThreeIsoOfModOne hn4 hmod).hosoyaIndex_eq]
  simp only [doubleHexagonCount_def, two_mul]

/-- Integer-indexed recurrence for `1 ≤ n` and `n % 3 = 1`: `H_n = H_{n-1} + 2 * H_{n-2}`. -/
theorem doubleHexagonCount_mod_one {n : ℕ} (hn : 1 ≤ n) (hmod : n % 3 = 1) :
    doubleHexagonCountInt n =
      doubleHexagonCountInt ((n : ℤ) - 1) + 2 * doubleHexagonCountInt ((n : ℤ) - 2) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp [doubleHexagonCountInt_def]
  · have h1 : (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) := by omega
    have h2 : (n : ℤ) - 2 = ((n - 2 : ℕ) : ℤ) := by omega
    rw [doubleHexagonCountInt_ofNat, h1, h2, doubleHexagonCountInt_ofNat,
      doubleHexagonCountInt_ofNat]
    exact doubleHexagonCount_mod_one_nat hn2 hmod

/-- Recurrence in `ℕ` for `n % 3 = 2` (`2 ≤ n`): `H_n = H_{n-1} + H_{n-2}`. -/
theorem doubleHexagonCount_mod_two_nat {n : ℕ} (hn : 2 ≤ n) (hmod : n % 3 = 2) :
    doubleHexagonCount n = doubleHexagonCount (n - 1) + doubleHexagonCount (n - 2) := by
  rw [doubleHexagonCount_branch_eq (by omega : 1 ≤ n),
    neighborFinset_last_mod_two (by omega : 1 ≤ n) hmod,
    Finset.sum_singleton,
    (induceNeLastIso (by omega : 1 ≤ n)).hosoyaIndex_eq,
    (induceNeLastNePredIso hn).hosoyaIndex_eq]
  simp only [doubleHexagonCount_def]

/-- Integer-indexed recurrence for `1 ≤ n` and `n % 3 = 2`: `H_n = H_{n-1} + H_{n-2}`. -/
theorem doubleHexagonCount_mod_two {n : ℕ} (hn : 1 ≤ n) (hmod : n % 3 = 2) :
    doubleHexagonCountInt n =
      doubleHexagonCountInt ((n : ℤ) - 1) + doubleHexagonCountInt ((n : ℤ) - 2) := by
  have hn2 : 2 ≤ n := by omega
  have h1 : (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) := by omega
  have h2 : (n : ℤ) - 2 = ((n - 2 : ℕ) : ℤ) := by omega
  rw [doubleHexagonCountInt_ofNat, h1, h2, doubleHexagonCountInt_ofNat,
    doubleHexagonCountInt_ofNat]
  exact doubleHexagonCount_mod_two_nat hn2 hmod

/-- Combined periodic recurrence for `doubleHexagonCountInt` for all `1 ≤ n`. -/
theorem doubleHexagonCountInt_recurrence {n : ℕ} (hn : 1 ≤ n) :
    doubleHexagonCountInt n =
      if n % 3 = 0 then
        doubleHexagonCountInt ((n : ℤ) - 1) + doubleHexagonCountInt ((n : ℤ) - 2) +
          doubleHexagonCountInt ((n : ℤ) - 3)
      else if n % 3 = 1 then
        doubleHexagonCountInt ((n : ℤ) - 1) + 2 * doubleHexagonCountInt ((n : ℤ) - 2)
      else
        doubleHexagonCountInt ((n : ℤ) - 1) + doubleHexagonCountInt ((n : ℤ) - 2) := by
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · simp [h0, doubleHexagonCount_mod_zero hn h0]
  · simp [h1, doubleHexagonCount_mod_one hn h1]
  · simp [h2, doubleHexagonCount_mod_two hn h2]

end PeriodicRecurrence

/-! ### Identification with Period-3 Rotating-Memory Fibonacci Numbers -/

section Identification

/-- Expansion of the `n % 3 = 1` branch (`1 ≤ n`) of `doubleHexagonCountInt` into the four-term
rotating-memory step `H_n = H_{n-1} + H_{n-2} + H_{n-3} + H_{n-4}`. -/
theorem doubleHexagonCount_mod_one_rotating {n : ℕ} (hn : 1 ≤ n) (hmod : n % 3 = 1) :
    doubleHexagonCountInt n =
      doubleHexagonCountInt ((n : ℤ) - 1) + doubleHexagonCountInt ((n : ℤ) - 2) +
        doubleHexagonCountInt ((n : ℤ) - 3) + doubleHexagonCountInt ((n : ℤ) - 4) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp [doubleHexagonCountInt_def]
  · have hn4 : 4 ≤ n := by omega
    have hsub2_cast : (n : ℤ) - 2 = ((n - 2 : ℕ) : ℤ) := by omega
    have hsub3_cast : (n : ℤ) - 3 = (((n - 2 : ℕ) : ℤ) - 1) := by omega
    have hsub4_cast : (n : ℤ) - 4 = (((n - 2 : ℕ) : ℤ) - 2) := by omega
    have hstep2 := doubleHexagonCount_mod_two (n := n - 2) (by omega) (by omega)
    rw [doubleHexagonCount_mod_one hn hmod, hsub2_cast, hstep2, ← hsub3_cast, ← hsub4_cast]
    ring

/-- The number of double-hexagon strip tilings of length `n` equals the shifted period-`3`
rotating-memory Fibonacci number `rotatingMemoryFib 3 (n + 1)`. -/
theorem doubleHexagonCount_eq_rotatingMemoryFib (n : ℕ) :
    doubleHexagonCount n = rotatingMemoryFib 3 (n + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · simp
    · set k := m + 1
      have hk1 : 1 ≤ k := by omega
      have hk_int :
          doubleHexagonCountInt k = rotatingMemoryFibInt 3 ((k : ℤ) + 1) := by
        have hm2 : 2 ≤ k + 1 := by omega
        have ih_sub : ∀ j : ℕ, 1 ≤ j → j ≤ 4 →
            doubleHexagonCountInt ((k : ℤ) - j) =
              rotatingMemoryFibInt 3 ((k : ℤ) + 1 - j) := by
          intro j hj1 hj4
          by_cases hjk : j ≤ k
          · have hcast1 : (k : ℤ) - j = ((k - j : ℕ) : ℤ) := by omega
            have hcast2 : (k : ℤ) + 1 - j = ((k - j + 1 : ℕ) : ℤ) := by omega
            rw [hcast1, hcast2, doubleHexagonCountInt_ofNat, rotatingMemoryFibInt_ofNat]
            exact ih (k - j) (by omega)
          · have hneg1 : (k : ℤ) - j < 0 := by omega
            have hneg2 : (k : ℤ) + 1 - j ≤ 0 := by omega
            rw [doubleHexagonCountInt_of_neg hneg1]
            rcases eq_or_lt_of_le hneg2 with hzero | hlt
            · rw [hzero, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, rotatingMemoryFibInt_ofNat,
                rotatingMemoryFib_zero]
            · rw [rotatingMemoryFibInt_of_neg 3 hlt]
        have h1 := ih_sub 1 (by omega) (by omega)
        have h2 := ih_sub 2 (by omega) (by omega)
        have h3 := ih_sub 3 (by omega) (by omega)
        have h4 := ih_sub 4 (by omega) (by omega)
        simp only [Nat.cast_one, Nat.cast_ofNat] at h1 h2 h3 h4
        have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
        rcases hmod with h0 | h1m | h2m
        · have hmod_succ : (k + 1) % 3 = 1 := by omega
          rw [doubleHexagonCount_mod_zero hk1 h0,
            show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by omega,
            rotatingMemoryFibInt_three_mod_one hm2 hmod_succ,
            show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by omega, h1, h2, h3]
        · have hmod_succ : (k + 1) % 3 = 2 := by omega
          rw [doubleHexagonCount_mod_one_rotating hk1 h1m,
            show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by omega,
            rotatingMemoryFibInt_three_mod_two hm2 hmod_succ,
            show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by omega, h1, h2, h3, h4]
        · have hmod_succ : (k + 1) % 3 = 0 := by omega
          rw [doubleHexagonCount_mod_two hk1 h2m,
            show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by omega,
            rotatingMemoryFibInt_three_mod_zero hm2 hmod_succ,
            show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by omega, h1, h2]
      have hcast : ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) := by omega
      rw [doubleHexagonCountInt_ofNat, hcast, rotatingMemoryFibInt_ofNat] at hk_int
      exact hk_int

/-- Integer-indexed version of the identification: `doubleHexagonCountInt m` coincides with
`rotatingMemoryFibInt 3 (m + 1)` for all `m : ℤ`. -/
theorem doubleHexagonCountInt_eq_rotatingMemoryFibInt (m : ℤ) :
    doubleHexagonCountInt m = rotatingMemoryFibInt 3 (m + 1) := by
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · have hm_neg1 : m < 0 := hm
    have hm_le : m + 1 ≤ 0 := by omega
    rw [doubleHexagonCountInt_of_neg hm_neg1]
    rcases eq_or_lt_of_le hm_le with h0 | hlt
    · rw [h0, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, rotatingMemoryFibInt_ofNat,
        rotatingMemoryFib_zero]
    · rw [rotatingMemoryFibInt_of_neg 3 hlt]
  · simp [doubleHexagonCountInt_def, rotatingMemoryFibInt_def]
  · have hnonneg : 0 ≤ m := by omega
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hnonneg
    have hcast : ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) := by omega
    rw [doubleHexagonCountInt_ofNat, hcast, rotatingMemoryFibInt_ofNat]
    exact doubleHexagonCount_eq_rotatingMemoryFib n

/-- Initial values `(H_0, ..., H_{11})` of the double-hexagon strip tiling counts matching OEIS
sequence A354541. -/
theorem doubleHexagonCount_initial_values :
    List.ofFn (fun i : Fin 12 ↦ doubleHexagonCount i) =
      [1, 1, 2, 4, 8, 12, 24, 48, 72, 144, 288, 432] := by
  have hrow := table_row_three
  have hdrop : List.ofFn (fun i : Fin 12 ↦ rotatingMemoryFib 3 (i + 1)) =
      ((List.ofFn (fun i : Fin 17 ↦ rotatingMemoryFib 3 i)).drop 1).take 12 := by
    refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
    simp [Nat.add_comm]
  have hvals : ((List.ofFn (fun i : Fin 17 ↦ rotatingMemoryFib 3 i)).drop 1).take 12 =
      [1, 1, 2, 4, 8, 12, 24, 48, 72, 144, 288, 432] := by
    rw [hrow]
    decide
  calc
    List.ofFn (fun i : Fin 12 ↦ doubleHexagonCount i)
        = List.ofFn (fun i : Fin 12 ↦ rotatingMemoryFib 3 (i + 1)) := by
          refine congrArg List.ofFn (funext fun i ↦ ?_)
          exact doubleHexagonCount_eq_rotatingMemoryFib i
    _ = [1, 1, 2, 4, 8, 12, 24, 48, 72, 144, 288, 432] := hdrop.trans hvals

end Identification

end Papers.arxiv_2609_12569.RotatingMemoryFib
