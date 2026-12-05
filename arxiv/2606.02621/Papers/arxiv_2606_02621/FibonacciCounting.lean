module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel-Alejandro Reyes Jiménez, "A
   Fibonacci theorem for Collatz trajectories via modular graph structure", arXiv:2606.02621,
   https://arxiv.org/abs/2606.02621. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_02621.GraphStructure
public import Papers.arxiv_2606_02621.CycleFlow
public import PaperLib.Combinatorics.Digraph.WalkCounting
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Transfer Matrix Powers, Fibonacci Walk Counting, and Asymptotic Densities

This module formalizes the remaining enumerative and asymptotic results of Section 4 of
arXiv:2606.02621 under standard Lean axioms (`0 sorry`, zero custom axioms):

1. **Transfer matrix powers & Lucas numbers**: closed-form
   Fibonacci formulas for $A_{\mathcal{H}_4}^n$ and $A_{\mathcal{H}_1}^n$ ($n \ge 1$), entrywise
   Fibonacci recurrence, trace identity
   $\mathrm{tr}(A_{\mathcal{H}_4}^n) = 2F_{n-1} + F_n = L_n$, and total entry sum
   $\sum_{i, j} (A_{\mathcal{H}_4}^n)_{i, j} = F_{n+4}$.
2. **Walk counts and the Fibonacci Theorem**:
   exact Fibonacci counts $F(\ell + 1)$, $F(\ell + 2)$, and $F(\ell + 3)$ for length-$\ell$ walks
   in $\mathcal{H}_4$ and $\mathcal{H}_1$, explicit bijections between odd integers in
   $\{1, \dots, 2^m\}$ avoiding vertex $4$ (respectively vertex $1$) at levels $2 \le i \le m$ and
   length-$(m - 2)$ walks starting in $\{2, 5\}$, and exact count $F(m + 1)$ for all $m \ge 1$.
3. **Explicit example at $m = 4$**: exact verification that among the $8$
   odd integers in $\{1, \dots, 16\}$, $3, 5, 13$ visit vertex $4$ while $\{1, 7, 9, 11, 15\}$
   avoid it with suffixes $(2, 1, 2), (5, 5, 2), (2, 1, 5), (5, 2, 1), (5, 5, 5)$.
4. **Asymptotic decay and vertex indispensability densities (`\label{cor:fibonacci-densidad}`,
   `\label{thm:indispensabilidad}(iii)`)**: Binet asymptotic equivalence
   $F(m + 1) / 2^{m - 1} \sim (2\varphi / \sqrt{5})(\varphi / 2)^m \to 0$, exact counts $1$ (for
   $v = 2$) and $2^{\lfloor (m - 1)/2 \rfloor}$ (for $v = 5$) bounded by
   $\rho(\mathcal{H}_v)^{m - 1}$, and exponential decay $O((\rho(\mathcal{H}_v) / 2)^m) \to 0$
   for every $v \in \{1, 2, 4, 5\}$.

## Main declarations

- **Transfer matrix powers**: `fibShifted`, `fibShifted_def`,
  `fibShifted_zero`, `fibShifted_one`, `fibShifted_two`, `fibShifted_add_two`,
  `adjMatrixH4_pow`, `adjMatrixH4_pow_add_two`, `lucas`, `lucas_eq_fib_add`,
  `trace_adjMatrixH4_pow`, `sum_adjMatrixH4_pow`, `adjMatrixH1_pow`, `adjMatrixH1_pow_add_two`,
  `trace_adjMatrixH1_pow`, `sum_adjMatrixH1_pow`
- **Walk counts & Fibonacci Theorem**:
  `card_walk_graphH4_from_zero`, `card_walk_graphH4_from_one`, `card_walk_graphH4_from_two`,
  `card_walk_graphH4_from_two_five`, `card_walk_avoidingFour_from_two_five`,
  `card_walk_graphH1_from_zero`, `card_walk_graphH1_from_one`, `card_walk_graphH1_from_two`,
  `card_walk_graphH1_from_two_five`, `card_walk_avoidingOne_from_two_five`,
  `avoidingArrowWalkOfChain`, `avoidingWalkEquivChain`, `oddAvoidingChainEquiv`,
  `oddAvoidingFourEquivWalk`, `card_odd_avoidsModularVertex_four`,
  `oddAvoidingOneEquivWalk`, `card_odd_avoidsModularVertex_one`
- **Example**: `example_fibonacci_four`
- **Asymptotic densities (`\label{cor:fibonacci-densidad}`, `\label{thm:indispensabilidad}`(iii))**:
  `isEquivalent_fib_div_two_pow`, `tendsto_fib_div_two_pow_zero`,
  `filter_odd_avoidsModularVertex_two_of_two_le`, `card_odd_avoidsModularVertex_two`,
  `card_odd_avoidsModularVertex_two_le_spectralRadius_pow`,
  `tendsto_proportion_avoidsModularVertex_two_zero`, `card_odd_avoidsModularVertex_five`,
  `card_odd_avoidsModularVertex_five_le_spectralRadius_pow`,
  `tendsto_proportion_avoidsModularVertex_five_zero`,
  `tendsto_avoidsModularVertex_proportion_zero`

## Source correspondence

- `sec4_block_structure.tex`:
  `\label{thm:fibonacci}`, `\label{prop:avoiding-v1}` (walk and integer counting),
  `\label{thm:indispensabilidad}` (part (iii)).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2606_02621

/-- Characterization of `avoidsModularVertex` via bounded quantification on `Finset.Icc 2 m`. -/
lemma avoidsModularVertex_iff_ball (v : ZMod 6) (m : ℕ) (n : ℤ) :
    avoidsModularVertex v m n ↔ ∀ i ∈ Finset.Icc 2 m, modularLevel n i ≠ v := by
  simp [avoidsModularVertex_iff]

/-- Decidability of `avoidsModularVertex v m` via bounded quantification on `Finset.Icc 2 m`. -/
instance instDecidablePredAvoidsModularVertex (v : ZMod 6) (m : ℕ) :
    DecidablePred (avoidsModularVertex v m) :=
  fun n ↦ decidable_of_iff _ (avoidsModularVertex_iff_ball v m n).symm

/-- Decidability of `fun n : ℤ ↦ Odd n ∧ avoidsModularVertex v m n`. -/
instance instDecidablePredOddAndAvoids (v : ZMod 6) (m : ℕ) :
    DecidablePred (fun n : ℤ ↦ Odd n ∧ avoidsModularVertex v m n) :=
  fun n ↦ decidable_of_iff (n % 2 = 1 ∧ avoidsModularVertex v m n)
    (and_congr Int.odd_iff.symm Iff.rfl)

/-! ### 1. Transfer Matrix Powers and Lucas Numbers -/

/-- Shifted Fibonacci sequence representing $F_{n-2}$ for $n \ge 1$ (with $F_{-1} = 1$, $F_0 = 0$,
and `fibShifted (n + 2) = Nat.fib n`). -/
def fibShifted (n : ℕ) : ℕ :=
  if n ≤ 1 then 1 else Nat.fib (n - 2)

/-- Definitional equality for `fibShifted`. -/
lemma fibShifted_def (n : ℕ) : fibShifted n = if n ≤ 1 then 1 else Nat.fib (n - 2) :=
  rfl

/-- Evaluation of `fibShifted` at `0`. -/
@[simp] theorem fibShifted_zero : fibShifted 0 = 1 := rfl

/-- Evaluation of `fibShifted` at `1` ($F_{-1} = 1$). -/
@[simp] theorem fibShifted_one : fibShifted 1 = 1 := rfl

/-- Evaluation of `fibShifted` at `2` ($F_0 = 0$). -/
@[simp] theorem fibShifted_two : fibShifted 2 = 0 := rfl

/-- Evaluation of `fibShifted` at `n + 2`. -/
@[simp] theorem fibShifted_add_two (n : ℕ) : fibShifted (n + 2) = Nat.fib n := rfl

private lemma fibShifted_add_one {n : ℕ} (hn : 1 ≤ n) : fibShifted (n + 1) = Nat.fib (n - 1) := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hgt
  · rfl
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    rfl

private lemma fibShifted_add_fib_pred {n : ℕ} (hn : 1 ≤ n) :
    fibShifted n + Nat.fib (n - 1) = Nat.fib n := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hgt
  · decide
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    exact Nat.fib_add_two.symm

private lemma fibShifted_add_two_eq {n : ℕ} (hn : 1 ≤ n) :
    fibShifted (n + 2) = fibShifted (n + 1) + fibShifted n := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hgt
  · decide
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    change fibShifted (k + 4) = fibShifted (k + 3) + fibShifted (k + 2)
    rw [show k + 4 = (k + 2) + 2 by omega, show k + 3 = (k + 1) + 2 by omega,
      fibShifted_add_two, fibShifted_add_two, fibShifted_add_two, Nat.fib_add_two, add_comm]

private lemma mul_fin3_apply (A B : Matrix (Fin 3) (Fin 3) ℕ) (i j : Fin 3) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j := by
  simp [Matrix.mul_apply, Fin.sum_univ_three, add_assoc]

/-- Exact closed form for powers $A_{\mathcal{H}_4}^n$ ($n \ge 1$) in vertex order `(1, 2, 5)`. -/
theorem adjMatrixH4_pow (n : ℕ) (hn : 1 ≤ n) :
    adjMatrixH4 ℕ ^ n = Matrix.of fun i j : Fin 3 ↦
      if i = 1 then (if j = 0 then fibShifted n else Nat.fib (n - 1))
      else (if j = 0 then Nat.fib (n - 1) else Nat.fib n) := by
  induction n, hn using Nat.le_induction with
  | base =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [adjMatrixH4_apply]
  | succ k hk ih =>
    rw [pow_succ', ih]
    ext i j
    rw [mul_fin3_apply]
    fin_cases i <;> fin_cases j <;>
      simp [adjMatrixH4_apply, fibShifted_add_one hk, fibShifted_add_fib_pred hk,
        Nat.fib_add_one (by omega : k ≠ 0)]

/-- Entrywise Fibonacci recurrence for powers $A_{\mathcal{H}_4}^n$ ($n \ge 1$). -/
theorem adjMatrixH4_pow_add_two (n : ℕ) (hn : 1 ≤ n) (i j : Fin 3) :
    (adjMatrixH4 ℕ ^ (n + 2)) i j =
      (adjMatrixH4 ℕ ^ (n + 1)) i j + (adjMatrixH4 ℕ ^ n) i j := by
  rw [adjMatrixH4_pow (n + 2) (by omega), adjMatrixH4_pow (n + 1) (by omega),
    adjMatrixH4_pow n hn]
  have h1 := fibShifted_add_two_eq hn
  have h2 : Nat.fib (n + 1) = Nat.fib (n - 1) + Nat.fib n := Nat.fib_add_one (by omega)
  have h3 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
  have hs : n + 2 - 1 = n + 1 := by omega
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.of_apply, Nat.add_sub_cancel, hs] <;>
    split_ifs with hcond1 hcond2 <;>
    first | exact False.elim (by revert hcond1; decide)
          | exact False.elim (by revert hcond2; decide)
          | omega

/-- The Lucas sequence $L_0 = 2, L_1 = 1, L_{n+2} = L_n + L_{n+1}$. -/
def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => lucas n + lucas (n + 1)

/-- Lucas identity $L_n = F_{n-1} + F_{n+1}$ for all $n \ge 1$. -/
theorem lucas_eq_fib_add (n : ℕ) (hn : 1 ≤ n) :
    lucas n = Nat.fib (n - 1) + Nat.fib (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => omega
  | one => rfl
  | more k ih1 ih2 =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · decide
    · rw [lucas, ih1 hk, ih2 (by omega)]
      change (Nat.fib (k - 1) + Nat.fib (k + 1)) + (Nat.fib k + Nat.fib (k + 2)) =
        Nat.fib (k + 1) + Nat.fib (k + 3)
      have h1 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
      have h2 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
      have h3 : Nat.fib (k + 1) = Nat.fib (k - 1) + Nat.fib k := Nat.fib_add_one (by omega)
      omega

/-- Trace identity $\mathrm{tr}(A_{\mathcal{H}_4}^n) = 2F_{n-1} + F_n = L_n$ for $n \ge 1$.
-/
theorem trace_adjMatrixH4_pow (n : ℕ) (hn : 1 ≤ n) :
    Matrix.trace (adjMatrixH4 ℕ ^ n) = 2 * Nat.fib (n - 1) + Nat.fib n ∧
      Matrix.trace (adjMatrixH4 ℕ ^ n) = lucas n := by
  have htr : Matrix.trace (adjMatrixH4 ℕ ^ n) = 2 * Nat.fib (n - 1) + Nat.fib n := by
    rw [Matrix.trace, Fin.sum_univ_three, adjMatrixH4_pow n hn]
    simp only [Matrix.diag_apply, Matrix.of_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    omega
  refine ⟨htr, ?_⟩
  rw [htr, lucas_eq_fib_add n hn, Nat.fib_add_one (by omega : n ≠ 0)]
  omega

/-- Total entry sum $\sum_{i, j} (A_{\mathcal{H}_4}^n)_{i, j} = F_{n+4}$ for $n \ge 1$. -/
theorem sum_adjMatrixH4_pow (n : ℕ) (hn : 1 ≤ n) :
    ∑ i : Fin 3, ∑ j : Fin 3, (adjMatrixH4 ℕ ^ n) i j = Nat.fib (n + 4) := by
  rw [adjMatrixH4_pow n hn]
  simp only [Fin.sum_univ_three, Matrix.of_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  have hsh := fibShifted_add_fib_pred hn
  have hf1 : Nat.fib (n + 1) = Nat.fib (n - 1) + Nat.fib n := Nat.fib_add_one (by omega)
  have hf2 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
  have hf3 : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
  have hf4 : Nat.fib (n + 4) = Nat.fib (n + 2) + Nat.fib (n + 3) := Nat.fib_add_two
  omega

/-- Closed form for powers $A_{\mathcal{H}_1}^n$ ($n \ge 1$) in vertex order `(2, 4, 5)`, deduced
via the digraph isomorphism `isoH4H1 : graphH4.Iso graphH1`. -/
theorem adjMatrixH1_pow (n : ℕ) (hn : 1 ≤ n) :
    adjMatrixH1 ℕ ^ n = Matrix.of fun i j : Fin 3 ↦
      if i = 0 then (if j = 1 then fibShifted n else Nat.fib (n - 1))
      else (if j = 1 then Nat.fib (n - 1) else Nat.fib n) := by
  have hre : ((adjMatrixH4 ℕ) ^ n).reindex isoH4H1.toEquiv isoH4H1.toEquiv = adjMatrixH1 ℕ ^ n :=
    Digraph.Iso.reindex_adjMatrix_pow isoH4H1 ℕ n
  rw [← hre, adjMatrixH4_pow n hn]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Entrywise Fibonacci recurrence for powers $A_{\mathcal{H}_1}^n$ ($n \ge 1$). -/
theorem adjMatrixH1_pow_add_two (n : ℕ) (hn : 1 ≤ n) (i j : Fin 3) :
    (adjMatrixH1 ℕ ^ (n + 2)) i j =
      (adjMatrixH1 ℕ ^ (n + 1)) i j + (adjMatrixH1 ℕ ^ n) i j := by
  have hre (k : ℕ) : (adjMatrixH1 ℕ ^ k) i j =
      (adjMatrixH4 ℕ ^ k) (isoH4H1.toEquiv.symm i) (isoH4H1.toEquiv.symm j) := by
    change (graphH1.adjMatrix ℕ ^ k) i j =
      (graphH4.adjMatrix ℕ ^ k) (isoH4H1.toEquiv.symm i) (isoH4H1.toEquiv.symm j)
    rw [← Digraph.Iso.reindex_adjMatrix_pow isoH4H1 ℕ k]
    rfl
  rw [hre (n + 2), hre (n + 1), hre n]
  exact adjMatrixH4_pow_add_two n hn _ _

/-- Trace identity $\mathrm{tr}(A_{\mathcal{H}_1}^n) = 2F_{n-1} + F_n = L_n$ for $n \ge 1$.
-/
theorem trace_adjMatrixH1_pow (n : ℕ) (hn : 1 ≤ n) :
    Matrix.trace (adjMatrixH1 ℕ ^ n) = 2 * Nat.fib (n - 1) + Nat.fib n ∧
      Matrix.trace (adjMatrixH1 ℕ ^ n) = lucas n := by
  have htr : Matrix.trace (adjMatrixH1 ℕ ^ n) = 2 * Nat.fib (n - 1) + Nat.fib n := by
    rw [Matrix.trace, Fin.sum_univ_three, adjMatrixH1_pow n hn]
    simp only [Matrix.diag_apply, Matrix.of_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    omega
  refine ⟨htr, ?_⟩
  rw [htr, lucas_eq_fib_add n hn, Nat.fib_add_one (by omega : n ≠ 0)]
  omega

/-- Total entry sum $\sum_{i, j} (A_{\mathcal{H}_1}^n)_{i, j} = F_{n+4}$ for $n \ge 1$. -/
theorem sum_adjMatrixH1_pow (n : ℕ) (hn : 1 ≤ n) :
    ∑ i : Fin 3, ∑ j : Fin 3, (adjMatrixH1 ℕ ^ n) i j = Nat.fib (n + 4) := by
  rw [adjMatrixH1_pow n hn]
  simp only [Fin.sum_univ_three, Matrix.of_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  have hsh := fibShifted_add_fib_pred hn
  have hf1 : Nat.fib (n + 1) = Nat.fib (n - 1) + Nat.fib n := Nat.fib_add_one (by omega)
  have hf2 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
  have hf3 : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
  have hf4 : Nat.fib (n + 4) = Nat.fib (n + 2) + Nat.fib (n + 3) := Nat.fib_add_two
  omega

/-! ### 2. Walk Counts in $\mathcal{H}_4$ and $\mathcal{H}_1$ and the Fibonacci Theorem -/

private lemma card_sigma_arrowWalk_from {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (ℓ : ℕ) (u : V) :
    Fintype.card (Σ v : V, {p : TauCeti.ArrowWalk D.AdjHom u v // p.length = ℓ}) =
      ∑ v : V, (D.adjMatrix ℕ ^ ℓ) u v := by
  rw [Fintype.card_sigma]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  exact (D.adjMatrix_pow_apply_nat_eq_card ℓ u v).symm

/-- For every $\ell \ge 0$, `graphH4` has $F(\ell + 2)$ directed walks of length $\ell$ starting
at vertex `0` (representing residue `1`). -/
theorem card_walk_graphH4_from_zero (ℓ : ℕ) :
    Fintype.card (Σ v : Fin 3, {p : TauCeti.ArrowWalk graphH4.AdjHom 0 v // p.length = ℓ}) =
      Nat.fib (ℓ + 2) := by
  rw [card_sigma_arrowWalk_from]
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · simp [Fin.sum_univ_three]
  · change ∑ v : Fin 3, (adjMatrixH4 ℕ ^ ℓ) 0 v = Nat.fib (ℓ + 2)
    rw [adjMatrixH4_pow ℓ hℓ]
    simp only [Fin.sum_univ_three, Matrix.of_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    have hf1 : Nat.fib (ℓ + 1) = Nat.fib (ℓ - 1) + Nat.fib ℓ := Nat.fib_add_one (by omega)
    have hf2 : Nat.fib (ℓ + 2) = Nat.fib ℓ + Nat.fib (ℓ + 1) := Nat.fib_add_two
    omega

/-- For every $\ell \ge 0$, `graphH4` has $F(\ell + 1)$ directed walks of length $\ell$ starting
at vertex `1` (representing residue `2`). -/
theorem card_walk_graphH4_from_one (ℓ : ℕ) :
    Fintype.card (Σ v : Fin 3, {p : TauCeti.ArrowWalk graphH4.AdjHom 1 v // p.length = ℓ}) =
      Nat.fib (ℓ + 1) := by
  rw [card_sigma_arrowWalk_from]
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · simp [Fin.sum_univ_three]
  · change ∑ v : Fin 3, (adjMatrixH4 ℕ ^ ℓ) 1 v = Nat.fib (ℓ + 1)
    rw [adjMatrixH4_pow ℓ hℓ]
    simp only [Fin.sum_univ_three, Matrix.of_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    have hsh := fibShifted_add_fib_pred hℓ
    have hf1 : Nat.fib (ℓ + 1) = Nat.fib (ℓ - 1) + Nat.fib ℓ := Nat.fib_add_one (by omega)
    omega

/-- For every $\ell \ge 0$, `graphH4` has $F(\ell + 2)$ directed walks of length $\ell$ starting
at vertex `2` (representing residue `5`). -/
theorem card_walk_graphH4_from_two (ℓ : ℕ) :
    Fintype.card (Σ v : Fin 3, {p : TauCeti.ArrowWalk graphH4.AdjHom 2 v // p.length = ℓ}) =
      Nat.fib (ℓ + 2) := by
  rw [card_sigma_arrowWalk_from]
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · simp [Fin.sum_univ_three]
  · change ∑ v : Fin 3, (adjMatrixH4 ℕ ^ ℓ) 2 v = Nat.fib (ℓ + 2)
    rw [adjMatrixH4_pow ℓ hℓ]
    simp only [Fin.sum_univ_three, Matrix.of_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    have hf1 : Nat.fib (ℓ + 1) = Nat.fib (ℓ - 1) + Nat.fib ℓ := Nat.fib_add_one (by omega)
    have hf2 : Nat.fib (ℓ + 2) = Nat.fib ℓ + Nat.fib (ℓ + 1) := Nat.fib_add_two
    omega

private def walkPairEquivSum {V : Type*} [DecidableEq V] (D : Digraph V) (ℓ : ℕ) (a b : V)
    (hab : a ≠ b) :
    (Σ u : {i : V // i = a ∨ i = b}, Σ v : V,
      {p : TauCeti.ArrowWalk D.AdjHom u.1 v // p.length = ℓ}) ≃
    (Σ v : V, {p : TauCeti.ArrowWalk D.AdjHom a v // p.length = ℓ}) ⊕
    (Σ v : V, {p : TauCeti.ArrowWalk D.AdjHom b v // p.length = ℓ}) where
  toFun := fun ⟨⟨u, hu⟩, r⟩ ↦
    if ha : u = a then Sum.inl (ha ▸ r) else Sum.inr ((hu.resolve_left ha) ▸ r)
  invFun := fun
    | Sum.inl r => ⟨⟨a, Or.inl rfl⟩, r⟩
    | Sum.inr r => ⟨⟨b, Or.inr rfl⟩, r⟩
  left_inv := by
    rintro ⟨⟨u, hu⟩, r⟩
    rcases hu with rfl | rfl
    · simp
    · simp [hab.symm]
  right_inv := by
    rintro (r | r)
    · simp
    · simp [hab.symm]

/-- For every $\ell \ge 0$, `graphH4` has $F(\ell + 3)$ directed walks of length $\ell$ starting
in `{1, 2}` (representing `{2, 5}`). -/
theorem card_walk_graphH4_from_two_five (ℓ : ℕ) :
    Fintype.card
      (Σ u : {i : Fin 3 // i = 1 ∨ i = 2}, Σ v : Fin 3,
        {p : TauCeti.ArrowWalk graphH4.AdjHom u.1 v // p.length = ℓ}) =
      Nat.fib (ℓ + 3) := by
  rw [Fintype.card_congr (walkPairEquivSum graphH4 ℓ 1 2 (by decide)), Fintype.card_sum,
    card_walk_graphH4_from_one, card_walk_graphH4_from_two]
  exact (@Nat.fib_add_two (ℓ + 1)).symm

/-- Equivalence between `{1, 2} : Fin 3` and `{2, 5}` in `avoidingGraph effFour`. -/
def startEquivFour : {i : Fin 3 // i = 1 ∨ i = 2} ≃
    {u : {w : effectiveVertexSet // w ≠ effFour} // u.1.1 = 2 ∨ u.1.1 = 5} where
  toFun := fun ⟨i, hi⟩ ↦ ⟨isoAvoidingFour i, by fin_cases i <;> simp at hi <;> decide⟩
  invFun := fun ⟨u, hu⟩ ↦ ⟨isoAvoidingFour.symm u, by
    rcases u with ⟨⟨w, hw⟩, hne⟩
    rcases (mem_effectiveVertexSet_iff w).mp hw with rfl | rfl | rfl | rfl
    · change (1 : ZMod 6) = 2 ∨ (1 : ZMod 6) = 5 at hu; exact False.elim (by revert hu; decide)
    · left; rfl
    · exact absurd rfl hne
    · right; rfl⟩
  left_inv := fun ⟨i, _⟩ ↦ Subtype.ext (isoAvoidingFour.symm_apply_apply i)
  right_inv := fun ⟨u, _⟩ ↦ Subtype.ext (isoAvoidingFour.apply_symm_apply u)

/-- Walk equivalence between `graphH4` and `avoidingGraph effFour` for walks starting in
`{2, 5}`. -/
noncomputable def walkEquivFour (ℓ : ℕ) :
    (Σ u : {i : Fin 3 // i = 1 ∨ i = 2}, Σ v : Fin 3,
      {p : TauCeti.ArrowWalk graphH4.AdjHom u.1 v // p.length = ℓ}) ≃
    (Σ u : {u : {w : effectiveVertexSet // w ≠ effFour} // u.1.1 = 2 ∨ u.1.1 = 5},
      Σ v : {w : effectiveVertexSet // w ≠ effFour},
        {p : TauCeti.ArrowWalk (avoidingGraph effFour).AdjHom u.1 v // p.length = ℓ}) :=
  Equiv.sigmaCongr startEquivFour fun u ↦
    Equiv.sigmaCongr isoAvoidingFour.toEquiv fun v' ↦
      Digraph.Iso.mapArrowWalkLengthEquiv isoAvoidingFour ℓ u.1 v'

/-- For every $\ell \ge 0$, `avoidingGraph effFour` has $F(\ell + 3)$ directed walks of length
$\ell$ starting in `{2, 5}`. -/
theorem card_walk_avoidingFour_from_two_five (ℓ : ℕ) :
    Fintype.card
      (Σ u : {u : {w : effectiveVertexSet // w ≠ effFour} // u.1.1 = 2 ∨ u.1.1 = 5},
        Σ v : {w : effectiveVertexSet // w ≠ effFour},
          {p : TauCeti.ArrowWalk (avoidingGraph effFour).AdjHom u.1 v // p.length = ℓ}) =
      Nat.fib (ℓ + 3) := by
  rw [← Fintype.card_congr (walkEquivFour ℓ), card_walk_graphH4_from_two_five]

private noncomputable def walkFromIso (u : Fin 3) (ℓ : ℕ) :
    (Σ v : Fin 3, {p : TauCeti.ArrowWalk graphH4.AdjHom u v // p.length = ℓ}) ≃
      (Σ v : Fin 3, {p : TauCeti.ArrowWalk graphH1.AdjHom (isoH4H1 u) v // p.length = ℓ}) :=
  Equiv.sigmaCongr isoH4H1.toEquiv fun v ↦
    Digraph.Iso.mapArrowWalkLengthEquiv isoH4H1 ℓ u v

/-- For every $\ell \ge 0$, `graphH1` has $F(\ell + 1)$ directed walks of length $\ell$ starting
at vertex `0` (representing residue `2`). -/
theorem card_walk_graphH1_from_zero (ℓ : ℕ) :
    Fintype.card (Σ v : Fin 3, {p : TauCeti.ArrowWalk graphH1.AdjHom 0 v // p.length = ℓ}) =
      Nat.fib (ℓ + 1) :=
  (Fintype.card_congr (walkFromIso 1 ℓ)).symm.trans (card_walk_graphH4_from_one ℓ)

/-- For every $\ell \ge 0$, `graphH1` has $F(\ell + 2)$ directed walks of length $\ell$ starting
at vertex `1` (representing residue `4`). -/
theorem card_walk_graphH1_from_one (ℓ : ℕ) :
    Fintype.card (Σ v : Fin 3, {p : TauCeti.ArrowWalk graphH1.AdjHom 1 v // p.length = ℓ}) =
      Nat.fib (ℓ + 2) :=
  (Fintype.card_congr (walkFromIso 0 ℓ)).symm.trans (card_walk_graphH4_from_zero ℓ)

/-- For every $\ell \ge 0$, `graphH1` has $F(\ell + 2)$ directed walks of length $\ell$ starting
at vertex `2` (representing residue `5`). -/
theorem card_walk_graphH1_from_two (ℓ : ℕ) :
    Fintype.card (Σ v : Fin 3, {p : TauCeti.ArrowWalk graphH1.AdjHom 2 v // p.length = ℓ}) =
      Nat.fib (ℓ + 2) :=
  (Fintype.card_congr (walkFromIso 2 ℓ)).symm.trans (card_walk_graphH4_from_two ℓ)

/-- For every $\ell \ge 0$, `graphH1` has $F(\ell + 3)$ directed walks of length $\ell$ starting
in `{0, 2}` (representing `{2, 5}`). -/
theorem card_walk_graphH1_from_two_five (ℓ : ℕ) :
    Fintype.card
      (Σ u : {i : Fin 3 // i = 0 ∨ i = 2}, Σ v : Fin 3,
        {p : TauCeti.ArrowWalk graphH1.AdjHom u.1 v // p.length = ℓ}) =
      Nat.fib (ℓ + 3) := by
  rw [Fintype.card_congr (walkPairEquivSum graphH1 ℓ 0 2 (by decide)), Fintype.card_sum,
    card_walk_graphH1_from_zero, card_walk_graphH1_from_two]
  exact (@Nat.fib_add_two (ℓ + 1)).symm

/-- Equivalence between `{0, 2} : Fin 3` and `{2, 5}` in `avoidingGraph effOne`. -/
def startEquivOne : {i : Fin 3 // i = 0 ∨ i = 2} ≃
    {u : {w : effectiveVertexSet // w ≠ effOne} // u.1.1 = 2 ∨ u.1.1 = 5} where
  toFun := fun ⟨i, hi⟩ ↦ ⟨isoAvoidingOne i, by fin_cases i <;> simp at hi <;> decide⟩
  invFun := fun ⟨u, hu⟩ ↦ ⟨isoAvoidingOne.symm u, by
    rcases u with ⟨⟨w, hw⟩, hne⟩
    rcases (mem_effectiveVertexSet_iff w).mp hw with rfl | rfl | rfl | rfl
    · exact absurd rfl hne
    · left; rfl
    · change (4 : ZMod 6) = 2 ∨ (4 : ZMod 6) = 5 at hu; exact False.elim (by revert hu; decide)
    · right; rfl⟩
  left_inv := fun ⟨i, _⟩ ↦ Subtype.ext (isoAvoidingOne.symm_apply_apply i)
  right_inv := fun ⟨u, _⟩ ↦ Subtype.ext (isoAvoidingOne.apply_symm_apply u)

/-- Walk equivalence between `graphH1` and `avoidingGraph effOne` for walks starting in
`{2, 5}`. -/
noncomputable def walkEquivOne (ℓ : ℕ) :
    (Σ u : {i : Fin 3 // i = 0 ∨ i = 2}, Σ v : Fin 3,
      {p : TauCeti.ArrowWalk graphH1.AdjHom u.1 v // p.length = ℓ}) ≃
    (Σ u : {u : {w : effectiveVertexSet // w ≠ effOne} // u.1.1 = 2 ∨ u.1.1 = 5},
      Σ v : {w : effectiveVertexSet // w ≠ effOne},
        {p : TauCeti.ArrowWalk (avoidingGraph effOne).AdjHom u.1 v // p.length = ℓ}) :=
  Equiv.sigmaCongr startEquivOne fun u ↦
    Equiv.sigmaCongr isoAvoidingOne.toEquiv fun v' ↦
      Digraph.Iso.mapArrowWalkLengthEquiv isoAvoidingOne ℓ u.1 v'

/-- For every $\ell \ge 0$, `avoidingGraph effOne` has $F(\ell + 3)$ directed walks of length
$\ell$ starting in `{2, 5}`. -/
theorem card_walk_avoidingOne_from_two_five (ℓ : ℕ) :
    Fintype.card
      (Σ u : {u : {w : effectiveVertexSet // w ≠ effOne} // u.1.1 = 2 ∨ u.1.1 = 5},
        Σ v : {w : effectiveVertexSet // w ≠ effOne},
          {p : TauCeti.ArrowWalk (avoidingGraph effOne).AdjHom u.1 v // p.length = ℓ}) =
      Nat.fib (ℓ + 3) := by
  rw [← Fintype.card_congr (walkEquivOne ℓ), card_walk_graphH1_from_two_five]

/-- Construct a directed walk in `avoidingGraph v` from a valid vertex chain of length `len`. -/
def avoidingArrowWalkOfChain (v : effectiveVertexSet) :
    ∀ (len : ℕ) (w : Fin (len + 1) → {u : effectiveVertexSet // u ≠ v})
      (_hw : ∀ j : Fin len, (avoidingGraph v).Adj (w j.castSucc) (w j.succ)),
      TauCeti.ArrowWalk (avoidingGraph v).AdjHom (w 0) (w (Fin.last len))
  | 0, w, _ => TauCeti.ArrowWalk.nil (w 0)
  | len + 1, w, hw =>
    let p := avoidingArrowWalkOfChain v len (fun j ↦ w j.castSucc) (fun j ↦ by
      simpa [Fin.castSucc_succ] using hw j.castSucc)
    have he : (avoidingGraph v).Adj (w (Fin.last len).castSucc) (w (Fin.last (len + 1))) := by
      have hsucc : (Fin.last len : Fin (len + 1)).succ = Fin.last (len + 1) := by ext; simp
      simpa [hsucc] using hw (Fin.last len)
    p.cons ⟨he⟩

/-- Length of `avoidingArrowWalkOfChain`. -/
theorem length_avoidingArrowWalkOfChain (v : effectiveVertexSet) :
    ∀ (len : ℕ) (w : Fin (len + 1) → {u : effectiveVertexSet // u ≠ v})
      (hw : ∀ j : Fin len, (avoidingGraph v).Adj (w j.castSucc) (w j.succ)),
      (avoidingArrowWalkOfChain v len w hw).length = len
  | 0, _, _ => rfl
  | len + 1, w, hw => by
    change (avoidingArrowWalkOfChain v len (fun j ↦ w j.castSucc) _).length + 1 = len + 1
    rw [length_avoidingArrowWalkOfChain]

/-- Vertex list of `avoidingArrowWalkOfChain`. -/
theorem vertices_avoidingArrowWalkOfChain (v : effectiveVertexSet) :
    ∀ (len : ℕ) (w : Fin (len + 1) → {u : effectiveVertexSet // u ≠ v})
      (hw : ∀ j : Fin len, (avoidingGraph v).Adj (w j.castSucc) (w j.succ)),
      (avoidingArrowWalkOfChain v len w hw).vertices = List.ofFn w
  | 0, w, _ => by simp [avoidingArrowWalkOfChain, List.ofFn_succ]
  | len + 1, w, hw => by
    have ih := vertices_avoidingArrowWalkOfChain v len (fun j ↦ w j.castSucc) (fun j ↦ by
      simpa [Fin.castSucc_succ] using hw j.castSucc)
    change (TauCeti.ArrowWalk.cons
        (avoidingArrowWalkOfChain v len (fun j ↦ w j.castSucc) _) _).vertices = List.ofFn w
    rw [TauCeti.ArrowWalk.vertices_cons, ih]
    conv_rhs => rw [List.ofFn_succ']

/-- Index bound for vertices along a length-`len` walk in `avoidingGraph v`. -/
theorem avoidingWalk_vertex_lt {v : effectiveVertexSet} {len : ℕ}
    {u t : {w : effectiveVertexSet // w ≠ v}}
    {p : TauCeti.ArrowWalk (avoidingGraph v).AdjHom u t} (hp : p.length = len)
    (j : Fin (len + 1)) : j.1 < p.vertices.length := by
  have hv : p.vertices.length = p.length + 1 :=
    @Quiver.Path.vertices_length _ ⟨(avoidingGraph v).AdjHom⟩ _ _ p
  omega

/-- Initial vertex of a walk in `avoidingGraph v`. -/
theorem avoidingWalk_vertex_zero_eq {v : effectiveVertexSet}
    {u t : {w : effectiveVertexSet // w ≠ v}}
    (p : TauCeti.ArrowWalk (avoidingGraph v).AdjHom u t) :
    p.vertices[0]'(List.length_pos_of_ne_nil
      (@Quiver.Path.vertices_ne_nil _ ⟨(avoidingGraph v).AdjHom⟩ _ _ p)) = u := by
  have hhead : p.vertices.head? = some u :=
    @Quiver.Path.vertices_head? _ ⟨(avoidingGraph v).AdjHom⟩ _ _ p
  rw [List.head?_eq_some_iff] at hhead
  rcases hhead with ⟨tl, hverts⟩
  simp [hverts]

/-- Consecutive vertices along a walk in `avoidingGraph v` are adjacent. -/
theorem avoidingWalk_vertex_adj {v : effectiveVertexSet} {len : ℕ}
    {u t : {w : effectiveVertexSet // w ≠ v}}
    {p : TauCeti.ArrowWalk (avoidingGraph v).AdjHom u t} (hp : p.length = len)
    (j : Fin len) :
    (avoidingGraph v).Adj
      (p.vertices[j.castSucc.1]'(avoidingWalk_vertex_lt hp j.castSucc))
      (p.vertices[j.succ.1]'(avoidingWalk_vertex_lt hp j.succ)) :=
  (List.isChain_iff_getElem.mp ((avoidingGraph v).isChain_vertices p)) j.1 (by
    have hv : p.vertices.length = p.length + 1 :=
      @Quiver.Path.vertices_length _ ⟨(avoidingGraph v).AdjHom⟩ _ _ p
    omega)

private lemma sigma_walk_ext {V : Type*} {D : Digraph V} {len : ℕ}
    {u₁ u₂ t₁ t₂ : V} (hu : u₁ = u₂) (ht : t₁ = t₂)
    {p₁ : TauCeti.ArrowWalk D.AdjHom u₁ t₁} (hp₁ : p₁.length = len)
    {p₂ : TauCeti.ArrowWalk D.AdjHom u₂ t₂} (hp₂ : p₂.length = len)
    (hverts : p₁.vertices = p₂.vertices) :
    (⟨u₁, t₁, ⟨p₁, hp₁⟩⟩ : Σ u t : V, {p : TauCeti.ArrowWalk D.AdjHom u t // p.length = len}) =
      ⟨u₂, t₂, ⟨p₂, hp₂⟩⟩ := by
  subst hu ht
  have hp : p₁ = p₂ :=
    @TauCeti.ArrowWalk.vertices_injective _ D.AdjHom (fun _ _ ↦ inferInstance) _ _ p₁ p₂ hverts
  subst hp
  rfl

/-- Left inverse for `avoidingWalkEquivChain`. -/
lemma avoidingWalk_left_inv {v : effectiveVertexSet} {len : ℕ}
    (γ : Σ u : {u : {w : effectiveVertexSet // w ≠ v} // u.1.1 = 2 ∨ u.1.1 = 5},
      Σ t : {w : effectiveVertexSet // w ≠ v},
        {p : TauCeti.ArrowWalk (avoidingGraph v).AdjHom u.1 t // p.length = len}) :
    (⟨⟨γ.2.2.1.vertices[0]'(avoidingWalk_vertex_lt γ.2.2.2 ⟨0, Nat.zero_lt_succ len⟩),
        by simpa [avoidingWalk_vertex_zero_eq γ.2.2.1] using γ.1.2⟩,
      γ.2.2.1.vertices[(Fin.last len).1]'(avoidingWalk_vertex_lt γ.2.2.2 (Fin.last len)),
      avoidingArrowWalkOfChain v len
        (fun j ↦ γ.2.2.1.vertices[j.1]'(avoidingWalk_vertex_lt γ.2.2.2 j))
        (avoidingWalk_vertex_adj γ.2.2.2),
      length_avoidingArrowWalkOfChain v len _ _⟩ :
      Σ u : {u : {w : effectiveVertexSet // w ≠ v} // u.1.1 = 2 ∨ u.1.1 = 5},
        Σ t : {w : effectiveVertexSet // w ≠ v},
          {p : TauCeti.ArrowWalk (avoidingGraph v).AdjHom u.1 t // p.length = len}) = γ := by
  rcases γ with ⟨⟨u, hu⟩, t, p, hp⟩
  dsimp only
  have hv : p.vertices.length = p.length + 1 :=
    @Quiver.Path.vertices_length _ ⟨(avoidingGraph v).AdjHom⟩ _ _ p
  have hlast := p.vertices_getLast?
  have hne : p.vertices ≠ [] :=
    @Quiver.Path.vertices_ne_nil _ ⟨(avoidingGraph v).AdjHom⟩ _ _ p
  have hu_eq : p.vertices[0]'(List.length_pos_of_ne_nil hne) = u :=
    avoidingWalk_vertex_zero_eq p
  have ht_eq : p.vertices[len]'(by omega) = t := by
    rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at hlast
    simpa [List.getLast_eq_getElem, hv, hp] using hlast
  have hverts :
      (avoidingArrowWalkOfChain v len
        (fun j ↦ p.vertices[j.1]'(avoidingWalk_vertex_lt hp j))
        (avoidingWalk_vertex_adj hp)).vertices = p.vertices := by
    rw [vertices_avoidingArrowWalkOfChain]
    apply List.ext_getElem
    · simp [hv, hp]
    · intro i hi₁ hi₂; rw [List.getElem_ofFn]
  have hsig := sigma_walk_ext hu_eq ht_eq (length_avoidingArrowWalkOfChain v len _ _) hp hverts
  have hfst : (⟨p.vertices[0]'(List.length_pos_of_ne_nil hne),
      by simpa [hu_eq] using hu⟩ :
      {u : {w : effectiveVertexSet // w ≠ v} // u.1.1 = 2 ∨ u.1.1 = 5}) = ⟨u, hu⟩ :=
    Subtype.ext hu_eq
  refine Sigma.ext hfst ?_
  change (⟨p.vertices[0]'(List.length_pos_of_ne_nil hne),
      ⟨p.vertices[(Fin.last len).1]'(avoidingWalk_vertex_lt hp (Fin.last len)),
        ⟨avoidingArrowWalkOfChain v len (fun j ↦ p.vertices[j.1]'(avoidingWalk_vertex_lt hp j))
          (avoidingWalk_vertex_adj hp),
         length_avoidingArrowWalkOfChain v len _ _⟩⟩⟩ :
      Σ u t, {p : TauCeti.ArrowWalk (avoidingGraph v).AdjHom u t // p.length = len}).2 ≍
    (⟨u, ⟨t, ⟨p, hp⟩⟩⟩ :
      Σ u t, {p : TauCeti.ArrowWalk (avoidingGraph v).AdjHom u t // p.length = len}).2
  have hsig' :
      (⟨p.vertices[0]'(List.length_pos_of_ne_nil hne),
        ⟨p.vertices[(Fin.last len).1]'(avoidingWalk_vertex_lt hp (Fin.last len)),
          ⟨avoidingArrowWalkOfChain v len (fun j ↦ p.vertices[j.1]'(avoidingWalk_vertex_lt hp j))
            (avoidingWalk_vertex_adj hp),
           length_avoidingArrowWalkOfChain v len _ _⟩⟩⟩ :
        Σ u t, {p : TauCeti.ArrowWalk (avoidingGraph v).AdjHom u t // p.length = len}) =
      ⟨u, ⟨t, ⟨p, hp⟩⟩⟩ := hsig
  rw [hsig']

/-- Canonical equivalence between length-`len` walks in `avoidingGraph v` starting in `{2, 5}`
and vertex chains in `avoidingGraph v` starting in `{2, 5}`. -/
def avoidingWalkEquivChain (v : effectiveVertexSet) (len : ℕ) :
    (Σ u : {u : {w : effectiveVertexSet // w ≠ v} // u.1.1 = 2 ∨ u.1.1 = 5},
      Σ t : {w : effectiveVertexSet // w ≠ v},
        {p : TauCeti.ArrowWalk (avoidingGraph v).AdjHom u.1 t // p.length = len}) ≃
    {w : Fin (len + 1) → {u : effectiveVertexSet // u ≠ v} //
      ((w 0).1.1 = 2 ∨ (w 0).1.1 = 5) ∧
        ∀ j : Fin len, (avoidingGraph v).Adj (w j.castSucc) (w j.succ)} where
  toFun γ :=
    ⟨fun j ↦ γ.2.2.1.vertices[j.1]'(avoidingWalk_vertex_lt γ.2.2.2 j),
      ⟨by simpa [avoidingWalk_vertex_zero_eq γ.2.2.1] using γ.1.2,
        avoidingWalk_vertex_adj γ.2.2.2⟩⟩
  invFun w :=
    ⟨⟨w.1 0, w.2.1⟩, w.1 (Fin.last len), avoidingArrowWalkOfChain v len w.1 w.2.2,
      length_avoidingArrowWalkOfChain v len w.1 w.2.2⟩
  left_inv := avoidingWalk_left_inv
  right_inv w := by
    ext j
    have hverts : (avoidingArrowWalkOfChain v len w.1 w.2.2).vertices = List.ofFn w.1 :=
      vertices_avoidingArrowWalkOfChain v len w.1 w.2.2
    simp only [hverts, List.getElem_ofFn]

private lemma odd_of_collatzParityBit_zero_eq_one {n : ℤ} (h : collatzParityBit n 0 = 1) :
    Odd n := by
  rw [collatzParityBit_def, Function.iterate_zero_apply] at h
  rcases Int.even_or_odd n with ⟨k, rfl⟩ | hodd
  · rw [show k + k = 2 * k by ring] at h
    push_cast at h
    rw [show (2 : ZMod 2) = 0 from by decide, zero_mul] at h
    exact absurd h (by decide)
  · exact hodd

private lemma eq_of_modSixParity_eq_of_mem_two_five {a b : ZMod 6}
    (ha : a = 2 ∨ a = 5) (hb : b = 2 ∨ b = 5) (hp : modSixParity a = modSixParity b) :
    a = b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    first | rfl | exact absurd hp (by decide)

/-- Parity vector `(1, modSixParity (w 0), ..., modSixParity (w (m - 2)))` of a chain. -/
def chainParityVec {v : effectiveVertexSet} {m : ℕ}
    (w : Fin (m - 2 + 1) → {u : effectiveVertexSet // u ≠ v}) (j : Fin m) : ZMod 2 :=
  if hj : j.1 = 0 then 1 else modSixParity (w ⟨j.1 - 1, by omega⟩).1.1

/-- An integer whose binary encoding equals `chainParityVec w` is odd. -/
theorem odd_of_binaryEncoding_eq_chainParityVec {v : effectiveVertexSet} {m : ℕ} (hm : 2 ≤ m)
    {w : Fin (m - 2 + 1) → {u : effectiveVertexSet // u ≠ v}}
    {y : ℤ} (hbin : binaryEncoding m y = chainParityVec w) : Odd y := by
  refine odd_of_collatzParityBit_zero_eq_one ?_
  have h0 := congrFun hbin ⟨0, by omega⟩
  simpa [binaryEncoding_apply, chainParityVec] using h0

/-- Level recovery from `binaryEncoding m y = chainParityVec w`. -/
theorem modularLevel_of_binaryEncoding_eq_chainParityVec {v : effectiveVertexSet} {m : ℕ}
    (hm : 2 ≤ m)
    {w : Fin (m - 2 + 1) → {u : effectiveVertexSet // u ≠ v}}
    (hw0 : (w 0).1.1 = 2 ∨ (w 0).1.1 = 5)
    (hwadj : ∀ j : Fin (m - 2), (avoidingGraph v).Adj (w j.castSucc) (w j.succ))
    {y : ℤ} (hbin : binaryEncoding m y = chainParityVec w)
    (k : ℕ) (hk : k < m - 2 + 1) :
    modularLevel y (k + 2) = (w ⟨k, hk⟩).1.1 := by
  have hodd : Odd y := odd_of_binaryEncoding_eq_chainParityVec hm hbin
  induction k with
  | zero =>
    refine eq_of_modSixParity_eq_of_mem_two_five (modularLevel_two_of_odd hodd) hw0 ?_
    have h1 := congrFun hbin ⟨1, by omega⟩
    rw [binaryEncoding_apply, ← modSixParity_modularLevel] at h1
    simpa [chainParityVec] using h1
  | succ k ih =>
    have ihk := ih (by omega)
    have hadj1 : modularGraph.Adj (modularLevel y (k + 2)) (modularLevel y (k + 3)) :=
      modularGraph_adj_modularLevel (by omega)
    have hadj2 : modularGraph.Adj (w ⟨k, by omega⟩).1.1 (w ⟨k + 1, hk⟩).1.1 := by
      have ha := hwadj ⟨k, by omega⟩
      rw [avoidingGraph_adj, effectiveGraph_adj] at ha
      exact ha
    rw [ihk] at hadj1
    have hp : modSixParity (modularLevel y (k + 3)) =
        modSixParity (w ⟨k + 1, hk⟩).1.1 := by
      have hk2 := congrFun hbin ⟨k + 2, by omega⟩
      rw [binaryEncoding_apply, ← modSixParity_modularLevel] at hk2
      simpa [chainParityVec] using hk2
    rw [eq_nextVertex_of_adj hadj1, eq_nextVertex_of_adj hadj2, hp]

/-- Adjacency along the modular level chain of an odd integer avoiding `v`. -/
theorem oddAvoiding_chain_adj {v : effectiveVertexSet} {m : ℕ} (hm : 2 ≤ m)
    {n : ℤ} (hn : Odd n) (hav : avoidsModularVertex v.1 m n) (j : Fin (m - 2)) :
    (avoidingGraph v).Adj
      ⟨⟨modularLevel n (j.castSucc.1 + 2),
          modularLevel_mem_effectiveVertexSet_of_odd hn (by omega)⟩,
        fun h ↦ hav (j.castSucc.1 + 2) (by omega) (by omega) (congrArg Subtype.val h)⟩
      ⟨⟨modularLevel n (j.succ.1 + 2),
          modularLevel_mem_effectiveVertexSet_of_odd hn (by omega)⟩,
        fun h ↦ hav (j.succ.1 + 2) (by omega) (by omega) (congrArg Subtype.val h)⟩ := by
  rw [avoidingGraph_adj, effectiveGraph_adj]
  simpa [Fin.val_castSucc, Fin.val_succ] using
    modularGraph_adj_modularLevel (n := n) (i := j.1 + 2) (by omega)

/-- The preimage of `chainParityVec w` under `phiEquiv m` avoids `v` on `2 ≤ i ≤ m`. -/
theorem chain_phiEquiv_symm_avoids {v : effectiveVertexSet} {m : ℕ} (hm : 2 ≤ m)
    (w : {w : Fin (m - 2 + 1) → {u : effectiveVertexSet // u ≠ v} //
      ((w 0).1.1 = 2 ∨ (w 0).1.1 = 5) ∧
        ∀ j : Fin (m - 2), (avoidingGraph v).Adj (w j.castSucc) (w j.succ)}) :
    avoidsModularVertex v.1 m ((phiEquiv m).symm (chainParityVec w.1)).1 := by
  intro i hi2 him
  have hk : i - 2 < m - 2 + 1 := by omega
  have hbin : binaryEncoding m ((phiEquiv m).symm (chainParityVec w.1)).1 =
      chainParityVec w.1 :=
    (phiEquiv m).apply_symm_apply (chainParityVec w.1)
  have h_eq : modularLevel ((phiEquiv m).symm (chainParityVec w.1)).1 i =
      (w.1 ⟨i - 2, hk⟩).1.1 := by
    have hi_eq : (i - 2) + 2 = i := by omega
    calc modularLevel ((phiEquiv m).symm (chainParityVec w.1)).1 i
        = modularLevel ((phiEquiv m).symm (chainParityVec w.1)).1 ((i - 2) + 2) := by rw [hi_eq]
      _ = (w.1 ⟨i - 2, hk⟩).1.1 :=
        modularLevel_of_binaryEncoding_eq_chainParityVec hm w.2.1 w.2.2 hbin (i - 2) hk
  rw [h_eq]
  exact Subtype.coe_ne_coe.mpr (w.1 ⟨i - 2, hk⟩).2

/-- Canonical bijection (`m ≥ 2`) between odd integers in `{1, ..., 2 ^ m}` avoiding `v` on
`2 ≤ i ≤ m` and length-`(m - 2)` vertex chains in `avoidingGraph v` starting in `{2, 5}`. -/
noncomputable def oddAvoidingChainEquiv (v : effectiveVertexSet) (m : ℕ) (hm : 2 ≤ m) :
    {n : ℤ // 1 ≤ n ∧ n ≤ (2 ^ m : ℤ) ∧ Odd n ∧ avoidsModularVertex v.1 m n} ≃
      {w : Fin (m - 2 + 1) → {u : effectiveVertexSet // u ≠ v} //
        ((w 0).1.1 = 2 ∨ (w 0).1.1 = 5) ∧
          ∀ j : Fin (m - 2), (avoidingGraph v).Adj (w j.castSucc) (w j.succ)} where
  toFun x :=
    ⟨fun j ↦ ⟨⟨modularLevel x.1 (j.1 + 2),
        modularLevel_mem_effectiveVertexSet_of_odd x.2.2.2.1 (by omega)⟩,
      fun h ↦ x.2.2.2.2 (j.1 + 2) (by omega) (by omega) (congrArg Subtype.val h)⟩,
      ⟨modularLevel_two_of_odd x.2.2.2.1, oddAvoiding_chain_adj hm x.2.2.2.1 x.2.2.2.2⟩⟩
  invFun w :=
    ⟨((phiEquiv m).symm (chainParityVec w.1)).1,
      ((phiEquiv m).symm (chainParityVec w.1)).2.1,
      ((phiEquiv m).symm (chainParityVec w.1)).2.2,
      odd_of_binaryEncoding_eq_chainParityVec hm
        ((phiEquiv m).apply_symm_apply (chainParityVec w.1)),
      chain_phiEquiv_symm_avoids hm w⟩
  left_inv x := by
    obtain ⟨n, h1, h2m, hodd, hav⟩ := x
    apply Subtype.ext
    dsimp only
    have hy : (phiEquiv m).symm (chainParityVec
        (fun j : Fin (m - 2 + 1) ↦ ⟨⟨modularLevel n (j.1 + 2),
          modularLevel_mem_effectiveVertexSet_of_odd hodd (by omega)⟩,
          fun h ↦ hav (j.1 + 2) (by omega) (by omega) (congrArg Subtype.val h)⟩)) =
        ⟨n, h1, h2m⟩ := by
      apply (phiEquiv m).injective
      rw [(phiEquiv m).apply_symm_apply]
      ext j
      simp only [phiEquiv_apply, binaryEncoding_apply, chainParityVec]
      by_cases hj : j.1 = 0
      · simp only [hj, ↓reduceDIte]
        have h0 : collatzParityBit n 0 = 1 := by
          rcases hodd with ⟨r, hr⟩
          rw [collatzParityBit_def, Function.iterate_zero_apply, hr]
          push_cast
          rw [show (2 : ZMod 2) = 0 from by decide, zero_mul, zero_add]
        exact h0.symm
      · simp only [hj, ↓reduceDIte]
        have hsub : (j.1 - 1) + 2 = j.1 + 1 := by omega
        rw [← modSixParity_modularLevel, hsub]
    exact congrArg Subtype.val hy
  right_inv w := by
    obtain ⟨w, hw0, hwadj⟩ := w
    apply Subtype.ext
    ext j
    have hbin : binaryEncoding m ((phiEquiv m).symm (chainParityVec w)).1 =
        chainParityVec w :=
      (phiEquiv m).apply_symm_apply (chainParityVec w)
    exact modularLevel_of_binaryEncoding_eq_chainParityVec hm hw0 hwadj hbin j.1 j.2

private lemma card_filter_Icc_eq_card_equiv {m : ℕ} {P : ℤ → Prop} [DecidablePred P]
    {α : Type*} [Fintype α]
    (e : {n : ℤ // 1 ≤ n ∧ n ≤ (2 ^ m : ℤ) ∧ P n} ≃ α) :
    ((Finset.Icc (1 : ℤ) (2 ^ m)).filter P).card = Fintype.card α := by
  rw [← Fintype.card_coe]
  let e1 : {n // n ∈ (Finset.Icc (1 : ℤ) (2 ^ m)).filter P} ≃
      {n : ℤ // 1 ≤ n ∧ n ≤ (2 ^ m : ℤ) ∧ P n} :=
    { toFun := fun x ↦ ⟨x.1, by
        have hx := Finset.mem_filter.mp x.2
        have hmem := Finset.mem_Icc.mp hx.1
        exact ⟨hmem.1, hmem.2, hx.2⟩⟩
      invFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨x.2.1, x.2.2.1⟩, x.2.2.2⟩⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  exact Fintype.card_congr (e1.trans e)

private lemma card_odd_avoidsModularVertex_one_eq_one (v : ZMod 6) :
    ((Finset.Icc (1 : ℤ) (2 ^ 1)).filter fun n ↦ Odd n ∧ avoidsModularVertex v 1 n).card = 1 := by
  have hfilt :
      ((Finset.Icc (1 : ℤ) (2 ^ 1)).filter fun n ↦ Odd n ∧ avoidsModularVertex v 1 n) = {1} := by
    ext n
    simp only [pow_one, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨k, hk⟩, _⟩; omega
    · rintro rfl; exact ⟨⟨le_refl 1, by norm_num⟩, odd_one, fun i hi2 hi1 ↦ by omega⟩
  rw [hfilt, Finset.card_singleton]

/-- Explicit bijection (`m ≥ 2`) between odd integers in `{1, ..., 2 ^ m}` avoiding vertex `4` at
every level `2 ≤ i ≤ m` and length-`(m - 2)` walks in `graphH4` starting in `{1, 2}`
(representing `{2, 5}`). -/
noncomputable def oddAvoidingFourEquivWalk (m : ℕ) (hm : 2 ≤ m) :
    {n : ℤ // 1 ≤ n ∧ n ≤ (2 ^ m : ℤ) ∧ Odd n ∧ avoidsModularVertex 4 m n} ≃
      Σ u : {i : Fin 3 // i = 1 ∨ i = 2}, Σ v : Fin 3,
        {p : TauCeti.ArrowWalk graphH4.AdjHom u.1 v // p.length = m - 2} :=
  (oddAvoidingChainEquiv effFour m hm).trans
    ((avoidingWalkEquivChain effFour (m - 2)).symm.trans (walkEquivFour (m - 2)).symm)

/-- Fibonacci Theorem: for all $m \ge 1$, the number of odd integers
$n \in \{1, \dots, 2^m\}$ avoiding vertex $4$ at every level $2 \le i \le m$ is $F(m + 1)$. -/
theorem card_odd_avoidsModularVertex_four (m : ℕ) (hm : 1 ≤ m) :
    ((Finset.Icc (1 : ℤ) (2 ^ m)).filter fun n ↦ Odd n ∧ avoidsModularVertex 4 m n).card =
      Nat.fib (m + 1) := by
  rcases Nat.eq_or_lt_of_le hm with rfl | hgt
  · exact card_odd_avoidsModularVertex_one_eq_one 4
  · have hm2 : 2 ≤ m := by omega
    rw [card_filter_Icc_eq_card_equiv (oddAvoidingFourEquivWalk m hm2),
      card_walk_graphH4_from_two_five]
    have hidx : m - 2 + 3 = m + 1 := by omega
    rw [hidx]

/-- Explicit bijection (`m ≥ 2`) between odd integers in `{1, ..., 2 ^ m}` avoiding vertex `1` at
every level `2 ≤ i ≤ m` and length-`(m - 2)` walks in `graphH1` starting in `{0, 2}`
(representing `{2, 5}`). -/
noncomputable def oddAvoidingOneEquivWalk (m : ℕ) (hm : 2 ≤ m) :
    {n : ℤ // 1 ≤ n ∧ n ≤ (2 ^ m : ℤ) ∧ Odd n ∧ avoidsModularVertex 1 m n} ≃
      Σ u : {i : Fin 3 // i = 0 ∨ i = 2}, Σ v : Fin 3,
        {p : TauCeti.ArrowWalk graphH1.AdjHom u.1 v // p.length = m - 2} :=
  (oddAvoidingChainEquiv effOne m hm).trans
    ((avoidingWalkEquivChain effOne (m - 2)).symm.trans (walkEquivOne (m - 2)).symm)

/-- Vertex-1 avoidance: for all $m \ge 1$, the number of odd integers
$n \in \{1, \dots, 2^m\}$ avoiding vertex $1$ at every level $2 \le i \le m$ is $F(m + 1)$. -/
theorem card_odd_avoidsModularVertex_one (m : ℕ) (hm : 1 ≤ m) :
    ((Finset.Icc (1 : ℤ) (2 ^ m)).filter fun n ↦ Odd n ∧ avoidsModularVertex 1 m n).card =
      Nat.fib (m + 1) := by
  rcases Nat.eq_or_lt_of_le hm with rfl | hgt
  · exact card_odd_avoidsModularVertex_one_eq_one 1
  · have hm2 : 2 ≤ m := by omega
    rw [card_filter_Icc_eq_card_equiv (oddAvoidingOneEquivWalk m hm2),
      card_walk_graphH1_from_two_five]
    have hidx : m - 2 + 3 = m + 1 := by omega
    rw [hidx]

/-! ### 3. Explicit Verification for $m = 4$ -/

private lemma avoidsModularVertex_four_four_iff (n : ℤ) :
    avoidsModularVertex 4 4 n ↔
      modularLevel n 2 ≠ 4 ∧ modularLevel n 3 ≠ 4 ∧ modularLevel n 4 ≠ 4 := by
  rw [avoidsModularVertex_iff]
  refine ⟨fun h ↦ ⟨h 2 (by omega) (by omega), h 3 (by omega) (by omega),
      h 4 (by omega) (by omega)⟩, fun ⟨h2, h3, h4⟩ i hi2 hi4 ↦ ?_⟩
  interval_cases i <;> assumption

/-- Example `\label{ex:fibonacci}` ($m = 4$): among the $8$ odd integers in $\{1, \dots, 16\}$,
exactly $\{1, 7, 9, 11, 15\}$ avoid vertex $4$ (giving $5 = F(5)$ trajectories), while $3, 5, 13$
visit vertex $4$ at $h_4(3) = 4$, $h_3(5) = 4$, and $h_3(13) = 4$. -/
theorem example_fibonacci_four :
    ((Finset.Icc (1 : ℤ) 16).filter fun n ↦ Odd n ∧ avoidsModularVertex 4 4 n) =
        {1, 7, 9, 11, 15} ∧
      ((Finset.Icc (1 : ℤ) 16).filter fun n ↦ Odd n ∧ avoidsModularVertex 4 4 n).card = 5 ∧
      5 = Nat.fib 5 ∧
      (modularLevel 3 4 = 4 ∧ modularLevel 5 3 = 4 ∧ modularLevel 13 3 = 4) ∧
      (modularLevel 1 2, modularLevel 1 3, modularLevel 1 4) = (2, 1, 2) ∧
      (modularLevel 7 2, modularLevel 7 3, modularLevel 7 4) = (5, 5, 2) ∧
      (modularLevel 9 2, modularLevel 9 3, modularLevel 9 4) = (2, 1, 5) ∧
      (modularLevel 11 2, modularLevel 11 3, modularLevel 11 4) = (5, 2, 1) ∧
      (modularLevel 15 2, modularLevel 15 3, modularLevel 15 4) = (5, 5, 5) := by
  have hset :
      ((Finset.Icc (1 : ℤ) 16).filter fun n ↦ Odd n ∧ avoidsModularVertex 4 4 n) =
        {1, 7, 9, 11, 15} := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton,
      avoidsModularVertex_four_four_iff]
    constructor
    · rintro ⟨⟨h1, h16⟩, hodd, h2, h3, h4⟩
      interval_cases n <;>
        first
        | exact False.elim (by rcases hodd with ⟨k, hk⟩; omega)
        | exact False.elim (by revert h2 h3 h4; decide)
        | simp
    · rintro (rfl | rfl | rfl | rfl | rfl) <;> decide
  refine ⟨hset, ?_, rfl, ⟨by decide, by decide, by decide⟩,
    by decide, by decide, by decide, by decide, by decide⟩
  rw [hset]
  decide

/-! ### 4. Asymptotic Decay and Vertex Indispensability Densities -/

private lemma abs_goldenConj_div_goldenRatio_lt_one :
    ‖Real.goldenConj / Real.goldenRatio‖ < 1 := by
  have h1 : ‖Real.goldenConj‖ < 1 := by
    rw [Real.norm_eq_abs, abs_lt]
    exact ⟨Real.neg_one_lt_goldenConj, Real.goldenConj_neg.trans zero_lt_one⟩
  have h2 : 1 < ‖Real.goldenRatio‖ := by
    rw [Real.norm_eq_abs, abs_of_pos Real.goldenRatio_pos]
    exact Real.one_lt_goldenRatio
  rw [norm_div]
  exact (div_lt_one (zero_lt_one.trans h2)).mpr (h1.trans h2)

/-- Asymptotic equivalence:
$F(m + 1) / 2^{m - 1} \sim (2\varphi / \sqrt{5})(\varphi / 2)^m$ as $m \to \infty$. -/
theorem isEquivalent_fib_div_two_pow :
    Asymptotics.IsEquivalent Filter.atTop
      (fun m : ℕ ↦ (Nat.fib (m + 1) : ℝ) / (2 : ℝ) ^ (m - 1))
      (fun m : ℕ ↦ (2 * Real.goldenRatio / Real.sqrt 5) * (Real.goldenRatio / 2) ^ m) := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  have hlim :
      Filter.Tendsto (fun m : ℕ ↦ 1 - (Real.goldenConj / Real.goldenRatio) ^ (m + 1))
        Filter.atTop (nhds 1) := by
    have h0 : Filter.Tendsto (fun m : ℕ ↦ (Real.goldenConj / Real.goldenRatio) ^ (m + 1))
        Filter.atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp only [norm_pow]
      exact (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _)
        abs_goldenConj_div_goldenRatio_lt_one).comp (Filter.tendsto_add_atTop_nat 1)
    simpa using tendsto_const_nhds.sub h0
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  simp only [Pi.div_apply]
  have hbinet : (Nat.fib (m + 1) : ℝ) =
      (Real.goldenRatio ^ (m + 1) - Real.goldenConj ^ (m + 1)) / Real.sqrt 5 :=
    Real.coe_fib_eq (m + 1)
  have h2pow : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - 1) * 2 := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
  have hdp : (Real.goldenRatio / 2) ^ m = Real.goldenRatio ^ m / (2 : ℝ) ^ m := div_pow _ _ _
  have hφ : Real.goldenRatio ≠ 0 := Real.goldenRatio_ne_zero
  have hs5 : Real.sqrt 5 ≠ 0 := by positivity
  have h2m : (2 : ℝ) ^ (m - 1) ≠ 0 := by positivity
  rw [hbinet, hdp, h2pow, pow_succ Real.goldenRatio m]
  generalize Real.goldenRatio = φ at hφ ⊢
  generalize Real.goldenConj = ψ
  field_simp [hφ, hs5, h2m]
  calc φ * (1 - (ψ / φ) ^ (m + 1)) * φ ^ m
      = φ * φ ^ m - (ψ / φ) ^ (m + 1) * φ ^ (m + 1) := by rw [pow_succ φ m]; ring
    _ = φ * φ ^ m - (ψ / φ * φ) ^ (m + 1) := by rw [mul_pow]
    _ = φ * φ ^ m - ψ ^ (m + 1) := by rw [div_mul_cancel₀ ψ hφ]

/-- Exponential decay to zero of the vertex-$4$-avoiding odd proportion: $\lim_{m \to \infty}
F(m + 1) / 2^{m - 1} = 0$. -/
theorem tendsto_fib_div_two_pow_zero :
    Filter.Tendsto (fun m : ℕ ↦ (Nat.fib (m + 1) : ℝ) / (2 : ℝ) ^ (m - 1))
      Filter.atTop (nhds 0) := by
  have h0 : Filter.Tendsto (fun m : ℕ ↦ (Real.goldenRatio / 2) ^ m) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) goldenRatio_div_two_lt_one
  have hv : Filter.Tendsto
      (fun m : ℕ ↦ (2 * Real.goldenRatio / Real.sqrt 5) * (Real.goldenRatio / 2) ^ m)
      Filter.atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul h0
  exact isEquivalent_fib_div_two_pow.symm.tendsto_nhds hv

private lemma iterate_collatzInt_two_pow_sub_one {m k : ℕ} (hk : k ≤ m) :
    collatzInt^[k] ((2 : ℤ) ^ m - 1) = 3 ^ k * 2 ^ (m - k) - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ihk := ih (by omega)
    rw [Function.iterate_succ_apply', ihk]
    have hsplit : (2 : ℤ) ^ (m - k) = 2 * 2 ^ (m - (k + 1)) := by
      have hexp : m - k = (m - (k + 1)) + 1 := by omega
      conv_lhs => rw [hexp, pow_succ']
    have hrew : (3 : ℤ) ^ k * 2 ^ (m - k) - 1 = 2 * (3 ^ k * 2 ^ (m - (k + 1)) - 1) + 1 := by
      rw [hsplit]; ring
    rw [hrew, collatzInt_two_mul_add_one, pow_succ']
    ring

private lemma modularLevel_two_pow_sub_one_eq_five {m i : ℕ} (hi2 : 2 ≤ i) (him : i ≤ m) :
    modularLevel ((2 : ℤ) ^ m - 1) i = 5 := by
  rw [modularLevel_def, iterate_collatzInt_two_pow_sub_one (by omega : i - 1 ≤ m)]
  have hexp : m - (i - 1) = (m - i) + 1 := by omega
  rw [hexp, pow_succ']
  have h6dvd : (6 : ℤ) ∣ 3 ^ (i - 1) * (2 * 2 ^ (m - i)) := by
    have hi1 : i - 1 = (i - 2) + 1 := by omega
    refine ⟨3 ^ (i - 2) * 2 ^ (m - i), ?_⟩
    rw [hi1, pow_succ']
    ring
  rcases h6dvd with ⟨q, hq⟩
  rw [hq]
  push_cast
  rw [show (6 : ZMod 6) = 0 from by decide, zero_mul, zero_sub]
  decide

private lemma card_walk_graphH2_from_two (ℓ : ℕ) :
    Fintype.card (Σ v : Fin 3, {p : TauCeti.ArrowWalk graphH2.AdjHom 2 v // p.length = ℓ}) = 1 := by
  rw [card_sigma_arrowWalk_from, Fin.sum_univ_three]
  induction ℓ with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply,
      Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
    change (adjMatrixH2 ℕ ^ k) 2 0 * adjMatrixH2 ℕ 0 0 +
      (adjMatrixH2 ℕ ^ k) 2 1 * adjMatrixH2 ℕ 1 0 +
      (adjMatrixH2 ℕ ^ k) 2 2 * adjMatrixH2 ℕ 2 0 +
      ((adjMatrixH2 ℕ ^ k) 2 0 * adjMatrixH2 ℕ 0 1 +
      (adjMatrixH2 ℕ ^ k) 2 1 * adjMatrixH2 ℕ 1 1 +
      (adjMatrixH2 ℕ ^ k) 2 2 * adjMatrixH2 ℕ 2 1) +
      ((adjMatrixH2 ℕ ^ k) 2 0 * adjMatrixH2 ℕ 0 2 +
      (adjMatrixH2 ℕ ^ k) 2 1 * adjMatrixH2 ℕ 1 2 +
      (adjMatrixH2 ℕ ^ k) 2 2 * adjMatrixH2 ℕ 2 2) = 1
    simp only [adjMatrixH2_apply, graphH2_adj, Fin.reduceEq, and_self, and_false, false_and,
      or_self, false_or, or_false, ↓reduceIte, mul_zero, mul_one, zero_add] at ih ⊢
    exact ih

private def startEquivTwo : {i : Fin 3 // i = 2} ≃
    {u : {w : effectiveVertexSet // w ≠ effTwo} // u.1.1 = 2 ∨ u.1.1 = 5} where
  toFun := fun ⟨i, hi⟩ ↦ ⟨isoAvoidingTwo i, by fin_cases i <;> simp at hi; decide⟩
  invFun := fun ⟨u, hu⟩ ↦ ⟨isoAvoidingTwo.symm u, by
    rcases u with ⟨⟨w, hw⟩, hne⟩
    rcases (mem_effectiveVertexSet_iff w).mp hw with rfl | rfl | rfl | rfl
    · change (1 : ZMod 6) = 2 ∨ (1 : ZMod 6) = 5 at hu; exact False.elim (by revert hu; decide)
    · exact absurd rfl hne
    · change (4 : ZMod 6) = 2 ∨ (4 : ZMod 6) = 5 at hu; exact False.elim (by revert hu; decide)
    · rfl⟩
  left_inv := fun ⟨i, _⟩ ↦ Subtype.ext (isoAvoidingTwo.symm_apply_apply i)
  right_inv := fun ⟨u, _⟩ ↦ Subtype.ext (isoAvoidingTwo.apply_symm_apply u)

private noncomputable def walkEquivTwo (ℓ : ℕ) :
    (Σ v : Fin 3, {p : TauCeti.ArrowWalk graphH2.AdjHom 2 v // p.length = ℓ}) ≃
    (Σ u : {u : {w : effectiveVertexSet // w ≠ effTwo} // u.1.1 = 2 ∨ u.1.1 = 5},
      Σ v : {w : effectiveVertexSet // w ≠ effTwo},
        {p : TauCeti.ArrowWalk (avoidingGraph effTwo).AdjHom u.1 v // p.length = ℓ}) :=
  let e1 : (Σ v : Fin 3, {p : TauCeti.ArrowWalk graphH2.AdjHom 2 v // p.length = ℓ}) ≃
      (Σ u : {i : Fin 3 // i = 2}, Σ v : Fin 3,
        {p : TauCeti.ArrowWalk graphH2.AdjHom u.1 v // p.length = ℓ}) :=
    { toFun := fun r ↦ ⟨⟨2, rfl⟩, r⟩
      invFun := fun ⟨⟨u, hu⟩, r⟩ ↦ hu ▸ r
      left_inv := fun _ ↦ rfl
      right_inv := by rintro ⟨⟨u, hu⟩, r⟩; subst hu; rfl }
  e1.trans (Equiv.sigmaCongr startEquivTwo fun u ↦
    Equiv.sigmaCongr isoAvoidingTwo.toEquiv fun v' ↦
      Digraph.Iso.mapArrowWalkLengthEquiv isoAvoidingTwo ℓ u.1 v')

/-- For every $m \ge 2$, the unique odd integer in $\{1, \dots, 2^m\}$ avoiding vertex $2$ at
every level $2 \le i \le m$ is $n = 2^m - 1$. -/
theorem filter_odd_avoidsModularVertex_two_of_two_le (m : ℕ) (hm : 2 ≤ m) :
    ((Finset.Icc (1 : ℤ) (2 ^ m)).filter fun n ↦ Odd n ∧ avoidsModularVertex 2 m n) =
      {2 ^ m - 1} := by
  have hmem : (2 ^ m - 1 : ℤ) ∈
      (Finset.Icc (1 : ℤ) (2 ^ m)).filter fun n ↦ Odd n ∧ avoidsModularVertex 2 m n := by
    rw [Finset.mem_filter, Finset.mem_Icc]
    have h2m : (4 : ℤ) ≤ 2 ^ m := by
      have : (2 : ℕ) ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
      exact_mod_cast this
    refine ⟨⟨by omega, by omega⟩, ⟨2 ^ (m - 1) - 1, ?_⟩, fun i hi2 him ↦ ?_⟩
    · have hexp : (2 : ℤ) ^ m = 2 * 2 ^ (m - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m), pow_succ']
      omega
    · rw [modularLevel_two_pow_sub_one_eq_five hi2 him]
      decide
  have hcard :
      ((Finset.Icc (1 : ℤ) (2 ^ m)).filter fun n ↦ Odd n ∧ avoidsModularVertex 2 m n).card = 1 := by
    change ((Finset.Icc (1 : ℤ) (2 ^ m)).filter
      fun n ↦ Odd n ∧ avoidsModularVertex effTwo.1 m n).card = 1
    rw [card_filter_Icc_eq_card_equiv ((oddAvoidingChainEquiv effTwo m hm).trans
        ((avoidingWalkEquivChain effTwo (m - 2)).symm.trans (walkEquivTwo (m - 2)).symm)),
      card_walk_graphH2_from_two]
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
  have hxeq : x = 2 ^ m - 1 := by
    rw [hx, Finset.mem_singleton] at hmem
    exact hmem.symm
  rw [hx, hxeq]

/-- For all $m \ge 1$, exactly $1$ odd integer in $\{1, \dots, 2^m\}$ avoids vertex $2$ at every
level $2 \le i \le m$. -/
theorem card_odd_avoidsModularVertex_two (m : ℕ) (hm : 1 ≤ m) :
    ((Finset.Icc (1 : ℤ) (2 ^ m)).filter fun n ↦ Odd n ∧ avoidsModularVertex 2 m n).card = 1 := by
  rcases Nat.eq_or_lt_of_le hm with rfl | hgt
  · exact card_odd_avoidsModularVertex_one_eq_one 2
  · rw [filter_odd_avoidsModularVertex_two_of_two_le m (by omega), Finset.card_singleton]

/-- Spectral-radius upper bound for vertex-$2$ avoidance: $1 \le \rho(\mathcal{H}_2)^{m - 1}$. -/
theorem card_odd_avoidsModularVertex_two_le_spectralRadius_pow (m : ℕ) (hm : 1 ≤ m) :
    (((Finset.Icc (1 : ℤ) (2 ^ m)).filter fun n ↦ Odd n ∧ avoidsModularVertex 2 m n).card : ℝ) ≤
      ((adjMatrixH2 ℝ).realSpectralRadius) ^ (m - 1) := by
  rw [card_odd_avoidsModularVertex_two m hm, realSpectralRadius_adjMatrixH2, one_pow, Nat.cast_one]

private lemma inv_two_pow_pred_eq {m : ℕ} (hm : 1 ≤ m) :
    (1 : ℝ) / (2 : ℝ) ^ (m - 1) = 2 * ((1 / 2 : ℝ)) ^ m := by
  have h2pow : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - 1) * 2 := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
  rw [div_pow, one_pow, h2pow]
  field_simp

/-- Exponential decay to zero of the vertex-$2$-avoiding odd proportion
(`\label{thm:indispensabilidad}(iii)`). -/
theorem tendsto_proportion_avoidsModularVertex_two_zero :
    Filter.Tendsto
      (fun m : ℕ ↦
        (((Finset.Icc (1 : ℤ) (2 ^ m)).filter fun n ↦ Odd n ∧ avoidsModularVertex 2 m n).card : ℝ) /
        (2 : ℝ) ^ (m - 1))
      Filter.atTop (nhds 0) := by
  have h0 : Filter.Tendsto (fun m : ℕ ↦ ((1 / 2 : ℝ)) ^ m) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h2 : Filter.Tendsto (fun m : ℕ ↦ 2 * ((1 / 2 : ℝ)) ^ m) Filter.atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul h0
  refine h2.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  rw [card_odd_avoidsModularVertex_two m hm, Nat.cast_one, inv_two_pow_pred_eq hm]

private def walkH5Count : ℕ → Fin 3 → ℕ
  | 0, _ => 1
  | k + 1, 0 => walkH5Count k 1
  | k + 1, 1 => walkH5Count k 0 + walkH5Count k 2
  | k + 1, 2 => walkH5Count k 1

private lemma card_walk_graphH5_eq_walkH5Count (ℓ : ℕ) (u : Fin 3) :
    Fintype.card (Σ v : Fin 3, {p : TauCeti.ArrowWalk graphH5.AdjHom u v // p.length = ℓ}) =
      walkH5Count ℓ u := by
  rw [card_sigma_arrowWalk_from]
  induction ℓ generalizing u with
  | zero =>
    fin_cases u <;> simp [Fin.sum_univ_three, walkH5Count]
  | succ k ih =>
    have hstep : ∀ w : Fin 3,
        ∑ v : Fin 3, (graphH5.adjMatrix ℕ ^ (k + 1)) w v =
          ∑ x : Fin 3, graphH5.adjMatrix ℕ w x * ∑ v : Fin 3, (graphH5.adjMatrix ℕ ^ k) x v := by
      intro w
      simp only [pow_succ', Matrix.mul_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [hstep]
    fin_cases u <;>
      simp [Fin.sum_univ_three, Digraph.adjMatrix_apply, graphH5_adj, walkH5Count,
        ← ih 0, ← ih 1, ← ih 2]

private lemma walkH5Count_one_eq_two_pow (ℓ : ℕ) :
    walkH5Count ℓ 1 = 2 ^ ((ℓ + 1) / 2) := by
  induction ℓ using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more k ih _ =>
    have hstep : walkH5Count (k + 2) 1 = 2 * walkH5Count k 1 := by
      simp only [walkH5Count]; omega
    rw [hstep, ih]
    have hexp : (k + 2 + 1) / 2 = (k + 1) / 2 + 1 := by omega
    rw [hexp, pow_succ']

private def startEquivFive : {i : Fin 3 // i = 1} ≃
    {u : {w : effectiveVertexSet // w ≠ effFive} // u.1.1 = 2 ∨ u.1.1 = 5} where
  toFun := fun ⟨i, hi⟩ ↦ ⟨isoAvoidingFive i, by fin_cases i <;> simp at hi; decide⟩
  invFun := fun ⟨u, hu⟩ ↦ ⟨isoAvoidingFive.symm u, by
    rcases u with ⟨⟨w, hw⟩, hne⟩
    rcases (mem_effectiveVertexSet_iff w).mp hw with rfl | rfl | rfl | rfl
    · change (1 : ZMod 6) = 2 ∨ (1 : ZMod 6) = 5 at hu; exact False.elim (by revert hu; decide)
    · rfl
    · change (4 : ZMod 6) = 2 ∨ (4 : ZMod 6) = 5 at hu; exact False.elim (by revert hu; decide)
    · exact absurd rfl hne⟩
  left_inv := fun ⟨i, _⟩ ↦ Subtype.ext (isoAvoidingFive.symm_apply_apply i)
  right_inv := fun ⟨u, _⟩ ↦ Subtype.ext (isoAvoidingFive.apply_symm_apply u)

private noncomputable def walkEquivFive (ℓ : ℕ) :
    (Σ v : Fin 3, {p : TauCeti.ArrowWalk graphH5.AdjHom 1 v // p.length = ℓ}) ≃
    (Σ u : {u : {w : effectiveVertexSet // w ≠ effFive} // u.1.1 = 2 ∨ u.1.1 = 5},
      Σ v : {w : effectiveVertexSet // w ≠ effFive},
        {p : TauCeti.ArrowWalk (avoidingGraph effFive).AdjHom u.1 v // p.length = ℓ}) :=
  let e1 : (Σ v : Fin 3, {p : TauCeti.ArrowWalk graphH5.AdjHom 1 v // p.length = ℓ}) ≃
      (Σ u : {i : Fin 3 // i = 1}, Σ v : Fin 3,
        {p : TauCeti.ArrowWalk graphH5.AdjHom u.1 v // p.length = ℓ}) :=
    { toFun := fun r ↦ ⟨⟨1, rfl⟩, r⟩
      invFun := fun ⟨⟨u, hu⟩, r⟩ ↦ hu ▸ r
      left_inv := fun _ ↦ rfl
      right_inv := by rintro ⟨⟨u, hu⟩, r⟩; subst hu; rfl }
  e1.trans (Equiv.sigmaCongr startEquivFive fun u ↦
    Equiv.sigmaCongr isoAvoidingFive.toEquiv fun v' ↦
      Digraph.Iso.mapArrowWalkLengthEquiv isoAvoidingFive ℓ u.1 v')

/-- For all $m \ge 1$, the number of odd integers in $\{1, \dots, 2^m\}$ avoiding vertex $5$ at
every level $2 \le i \le m$ is $2^{\lfloor (m - 1) / 2 \rfloor}$. -/
theorem card_odd_avoidsModularVertex_five (m : ℕ) (hm : 1 ≤ m) :
    ((Finset.Icc (1 : ℤ) (2 ^ m)).filter fun n ↦ Odd n ∧ avoidsModularVertex 5 m n).card =
      2 ^ ((m - 1) / 2) := by
  rcases Nat.eq_or_lt_of_le hm with rfl | hgt
  · exact card_odd_avoidsModularVertex_one_eq_one 5
  · have hm2 : 2 ≤ m := by omega
    change ((Finset.Icc (1 : ℤ) (2 ^ m)).filter
      fun n ↦ Odd n ∧ avoidsModularVertex effFive.1 m n).card = 2 ^ ((m - 1) / 2)
    rw [card_filter_Icc_eq_card_equiv ((oddAvoidingChainEquiv effFive m hm2).trans
        ((avoidingWalkEquivChain effFive (m - 2)).symm.trans (walkEquivFive (m - 2)).symm)),
      card_walk_graphH5_eq_walkH5Count, walkH5Count_one_eq_two_pow]
    have hidx : (m - 2 + 1) / 2 = (m - 1) / 2 := by omega
    rw [hidx]

/-- Spectral-radius upper bound for vertex-$5$ avoidance:
$2^{\lfloor (m - 1) / 2 \rfloor} \le \rho(\mathcal{H}_5)^{m - 1} = (\sqrt{2})^{m - 1}$. -/
theorem card_odd_avoidsModularVertex_five_le_spectralRadius_pow (m : ℕ) (hm : 1 ≤ m) :
    (((Finset.Icc (1 : ℤ) (2 ^ m)).filter fun n ↦ Odd n ∧ avoidsModularVertex 5 m n).card : ℝ) ≤
      ((adjMatrixH5 ℝ).realSpectralRadius) ^ (m - 1) := by
  rw [card_odd_avoidsModularVertex_five m hm, realSpectralRadius_adjMatrixH5]
  push_cast
  have hsq : (2 : ℝ) = (Real.sqrt 2) ^ 2 := (Real.sq_sqrt (by norm_num)).symm
  have hle1 : (1 : ℝ) ≤ Real.sqrt 2 := by linarith [spectralRadius_hierarchy.1]
  conv_lhs => rw [hsq, ← pow_mul]
  exact pow_le_pow_right₀ hle1 (show 2 * ((m - 1) / 2) ≤ m - 1 by omega)

private lemma proportion_five_le_bound {m : ℕ} (hm : 1 ≤ m) :
    (((Finset.Icc (1 : ℤ) (2 ^ m)).filter fun n ↦ Odd n ∧ avoidsModularVertex 5 m n).card : ℝ) /
      (2 : ℝ) ^ (m - 1) ≤ Real.sqrt 2 * (Real.sqrt 2 / 2) ^ m := by
  have hle := card_odd_avoidsModularVertex_five_le_spectralRadius_pow m hm
  rw [realSpectralRadius_adjMatrixH5] at hle
  have h2pow : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - 1) * 2 := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
  have hs2pow : Real.sqrt 2 ^ m = Real.sqrt 2 * Real.sqrt 2 ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
  calc
    (((Finset.Icc (1 : ℤ) (2 ^ m)).filter
        fun n ↦ Odd n ∧ avoidsModularVertex 5 m n).card : ℝ) / (2 : ℝ) ^ (m - 1)
        ≤ (Real.sqrt 2) ^ (m - 1) / (2 : ℝ) ^ (m - 1) := by gcongr
    _ = Real.sqrt 2 * (Real.sqrt 2 / 2) ^ m := by
        have hs2 : Real.sqrt 2 ≠ 0 := by positivity
        rw [div_pow, h2pow, hs2pow]
        field_simp [hs2]
        exact (Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)).symm

/-- Exponential decay to zero of the vertex-$5$-avoiding odd proportion
(`\label{thm:indispensabilidad}(iii)`). -/
theorem tendsto_proportion_avoidsModularVertex_five_zero :
    Filter.Tendsto
      (fun m : ℕ ↦
        (((Finset.Icc (1 : ℤ) (2 ^ m)).filter fun n ↦ Odd n ∧ avoidsModularVertex 5 m n).card : ℝ) /
        (2 : ℝ) ^ (m - 1))
      Filter.atTop (nhds 0) := by
  have hlt : Real.sqrt 2 / 2 < 1 := by
    have ⟨_, h2, _⟩ := spectralRadius_hierarchy
    linarith
  have h0 : Filter.Tendsto (fun m : ℕ ↦ (Real.sqrt 2 / 2) ^ m) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt
  have hub : Filter.Tendsto (fun m : ℕ ↦ Real.sqrt 2 * (Real.sqrt 2 / 2) ^ m)
      Filter.atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub ?_ ?_
  · filter_upwards with m
    exact div_nonneg (Nat.cast_nonneg _) (by positivity)
  · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    exact proportion_five_le_bound hm

private lemma adjMatrix_fin3_nonneg' (D : Digraph (Fin 3)) (i j : Fin 3) :
    0 ≤ D.adjMatrix ℝ i j := by
  classical
  rw [Digraph.adjMatrix_apply]; split_ifs <;> norm_num

private lemma realSpectralRadius_avoiding_of_iso' {v : effectiveVertexSet} {H : Digraph (Fin 3)}
    (iso : H.Iso (avoidingGraph v)) {r : ℝ} (w : Fin 3 → ℝ)
    (hw : ∀ i, 0 < w i) (hHw : H.adjMatrix ℝ *ᵥ w = r • w) :
    ((avoidingGraph v).adjMatrix ℝ).realSpectralRadius = r := by
  have : Nonempty {w : effectiveVertexSet // w ≠ v} := ⟨iso.toFun 0⟩
  rw [← iso.reindex_adjMatrix ℝ]
  refine Matrix.realSpectralRadius_eq_of_mulVec_eq_smul
    (fun i j ↦ adjMatrix_fin3_nonneg' H (iso.toEquiv.symm i) (iso.toEquiv.symm j))
    (fun i ↦ hw (iso.toEquiv.symm i)) ?_
  ext i
  simpa [Matrix.mulVec, dotProduct, ← iso.toEquiv.symm.sum_comp] using
    congrFun hHw (iso.toEquiv.symm i)

private noncomputable def eigVecH1' : Fin 3 → ℝ
  | 0 => 1 | 1 => Real.goldenRatio | 2 => Real.goldenRatio

private noncomputable def eigVecH4' : Fin 3 → ℝ
  | 0 => Real.goldenRatio | 1 => 1 | 2 => Real.goldenRatio

private noncomputable def eigVecH5' : Fin 3 → ℝ
  | 0 => 1 | 1 => Real.sqrt 2 | 2 => 1

private lemma realSpectralRadius_avoiding_one :
    ((avoidingGraph effOne).adjMatrix ℝ).realSpectralRadius =
      (adjMatrixH1 ℝ).realSpectralRadius := by
  rw [realSpectralRadius_adjMatrixH1]
  refine realSpectralRadius_avoiding_of_iso' isoAvoidingOne eigVecH1'
    (fun i ↦ by fin_cases i; exacts [zero_lt_one, Real.goldenRatio_pos, Real.goldenRatio_pos]) ?_
  ext i; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_assoc]
  fin_cases i <;> simp [eigVecH1', graphH1_adj, Digraph.adjMatrix_apply] <;>
    linarith [Real.goldenRatio_sq, sq Real.goldenRatio]

private lemma realSpectralRadius_avoiding_two :
    ((avoidingGraph effTwo).adjMatrix ℝ).realSpectralRadius =
      (adjMatrixH2 ℝ).realSpectralRadius := by
  rw [realSpectralRadius_adjMatrixH2]
  refine realSpectralRadius_avoiding_of_iso' isoAvoidingTwo (fun _ ↦ (1 : ℝ))
    (fun _ ↦ zero_lt_one) ?_
  ext i; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_assoc]
  fin_cases i <;> simp [graphH2_adj, Digraph.adjMatrix_apply]

private lemma realSpectralRadius_avoiding_four :
    ((avoidingGraph effFour).adjMatrix ℝ).realSpectralRadius =
      (adjMatrixH4 ℝ).realSpectralRadius := by
  rw [realSpectralRadius_adjMatrixH4]
  refine realSpectralRadius_avoiding_of_iso' isoAvoidingFour eigVecH4'
    (fun i ↦ by fin_cases i; exacts [Real.goldenRatio_pos, zero_lt_one, Real.goldenRatio_pos]) ?_
  ext i; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_assoc]
  fin_cases i <;> simp [eigVecH4', graphH4_adj, Digraph.adjMatrix_apply] <;>
    linarith [Real.goldenRatio_sq, sq Real.goldenRatio]

private lemma realSpectralRadius_avoiding_five :
    ((avoidingGraph effFive).adjMatrix ℝ).realSpectralRadius =
      (adjMatrixH5 ℝ).realSpectralRadius := by
  rw [realSpectralRadius_adjMatrixH5]
  refine realSpectralRadius_avoiding_of_iso' isoAvoidingFive eigVecH5'
    (fun i ↦ by fin_cases i; exacts [zero_lt_one, Real.sqrt_pos.mpr (by norm_num), zero_lt_one]) ?_
  ext i; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_assoc]
  fin_cases i <;> simp [eigVecH5', graphH5_adj, Digraph.adjMatrix_apply]; norm_num

private lemma fib_succ_div_two_pow_le_bound {m : ℕ} (hm : 1 ≤ m) :
    (Nat.fib (m + 1) : ℝ) / (2 : ℝ) ^ (m - 1) ≤
      (4 * Real.goldenRatio / Real.sqrt 5) * (Real.goldenRatio / 2) ^ m := by
  have hbinet := Real.coe_fib_eq (m + 1)
  have hφ : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hψ : |Real.goldenConj| ≤ Real.goldenRatio := by
    rw [abs_le]
    exact ⟨by linarith [Real.neg_one_lt_goldenConj, Real.one_lt_goldenRatio],
      by linarith [Real.goldenConj_neg, Real.goldenRatio_pos]⟩
  have hpowψ : -Real.goldenConj ^ (m + 1) ≤ Real.goldenRatio ^ (m + 1) := by
    calc -Real.goldenConj ^ (m + 1) ≤ |Real.goldenConj ^ (m + 1)| := neg_le_abs _
      _ = |Real.goldenConj| ^ (m + 1) := abs_pow _ _
      _ ≤ Real.goldenRatio ^ (m + 1) := pow_le_pow_left₀ (abs_nonneg _) hψ (m + 1)
  have hfib_le : (Nat.fib (m + 1) : ℝ) ≤ 2 * Real.goldenRatio ^ (m + 1) / Real.sqrt 5 := by
    rw [hbinet]
    gcongr
    linarith
  have h2pow : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - 1) * 2 := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
  have hdp : (Real.goldenRatio / 2) ^ m = Real.goldenRatio ^ m / (2 : ℝ) ^ m := div_pow _ _ _
  have h2m : (2 : ℝ) ^ (m - 1) ≠ 0 := by positivity
  have hs5 : Real.sqrt 5 ≠ 0 := by positivity
  calc (Nat.fib (m + 1) : ℝ) / (2 : ℝ) ^ (m - 1)
      ≤ (2 * Real.goldenRatio ^ (m + 1) / Real.sqrt 5) / (2 : ℝ) ^ (m - 1) := by gcongr
    _ = (4 * Real.goldenRatio / Real.sqrt 5) * (Real.goldenRatio / 2) ^ m := by
        rw [hdp, pow_succ Real.goldenRatio m, h2pow]
        generalize Real.goldenRatio = φ
        field_simp [h2m, hs5]
        ring

/-- Unified vertex indispensability density theorem (`\label{thm:indispensabilidad}(iii)`): for
every vertex $v \in \{1, 2, 4, 5\}$ of $G'$, the proportion of odd integers in $\{1, \dots, 2^m\}$
avoiding $v$ during steps $2, \dots, m$ tends to $0$ as $m \to \infty$ and is bounded by
$C_v (\rho(\mathcal{H}_v) / 2)^m$. -/
theorem tendsto_avoidsModularVertex_proportion_zero (v : effectiveVertexSet) :
    Filter.Tendsto
      (fun m : ℕ ↦
        (((Finset.Icc (1 : ℤ) (2 ^ m)).filter
          fun n ↦ Odd n ∧ avoidsModularVertex v.1 m n).card : ℝ) /
        (2 : ℝ) ^ (m - 1))
      Filter.atTop (nhds 0) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m →
      (((Finset.Icc (1 : ℤ) (2 ^ m)).filter
        fun n ↦ Odd n ∧ avoidsModularVertex v.1 m n).card : ℝ) /
      (2 : ℝ) ^ (m - 1) ≤
        C * (((avoidingGraph v).adjMatrix ℝ).realSpectralRadius / 2) ^ m := by
  rcases effectiveVertexSet_eq_cases v with rfl | rfl | rfl | rfl
  · refine ⟨?_, 4 * Real.goldenRatio / Real.sqrt 5,
      by have := Real.goldenRatio_pos; positivity, fun m hm ↦ ?_⟩
    · refine tendsto_fib_div_two_pow_zero.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      change (Nat.fib (m + 1) : ℝ) / (2 : ℝ) ^ (m - 1) =
        (((Finset.Icc (1 : ℤ) (2 ^ m)).filter fun n ↦ Odd n ∧ avoidsModularVertex 1 m n).card : ℝ) /
          (2 : ℝ) ^ (m - 1)
      rw [card_odd_avoidsModularVertex_one m hm]
    · rw [realSpectralRadius_avoiding_one, realSpectralRadius_adjMatrixH1]
      change (((Finset.Icc (1 : ℤ) (2 ^ m)).filter
          fun n ↦ Odd n ∧ avoidsModularVertex 1 m n).card : ℝ) / (2 : ℝ) ^ (m - 1) ≤
        4 * Real.goldenRatio / Real.sqrt 5 * (Real.goldenRatio / 2) ^ m
      rw [card_odd_avoidsModularVertex_one m hm]
      exact fib_succ_div_two_pow_le_bound hm
  · refine ⟨tendsto_proportion_avoidsModularVertex_two_zero, 2, zero_lt_two, fun m hm ↦ ?_⟩
    rw [realSpectralRadius_avoiding_two, realSpectralRadius_adjMatrixH2]
    change (((Finset.Icc (1 : ℤ) (2 ^ m)).filter
        fun n ↦ Odd n ∧ avoidsModularVertex 2 m n).card : ℝ) / (2 : ℝ) ^ (m - 1) ≤
      2 * (1 / 2) ^ m
    rw [card_odd_avoidsModularVertex_two m hm, Nat.cast_one, inv_two_pow_pred_eq hm]
  · refine ⟨?_, 4 * Real.goldenRatio / Real.sqrt 5,
      by have := Real.goldenRatio_pos; positivity, fun m hm ↦ ?_⟩
    · refine tendsto_fib_div_two_pow_zero.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      change (Nat.fib (m + 1) : ℝ) / (2 : ℝ) ^ (m - 1) =
        (((Finset.Icc (1 : ℤ) (2 ^ m)).filter fun n ↦ Odd n ∧ avoidsModularVertex 4 m n).card : ℝ) /
          (2 : ℝ) ^ (m - 1)
      rw [card_odd_avoidsModularVertex_four m hm]
    · rw [realSpectralRadius_avoiding_four, realSpectralRadius_adjMatrixH4]
      change (((Finset.Icc (1 : ℤ) (2 ^ m)).filter
          fun n ↦ Odd n ∧ avoidsModularVertex 4 m n).card : ℝ) / (2 : ℝ) ^ (m - 1) ≤
        4 * Real.goldenRatio / Real.sqrt 5 * (Real.goldenRatio / 2) ^ m
      rw [card_odd_avoidsModularVertex_four m hm]
      exact fib_succ_div_two_pow_le_bound hm
  · refine ⟨tendsto_proportion_avoidsModularVertex_five_zero, Real.sqrt 2,
      by positivity, fun m hm ↦ ?_⟩
    rw [realSpectralRadius_avoiding_five, realSpectralRadius_adjMatrixH5]
    exact proportion_five_le_bound hm

end Papers.arxiv_2606_02621
