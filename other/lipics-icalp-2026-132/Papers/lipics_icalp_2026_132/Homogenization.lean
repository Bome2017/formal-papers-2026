module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balagopal Komarath, Harshil Mittal, and
   Jayalal Sarma, "VP, VNP and Algebraic Branching Programs over Min-Plus Semirings",
   lipics-icalp-2026-132, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2026.132. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Arithmetic.VP
public import Mathlib.Algebra.MvPolynomial.Basic
public import Papers.lipics_icalp_2026_132.Basic
public import Papers.lipics_icalp_2026_132.DegreeTruncation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finsupp.Antidiagonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Homogeneous Decomposition and Multiplicatively Disjoint DAGs (`§3.3`)

Unfolds the homogeneous degree-`≤ D` layers of an arithmetic circuit `C` using Euler leaf
intervals `[l, l + d)`, yielding a binary arithmetic DAG `homogPreGraph C D` whose
multiplication nodes have vertex-disjoint subcircuits (`isMultDisjoint_homogPreGraph`), whose
vertex count is at most `10 * (N + C.size + 1) * (D + 2)^3` (`card_homogV_le`), and whose
evaluation equals the degree-`≤ D` truncation `truncPoly D (C.polynomial 0)`
(`eval_homogPreGraph_eq_truncPoly`).
-/

public section

namespace Papers.lipics_icalp_2026_132

open Cslib Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial

private noncomputable def homogFilter {N : ℕ} {K : Type*} [CommSemiring K]
    (d : ℕ) (P : MvPolynomial (Fin N) K) : MvPolynomial (Fin N) K :=
  ∑ m ∈ P.support.filter (fun m => monomDeg m = d), MvPolynomial.monomial m (P.coeff m)

private theorem coeff_homogFilter {N : ℕ} {K : Type*} [CommSemiring K]
    (d : ℕ) (P : MvPolynomial (Fin N) K) (m : Fin N →₀ ℕ) :
    (homogFilter d P).coeff m = if monomDeg m = d then P.coeff m else 0 := by
  classical
  rw [homogFilter, MvPolynomial.coeff_sum]
  by_cases hmd : monomDeg m = d
  · simp only [hmd, ↓reduceIte]
    by_cases hm : m ∈ P.support
    · rw [Finset.sum_eq_single m]
      · simp
      · intro b _ hbm; simp [MvPolynomial.coeff_monomial, hbm]
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hm, hmd⟩) hnot
    · rw [MvPolynomial.notMem_support_iff.mp hm]
      refine Finset.sum_eq_zero fun b hb => ?_
      rw [MvPolynomial.coeff_monomial]
      split_ifs with hbm
      · subst hbm; exact absurd (Finset.mem_filter.mp hb).1 hm
      · rfl
  · simp only [hmd, ↓reduceIte]
    refine Finset.sum_eq_zero fun b hb => ?_
    rw [MvPolynomial.coeff_monomial]
    split_ifs with hbm
    · subst hbm; exact absurd (Finset.mem_filter.mp hb).2 hmd
    · rfl

private theorem truncPoly_eq_sum_homogFilter {N : ℕ} {K : Type*} [CommSemiring K]
    (D : ℕ) (P : MvPolynomial (Fin N) K) :
    truncPoly D P = ∑ d ∈ Finset.range (D + 1), homogFilter d P := by
  classical
  apply MvPolynomial.ext
  intro m
  rw [truncPoly_eq, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
  simp_rw [coeff_homogFilter]
  by_cases hle : monomDeg m ≤ D
  · rw [Finset.sum_eq_single (monomDeg m)]
    · simp only [↓reduceIte]
      by_cases hm : m ∈ P.support
      · rw [Finset.sum_eq_single m]
        · simp
        · intro b _ hbm; simp [MvPolynomial.coeff_monomial, hbm]
        · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hm, hle⟩) hnot
      · rw [MvPolynomial.notMem_support_iff.mp hm]
        refine Finset.sum_eq_zero fun b hb => ?_
        rw [MvPolynomial.coeff_monomial]
        split_ifs with hbm
        · subst hbm; exact absurd (Finset.mem_filter.mp hb).1 hm
        · rfl
    · intro d _ hd
      simp only [Ne.symm hd, ↓reduceIte]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) hnot
  · have h1 : (∑ x ∈ P.support.filter (fun m => monomDeg m ≤ D),
        (MvPolynomial.monomial x (P.coeff x)).coeff m) = 0 := by
      refine Finset.sum_eq_zero fun b hb => ?_
      rw [MvPolynomial.coeff_monomial]
      split_ifs with hbm
      · subst hbm; exact absurd (Finset.mem_filter.mp hb).2 hle
      · rfl
    have h2 : (∑ x ∈ Finset.range (D + 1), if monomDeg m = x then P.coeff m else 0) = 0 := by
      refine Finset.sum_eq_zero fun d hd => ?_
      have hd_le : d ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
      have hne : monomDeg m ≠ d := by omega
      simp only [hne, ↓reduceIte]
    rw [h1, h2]

private theorem homogFilter_add {N : ℕ} {K : Type*} [CommSemiring K]
    (d : ℕ) (P Q : MvPolynomial (Fin N) K) :
    homogFilter d (P + Q) = homogFilter d P + homogFilter d Q := by
  apply MvPolynomial.ext
  intro m
  have hc : ∀ A B : MvPolynomial (Fin N) K, (A + B).coeff m = A.coeff m + B.coeff m :=
    fun A B => (MvPolynomial.lcoeff K m).map_add A B
  rw [hc (homogFilter d P) (homogFilter d Q)]
  simp only [coeff_homogFilter, hc P Q]
  split_ifs <;> simp

private theorem homogFilter_mul {N : ℕ} {K : Type*} [CommSemiring K]
    (d : ℕ) (P Q : MvPolynomial (Fin N) K) :
    homogFilter d (P * Q) =
      ∑ d₁ ∈ Finset.range (d + 1), homogFilter d₁ P * homogFilter (d - d₁) Q := by
  classical
  apply MvPolynomial.ext
  intro m
  rw [MvPolynomial.coeff_sum, coeff_homogFilter, MvPolynomial.coeff_mul]
  simp_rw [MvPolynomial.coeff_mul, coeff_homogFilter]
  by_cases hmd : monomDeg m = d
  · simp only [hmd, ↓reduceIte]
    have hswap : (∑ d₁ ∈ Finset.range (d + 1),
        ∑ x ∈ Finset.antidiagonal m,
          (if monomDeg x.1 = d₁ then P.coeff x.1 else 0) *
            (if monomDeg x.2 = d - d₁ then Q.coeff x.2 else 0)) =
        ∑ x ∈ Finset.antidiagonal m,
          ∑ d₁ ∈ Finset.range (d + 1),
            (if monomDeg x.1 = d₁ then P.coeff x.1 else 0) *
              (if monomDeg x.2 = d - d₁ then Q.coeff x.2 else 0) :=
      Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hadd : monomDeg x.1 + monomDeg x.2 = d := by
      rw [← monomDeg_add, (Finset.mem_antidiagonal.mp hx), hmd]
    rw [Finset.sum_eq_single (monomDeg x.1)]
    · have hsub : monomDeg x.2 = d - monomDeg x.1 := by omega
      simp only [↓reduceIte, hsub]
    · intro d₁ _ hd₁
      simp only [Ne.symm hd₁, ↓reduceIte, zero_mul]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · simp only [hmd, ↓reduceIte]
    refine (Finset.sum_eq_zero fun d₁ hd₁ => ?_).symm
    refine Finset.sum_eq_zero fun x hx => ?_
    by_cases h1 : monomDeg x.1 = d₁
    · have hadd : monomDeg x.1 + monomDeg x.2 = monomDeg m := by
        rw [← monomDeg_add, Finset.mem_antidiagonal.mp hx]
      have hd1_le : d₁ ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd₁)
      have h2 : monomDeg x.2 ≠ d - d₁ := by omega
      simp only [h2, ↓reduceIte, mul_zero]
    · simp only [h1, ↓reduceIte, zero_mul]

private theorem homogFilter_zero_eq {N : ℕ} {K : Type*} [CommSemiring K]
    (P : MvPolynomial (Fin N) K) :
    homogFilter 0 P = MvPolynomial.C (MvPolynomial.eval (fun _ => 0) P) := by
  classical
  apply MvPolynomial.ext
  intro m
  rw [coeff_homogFilter, MvPolynomial.coeff_C]
  have hm0 : monomDeg m = 0 ↔ 0 = m := by
    constructor
    · intro h
      ext i
      have := Finset.sum_eq_zero_iff.mp h i (Finset.mem_univ i)
      exact this.symm
    · intro h
      subst h
      simp [monomDeg_eq]
  by_cases hz : monomDeg m = 0
  · have hm : 0 = m := hm0.mp hz
    subst hm
    simp only [hz, ↓reduceIte, MvPolynomial.eval_eq']
    rw [Finset.sum_eq_single (0 : Fin N →₀ ℕ)]
    · simp
    · intro b _ hb0
      have hex : ∃ i, b i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hb0 (Finsupp.ext hall)
      rcases hex with ⟨i, hi⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [zero_pow hi]), mul_zero]
    · intro hnot
      simp [MvPolynomial.notMem_support_iff.mp hnot]
  · have hm : ¬ (0 = m) := fun h => hz (hm0.mpr h)
    simp only [hz, hm, ↓reduceIte]

private theorem homogFilter_C {N : ℕ} {K : Type*} [CommSemiring K] (d : ℕ) (c : K) :
    homogFilter d (MvPolynomial.C c : MvPolynomial (Fin N) K) =
      if d = 0 then MvPolynomial.C c else 0 := by
  apply MvPolynomial.ext
  intro m
  rw [coeff_homogFilter]
  by_cases hm0 : m = 0
  · subst hm0
    by_cases hd0 : d = 0
    · subst hd0; simp [monomDeg_eq, MvPolynomial.coeff_C]
    · have hne : monomDeg (0 : Fin N →₀ ℕ) ≠ d := by simp [monomDeg_eq, Ne.symm hd0]
      simp [hd0, hne]
  · by_cases hd0 : d = 0
    · subst hd0
      have hm_pos : monomDeg m ≠ 0 := by
        intro hz
        apply hm0
        ext i
        exact Finset.sum_eq_zero_iff.mp hz i (Finset.mem_univ i)
      simp [hm_pos, MvPolynomial.coeff_C, Ne.symm hm0]
    · simp [hd0, MvPolynomial.coeff_C, Ne.symm hm0]

private theorem homogFilter_X {N : ℕ} {K : Type*} [CommSemiring K] (d : ℕ) (i : Fin N) :
    homogFilter d (MvPolynomial.X i : MvPolynomial (Fin N) K) =
      if d = 1 then MvPolynomial.X i else 0 := by
  apply MvPolynomial.ext
  intro m
  rw [coeff_homogFilter]
  have hm1 : monomDeg (Finsupp.single i 1) = 1 := by
    simp [monomDeg_eq, Finsupp.single_apply]
  by_cases hm : Finsupp.single i 1 = m
  · subst hm
    by_cases hd1 : d = 1
    · subst hd1; simp [hm1, MvPolynomial.coeff_X]
    · have hne : monomDeg (Finsupp.single i 1) ≠ d := by omega
      simp [hd1, hne]
  · by_cases hd1 : d = 1
    · simp only [hd1, ↓reduceIte, MvPolynomial.coeff_X, hm, ite_self]
    · simp [hd1, MvPolynomial.coeff_X, hm]

/-- Binary arithmetic DAG node: a weakest leaf, an addition gate, or a multiplication gate. -/
inductive MDNode (K : Type*) (N : ℕ) (V : Type*) : Type _
  /-- A leaf labeled by `WeakestLabel` (`X i` or `const c`). -/
  | leaf (label : WeakestLabel K N)
  /-- Addition (`⊕`) of two subnodes. -/
  | add (l r : V)
  /-- Multiplication (`⊗`) of two subnodes. -/
  | mul (l r : V)
deriving DecidableEq

/-- An acyclic binary arithmetic DAG on finite vertex type `V`, certified by `rank`. -/
structure MDPreGraph (K : Type*) (N : ℕ) (V : Type*) [Fintype V] [DecidableEq V] where
  /-- Node operation or leaf label at each vertex. -/
  node : V → MDNode K N V
  /-- Designated root vertex. -/
  root : V
  /-- Strict topological rank. -/
  rank : V → ℕ
  /-- Every child has strictly smaller rank than its parent. -/
  rank_lt : ∀ u l r, (node u = .add l r ∨ node u = .mul l r) →
    rank l < rank u ∧ rank r < rank u

namespace MDPreGraph

variable {K : Type*} {N : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- Evaluate vertex `u` of `G` at input `x : Fin N → K` by well-founded recursion on `G.rank`. -/
@[expose] def evalAt [CommSemiring K] (G : MDPreGraph K N V) (x : Fin N → K) (u : V) : K :=
  match h : G.node u with
  | .leaf l => l.eval x
  | .add l r =>
    have _hl := (G.rank_lt u l r (Or.inl h)).1
    have _hr := (G.rank_lt u l r (Or.inl h)).2
    G.evalAt x l + G.evalAt x r
  | .mul l r =>
    have _hl := (G.rank_lt u l r (Or.inr h)).1
    have _hr := (G.rank_lt u l r (Or.inr h)).2
    G.evalAt x l * G.evalAt x r
termination_by G.rank u

theorem evalAt_leaf [CommSemiring K] (G : MDPreGraph K N V) (x : Fin N → K) (u : V)
    {l : WeakestLabel K N} (h : G.node u = .leaf l) :
    G.evalAt x u = l.eval x := by
  conv_lhs => rw [evalAt]
  split <;> simp_all

theorem evalAt_add [CommSemiring K] (G : MDPreGraph K N V) (x : Fin N → K) (u l r : V)
    (h : G.node u = .add l r) :
    G.evalAt x u = G.evalAt x l + G.evalAt x r := by
  conv_lhs => rw [evalAt]
  split <;> simp_all

theorem evalAt_mul [CommSemiring K] (G : MDPreGraph K N V) (x : Fin N → K) (u l r : V)
    (h : G.node u = .mul l r) :
    G.evalAt x u = G.evalAt x l * G.evalAt x r := by
  conv_lhs => rw [evalAt]
  split <;> simp_all

/-- Reachable subcircuit vertices from `u`. -/
def reach (G : MDPreGraph K N V) (u : V) : Finset V :=
  match h : G.node u with
  | .leaf _ => {u}
  | .add l r =>
    have _hl := (G.rank_lt u l r (Or.inl h)).1
    have _hr := (G.rank_lt u l r (Or.inl h)).2
    insert u (G.reach l ∪ G.reach r)
  | .mul l r =>
    have _hl := (G.rank_lt u l r (Or.inr h)).1
    have _hr := (G.rank_lt u l r (Or.inr h)).2
    insert u (G.reach l ∪ G.reach r)
termination_by G.rank u

theorem reach_leaf (G : MDPreGraph K N V) {u : V} {l : WeakestLabel K N}
    (h : G.node u = .leaf l) :
    G.reach u = {u} := by
  conv_lhs => rw [reach]
  split <;> simp_all

theorem reach_add (G : MDPreGraph K N V) {u l r : V} (h : G.node u = .add l r) :
    G.reach u = insert u (G.reach l ∪ G.reach r) := by
  conv_lhs => rw [reach]
  split <;> simp_all

theorem reach_mul (G : MDPreGraph K N V) {u l r : V} (h : G.node u = .mul l r) :
    G.reach u = insert u (G.reach l ∪ G.reach r) := by
  conv_lhs => rw [reach]
  split <;> simp_all

theorem mem_reach_self (G : MDPreGraph K N V) (u : V) : u ∈ G.reach u := by
  rcases h : G.node u with l | ⟨l, r⟩ | ⟨l, r⟩
  · rw [G.reach_leaf h]; simp
  · rw [G.reach_add h]; simp
  · rw [G.reach_mul h]; simp

theorem rank_le_of_mem_reach (G : MDPreGraph K N V) {u v : V} (hv : v ∈ G.reach u) :
    G.rank v ≤ G.rank u := by
  induction hn : G.rank u using Nat.strong_induction_on generalizing u with
  | _ n ih =>
    subst hn
    rcases h : G.node u with l | ⟨l, r⟩ | ⟨l, r⟩
    · rw [G.reach_leaf h, Finset.mem_singleton] at hv
      subst hv; exact le_rfl
    · rw [G.reach_add h, Finset.mem_insert, Finset.mem_union] at hv
      rcases hv with rfl | hvl | hvr
      · exact le_rfl
      · exact le_of_lt (lt_of_le_of_lt
          (ih (G.rank l) (G.rank_lt u l r (Or.inl h)).1 hvl rfl)
          (G.rank_lt u l r (Or.inl h)).1)
      · exact le_of_lt (lt_of_le_of_lt
          (ih (G.rank r) (G.rank_lt u l r (Or.inl h)).2 hvr rfl)
          (G.rank_lt u l r (Or.inl h)).2)
    · rw [G.reach_mul h, Finset.mem_insert, Finset.mem_union] at hv
      rcases hv with rfl | hvl | hvr
      · exact le_rfl
      · exact le_of_lt (lt_of_le_of_lt
          (ih (G.rank l) (G.rank_lt u l r (Or.inr h)).1 hvl rfl)
          (G.rank_lt u l r (Or.inr h)).1)
      · exact le_of_lt (lt_of_le_of_lt
          (ih (G.rank r) (G.rank_lt u l r (Or.inr h)).2 hvr rfl)
          (G.rank_lt u l r (Or.inr h)).2)

/-- Multiplicative disjointness: every multiplication node has vertex-disjoint subcircuits. -/
@[expose] def IsMultDisjoint (G : MDPreGraph K N V) : Prop :=
  ∀ u l r, G.node u = .mul l r → Disjoint (G.reach l) (G.reach r)

end MDPreGraph

/-- Vertex type for the interval-indexed homogenized DAG of a circuit of size `s` in `N`
variables truncated at degree `D`. -/
inductive HomogV (N s D : ℕ) : Type
  | rootAdd (k : Fin (D + 1))
  | node (w : Fin (N + s)) (l d : Fin (D + 1))
  | mulConstL (k : Fin s) (l d : Fin (D + 1))
  | mulConstLMul (k : Fin s) (l d : Fin (D + 1))
  | mulConstR (k : Fin s) (l d : Fin (D + 1))
  | mulConstRMul (k : Fin s) (l d : Fin (D + 1))
  | mulPair (k : Fin s) (l d d1 : Fin (D + 1))
  | mulAcc (k : Fin s) (l d : Fin (D + 1)) (step : Fin (D + 2))
deriving DecidableEq

/-- Equivalence decomposing `HomogV N s D` into an iterated sum of index types. -/
@[expose] def homogVEquiv (N s D : ℕ) :
    HomogV N s D ≃
      Fin (D + 1) ⊕
      (Fin (N + s) × Fin (D + 1) × Fin (D + 1)) ⊕
      (Fin s × Fin (D + 1) × Fin (D + 1)) ⊕
      (Fin s × Fin (D + 1) × Fin (D + 1)) ⊕
      (Fin s × Fin (D + 1) × Fin (D + 1)) ⊕
      (Fin s × Fin (D + 1) × Fin (D + 1)) ⊕
      (Fin s × Fin (D + 1) × Fin (D + 1) × Fin (D + 1)) ⊕
      (Fin s × Fin (D + 1) × Fin (D + 1) × Fin (D + 2)) where
  toFun
    | .rootAdd k => .inl k
    | .node w l d => .inr (.inl (w, l, d))
    | .mulConstL k l d => .inr (.inr (.inl (k, l, d)))
    | .mulConstLMul k l d => .inr (.inr (.inr (.inl (k, l, d))))
    | .mulConstR k l d => .inr (.inr (.inr (.inr (.inl (k, l, d)))))
    | .mulConstRMul k l d => .inr (.inr (.inr (.inr (.inr (.inl (k, l, d))))))
    | .mulPair k l d d1 => .inr (.inr (.inr (.inr (.inr (.inr (.inl (k, l, d, d1)))))))
    | .mulAcc k l d st => .inr (.inr (.inr (.inr (.inr (.inr (.inr (k, l, d, st)))))))
  invFun
    | .inl k => .rootAdd k
    | .inr (.inl (w, l, d)) => .node w l d
    | .inr (.inr (.inl (k, l, d))) => .mulConstL k l d
    | .inr (.inr (.inr (.inl (k, l, d)))) => .mulConstLMul k l d
    | .inr (.inr (.inr (.inr (.inl (k, l, d))))) => .mulConstR k l d
    | .inr (.inr (.inr (.inr (.inr (.inl (k, l, d)))))) => .mulConstRMul k l d
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl (k, l, d, d1))))))) => .mulPair k l d d1
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (k, l, d, st))))))) => .mulAcc k l d st
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with x | x | x | x | x | x | x | x <;> rfl

instance (N s D : ℕ) : Fintype (HomogV N s D) :=
  Fintype.ofEquiv _ (homogVEquiv N s D).symm

theorem card_homogV_le (N s D : ℕ) :
    Fintype.card (HomogV N s D) ≤ 10 * (N + s + 1) * (D + 2) ^ 3 := by
  rw [Fintype.card_congr (homogVEquiv N s D)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have hM : 1 ≤ N + s + 1 := by omega
  have hD : 1 ≤ D + 2 := by omega
  have hpow : (D + 2) ^ 2 ≤ (D + 2) ^ 3 := Nat.pow_le_pow_right hD (by decide : 2 ≤ 3)
  have h1 : D + 1 ≤ (N + s + 1) * (D + 2) ^ 3 := by
    calc D + 1 ≤ 1 * (D + 2) ^ 2 := by nlinarith
      _ ≤ (N + s + 1) * (D + 2) ^ 3 := Nat.mul_le_mul hM hpow
  have h2 : (D + 1) * (D + 1) ≤ (D + 2) ^ 3 := by
    have : (D + 1) * (D + 1) ≤ (D + 2) ^ 2 := by nlinarith
    exact this.trans hpow
  have h3 : (D + 1) * ((D + 1) * (D + 1)) ≤ (D + 2) ^ 3 := by nlinarith
  have h4 : (D + 1) * ((D + 1) * (D + 2)) ≤ (D + 2) ^ 3 := by nlinarith
  have h2s : s * ((D + 1) * (D + 1)) ≤ (N + s + 1) * (D + 2) ^ 3 :=
    Nat.mul_le_mul (by omega) h2
  have h3s : s * ((D + 1) * ((D + 1) * (D + 1))) ≤ (N + s + 1) * (D + 2) ^ 3 :=
    Nat.mul_le_mul (by omega) h3
  have h4s : s * ((D + 1) * ((D + 1) * (D + 2))) ≤ (N + s + 1) * (D + 2) ^ 3 :=
    Nat.mul_le_mul (by omega) h4
  have h5 : (N + s) * ((D + 1) * (D + 1)) ≤ (N + s + 1) * (D + 2) ^ 3 :=
    Nat.mul_le_mul (by omega) h2
  have h10 : 10 * (N + s + 1) * (D + 2) ^ 3 = 10 * ((N + s + 1) * (D + 2) ^ 3) := by ring
  rw [h10]
  omega

private def wireToIdx {N s : ℕ} : Wire N s → Fin (N + s)
  | .input i => Fin.castAdd s i
  | .gate k => Fin.natAdd N k

private def idxToWire {N s : ℕ} (w : Fin (N + s)) : Wire N s :=
  if h : w.val < N then .input ⟨w.val, h⟩
  else .gate ⟨w.val - N, by have := w.isLt; omega⟩

private theorem idxToWire_wireToIdx {N s : ℕ} (w : Wire N s) : idxToWire (wireToIdx w) = w := by
  cases w with
  | input i => simp [wireToIdx, idxToWire, i.isLt]
  | gate k => simp [wireToIdx, idxToWire]

private def wireRank {N s : ℕ} : Wire N s → ℕ
  | .input i => i.val
  | .gate k => N + k.val

private theorem wireRank_lt_of_wire {K : Type*} {N s : ℕ} {p : Program (arithSignature K) N s}
    (k : Fin s) (a : Fin (p.lines k).op.arity) :
    wireRank ((p.lines k).wires a) < wireRank (N := N) (.gate k) := by
  cases hw : (p.lines k).wires a with
  | input i =>
    simp only [wireRank]
    exact lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)
  | gate k' =>
    have hlt := p.lt_of_lines_wires_eq_gate k a k' hw
    simp only [wireRank]
    omega

private theorem wireToIdx_lt_add {K : Type*} {N s : ℕ}
    {p : Program (arithSignature K) N s} (k : Fin s) (a : Fin (p.lines k).op.arity) :
    (wireToIdx ((p.lines k).wires a)).val < N + k.val := by
  have hlt := wireRank_lt_of_wire (p := p) k a
  cases hw : (p.lines k).wires a with
  | input i =>
    have hlt' : wireRank (N := N) (s := s) (.input i) < wireRank (N := N) (.gate k) := by
      simpa [hw] using hlt
    simpa [wireToIdx, wireRank] using hlt'
  | gate k' =>
    have hlt' : wireRank (N := N) (s := s) (.gate k') < wireRank (N := N) (.gate k) := by
      simpa [hw] using hlt
    simpa [wireToIdx, wireRank] using hlt'

private noncomputable def wirePoly {K : Type*} [CommSemiring K] {N s : ℕ}
    (p : Program (arithSignature K) N s) (w : Wire N s) : MvPolynomial (Fin N) K :=
  p.trace (arithInterpretationWith K MvPolynomial.C) MvPolynomial.X w

private def wireConstVal {K : Type*} [CommSemiring K] {N s : ℕ}
    (p : Program (arithSignature K) N s) (w : Wire N s) : K :=
  p.trace (arithInterpretation K) (fun _ => 0) w

private theorem wirePoly_gate_const {K : Type*} [CommSemiring K] {N s : ℕ}
    (p : Program (arithSignature K) N s) (k : Fin s) {c : K}
    (hop : (p.lines k).op = .const c) :
    wirePoly p (.gate k) = MvPolynomial.C c := by
  rw [wirePoly, Program.trace_gate]
  have hline : ∀ (ln : Line (arithSignature K) N s), ln.op = .const c →
      arithInterpretationWith K MvPolynomial.C ln.op
        (fun a => p.trace (arithInterpretationWith K MvPolynomial.C) MvPolynomial.X (ln.wires a)) =
        MvPolynomial.C c := by
    rintro ⟨op, wires⟩ rfl
    rfl
  exact hline (p.lines k) hop

private theorem wirePoly_gate_add {K : Type*} [CommSemiring K] {N s : ℕ}
    (p : Program (arithSignature K) N s) (k : Fin s) (hop : (p.lines k).op = .add) :
    wirePoly p (.gate k) =
      wirePoly p ((p.lines k).wires ⟨0, by simp [hop]⟩) +
        wirePoly p ((p.lines k).wires ⟨1, by simp [hop]⟩) := by
  rw [wirePoly, Program.trace_gate]
  have hline : ∀ (ln : Line (arithSignature K) N s) (hl : ln.op = .add)
      (h0 : 0 < ln.op.arity) (h1 : 1 < ln.op.arity),
      arithInterpretationWith K MvPolynomial.C ln.op
        (fun a => p.trace (arithInterpretationWith K MvPolynomial.C) MvPolynomial.X (ln.wires a)) =
        wirePoly p (ln.wires ⟨0, h0⟩) + wirePoly p (ln.wires ⟨1, h1⟩) := by
    intro ln hl
    rcases ln with ⟨op, wires⟩
    dsimp only at hl
    subst hl
    intro _ _
    rfl
  exact hline (p.lines k) hop _ _

private theorem wirePoly_gate_mul {K : Type*} [CommSemiring K] {N s : ℕ}
    (p : Program (arithSignature K) N s) (k : Fin s) (hop : (p.lines k).op = .mul) :
    wirePoly p (.gate k) =
      wirePoly p ((p.lines k).wires ⟨0, by simp [hop]⟩) *
        wirePoly p ((p.lines k).wires ⟨1, by simp [hop]⟩) := by
  rw [wirePoly, Program.trace_gate]
  have hline : ∀ (ln : Line (arithSignature K) N s) (hl : ln.op = .mul)
      (h0 : 0 < ln.op.arity) (h1 : 1 < ln.op.arity),
      arithInterpretationWith K MvPolynomial.C ln.op
        (fun a => p.trace (arithInterpretationWith K MvPolynomial.C) MvPolynomial.X (ln.wires a)) =
        wirePoly p (ln.wires ⟨0, h0⟩) * wirePoly p (ln.wires ⟨1, h1⟩) := by
    intro ln hl
    rcases ln with ⟨op, wires⟩
    dsimp only at hl
    subst hl
    intro _ _
    rfl
  exact hline (p.lines k) hop _ _

private theorem eval_zero_wirePoly {K : Type*} [CommSemiring K] {N s : ℕ}
    (p : Program (arithSignature K) N s) (w : Wire N s) :
    MvPolynomial.eval (fun _ => 0) (wirePoly p w) = wireConstVal p w := by
  induction hk : wireRank w using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    subst hk
    cases w with
    | input i => simp [wirePoly, wireConstVal]
    | gate k =>
      cases hop : (p.lines k).op with
      | const c =>
        rw [wirePoly_gate_const p k hop, wireConstVal, Program.trace_gate]
        have hline : ∀ (ln : Line (arithSignature K) N s), ln.op = .const c →
            MvPolynomial.eval (fun _ => 0) (MvPolynomial.C c : MvPolynomial (Fin N) K) =
              arithInterpretation K ln.op
                (fun a => p.trace (arithInterpretation K) (fun _ => 0) (ln.wires a)) := by
          rintro ⟨op, wires⟩ rfl
          simp [arithInterpretation, arithSignature]
        exact hline (p.lines k) hop
      | add =>
        rw [wirePoly_gate_add p k hop, map_add, wireConstVal, Program.trace_gate]
        have hline : ∀ (ln : Line (arithSignature K) N s) (hl : ln.op = .add)
            (h0 : 0 < ln.op.arity) (h1 : 1 < ln.op.arity),
            (∀ a, MvPolynomial.eval (fun _ => 0) (wirePoly p (ln.wires a)) =
              p.trace (arithInterpretation K) (fun _ => 0) (ln.wires a)) →
            MvPolynomial.eval (fun _ => 0) (wirePoly p (ln.wires ⟨0, h0⟩)) +
              MvPolynomial.eval (fun _ => 0) (wirePoly p (ln.wires ⟨1, h1⟩)) =
              arithInterpretation K ln.op
                (fun a => p.trace (arithInterpretation K) (fun _ => 0) (ln.wires a)) := by
          intro ln hl
          rcases ln with ⟨op, wires⟩
          dsimp only at hl
          subst hl
          intro _ _ hrec
          exact congrArg₂ (· + ·) (hrec _) (hrec _)
        refine hline (p.lines k) hop _ _ fun a => ?_
        exact ih _ (wireRank_lt_of_wire (p := p) k a) _ rfl
      | mul =>
        rw [wirePoly_gate_mul p k hop, map_mul, wireConstVal, Program.trace_gate]
        have hline : ∀ (ln : Line (arithSignature K) N s) (hl : ln.op = .mul)
            (h0 : 0 < ln.op.arity) (h1 : 1 < ln.op.arity),
            (∀ a, MvPolynomial.eval (fun _ => 0) (wirePoly p (ln.wires a)) =
              p.trace (arithInterpretation K) (fun _ => 0) (ln.wires a)) →
            MvPolynomial.eval (fun _ => 0) (wirePoly p (ln.wires ⟨0, h0⟩)) *
              MvPolynomial.eval (fun _ => 0) (wirePoly p (ln.wires ⟨1, h1⟩)) =
              arithInterpretation K ln.op
                (fun a => p.trace (arithInterpretation K) (fun _ => 0) (ln.wires a)) := by
          intro ln hl
          rcases ln with ⟨op, wires⟩
          dsimp only at hl
          subst hl
          intro _ _ hrec
          exact congrArg₂ (· * ·) (hrec _) (hrec _)
        refine hline (p.lines k) hop _ _ fun a => ?_
        exact ih _ (wireRank_lt_of_wire (p := p) k a) _ rfl

private def homogRank (N s D : ℕ) : HomogV N s D → ℕ
  | .mulConstL k _ d => (d.val * (N + s + 1) + (N + k.val)) * (D + 5)
  | .mulConstR k _ d => (d.val * (N + s + 1) + (N + k.val)) * (D + 5)
  | .mulConstLMul k _ d => (d.val * (N + s + 1) + (N + k.val)) * (D + 5) + 1
  | .mulConstRMul k _ d => (d.val * (N + s + 1) + (N + k.val)) * (D + 5) + 1
  | .mulPair k _ d _ => (d.val * (N + s + 1) + (N + k.val)) * (D + 5) + 1
  | .mulAcc k _ d st => (d.val * (N + s + 1) + (N + k.val)) * (D + 5) + (st.val + 2)
  | .node w _ d => (d.val * (N + s + 1) + w.val) * (D + 5) + (D + 4)
  | .rootAdd t => (D + 2) * (N + s + 1) * (D + 5) + t.val

/-- Construct the interval-indexed multiplicatively disjoint DAG for circuit `C` truncated at
degree `D`. -/
noncomputable def homogPreGraph {K : Type*} [CommSemiring K] {N : ℕ}
    (C : Circuit (arithSignature K) N 1) (D : ℕ) :
    MDPreGraph K N (HomogV N C.size D) where
  root := .rootAdd ⟨D, Nat.lt_succ_self D⟩
  rank := homogRank N C.size D
  node
    | .rootAdd ⟨0, _⟩ => .leaf (.const (wireConstVal C.program (C.outputs 0)))
    | .rootAdd ⟨t + 1, ht⟩ =>
      .add (.rootAdd ⟨t, Nat.lt_of_succ_lt ht⟩)
        (.node (wireToIdx (C.outputs 0)) ⟨0, Nat.zero_lt_succ D⟩ ⟨t + 1, ht⟩)
    | .mulConstL k _ _ =>
      match h : (C.program.lines k).op with
      | .mul => .leaf (.const (wireConstVal C.program ((C.program.lines k).wires ⟨0, by simp [h]⟩)))
      | _ => .leaf (.const 0)
    | .mulConstR k _ _ =>
      match h : (C.program.lines k).op with
      | .mul => .leaf (.const (wireConstVal C.program ((C.program.lines k).wires ⟨1, by simp [h]⟩)))
      | _ => .leaf (.const 0)
    | .mulConstLMul k l d =>
      match h : (C.program.lines k).op with
      | .mul =>
        .mul (.mulConstL k l d)
          (.node (wireToIdx ((C.program.lines k).wires ⟨1, by simp [h]⟩)) l d)
      | _ => .leaf (.const 0)
    | .mulConstRMul k l d =>
      match h : (C.program.lines k).op with
      | .mul =>
        .mul (.node (wireToIdx ((C.program.lines k).wires ⟨0, by simp [h]⟩)) l d)
          (.mulConstR k l d)
      | _ => .leaf (.const 0)
    | .mulPair k l d d1 =>
      match h : (C.program.lines k).op with
      | .mul =>
        if hd : 0 < d1.val ∧ d1.val < d.val ∧ l.val + d.val ≤ D then
          .mul
            (.node (wireToIdx ((C.program.lines k).wires ⟨0, by simp [h]⟩)) l d1)
            (.node (wireToIdx ((C.program.lines k).wires ⟨1, by simp [h]⟩))
              ⟨l.val + d1.val, by omega⟩ ⟨d.val - d1.val, by omega⟩)
        else .leaf (.const 0)
      | _ => .leaf (.const 0)
    | .mulAcc k l d ⟨0, _⟩ =>
      .add (.mulConstLMul k l d) (.mulConstRMul k l d)
    | .mulAcc k l d ⟨t + 1, ht⟩ =>
      if htd : t + 1 < d.val then
        .add (.mulAcc k l d ⟨t, Nat.lt_of_succ_lt ht⟩)
          (.mulPair k l d ⟨t + 1, by have := d.isLt; omega⟩)
      else .leaf (.const 0)
    | .node w l d =>
      if hd0 : d.val = 0 then .leaf (.const 0)
      else if hwn : w.val < N then
        if d.val = 1 then .leaf (.var ⟨w.val, hwn⟩) else .leaf (.const 0)
      else
        let k : Fin C.size := ⟨w.val - N, by have := w.isLt; omega⟩
        match h : (C.program.lines k).op with
        | .const _ => .leaf (.const 0)
        | .add =>
          .add
            (.node (wireToIdx ((C.program.lines k).wires ⟨0, by simp [h]⟩)) l d)
            (.node (wireToIdx ((C.program.lines k).wires ⟨1, by simp [h]⟩)) l d)
        | .mul =>
          if hd1 : d.val = 1 then
            .add (.mulConstLMul k l d) (.mulConstRMul k l d)
          else if hl : l.val + d.val ≤ D then
            .add (.mulAcc k l d ⟨d.val - 2, by have := d.isLt; omega⟩)
              (.mulPair k l d ⟨d.val - 1, by have := d.isLt; omega⟩)
          else .leaf (.const 0)
  rank_lt := by
    intro u l r hu
    cases u with
    | rootAdd k =>
      rcases k with ⟨_ | t, ht⟩
      · simp at hu
      · rcases hu with hu | hu <;> simp only at hu
        · obtain ⟨rfl, rfl⟩ := MDNode.add.inj hu
          refine ⟨by simp [homogRank], ?_⟩
          simp only [homogRank]
          have h1 : t + 1 ≤ D := by omega
          have h2 : (wireToIdx (C.outputs 0)).val < N + C.size := (wireToIdx _).isLt
          have h3 : (t + 1) * (N + C.size + 1) ≤ D * (N + C.size + 1) :=
            Nat.mul_le_mul_right _ h1
          have h4 : ((t + 1) * (N + C.size + 1) + (wireToIdx (C.outputs 0)).val + 1) * (D + 5) ≤
              (D + 2) * (N + C.size + 1) * (D + 5) :=
            Nat.mul_le_mul_right _ (by nlinarith)
          nlinarith
        · cases hu
    | mulConstL k l d =>
      dsimp only at hu
      split at hu <;> rcases hu with hu | hu <;> cases hu
    | mulConstR k l d =>
      dsimp only at hu
      split at hu <;> rcases hu with hu | hu <;> cases hu
    | mulConstLMul k l' d =>
      dsimp only at hu
      split at hu
      · next h =>
        rcases hu with hu | hu
        · cases hu
        · obtain ⟨rfl, rfl⟩ := MDNode.mul.inj hu
          have hlt := wireToIdx_lt_add (p := C.program) k ⟨1, by simp [h]⟩
          refine ⟨by simp [homogRank], ?_⟩
          simp only [homogRank]
          nlinarith
      · rcases hu with hu | hu <;> cases hu
    | mulConstRMul k l' d =>
      dsimp only at hu
      split at hu
      · next h =>
        rcases hu with hu | hu
        · cases hu
        · obtain ⟨rfl, rfl⟩ := MDNode.mul.inj hu
          have hlt := wireToIdx_lt_add (p := C.program) k ⟨0, by simp [h]⟩
          refine ⟨?_, by simp [homogRank]⟩
          simp only [homogRank]
          nlinarith
      · rcases hu with hu | hu <;> cases hu
    | mulPair k l' d d1 =>
      dsimp only at hu
      split at hu
      · next h =>
        split_ifs at hu with hd
        · rcases hu with hu | hu
          · cases hu
          · obtain ⟨rfl, rfl⟩ := MDNode.mul.inj hu
            have h01 : 0 < d1.val := hd.1
            have hd1 : d1.val < d.val := hd.2.1
            have hd2 : d.val - d1.val < d.val := by omega
            have hw0 : (wireToIdx ((C.program.lines k).wires ⟨0, by simp [h]⟩)).val <
                N + C.size := (wireToIdx _).isLt
            have hw1 : (wireToIdx ((C.program.lines k).wires ⟨1, by simp [h]⟩)).val <
                N + C.size := (wireToIdx _).isLt
            simp only [homogRank]
            constructor
            · have hmul : d1.val * (N + C.size + 1) +
                  (wireToIdx ((C.program.lines k).wires ⟨0, by simp [h]⟩)).val + 1 ≤
                  (d1.val + 1) * (N + C.size + 1) := by nlinarith
              have hle : (d1.val + 1) * (N + C.size + 1) ≤ d.val * (N + C.size + 1) :=
                Nat.mul_le_mul_right _ (by omega)
              nlinarith
            · have hmul : (d.val - d1.val) * (N + C.size + 1) +
                  (wireToIdx ((C.program.lines k).wires ⟨1, by simp [h]⟩)).val + 1 ≤
                  ((d.val - d1.val) + 1) * (N + C.size + 1) := by nlinarith
              have hle : ((d.val - d1.val) + 1) * (N + C.size + 1) ≤ d.val * (N + C.size + 1) :=
                Nat.mul_le_mul_right _ (by omega)
              nlinarith
        · rcases hu with hu | hu <;> cases hu
      · rcases hu with hu | hu <;> cases hu
    | mulAcc k l' d st =>
      rcases st with ⟨_ | t, ht⟩
      · rcases hu with hu | hu <;> simp only at hu
        · obtain ⟨rfl, rfl⟩ := MDNode.add.inj hu
          simp [homogRank]
        · cases hu
      · dsimp only at hu
        split_ifs at hu with htd
        · rcases hu with hu | hu
          · obtain ⟨rfl, rfl⟩ := MDNode.add.inj hu
            simp [homogRank]
          · cases hu
        · rcases hu with hu | hu <;> cases hu
    | node w l' d =>
      dsimp only at hu
      by_cases hd0 : d.val = 0
      · simp only [hd0, ↓reduceDIte] at hu
        rcases hu with hu | hu <;> cases hu
      · by_cases hwn : w.val < N
        · simp only [hd0, hwn, ↓reduceDIte] at hu
          split_ifs at hu <;> rcases hu with hu | hu <;> cases hu
        · simp only [hd0, hwn, ↓reduceDIte] at hu
          set k : Fin C.size := ⟨w.val - N, by have := w.isLt; omega⟩
          have hwk : N + k.val = w.val := by simp [k]; omega
          cases hop : (C.program.lines k).op with
          | const c =>
            have hmatch : (match h : (C.program.lines k).op with
                | .const _ => MDNode.leaf (WeakestLabel.const (K := K) (n := N) 0)
                | .add => MDNode.add
                    (HomogV.node (wireToIdx ((C.program.lines k).wires ⟨0, by simp [h]⟩)) l' d)
                    (HomogV.node (wireToIdx ((C.program.lines k).wires ⟨1, by simp [h]⟩)) l' d)
                | .mul =>
                  if hd1 : d.val = 1 then
                    MDNode.add (HomogV.mulConstLMul k l' d) (HomogV.mulConstRMul k l' d)
                  else if hl : l'.val + d.val ≤ D then
                    MDNode.add (HomogV.mulAcc k l' d ⟨d.val - 2, by have := d.isLt; omega⟩)
                      (HomogV.mulPair k l' d ⟨d.val - 1, by have := d.isLt; omega⟩)
                  else MDNode.leaf (.const 0)) =
                MDNode.leaf (WeakestLabel.const (K := K) (n := N) 0) := by
              split <;> simp_all
            rw [hmatch] at hu; rcases hu with hu | hu <;> cases hu
          | add =>
            have hmatch : (match h : (C.program.lines k).op with
                | .const _ => MDNode.leaf (WeakestLabel.const (K := K) (n := N) 0)
                | .add => MDNode.add
                    (HomogV.node (wireToIdx ((C.program.lines k).wires ⟨0, by simp [h]⟩)) l' d)
                    (HomogV.node (wireToIdx ((C.program.lines k).wires ⟨1, by simp [h]⟩)) l' d)
                | .mul =>
                  if hd1 : d.val = 1 then
                    MDNode.add (HomogV.mulConstLMul k l' d) (HomogV.mulConstRMul k l' d)
                  else if hl : l'.val + d.val ≤ D then
                    MDNode.add (HomogV.mulAcc k l' d ⟨d.val - 2, by have := d.isLt; omega⟩)
                      (HomogV.mulPair k l' d ⟨d.val - 1, by have := d.isLt; omega⟩)
                  else MDNode.leaf (.const 0)) =
                MDNode.add (K := K) (N := N)
                  (HomogV.node (wireToIdx ((C.program.lines k).wires ⟨0, by simp [hop]⟩)) l' d)
                  (HomogV.node (wireToIdx
                    ((C.program.lines k).wires ⟨1, by simp [hop]⟩)) l' d) := by
              split <;> simp_all
            rw [hmatch] at hu
            rcases hu with hu | hu
            · obtain ⟨rfl, rfl⟩ := MDNode.add.inj hu
              have hlt0 := wireToIdx_lt_add (p := C.program) k ⟨0, by simp [hop]⟩
              have hlt1 := wireToIdx_lt_add (p := C.program) k ⟨1, by simp [hop]⟩
              simp only [homogRank]
              constructor <;> nlinarith
            · cases hu
          | mul =>
            have hmatch : (match h : (C.program.lines k).op with
                | .const _ => MDNode.leaf (WeakestLabel.const (K := K) (n := N) 0)
                | .add => MDNode.add
                    (HomogV.node (wireToIdx ((C.program.lines k).wires ⟨0, by simp [h]⟩)) l' d)
                    (HomogV.node (wireToIdx ((C.program.lines k).wires ⟨1, by simp [h]⟩)) l' d)
                | .mul =>
                  if hd1 : d.val = 1 then
                    MDNode.add (HomogV.mulConstLMul k l' d) (HomogV.mulConstRMul k l' d)
                  else if hl : l'.val + d.val ≤ D then
                    MDNode.add (HomogV.mulAcc k l' d ⟨d.val - 2, by have := d.isLt; omega⟩)
                      (HomogV.mulPair k l' d ⟨d.val - 1, by have := d.isLt; omega⟩)
                  else MDNode.leaf (.const 0)) =
                (if hd1 : d.val = 1 then
                  MDNode.add (K := K) (N := N)
                    (HomogV.mulConstLMul k l' d) (HomogV.mulConstRMul k l' d)
                else if hl : l'.val + d.val ≤ D then
                  MDNode.add (K := K) (N := N)
                    (HomogV.mulAcc k l' d ⟨d.val - 2, by have := d.isLt; omega⟩)
                    (HomogV.mulPair k l' d ⟨d.val - 1, by have := d.isLt; omega⟩)
                else MDNode.leaf (.const 0)) := by
              split <;> simp_all
            rw [hmatch] at hu
            by_cases hd1 : d.val = 1
            · simp only [hd1, ↓reduceDIte] at hu
              rcases hu with hu | hu
              · obtain ⟨rfl, rfl⟩ := MDNode.add.inj hu; simp only [homogRank, hwk]; omega
              · cases hu
            · by_cases hl : l'.val + d.val ≤ D
              · simp only [hd1, hl, ↓reduceDIte] at hu
                rcases hu with hu | hu
                · obtain ⟨rfl, rfl⟩ := MDNode.add.inj hu
                  have hdlt : d.val ≤ D := Nat.lt_succ_iff.mp d.isLt
                  have hge2 : 2 ≤ d.val := by omega
                  simp only [homogRank, hwk]; omega
                · cases hu
              · simp only [hd1, hl, ↓reduceDIte] at hu
                rcases hu with hu | hu <;> cases hu

private theorem homogNode_mulConstL_mul {K : Type*} [CommSemiring K] {N D : ℕ}
    (C : Circuit (arithSignature K) N 1) (k : Fin C.size) (l d : Fin (D + 1))
    (hop : (C.program.lines k).op = .mul) :
    (homogPreGraph C D).node (.mulConstL k l d) =
      .leaf (.const (wireConstVal C.program ((C.program.lines k).wires ⟨0, by simp [hop]⟩))) := by
  dsimp only [homogPreGraph]
  split <;> simp_all

private theorem homogNode_mulConstL_ne {K : Type*} [CommSemiring K] {N D : ℕ}
    (C : Circuit (arithSignature K) N 1) (k : Fin C.size) (l d : Fin (D + 1))
    (hop : (C.program.lines k).op ≠ .mul) :
    (homogPreGraph C D).node (.mulConstL k l d) = .leaf (.const 0) := by
  dsimp only [homogPreGraph]
  split <;> simp_all

private theorem homogNode_mulConstR_mul {K : Type*} [CommSemiring K] {N D : ℕ}
    (C : Circuit (arithSignature K) N 1) (k : Fin C.size) (l d : Fin (D + 1))
    (hop : (C.program.lines k).op = .mul) :
    (homogPreGraph C D).node (.mulConstR k l d) =
      .leaf (.const (wireConstVal C.program ((C.program.lines k).wires ⟨1, by simp [hop]⟩))) := by
  dsimp only [homogPreGraph]
  split <;> simp_all

private theorem homogNode_mulConstR_ne {K : Type*} [CommSemiring K] {N D : ℕ}
    (C : Circuit (arithSignature K) N 1) (k : Fin C.size) (l d : Fin (D + 1))
    (hop : (C.program.lines k).op ≠ .mul) :
    (homogPreGraph C D).node (.mulConstR k l d) = .leaf (.const 0) := by
  dsimp only [homogPreGraph]
  split <;> simp_all

private theorem homogNode_mulConstLMul_mul {K : Type*} [CommSemiring K] {N D : ℕ}
    (C : Circuit (arithSignature K) N 1) (k : Fin C.size) (l d : Fin (D + 1))
    (hop : (C.program.lines k).op = .mul) :
    (homogPreGraph C D).node (.mulConstLMul k l d) =
      .mul (.mulConstL k l d)
        (.node (wireToIdx ((C.program.lines k).wires ⟨1, by simp [hop]⟩)) l d) := by
  dsimp only [homogPreGraph]
  split <;> simp_all

private theorem homogNode_mulConstLMul_ne {K : Type*} [CommSemiring K] {N D : ℕ}
    (C : Circuit (arithSignature K) N 1) (k : Fin C.size) (l d : Fin (D + 1))
    (hop : (C.program.lines k).op ≠ .mul) :
    (homogPreGraph C D).node (.mulConstLMul k l d) = .leaf (.const 0) := by
  dsimp only [homogPreGraph]
  split <;> simp_all

private theorem homogNode_mulConstRMul_mul {K : Type*} [CommSemiring K] {N D : ℕ}
    (C : Circuit (arithSignature K) N 1) (k : Fin C.size) (l d : Fin (D + 1))
    (hop : (C.program.lines k).op = .mul) :
    (homogPreGraph C D).node (.mulConstRMul k l d) =
      .mul (.node (wireToIdx ((C.program.lines k).wires ⟨0, by simp [hop]⟩)) l d)
        (.mulConstR k l d) := by
  dsimp only [homogPreGraph]
  split <;> simp_all

private theorem homogNode_mulConstRMul_ne {K : Type*} [CommSemiring K] {N D : ℕ}
    (C : Circuit (arithSignature K) N 1) (k : Fin C.size) (l d : Fin (D + 1))
    (hop : (C.program.lines k).op ≠ .mul) :
    (homogPreGraph C D).node (.mulConstRMul k l d) = .leaf (.const 0) := by
  dsimp only [homogPreGraph]
  split <;> simp_all

private theorem homogNode_mulPair_mul {K : Type*} [CommSemiring K] {N D : ℕ}
    (C : Circuit (arithSignature K) N 1) (k : Fin C.size) (l d d1 : Fin (D + 1))
    (hop : (C.program.lines k).op = .mul)
    (hd : 0 < d1.val ∧ d1.val < d.val ∧ l.val + d.val ≤ D) :
    (homogPreGraph C D).node (.mulPair k l d d1) =
      .mul (.node (wireToIdx ((C.program.lines k).wires ⟨0, by simp [hop]⟩)) l d1)
        (.node (wireToIdx ((C.program.lines k).wires ⟨1, by simp [hop]⟩))
          ⟨l.val + d1.val, by omega⟩ ⟨d.val - d1.val, by omega⟩) := by
  dsimp only [homogPreGraph]
  split <;> simp_all [↓reduceDIte]

private theorem homogNode_mulPair_leaf {K : Type*} [CommSemiring K] {N D : ℕ}
    (C : Circuit (arithSignature K) N 1) (k : Fin C.size) (l d d1 : Fin (D + 1))
    (hnot : (C.program.lines k).op ≠ .mul ∨ ¬ (0 < d1.val ∧ d1.val < d.val ∧ l.val + d.val ≤ D)) :
    (homogPreGraph C D).node (.mulPair k l d d1) = .leaf (.const 0) := by
  dsimp only [homogPreGraph]
  split
  · rcases hnot with h1 | h2
    · exact absurd ‹_› h1
    · simp only [h2, ↓reduceDIte]
  · rfl

private theorem homogNode_node_gate_const {K : Type*} [CommSemiring K] {N D : ℕ}
    (C : Circuit (arithSignature K) N 1) (w : Fin (N + C.size)) (l d : Fin (D + 1))
    (hd0 : d.val ≠ 0) (hwn : ¬ w.val < N) {c : K}
    (hop : (C.program.lines ⟨w.val - N, by have := w.isLt; omega⟩).op = .const c) :
    (homogPreGraph C D).node (.node w l d) = .leaf (.const 0) := by
  dsimp only [homogPreGraph]
  simp only [hd0, hwn, ↓reduceDIte]
  split <;> simp_all

private theorem homogNode_node_gate_add {K : Type*} [CommSemiring K] {N D : ℕ}
    (C : Circuit (arithSignature K) N 1) (w : Fin (N + C.size)) (l d : Fin (D + 1))
    (hd0 : d.val ≠ 0) (hwn : ¬ w.val < N)
    (hop : (C.program.lines ⟨w.val - N, by have := w.isLt; omega⟩).op = .add) :
    (homogPreGraph C D).node (.node w l d) =
      .add (.node (wireToIdx ((C.program.lines ⟨w.val - N,
              by have := w.isLt; omega⟩).wires ⟨0, by simp [hop]⟩)) l d)
        (.node (wireToIdx ((C.program.lines ⟨w.val - N,
            by have := w.isLt; omega⟩).wires ⟨1, by simp [hop]⟩)) l d) := by
  dsimp only [homogPreGraph]
  simp only [hd0, hwn, ↓reduceDIte]
  split <;> simp_all

private theorem homogNode_node_gate_mul_one {K : Type*} [CommSemiring K] {N D : ℕ}
    (C : Circuit (arithSignature K) N 1) (w : Fin (N + C.size)) (l d : Fin (D + 1))
    (hd0 : d.val ≠ 0) (hwn : ¬ w.val < N) (hd1 : d.val = 1)
    (hop : (C.program.lines ⟨w.val - N, by have := w.isLt; omega⟩).op = .mul) :
    (homogPreGraph C D).node (.node w l d) =
      .add (.mulConstLMul ⟨w.val - N, by have := w.isLt; omega⟩ l d)
        (.mulConstRMul ⟨w.val - N, by have := w.isLt; omega⟩ l d) := by
  dsimp only [homogPreGraph]
  simp only [hd0, hwn, ↓reduceDIte]
  split <;> simp_all [↓reduceDIte]

private theorem homogNode_node_gate_mul_ge2 {K : Type*} [CommSemiring K] {N D : ℕ}
    (C : Circuit (arithSignature K) N 1) (w : Fin (N + C.size)) (l d : Fin (D + 1))
    (hd0 : d.val ≠ 0) (hwn : ¬ w.val < N) (hd1 : d.val ≠ 1) (hl : l.val + d.val ≤ D)
    (hop : (C.program.lines ⟨w.val - N, by have := w.isLt; omega⟩).op = .mul) :
    (homogPreGraph C D).node (.node w l d) =
      .add
        (.mulAcc ⟨w.val - N, by have := w.isLt; omega⟩ l d ⟨d.val - 2, by have := d.isLt; omega⟩)
        (.mulPair ⟨w.val - N, by have := w.isLt; omega⟩ l d
          ⟨d.val - 1, by have := d.isLt; omega⟩) := by
  dsimp only [homogPreGraph]
  simp only [hd0, hwn, ↓reduceDIte]
  split <;> simp_all [↓reduceDIte]

private theorem homogNode_node_gate_mul_out {K : Type*} [CommSemiring K] {N D : ℕ}
    (C : Circuit (arithSignature K) N 1) (w : Fin (N + C.size)) (l d : Fin (D + 1))
    (hd0 : d.val ≠ 0) (hwn : ¬ w.val < N) (hd1 : d.val ≠ 1) (hl : ¬ l.val + d.val ≤ D)
    (hop : (C.program.lines ⟨w.val - N, by have := w.isLt; omega⟩).op = .mul) :
    (homogPreGraph C D).node (.node w l d) = .leaf (.const 0) := by
  dsimp only [homogPreGraph]
  simp only [hd0, hwn, ↓reduceDIte]
  split <;> simp_all [↓reduceDIte]

private def HomogInInt {N s D : ℕ} (lo hi boundW : ℕ) : HomogV N s D → Prop
  | .rootAdd _ => False
  | .node w l d => w.val < boundW ∧ 0 < d.val ∧ lo ≤ l.val ∧ l.val + d.val ≤ hi
  | .mulConstL k l d => N + k.val < boundW ∧ 0 < d.val ∧ lo ≤ l.val ∧ l.val + d.val ≤ hi
  | .mulConstLMul k l d => N + k.val < boundW ∧ 0 < d.val ∧ lo ≤ l.val ∧ l.val + d.val ≤ hi
  | .mulConstR k l d => N + k.val < boundW ∧ 0 < d.val ∧ lo ≤ l.val ∧ l.val + d.val ≤ hi
  | .mulConstRMul k l d => N + k.val < boundW ∧ 0 < d.val ∧ lo ≤ l.val ∧ l.val + d.val ≤ hi
  | .mulPair k l d d1 =>
    N + k.val < boundW ∧ 0 < d1.val ∧ d1.val < d.val ∧ lo ≤ l.val ∧ l.val + d.val ≤ hi
  | .mulAcc k l d _ => N + k.val < boundW ∧ 0 < d.val ∧ lo ≤ l.val ∧ l.val + d.val ≤ hi

private def homogVInterval {N s D : ℕ} : HomogV N s D → ℕ × ℕ
  | .rootAdd _ => (0, 0)
  | .node _ l d => (l.val, l.val + d.val)
  | .mulConstL _ l d => (l.val, l.val + d.val)
  | .mulConstLMul _ l d => (l.val, l.val + d.val)
  | .mulConstR _ l d => (l.val, l.val + d.val)
  | .mulConstRMul _ l d => (l.val, l.val + d.val)
  | .mulPair _ l d _ => (l.val, l.val + d.val)
  | .mulAcc _ l d _ => (l.val, l.val + d.val)

private theorem homogVInterval_of_inInt {N s D lo hi boundW : ℕ} {v : HomogV N s D}
    (hv : HomogInInt lo hi boundW v) :
    (homogVInterval v).1 < (homogVInterval v).2 ∧
      lo ≤ (homogVInterval v).1 ∧ (homogVInterval v).2 ≤ hi := by
  cases v <;> simp only [HomogInInt, homogVInterval] at hv ⊢ <;> omega

private theorem homogInInt_reach {K : Type*} [CommSemiring K] {N D : ℕ}
    (C : Circuit (arithSignature K) N 1) (lo hi boundW : ℕ) :
    ∀ u, HomogInInt lo hi boundW u →
      ∀ v ∈ (homogPreGraph C D).reach u, HomogInInt lo hi boundW v := by
  intro u hu v hv
  induction hr : (homogPreGraph C D).rank u using Nat.strong_induction_on
      generalizing u with
  | _ n ih =>
    subst hr
    have hstep : ∀ (a : HomogV N C.size D),
        ((∃ b, (homogPreGraph C D).node u = .add a b ∨ (homogPreGraph C D).node u = .add b a) ∨
         (∃ b, (homogPreGraph C D).node u = .mul a b ∨ (homogPreGraph C D).node u = .mul b a)) →
        HomogInInt lo hi boundW a → v ∈ (homogPreGraph C D).reach a →
        HomogInInt lo hi boundW v := fun a hab ha hv' => by
      have hlt : (homogPreGraph C D).rank a < (homogPreGraph C D).rank u := by
        rcases hab with ⟨b, h | h⟩ | ⟨b, h | h⟩
        · exact ((homogPreGraph C D).rank_lt u a b (Or.inl h)).1
        · exact ((homogPreGraph C D).rank_lt u b a (Or.inl h)).2
        · exact ((homogPreGraph C D).rank_lt u a b (Or.inr h)).1
        · exact ((homogPreGraph C D).rank_lt u b a (Or.inr h)).2
      exact ih _ hlt a ha hv' rfl
    cases u with
    | rootAdd _ => exact absurd hu id
    | mulConstL k l d =>
      by_cases hop : (C.program.lines k).op = .mul
      · rw [MDPreGraph.reach_leaf _ (homogNode_mulConstL_mul C k l d hop),
          Finset.mem_singleton] at hv
        subst hv; exact hu
      · rw [MDPreGraph.reach_leaf _ (homogNode_mulConstL_ne C k l d hop),
          Finset.mem_singleton] at hv
        subst hv; exact hu
    | mulConstR k l d =>
      by_cases hop : (C.program.lines k).op = .mul
      · rw [MDPreGraph.reach_leaf _ (homogNode_mulConstR_mul C k l d hop),
          Finset.mem_singleton] at hv
        subst hv; exact hu
      · rw [MDPreGraph.reach_leaf _ (homogNode_mulConstR_ne C k l d hop),
          Finset.mem_singleton] at hv
        subst hv; exact hu
    | mulConstLMul k l d =>
      dsimp only [HomogInInt] at hu
      by_cases hop : (C.program.lines k).op = .mul
      · have hnd := homogNode_mulConstLMul_mul C k l d hop
        rw [MDPreGraph.reach_mul _ hnd, Finset.mem_insert, Finset.mem_union] at hv
        rcases hv with rfl | hv1 | hv2
        · exact hu
        · exact hstep _ (Or.inr ⟨_, Or.inl hnd⟩) hu hv1
        · have hw1 := wireToIdx_lt_add (p := C.program) k ⟨1, by simp [hop]⟩
          exact hstep _ (Or.inr ⟨_, Or.inr hnd⟩) ⟨by omega, hu.2⟩ hv2
      · rw [MDPreGraph.reach_leaf _ (homogNode_mulConstLMul_ne C k l d hop),
          Finset.mem_singleton] at hv
        subst hv; exact hu
    | mulConstRMul k l d =>
      dsimp only [HomogInInt] at hu
      by_cases hop : (C.program.lines k).op = .mul
      · have hnd := homogNode_mulConstRMul_mul C k l d hop
        rw [MDPreGraph.reach_mul _ hnd, Finset.mem_insert, Finset.mem_union] at hv
        rcases hv with rfl | hv1 | hv2
        · exact hu
        · have hw0 := wireToIdx_lt_add (p := C.program) k ⟨0, by simp [hop]⟩
          exact hstep _ (Or.inr ⟨_, Or.inl hnd⟩) ⟨by omega, hu.2⟩ hv1
        · exact hstep _ (Or.inr ⟨_, Or.inr hnd⟩) hu hv2
      · rw [MDPreGraph.reach_leaf _ (homogNode_mulConstRMul_ne C k l d hop),
          Finset.mem_singleton] at hv
        subst hv; exact hu
    | mulPair k l d d1 =>
      dsimp only [HomogInInt] at hu
      by_cases hcond : (C.program.lines k).op = .mul ∧
          (0 < d1.val ∧ d1.val < d.val ∧ l.val + d.val ≤ D)
      · have hnd := homogNode_mulPair_mul C k l d d1 hcond.1 hcond.2
        rw [MDPreGraph.reach_mul _ hnd, Finset.mem_insert, Finset.mem_union] at hv
        rcases hv with rfl | hv1 | hv2
        · exact hu
        · have hw0 := wireToIdx_lt_add (p := C.program) k ⟨0, by simp [hcond.1]⟩
          exact hstep _ (Or.inr ⟨_, Or.inl hnd⟩)
            ⟨by omega, hcond.2.1, hu.2.2.2.1, by omega⟩ hv1
        · have hw1 := wireToIdx_lt_add (p := C.program) k ⟨1, by simp [hcond.1]⟩
          exact hstep _ (Or.inr ⟨_, Or.inr hnd⟩)
            ⟨by omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩ hv2
      · have hnot : (C.program.lines k).op ≠ .mul ∨
            ¬ (0 < d1.val ∧ d1.val < d.val ∧ l.val + d.val ≤ D) := by
          by_cases hm : (C.program.lines k).op = .mul
          · exact Or.inr (fun hd => hcond ⟨hm, hd⟩)
          · exact Or.inl hm
        rw [MDPreGraph.reach_leaf _ (homogNode_mulPair_leaf C k l d d1 hnot),
          Finset.mem_singleton] at hv
        subst hv; exact hu
    | mulAcc k l d st =>
      dsimp only [HomogInInt] at hu
      rcases st with ⟨_ | t, ht⟩
      · have hnd : (homogPreGraph C D).node (.mulAcc k l d ⟨0, ht⟩) =
            .add (.mulConstLMul k l d) (.mulConstRMul k l d) := rfl
        rw [MDPreGraph.reach_add _ hnd, Finset.mem_insert, Finset.mem_union] at hv
        rcases hv with rfl | hv1 | hv2
        · exact hu
        · exact hstep _ (Or.inl ⟨_, Or.inl hnd⟩) hu hv1
        · exact hstep _ (Or.inl ⟨_, Or.inr hnd⟩) hu hv2
      · by_cases htd : t + 1 < d.val
        · have hnd : (homogPreGraph C D).node (.mulAcc k l d ⟨t + 1, ht⟩) =
              .add (.mulAcc k l d ⟨t, Nat.lt_of_succ_lt ht⟩)
                (.mulPair k l d ⟨t + 1, by have := d.isLt; omega⟩) := by
            simp only [homogPreGraph, htd, ↓reduceDIte]
          rw [MDPreGraph.reach_add _ hnd, Finset.mem_insert, Finset.mem_union] at hv
          rcases hv with rfl | hv1 | hv2
          · exact hu
          · exact hstep _ (Or.inl ⟨_, Or.inl hnd⟩) hu hv1
          · exact hstep _ (Or.inl ⟨_, Or.inr hnd⟩)
              ⟨hu.1, by dsimp; omega, by dsimp; omega, hu.2.2⟩ hv2
        · have hnd : (homogPreGraph C D).node (.mulAcc k l d ⟨t + 1, ht⟩) =
              .leaf (.const 0) := by
            simp only [homogPreGraph, htd, ↓reduceDIte]
          rw [MDPreGraph.reach_leaf _ hnd, Finset.mem_singleton] at hv; subst hv; exact hu
    | node w l d =>
      dsimp only [HomogInInt] at hu
      by_cases hd0 : d.val = 0
      · omega
      · by_cases hwn : w.val < N
        · by_cases hd1 : d.val = 1
          · have hnd : (homogPreGraph C D).node (.node w l d) = .leaf (.var ⟨w.val, hwn⟩) := by
              simp only [homogPreGraph, hwn, hd1, Nat.one_ne_zero, ↓reduceDIte, ↓reduceIte]
            rw [MDPreGraph.reach_leaf _ hnd, Finset.mem_singleton] at hv; subst hv; exact hu
          · have hnd : (homogPreGraph C D).node (.node w l d) = .leaf (.const 0) := by
              simp only [homogPreGraph, hd0, hwn, hd1, ↓reduceDIte, ↓reduceIte]
            rw [MDPreGraph.reach_leaf _ hnd, Finset.mem_singleton] at hv; subst hv; exact hu
        · set k : Fin C.size := ⟨w.val - N, by have := w.isLt; omega⟩
          have hwk : N + k.val = w.val := by simp [k]; omega
          cases hop : (C.program.lines k).op with
          | const c =>
            rw [MDPreGraph.reach_leaf _ (homogNode_node_gate_const C w l d hd0 hwn hop),
              Finset.mem_singleton] at hv
            subst hv; exact hu
          | add =>
            have hnd : (homogPreGraph C D).node (.node w l d) =
                .add (.node (wireToIdx ((C.program.lines k).wires ⟨0, by simp [hop]⟩)) l d)
                  (.node (wireToIdx ((C.program.lines k).wires ⟨1, by simp [hop]⟩)) l d) :=
              homogNode_node_gate_add C w l d hd0 hwn hop
            rw [MDPreGraph.reach_add _ hnd, Finset.mem_insert, Finset.mem_union] at hv
            rcases hv with rfl | hv1 | hv2
            · exact hu
            · have hw0 := wireToIdx_lt_add (p := C.program) k ⟨0, by simp [hop]⟩
              exact hstep _ (Or.inl ⟨_, Or.inl hnd⟩) ⟨by omega, hu.2⟩ hv1
            · have hw1 := wireToIdx_lt_add (p := C.program) k ⟨1, by simp [hop]⟩
              exact hstep _ (Or.inl ⟨_, Or.inr hnd⟩) ⟨by omega, hu.2⟩ hv2
          | mul =>
            by_cases hd1 : d.val = 1
            · have hnd := homogNode_node_gate_mul_one C w l d hd0 hwn hd1 hop
              rw [MDPreGraph.reach_add _ hnd, Finset.mem_insert, Finset.mem_union] at hv
              rcases hv with rfl | hv1 | hv2
              · exact hu
              · exact hstep _ (Or.inl ⟨_, Or.inl hnd⟩) ⟨by omega, hu.2⟩ hv1
              · exact hstep _ (Or.inl ⟨_, Or.inr hnd⟩) ⟨by omega, hu.2⟩ hv2
            · by_cases hl : l.val + d.val ≤ D
              · have hnd := homogNode_node_gate_mul_ge2 C w l d hd0 hwn hd1 hl hop
                have hd_ge2 : 2 ≤ d.val := by have := hu.2.1; omega
                rw [MDPreGraph.reach_add _ hnd, Finset.mem_insert, Finset.mem_union] at hv
                rcases hv with rfl | hv1 | hv2
                · exact hu
                · exact hstep _ (Or.inl ⟨_, Or.inl hnd⟩) ⟨by omega, hu.2⟩ hv1
                · exact hstep _ (Or.inl ⟨_, Or.inr hnd⟩)
                    ⟨by omega, by dsimp; omega, by dsimp; omega, hu.2.2⟩ hv2
              · have hnd := homogNode_node_gate_mul_out C w l d hd0 hwn hd1 hl hop
                rw [MDPreGraph.reach_leaf _ hnd, Finset.mem_singleton] at hv
                subst hv; exact hu

theorem isMultDisjoint_homogPreGraph {K : Type*} [CommSemiring K] {N : ℕ}
    (C : Circuit (arithSignature K) N 1) (D : ℕ) :
    (homogPreGraph C D).IsMultDisjoint := by
  intro u l r hu
  rw [Finset.disjoint_left]
  intro v hvl hvr
  cases u with
  | rootAdd k =>
    rcases k with ⟨_ | t, ht⟩
    · dsimp only [homogPreGraph] at hu; cases hu
    · dsimp only [homogPreGraph] at hu; cases hu
  | mulConstL k l' d =>
    by_cases hop : (C.program.lines k).op = .mul
    · rw [homogNode_mulConstL_mul C k l' d hop] at hu; cases hu
    · rw [homogNode_mulConstL_ne C k l' d hop] at hu; cases hu
  | mulConstR k l' d =>
    by_cases hop : (C.program.lines k).op = .mul
    · rw [homogNode_mulConstR_mul C k l' d hop] at hu; cases hu
    · rw [homogNode_mulConstR_ne C k l' d hop] at hu; cases hu
  | mulConstLMul k l' d =>
    by_cases hop : (C.program.lines k).op = .mul
    · rw [homogNode_mulConstLMul_mul C k l' d hop] at hu
      obtain ⟨rfl, rfl⟩ := MDNode.mul.inj hu
      have hv1 : v = .mulConstL k l' d := by
        rw [MDPreGraph.reach_leaf _ (homogNode_mulConstL_mul C k l' d hop),
          Finset.mem_singleton] at hvl
        exact hvl
      subst hv1
      have hw1 := wireToIdx_lt_add (p := C.program) k ⟨1, by simp [hop]⟩
      by_cases hd0 : d.val = 0
      · have hnd : (homogPreGraph C D).node
            (.node (wireToIdx ((C.program.lines k).wires ⟨1, by simp [hop]⟩)) l' d) =
            .leaf (.const 0) := by
          simp only [homogPreGraph, hd0, ↓reduceDIte]
        rw [MDPreGraph.reach_leaf _ hnd, Finset.mem_singleton] at hvr
        cases hvr
      · have hin := homogInInt_reach C (lo := 0) (hi := 2 * D + 2)
          (boundW := (wireToIdx ((C.program.lines k).wires ⟨1, by simp [hop]⟩)).val + 1)
          (.node (wireToIdx ((C.program.lines k).wires ⟨1, by simp [hop]⟩)) l' d)
          ⟨by omega, Nat.pos_of_ne_zero hd0, Nat.zero_le _,
            by have := l'.isLt; have := d.isLt; omega⟩
          (.mulConstL k l' d) hvr
        dsimp only [HomogInInt] at hin
        omega
    · rw [homogNode_mulConstLMul_ne C k l' d hop] at hu; cases hu
  | mulConstRMul k l' d =>
    by_cases hop : (C.program.lines k).op = .mul
    · rw [homogNode_mulConstRMul_mul C k l' d hop] at hu
      obtain ⟨rfl, rfl⟩ := MDNode.mul.inj hu
      have hv2 : v = .mulConstR k l' d := by
        rw [MDPreGraph.reach_leaf _ (homogNode_mulConstR_mul C k l' d hop),
          Finset.mem_singleton] at hvr
        exact hvr
      subst hv2
      have hw0 := wireToIdx_lt_add (p := C.program) k ⟨0, by simp [hop]⟩
      by_cases hd0 : d.val = 0
      · have hnd : (homogPreGraph C D).node
            (.node (wireToIdx ((C.program.lines k).wires ⟨0, by simp [hop]⟩)) l' d) =
            .leaf (.const 0) := by
          simp only [homogPreGraph, hd0, ↓reduceDIte]
        rw [MDPreGraph.reach_leaf _ hnd, Finset.mem_singleton] at hvl
        cases hvl
      · have hin := homogInInt_reach C (lo := 0) (hi := 2 * D + 2)
          (boundW := (wireToIdx ((C.program.lines k).wires ⟨0, by simp [hop]⟩)).val + 1)
          (.node (wireToIdx ((C.program.lines k).wires ⟨0, by simp [hop]⟩)) l' d)
          ⟨by omega, Nat.pos_of_ne_zero hd0, Nat.zero_le _,
            by have := l'.isLt; have := d.isLt; omega⟩
          (.mulConstR k l' d) hvl
        dsimp only [HomogInInt] at hin
        omega
    · rw [homogNode_mulConstRMul_ne C k l' d hop] at hu; cases hu
  | mulPair k l' d d1 =>
    by_cases hcond : (C.program.lines k).op = .mul ∧
        (0 < d1.val ∧ d1.val < d.val ∧ l'.val + d.val ≤ D)
    · rw [homogNode_mulPair_mul C k l' d d1 hcond.1 hcond.2] at hu
      obtain ⟨rfl, rfl⟩ := MDNode.mul.inj hu
      have hin1 := homogInInt_reach C (lo := l'.val) (hi := l'.val + d1.val)
        (boundW := N + C.size)
        (.node (wireToIdx ((C.program.lines k).wires ⟨0, by simp [hcond.1]⟩)) l' d1)
        ⟨(wireToIdx _).isLt, hcond.2.1, le_rfl, le_rfl⟩ v hvl
      have hin2 := homogInInt_reach C (lo := l'.val + d1.val) (hi := l'.val + d.val)
        (boundW := N + C.size)
        (.node (wireToIdx ((C.program.lines k).wires ⟨1, by simp [hcond.1]⟩))
          ⟨l'.val + d1.val, by omega⟩ ⟨d.val - d1.val, by omega⟩)
        ⟨(wireToIdx _).isLt, by dsimp; omega, le_rfl, by dsimp; omega⟩ v hvr
      have h1 := homogVInterval_of_inInt hin1
      have h2 := homogVInterval_of_inInt hin2
      omega
    · have hnot : (C.program.lines k).op ≠ .mul ∨
          ¬ (0 < d1.val ∧ d1.val < d.val ∧ l'.val + d.val ≤ D) := by
        by_cases hm : (C.program.lines k).op = .mul
        · exact Or.inr (fun hd => hcond ⟨hm, hd⟩)
        · exact Or.inl hm
      rw [homogNode_mulPair_leaf C k l' d d1 hnot] at hu; cases hu
  | mulAcc k l' d st =>
    rcases st with ⟨_ | t, ht⟩
    · cases hu
    · simp only [homogPreGraph] at hu
      split_ifs at hu
  | node w l' d =>
    by_cases hd0 : d.val = 0
    · simp only [homogPreGraph, hd0, ↓reduceDIte] at hu; cases hu
    · by_cases hwn : w.val < N
      · simp only [homogPreGraph, hd0, hwn, ↓reduceDIte] at hu
        split_ifs at hu
      · cases hop : (C.program.lines ⟨w.val - N, by have := w.isLt; omega⟩).op with
        | const _ => rw [homogNode_node_gate_const C w l' d hd0 hwn hop] at hu; cases hu
        | add => rw [homogNode_node_gate_add C w l' d hd0 hwn hop] at hu; cases hu
        | mul =>
          by_cases hd1 : d.val = 1
          · rw [homogNode_node_gate_mul_one C w l' d hd0 hwn hd1 hop] at hu; cases hu
          · by_cases hl : l'.val + d.val ≤ D
            · rw [homogNode_node_gate_mul_ge2 C w l' d hd0 hwn hd1 hl hop] at hu; cases hu
            · rw [homogNode_node_gate_mul_out C w l' d hd0 hwn hd1 hl hop] at hu; cases hu

private theorem evalAt_homogNode_eq {K : Type*} [CommSemiring K] {N D : ℕ}
    (C : Circuit (arithSignature K) N 1) (x : Fin N → K) :
    ∀ (wn : ℕ) (hwn : wn < N + C.size) (l d : Fin (D + 1)), 0 < d.val → l.val + d.val ≤ D →
      (homogPreGraph C D).evalAt x (.node ⟨wn, hwn⟩ l d) =
        MvPolynomial.eval x (homogFilter d.val (wirePoly C.program (idxToWire ⟨wn, hwn⟩))) := by
  intro wn
  induction wn using Nat.strong_induction_on with
  | _ wn ih =>
    intro hwn l d hd_pos hld
    have hd0 : d.val ≠ 0 := by omega
    by_cases hwN : wn < N
    · have hnd : (homogPreGraph C D).node (.node ⟨wn, hwn⟩ l d) =
          if d.val = 1 then .leaf (.var ⟨wn, hwN⟩) else .leaf (.const 0) := by
        simp only [homogPreGraph, hd0, hwN, ↓reduceDIte]
      have hid : idxToWire (s := C.size) ⟨wn, hwn⟩ = .input ⟨wn, hwN⟩ := by
        simp [idxToWire, hwN]
      rw [hid, wirePoly, Program.trace_input, homogFilter_X]
      split_ifs with hd1
      · have hnd1 : (homogPreGraph C D).node (.node ⟨wn, hwn⟩ l d) = .leaf (.var ⟨wn, hwN⟩) := by
          simpa [hd1] using hnd
        rw [(homogPreGraph C D).evalAt_leaf _ _ hnd1, WeakestLabel.eval_var, eval_X]
      · have hnd0 : (homogPreGraph C D).node (.node ⟨wn, hwn⟩ l d) = .leaf (.const 0) := by
          simpa [hd1] using hnd
        rw [(homogPreGraph C D).evalAt_leaf _ _ hnd0, WeakestLabel.eval_const, map_zero]
    · set k : Fin C.size := ⟨wn - N, by omega⟩
      have hwk : N + k.val = wn := by simp [k]; omega
      have hid : idxToWire (s := C.size) ⟨wn, hwn⟩ = .gate k := by
        simp [idxToWire, hwN, k]
      rw [hid]
      cases hop : (C.program.lines k).op with
      | const c =>
        have hnd := homogNode_node_gate_const C ⟨wn, hwn⟩ l d hd0 hwN hop
        rw [(homogPreGraph C D).evalAt_leaf _ _ hnd, WeakestLabel.eval_const]
        simp only [wirePoly_gate_const C.program k hop, homogFilter_C, hd0, ↓reduceIte, map_zero]
      | add =>
        have hnd := homogNode_node_gate_add C ⟨wn, hwn⟩ l d hd0 hwN hop
        rw [(homogPreGraph C D).evalAt_add _ _ _ _ hnd]
        have hw0 : (wireToIdx ((C.program.lines k).wires ⟨0, by simp [hop]⟩)).val < wn := by
          rw [← hwk]
          exact wireToIdx_lt_add (p := C.program) k ⟨0, by simp [hop]⟩
        have hw1 : (wireToIdx ((C.program.lines k).wires ⟨1, by simp [hop]⟩)).val < wn := by
          rw [← hwk]
          exact wireToIdx_lt_add (p := C.program) k ⟨1, by simp [hop]⟩
        have ih0 := ih _ hw0 (wireToIdx _).isLt l d hd_pos hld
        have ih1 := ih _ hw1 (wireToIdx _).isLt l d hd_pos hld
        simp only [Fin.eta, idxToWire_wireToIdx] at ih0 ih1
        rw [ih0, ih1, wirePoly_gate_add C.program k hop, homogFilter_add, map_add]
      | mul =>
        let w0 := (C.program.lines k).wires ⟨0, by simp [hop]⟩
        let w1 := (C.program.lines k).wires ⟨1, by simp [hop]⟩
        let P0 := wirePoly C.program w0
        let P1 := wirePoly C.program w1
        have hw0_lt : (wireToIdx w0).val < wn := by
          rw [← hwk]
          exact wireToIdx_lt_add (p := C.program) k ⟨0, by simp [hop]⟩
        have hw1_lt : (wireToIdx w1).val < wn := by
          rw [← hwk]
          exact wireToIdx_lt_add (p := C.program) k ⟨1, by simp [hop]⟩
        have hnode0 : ∀ (l' d' : Fin (D + 1)), 0 < d'.val → l'.val + d'.val ≤ D →
            (homogPreGraph C D).evalAt x (.node (wireToIdx w0) l' d') =
              MvPolynomial.eval x (homogFilter d'.val P0) := fun l' d' hd' hld' => by
          have h := ih (wireToIdx w0).val hw0_lt (wireToIdx w0).isLt l' d' hd' hld'
          simpa [Fin.eta, idxToWire_wireToIdx, P0, w0] using h
        have hnode1 : ∀ (l' d' : Fin (D + 1)), 0 < d'.val → l'.val + d'.val ≤ D →
            (homogPreGraph C D).evalAt x (.node (wireToIdx w1) l' d') =
              MvPolynomial.eval x (homogFilter d'.val P1) := fun l' d' hd' hld' => by
          have h := ih (wireToIdx w1).val hw1_lt (wireToIdx w1).isLt l' d' hd' hld'
          simpa [Fin.eta, idxToWire_wireToIdx, P1, w1] using h
        have hCL : (homogPreGraph C D).evalAt x (.mulConstL k l d) = wireConstVal C.program w0 := by
          have hndL := homogNode_mulConstL_mul C k l d hop
          rw [(homogPreGraph C D).evalAt_leaf _ _ hndL, WeakestLabel.eval_const]
        have hCR : (homogPreGraph C D).evalAt x (.mulConstR k l d) = wireConstVal C.program w1 := by
          have hndR := homogNode_mulConstR_mul C k l d hop
          rw [(homogPreGraph C D).evalAt_leaf _ _ hndR, WeakestLabel.eval_const]
        have hCLM : (homogPreGraph C D).evalAt x (.mulConstLMul k l d) =
            MvPolynomial.eval x (homogFilter 0 P0 * homogFilter d.val P1) := by
          have hndLM := homogNode_mulConstLMul_mul C k l d hop
          rw [(homogPreGraph C D).evalAt_mul _ _ _ _ hndLM, hCL, hnode1 l d hd_pos hld,
            map_mul, homogFilter_zero_eq P0, eval_zero_wirePoly, eval_C]
        have hCRM : (homogPreGraph C D).evalAt x (.mulConstRMul k l d) =
            MvPolynomial.eval x (homogFilter d.val P0 * homogFilter 0 P1) := by
          have hndRM := homogNode_mulConstRMul_mul C k l d hop
          rw [(homogPreGraph C D).evalAt_mul _ _ _ _ hndRM, hCR, hnode0 l d hd_pos hld,
            map_mul, homogFilter_zero_eq P1, eval_zero_wirePoly, eval_C]
        have hPair : ∀ (d1 : Fin (D + 1)), 0 < d1.val → d1.val < d.val →
            (homogPreGraph C D).evalAt x (.mulPair k l d d1) =
              MvPolynomial.eval x (homogFilter d1.val P0 * homogFilter (d.val - d1.val) P1) := by
          intro d1 hd1_pos hd1_lt
          have hdcond : 0 < d1.val ∧ d1.val < d.val ∧ l.val + d.val ≤ D := ⟨hd1_pos, hd1_lt, hld⟩
          have hndP := homogNode_mulPair_mul C k l d d1 hop hdcond
          rw [(homogPreGraph C D).evalAt_mul _ _ _ _ hndP,
            hnode0 l d1 hd1_pos (by omega),
            hnode1 ⟨l.val + d1.val, by omega⟩ ⟨d.val - d1.val, by omega⟩ (by dsimp; omega)
              (by dsimp; omega),
            map_mul]
        rw [wirePoly_gate_mul C.program k hop, homogFilter_mul, map_sum]
        by_cases hd1 : d.val = 1
        · have hnd := homogNode_node_gate_mul_one C ⟨wn, hwn⟩ l d hd0 hwN hd1 hop
          rw [(homogPreGraph C D).evalAt_add _ _ _ _ hnd, hCLM, hCRM]
          have hrange2 : (∑ d₁ ∈ Finset.range (d.val + 1),
              MvPolynomial.eval x (homogFilter d₁ P0 * homogFilter (d.val - d₁) P1)) =
              MvPolynomial.eval x (homogFilter 0 P0 * homogFilter d.val P1) +
                MvPolynomial.eval x (homogFilter d.val P0 * homogFilter 0 P1) := by
            rw [hd1, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
          exact hrange2.symm
        · have hd_ge2 : 2 ≤ d.val := by omega
          have hAcc : ∀ (t : ℕ) (ht : t < D + 2), t < d.val →
              (homogPreGraph C D).evalAt x (.mulAcc k l d ⟨t, ht⟩) =
                MvPolynomial.eval x (homogFilter 0 P0 * homogFilter d.val P1) +
                  MvPolynomial.eval x (homogFilter d.val P0 * homogFilter 0 P1) +
                  ∑ j ∈ Finset.range t,
                    MvPolynomial.eval x
                      (homogFilter (j + 1) P0 * homogFilter (d.val - (j + 1)) P1) := by
            intro t
            induction t with
            | zero =>
              intro ht _
              have hnd0 : (homogPreGraph C D).node (.mulAcc k l d ⟨0, ht⟩) =
                  .add (.mulConstLMul k l d) (.mulConstRMul k l d) := rfl
              rw [(homogPreGraph C D).evalAt_add _ _ _ _ hnd0, hCLM, hCRM]
              simp
            | succ t iht =>
              intro ht htd
              have hndS : (homogPreGraph C D).node (.mulAcc k l d ⟨t + 1, ht⟩) =
                  .add (.mulAcc k l d ⟨t, Nat.lt_of_succ_lt ht⟩)
                    (.mulPair k l d ⟨t + 1, by have := d.isLt; omega⟩) := by
                simp only [homogPreGraph, htd, ↓reduceDIte]
              rw [(homogPreGraph C D).evalAt_add _ _ _ _ hndS,
                iht (Nat.lt_of_succ_lt ht) (Nat.lt_of_succ_lt htd),
                hPair ⟨t + 1, by have := d.isLt; omega⟩ (by dsimp; omega) (by dsimp; omega),
                Finset.sum_range_succ]
              rw [add_assoc]
          have hnd := homogNode_node_gate_mul_ge2 C ⟨wn, hwn⟩ l d hd0 hwN hd1 hld hop
          rw [(homogPreGraph C D).evalAt_add _ _ _ _ hnd,
            hAcc (d.val - 2) (by have := d.isLt; omega) (by omega),
            hPair ⟨d.val - 1, by have := d.isLt; omega⟩ (by dsimp; omega) (by dsimp; omega)]
          have hsum_eq : (∑ d₁ ∈ Finset.range (d.val + 1),
              MvPolynomial.eval x (homogFilter d₁ P0 * homogFilter (d.val - d₁) P1)) =
              MvPolynomial.eval x (homogFilter 0 P0 * homogFilter d.val P1) +
                MvPolynomial.eval x (homogFilter d.val P0 * homogFilter 0 P1) +
                ∑ j ∈ Finset.range (d.val - 2),
                  MvPolynomial.eval x
                    (homogFilter (j + 1) P0 * homogFilter (d.val - (j + 1)) P1) +
                MvPolynomial.eval x
                  (homogFilter (d.val - 1) P0 * homogFilter (d.val - (d.val - 1)) P1) := by
            have hdn : d.val = (d.val - 2) + 1 + 1 := by omega
            rw [Finset.sum_range_succ]
            nth_rw 1 [hdn]
            rw [Finset.sum_range_succ', Finset.sum_range_succ]
            simp only [Nat.sub_zero, Nat.sub_self, show (d.val - 2) + 1 = d.val - 1 by omega]
            ring
          exact hsum_eq.symm

theorem eval_homogPreGraph_eq_truncPoly {K : Type*} [CommSemiring K] {N : ℕ}
    (C : Circuit (arithSignature K) N 1) (D : ℕ) (x : Fin N → K) :
    (homogPreGraph C D).evalAt x (homogPreGraph C D).root =
      MvPolynomial.eval x (truncPoly D (C.polynomial 0)) := by
  change (homogPreGraph C D).evalAt x (.rootAdd ⟨D, Nat.lt_succ_self D⟩) = _
  have hroot : ∀ t : ℕ, ∀ ht : t < D + 1,
      (homogPreGraph C D).evalAt x (.rootAdd ⟨t, ht⟩) =
        ∑ d ∈ Finset.range (t + 1), MvPolynomial.eval x (homogFilter d (C.polynomial 0)) := by
    intro t
    induction t with
    | zero =>
      intro ht
      have hnd0 : (homogPreGraph C D).node (.rootAdd ⟨0, ht⟩) =
          .leaf (.const (wireConstVal C.program (C.outputs 0))) := rfl
      rw [(homogPreGraph C D).evalAt_leaf _ _ hnd0, WeakestLabel.eval_const,
        Finset.sum_range_one]
      have hpoly : C.polynomial 0 = wirePoly C.program (C.outputs 0) := rfl
      rw [hpoly, homogFilter_zero_eq, eval_zero_wirePoly, eval_C]
    | succ t iht =>
      intro ht
      have hndS : (homogPreGraph C D).node (.rootAdd ⟨t + 1, ht⟩) =
          .add (.rootAdd ⟨t, Nat.lt_of_succ_lt ht⟩)
            (.node (wireToIdx (C.outputs 0)) ⟨0, Nat.zero_lt_succ D⟩ ⟨t + 1, ht⟩) := rfl
      rw [(homogPreGraph C D).evalAt_add _ _ _ _ hndS,
        iht (Nat.lt_of_succ_lt ht),
        evalAt_homogNode_eq C x (wireToIdx (C.outputs 0)).val (wireToIdx (C.outputs 0)).isLt
          ⟨0, Nat.zero_lt_succ D⟩ ⟨t + 1, ht⟩ (by simp) (by simp; omega)]
      have hsum_succ :
          (∑ d ∈ Finset.range (t + 1 + 1), MvPolynomial.eval x (homogFilter d (C.polynomial 0))) =
            (∑ d ∈ Finset.range (t + 1), MvPolynomial.eval x (homogFilter d (C.polynomial 0))) +
              MvPolynomial.eval x (homogFilter (t + 1) (C.polynomial 0)) :=
        Finset.sum_range_succ _ _
      rw [hsum_succ]
      simp only [Fin.eta, idxToWire_wireToIdx]
      rfl
  rw [hroot D (Nat.lt_succ_self D), truncPoly_eq_sum_homogFilter D (C.polynomial 0), map_sum]

end Papers.lipics_icalp_2026_132
