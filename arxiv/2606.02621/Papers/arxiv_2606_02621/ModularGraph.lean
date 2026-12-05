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

public import Papers.arxiv_2606_02621.BinaryEncoding
public import PaperLib.Combinatorics.Digraph.WalkCounting

/-!
# The Modular Collatz Graph, Modular Paths, and the Bijection $\Psi_m$

This module formalizes the modulo-$6$ dynamical encoding of the accelerated integer Collatz map
$T : \mathbb{Z} \to \mathbb{Z}$ via the $6$-vertex directed modular Collatz graph $G$ on
$\mathbb{Z}/6\mathbb{Z}$, the transition map $\tau$, modular paths $\mathcal{P}_m(G)$, the
canonical bijection $\Psi_m : \{1, \dots, 6 \cdot 2^m\} \simeq \mathcal{P}_m(G)$, periodicity at
scale $6 \cdot 2^m$, and antisymmetry at scale $\mathrm{lcm}(6, 2^m) = 3 \cdot 2^m$.

Every declaration in this module is proved under standard Lean axioms (zero `sorry`, zero
custom axioms).

## Main declarations

- `modularGraph`, `modularGraph_def`, `instDecidableRelModularGraphAdj`, `modularGraph_adj_iff`,
  `modSixParity`, `modSixParity_intCast`, `modSixParity_natCast`, `nextVertex`, `nextVertex_def`,
  `modularGraph_adj_nextVertex`, `modSixParity_nextVertex`, `nextVertex_zero_ne_one`,
  `nextVertex_add_one`, `eq_nextVertex_of_adj`, `nextVertex_modSixParity`,
  `modularGraph_adj_collatzInt`, `exists_collatzInt_of_modularGraph_adj`,
  `modularGraph_adj_iff_exists_collatzInt`, `existsUnique_modularGraph_adj_parity`,
  `outDegree_modularGraph`, `arcCount_modularGraph`:
  the twelve-arc modular Collatz digraph $G$ on $\mathbb{Z}/6\mathbb{Z}$, parity projection,
  unique parity-typed successors, and degree/arc counts.
- `effectiveVertexSet`, `mem_effectiveVertexSet_iff`, `effectiveGraph`, `effectiveGraph_def`,
  `effectiveGraph_adj`:
  the absorbing $4$-vertex component $\{1, 2, 4, 5\}$ and induced subdigraph $G'$.
- `ModularEdge`, `tau`, `tau_def`, `tau_fst`, `tau_snd`, `modularLevel`, `modularLevel_def`,
  `modularLevel_one`, `modularLevel_add_one`, `modularGraph_adj_modularLevel`,
  `modSixParity_modularLevel`, `modSixParity_modularLevel_of_pos`, `modularEncoding`,
  `modularEncoding_def`, `modularEncoding_apply`, `modularEncoding_apply_eq_modularLevel`,
  `modSixParity_modularEncoding`:
  the transition map $\tau(n) = (n \bmod 6, T(n) \bmod 6)$, $1$-indexed modular levels $h_i(n)$,
  and modular encodings $H^m(n)$.
- `ModularPath`, `ModularPath.start`, `ModularPath.finish`, `ModularPath.walk`, `ModularPath.ext`,
  `ModularEdgeChain`, `modularPathEquivVertexChain`, `modularPathEquivEdgeChain`,
  `inducedModularPath`, `inducedModularPath_def`, `inducedModularPath_vertexChain`,
  `inducedModularPath_edgeChain`, `inducedModularPath_eq_iff_modularEncoding_eq`:
  directed length-$m$ modular walks, consecutive edge chains, vertex-chain equivalences, and
  induced paths $\mathcal{G}_m(n)$.
- `psiFun`, `psiEquiv`, `psiEquiv_apply`, `card_modularPath`, `psiEdgeEquiv`,
  `card_modularEdgeChain`, `inducedModularPath_eq_iff_modEq`, `bijOn_inducedModularPath_Icc`:
  the bijection $\Psi_m : \{1, \dots, 6 \cdot 2^m\} \simeq \mathcal{P}_m(G)$, path count
  $6 \cdot 2^m$, and congruence characterization of $\mathcal{G}_m$.
- `inducedModularPath_add_six_mul_two_pow`, `modularEncoding_add_six_mul_two_pow`,
  `modularLevel_add_six_mul_two_pow`, `lcm_six_two_pow`,
  `modularLevel_add_three_mul_two_pow_le`, `modularLevel_add_three_mul_two_pow_succ`:
  periodicity at period $6 \cdot 2^m$ and modular antisymmetry under $+3 \cdot 2^m$.

## Source correspondence

- `sec2_new.tex`:
  - `\label{prop:transiciones-mod6}`: `modularGraph_adj_collatzInt`,
    `exists_collatzInt_of_modularGraph_adj`, `modularGraph_adj_iff_exists_collatzInt`,
    `existsUnique_modularGraph_adj_parity`, `outDegree_modularGraph`, `arcCount_modularGraph`.
  - `\label{def:grafo-modular}`: `modularGraph`, `effectiveVertexSet`, `effectiveGraph`.
  - `\label{def:tau}`: `ModularEdge`, `tau`.
  - `\label{def:codificacion-mod-6}`: `modularLevel`, `modularEncoding`,
    `modSixParity_modularLevel`, `modSixParity_modularEncoding`.
  - `\label{def:camino-modular}`: `ModularPath`, `ModularEdgeChain`,
    `modularPathEquivVertexChain`, `modularPathEquivEdgeChain`, `inducedModularPath`.
  - `\label{thm:biyeccion-modular}`: `psiFun`, `psiEquiv`, `card_modularPath`, `psiEdgeEquiv`,
    `card_modularEdgeChain`, `inducedModularPath_eq_iff_modEq`, `bijOn_inducedModularPath_Icc`.
  - `\label{lem:periodicidad-modular}`: `inducedModularPath_add_six_mul_two_pow`,
    `modularEncoding_add_six_mul_two_pow`, `modularLevel_add_six_mul_two_pow`.
  - Modular antisymmetry remark: `lcm_six_two_pow`, `modularLevel_add_three_mul_two_pow_le`,
    `modularLevel_add_three_mul_two_pow_succ`, `nextVertex_add_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_02621

/-! ### 1. The Modular Collatz Graph and Transitions Modulo 6 -/

/-- The modular Collatz directed graph $G$ on $\mathbb{Z}/6\mathbb{Z}$ with the twelve
transitions of the accelerated Collatz map modulo $6$. -/
def modularGraph : Digraph (ZMod 6) where
  Adj u v :=
    (u = 0 ∧ v = 0) ∨ (u = 0 ∧ v = 3) ∨
    (u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 5) ∨
    (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 4) ∨
    (u = 3 ∧ v = 2) ∨ (u = 3 ∧ v = 5) ∨
    (u = 4 ∧ v = 2) ∨ (u = 4 ∧ v = 5) ∨
    (u = 5 ∧ v = 2) ∨ (u = 5 ∧ v = 5)

/-- Definitional equality for `modularGraph`. -/
lemma modularGraph_def :
    modularGraph =
      ⟨fun u v ↦
        (u = 0 ∧ v = 0) ∨ (u = 0 ∧ v = 3) ∨
        (u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 5) ∨
        (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 4) ∨
        (u = 3 ∧ v = 2) ∨ (u = 3 ∧ v = 5) ∨
        (u = 4 ∧ v = 2) ∨ (u = 4 ∧ v = 5) ∨
        (u = 5 ∧ v = 2) ∨ (u = 5 ∧ v = 5)⟩ :=
  rfl

/-- Decidability of adjacency in `modularGraph`. -/
instance instDecidableRelModularGraphAdj : DecidableRel modularGraph.Adj :=
  fun u v ↦
    inferInstanceAs (Decidable (
      (u = 0 ∧ v = 0) ∨ (u = 0 ∧ v = 3) ∨
      (u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 5) ∨
      (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 4) ∨
      (u = 3 ∧ v = 2) ∨ (u = 3 ∧ v = 5) ∨
      (u = 4 ∧ v = 2) ∨ (u = 4 ∧ v = 5) ∨
      (u = 5 ∧ v = 2) ∨ (u = 5 ∧ v = 5)))

/-- Adjacency characterization for `modularGraph`. -/
@[simp, grind =]
theorem modularGraph_adj_iff (u v : ZMod 6) :
    modularGraph.Adj u v ↔
      (u = 0 ∧ v = 0) ∨ (u = 0 ∧ v = 3) ∨
      (u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 5) ∨
      (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 4) ∨
      (u = 3 ∧ v = 2) ∨ (u = 3 ∧ v = 5) ∨
      (u = 4 ∧ v = 2) ∨ (u = 4 ∧ v = 5) ∨
      (u = 5 ∧ v = 2) ∨ (u = 5 ∧ v = 5) :=
  Iff.rfl

/-- Canonical parity ring homomorphism `ZMod 6 →+* ZMod 2`. -/
def modSixParity : ZMod 6 →+* ZMod 2 :=
  ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2)

/-- `modSixParity` commutes with integer casts. -/
theorem modSixParity_intCast (n : ℤ) : modSixParity (n : ZMod 6) = (n : ZMod 2) :=
  map_intCast modSixParity n

/-- `modSixParity` commutes with natural-number casts. -/
theorem modSixParity_natCast (n : ℕ) : modSixParity (n : ZMod 6) = (n : ZMod 2) :=
  map_natCast modSixParity n

private lemma zmod_two_eq_zero_or_one (b : ZMod 2) : b = 0 ∨ b = 1 := by
  fin_cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod_six_cases (a : ZMod 6) :
    a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

/-- Unique successor of `a : ZMod 6` in `modularGraph` whose parity equals `ε : ZMod 2`. -/
def nextVertex (a : ZMod 6) (ε : ZMod 2) : ZMod 6 :=
  (if a = 0 then 0 else if a = 2 then 4 else 2) + if ε = 0 then 0 else 3

/-- Definitional equality for `nextVertex`. -/
lemma nextVertex_def (a : ZMod 6) (ε : ZMod 2) :
    nextVertex a ε =
      (if a = 0 then 0 else if a = 2 then 4 else 2) + if ε = 0 then 0 else 3 :=
  rfl

/-- Every vertex `a` is adjacent in `modularGraph` to `nextVertex a ε`. -/
@[grind .]
theorem modularGraph_adj_nextVertex (a : ZMod 6) (ε : ZMod 2) :
    modularGraph.Adj a (nextVertex a ε) := by
  rcases zmod_six_cases a with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one ε with rfl | rfl <;>
    rw [nextVertex_def] <;>
    decide

/-- The parity of `nextVertex a ε` is `ε`. -/
@[simp, grind =]
theorem modSixParity_nextVertex (a : ZMod 6) (ε : ZMod 2) :
    modSixParity (nextVertex a ε) = ε := by
  rw [nextVertex_def, map_add]
  have h1 : modSixParity (if a = 0 then 0 else if a = 2 then 4 else 2) = 0 := by
    split_ifs
    · exact map_zero modSixParity
    · rw [show (4 : ZMod 6) = ((4 : ℕ) : ZMod 6) by rfl, modSixParity_natCast]
      decide
    · rw [show (2 : ZMod 6) = ((2 : ℕ) : ZMod 6) by rfl, modSixParity_natCast]
      decide
  have h2 : modSixParity (if ε = 0 then 0 else 3) = ε := by
    rcases zmod_two_eq_zero_or_one ε with rfl | rfl
    · simp only [↓reduceIte, map_zero]
    · simp only [one_ne_zero, ↓reduceIte]
      rw [show (3 : ZMod 6) = ((3 : ℕ) : ZMod 6) by rfl, modSixParity_natCast]
      decide
  rw [h1, h2, zero_add]

/-- The two successors `nextVertex a 0` and `nextVertex a 1` are distinct. -/
theorem nextVertex_zero_ne_one (a : ZMod 6) : nextVertex a 0 ≠ nextVertex a 1 := by
  rcases zmod_six_cases a with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rw [nextVertex_def, nextVertex_def] <;>
    decide

/-- Complementing the target parity shifts `nextVertex a ε` by `3` modulo `6`. -/
theorem nextVertex_add_one (a : ZMod 6) (ε : ZMod 2) :
    nextVertex a (ε + 1) = nextVertex a ε + 3 := by
  rcases zmod_six_cases a with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one ε with rfl | rfl <;>
    rw [nextVertex_def, nextVertex_def] <;>
    decide

/-- Any successor `b` of `a` in `modularGraph` is uniquely determined by `a` and `modSixParity b`.
-/
theorem eq_nextVertex_of_adj {a b : ZMod 6} (hab : modularGraph.Adj a b) :
    b = nextVertex a (modSixParity b) := by
  rcases (modularGraph_adj_iff a b).mp hab with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [map_zero, nextVertex_def]; decide
  · rw [show (3 : ZMod 6) = ((3 : ℕ) : ZMod 6) by rfl, modSixParity_natCast,
      show ((3 : ℕ) : ZMod 2) = 1 by decide, nextVertex_def]; decide
  · rw [show (2 : ZMod 6) = ((2 : ℕ) : ZMod 6) by rfl, modSixParity_natCast,
      show ((2 : ℕ) : ZMod 2) = 0 by decide, nextVertex_def]; decide
  · rw [show (5 : ZMod 6) = ((5 : ℕ) : ZMod 6) by rfl, modSixParity_natCast,
      show ((5 : ℕ) : ZMod 2) = 1 by decide, nextVertex_def]; decide
  · rw [map_one, nextVertex_def]; decide
  · rw [show (4 : ZMod 6) = ((4 : ℕ) : ZMod 6) by rfl, modSixParity_natCast,
      show ((4 : ℕ) : ZMod 2) = 0 by decide, nextVertex_def]; decide
  · rw [show (2 : ZMod 6) = ((2 : ℕ) : ZMod 6) by rfl, modSixParity_natCast,
      show ((2 : ℕ) : ZMod 2) = 0 by decide, nextVertex_def]; decide
  · rw [show (5 : ZMod 6) = ((5 : ℕ) : ZMod 6) by rfl, modSixParity_natCast,
      show ((5 : ℕ) : ZMod 2) = 1 by decide, nextVertex_def]; decide
  · rw [show (2 : ZMod 6) = ((2 : ℕ) : ZMod 6) by rfl, modSixParity_natCast,
      show ((2 : ℕ) : ZMod 2) = 0 by decide, nextVertex_def]; decide
  · rw [show (5 : ZMod 6) = ((5 : ℕ) : ZMod 6) by rfl, modSixParity_natCast,
      show ((5 : ℕ) : ZMod 2) = 1 by decide, nextVertex_def]; decide
  · rw [show (2 : ZMod 6) = ((2 : ℕ) : ZMod 6) by rfl, modSixParity_natCast,
      show ((2 : ℕ) : ZMod 2) = 0 by decide, nextVertex_def]; decide
  · rw [show (5 : ZMod 6) = ((5 : ℕ) : ZMod 6) by rfl, modSixParity_natCast,
      show ((5 : ℕ) : ZMod 2) = 1 by decide, nextVertex_def]; decide

/-- Recovering a successor `b` of `a` from `nextVertex a (modSixParity b)`. -/
theorem nextVertex_modSixParity {a b : ZMod 6} (hab : modularGraph.Adj a b) :
    nextVertex a (modSixParity b) = b :=
  (eq_nextVertex_of_adj hab).symm

private lemma intCast_zmod_six_add_mul (x y : ℤ) :
    ((6 * x + y : ℤ) : ZMod 6) = (y : ZMod 6) := by
  push_cast
  rw [show (6 : ZMod 6) = 0 from by decide, zero_mul, zero_add]

/-- Every integer Collatz step induces an arc in `modularGraph` modulo `6`. -/
theorem modularGraph_adj_collatzInt (n : ℤ) :
    modularGraph.Adj (n : ZMod 6) (collatzInt n : ZMod 6) := by
  obtain ⟨q, hq⟩ : ∃ q : ℤ, q = n / 6 := ⟨_, rfl⟩
  obtain ⟨a, ha_eq⟩ : ∃ a : ℤ, a = n % 6 := ⟨_, rfl⟩
  have hn : n = 6 * q + a := by omega
  have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by omega
  rcases Int.even_or_odd q with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hq2 : q = 2 * m := by omega
    rw [hn, hq2]
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show 6 * (2 * m) + 0 = 2 * (6 * m) by ring, collatzInt_two_mul,
        show (2 * (6 * m) : ℤ) = 6 * (2 * m) + 0 by ring,
        show (6 * m : ℤ) = 6 * m + 0 by ring,
        intCast_zmod_six_add_mul, intCast_zmod_six_add_mul]
      simp [modularGraph_adj_iff]
    · rw [show 6 * (2 * m) + 1 = 2 * (6 * m) + 1 by ring, collatzInt_two_mul_add_one,
        show 2 * (6 * m) + 1 = 6 * (2 * m) + 1 by ring,
        show 3 * (6 * m) + 2 = 6 * (3 * m) + 2 by ring,
        intCast_zmod_six_add_mul, intCast_zmod_six_add_mul]
      simp [modularGraph_adj_iff]
    · rw [show 6 * (2 * m) + 2 = 2 * (6 * m + 1) by ring, collatzInt_two_mul,
        show 2 * (6 * m + 1) = 6 * (2 * m) + 2 by ring,
        intCast_zmod_six_add_mul, intCast_zmod_six_add_mul]
      simp [modularGraph_adj_iff]
    · rw [show 6 * (2 * m) + 3 = 2 * (6 * m + 1) + 1 by ring, collatzInt_two_mul_add_one,
        show 2 * (6 * m + 1) + 1 = 6 * (2 * m) + 3 by ring,
        show 3 * (6 * m + 1) + 2 = 6 * (3 * m) + 5 by ring,
        intCast_zmod_six_add_mul, intCast_zmod_six_add_mul]
      simp [modularGraph_adj_iff]
    · rw [show 6 * (2 * m) + 4 = 2 * (6 * m + 2) by ring, collatzInt_two_mul,
        show 2 * (6 * m + 2) = 6 * (2 * m) + 4 by ring,
        intCast_zmod_six_add_mul, intCast_zmod_six_add_mul]
      simp [modularGraph_adj_iff]
    · rw [show 6 * (2 * m) + 5 = 2 * (6 * m + 2) + 1 by ring, collatzInt_two_mul_add_one,
        show 2 * (6 * m + 2) + 1 = 6 * (2 * m) + 5 by ring,
        show 3 * (6 * m + 2) + 2 = 6 * (3 * m + 1) + 2 by ring,
        intCast_zmod_six_add_mul, intCast_zmod_six_add_mul]
      simp [modularGraph_adj_iff]
  · have hq2 : q = 2 * m + 1 := by omega
    rw [hn, hq2]
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show 6 * (2 * m + 1) + 0 = 2 * (6 * m + 3) by ring, collatzInt_two_mul,
        show 2 * (6 * m + 3) = 6 * (2 * m + 1) + 0 by ring,
        intCast_zmod_six_add_mul, intCast_zmod_six_add_mul]
      simp [modularGraph_adj_iff]
    · rw [show 6 * (2 * m + 1) + 1 = 2 * (6 * m + 3) + 1 by ring, collatzInt_two_mul_add_one,
        show 2 * (6 * m + 3) + 1 = 6 * (2 * m + 1) + 1 by ring,
        show 3 * (6 * m + 3) + 2 = 6 * (3 * m + 1) + 5 by ring,
        intCast_zmod_six_add_mul, intCast_zmod_six_add_mul]
      simp [modularGraph_adj_iff]
    · rw [show 6 * (2 * m + 1) + 2 = 2 * (6 * m + 4) by ring, collatzInt_two_mul,
        show 2 * (6 * m + 4) = 6 * (2 * m + 1) + 2 by ring,
        intCast_zmod_six_add_mul, intCast_zmod_six_add_mul]
      simp [modularGraph_adj_iff]
    · rw [show 6 * (2 * m + 1) + 3 = 2 * (6 * m + 4) + 1 by ring, collatzInt_two_mul_add_one,
        show 2 * (6 * m + 4) + 1 = 6 * (2 * m + 1) + 3 by ring,
        show 3 * (6 * m + 4) + 2 = 6 * (3 * m + 2) + 2 by ring,
        intCast_zmod_six_add_mul, intCast_zmod_six_add_mul]
      simp [modularGraph_adj_iff]
    · rw [show 6 * (2 * m + 1) + 4 = 2 * (6 * m + 5) by ring, collatzInt_two_mul,
        show 2 * (6 * m + 5) = 6 * (2 * m + 1) + 4 by ring,
        intCast_zmod_six_add_mul, intCast_zmod_six_add_mul]
      simp [modularGraph_adj_iff]
    · rw [show 6 * (2 * m + 1) + 5 = 2 * (6 * m + 5) + 1 by ring, collatzInt_two_mul_add_one,
        show 2 * (6 * m + 5) + 1 = 6 * (2 * m + 1) + 5 by ring,
        show 3 * (6 * m + 5) + 2 = 6 * (3 * m + 2) + 5 by ring,
        intCast_zmod_six_add_mul, intCast_zmod_six_add_mul]
      simp [modularGraph_adj_iff]

/-- Every arc of `modularGraph` is realized by an integer step of `collatzInt`. -/
theorem exists_collatzInt_of_modularGraph_adj {a b : ZMod 6} (hab : modularGraph.Adj a b) :
    ∃ n : ℤ, (n : ZMod 6) = a ∧ (collatzInt n : ZMod 6) = b := by
  rcases (modularGraph_adj_iff a b).mp hab with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨0, rfl, by rw [show (0 : ℤ) = 2 * 0 by norm_num, collatzInt_two_mul]; simp⟩
  · exact ⟨6, by decide, by rw [show (6 : ℤ) = 2 * 3 by norm_num, collatzInt_two_mul]; decide⟩
  · exact ⟨1, by simp, by
      rw [show (1 : ℤ) = 2 * 0 + 1 by norm_num, collatzInt_two_mul_add_one]; norm_num⟩
  · exact ⟨7, by decide, by
      rw [show (7 : ℤ) = 2 * 3 + 1 by norm_num, collatzInt_two_mul_add_one]; decide⟩
  · exact ⟨2, by decide, by rw [show (2 : ℤ) = 2 * 1 by norm_num, collatzInt_two_mul]; simp⟩
  · exact ⟨8, by decide, by rw [show (8 : ℤ) = 2 * 4 by norm_num, collatzInt_two_mul]; decide⟩
  · exact ⟨9, by decide, by
      rw [show (9 : ℤ) = 2 * 4 + 1 by norm_num, collatzInt_two_mul_add_one]; decide⟩
  · exact ⟨3, by decide, by
      rw [show (3 : ℤ) = 2 * 1 + 1 by norm_num, collatzInt_two_mul_add_one]; decide⟩
  · exact ⟨4, by decide, by rw [show (4 : ℤ) = 2 * 2 by norm_num, collatzInt_two_mul]; decide⟩
  · exact ⟨10, by decide, by rw [show (10 : ℤ) = 2 * 5 by norm_num, collatzInt_two_mul]; decide⟩
  · exact ⟨5, by decide, by
      rw [show (5 : ℤ) = 2 * 2 + 1 by norm_num, collatzInt_two_mul_add_one]; decide⟩
  · exact ⟨11, by decide, by
      rw [show (11 : ℤ) = 2 * 5 + 1 by norm_num, collatzInt_two_mul_add_one]; decide⟩

/-- An ordered pair `(a, b)` is an arc of `modularGraph` iff it is realized by `collatzInt`. -/
theorem modularGraph_adj_iff_exists_collatzInt (a b : ZMod 6) :
    modularGraph.Adj a b ↔ ∃ n : ℤ, (n : ZMod 6) = a ∧ (collatzInt n : ZMod 6) = b := by
  constructor
  · exact exists_collatzInt_of_modularGraph_adj
  · rintro ⟨n, rfl, rfl⟩
    exact modularGraph_adj_collatzInt n

/-- Each vertex `a : ZMod 6` has a unique outgoing arc in `modularGraph` of each parity `ε`. -/
theorem existsUnique_modularGraph_adj_parity (a : ZMod 6) (ε : ZMod 2) :
    ∃! b : ZMod 6, modularGraph.Adj a b ∧ modSixParity b = ε := by
  refine ⟨nextVertex a ε, ⟨modularGraph_adj_nextVertex a ε, modSixParity_nextVertex a ε⟩, ?_⟩
  rintro b ⟨hab, rfl⟩
  exact eq_nextVertex_of_adj hab

/-- Every vertex of `modularGraph` has outdegree `2`. -/
theorem outDegree_modularGraph (a : ZMod 6) : modularGraph.outDegree a = 2 := by
  rw [Digraph.outDegree_eq_card_filter]
  have hfilt :
      (Finset.univ.filter fun b : ZMod 6 ↦ modularGraph.Adj a b) =
        {nextVertex a 0, nextVertex a 1} := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hab
      rcases zmod_two_eq_zero_or_one (modSixParity b) with h0 | h1
      · left; rw [← h0]; exact eq_nextVertex_of_adj hab
      · right; rw [← h1]; exact eq_nextVertex_of_adj hab
    · rintro (rfl | rfl)
      · exact modularGraph_adj_nextVertex a 0
      · exact modularGraph_adj_nextVertex a 1
  rw [hfilt, Finset.card_pair (nextVertex_zero_ne_one a)]

/-- The modular Collatz graph has exactly `12` directed arcs. -/
theorem arcCount_modularGraph : modularGraph.arcCount = 12 := by
  rw [← Digraph.sum_outDegree_eq_arcCount]
  simp [outDegree_modularGraph]

/-- The effective (absorbing) vertex subset `{1, 2, 4, 5}` of `ZMod 6`. -/
def effectiveVertexSet : Set (ZMod 6) :=
  {x | x = 1 ∨ x = 2 ∨ x = 4 ∨ x = 5}

/-- Membership characterization for `effectiveVertexSet`. -/
theorem mem_effectiveVertexSet_iff (x : ZMod 6) :
    x ∈ effectiveVertexSet ↔ x = 1 ∨ x = 2 ∨ x = 4 ∨ x = 5 :=
  Iff.rfl

/-- Decidable membership predicate for `effectiveVertexSet`. -/
instance instDecidablePredMemEffectiveVertexSet :
    DecidablePred (· ∈ effectiveVertexSet) :=
  fun x ↦ inferInstanceAs (Decidable (x = 1 ∨ x = 2 ∨ x = 4 ∨ x = 5))

/-- The effective subgraph `G' = G[{1, 2, 4, 5}]` induced on `effectiveVertexSet`. -/
def effectiveGraph : Digraph effectiveVertexSet :=
  modularGraph.induce effectiveVertexSet

/-- Definitional equality for `effectiveGraph`. -/
lemma effectiveGraph_def : effectiveGraph = modularGraph.induce effectiveVertexSet :=
  rfl

/-- Adjacency in `effectiveGraph` agrees with adjacency in `modularGraph`. -/
@[simp]
theorem effectiveGraph_adj (u v : effectiveVertexSet) :
    effectiveGraph.Adj u v ↔ modularGraph.Adj u.1 v.1 :=
  Digraph.induce_adj

/-- Decidability of adjacency in `effectiveGraph`. -/
instance instDecidableRelEffectiveGraphAdj : DecidableRel effectiveGraph.Adj :=
  fun u v ↦ decidable_of_iff (modularGraph.Adj u.1 v.1) (effectiveGraph_adj u v).symm

/-! ### 2. Transition Map, Modular Levels, Encoding, and Modular Paths -/

/-- A directed arc of `modularGraph`. -/
abbrev ModularEdge : Type :=
  {e : ZMod 6 × ZMod 6 // modularGraph.Adj e.1 e.2}

/-- The modular transition `τ(n) = (n mod 6, T(n) mod 6)` performed by an integer `n`. -/
def tau (n : ℤ) : ModularEdge :=
  ⟨((n : ZMod 6), (collatzInt n : ZMod 6)), modularGraph_adj_collatzInt n⟩

/-- Definitional equality for `tau`. -/
lemma tau_def (n : ℤ) :
    tau n = ⟨((n : ZMod 6), (collatzInt n : ZMod 6)), modularGraph_adj_collatzInt n⟩ :=
  rfl

/-- Initial vertex of `tau n`. -/
@[simp]
theorem tau_fst (n : ℤ) : (tau n).1.1 = (n : ZMod 6) :=
  rfl

/-- Terminal vertex of `tau n`. -/
@[simp]
theorem tau_snd (n : ℤ) : (tau n).1.2 = (collatzInt n : ZMod 6) :=
  rfl

/-- The `1`-indexed modular level `h_i(n) = (T^(i - 1)(n) : ZMod 6)`. -/
def modularLevel (n : ℤ) (i : ℕ) : ZMod 6 :=
  (collatzInt^[i - 1] n : ZMod 6)

/-- Definitional equality for `modularLevel`. -/
lemma modularLevel_def (n : ℤ) (i : ℕ) :
    modularLevel n i = (collatzInt^[i - 1] n : ZMod 6) :=
  rfl

/-- Evaluation of `modularLevel` at `i = 1`. -/
theorem modularLevel_one (n : ℤ) : modularLevel n 1 = (n : ZMod 6) :=
  rfl

/-- Evaluation of `modularLevel` at `i + 1`. -/
theorem modularLevel_add_one (n : ℤ) (i : ℕ) :
    modularLevel n (i + 1) = (collatzInt^[i] n : ZMod 6) :=
  rfl

/-- Successive modular levels (`1 ≤ i`) form an arc in `modularGraph`. -/
theorem modularGraph_adj_modularLevel {n : ℤ} {i : ℕ} (hi : 1 ≤ i) :
    modularGraph.Adj (modularLevel n i) (modularLevel n (i + 1)) := by
  rw [modularLevel_def, modularLevel_add_one]
  have heq : collatzInt^[i] n = collatzInt (collatzInt^[i - 1] n) := by
    have hsucc : i = (i - 1) + 1 := by omega
    conv_lhs => rw [hsucc, Function.iterate_succ_apply']
  rw [heq]
  exact modularGraph_adj_collatzInt _

/-- Parity projection recovers the `i`-th binary Collatz bit from `modularLevel n (i + 1)`. -/
theorem modSixParity_modularLevel (n : ℤ) (i : ℕ) :
    modSixParity (modularLevel n (i + 1)) = collatzParityBit n i := by
  rw [modularLevel_add_one, modSixParity_intCast, collatzParityBit_def]

/-- Parity projection recovers the `(i - 1)`-th binary Collatz bit from `modularLevel n i` for
`1 ≤ i`. -/
theorem modSixParity_modularLevel_of_pos {n : ℤ} {i : ℕ} (hi : 1 ≤ i) :
    modSixParity (modularLevel n i) = collatzParityBit n (i - 1) := by
  conv_lhs => rw [← Nat.sub_add_cancel hi]
  exact modSixParity_modularLevel n (i - 1)

/-- The `m`-tuple modular encoding `H^m(n) = (h_1, ..., h_m)` recording `T^j(n) mod 6`. -/
def modularEncoding (m : ℕ) (n : ℤ) : Fin m → ZMod 6 :=
  fun j ↦ (collatzInt^[j.1] n : ZMod 6)

/-- Definitional equality for `modularEncoding`. -/
lemma modularEncoding_def (m : ℕ) (n : ℤ) :
    modularEncoding m n = fun j ↦ (collatzInt^[j.1] n : ZMod 6) :=
  rfl

/-- Coordinate evaluation of `modularEncoding`. -/
@[simp, grind =]
theorem modularEncoding_apply (m : ℕ) (n : ℤ) (j : Fin m) :
    modularEncoding m n j = (collatzInt^[j.1] n : ZMod 6) :=
  rfl

/-- Expressing coordinates of `modularEncoding` via `1`-indexed `modularLevel`. -/
theorem modularEncoding_apply_eq_modularLevel (m : ℕ) (n : ℤ) (j : Fin m) :
    modularEncoding m n j = modularLevel n (j.1 + 1) :=
  rfl

/-- Parity projection of `modularEncoding m n` recovers `binaryEncoding m n`. -/
theorem modSixParity_modularEncoding (m : ℕ) (n : ℤ) (j : Fin m) :
    modSixParity (modularEncoding m n j) = binaryEncoding m n j := by
  rw [modularEncoding_apply, modSixParity_intCast, binaryEncoding_apply, collatzParityBit_def]

/-- Directed walks of exact length `m` in `modularGraph`, forming $\mathcal{P}_m(G)$. -/
def ModularPath (m : ℕ) : Type :=
  Σ u v : ZMod 6, {p : TauCeti.ArrowWalk modularGraph.AdjHom u v // p.length = m}

namespace ModularPath

/-- Initial vertex of a modular path. -/
def start {m : ℕ} (γ : ModularPath m) : ZMod 6 :=
  γ.1

/-- Terminal vertex of a modular path. -/
def finish {m : ℕ} (γ : ModularPath m) : ZMod 6 :=
  γ.2.1

/-- Underlying `TauCeti.ArrowWalk` of a modular path. -/
def walk {m : ℕ} (γ : ModularPath m) :
    TauCeti.ArrowWalk modularGraph.AdjHom γ.start γ.finish :=
  γ.2.2.1

/-- Length of the underlying walk of a modular path. -/
theorem length_walk {m : ℕ} (γ : ModularPath m) : γ.walk.length = m :=
  γ.2.2.2

/-- Structural extensionality for `ModularPath`. -/
@[ext]
theorem ext {m : ℕ} {γ₁ γ₂ : ModularPath m} (hstart : γ₁.start = γ₂.start)
    (hfinish : γ₁.finish = γ₂.finish) (hwalk : HEq γ₁.walk γ₂.walk) : γ₁ = γ₂ := by
  rcases γ₁ with ⟨u₁, v₁, p₁, hp₁⟩
  rcases γ₂ with ⟨u₂, v₂, p₂, hp₂⟩
  dsimp only [start, finish, walk] at hstart hfinish hwalk
  subst hstart hfinish
  cases eq_of_heq hwalk
  rfl

/-- Vertex-list extensionality for `ModularPath`: two paths with identical vertex lists are
equal. -/
theorem ext_vertices {m : ℕ} {γ₁ γ₂ : ModularPath m}
    (h : γ₁.walk.vertices = γ₂.walk.vertices) : γ₁ = γ₂ := by
  have hhead : γ₁.start = γ₂.start := by
    have h1 : γ₁.walk.vertices.head? = some γ₁.start :=
      @Quiver.Path.vertices_head? _ ⟨modularGraph.AdjHom⟩ _ _ γ₁.walk
    have h2 : γ₂.walk.vertices.head? = some γ₂.start :=
      @Quiver.Path.vertices_head? _ ⟨modularGraph.AdjHom⟩ _ _ γ₂.walk
    rw [h] at h1
    exact Option.some.inj (h1.symm.trans h2)
  have hlast : γ₁.finish = γ₂.finish := by
    have h1 := γ₁.walk.vertices_getLast?
    have h2 := γ₂.walk.vertices_getLast?
    rw [h] at h1
    exact Option.some.inj (h1.symm.trans h2)
  rcases γ₁ with ⟨u₁, v₁, p₁, hp₁⟩
  rcases γ₂ with ⟨u₂, v₂, p₂, hp₂⟩
  dsimp only [start, finish, walk] at hhead hlast h
  subst hhead hlast
  have hp : p₁ = p₂ :=
    @TauCeti.ArrowWalk.vertices_injective _ modularGraph.AdjHom
      (fun _ _ ↦ inferInstance) _ _ p₁ p₂ h
  subst hp
  rfl

/-- Decidable equality on `ModularPath m` via vertex lists. -/
instance instDecidableEqModularPath (m : ℕ) : DecidableEq (ModularPath m) :=
  fun γ₁ γ₂ ↦
    decidable_of_iff (γ₁.walk.vertices = γ₂.walk.vertices)
      ⟨ext_vertices, fun h ↦ by subst h; rfl⟩

/-- The `j`-th vertex visited by a modular path `γ : ModularPath m`. -/
def vertex {m : ℕ} (γ : ModularPath m) (j : Fin (m + 1)) : ZMod 6 :=
  γ.walk.vertices[j.1]'(by
    have hv : γ.walk.vertices.length = γ.walk.length + 1 :=
      @Quiver.Path.vertices_length _ ⟨modularGraph.AdjHom⟩ _ _ γ.walk
    have hl := γ.length_walk
    omega)

/-- Definitional equality for `ModularPath.vertex`. -/
lemma vertex_def {m : ℕ} (γ : ModularPath m) (j : Fin (m + 1)) :
    γ.vertex j =
      γ.walk.vertices[j.1]'(by
        have hv : γ.walk.vertices.length = γ.walk.length + 1 :=
          @Quiver.Path.vertices_length _ ⟨modularGraph.AdjHom⟩ _ _ γ.walk
        have hl := γ.length_walk
        omega) :=
  rfl

end ModularPath

/-- Construct a directed walk in `modularGraph` from a valid vertex chain of length `m`. -/
def arrowWalkOfVertexChain :
    ∀ (m : ℕ) (v : Fin (m + 1) → ZMod 6)
      (_hv : ∀ j : Fin m, modularGraph.Adj (v j.castSucc) (v j.succ)),
      TauCeti.ArrowWalk modularGraph.AdjHom (v 0) (v (Fin.last m))
  | 0, v, _ => TauCeti.ArrowWalk.nil (v 0)
  | m + 1, v, hv =>
    let p := arrowWalkOfVertexChain m (fun j ↦ v j.castSucc) (fun j ↦ by
      simpa [Fin.castSucc_succ] using hv j.castSucc)
    have he : modularGraph.Adj (v (Fin.last m).castSucc) (v (Fin.last (m + 1))) := by
      have hsucc : (Fin.last m : Fin (m + 1)).succ = Fin.last (m + 1) := by
        ext; simp
      simpa [hsucc] using hv (Fin.last m)
    p.cons ⟨he⟩

/-- Length of `arrowWalkOfVertexChain m v hv`. -/
theorem length_arrowWalkOfVertexChain :
    ∀ (m : ℕ) (v : Fin (m + 1) → ZMod 6)
      (hv : ∀ j : Fin m, modularGraph.Adj (v j.castSucc) (v j.succ)),
      (arrowWalkOfVertexChain m v hv).length = m
  | 0, _, _ => rfl
  | m + 1, v, hv => by
    change (arrowWalkOfVertexChain m (fun j ↦ v j.castSucc) _).length + 1 = m + 1
    rw [length_arrowWalkOfVertexChain m]

/-- Vertex list of `arrowWalkOfVertexChain m v hv` equals `List.ofFn v`. -/
theorem vertices_arrowWalkOfVertexChain :
    ∀ (m : ℕ) (v : Fin (m + 1) → ZMod 6)
      (hv : ∀ j : Fin m, modularGraph.Adj (v j.castSucc) (v j.succ)),
      (arrowWalkOfVertexChain m v hv).vertices = List.ofFn v
  | 0, v, _ => by
    simp [arrowWalkOfVertexChain, List.ofFn_succ]
  | m + 1, v, hv => by
    have ih := vertices_arrowWalkOfVertexChain m (fun j ↦ v j.castSucc) (fun j ↦ by
      simpa [Fin.castSucc_succ] using hv j.castSucc)
    change (TauCeti.ArrowWalk.cons (arrowWalkOfVertexChain m (fun j ↦ v j.castSucc) _) _).vertices =
      List.ofFn v
    rw [TauCeti.ArrowWalk.vertices_cons, ih]
    conv_rhs => rw [List.ofFn_succ']

/-- Canonical equivalence between `ModularPath m` and valid length-`m` vertex chains in
`modularGraph`. -/
def modularPathEquivVertexChain (m : ℕ) :
    ModularPath m ≃
      {v : Fin (m + 1) → ZMod 6 // ∀ j : Fin m, modularGraph.Adj (v j.castSucc) (v j.succ)} where
  toFun γ :=
    ⟨fun j ↦ γ.vertex j, fun j ↦ by
      have hchain : γ.walk.vertices.IsChain modularGraph.Adj := modularGraph.isChain_vertices γ.walk
      have hv : γ.walk.vertices.length = γ.walk.length + 1 :=
        @Quiver.Path.vertices_length _ ⟨modularGraph.AdjHom⟩ _ _ γ.walk
      have hl := γ.length_walk
      have hget := (List.isChain_iff_getElem.mp hchain) j.1 (by omega)
      simpa [ModularPath.vertex_def] using hget⟩
  invFun v :=
    ⟨v.1 0, v.1 (Fin.last m), arrowWalkOfVertexChain m v.1 v.2,
      length_arrowWalkOfVertexChain m v.1 v.2⟩
  left_inv γ := by
    apply ModularPath.ext_vertices
    change (arrowWalkOfVertexChain m (fun j ↦ γ.vertex j) _).vertices = γ.walk.vertices
    rw [vertices_arrowWalkOfVertexChain]
    apply List.ext_getElem
    · have hv : γ.walk.vertices.length = γ.walk.length + 1 :=
        @Quiver.Path.vertices_length _ ⟨modularGraph.AdjHom⟩ _ _ γ.walk
      have hl := γ.length_walk
      simp [hv, hl]
    · intro i hi₁ hi₂
      rw [List.getElem_ofFn]
      rfl
  right_inv v := by
    ext j
    let γ : ModularPath m :=
      ⟨v.1 0, v.1 (Fin.last m), arrowWalkOfVertexChain m v.1 v.2,
        length_arrowWalkOfVertexChain m v.1 v.2⟩
    change γ.vertex j = v.1 j
    rw [ModularPath.vertex_def]
    have hverts : γ.walk.vertices = List.ofFn v.1 :=
      vertices_arrowWalkOfVertexChain m v.1 v.2
    simp_rw [hverts]
    rw [List.getElem_ofFn]

/-- Coordinate evaluation of `modularPathEquivVertexChain`. -/
@[simp]
theorem modularPathEquivVertexChain_apply (m : ℕ) (γ : ModularPath m) (j : Fin (m + 1)) :
    (modularPathEquivVertexChain m γ).1 j = γ.vertex j :=
  rfl

/-- Coordinate evaluation of `(modularPathEquivVertexChain m).symm`. -/
@[simp]
theorem modularPathEquivVertexChain_symm_vertex (m : ℕ)
    (v : {v : Fin (m + 1) → ZMod 6 // ∀ j : Fin m, modularGraph.Adj (v j.castSucc) (v j.succ)})
    (j : Fin (m + 1)) :
    ((modularPathEquivVertexChain m).symm v).vertex j = v.1 j := by
  have h := congrArg (fun x ↦ x.1 j) ((modularPathEquivVertexChain m).apply_symm_apply v)
  rw [modularPathEquivVertexChain_apply] at h
  exact h

/-- Initial vertex of `(modularPathEquivVertexChain m).symm`. -/
@[simp]
theorem modularPathEquivVertexChain_symm_start (m : ℕ)
    (v : {v : Fin (m + 1) → ZMod 6 // ∀ j : Fin m, modularGraph.Adj (v j.castSucc) (v j.succ)}) :
    ((modularPathEquivVertexChain m).symm v).start = v.1 0 :=
  rfl

/-- Terminal vertex of `(modularPathEquivVertexChain m).symm`. -/
@[simp]
theorem modularPathEquivVertexChain_symm_finish (m : ℕ)
    (v : {v : Fin (m + 1) → ZMod 6 // ∀ j : Fin m, modularGraph.Adj (v j.castSucc) (v j.succ)}) :
    ((modularPathEquivVertexChain m).symm v).finish = v.1 (Fin.last m) :=
  rfl

/-- Finite type instance on `ModularPath m` via `modularPathEquivVertexChain`. -/
instance instFintypeModularPath (m : ℕ) : Fintype (ModularPath m) :=
  Fintype.ofEquiv _ (modularPathEquivVertexChain m).symm

/-- A consecutive chain of `m` arcs in `modularGraph`, where the terminal vertex of each arc
matches the initial vertex of the next. -/
def ModularEdgeChain (m : ℕ) : Type :=
  {e : Fin m → ModularEdge //
    ∀ (j : Fin m) (hj : j.1 + 1 < m), (e j).1.2 = (e ⟨j.1 + 1, hj⟩).1.1}

/-- Definitional equality for `ModularEdgeChain`. -/
lemma modularEdgeChain_def (m : ℕ) :
    ModularEdgeChain m =
      {e : Fin m → ModularEdge //
        ∀ (j : Fin m) (hj : j.1 + 1 < m), (e j).1.2 = (e ⟨j.1 + 1, hj⟩).1.1} :=
  rfl

/-- Extensionality for `ModularEdgeChain`. -/
@[ext]
theorem ModularEdgeChain.ext {m : ℕ} {e₁ e₂ : ModularEdgeChain m}
    (h : ∀ j : Fin m, e₁.1 j = e₂.1 j) : e₁ = e₂ :=
  Subtype.ext (funext h)

/-- Decidable equality on `ModularEdgeChain m`. -/
instance instDecidableEqModularEdgeChain (m : ℕ) : DecidableEq (ModularEdgeChain m) :=
  fun e₁ e₂ ↦ decidable_of_iff (e₁.1 = e₂.1) Subtype.ext_iff.symm

/-- Finite type instance on `ModularEdgeChain m`. -/
instance instFintypeModularEdgeChain (m : ℕ) : Fintype (ModularEdgeChain m) :=
  inferInstanceAs (Fintype
    {e : Fin m → ModularEdge //
      ∀ (j : Fin m) (hj : j.1 + 1 < m), (e j).1.2 = (e ⟨j.1 + 1, hj⟩).1.1})

/-- Reconstruct the length-`m` vertex chain from a nonempty (`m ≥ 1`) consecutive edge chain. -/
def vertexChainOfEdgeChain (m : ℕ) (hm : 1 ≤ m) (e : ModularEdgeChain m) :
    {v : Fin (m + 1) → ZMod 6 // ∀ j : Fin m, modularGraph.Adj (v j.castSucc) (v j.succ)} :=
  ⟨Fin.lastCases (e.1 ⟨m - 1, by omega⟩).1.2 (fun j ↦ (e.1 j).1.1), fun j ↦ by
    dsimp only
    rw [Fin.lastCases_castSucc]
    by_cases hj : j.1 + 1 < m
    · have hsucc : j.succ = (⟨j.1 + 1, hj⟩ : Fin m).castSucc := by
        ext; simp
      rw [hsucc, Fin.lastCases_castSucc, ← e.2 j hj]
      exact (e.1 j).2
    · have hj_eq : j = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hsucc : j.succ = Fin.last m := by
        ext; simp; omega
      rw [hsucc, Fin.lastCases_last, ← hj_eq]
      exact (e.1 j).2⟩

/-- Canonical equivalence between `ModularPath m` and `ModularEdgeChain m` for `m ≥ 1`. -/
def modularPathEquivEdgeChain (m : ℕ) (hm : 1 ≤ m) : ModularPath m ≃ ModularEdgeChain m where
  toFun γ :=
    let v := modularPathEquivVertexChain m γ
    ⟨fun j ↦ ⟨(v.1 j.castSucc, v.1 j.succ), v.2 j⟩, fun j hj ↦ by
      dsimp only
      have hsucc : j.succ = (⟨j.1 + 1, hj⟩ : Fin m).castSucc := by
        ext; simp
      rw [hsucc]⟩
  invFun e := (modularPathEquivVertexChain m).symm (vertexChainOfEdgeChain m hm e)
  left_inv γ := by
    apply (modularPathEquivVertexChain m).injective
    rw [(modularPathEquivVertexChain m).apply_symm_apply]
    ext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [vertexChainOfEdgeChain, Fin.lastCases_last]
      have hlast : (⟨m - 1, by omega⟩ : Fin m).succ = Fin.last m := by
        ext; simp; omega
      rw [hlast]
    · simp only [vertexChainOfEdgeChain, Fin.lastCases_castSucc]
  right_inv e := by
    apply ModularEdgeChain.ext
    intro j
    apply Subtype.ext
    change
      ((modularPathEquivVertexChain m ((modularPathEquivVertexChain m).symm
        (vertexChainOfEdgeChain m hm e))).1 j.castSucc,
       (modularPathEquivVertexChain m ((modularPathEquivVertexChain m).symm
        (vertexChainOfEdgeChain m hm e))).1 j.succ) = (e.1 j).1
    rw [(modularPathEquivVertexChain m).apply_symm_apply]
    dsimp only [vertexChainOfEdgeChain]
    rw [Fin.lastCases_castSucc]
    ext1
    · rfl
    · by_cases hj : j.1 + 1 < m
      · have hsucc : j.succ = (⟨j.1 + 1, hj⟩ : Fin m).castSucc := Fin.ext (by simp)
        rw [hsucc, Fin.lastCases_castSucc, ← e.2 j hj]
      · have hj_eq : j = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        have hsucc : j.succ = Fin.last m := Fin.ext (by simp; omega)
        rw [hsucc, Fin.lastCases_last, ← hj_eq]

/-- Coordinate evaluation of `modularPathEquivEdgeChain`. -/
@[simp]
theorem modularPathEquivEdgeChain_apply (m : ℕ) (hm : 1 ≤ m) (γ : ModularPath m) (j : Fin m) :
    (modularPathEquivEdgeChain m hm γ).1 j =
      ⟨((modularPathEquivVertexChain m γ).1 j.castSucc,
          (modularPathEquivVertexChain m γ).1 j.succ),
        (modularPathEquivVertexChain m γ).2 j⟩ :=
  rfl

/-- The initial vertex of the `j`-th edge of `γ` under `modularPathEquivEdgeChain`. -/
theorem modularPathEquivEdgeChain_apply_fst (m : ℕ) (hm : 1 ≤ m) (γ : ModularPath m) (j : Fin m) :
    ((modularPathEquivEdgeChain m hm γ).1 j).1.1 = (modularPathEquivVertexChain m γ).1 j.castSucc :=
  rfl

/-- The terminal vertex of the `j`-th edge of `γ` under `modularPathEquivEdgeChain`. -/
theorem modularPathEquivEdgeChain_apply_snd (m : ℕ) (hm : 1 ≤ m) (γ : ModularPath m) (j : Fin m) :
    ((modularPathEquivEdgeChain m hm γ).1 j).1.2 = (modularPathEquivVertexChain m γ).1 j.succ :=
  rfl

/-- Consecutive entries of `modularEncoding (m + 1) n` are adjacent in `modularGraph`. -/
theorem modularGraph_adj_modularEncoding_step (m : ℕ) (n : ℤ) (j : Fin m) :
    modularGraph.Adj
      (modularEncoding (m + 1) n j.castSucc)
      (modularEncoding (m + 1) n j.succ) := by
  simp only [modularEncoding_apply, Fin.val_castSucc, Fin.val_succ, Function.iterate_succ_apply']
  exact modularGraph_adj_collatzInt (collatzInt^[j.1] n)

/-- The modular path $\mathcal{G}_m(n)$ of length $m$ induced by the Collatz orbit of $n$. -/
def inducedModularPath (m : ℕ) (n : ℤ) : ModularPath m :=
  (modularPathEquivVertexChain m).symm
    ⟨modularEncoding (m + 1) n, modularGraph_adj_modularEncoding_step m n⟩

/-- Definitional equality for `inducedModularPath`. -/
lemma inducedModularPath_def (m : ℕ) (n : ℤ) :
    inducedModularPath m n =
      (modularPathEquivVertexChain m).symm
        ⟨modularEncoding (m + 1) n, modularGraph_adj_modularEncoding_step m n⟩ :=
  rfl

/-- The vertex sequence of `inducedModularPath m n` is `modularEncoding (m + 1) n`. -/
theorem inducedModularPath_vertexChain (m : ℕ) (n : ℤ) :
    (modularPathEquivVertexChain m (inducedModularPath m n)).1 = modularEncoding (m + 1) n := by
  rw [inducedModularPath_def, (modularPathEquivVertexChain m).apply_symm_apply]

/-- For `m ≥ 1`, the `j`-th edge of `inducedModularPath m n` is `tau (T^j(n))`. -/
theorem inducedModularPath_edgeChain {m : ℕ} (hm : 1 ≤ m) (n : ℤ) (j : Fin m) :
    (modularPathEquivEdgeChain m hm (inducedModularPath m n)).1 j = tau (collatzInt^[j.1] n) := by
  ext1
  rw [modularPathEquivEdgeChain_apply]
  have hv := inducedModularPath_vertexChain m n
  have hfst : (modularPathEquivVertexChain m (inducedModularPath m n)).1 j.castSucc =
      (collatzInt^[j.1] n : ZMod 6) := by
    rw [hv, modularEncoding_apply, Fin.val_castSucc]
  have hsnd : (modularPathEquivVertexChain m (inducedModularPath m n)).1 j.succ =
      (collatzInt (collatzInt^[j.1] n) : ZMod 6) := by
    rw [hv, modularEncoding_apply, Fin.val_succ, Function.iterate_succ_apply']
  simp only [hfst, hsnd, tau_def]

/-- Two integers induce the same length-`m` modular path iff they share `modularEncoding (m + 1)`.
-/
theorem inducedModularPath_eq_iff_modularEncoding_eq (m : ℕ) (n₁ n₂ : ℤ) :
    inducedModularPath m n₁ = inducedModularPath m n₂ ↔
      modularEncoding (m + 1) n₁ = modularEncoding (m + 1) n₂ := by
  rw [← (modularPathEquivVertexChain m).injective.eq_iff, Subtype.ext_iff,
    inducedModularPath_vertexChain, inducedModularPath_vertexChain]

/-! ### 3. The Modular Bijection $\Psi_m$ and Cardinality of $\mathcal{P}_m(G)$ -/

/-- Most-significant-bit-first length-`m` binary expansion of `r : ℕ`. -/
def msbBits (m r : ℕ) : Fin m → ZMod 2 :=
  fun j ↦ ((r / 2 ^ (m - 1 - j.1) : ℕ) : ZMod 2)

/-- Integer reconstruction from an MSB-first binary digit vector `ε : Fin m → ZMod 2`. -/
def ofMsbBits {m : ℕ} (ε : Fin m → ZMod 2) : ℕ :=
  ∑ j : Fin m, (ε j).val * 2 ^ (m - 1 - j.1)

private lemma zmod_two_val_lt (b : ZMod 2) : b.val < 2 :=
  ZMod.val_lt b

private lemma natCast_zmod_two_val {x : ℕ} (hx : x < 2) : ((x : ZMod 2).val) = x := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hx]

private lemma msbBits_succ_zero (m r : ℕ) :
    msbBits (m + 1) r 0 = ((r / 2 ^ m : ℕ) : ZMod 2) := by
  simp [msbBits]

private lemma msbBits_succ_succ (m r : ℕ) (j : Fin m) :
    msbBits (m + 1) r j.succ = msbBits m (r % 2 ^ m) j := by
  have hj : j.1 < m := j.2
  have hexp1 : (m + 1) - 1 - j.succ.1 = m - 1 - j.1 := by
    simp only [Fin.val_succ]
    omega
  have hexp2 : m = (m - 1 - j.1) + (j.1 + 1) := by omega
  have hdiv :
      r / 2 ^ (m - 1 - j.1) =
        2 * (2 ^ j.1 * (r / 2 ^ m)) + (r % 2 ^ m) / 2 ^ (m - 1 - j.1) := by
    have hsplit : r = 2 ^ m * (r / 2 ^ m) + r % 2 ^ m := (Nat.div_add_mod r (2 ^ m)).symm
    have hpow : 2 ^ m = 2 ^ (m - 1 - j.1) * (2 * 2 ^ j.1) := by
      conv_lhs => rw [hexp2, pow_add, pow_succ']
    have hsplit' :
        r = 2 ^ (m - 1 - j.1) * (2 * (2 ^ j.1 * (r / 2 ^ m))) + r % 2 ^ m := by
      calc
        r = 2 ^ m * (r / 2 ^ m) + r % 2 ^ m := hsplit
        _ = (2 ^ (m - 1 - j.1) * (2 * 2 ^ j.1)) * (r / 2 ^ m) + r % 2 ^ m := by rw [hpow]
        _ = 2 ^ (m - 1 - j.1) * (2 * (2 ^ j.1 * (r / 2 ^ m))) + r % 2 ^ m := by ring
    have hpos : 0 < 2 ^ (m - 1 - j.1) := by positivity
    calc
      r / 2 ^ (m - 1 - j.1)
          = (2 ^ (m - 1 - j.1) * (2 * (2 ^ j.1 * (r / 2 ^ m))) + r % 2 ^ m) /
              2 ^ (m - 1 - j.1) := by
            conv_lhs => rw [hsplit']
      _ = 2 * (2 ^ j.1 * (r / 2 ^ m)) + (r % 2 ^ m) / 2 ^ (m - 1 - j.1) := by
            rw [Nat.mul_add_div hpos]
  rw [msbBits, hexp1, hdiv]
  push_cast
  rw [show (2 : ZMod 2) = 0 from by decide, zero_mul, zero_add]
  rfl

private lemma ofMsbBits_succ {m : ℕ} (ε : Fin (m + 1) → ZMod 2) :
    ofMsbBits ε = (ε 0).val * 2 ^ m + ofMsbBits (fun j : Fin m ↦ ε j.succ) := by
  rw [ofMsbBits, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.sub_zero, add_tsub_cancel_right]
  congr 1
  rw [ofMsbBits]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : j.1 < m := j.2
  have hexp : m - j.succ.1 = m - 1 - j.1 := by
    simp only [Fin.val_succ]
    omega
  rw [hexp]

/-- `ofMsbBits ε` is strictly less than `2 ^ m`. -/
theorem ofMsbBits_lt : ∀ {m : ℕ} (ε : Fin m → ZMod 2), ofMsbBits ε < 2 ^ m
  | 0, _ => by simp [ofMsbBits]
  | m + 1, ε => by
    rw [ofMsbBits_succ]
    have h0 : (ε 0).val < 2 := zmod_two_val_lt (ε 0)
    have ih := ofMsbBits_lt (fun j : Fin m ↦ ε j.succ)
    have hpow : (ε 0).val * 2 ^ m + 2 ^ m ≤ 2 ^ (m + 1) := by
      rw [pow_succ']
      nlinarith
    omega

/-- Reconstruction from `msbBits m r` recovers `r < 2 ^ m`. -/
theorem ofMsbBits_msbBits :
    ∀ (m r : ℕ), r < 2 ^ m → ofMsbBits (msbBits m r) = r
  | 0, r, hr => by
    have hr0 : r = 0 := by omega
    subst hr0
    simp [ofMsbBits]
  | m + 1, r, hr => by
    rw [ofMsbBits_succ, msbBits_succ_zero]
    have hq : r / 2 ^ m < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      simpa [pow_succ'] using hr
    rw [natCast_zmod_two_val hq]
    have htail : (fun j : Fin m ↦ msbBits (m + 1) r j.succ) = msbBits m (r % 2 ^ m) := by
      ext j
      exact msbBits_succ_succ m r j
    rw [htail, ofMsbBits_msbBits m (r % 2 ^ m) (Nat.mod_lt r (by positivity)),
      mul_comm, Nat.div_add_mod]

/-- MSB-first expansion of `ofMsbBits ε` recovers `ε`. -/
theorem msbBits_ofMsbBits :
    ∀ {m : ℕ} (ε : Fin m → ZMod 2), msbBits m (ofMsbBits ε) = ε
  | 0, ε => by
    ext j
    exact j.elim0
  | m + 1, ε => by
    ext j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · rw [msbBits_succ_zero, ofMsbBits_succ]
      have hlt : ofMsbBits (fun k : Fin m ↦ ε k.succ) < 2 ^ m := ofMsbBits_lt _
      have hdiv :
          ((ε 0).val * 2 ^ m + ofMsbBits (fun k : Fin m ↦ ε k.succ)) / 2 ^ m = (ε 0).val := by
        rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlt,
          zero_add]
      rw [hdiv]
      exact ZMod.natCast_zmod_val (ε 0)
    · rw [msbBits_succ_succ, ofMsbBits_succ]
      have hlt : ofMsbBits (fun k : Fin m ↦ ε k.succ) < 2 ^ m := ofMsbBits_lt _
      have hmod :
          ((ε 0).val * 2 ^ m + ofMsbBits (fun k : Fin m ↦ ε k.succ)) % 2 ^ m =
            ofMsbBits (fun k : Fin m ↦ ε k.succ) := by
        rw [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
      rw [hmod]
      exact congrFun (msbBits_ofMsbBits (fun k : Fin m ↦ ε k.succ)) i

/-- Equivalence between `{r : ℕ // r < 2^m}` and `Fin m → ZMod 2` via MSB-first binary digits.
-/
def msbBitsEquiv (m : ℕ) : {r : ℕ // r < 2 ^ m} ≃ (Fin m → ZMod 2) where
  toFun r := msbBits m r.1
  invFun ε := ⟨ofMsbBits ε, ofMsbBits_lt ε⟩
  left_inv r := Subtype.ext (ofMsbBits_msbBits m r.1 r.2)
  right_inv ε := msbBits_ofMsbBits ε

/-- Recursively generate a length-`m` vertex chain in `modularGraph` from start vertex `a` and
step parities `ε : Fin m → ZMod 2` using `nextVertex`. -/
def pathVertices :
    ∀ {m : ℕ}, ZMod 6 → (Fin m → ZMod 2) → Fin (m + 1) → ZMod 6
  | 0, a, _ => fun _ ↦ a
  | _ + 1, a, ε => Fin.cons a (pathVertices (nextVertex a (ε 0)) (fun j ↦ ε j.succ))

private lemma pathVertices_zero :
    ∀ {m : ℕ} (a : ZMod 6) (ε : Fin m → ZMod 2), pathVertices a ε 0 = a
  | 0, _, _ => rfl
  | _ + 1, _, _ => rfl

private lemma pathVertices_succ :
    ∀ {m : ℕ} (a : ZMod 6) (ε : Fin m → ZMod 2) (j : Fin m),
      pathVertices a ε j.succ = nextVertex (pathVertices a ε j.castSucc) (ε j)
  | 0, _, _, j => j.elim0
  | _ + 1, a, ε, j => by
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simp only [pathVertices, Fin.succ_zero_eq_one, Fin.castSucc_zero, Fin.cons_one,
        Fin.cons_zero]
      exact pathVertices_zero (nextVertex a (ε 0)) (fun k ↦ ε k.succ)
    · simp only [pathVertices, Fin.cons_succ, Fin.castSucc_succ]
      change pathVertices (nextVertex a (ε 0)) (fun k ↦ ε k.succ) i.succ =
        nextVertex (pathVertices (nextVertex a (ε 0)) (fun k ↦ ε k.succ) i.castSucc) (ε i.succ)
      exact pathVertices_succ (nextVertex a (ε 0)) (fun k ↦ ε k.succ) i

/-- Consecutive vertices of `pathVertices a ε` are adjacent in `modularGraph`. -/
theorem modularGraph_adj_pathVertices {m : ℕ} (a : ZMod 6) (ε : Fin m → ZMod 2) (j : Fin m) :
    modularGraph.Adj (pathVertices a ε j.castSucc) (pathVertices a ε j.succ) := by
  rw [pathVertices_succ]
  exact modularGraph_adj_nextVertex _ _

/-- Every valid vertex chain is uniquely generated by `pathVertices` from its start vertex and
step parities. -/
theorem pathVertices_eq_of_adj :
    ∀ {m : ℕ} (v : Fin (m + 1) → ZMod 6),
      (∀ j : Fin m, modularGraph.Adj (v j.castSucc) (v j.succ)) →
      pathVertices (v 0) (fun j ↦ modSixParity (v j.succ)) = v
  | 0, v, _ => by
    ext j
    have hj : j = 0 := Fin.eq_zero j
    subst hj
    rfl
  | m + 1, v, hv => by
    ext j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · rfl
    · have h0 : v 1 = nextVertex (v 0) (modSixParity (v 1)) := by
        simpa [Fin.castSucc_zero, Fin.succ_zero_eq_one] using eq_nextVertex_of_adj (hv 0)
      have hv_tail : ∀ k : Fin m, modularGraph.Adj (v k.succ.castSucc) (v k.succ.succ) := by
        intro k
        simpa [Fin.castSucc_succ] using hv k.succ
      have ih := congrFun (pathVertices_eq_of_adj (fun k : Fin (m + 1) ↦ v k.succ) hv_tail) i
      simp only [Fin.succ_zero_eq_one] at ih
      simp only [pathVertices, Fin.cons_succ, Fin.succ_zero_eq_one]
      rw [← h0]
      exact ih

private lemma modSixParity_pathVertices_succ {m : ℕ} (a : ZMod 6) (ε : Fin m → ZMod 2)
    (j : Fin m) :
    modSixParity (pathVertices a ε j.succ) = ε j := by
  rw [pathVertices_succ, modSixParity_nextVertex]

/-- Equivalence between `(ZMod 6) × (Fin m → ZMod 2)` and valid length-`m` vertex chains in
`modularGraph`. -/
def vertexChainEquivPair (m : ℕ) :
    ZMod 6 × (Fin m → ZMod 2) ≃
      {v : Fin (m + 1) → ZMod 6 // ∀ j : Fin m, modularGraph.Adj (v j.castSucc) (v j.succ)} where
  toFun p := ⟨pathVertices p.1 p.2, modularGraph_adj_pathVertices p.1 p.2⟩
  invFun v := (v.1 0, fun j ↦ modSixParity (v.1 j.succ))
  left_inv p := by
    ext1
    · exact pathVertices_zero p.1 p.2
    · ext j
      exact modSixParity_pathVertices_succ p.1 p.2 j
  right_inv v := Subtype.ext (pathVertices_eq_of_adj v.1 v.2)

/-- Euclidean-division equivalence between `{1, ..., 6 * 2^m}` and `ZMod 6 × {r : ℕ // r < 2^m}`.
-/
def iccEquivPair (m : ℕ) :
    {k : ℤ // 1 ≤ k ∧ k ≤ (6 * 2 ^ m : ℤ)} ≃ ZMod 6 × {r : ℕ // r < 2 ^ m} where
  toFun k :=
    let t : ℕ := (k.1 - 1).toNat
    (((t / 2 ^ m : ℕ) : ZMod 6), ⟨t % 2 ^ m, Nat.mod_lt t (by positivity)⟩)
  invFun p :=
    ⟨((p.1.val * 2 ^ m + p.2.1 : ℕ) : ℤ) + 1, by
      have ha : p.1.val < 6 := ZMod.val_lt p.1
      have hr : p.2.1 < 2 ^ m := p.2.2
      have hbound : p.1.val * 2 ^ m + p.2.1 < 6 * 2 ^ m := by
        have h1 : p.1.val * 2 ^ m + 2 ^ m ≤ 6 * 2 ^ m := by
          have : p.1.val + 1 ≤ 6 := ha
          calc
            p.1.val * 2 ^ m + 2 ^ m = (p.1.val + 1) * 2 ^ m := by ring
            _ ≤ 6 * 2 ^ m := Nat.mul_le_mul_right (2 ^ m) this
        omega
      have hbound_int : ((p.1.val * 2 ^ m + p.2.1 : ℕ) : ℤ) < 6 * 2 ^ m := by
        exact_mod_cast hbound
      have hnonneg : (0 : ℤ) ≤ ((p.1.val * 2 ^ m + p.2.1 : ℕ) : ℤ) := Nat.cast_nonneg _
      omega⟩
  left_inv k := by
    apply Subtype.ext
    dsimp only
    set t : ℕ := (k.1 - 1).toNat
    have hk1 : 0 ≤ k.1 - 1 := by omega
    have hk2 : k.1 - 1 < ((6 * 2 ^ m : ℕ) : ℤ) := by
      push_cast
      linarith [k.2.2]
    have ht_lt : t < 6 * 2 ^ m := (Int.toNat_lt hk1).mpr hk2
    have hdiv : t / 2 ^ m < 6 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      simpa [mul_comm] using ht_lt
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hdiv, mul_comm (t / 2 ^ m), Nat.div_add_mod]
    have hto : (t : ℤ) = k.1 - 1 := Int.toNat_of_nonneg hk1
    omega
  right_inv p := by
    ext1
    · dsimp only
      have hto : (((((p.1.val * 2 ^ m + p.2.1 : ℕ) : ℤ) + 1) - 1).toNat) =
          p.1.val * 2 ^ m + p.2.1 := by
        have hnonneg : (0 : ℤ) ≤ ((p.1.val * 2 ^ m + p.2.1 : ℕ) : ℤ) := Nat.cast_nonneg _
        omega
      rw [hto, add_comm, mul_comm, Nat.add_mul_div_left _ _ (by positivity),
        Nat.div_eq_of_lt p.2.2, zero_add, ZMod.natCast_zmod_val]
    · apply Subtype.ext
      dsimp only
      have hto : (((((p.1.val * 2 ^ m + p.2.1 : ℕ) : ℤ) + 1) - 1).toNat) =
          p.1.val * 2 ^ m + p.2.1 := by
        omega
      rw [hto, add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.2.2]

/-- The explicit modular bijection map `Ψ_m : {1, ..., 6 * 2^m} → ModularPath m` constructed via
Euclidean division `k - 1 = a * 2^m + r`, MSB-first binary digits of `r`, and `nextVertex`. -/
def psiFun (m : ℕ) (k : {k : ℤ // 1 ≤ k ∧ k ≤ (6 * 2 ^ m : ℤ)}) : ModularPath m :=
  let t : ℕ := (k.1 - 1).toNat
  let a : ZMod 6 := ((t / 2 ^ m : ℕ) : ZMod 6)
  let r : ℕ := t % 2 ^ m
  (modularPathEquivVertexChain m).symm
    ⟨pathVertices a (msbBits m r), modularGraph_adj_pathVertices a (msbBits m r)⟩

/-- Definitional equality for `psiFun`. -/
lemma psiFun_def (m : ℕ) (k : {k : ℤ // 1 ≤ k ∧ k ≤ (6 * 2 ^ m : ℤ)}) :
    psiFun m k =
      (modularPathEquivVertexChain m).symm
        ⟨pathVertices (((k.1 - 1).toNat / 2 ^ m : ℕ) : ZMod 6)
            (msbBits m ((k.1 - 1).toNat % 2 ^ m)),
          modularGraph_adj_pathVertices _ _⟩ :=
  rfl

/-- Canonical equivalence $\Psi_m : \{1, \dots, 6 \cdot 2^m\} \simeq \mathcal{P}_m(G)$. -/
def psiEquiv (m : ℕ) : {k : ℤ // 1 ≤ k ∧ k ≤ (6 * 2 ^ m : ℤ)} ≃ ModularPath m :=
  let e := ((iccEquivPair m).trans (Equiv.prodCongr (Equiv.refl (ZMod 6)) (msbBitsEquiv m))).trans
    ((vertexChainEquivPair m).trans (modularPathEquivVertexChain m).symm)
  { toFun := psiFun m
    invFun := e.symm
    left_inv := e.left_inv
    right_inv := e.right_inv }

/-- Evaluation formula for `psiEquiv`. -/
@[simp]
theorem psiEquiv_apply (m : ℕ) (k : {k : ℤ // 1 ≤ k ∧ k ≤ (6 * 2 ^ m : ℤ)}) :
    psiEquiv m k = psiFun m k :=
  rfl

/-- Exact cardinality of the set of length-`m` modular paths: `#(ModularPath m) = 6 * 2^m`. -/
theorem card_modularPath (m : ℕ) : Fintype.card (ModularPath m) = 6 * 2 ^ m := by
  let e : ↥(Finset.Icc (1 : ℤ) (6 * 2 ^ m)) ≃ {k : ℤ // 1 ≤ k ∧ k ≤ (6 * 2 ^ m : ℤ)} :=
    { toFun := fun x ↦ ⟨x.1, Finset.mem_Icc.mp x.2⟩
      invFun := fun x ↦ ⟨x.1, Finset.mem_Icc.mpr x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Fintype.card_congr (e.trans (psiEquiv m)), Fintype.card_coe, Int.card_Icc]
  have hcast : (6 * 2 ^ m + 1 - 1 : ℤ) = ((6 * 2 ^ m : ℕ) : ℤ) := by
    push_cast
    ring
  rw [hcast, Int.toNat_natCast]

/-- Canonical equivalence $\{1, \dots, 6 \cdot 2^m\} \simeq \mathrm{ModularEdgeChain}\,m$ for
`m ≥ 1`. -/
def psiEdgeEquiv (m : ℕ) (hm : 1 ≤ m) :
    {k : ℤ // 1 ≤ k ∧ k ≤ (6 * 2 ^ m : ℤ)} ≃ ModularEdgeChain m :=
  (psiEquiv m).trans (modularPathEquivEdgeChain m hm)

/-- Evaluation formula for `psiEdgeEquiv`. -/
theorem psiEdgeEquiv_apply (m : ℕ) (hm : 1 ≤ m)
    (k : {k : ℤ // 1 ≤ k ∧ k ≤ (6 * 2 ^ m : ℤ)}) :
    psiEdgeEquiv m hm k = modularPathEquivEdgeChain m hm (psiFun m k) :=
  rfl

/-- Exact cardinality of `ModularEdgeChain m` for `m ≥ 1`: `6 * 2^m`. -/
theorem card_modularEdgeChain {m : ℕ} (hm : 1 ≤ m) :
    Fintype.card (ModularEdgeChain m) = 6 * 2 ^ m := by
  rw [← Fintype.card_congr (modularPathEquivEdgeChain m hm), card_modularPath]

/-! ### 4. Periodicity, Congruence Characterization, and Antisymmetry -/

private lemma modularLevel_eq_of_mod_six_and_binary {m : ℕ} {n₁ n₂ : ℤ}
    (hmod6 : (n₁ : ZMod 6) = (n₂ : ZMod 6))
    (hbin : binaryEncoding (m + 1) n₁ = binaryEncoding (m + 1) n₂) :
    ∀ i : ℕ, 1 ≤ i → i ≤ m + 1 → modularLevel n₁ i = modularLevel n₂ i := by
  intro i hi1 him
  induction i with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [modularLevel_one, modularLevel_one]
      exact hmod6
    · have hik : modularLevel n₁ k = modularLevel n₂ k := ih hk (by omega)
      have hadj1 : modularGraph.Adj (modularLevel n₁ k) (modularLevel n₁ (k + 1)) :=
        modularGraph_adj_modularLevel hk
      have hadj2 : modularGraph.Adj (modularLevel n₂ k) (modularLevel n₂ (k + 1)) :=
        modularGraph_adj_modularLevel hk
      rw [hik] at hadj1
      have hpar1 : modSixParity (modularLevel n₁ (k + 1)) =
          binaryEncoding (m + 1) n₁ ⟨k, him⟩ := by
        rw [modSixParity_modularLevel, binaryEncoding_apply]
      have hpar2 : modSixParity (modularLevel n₂ (k + 1)) =
          binaryEncoding (m + 1) n₂ ⟨k, him⟩ := by
        rw [modSixParity_modularLevel, binaryEncoding_apply]
      have hpar : modSixParity (modularLevel n₁ (k + 1)) =
          modSixParity (modularLevel n₂ (k + 1)) := by
        rw [hpar1, hpar2, hbin]
      rw [eq_nextVertex_of_adj hadj1, eq_nextVertex_of_adj hadj2, hpar]

/-- Periodicity of `inducedModularPath m`: shifting by `6 * 2^m` preserves `inducedModularPath m`.
-/
theorem inducedModularPath_add_six_mul_two_pow (m : ℕ) (n : ℤ) :
    inducedModularPath m (n + 6 * 2 ^ m) = inducedModularPath m n := by
  rw [inducedModularPath_eq_iff_modularEncoding_eq]
  have hmod6 : ((n + 6 * 2 ^ m : ℤ) : ZMod 6) = (n : ZMod 6) := by
    push_cast
    rw [show (6 : ZMod 6) = 0 from by decide, zero_mul, add_zero]
  have hbin : binaryEncoding (m + 1) (n + 6 * 2 ^ m) = binaryEncoding (m + 1) n := by
    rw [binaryEncoding_eq_iff_modEq, Int.modEq_iff_dvd]
    refine ⟨-(3 : ℤ), ?_⟩
    rw [pow_succ']
    ring
  have hlev := modularLevel_eq_of_mod_six_and_binary hmod6 hbin
  ext j
  rw [modularEncoding_apply_eq_modularLevel, modularEncoding_apply_eq_modularLevel]
  exact hlev (j.1 + 1) (by omega) (by omega)

private lemma inducedModularPath_sub_six_mul_two_pow (m : ℕ) (n : ℤ) :
    inducedModularPath m (n - 6 * 2 ^ m) = inducedModularPath m n := by
  have h := inducedModularPath_add_six_mul_two_pow m (n - 6 * 2 ^ m)
  simpa using h.symm

private lemma inducedModularPath_add_mul_six_mul_two_pow (m : ℕ) (n t : ℤ) :
    inducedModularPath m (n + t * (6 * 2 ^ m)) = inducedModularPath m n := by
  induction t using Int.induction_on with
  | zero => simp
  | succ t ih =>
    rw [show n + ((t : ℤ) + 1) * (6 * 2 ^ m) = (n + (t : ℤ) * (6 * 2 ^ m)) + 6 * 2 ^ m by
        ring,
      inducedModularPath_add_six_mul_two_pow, ih]
  | pred t ih =>
    rw [show n + (-(t : ℤ) - 1) * (6 * 2 ^ m) = (n + -(t : ℤ) * (6 * 2 ^ m)) - 6 * 2 ^ m by
        ring,
      inducedModularPath_sub_six_mul_two_pow, ih]

/-- Congruence characterization of `inducedModularPath m`:
`inducedModularPath m n₁ = inducedModularPath m n₂` iff `n₁ ≡ n₂ [ZMOD 6 * 2^m]`. -/
theorem inducedModularPath_eq_iff_modEq (m : ℕ) (n₁ n₂ : ℤ) :
    inducedModularPath m n₁ = inducedModularPath m n₂ ↔
      n₁ ≡ n₂ [ZMOD (6 * 2 ^ m : ℤ)] := by
  constructor
  · intro h
    rw [inducedModularPath_eq_iff_modularEncoding_eq] at h
    have h0 : (n₁ : ZMod 6) = (n₂ : ZMod 6) := by
      simpa [modularEncoding_apply] using congrFun h 0
    have hdvd6 : (6 : ℤ) ∣ n₂ - n₁ := by
      have hm6 : n₁ ≡ n₂ [ZMOD (6 : ℕ)] := (ZMod.intCast_eq_intCast_iff n₁ n₂ 6).mp h0
      exact Int.modEq_iff_dvd.mp (by simpa using hm6)
    have hdvd3 : (3 : ℤ) ∣ n₂ - n₁ := dvd_trans (by decide : (3 : ℤ) ∣ 6) hdvd6
    have hbin : binaryEncoding (m + 1) n₁ = binaryEncoding (m + 1) n₂ := by
      ext j
      rw [← modSixParity_modularEncoding, ← modSixParity_modularEncoding, h]
    have hdvd2 : (2 ^ (m + 1) : ℤ) ∣ n₂ - n₁ :=
      Int.modEq_iff_dvd.mp ((binaryEncoding_eq_iff_modEq (m + 1) n₁ n₂).mp hbin)
    have hcop_nat : Nat.Coprime 3 (2 ^ (m + 1)) :=
      (by decide : Nat.Coprime 3 2).pow_right (m + 1)
    have hcop_int : IsCoprime (3 : ℤ) (2 ^ (m + 1) : ℤ) := by
      simpa using hcop_nat.isCoprime.map (Int.castRingHom ℤ)
    have hdvd_mul : (3 : ℤ) * 2 ^ (m + 1) ∣ n₂ - n₁ :=
      hcop_int.mul_dvd hdvd3 hdvd2
    have hmod_eq : (3 : ℤ) * 2 ^ (m + 1) = (6 * 2 ^ m : ℤ) := by
      rw [pow_succ']
      ring
    rw [hmod_eq] at hdvd_mul
    exact Int.modEq_iff_dvd.mpr hdvd_mul
  · intro h
    obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp h
    have hn₁ : n₁ = n₂ + (-t) * (6 * 2 ^ m) := by linarith
    rw [hn₁]
    exact inducedModularPath_add_mul_six_mul_two_pow m n₂ (-t)

/-- `inducedModularPath m` restricts to a bijection from `{1, ..., 6 * 2^m}` onto
`ModularPath m`. -/
theorem bijOn_inducedModularPath_Icc (m : ℕ) :
    Set.BijOn (inducedModularPath m) ↑(Finset.Icc (1 : ℤ) (6 * 2 ^ m)) Set.univ := by
  have hinj : Set.InjOn (inducedModularPath m) ↑(Finset.Icc (1 : ℤ) (6 * 2 ^ m)) := by
    intro x hx y hy hxy
    simp only [Finset.coe_Icc, Set.mem_Icc] at hx hy
    have hmod := (inducedModularPath_eq_iff_modEq m x y).mp hxy
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hmod
    have hpos : (0 : ℤ) < 6 * 2 ^ m := by positivity
    have hk0 : k = 0 := by
      rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
      · have hk_le : k ≤ -1 := by omega
        have hmul : (6 * 2 ^ m : ℤ) * k ≤ -(6 * 2 ^ m) := by
          calc
            (6 * 2 ^ m : ℤ) * k ≤ (6 * 2 ^ m : ℤ) * (-1) :=
              mul_le_mul_of_nonneg_left hk_le hpos.le
            _ = -(6 * 2 ^ m) := by ring
        omega
      · rfl
      · have hk_ge : 1 ≤ k := by omega
        have hmul : (6 * 2 ^ m : ℤ) ≤ (6 * 2 ^ m : ℤ) * k := by
          calc
            (6 * 2 ^ m : ℤ) = (6 * 2 ^ m : ℤ) * 1 := by ring
            _ ≤ (6 * 2 ^ m : ℤ) * k := mul_le_mul_of_nonneg_left hk_ge hpos.le
        omega
    rw [hk0, mul_zero] at hk
    omega
  refine ⟨Set.mapsTo_univ _ _, hinj, ?_⟩
  have himg_card :
      ((Finset.Icc (1 : ℤ) (6 * 2 ^ m)).image (inducedModularPath m)).card =
        Fintype.card (ModularPath m) := by
    rw [Finset.card_image_of_injOn hinj, Int.card_Icc, card_modularPath]
    have hpow : ((6 * 2 ^ m + 1 - 1 : ℤ)).toNat = 6 * 2 ^ m := by
      have heq : (6 * 2 ^ m + 1 - 1 : ℤ) = ((6 * 2 ^ m : ℕ) : ℤ) := by
        push_cast
        ring
      rw [heq, Int.toNat_natCast]
    exact hpow
  have himg_univ :
      (Finset.Icc (1 : ℤ) (6 * 2 ^ m)).image (inducedModularPath m) = Finset.univ :=
    Finset.eq_univ_of_card _ himg_card
  intro γ _
  have hγ : γ ∈ (Finset.Icc (1 : ℤ) (6 * 2 ^ m)).image (inducedModularPath m) := by
    rw [himg_univ]
    exact Finset.mem_univ γ
  rcases Finset.mem_image.mp hγ with ⟨n, hn, hnγ⟩
  exact ⟨n, hn, hnγ⟩

/-- Periodicity of `modularEncoding m` with period `6 * 2^m`. -/
theorem modularEncoding_add_six_mul_two_pow (m : ℕ) (n : ℤ) :
    modularEncoding m (n + 6 * 2 ^ m) = modularEncoding m n := by
  cases m with
  | zero =>
    ext j
    exact j.elim0
  | succ k =>
    have hpath : inducedModularPath k (n + 6 * 2 ^ (k + 1)) = inducedModularPath k n := by
      rw [show n + 6 * 2 ^ (k + 1) = (n + 6 * 2 ^ k) + 6 * 2 ^ k by
          rw [pow_succ']
          ring,
        inducedModularPath_add_six_mul_two_pow, inducedModularPath_add_six_mul_two_pow]
    exact (inducedModularPath_eq_iff_modularEncoding_eq k _ _).mp hpath

/-- Periodicity of `modularLevel` at levels `1 ≤ i ≤ m + 1` under shifts by `6 * 2^m`. -/
theorem modularLevel_add_six_mul_two_pow {m i : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m + 1) (n : ℤ) :
    modularLevel (n + 6 * 2 ^ m) i = modularLevel n i := by
  have henc :
      modularEncoding (m + 1) (n + 6 * 2 ^ m) = modularEncoding (m + 1) n :=
    (inducedModularPath_eq_iff_modularEncoding_eq m _ _).mp
      (inducedModularPath_add_six_mul_two_pow m n)
  have h := congrFun henc ⟨i - 1, by omega⟩
  rw [modularEncoding_apply_eq_modularLevel, modularEncoding_apply_eq_modularLevel,
    Nat.sub_add_cancel hi1] at h
  exact h

/-- For `m ≥ 1`, `lcm(6, 2^m) = 3 * 2^m`. -/
theorem lcm_six_two_pow {m : ℕ} (hm : 1 ≤ m) : Nat.lcm 6 (2 ^ m) = 3 * 2 ^ m := by
  cases m with
  | zero => omega
  | succ k =>
    have hcop : Nat.Coprime 3 (2 ^ k) := (by decide : Nat.Coprime 3 2).pow_right k
    have hlcm3 : Nat.lcm 3 (2 ^ k) = 3 * 2 ^ k := hcop.lcm_eq_mul
    rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_succ', Nat.lcm_mul_left, hlcm3]
    ring

/-- Modular antisymmetry prefix preservation: shifting by `3 * 2^m` preserves `modularLevel` for
all `1 ≤ i ≤ m`. -/
theorem modularLevel_add_three_mul_two_pow_le {m i : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m) (n : ℤ) :
    modularLevel (n + 3 * 2 ^ m) i = modularLevel n i := by
  have hm : 1 ≤ m := le_trans hi1 him
  have hmod6 : ((n + 3 * 2 ^ m : ℤ) : ZMod 6) = (n : ZMod 6) := by
    have hpow : (2 : ℤ) ^ m = 2 * 2 ^ (m - 1) := by
      have hm_eq : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm_eq, pow_succ']
    rw [hpow]
    push_cast
    rw [show (3 : ZMod 6) * (2 * (2 : ZMod 6) ^ (m - 1)) =
        6 * (2 : ZMod 6) ^ (m - 1) by ring,
      show (6 : ZMod 6) = 0 from by decide, zero_mul, add_zero]
  have hbin : binaryEncoding m (n + 3 * 2 ^ m) = binaryEncoding m n := by
    rw [binaryEncoding_eq_iff_modEq, Int.modEq_iff_dvd]
    exact ⟨-(3 : ℤ), by ring⟩
  induction i with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [modularLevel_one, modularLevel_one]
      exact hmod6
    · have hik : modularLevel (n + 3 * 2 ^ m) k = modularLevel n k := ih hk (by omega)
      have hadj1 :
          modularGraph.Adj (modularLevel (n + 3 * 2 ^ m) k)
            (modularLevel (n + 3 * 2 ^ m) (k + 1)) :=
        modularGraph_adj_modularLevel hk
      have hadj2 : modularGraph.Adj (modularLevel n k) (modularLevel n (k + 1)) :=
        modularGraph_adj_modularLevel hk
      rw [hik] at hadj1
      have hpar1 : modSixParity (modularLevel (n + 3 * 2 ^ m) (k + 1)) =
          binaryEncoding m (n + 3 * 2 ^ m) ⟨k, him⟩ := by
        rw [modSixParity_modularLevel, binaryEncoding_apply]
      have hpar2 : modSixParity (modularLevel n (k + 1)) = binaryEncoding m n ⟨k, him⟩ := by
        rw [modSixParity_modularLevel, binaryEncoding_apply]
      have hpar : modSixParity (modularLevel (n + 3 * 2 ^ m) (k + 1)) =
          modSixParity (modularLevel n (k + 1)) := by
        rw [hpar1, hpar2, hbin]
      rw [eq_nextVertex_of_adj hadj1, eq_nextVertex_of_adj hadj2, hpar]

/-- Modular antisymmetry at level `m + 1`: shifting by `3 * 2^m` adds `3` modulo `6` to
`modularLevel _ (m + 1)`. -/
theorem modularLevel_add_three_mul_two_pow_succ (m : ℕ) (n : ℤ) :
    modularLevel (n + 3 * 2 ^ m) (m + 1) = modularLevel n (m + 1) + 3 := by
  cases m with
  | zero =>
    simp only [pow_zero, mul_one, zero_add, modularLevel_one]
    push_cast
    rfl
  | succ k =>
    set m := k + 1
    have hm : 1 ≤ m := by omega
    have hprev : modularLevel (n + 3 * 2 ^ m) m = modularLevel n m :=
      modularLevel_add_three_mul_two_pow_le hm (le_refl m) n
    have hadj1 :
        modularGraph.Adj (modularLevel (n + 3 * 2 ^ m) m)
          (modularLevel (n + 3 * 2 ^ m) (m + 1)) :=
      modularGraph_adj_modularLevel hm
    have hadj2 : modularGraph.Adj (modularLevel n m) (modularLevel n (m + 1)) :=
      modularGraph_adj_modularLevel hm
    rw [hprev] at hadj1
    have hbit_shift :
        collatzParityBit (n + 3 * 2 ^ m) m = collatzParityBit n m + 1 := by
      have hdecomp : n + 3 * 2 ^ m = (n + 2 ^ (m + 1)) + 2 ^ m := by
        rw [pow_succ']
        ring
      have hbin : binaryEncoding (m + 1) (n + 2 ^ (m + 1)) = binaryEncoding (m + 1) n :=
        binaryEncoding_add_two_pow (m + 1) n
      have hlast : collatzParityBit (n + 2 ^ (m + 1)) m = collatzParityBit n m := by
        have h := congrFun hbin ⟨m, Nat.lt_succ_self m⟩
        simpa [binaryEncoding_apply] using h
      rw [hdecomp, collatzParityBit_add_two_pow, hlast]
      rcases zmod_two_eq_zero_or_one (collatzParityBit n m) with h | h <;>
        rw [h] <;> decide
    have hpar1 :
        modSixParity (modularLevel (n + 3 * 2 ^ m) (m + 1)) = collatzParityBit n m + 1 := by
      rw [modSixParity_modularLevel, hbit_shift]
    have hpar2 : modSixParity (modularLevel n (m + 1)) = collatzParityBit n m := by
      rw [modSixParity_modularLevel]
    rw [eq_nextVertex_of_adj hadj1, eq_nextVertex_of_adj hadj2, hpar1, hpar2, nextVertex_add_one]

end Papers.arxiv_2606_02621
