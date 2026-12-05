module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chahat Ahuja, "Visibility of Lattice Points
   across Polynomials", arXiv:2601.15877, https://arxiv.org/abs/2601.15877. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_15877.Defs

import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Monomial
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Algorithmic Search for Invisible Lattice Blocks

Formalizes Section 4 and Appendix A of `main.tex`
(`arXiv:2601.15877v1`) under standard Lean axioms:

1. **Algorithmic polynomial evaluation and visibility check (`main.tex:659–678`, `778–796`)**:
   `polynomialFunction`, `polyFromDescCoeffs`, `isVisibleLatticePoint`, and `isVisiblePoint`,
   together with equivalence to `IsPolyVisible`.
2. **Invisible `n × n` lattice blocks and the `gcd_P > 1` relation (`main.tex:609–632`)**:
   `IsInvisibleBlock`, necessity of `1 < polyGcd P a b` for non-constant `P`, and the
   counterexample `(2, 2)` for `x^2 + x` showing `1 < polyGcd P a b` is not sufficient.
3. **Layer-by-layer BFS nearest visible point and radius search (`main.tex:679–694`, `798–847`)**:
   `chebyshevDist`, `findVisiblePointNearby`, `findPointWithRadius`, unbounded existence
   `exists_visible_ge` via infinitely many primes, and exact optimality/completeness proofs.
4. **Verification and errata for Table 1 (`main.tex:732–756`)**:
   Proofs of all 10 valid `2 × 2` invisible blocks for `A x^2 + B x` and concrete visibility
   counterexamples refuting rows 11 (`(1, 18) -> (116, 759)`) and 12 (`(1, 14) -> (23, 440)`).

## Main declarations

- `Papers.arxiv_2601_15877.polynomialFunction`, `Papers.arxiv_2601_15877.polyFromDescCoeffs`,
  `Papers.arxiv_2601_15877.polynomialFunction_eq_eval`: descending-coefficient polynomial
  evaluation (`Algorithm 1`, lines 778–784).
- `Papers.arxiv_2601_15877.isVisibleLatticePoint`, `Papers.arxiv_2601_15877.isVisiblePoint`,
  `Papers.arxiv_2601_15877.isVisibleLatticePoint_iff`: computable lattice visibility predicate
  (`Algorithm 1`, lines 786–796).
- `Papers.arxiv_2601_15877.IsInvisibleBlock`,
  `Papers.arxiv_2601_15877.one_lt_polyGcd_of_not_isPolyVisible`,
  `Papers.arxiv_2601_15877.not_isInvisibleBlock_of_one_lt_polyGcd`: `n × n` invisible blocks and
  their relationship to `polyGcd > 1`.
- `Papers.arxiv_2601_15877.chebyshevDist`, `Papers.arxiv_2601_15877.findVisiblePointNearby`,
  `Papers.arxiv_2601_15877.exists_visible_ge`,
  `Papers.arxiv_2601_15877.findVisiblePointNearby_eq_some_iff`,
  `Papers.arxiv_2601_15877.findPointWithRadius`,
  `Papers.arxiv_2601_15877.findPointWithRadius_isSome_iff`: BFS visibility distance and region
  search (`Algorithm 1`, lines 798–838).
- `Papers.arxiv_2601_15877.table1_valid_blocks`,
  `Papers.arxiv_2601_15877.table1_row11_not_invisibleBlock`,
  `Papers.arxiv_2601_15877.table1_row12_not_invisibleBlock`: formal verification of Table 1.

## Table 1 verification notes

- Table 1, Row 11 (`main.tex:750`): `(116, 759)` is not a `2 × 2` invisible block for `x^2 + 18x`
  because `(116, 760)` is visible (`table1_row11_visible_point`).
- Table 1, Row 12 (`main.tex:751`): `(23, 440)` is not a `2 × 2` invisible block for `x^2 + 14x`
  because `(23, 441)` is visible (`table1_row12_visible_point`).
-/

@[expose] public section

namespace Papers.arxiv_2601_15877

open Polynomial

section AlgorithmicVisibility

/-- Evaluate a polynomial specified by descending coefficients `coeffs` at `a`
(`Algorithm 1`, `PolynomialFunction`, `main.tex:778–784`). -/
def polynomialFunction (coeffs : List ℕ) (a : ℕ) : ℕ :=
  ∑ i ∈ Finset.range coeffs.length, coeffs.reverse.getD i 0 * a ^ i

theorem polynomialFunction_def (coeffs : List ℕ) (a : ℕ) :
    polynomialFunction coeffs a =
      ∑ i ∈ Finset.range coeffs.length, coeffs.reverse.getD i 0 * a ^ i := rfl

/-- Construct the polynomial in `ℕ[X]` represented by descending coefficients `coeffs`. -/
noncomputable def polyFromDescCoeffs (coeffs : List ℕ) : ℕ[X] :=
  ∑ i ∈ Finset.range coeffs.length, monomial i (coeffs.reverse.getD i 0)

theorem polyFromDescCoeffs_def (coeffs : List ℕ) :
    polyFromDescCoeffs coeffs =
      ∑ i ∈ Finset.range coeffs.length, monomial i (coeffs.reverse.getD i 0) := rfl

theorem polynomialFunction_eq_eval (coeffs : List ℕ) (a : ℕ) :
    polynomialFunction coeffs a = (polyFromDescCoeffs coeffs).eval a := by
  rw [polynomialFunction_def, polyFromDescCoeffs_def, ← coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [eval_monomial]

theorem polyFromDescCoeffs_three_zero (p q : ℕ) :
    polyFromDescCoeffs [p, q, 0] = quadraticPoly p q := by
  simp only [polyFromDescCoeffs_def, quadraticPoly_def, List.length_cons, List.length_nil,
    Nat.reduceAdd, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_zero, List.getD_cons_succ,
    C_mul_X_eq_monomial, C_mul_X_pow_eq_monomial, monomial_zero_right, zero_add, add_zero, add_comm]

/-- Decidable visibility test on descending coefficient lists
(`Algorithm 1`, `IsVisibleLatticePoint`, `main.tex:786–796`). -/
def isVisibleLatticePoint (a b : ℕ) (coeffs : List ℕ) : Bool :=
  decide (0 < a ∧ 0 < b ∧
    ∀ t ∈ Finset.Ico 1 a, ¬ (polynomialFunction coeffs a ∣ b * polynomialFunction coeffs t))

theorem isVisibleLatticePoint_def (a b : ℕ) (coeffs : List ℕ) :
    isVisibleLatticePoint a b coeffs =
      decide (0 < a ∧ 0 < b ∧
        ∀ t ∈ Finset.Ico 1 a,
          ¬ (polynomialFunction coeffs a ∣ b * polynomialFunction coeffs t)) := rfl

/-- Decidable visibility test directly on `P : ℕ[X]`. -/
def isVisiblePoint (P : ℕ[X]) (a b : ℕ) : Bool :=
  decide (0 < a ∧ 0 < b ∧ ∀ t ∈ Finset.Ico 1 a, ¬ (P.eval a ∣ b * P.eval t))

theorem isVisiblePoint_def (P : ℕ[X]) (a b : ℕ) :
    isVisiblePoint P a b =
      decide (0 < a ∧ 0 < b ∧ ∀ t ∈ Finset.Ico 1 a, ¬ (P.eval a ∣ b * P.eval t)) := rfl

theorem isVisibleLatticePoint_eq_isVisiblePoint (coeffs : List ℕ) (a b : ℕ) :
    isVisibleLatticePoint a b coeffs = isVisiblePoint (polyFromDescCoeffs coeffs) a b := by
  simp only [isVisibleLatticePoint_def, isVisiblePoint_def, polynomialFunction_eq_eval]

theorem isVisiblePoint_eq_true_iff {P : ℕ[X]} (hP : P ≠ 0) (a b : ℕ) :
    isVisiblePoint P a b = true ↔ IsPolyVisible P a b := by
  rw [isVisiblePoint_def, isPolyVisible_iff_not_dvd hP, decide_eq_true_eq]
  simp only [Finset.mem_Ico]
  exact ⟨fun ⟨ha, hb, h⟩ ↦ ⟨ha, hb, fun t ht hta ↦ h t ⟨ht, hta⟩⟩,
    fun ⟨ha, hb, h⟩ ↦ ⟨ha, hb, fun t ⟨ht, hta⟩ ↦ h t ht hta⟩⟩

theorem isVisibleLatticePoint_iff {coeffs : List ℕ} (hP : polyFromDescCoeffs coeffs ≠ 0)
    (a b : ℕ) :
    isVisibleLatticePoint a b coeffs = true ↔ IsPolyVisible (polyFromDescCoeffs coeffs) a b := by
  rw [isVisibleLatticePoint_eq_isVisiblePoint, isVisiblePoint_eq_true_iff hP]

end AlgorithmicVisibility

section InvisibleBlocks

/-- An `n × n` contiguous block of `P`-invisible positive lattice points starting at `(a, b)`
(`main.tex:609–611`). -/
def IsInvisibleBlock (P : ℕ[X]) (n a b : ℕ) : Prop :=
  1 ≤ a ∧ 1 ≤ b ∧ ∀ i < n, ∀ j < n, ¬ IsPolyVisible P (a + i) (b + j)

theorem isInvisibleBlock_def (P : ℕ[X]) (n a b : ℕ) :
    IsInvisibleBlock P n a b =
      (1 ≤ a ∧ 1 ≤ b ∧ ∀ i < n, ∀ j < n, ¬ IsPolyVisible P (a + i) (b + j)) := rfl

theorem isInvisibleBlock_mono {P : ℕ[X]} {m n a b : ℕ} (hmn : m ≤ n)
    (h : IsInvisibleBlock P n a b) : IsInvisibleBlock P m a b :=
  ⟨h.1, h.2.1, fun i hi j hj ↦ h.2.2 i (lt_of_lt_of_le hi hmn) j (lt_of_lt_of_le hj hmn)⟩

theorem not_isPolyVisible_of_dvd {P : ℕ[X]} (hP : P ≠ 0) {a b t : ℕ}
    (ht0 : 0 < t) (hta : t < a) (hdvd : P.eval a ∣ b * P.eval t) :
    ¬ IsPolyVisible P a b := by
  rw [isPolyVisible_iff_not_dvd hP]
  rintro ⟨_, _, h⟩
  exact h t ht0 hta hdvd

/-- For any non-constant polynomial `P`, invisibility of `(a, b)` implies `1 < polyGcd P a b`
(contrapositive of the `gcd_P = 1` visibility criterion in `main.tex:322`, `620`). -/
theorem one_lt_polyGcd_of_not_isPolyVisible {P : ℕ[X]} (hdeg : 0 < P.natDegree) {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hvis : ¬ IsPolyVisible P a b) :
    1 < polyGcd P a b := by
  have hP : P ≠ 0 := ne_zero_of_natDegree_gt hdeg
  have hg_pos : 0 < polyGcd P a b := by
    rw [polyGcd_def]
    exact Nat.gcd_pos_of_pos_left _ (eval_pos_of_pos hP ha)
  by_contra hle
  have hg_eq : polyGcd P a b = 1 := by omega
  have hcop : Nat.Coprime (P.eval a) b := hg_eq
  refine hvis ((isPolyVisible_iff_not_dvd hP a b).mpr ⟨ha, hb, fun t ht hta hdvd ↦ ?_⟩)
  have hdvd_t : P.eval a ∣ P.eval t := hcop.dvd_of_dvd_mul_left hdvd
  have hlt : P.eval t < P.eval a := eval_lt_eval_of_lt hdeg hta
  exact Nat.not_dvd_of_pos_of_lt (eval_pos_of_pos hP ht) hlt hdvd_t

theorem one_lt_polyGcd_of_isInvisibleBlock {P : ℕ[X]} (hdeg : 0 < P.natDegree) {n a b : ℕ}
    (hn : 1 ≤ n) (hblock : IsInvisibleBlock P n a b) :
    1 < polyGcd P a b := by
  have hnot : ¬ IsPolyVisible P a b := by
    simpa using hblock.2.2 0 hn 0 hn
  exact one_lt_polyGcd_of_not_isPolyVisible hdeg hblock.1 hblock.2.1 hnot

/-- Counterexample showing `1 < polyGcd P a b` is necessary but not sufficient for invisibility
or for an invisible block: for `P(x) = x^2 + x` at `(2, 2)`, `polyGcd P 2 2 = 2 > 1` yet
`(2, 2)` is visible (`main.tex:620`, `786`). -/
theorem not_isInvisibleBlock_of_one_lt_polyGcd :
    1 < polyGcd (quadraticPoly 1 1) 2 2 ∧
      IsPolyVisible (quadraticPoly 1 1) 2 2 ∧
      ¬ IsInvisibleBlock (quadraticPoly 1 1) 2 2 2 := by
  have hP : quadraticPoly 1 1 ≠ 0 :=
    ne_zero_of_natDegree_gt (n := 0)
      (by rw [quadraticPoly_natDegree_eq (q := 1) Nat.one_pos]; omega)
  have hvis : IsPolyVisible (quadraticPoly 1 1) 2 2 := by
    rw [isPolyVisible_iff_not_dvd hP]
    refine ⟨by omega, by omega, fun t ht hta ↦ ?_⟩
    have ht1 : t = 1 := by omega
    subst ht1
    simp only [quadraticPoly_eval]
    norm_num
  refine ⟨?_, hvis, fun hblock ↦ ?_⟩
  · rw [polyGcd_def, quadraticPoly_eval]
    norm_num
  · have hnot : ¬ IsPolyVisible (quadraticPoly 1 1) 2 2 := by
      simpa using hblock.2.2 0 (by omega) 0 (by omega)
    exact hnot hvis

/-- Scaling a nonzero polynomial by a positive constant `c` preserves visibility. -/
theorem isPolyVisible_C_mul_iff {P : ℕ[X]} (hP : P ≠ 0) {c : ℕ} (hc : 0 < c) (a b : ℕ) :
    IsPolyVisible (C c * P) a b ↔ IsPolyVisible P a b := by
  have hcP : C c * P ≠ 0 := mul_ne_zero (C_ne_zero.mpr hc.ne') hP
  rw [isPolyVisible_iff_not_dvd hcP, isPolyVisible_iff_not_dvd hP]
  simp only [eval_mul, eval_C]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun t ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ not_congr ?_
  have hmul : b * (c * P.eval t) = c * (b * P.eval t) := by ring
  rw [hmul]
  exact Nat.mul_dvd_mul_iff_left hc

/-- Scaling a nonzero polynomial by a positive constant `c` preserves `n × n` invisible blocks,
explaining recurring block coordinates across `(A, B)` pairs (`main.tex:760`). -/
theorem isInvisibleBlock_C_mul_iff {P : ℕ[X]} (hP : P ≠ 0) {c : ℕ} (hc : 0 < c)
    (n a b : ℕ) :
    IsInvisibleBlock (C c * P) n a b ↔ IsInvisibleBlock P n a b := by
  simp only [isInvisibleBlock_def, isPolyVisible_C_mul_iff hP hc]

end InvisibleBlocks

section BfsSearch

/-- Chebyshev (`L^∞`) distance between two lattice points in `ℕ × ℕ`. -/
def chebyshevDist (p q : ℕ × ℕ) : ℕ :=
  max (q.1 - p.1) (q.2 - p.2)

theorem chebyshevDist_def (p q : ℕ × ℕ) :
    chebyshevDist p q = max (q.1 - p.1) (q.2 - p.2) := rfl

/-- The three forward neighbors `(u+1, v)`, `(u, v+1)`, `(u+1, v+1)` expanded in BFS
(`Algorithm 1`, line 810). -/
def bfsNeighbors (p : ℕ × ℕ) : List (ℕ × ℕ) :=
  [(p.1 + 1, p.2), (p.1, p.2 + 1), (p.1 + 1, p.2 + 1)]

/-- One concentric BFS layer expansion with duplicate elimination (`Algorithm 1`, lines 801–812). -/
def bfsNextLayer (layer : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (layer.flatMap bfsNeighbors).dedup

theorem mem_bfsNextLayer_iff {layer : List (ℕ × ℕ)} {p : ℕ × ℕ} :
    p ∈ bfsNextLayer layer ↔
      ∃ q ∈ layer, p = (q.1 + 1, q.2) ∨ p = (q.1, q.2 + 1) ∨ p = (q.1 + 1, q.2 + 1) := by
  simp [bfsNextLayer, bfsNeighbors, List.mem_dedup, List.mem_flatMap]

/-- Exact characterization of the `d`-th concentric BFS layer starting from `(x, y)`:
it consists of all `(u, v)` with `x ≤ u`, `y ≤ v`, `d ≤ (u - x) + (v - y)`, and
`chebyshevDist (x, y) (u, v) ≤ d`. -/
theorem mem_iterate_bfsNextLayer_iff (x y d : ℕ) (p : ℕ × ℕ) :
    p ∈ (Nat.iterate bfsNextLayer d [(x, y)]) ↔
      x ≤ p.1 ∧ y ≤ p.2 ∧ d ≤ (p.1 - x) + (p.2 - y) ∧ chebyshevDist (x, y) p ≤ d := by
  induction d generalizing p with
  | zero =>
    simp only [Nat.iterate, List.mem_singleton, chebyshevDist_def, Nat.zero_le,
      Nat.le_zero, true_and]
    constructor
    · rintro rfl
      simp
    · rintro ⟨hx, hy, hmax⟩
      ext <;> omega
  | succ d ih =>
    rw [Function.iterate_succ_apply', mem_bfsNextLayer_iff]
    constructor
    · rintro ⟨q, hq, hp⟩
      rcases (ih q).mp hq with ⟨hq1, hq2, hqsum, hqmax⟩
      simp only [chebyshevDist_def] at hqmax ⊢
      rcases hp with rfl | rfl | rfl <;> exact ⟨by omega, by omega, by omega, by omega⟩
    · rintro ⟨hp1, hp2, hpsum, hpmax⟩
      simp only [chebyshevDist_def] at hpmax
      by_cases h1 : p.1 - x = d + 1
      · by_cases h2 : p.2 - y = d + 1
        · refine ⟨(p.1 - 1, p.2 - 1), (ih _).mpr ?_, Or.inr (Or.inr ?_)⟩
          · simp only [chebyshevDist_def]
            exact ⟨by omega, by omega, by omega, by omega⟩
          · ext <;> simp <;> omega
        · refine ⟨(p.1 - 1, p.2), (ih _).mpr ?_, Or.inl ?_⟩
          · simp only [chebyshevDist_def]
            exact ⟨by omega, by omega, by omega, by omega⟩
          · ext <;> simp
            omega
      · by_cases h2 : p.2 - y = d + 1
        · refine ⟨(p.1, p.2 - 1), (ih _).mpr ?_, Or.inr (Or.inl ?_)⟩
          · simp only [chebyshevDist_def]
            exact ⟨by omega, by omega, by omega, by omega⟩
          · ext <;> simp
            omega
        · by_cases heq : (p.1 - x) + (p.2 - y) = d + 1
          · by_cases hpx : x < p.1
            · refine ⟨(p.1 - 1, p.2), (ih _).mpr ?_, Or.inl ?_⟩
              · simp only [chebyshevDist_def]
                exact ⟨by omega, by omega, by omega, by omega⟩
              · ext <;> simp
                omega
            · refine ⟨(p.1, p.2 - 1), (ih _).mpr ?_, Or.inr (Or.inl ?_)⟩
              · simp only [chebyshevDist_def]
                exact ⟨by omega, by omega, by omega, by omega⟩
              · ext <;> simp
                omega
          · refine ⟨(p.1 - 1, p.2 - 1), (ih _).mpr ?_, Or.inr (Or.inr ?_)⟩
            · simp only [chebyshevDist_def]
              exact ⟨by omega, by omega, by omega, by omega⟩
            · ext <;> simp <;> omega

/-- Bounded-depth layer-by-layer BFS loop (`Algorithm 1`, lines 798–816). -/
def findVisibleLayerAux (P : ℕ[X]) : ℕ → ℕ → List (ℕ × ℕ) → Option ℕ
  | 0, dist, layer =>
      if layer.any (fun p ↦ isVisiblePoint P p.1 p.2) then some dist else none
  | rem + 1, dist, layer =>
      if layer.any (fun p ↦ isVisiblePoint P p.1 p.2) then some dist
      else findVisibleLayerAux P rem (dist + 1) (bfsNextLayer layer)

/-- Find the minimum BFS layer distance from `(x, y)` to a `P`-visible point within `maxSteps`
layers (`Algorithm 1`, `FindVisiblePointNearby`, `main.tex:679–686`, `798–816`). -/
def findVisiblePointNearby (P : ℕ[X]) (x y maxSteps : ℕ) : Option ℕ :=
  findVisibleLayerAux P maxSteps 0 [(x, y)]

theorem findVisiblePointNearby_def (P : ℕ[X]) (x y maxSteps : ℕ) :
    findVisiblePointNearby P x y maxSteps = findVisibleLayerAux P maxSteps 0 [(x, y)] := rfl

private lemma findVisibleLayerAux_eq_some_iff (P : ℕ[X]) (rem dist : ℕ) (layer : List (ℕ × ℕ))
    (d : ℕ) :
    findVisibleLayerAux P rem dist layer = some d ↔
      ∃ k ≤ rem, dist + k = d ∧
        (∃ p ∈ Nat.iterate bfsNextLayer k layer, isVisiblePoint P p.1 p.2 = true) ∧
        ∀ j < k, ∀ p ∈ Nat.iterate bfsNextLayer j layer, isVisiblePoint P p.1 p.2 = false := by
  induction rem generalizing dist layer with
  | zero =>
    simp only [findVisibleLayerAux, List.any_eq_true, Nat.le_zero]
    split_ifs with h
    · simp only [Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨0, rfl, Nat.add_zero dist, h, fun j hj ↦ by omega⟩
      · rintro ⟨k, rfl, rfl, _, _⟩
        rfl
    · simp only [false_iff, not_exists, not_and]
      intro k hk _ hex _
      subst hk
      exact h hex
  | succ rem ih =>
    simp only [findVisibleLayerAux, List.any_eq_true]
    split_ifs with h
    · simp only [Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨0, Nat.zero_le _, Nat.add_zero dist, h, fun j hj ↦ by omega⟩
      · rintro ⟨k, _, hdk, hex, hmin⟩
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · exact hdk
        · rcases h with ⟨p, hp, hvis⟩
          have hfalse := hmin 0 hkpos p hp
          rw [hvis] at hfalse
          cases hfalse
    · rw [ih (dist + 1) (bfsNextLayer layer)]
      constructor
      · rintro ⟨k, hk, hdk, hex, hmin⟩
        refine ⟨k + 1, Nat.succ_le_succ hk, by omega, ?_, ?_⟩
        · rwa [Function.iterate_succ_apply]
        · intro j hj p hp
          rcases Nat.eq_zero_or_pos j with rfl | hjpos
          · by_contra hne
            have hvis : isVisiblePoint P p.1 p.2 = true := by
              cases hval : isVisiblePoint P p.1 p.2 <;> simp_all
            exact h ⟨p, hp, hvis⟩
          · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hjpos.ne'
            rw [Function.iterate_succ_apply] at hp
            exact hmin j' (Nat.lt_of_succ_lt_succ hj) p hp
      · rintro ⟨k, hk, hdk, hex, hmin⟩
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · rcases hex with ⟨p, hp, hvis⟩
          exact absurd ⟨p, hp, hvis⟩ h
        · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
          rw [Function.iterate_succ_apply] at hex
          refine ⟨k', Nat.le_of_succ_le_succ hk, by omega, hex, fun j hj p hp ↦ ?_⟩
          have := hmin (j + 1) (Nat.succ_lt_succ hj) p
          rw [Function.iterate_succ_apply] at this
          exact this hp

/-- For any non-constant polynomial `P` and starting point `(x, y)` in the positive quadrant,
there exists a `P`-visible lattice point `(u, v)` with `u ≥ x` and `v ≥ y`. -/
theorem exists_visible_ge {P : ℕ[X]} (hdeg : 0 < P.natDegree) {x y : ℕ}
    (hx : 1 ≤ x) (_hy : 1 ≤ y) :
    ∃ u v, x ≤ u ∧ y ≤ v ∧ IsPolyVisible P u v := by
  have hP : P ≠ 0 := ne_zero_of_natDegree_gt hdeg
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (max (P.eval x) y + 1)
  have hPx_lt : P.eval x < q := by omega
  have hy_le : y ≤ q := by omega
  refine ⟨x, q, le_rfl, hy_le, ?_⟩
  rw [isPolyVisible_iff_not_dvd hP]
  refine ⟨hx, hq_prime.pos, fun t ht htx hdvd ↦ ?_⟩
  have hcop : Nat.Coprime (P.eval x) q :=
    (hq_prime.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (eval_pos_of_pos hP hx) hPx_lt)).symm
  have hdvd_t : P.eval x ∣ P.eval t := hcop.dvd_of_dvd_mul_left hdvd
  exact Nat.not_dvd_of_pos_of_lt (eval_pos_of_pos hP ht) (eval_lt_eval_of_lt hdeg htx) hdvd_t

/-- Optimality and completeness of `findVisiblePointNearby`: it returns `some d` if and only if
`d ≤ maxSteps`, some `P`-visible point `(u, v)` lies at Chebyshev distance `d` in the upper-right
quadrant from `(x, y)`, and no point strictly closer in that quadrant is `P`-visible. -/
theorem findVisiblePointNearby_eq_some_iff {P : ℕ[X]} (hP : P ≠ 0) {x y maxSteps d : ℕ}
    (_hx : 1 ≤ x) (_hy : 1 ≤ y) :
    findVisiblePointNearby P x y maxSteps = some d ↔
      d ≤ maxSteps ∧
        (∃ u v, x ≤ u ∧ y ≤ v ∧ chebyshevDist (x, y) (u, v) = d ∧ IsPolyVisible P u v) ∧
        ∀ u v, x ≤ u → y ≤ v → chebyshevDist (x, y) (u, v) < d → ¬ IsPolyVisible P u v := by
  rw [findVisiblePointNearby_def, findVisibleLayerAux_eq_some_iff]
  constructor
  · rintro ⟨k, hk, hdk, ⟨p, hp, hvis⟩, hmin⟩
    simp only [Nat.zero_add] at hdk
    subst hdk
    rcases (mem_iterate_bfsNextLayer_iff x y k p).mp hp with ⟨hp1, hp2, _, hpdist⟩
    have hvis_p : IsPolyVisible P p.1 p.2 := (isVisiblePoint_eq_true_iff hP p.1 p.2).mp hvis
    have hmin_uv :
        ∀ u v, x ≤ u → y ≤ v → chebyshevDist (x, y) (u, v) < k → ¬ IsPolyVisible P u v := by
      intro u v hu hv hlt hvis_uv
      have hsum : chebyshevDist (x, y) (u, v) ≤ (u - x) + (v - y) := by
        simp only [chebyshevDist_def]
        omega
      have hmem := (mem_iterate_bfsNextLayer_iff x y (chebyshevDist (x, y) (u, v)) (u, v)).mpr
        ⟨hu, hv, hsum, le_rfl⟩
      have hfalse := hmin (chebyshevDist (x, y) (u, v)) hlt (u, v) hmem
      have htrue := (isVisiblePoint_eq_true_iff hP u v).mpr hvis_uv
      rw [htrue] at hfalse
      cases hfalse
    have hpdist_eq : chebyshevDist (x, y) p = k := by
      refine le_antisymm hpdist ?_
      by_contra hlt
      exact hmin_uv p.1 p.2 hp1 hp2 (by simpa using hlt) hvis_p
    exact ⟨hk, ⟨p.1, p.2, hp1, hp2, hpdist_eq, hvis_p⟩, hmin_uv⟩
  · rintro ⟨hd, ⟨u, v, hu, hv, hdist, hvis⟩, hmin⟩
    have hsum : d ≤ (u - x) + (v - y) := by
      simp only [chebyshevDist_def] at hdist
      omega
    refine ⟨d, hd, Nat.zero_add d, ?_, ?_⟩
    · refine ⟨(u, v), (mem_iterate_bfsNextLayer_iff x y d (u, v)).mpr
        ⟨hu, hv, hsum, hdist.le⟩, ?_⟩
      exact (isVisiblePoint_eq_true_iff hP u v).mpr hvis
    · intro j hj p hp
      rcases (mem_iterate_bfsNextLayer_iff x y j p).mp hp with ⟨hp1, hp2, _, hpdist⟩
      have hnot : ¬ IsPolyVisible P p.1 p.2 := hmin p.1 p.2 hp1 hp2 (lt_of_le_of_lt hpdist hj)
      by_contra hne
      have htrue : isVisiblePoint P p.1 p.2 = true := by
        cases hval : isVisiblePoint P p.1 p.2 <;> simp_all
      exact hnot ((isVisiblePoint_eq_true_iff hP p.1 p.2).mp htrue)

/-- Scan `[minX, maxX] × [minY, maxY]` for the first lattice point whose BFS visibility radius
equals `r` (`Algorithm 1`, `FindPointWithRadius`, `main.tex:687–694`, `827–838`). -/
def findPointWithRadius (P : ℕ[X]) (minX maxX minY maxY r maxSteps : ℕ) : Option (ℕ × ℕ) :=
  (List.range' minX (maxX + 1 - minX)).findSome? fun i ↦
    (List.range' minY (maxY + 1 - minY)).findSome? fun j ↦
      if findVisiblePointNearby P i j maxSteps = some r then some (i, j) else none

theorem findPointWithRadius_isSome_iff (P : ℕ[X]) (minX maxX minY maxY r maxSteps : ℕ) :
    (findPointWithRadius P minX maxX minY maxY r maxSteps).isSome ↔
      ∃ i j, minX ≤ i ∧ i ≤ maxX ∧ minY ≤ j ∧ j ≤ maxY ∧
        findVisiblePointNearby P i j maxSteps = some r := by
  simp only [findPointWithRadius, List.isSome_findSome?, List.any_eq_true,
    List.mem_range', Option.isSome_iff_exists]
  constructor
  · rintro ⟨_, ⟨k, hk, rfl⟩, _, ⟨l, hl, rfl⟩, _, h⟩
    split_ifs at h with heq
    exact ⟨minX + 1 * k, minY + 1 * l, by omega, by omega, by omega, by omega, heq⟩
  · rintro ⟨i, j, hi1, hi2, hj1, hj2, heq⟩
    refine ⟨i, ⟨i - minX, by omega, by omega⟩, j, ⟨j - minY, by omega, by omega⟩, (i, j), ?_⟩
    simp [heq]

end BfsSearch

section Table1Verification

private lemma quadraticPoly_ne_zero_of_left_pos {A : ℕ} (B : ℕ) (hA : 0 < A) :
    quadraticPoly A B ≠ 0 :=
  ne_zero_of_natDegree_gt (n := 0) (by rw [quadraticPoly_natDegree_eq (q := B) hA]; omega)

private lemma isInvisibleBlock_quadraticPoly_two_of_witnesses {A B a b : ℕ}
    (t₀₀ t₀₁ t₁₀ t₁₁ : ℕ) (hA : 0 < A) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (ht₀₀ : 0 < t₀₀ ∧ t₀₀ < a ∧ (A * a ^ 2 + B * a) ∣ b * (A * t₀₀ ^ 2 + B * t₀₀))
    (ht₀₁ : 0 < t₀₁ ∧ t₀₁ < a ∧ (A * a ^ 2 + B * a) ∣ (b + 1) * (A * t₀₁ ^ 2 + B * t₀₁))
    (ht₁₀ : 0 < t₁₀ ∧ t₁₀ < a + 1 ∧
      (A * (a + 1) ^ 2 + B * (a + 1)) ∣ b * (A * t₁₀ ^ 2 + B * t₁₀))
    (ht₁₁ : 0 < t₁₁ ∧ t₁₁ < a + 1 ∧
      (A * (a + 1) ^ 2 + B * (a + 1)) ∣ (b + 1) * (A * t₁₁ ^ 2 + B * t₁₁)) :
    IsInvisibleBlock (quadraticPoly A B) 2 a b := by
  have hP := quadraticPoly_ne_zero_of_left_pos B hA
  refine ⟨ha, hb, fun i hi j hj ↦ ?_⟩
  have hi_cases : i = 0 ∨ i = 1 := by omega
  have hj_cases : j = 0 ∨ j = 1 := by omega
  rcases hi_cases with rfl | rfl <;> rcases hj_cases with rfl | rfl
  · refine not_isPolyVisible_of_dvd hP ht₀₀.1 ht₀₀.2.1 ?_
    simpa [quadraticPoly_eval] using ht₀₀.2.2
  · refine not_isPolyVisible_of_dvd hP ht₀₁.1 ht₀₁.2.1 ?_
    simpa [quadraticPoly_eval] using ht₀₁.2.2
  · refine not_isPolyVisible_of_dvd hP ht₁₀.1 ht₁₀.2.1 ?_
    simpa [quadraticPoly_eval] using ht₁₀.2.2
  · refine not_isPolyVisible_of_dvd hP ht₁₁.1 ht₁₁.2.1 ?_
    simpa [quadraticPoly_eval] using ht₁₁.2.2

/-- Table 1, Row 1 (`main.tex:740`): `(13, 195)` is a `2 × 2` invisible block for `x^2 + x`. -/
theorem table1_row1_invisibleBlock : IsInvisibleBlock (quadraticPoly 1 1) 2 13 195 :=
  isInvisibleBlock_quadraticPoly_two_of_witnesses 6 12 6 5 (by omega) (by omega) (by omega)
    ⟨by omega, by omega, by norm_num⟩ ⟨by omega, by omega, by norm_num⟩
    ⟨by omega, by omega, by norm_num⟩ ⟨by omega, by omega, by norm_num⟩

/-- Table 1, Row 2 (`main.tex:741`): `(14, 825)` is a `2 × 2` invisible block for `2x^2 + 5x`. -/
theorem table1_row2_invisibleBlock : IsInvisibleBlock (quadraticPoly 2 5) 2 14 825 :=
  isInvisibleBlock_quadraticPoly_two_of_witnesses 8 3 1 5 (by omega) (by omega) (by omega)
    ⟨by omega, by omega, by norm_num⟩ ⟨by omega, by omega, by norm_num⟩
    ⟨by omega, by omega, by norm_num⟩ ⟨by omega, by omega, by norm_num⟩

/-- Table 1, Row 3 (`main.tex:742`): `(25, 1000)` is a `2 × 2` invisible block for `3x^2 + 2x`. -/
theorem table1_row3_invisibleBlock : IsInvisibleBlock (quadraticPoly 3 2) 2 25 1000 :=
  isInvisibleBlock_quadraticPoly_two_of_witnesses 11 16 8 10 (by omega) (by omega) (by omega)
    ⟨by omega, by omega, by norm_num⟩ ⟨by omega, by omega, by norm_num⟩
    ⟨by omega, by omega, by norm_num⟩ ⟨by omega, by omega, by norm_num⟩

/-- Table 1, Row 4 (`main.tex:743`): `(147, 1196)` is a `2 × 2` invisible block for `5x^2 + x`. -/
theorem table1_row4_invisibleBlock : IsInvisibleBlock (quadraticPoly 5 1) 2 147 1196 :=
  isInvisibleBlock_quadraticPoly_two_of_witnesses 88 32 133 96 (by omega) (by omega) (by omega)
    ⟨by omega, by omega, by norm_num⟩ ⟨by omega, by omega, by norm_num⟩
    ⟨by omega, by omega, by norm_num⟩ ⟨by omega, by omega, by norm_num⟩

/-- Table 1, Row 5 (`main.tex:744`): `(15, 4575)` is a `2 × 2` invisible block for `7x^2 + 5x`. -/
theorem table1_row5_invisibleBlock : IsInvisibleBlock (quadraticPoly 7 5) 2 15 4575 :=
  isInvisibleBlock_quadraticPoly_two_of_witnesses 4 10 13 7 (by omega) (by omega) (by omega)
    ⟨by omega, by omega, by norm_num⟩ ⟨by omega, by omega, by norm_num⟩
    ⟨by omega, by omega, by norm_num⟩ ⟨by omega, by omega, by norm_num⟩

/-- Table 1, Row 6 (`main.tex:745`): `(69, 1449)` is a `2 × 2` invisible block for `2x^2 + 7x`. -/
theorem table1_row6_invisibleBlock : IsInvisibleBlock (quadraticPoly 2 7) 2 69 1449 :=
  isInvisibleBlock_quadraticPoly_two_of_witnesses 29 31 14 21 (by omega) (by omega) (by omega)
    ⟨by omega, by omega, by norm_num⟩ ⟨by omega, by omega, by norm_num⟩
    ⟨by omega, by omega, by norm_num⟩ ⟨by omega, by omega, by norm_num⟩

/-- Table 1, Row 8 (`main.tex:747`): `(30, 650)` is a `2 × 2` invisible block for `2x^2 + 3x`. -/
theorem table1_row8_invisibleBlock : IsInvisibleBlock (quadraticPoly 2 3) 2 30 650 :=
  isInvisibleBlock_quadraticPoly_two_of_witnesses 9 6 14 5 (by omega) (by omega) (by omega)
    ⟨by omega, by omega, by norm_num⟩ ⟨by omega, by omega, by norm_num⟩
    ⟨by omega, by omega, by norm_num⟩ ⟨by omega, by omega, by norm_num⟩

/-- Table 1, Row 9 (`main.tex:748`): `(20, 4250)` is a `2 × 2` invisible block for `3x^2 + 5x`. -/
theorem table1_row9_invisibleBlock : IsInvisibleBlock (quadraticPoly 3 5) 2 20 4250 :=
  isInvisibleBlock_quadraticPoly_two_of_witnesses 7 5 3 17 (by omega) (by omega) (by omega)
    ⟨by omega, by omega, by norm_num⟩ ⟨by omega, by omega, by norm_num⟩
    ⟨by omega, by omega, by norm_num⟩ ⟨by omega, by omega, by norm_num⟩

/-- Table 1, Row 10 (`main.tex:749`): `(13, 195)` is a `2 × 2` invisible block for `4x^2 + 4x`. -/
theorem table1_row10_invisibleBlock : IsInvisibleBlock (quadraticPoly 4 4) 2 13 195 :=
  isInvisibleBlock_quadraticPoly_two_of_witnesses 6 12 6 5 (by omega) (by omega) (by omega)
    ⟨by omega, by omega, by norm_num⟩ ⟨by omega, by omega, by norm_num⟩
    ⟨by omega, by omega, by norm_num⟩ ⟨by omega, by omega, by norm_num⟩

/-- Table 1, Row 15 (`main.tex:754`): `(13, 195)` is a `2 × 2` invisible block for
`12x^2 + 12x`. -/
theorem table1_row15_invisibleBlock : IsInvisibleBlock (quadraticPoly 12 12) 2 13 195 :=
  isInvisibleBlock_quadraticPoly_two_of_witnesses 6 12 6 5 (by omega) (by omega) (by omega)
    ⟨by omega, by omega, by norm_num⟩ ⟨by omega, by omega, by norm_num⟩
    ⟨by omega, by omega, by norm_num⟩ ⟨by omega, by omega, by norm_num⟩

/-- Summary theorem verifying all 10 valid `2 × 2` invisible blocks reported in Table 1
(`main.tex:740–754`). -/
theorem table1_valid_blocks :
    IsInvisibleBlock (quadraticPoly 1 1) 2 13 195 ∧
      IsInvisibleBlock (quadraticPoly 2 5) 2 14 825 ∧
      IsInvisibleBlock (quadraticPoly 3 2) 2 25 1000 ∧
      IsInvisibleBlock (quadraticPoly 5 1) 2 147 1196 ∧
      IsInvisibleBlock (quadraticPoly 7 5) 2 15 4575 ∧
      IsInvisibleBlock (quadraticPoly 2 7) 2 69 1449 ∧
      IsInvisibleBlock (quadraticPoly 2 3) 2 30 650 ∧
      IsInvisibleBlock (quadraticPoly 3 5) 2 20 4250 ∧
      IsInvisibleBlock (quadraticPoly 4 4) 2 13 195 ∧
      IsInvisibleBlock (quadraticPoly 12 12) 2 13 195 :=
  ⟨table1_row1_invisibleBlock, table1_row2_invisibleBlock, table1_row3_invisibleBlock,
   table1_row4_invisibleBlock, table1_row5_invisibleBlock, table1_row6_invisibleBlock,
   table1_row8_invisibleBlock, table1_row9_invisibleBlock, table1_row10_invisibleBlock,
   table1_row15_invisibleBlock⟩

private lemma isVisiblePoint_quadraticPoly_eval (A B a b : ℕ) :
    isVisiblePoint (quadraticPoly A B) a b =
      decide (0 < a ∧ 0 < b ∧
        ∀ t ∈ Finset.Ico 1 a, ¬ ((A * a ^ 2 + B * a) ∣ b * (A * t ^ 2 + B * t))) := by
  rw [isVisiblePoint_def]
  simp only [quadraticPoly_eval]

/-- Table 1, Row 11 counterexample (`main.tex:750`): `(116, 760)` is visible for `x^2 + 18x`. -/
theorem table1_row11_visible_point : IsPolyVisible (quadraticPoly 1 18) 116 760 := by
  rw [← isVisiblePoint_eq_true_iff (quadraticPoly_ne_zero_of_left_pos 18 Nat.one_pos),
    isVisiblePoint_quadraticPoly_eval]
  decide

/-- Table 1, Row 11 refutation (`main.tex:750`): `(116, 759)` is not a `2 × 2` invisible block
for `x^2 + 18x`. -/
theorem table1_row11_not_invisibleBlock :
    ¬ IsInvisibleBlock (quadraticPoly 1 18) 2 116 759 := by
  intro hblock
  have hnot : ¬ IsPolyVisible (quadraticPoly 1 18) 116 760 := by
    simpa using hblock.2.2 0 (by omega) 1 (by omega)
  exact hnot table1_row11_visible_point

/-- Table 1, Row 12 counterexample (`main.tex:751`): `(23, 441)` is visible for `x^2 + 14x`. -/
theorem table1_row12_visible_point : IsPolyVisible (quadraticPoly 1 14) 23 441 := by
  rw [← isVisiblePoint_eq_true_iff (quadraticPoly_ne_zero_of_left_pos 14 Nat.one_pos),
    isVisiblePoint_quadraticPoly_eval]
  decide

/-- Table 1, Row 12 refutation (`main.tex:751`): `(23, 440)` is not a `2 × 2` invisible block
for `x^2 + 14x`. -/
theorem table1_row12_not_invisibleBlock :
    ¬ IsInvisibleBlock (quadraticPoly 1 14) 2 23 440 := by
  intro hblock
  have hnot : ¬ IsPolyVisible (quadraticPoly 1 14) 23 441 := by
    simpa using hblock.2.2 0 (by omega) 1 (by omega)
  exact hnot table1_row12_visible_point

end Table1Verification

end Papers.arxiv_2601_15877
