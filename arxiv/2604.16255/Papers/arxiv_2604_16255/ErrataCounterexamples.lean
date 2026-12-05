/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radford Green, Cornell Holmes, Mee Seong
   Im, "Multisymmetric functions on eventually constant cyclic graphs", arXiv:2604.16255,
   https://arxiv.org/abs/2604.16255. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_16255.EventuallyConstant
public import Papers.arxiv_2604_16255.EventuallyCyclic
public import TauCeti.RepresentationTheory.ClassicalGroups.ExteriorPower
public import TauCeti.RepresentationTheory.ClassicalGroups.TensorPower.Basic
public import TauCeti.RepresentationTheory.RepresentationRing.Basic
public import PaperLib.RepresentationTheory.Tensor.ExternalPi

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Counterexamples to Compiled Source Discrepancies and Joint Standing-Hypothesis Witness

Standard-Lean-axioms counterexamples refuting all five verified Case-1 typos and index swaps in
`arXiv:2604.16255` with all standing hypotheses (`k ≥ 1`, `N ≥ 1`, `N + 1 ≤ |X i|`) intact,
plus a joint non-vacuity witness (`k = 3`, `N = 2`, `n = (3, 4, 3)`).

## Main declarations

- `Papers.arxiv_2604_16255.literalLaplacianL597`, `literalLaplacianL597_def`,
  `literalLaplacianL597_apply`, `literalLaplacianL597_eq_outLaplacianMatrix_of_two_le`,
  `erratum_laplacian_diag_k1`, `not_matrixTree_literalLaplacianL597`
- `erratum_ecn_geometric_factor_inside_prod`,
  `not_card_eventuallyNCyclicSet_geometric_inside_prod`
- `erratum_example_k2_swapped_exponents`, `not_ecNPoly_k2_swapped_exponents`,
  `not_card_ecN_k2_swapped_exponents`
- `erratum_example_k2_rep_theory`, `erratum_example_k3_rep_theory`,
  `not_ecNPoly_k2_rep_theory_literal`, `not_ecNPoly_k3_rep_theory_literal`
- `erratum_example_k3_unshifted_exponents`, `not_ecNPoly_k3_unshifted_exponents`,
  `not_card_ecN_k3_unshifted_exponents`
- `joint_standing_hypotheses_witness`

## Source correspondence & errata

`main.tex` (`arXiv:2604.16255`): `L597`/`L609`,
`L1278–1281`/`L1445`, `L1392`/`L1407`, `L1394–1400`/`L1425–1438`, and `L1422`/`L1446`. All five
are Case-1 discrepancies repaired in `MatrixTreeCalc.lean`, `EventuallyCyclic.lean`, and
`RepTheory.lean`.
-/

public section

open scoped BigOperators Nat
open TauCeti

namespace Papers.arxiv_2604_16255

section Erratum1Laplacian

/-- Literal piecewise directed Laplacian formula from `Entries of L` (`main.tex:597`), omitting
the self-loop subtraction `-w v` on the diagonal when `k = 1`. -/
def literalLaplacianL597 {k : ℕ} [NeZero k] (X : Fin k → Type*)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {R : Type*} [CommRing R]
    (w : (Σ i : Fin k, X i) → R) : Matrix (Σ i : Fin k, X i) (Σ i : Fin k, X i) R :=
  Matrix.of fun u v ↦
    if u = v then ∑ x : X (u.1 + 1), w ⟨u.1 + 1, x⟩ else if v.1 = u.1 + 1 then -w v else 0

/-- Definitional expansion of `literalLaplacianL597`. -/
theorem literalLaplacianL597_def {k : ℕ} [NeZero k] (X : Fin k → Type*)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {R : Type*} [CommRing R]
    (w : (Σ i : Fin k, X i) → R) :
    literalLaplacianL597 X w = Matrix.of fun u v ↦
      if u = v then ∑ x : X (u.1 + 1), w ⟨u.1 + 1, x⟩
      else if v.1 = u.1 + 1 then -w v else 0 := by rfl

/-- Entrywise evaluation of `literalLaplacianL597`. -/
@[simp]
theorem literalLaplacianL597_apply {k : ℕ} [NeZero k] (X : Fin k → Type*)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {R : Type*} [CommRing R]
    (w : (Σ i : Fin k, X i) → R) (u v : Σ i : Fin k, X i) :
    literalLaplacianL597 X w u v =
      if u = v then ∑ x : X (u.1 + 1), w ⟨u.1 + 1, x⟩
      else if v.1 = u.1 + 1 then -w v else 0 := by rfl

/-- For `2 ≤ k`, `literalLaplacianL597` agrees identically with
`(cyclicDigraph X).outLaplacianMatrix`. -/
theorem literalLaplacianL597_eq_outLaplacianMatrix_of_two_le {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    (X : Fin k → Type*) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {R : Type*} [CommRing R]
    (w : (Σ i : Fin k, X i) → R) :
    literalLaplacianL597 X w =
      (cyclicDigraph X).outLaplacianMatrix (fun e ↦ w ((cyclicDigraph X).tgt e)) := by
  ext u v; rw [literalLaplacianL597_apply, outLaplacianMatrix_cyclicDigraph_apply_of_two_le hk]

/-- **Erratum 1 (`main.tex:597` vs `main.tex:609`)**: at `k = 1`, `n_0 = 2`, `U = {⟨0, 0⟩}`,
`literalLaplacianL597` has diagonal entry `x_{0,0} + x_{0,1}` at `(⟨0, 1⟩, ⟨0, 1⟩)` instead of
the true `outLaplacianMatrix` entry `x_{0,0}`, and its principal minor equals `x_{0,0} + x_{0,1}`
rather than the rooted forest weight `x_{0,0}`. -/
theorem erratum_laplacian_diag_k1 :
    let X : Fin 1 → Type := fun _ ↦ Fin 2
    let U : Finset (Σ i : Fin 1, X i) := {⟨0, 0⟩}
    let w : (Σ i : Fin 1, X i) → MvPolynomial (Σ i : Fin 1, X i) ℤ := MvPolynomial.X
    let v : Σ i : Fin 1, X i := ⟨0, 1⟩
    IsNChoiceSet 1 U ∧ (∀ i : Fin 1, 2 ≤ Fintype.card (X i)) ∧
      literalLaplacianL597 X w v v = MvPolynomial.X ⟨0, 0⟩ + MvPolynomial.X ⟨0, 1⟩ ∧
      literalLaplacianL597 X w v v = compEsymm X 0 ℤ 1 ∧
      (cyclicDigraph X).outLaplacianMatrix (fun e ↦ w ((cyclicDigraph X).tgt e)) v v =
        MvPolynomial.X ⟨0, 0⟩ ∧
      literalLaplacianL597 X w v v ≠
        (cyclicDigraph X).outLaplacianMatrix (fun e ↦ w ((cyclicDigraph X).tgt e)) v v ∧
      ((literalLaplacianL597 X w).submatrix
        (Subtype.val : {p : Σ i : Fin 1, X i // p ∉ U} → Σ i : Fin 1, X i)
        (Subtype.val : {p : Σ i : Fin 1, X i // p ∉ U} → Σ i : Fin 1, X i)).det =
          compEsymm X 0 ℤ 1 ∧
      ∑ F ∈ rootedForestsOn X U, digraphWeight X w F = MvPolynomial.X ⟨0, 0⟩ ∧
      ((literalLaplacianL597 X w).submatrix
        (Subtype.val : {p : Σ i : Fin 1, X i // p ∉ U} → Σ i : Fin 1, X i)
        (Subtype.val : {p : Σ i : Fin 1, X i // p ∉ U} → Σ i : Fin 1, X i)).det ≠
          ∑ F ∈ rootedForestsOn X U, digraphWeight X w F := by
  intro X U w v
  have hU : IsNChoiceSet 1 U := (isNChoiceSet_def 1 U).mpr fun i ↦ by
    obtain rfl : i = 0 := Subsingleton.elim i 0
    have hslice : compSlice U 0 = ({0} : Finset (Fin 2)) := by ext x; simp [U, mem_compSlice]
    rw [hslice, Finset.card_singleton]
  have hcard : ∀ i : Fin 1, 2 ≤ Fintype.card (X i) := fun _ ↦ by dsimp [X]; rw [Fintype.card_fin]
  have he1 : compEsymm X 0 ℤ 1 = MvPolynomial.X ⟨0, 0⟩ + MvPolynomial.X ⟨0, 1⟩ := by
    rw [compEsymm_one, Fin.sum_univ_two]
  have hlit : literalLaplacianL597 X w v v = compEsymm X 0 ℤ 1 := by
    rw [literalLaplacianL597_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      compEsymm_one, Subsingleton.elim (v.1 + 1) 0]
  have hlit_sum := hlit.trans he1
  have htrue : (cyclicDigraph X).outLaplacianMatrix (fun e ↦ w ((cyclicDigraph X).tgt e)) v v =
      MvPolynomial.X ⟨0, 0⟩ := by
    rw [outLaplacianMatrix_cyclicDigraph_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      ite_eq_left_iff.mpr (fun h ↦ absurd (Subsingleton.elim v.1 (v.1 + 1)) h),
      Subsingleton.elim (v.1 + 1) 0]
    change (∑ x : Fin 2, (MvPolynomial.X ⟨0, x⟩ : MvPolynomial (Σ i : Fin 1, X i) ℤ)) -
      MvPolynomial.X (⟨0, 1⟩ : Σ i : Fin 1, X i) = MvPolynomial.X (⟨0, 0⟩ : Σ i : Fin 1, X i)
    rw [Fin.sum_univ_two]; simp
  have hne_entry : literalLaplacianL597 X w v v ≠
      (cyclicDigraph X).outLaplacianMatrix (fun e ↦ w ((cyclicDigraph X).tgt e)) v v := by
    intro heq; rw [hlit_sum, htrue] at heq
    have hev := congrArg (MvPolynomial.eval (fun _ ↦ (1 : ℤ))) heq; simp at hev
  let _ : Unique {p : Σ i : Fin 1, X i // p ∉ U} :=
    { default := ⟨v, by simp [U, v]⟩
      uniq := fun ⟨⟨i, x⟩, hx⟩ ↦ by
        fin_cases i; fin_cases x
        · exact absurd (by simp [U]) hx
        · rfl }
  refine ⟨hU, hcard, hlit_sum, hlit, htrue, hne_entry, ?_, ?_, ?_⟩
  · rw [Matrix.det_unique]; exact hlit
  · rw [sum_digraphWeight_rootedForestsOn_eq_det, Matrix.det_unique]; exact htrue
  · rw [Matrix.det_unique, sum_digraphWeight_rootedForestsOn_eq_det, Matrix.det_unique]
    exact hne_entry

/-- Universal negation of `Matrix tree theorem` (`main.tex:609`) paired with
`literalLaplacianL597` (`main.tex:597`) under all standing hypotheses. -/
theorem not_matrixTree_literalLaplacianL597 :
    ¬ ∀ (k : ℕ) [NeZero k] (X : Fin k → Type) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
        (N : ℕ), 0 < N → (∀ i : Fin k, N + 1 ≤ Fintype.card (X i)) →
      ∀ (U : Finset (Σ i : Fin k, X i)), IsNChoiceSet N U →
        ∑ F ∈ rootedForestsOn X U,
            digraphWeight X (MvPolynomial.X : (Σ i : Fin k, X i) →
              MvPolynomial (Σ i : Fin k, X i) ℤ) F =
          ((literalLaplacianL597 X (MvPolynomial.X : (Σ i : Fin k, X i) →
              MvPolynomial (Σ i : Fin k, X i) ℤ)).submatrix
            (Subtype.val : {p : Σ i : Fin k, X i // p ∉ U} → Σ i : Fin k, X i)
            (Subtype.val : {p : Σ i : Fin k, X i // p ∉ U} → Σ i : Fin k, X i)).det := by
  intro h
  obtain ⟨hU, hcard, -, -, -, -, -, -, hne⟩ := erratum_laplacian_diag_k1
  have h0 := h 1 (fun _ ↦ Fin 2) 1 Nat.one_pos hcard {⟨0, 0⟩} hU
  exact hne (by convert h0.symm)

end Erratum1Laplacian

section Erratum2GeometricProd

/-- **Erratum 2 (`main.tex:1278–1281` and `main.tex:1445`)**: placing `(N!)^k / N` inside
`∏ i : Fin k` raises it to the `k`-th power; at `k = 2`, `N = 2`, `X = fun _ ↦ Fin 3`
(`N + 1 ≤ 3`), the literal formula evaluates to `288` whereas `(eventuallyNCyclicSet X 2).card`
equals `144`. -/
theorem erratum_ecn_geometric_factor_inside_prod :
    let X : Fin 2 → Type := fun _ ↦ Fin 3
    let N : ℕ := 2
    0 < N ∧ (∀ i : Fin 2, N + 1 ≤ Fintype.card (X i)) ∧
      (∏ i : Fin 2, ((Fintype.card (X i)).choose N : ℤ) * (((N ! : ℤ) ^ 2 / (N : ℤ)) *
          (Fintype.card (X i) : ℤ) ^ (Fintype.card (X (i - 1)) - (N + 1)))) *
        (∏ j : Fin 2, (Fintype.card (X j) : ℤ) -
          ∏ j : Fin 2, ((Fintype.card (X j) : ℤ) - N)) = 288 ∧
      ((eventuallyNCyclicSet X N).card : ℤ) = 144 ∧
      (∏ i : Fin 2, ((Fintype.card (X i)).choose N : ℤ) * (((N ! : ℤ) ^ 2 / (N : ℤ)) *
          (Fintype.card (X i) : ℤ) ^ (Fintype.card (X (i - 1)) - (N + 1)))) *
        (∏ j : Fin 2, (Fintype.card (X j) : ℤ) -
          ∏ j : Fin 2, ((Fintype.card (X j) : ℤ) - N)) ≠
        ((eventuallyNCyclicSet X N).card : ℤ) := by
  intro X N
  have hN : 0 < N := by decide
  have hcard : ∀ i : Fin 2, N + 1 ≤ Fintype.card (X i) := fun _ ↦ by
    dsimp [X]; rw [Fintype.card_fin]
  have htrue : ((eventuallyNCyclicSet X N).card : ℤ) = 144 := by
    rw [card_eventuallyNCyclicSet_geometric X hN hcard]; simp [X, N]
  refine ⟨hN, hcard, by simp [X, N], htrue, ?_⟩
  simp [X, N, htrue]

/-- Universal negation of literal `ECN geometric form` (`main.tex:1278–1281`) with `(N!)^k / N`
inside the component product. -/
theorem not_card_eventuallyNCyclicSet_geometric_inside_prod :
    ¬ ∀ (k : ℕ) [NeZero k] (X : Fin k → Type) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
        (N : ℕ), 0 < N → (∀ i : Fin k, N + 1 ≤ Fintype.card (X i)) →
      ((eventuallyNCyclicSet X N).card : ℤ) =
        (∏ i : Fin k, ((Fintype.card (X i)).choose N : ℤ) * (((N ! : ℤ) ^ k / (N : ℤ)) *
            (Fintype.card (X i) : ℤ) ^ (Fintype.card (X (i - 1)) - (N + 1)))) *
          (∏ j : Fin k, (Fintype.card (X j) : ℤ) -
            ∏ j : Fin k, ((Fintype.card (X j) : ℤ) - N)) := by
  intro h; obtain ⟨hN, hcard, _, _, hne⟩ := erratum_ecn_geometric_factor_inside_prod
  exact hne (h 2 (fun _ ↦ Fin 3) 2 hN hcard).symm

end Erratum2GeometricProd

section Erratum3ExampleK2

/-- **Erratum 3 (`main.tex:1392` and `main.tex:1407`)**: the `k = 2` example swaps the exponents
`n_1 - (N + 1)` and `n_2 - (N + 1)`. At `N = 1` and `n = (2, 3)` (`N + 1 ≤ n_i`), both the
literal `L1407` cardinality formula and the literal `L1392` polynomial evaluated at all `1`s give
`72`, whereas `#EC(1) = 48`. -/
theorem erratum_example_k2_swapped_exponents :
    let X : Fin 2 → Type := fun i ↦ Fin (![2, 3] i)
    let N : ℕ := 1
    let n0 : ℕ := Fintype.card (X 0)
    let n1 : ℕ := Fintype.card (X 1)
    let litPoly : MvPolynomial (Σ l : Fin 2, X l) ℤ :=
      ((↑((N ! : ℤ) ^ 2 / (N : ℤ)) : MvPolynomial (Σ l, X l) ℤ) *
        (compEsymm X 0 ℤ 1 ^ (n0 - (N + 1)) * compEsymm X 1 ℤ 1 ^ (n1 - (N + 1)))) *
        (compEsymm X 0 ℤ 1 * compEsymm X 0 ℤ N * (compEsymm X 1 ℤ 1 * compEsymm X 1 ℤ N) -
          ((N : ℤ) + 1) ^ 2 * (compEsymm X 0 ℤ (N + 1) * compEsymm X 1 ℤ (N + 1)))
    let litCard : ℤ :=
      (n0.choose N : ℤ) * (n1.choose N : ℤ) * ((N ! : ℤ) ^ 2 / (N : ℤ)) *
        ((n0 : ℤ) ^ (n0 - (N + 1)) * (n1 : ℤ) ^ (n1 - (N + 1))) *
        ((n0 : ℤ) * (n1 : ℤ) - ((n0 : ℤ) - N) * ((n1 : ℤ) - N))
    0 < N ∧ (∀ i : Fin 2, N + 1 ≤ Fintype.card (X i)) ∧
      litCard = 72 ∧ MvPolynomial.eval (fun _ ↦ (1 : ℤ)) litPoly = 72 ∧
      ((eventuallyNCyclicSet X N).card : ℤ) = 48 ∧
      litCard ≠ ((eventuallyNCyclicSet X N).card : ℤ) ∧ litPoly ≠ ecNPoly X N := by
  intro X N n0 n1 litPoly litCard
  have hN : 0 < N := by decide
  have hc : ∀ i : Fin 2, Fintype.card (X i) = ![2, 3] i := fun i ↦ by
    dsimp [X]; rw [Fintype.card_fin]
  have hcard : ∀ i : Fin 2, N + 1 ≤ Fintype.card (X i) := fun i ↦ by
    rw [hc i]; fin_cases i <;> decide
  have hlitCard : litCard = 72 := by dsimp only [litCard, n0, n1]; rw [hc 0, hc 1]; norm_num [N]
  have hlitPoly : MvPolynomial.eval (fun _ ↦ (1 : ℤ)) litPoly = 72 := by
    dsimp only [litPoly, n0, n1]
    simp only [map_mul, map_sub, map_pow, map_intCast, map_add, map_one, Int.cast_id,
      eval_compEsymm_one]
    rw [hc 0, hc 1]; norm_num [N]
  have htrue : ((eventuallyNCyclicSet X N).card : ℤ) = 48 := by
    rw [card_ecN_k2 X hN (hcard 0) (hcard 1), hc 0, hc 1]; norm_num [N]
  refine ⟨hN, hcard, hlitCard, hlitPoly, htrue, by rw [hlitCard, htrue]; decide, fun h ↦ ?_⟩
  have hev := congrArg (MvPolynomial.eval (fun _ ↦ (1 : ℤ))) h
  rw [hlitPoly, eval_ecNPoly_one, htrue] at hev
  exact (by decide : (72 : ℤ) ≠ 48) hev

/-- Universal negation of the literal `k = 2` polynomial formula (`main.tex:1392`) with swapped
exponents. -/
theorem not_ecNPoly_k2_swapped_exponents :
    ¬ ∀ (X : Fin 2 → Type) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] (N : ℕ),
        0 < N → (∀ i : Fin 2, N + 1 ≤ Fintype.card (X i)) →
      ecNPoly X N =
        ((↑((N ! : ℤ) ^ 2 / (N : ℤ)) : MvPolynomial (Σ l, X l) ℤ) *
          (compEsymm X 0 ℤ 1 ^ (Fintype.card (X 0) - (N + 1)) *
            compEsymm X 1 ℤ 1 ^ (Fintype.card (X 1) - (N + 1)))) *
          (compEsymm X 0 ℤ 1 * compEsymm X 0 ℤ N * (compEsymm X 1 ℤ 1 * compEsymm X 1 ℤ N) -
            ((N : ℤ) + 1) ^ 2 * (compEsymm X 0 ℤ (N + 1) * compEsymm X 1 ℤ (N + 1))) := by
  intro h; obtain ⟨hN, hcard, -, -, -, -, hne⟩ := erratum_example_k2_swapped_exponents
  exact hne (h (fun i ↦ Fin (![2, 3] i)) 1 hN hcard).symm

/-- Universal negation of the literal `k = 2` cardinality formula (`main.tex:1407`) with swapped
exponents. -/
theorem not_card_ecN_k2_swapped_exponents :
    ¬ ∀ (X : Fin 2 → Type) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] (N : ℕ),
        0 < N → (∀ i : Fin 2, N + 1 ≤ Fintype.card (X i)) →
      ((eventuallyNCyclicSet X N).card : ℤ) =
        ((Fintype.card (X 0)).choose N : ℤ) * ((Fintype.card (X 1)).choose N : ℤ) *
          ((N ! : ℤ) ^ 2 / (N : ℤ)) *
          ((Fintype.card (X 0) : ℤ) ^ (Fintype.card (X 0) - (N + 1)) *
            (Fintype.card (X 1) : ℤ) ^ (Fintype.card (X 1) - (N + 1))) *
          ((Fintype.card (X 0) : ℤ) * (Fintype.card (X 1) : ℤ) -
            ((Fintype.card (X 0) : ℤ) - N) * ((Fintype.card (X 1) : ℤ) - N)) := by
  intro h; obtain ⟨hN, hcard, _, _, _, hne, _⟩ := erratum_example_k2_swapped_exponents
  exact hne (h (fun i ↦ Fin (![2, 3] i)) 1 hN hcard).symm

end Erratum3ExampleK2

section Erratum4RepTheory

private lemma char_externalPiTensor_one {k : ℕ} {G : Fin k → Type}
    [∀ i, Group (G i)] (V : ∀ i : Fin k, FDRep ℂ (G i)) :
    (FDRep.externalPiTensor V).character (1 : ∀ i : Fin k, G i) =
      ∏ i : Fin k, (V i).character (1 : G i) := by
  rw [← FDRep.character_ρ, Representation.char_iso (FDRep.externalPiTensorEquiv V),
    Representation.char_externalPiTensor]; rfl

private lemma char_tensorPowerFDRep_one (n d : ℕ) :
    (tensorPowerFDRep ℂ n d).character (1 : GL (Fin n) ℂ) = (n : ℂ) ^ d := by
  rw [char_tensorPowerFDRep]; simp

private lemma char_extPowerFDRep_one (n d : ℕ) :
    (extPowerFDRep ℂ n d).character (1 : GL (Fin n) ℂ) = (n.choose d : ℂ) := by
  rw [FDRep.character_of, ← map_one (diagGL (k := ℂ) (ι := Fin n)), char_extPowerRep_diagonal]
  simp [MvPolynomial.esymm, Finset.card_powersetCard]

private lemma literalRepChar_eval_one {k : ℕ} [NeZero k] (n : Fin k → ℕ) (N : ℕ) :
    let G := ∀ i : Fin k, GL (Fin (n i)) ℂ
    ((N ! : ℂ) ^ (k - 1) * ((N - 1)! : ℂ)) *
        repRingCharacter ℂ G
          (SplitK0.of (FDRep.externalPiTensor fun i ↦
              tensorPowerFDRep ℂ (n i) (n (i - 1) - (N + 1))) *
            (SplitK0.of (FDRep.externalPiTensor fun i ↦ tensorPowerFDRep ℂ (n i) N) -
              ((N + 1) ^ k : ℕ) •
                SplitK0.of (FDRep.externalPiTensor fun i ↦ extPowerFDRep ℂ (n i) (N + 1)))) 1 =
      ((N ! : ℂ) ^ (k - 1) * ((N - 1)! : ℂ)) *
        ((∏ i : Fin k, (n i : ℂ) ^ (n (i - 1) - (N + 1))) *
          ((∏ i : Fin k, (n i : ℂ) ^ N) -
            (((N + 1) ^ k : ℕ) : ℂ) * ∏ i : Fin k, ((n i).choose (N + 1) : ℂ))) := by
  intro G
  simp only [map_mul, map_sub, map_natCast, repRingCharacter_of, Pi.mul_apply, Pi.sub_apply,
    Pi.natCast_apply, nsmul_eq_mul]
  rw [char_externalPiTensor_one, char_externalPiTensor_one, char_externalPiTensor_one]
  simp_rw [char_tensorPowerFDRep_one, char_extPowerFDRep_one]

private lemma eval_map_intCast_ecNPoly_one {k : ℕ} [NeZero k] (n : Fin k → ℕ) (N : ℕ) :
    MvPolynomial.eval (fun _ : Σ i : Fin k, Fin (n i) ↦ (1 : ℂ))
        (MvPolynomial.map (Int.castRingHom ℂ) (ecNPoly (fun i : Fin k ↦ Fin (n i)) N)) =
      ((eventuallyNCyclicSet (fun i : Fin k ↦ Fin (n i)) N).card : ℂ) := by
  have h : MvPolynomial.eval (fun _ : Σ i : Fin k, Fin (n i) ↦ (1 : ℂ))
      (MvPolynomial.map (Int.castRingHom ℂ) (ecNPoly (fun i : Fin k ↦ Fin (n i)) N)) =
      Int.castRingHom ℂ
        (MvPolynomial.eval (fun _ ↦ (1 : ℤ)) (ecNPoly (fun i : Fin k ↦ Fin (n i)) N)) := by
    rw [MvPolynomial.eval_map, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom]
    simpa only [RingHom.comp_id, map_one] using
      (MvPolynomial.hom_eval₂ (ecNPoly (fun i : Fin k ↦ Fin (n i)) N)
        (RingHom.id ℤ) (Int.castRingHom ℂ) (fun _ ↦ (1 : ℤ))).symm
  rw [h, eval_ecNPoly_one]; simp

/-- **Erratum 4 (`main.tex:1394–1400`, `k = 2`)**: even after fixing `(n!)` to `(N!)`, writing
`V_1^{\otimes N} \otimes V_2^{\otimes N}` instead of `(V_1 \otimes \Lambda^N V_1) \otimes
(V_2 \otimes \Lambda^N V_2)` causes the literal character expression at `k = 2`, `N = 1`,
`n = (2, 2)` and `1` (`diagGL (fun _ _ ↦ 1)`) to evaluate to `0`, whereas `#EC(1) = 12`. -/
theorem erratum_example_k2_rep_theory :
    let n : Fin 2 → ℕ := ![2, 2]
    let N : ℕ := 1
    let X : Fin 2 → Type := fun i ↦ Fin (n i)
    let G := ∀ i : Fin 2, GL (Fin (n i)) ℂ
    let g1 : G := fun i ↦ diagGL (fun _ : Fin (n i) ↦ (1 : ℂˣ))
    let litVal : ℂ :=
      ((N ! : ℂ) ^ (2 - 1) * ((N - 1)! : ℂ)) *
        repRingCharacter ℂ G
          (SplitK0.of (FDRep.externalPiTensor fun i ↦
              tensorPowerFDRep ℂ (n i) (n (i - 1) - (N + 1))) *
            (SplitK0.of (FDRep.externalPiTensor fun i ↦ tensorPowerFDRep ℂ (n i) N) -
              ((N + 1) ^ 2 : ℕ) •
                SplitK0.of (FDRep.externalPiTensor fun i ↦ extPowerFDRep ℂ (n i) (N + 1)))) g1
    0 < N ∧ (∀ i : Fin 2, N + 1 ≤ Fintype.card (X i)) ∧
      litVal = 0 ∧ ((eventuallyNCyclicSet X N).card : ℂ) = 12 ∧
      litVal ≠ ((eventuallyNCyclicSet X N).card : ℂ) := by
  intro n N X G g1 litVal
  have hg1 : g1 = (1 : G) := funext fun i ↦ map_one (diagGL (k := ℂ) (ι := Fin (n i)))
  have hN : 0 < N := by decide
  have hc : ∀ i : Fin 2, Fintype.card (X i) = 2 := fun i ↦ by
    dsimp [X]; rw [Fintype.card_fin]; fin_cases i <;> rfl
  have hcard : ∀ i : Fin 2, N + 1 ≤ Fintype.card (X i) := fun i ↦ by rw [hc i]
  have hlit : litVal = 0 := by
    dsimp only [litVal]; rw [hg1, literalRepChar_eval_one]; simp [n, N]; norm_num
  have htrue : ((eventuallyNCyclicSet X N).card : ℂ) = 12 := by
    exact_mod_cast (by rw [card_ecN_k2 X hN (hcard 0) (hcard 1), hc 0, hc 1]; norm_num [N] :
      ((eventuallyNCyclicSet X N).card : ℤ) = 12)
  refine ⟨hN, hcard, hlit, htrue, by rw [hlit, htrue]; norm_num⟩

/-- **Erratum 4 (`main.tex:1425–1438`, `k = 3`)**: even after fixing `(n!)` to `(N!)`, writing
`V_1^{\otimes N} \otimes V_2^{\otimes N} \otimes V_3^{\otimes N}` instead of
`\bigotimes_{i=1}^3 (V_i \otimes \Lambda^N V_i)` causes the literal character expression at
`k = 3`, `N = 1`, `n = (2, 2, 2)` and `1` to evaluate to `0`, whereas `#EC(1) = 56`. -/
theorem erratum_example_k3_rep_theory :
    let n : Fin 3 → ℕ := ![2, 2, 2]
    let N : ℕ := 1
    let X : Fin 3 → Type := fun i ↦ Fin (n i)
    let G := ∀ i : Fin 3, GL (Fin (n i)) ℂ
    let g1 : G := fun i ↦ diagGL (fun _ : Fin (n i) ↦ (1 : ℂˣ))
    let litVal : ℂ :=
      ((N ! : ℂ) ^ (3 - 1) * ((N - 1)! : ℂ)) *
        repRingCharacter ℂ G
          (SplitK0.of (FDRep.externalPiTensor fun i ↦
              tensorPowerFDRep ℂ (n i) (n (i - 1) - (N + 1))) *
            (SplitK0.of (FDRep.externalPiTensor fun i ↦ tensorPowerFDRep ℂ (n i) N) -
              ((N + 1) ^ 3 : ℕ) •
                SplitK0.of (FDRep.externalPiTensor fun i ↦ extPowerFDRep ℂ (n i) (N + 1)))) g1
    0 < N ∧ (∀ i : Fin 3, N + 1 ≤ Fintype.card (X i)) ∧
      litVal = 0 ∧ ((eventuallyNCyclicSet X N).card : ℂ) = 56 ∧
      litVal ≠ ((eventuallyNCyclicSet X N).card : ℂ) := by
  intro n N X G g1 litVal
  have hg1 : g1 = (1 : G) := funext fun i ↦ map_one (diagGL (k := ℂ) (ι := Fin (n i)))
  have hN : 0 < N := by decide
  have hc : ∀ i : Fin 3, Fintype.card (X i) = 2 := fun i ↦ by
    dsimp [X]; rw [Fintype.card_fin]; fin_cases i <;> rfl
  have hcard : ∀ i : Fin 3, N + 1 ≤ Fintype.card (X i) := fun i ↦ by rw [hc i]
  have hlit : litVal = 0 := by
    dsimp only [litVal]; rw [hg1, literalRepChar_eval_one]
    simp [n, N, Fin.prod_univ_three]; norm_num
  have htrue : ((eventuallyNCyclicSet X N).card : ℂ) = 56 := by
    exact_mod_cast (by rw [card_ecN_k3 X hN hcard]; simp_rw [hc]; norm_num [N] :
      ((eventuallyNCyclicSet X N).card : ℤ) = 56)
  refine ⟨hN, hcard, hlit, htrue, by rw [hlit, htrue]; norm_num⟩

/-- Universal negation of the literal `k = 2` representation-ring character formula
(`main.tex:1394–1400`, even after fixing `(n!)` to `(N!)`). -/
theorem not_ecNPoly_k2_rep_theory_literal :
    ¬ ∀ (n : Fin 2 → ℕ) (N : ℕ), 0 < N → (∀ i : Fin 2, N + 1 ≤ n i) →
      ∀ (t : ∀ i : Fin 2, Fin (n i) → ℂˣ),
        MvPolynomial.eval (fun p : Σ i : Fin 2, Fin (n i) ↦ (t p.1 p.2 : ℂ))
            (MvPolynomial.map (Int.castRingHom ℂ)
              (ecNPoly (fun i : Fin 2 ↦ Fin (n i)) N)) =
          ((N ! : ℂ) ^ (2 - 1) * ((N - 1)! : ℂ)) *
            repRingCharacter ℂ (∀ i : Fin 2, GL (Fin (n i)) ℂ)
              (SplitK0.of (FDRep.externalPiTensor fun i ↦
                  tensorPowerFDRep ℂ (n i) (n (i - 1) - (N + 1))) *
                (SplitK0.of (FDRep.externalPiTensor fun i ↦ tensorPowerFDRep ℂ (n i) N) -
                  ((N + 1) ^ 2 : ℕ) •
                    SplitK0.of (FDRep.externalPiTensor fun i ↦
                      extPowerFDRep ℂ (n i) (N + 1))))
              (fun i ↦ diagGL (t i)) := by
  intro h; obtain ⟨hN, hcard, _, _, hne⟩ := erratum_example_k2_rep_theory
  have h0 := h ![2, 2] 1 hN (fun i ↦ by simpa using hcard i) (fun _ _ ↦ 1)
  exact hne (h0.symm.trans (eval_map_intCast_ecNPoly_one ![2, 2] 1))

/-- Universal negation of the literal `k = 3` representation-ring character formula
(`main.tex:1425–1438`, even after fixing `(n!)` to `(N!)`). -/
theorem not_ecNPoly_k3_rep_theory_literal :
    ¬ ∀ (n : Fin 3 → ℕ) (N : ℕ), 0 < N → (∀ i : Fin 3, N + 1 ≤ n i) →
      ∀ (t : ∀ i : Fin 3, Fin (n i) → ℂˣ),
        MvPolynomial.eval (fun p : Σ i : Fin 3, Fin (n i) ↦ (t p.1 p.2 : ℂ))
            (MvPolynomial.map (Int.castRingHom ℂ)
              (ecNPoly (fun i : Fin 3 ↦ Fin (n i)) N)) =
          ((N ! : ℂ) ^ (3 - 1) * ((N - 1)! : ℂ)) *
            repRingCharacter ℂ (∀ i : Fin 3, GL (Fin (n i)) ℂ)
              (SplitK0.of (FDRep.externalPiTensor fun i ↦
                  tensorPowerFDRep ℂ (n i) (n (i - 1) - (N + 1))) *
                (SplitK0.of (FDRep.externalPiTensor fun i ↦ tensorPowerFDRep ℂ (n i) N) -
                  ((N + 1) ^ 3 : ℕ) •
                    SplitK0.of (FDRep.externalPiTensor fun i ↦
                      extPowerFDRep ℂ (n i) (N + 1))))
              (fun i ↦ diagGL (t i)) := by
  intro h; obtain ⟨hN, hcard, _, _, hne⟩ := erratum_example_k3_rep_theory
  have h0 := h ![2, 2, 2] 1 hN (fun i ↦ by simpa using hcard i) (fun _ _ ↦ 1)
  exact hne (h0.symm.trans (eval_map_intCast_ecNPoly_one ![2, 2, 2] 1))

end Erratum4RepTheory

section Erratum5ExampleK3

/-- **Erratum 5 (`main.tex:1422` and `main.tex:1446`)**: the `k = 3` example writes unshifted
exponents `n_i - (N + 1)` instead of `n_{i-1} - (N + 1)` (and `L1445` also places `(N!)^3 / N`
inside the product). At `N = 1`, `n = (2, 2, 3)` (`N + 1 ≤ n_i`), the literal `L1446` cardinality
expression (both as written and with `(N!)^3 / N` factored out) and the literal `L1422` polynomial
at all `1`s evaluate to `360`, whereas `#EC(1) = 240`. -/
theorem erratum_example_k3_unshifted_exponents :
    let X : Fin 3 → Type := fun i ↦ Fin (![2, 2, 3] i)
    let N : ℕ := 1
    let litPoly : MvPolynomial (Σ l : Fin 3, X l) ℤ :=
      ((↑((N ! : ℤ) ^ 3 / (N : ℤ)) : MvPolynomial (Σ l, X l) ℤ) *
        ∏ i : Fin 3, compEsymm X i ℤ 1 ^ (Fintype.card (X i) - (N + 1))) *
        (∏ j : Fin 3, compEsymm X j ℤ 1 * compEsymm X j ℤ N -
          ((N : ℤ) + 1) ^ 3 * ∏ j : Fin 3, compEsymm X j ℤ (N + 1))
    let litCardInside : ℤ :=
      (∏ i : Fin 3, ((Fintype.card (X i)).choose N : ℤ) * ((N ! : ℤ) ^ 3 / (N : ℤ)) *
          (Fintype.card (X i) : ℤ) ^ (Fintype.card (X i) - (N + 1))) *
        (∏ j : Fin 3, (Fintype.card (X j) : ℤ) -
          ∏ j : Fin 3, ((Fintype.card (X j) : ℤ) - N))
    let litCardOutside : ℤ :=
      ((N ! : ℤ) ^ 3 / (N : ℤ)) *
        (∏ i : Fin 3, ((Fintype.card (X i)).choose N : ℤ) *
          (Fintype.card (X i) : ℤ) ^ (Fintype.card (X i) - (N + 1))) *
        (∏ j : Fin 3, (Fintype.card (X j) : ℤ) -
          ∏ j : Fin 3, ((Fintype.card (X j) : ℤ) - N))
    0 < N ∧ (∀ i : Fin 3, N + 1 ≤ Fintype.card (X i)) ∧
      litCardInside = 360 ∧ litCardOutside = 360 ∧
      MvPolynomial.eval (fun _ ↦ (1 : ℤ)) litPoly = 360 ∧
      ((eventuallyNCyclicSet X N).card : ℤ) = 240 ∧
      litCardInside ≠ ((eventuallyNCyclicSet X N).card : ℤ) ∧
      litCardOutside ≠ ((eventuallyNCyclicSet X N).card : ℤ) ∧ litPoly ≠ ecNPoly X N := by
  intro X N litPoly litCardInside litCardOutside
  have hN : 0 < N := by decide
  have hc : ∀ i : Fin 3, Fintype.card (X i) = ![2, 2, 3] i := fun i ↦ by
    dsimp [X]; rw [Fintype.card_fin]
  have hcard : ∀ i : Fin 3, N + 1 ≤ Fintype.card (X i) := fun i ↦ by
    rw [hc i]; fin_cases i <;> decide
  have hcIn : litCardInside = 360 := by
    dsimp only [litCardInside]; simp_rw [hc]; simp [Fin.prod_univ_three, N]
  have hcOut : litCardOutside = 360 := by
    dsimp only [litCardOutside]; simp_rw [hc]; simp [Fin.prod_univ_three, N]
  have hpoly : MvPolynomial.eval (fun _ ↦ (1 : ℤ)) litPoly = 360 := by
    dsimp only [litPoly]
    simp only [map_mul, map_sub, map_prod, map_pow, map_intCast, map_add, map_one, Int.cast_id,
      eval_compEsymm_one]
    simp_rw [hc]; simp [Fin.prod_univ_three, N]
  have htrue : ((eventuallyNCyclicSet X N).card : ℤ) = 240 := by
    rw [card_ecN_k3 X hN hcard]; simp_rw [hc]; simp [Fin.prod_univ_three, N]
  refine ⟨hN, hcard, hcIn, hcOut, hpoly, htrue, by rw [hcIn, htrue]; decide,
    by rw [hcOut, htrue]; decide, fun h ↦ ?_⟩
  have hev := congrArg (MvPolynomial.eval (fun _ ↦ (1 : ℤ))) h
  rw [hpoly, eval_ecNPoly_one, htrue] at hev
  exact (by decide : (360 : ℤ) ≠ 240) hev

/-- Universal negation of the literal `k = 3` polynomial formula (`main.tex:1422`) with unshifted
exponents `n_i - (N + 1)`. -/
theorem not_ecNPoly_k3_unshifted_exponents :
    ¬ ∀ (X : Fin 3 → Type) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] (N : ℕ),
        0 < N → (∀ i : Fin 3, N + 1 ≤ Fintype.card (X i)) →
      ecNPoly X N =
        ((↑((N ! : ℤ) ^ 3 / (N : ℤ)) : MvPolynomial (Σ l, X l) ℤ) *
          ∏ i : Fin 3, compEsymm X i ℤ 1 ^ (Fintype.card (X i) - (N + 1))) *
          (∏ j : Fin 3, compEsymm X j ℤ 1 * compEsymm X j ℤ N -
            ((N : ℤ) + 1) ^ 3 * ∏ j : Fin 3, compEsymm X j ℤ (N + 1)) := by
  intro h; obtain ⟨hN, hcard, -, -, -, -, -, -, hne⟩ := erratum_example_k3_unshifted_exponents
  exact hne (h (fun i ↦ Fin (![2, 2, 3] i)) 1 hN hcard).symm

/-- Universal negation of the literal `k = 3` cardinality formula (`main.tex:1446`) with unshifted
exponents `n_i - (N + 1)`. -/
theorem not_card_ecN_k3_unshifted_exponents :
    ¬ ∀ (X : Fin 3 → Type) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] (N : ℕ),
        0 < N → (∀ i : Fin 3, N + 1 ≤ Fintype.card (X i)) →
      ((eventuallyNCyclicSet X N).card : ℤ) =
        (∏ i : Fin 3, ((Fintype.card (X i)).choose N : ℤ) * ((N ! : ℤ) ^ 3 / (N : ℤ)) *
            (Fintype.card (X i) : ℤ) ^ (Fintype.card (X i) - (N + 1))) *
          (∏ j : Fin 3, (Fintype.card (X j) : ℤ) -
            ∏ j : Fin 3, ((Fintype.card (X j) : ℤ) - N)) := by
  intro h; obtain ⟨hN, hcard, -, -, -, -, hne, -, -⟩ := erratum_example_k3_unshifted_exponents
  exact hne (h (fun i ↦ Fin (![2, 2, 3] i)) 1 hN hcard).symm

end Erratum5ExampleK3

section JointWitness

private lemma witness_facts :
    (Finset.univ : Finset (Fin 3)).powersetCard 2 = {{0, 1}, {0, 2}, {1, 2}} ∧
      (Finset.univ : Finset (Fin 3)).powersetCard 3 = {Finset.univ} ∧
      Nat.choose 4 2 = 6 ∧ (0 : Fin 3) ≠ 1 ∧ (0 : Fin 3) ≠ 2 ∧ (1 : Fin 3) ≠ 2 ∧
      (1 : Fin 3) ≠ 0 ∧ (2 : Fin 3) ≠ 0 := by decide

private lemma eval_compEsymm_eq_choose {k : ℕ} (X : Fin k → Type*) [∀ i, Fintype (X i)]
    (i : Fin k) (w : (Σ l : Fin k, X l) → ℤ) (hw : ∀ v : X i, w ⟨i, v⟩ = 1) (j : ℕ) :
    MvPolynomial.eval w (compEsymm X i ℤ j) = ((Fintype.card (X i)).choose j : ℤ) := by
  rw [compEsymm_def, compSubsetEsymm_eq_sum, map_sum]; simp [hw, Finset.card_powersetCard]

private def jointWitnessTuple : CyclicTuple (fun i : Fin 3 ↦ Fin (![3, 4, 3] i))
  | 0 => (![0, 1, 0] : Fin 3 → Fin 4)
  | 1 => (![0, 1, 0, 0] : Fin 4 → Fin 3)
  | 2 => (![1, 0, 0] : Fin 3 → Fin 3)

private lemma jointWitnessTuple_compFirst (x : Fin (![3, 4, 3] 0)) :
    compFirst jointWitnessTuple x = (![1, 0, 1] : Fin 3 → Fin 3) x := by
  have hs := sigma_compFirst jointWitnessTuple x
  rw [Function.iterate_succ_apply' (toEndo jointWitnessTuple) 2,
    Function.iterate_succ_apply' (toEndo jointWitnessTuple) 1,
    Function.iterate_one, toEndo_apply, toEndo_apply, toEndo_apply] at hs
  rw [eq_of_heq (Sigma.mk.inj_iff.mp hs).2]; change Fin 3 at x
  change (![1, 0, 0] : Fin 3 → Fin 3)
    ((![0, 1, 0, 0] : Fin 4 → Fin 3) ((![0, 1, 0] : Fin 3 → Fin 4) x)) =
    (![1, 0, 1] : Fin 3 → Fin 3) x
  fin_cases x <;> rfl

private lemma jointWitnessTuple_mem :
    jointWitnessTuple ∈ eventuallyNCyclicSet (fun i : Fin 3 ↦ Fin (![3, 4, 3] i)) 2 := by
  let cf : Fin 3 → Fin 3 := compFirst jointWitnessTuple
  have hcf : ∀ x : Fin 3, cf x = (![1, 0, 1] : Fin 3 → Fin 3) x :=
    fun x ↦ jointWitnessTuple_compFirst x
  let U₀ : Finset (Fin 3) := {0, 1}
  have hU₀_img : U₀.image cf = U₀ := by
    ext y; simp only [U₀, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨by rintro ⟨x, rfl | rfl, rfl⟩ <;> simp [hcf], ?_⟩
    rintro (rfl | rfl); exacts [⟨1, Or.inr rfl, hcf 1⟩, ⟨0, Or.inl rfl, hcf 0⟩]
  have himg1 : Finset.univ.image cf = U₀ := by
    ext y; simp only [U₀, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨by rintro ⟨x, rfl⟩; fin_cases x <;> simp [hcf], ?_⟩
    rintro (rfl | rfl); exacts [⟨1, hcf 1⟩, ⟨0, hcf 0⟩]
  have hstab : ∀ r ≥ 1, Finset.univ.image (cf^[r]) = U₀ := by
    intro r hr; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hr
    induction d with
    | zero => rw [Function.iterate_one]; exact himg1
    | succ d ih => rw [Function.iterate_succ', ← Finset.image_image, ih (by omega), hU₀_img]
  have hcfU : ∀ x ∈ U₀, cf x ∈ U₀ ∧ cf (cf x) = x := fun x hx ↦ by
    simp only [U₀, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl <;> simp [hcf]
  let σ : Equiv.Perm U₀ :=
    { toFun := fun x ↦ ⟨cf x.1, (hcfU x.1 x.2).1⟩
      invFun := fun x ↦ ⟨cf x.1, (hcfU x.1 x.2).1⟩
      left_inv := fun x ↦ Subtype.ext (hcfU x.1 x.2).2
      right_inv := fun x ↦ Subtype.ext (hcfU x.1 x.2).2 }
  have hsame : ∀ y : U₀, σ.SameCycle ⟨0, by simp [U₀]⟩ y := by
    rintro ⟨y, hy⟩; simp only [U₀, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact ⟨0, rfl⟩
    · refine ⟨1, Subtype.ext ?_⟩; change cf 0 = 1; simp [hcf]
  have hcardU₀ : U₀.card = 2 := Finset.card_pair (by decide)
  rw [mem_eventuallyNCyclicSet, isEventuallyNCyclic_def]
  change 0 < 2 ∧ ∃ U : Finset (Fin 3), U.card = 2 ∧ ∃ m : ℕ,
    (∀ r ≥ m, Finset.univ.image (cf^[r]) = U) ∧
      ∃ τ : Equiv.Perm U, (∀ u : U, (τ u).1 = cf u.1) ∧ τ.fullCycleType = {2}
  refine ⟨by decide, U₀, hcardU₀, 1, hstab, σ, fun _ ↦ rfl, ?_⟩
  rw [Equiv.Perm.fullCycleType_of_forall_sameCycle σ hsame, Fintype.card_coe, hcardU₀]

/-- **Joint standing-hypotheses non-vacuity witness**: for `k = 3`, `N = 2`, `X = ![Fin 3, Fin 4,
Fin 3]`, and `lam = Nat.Partition.indiscrete 2`, all standing paper hypotheses hold simultaneously
(`NeZero k`, `0 < N`, `∀ i, N + 1 ≤ Fintype.card (X i)`), both `eventuallyNCyclicSet X N` and
`eventuallyLamCyclicSet X lam` are nonempty, `(eventuallyNCyclicSet X N).card = 22032`, and
`ecNPoly X N` evaluates nontrivially at `w` (`w ⟨0, 0⟩ = 2`, others `1`) to `49248`. -/
theorem joint_standing_hypotheses_witness :
    let X : Fin 3 → Type := fun i ↦ Fin (![3, 4, 3] i)
    let lam : Nat.Partition 2 := Nat.Partition.indiscrete 2
    let w : (Σ i : Fin 3, X i) → ℤ := fun p ↦ if p = ⟨0, (0 : Fin 3)⟩ then 2 else 1
    X = ![Fin 3, Fin 4, Fin 3] ∧ NeZero 3 ∧ 0 < (2 : ℕ) ∧
      (∀ i : Fin 3, 2 + 1 ≤ Fintype.card (X i)) ∧
      (eventuallyNCyclicSet X 2).Nonempty ∧ (eventuallyLamCyclicSet X lam).Nonempty ∧
      ecNPoly X 2 ≠ 0 ∧ MvPolynomial.eval (fun _ ↦ (1 : ℤ)) (ecNPoly X 2) = 22032 ∧
      ((eventuallyNCyclicSet X 2).card : ℤ) = 22032 ∧
      MvPolynomial.eval w (ecNPoly X 2) = 49248 := by
  intro X lam w
  have hX : X = ![Fin 3, Fin 4, Fin 3] := by funext i; fin_cases i <;> rfl
  have hN : 0 < (2 : ℕ) := by decide
  have hc : ∀ i : Fin 3, Fintype.card (X i) = ![3, 4, 3] i := fun i ↦ by
    dsimp [X]; rw [Fintype.card_fin]
  have hcard : ∀ i : Fin 3, 2 + 1 ≤ Fintype.card (X i) := fun i ↦ by
    rw [hc i]; fin_cases i <;> decide
  have ⟨hpow2, hpow3, hc42, h01, h02, h12ne, h10, h20⟩ := witness_facts
  have hev1 : MvPolynomial.eval (fun _ ↦ (1 : ℤ)) (ecNPoly X 2) = 22032 := by
    rw [ecNPoly_k3 X hN hcard]
    simp only [map_mul, map_sub, map_prod, map_pow, map_intCast, map_add, map_one, Int.cast_id,
      eval_compEsymm_one]
    simp_rw [hc]; simp [Fin.prod_univ_three, hc42]
  have hw0 : ∀ v : Fin 3, w ⟨0, v⟩ = if v = 0 then 2 else 1 := fun v ↦ by
    dsimp only [w]; by_cases hv : v = 0
    · subst hv; simp
    · have hne : (⟨0, (v : X 0)⟩ : Σ i, X i) ≠ ⟨0, (0 : Fin 3)⟩ := fun h ↦
        hv (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), ite_eq_right_iff.mpr (fun h ↦ absurd h hv)]
  have he0_1 : MvPolynomial.eval w (compEsymm X 0 ℤ 1) = 4 := by
    rw [compEsymm_one, map_sum]; simp only [MvPolynomial.eval_X]
    change ∑ v : Fin 3, w ⟨0, v⟩ = 4
    rw [Fin.sum_univ_three, hw0 0, hw0 1, hw0 2]; simp
  have he0_2 : MvPolynomial.eval w (compEsymm X 0 ℤ 2) = 5 := by
    rw [compEsymm_def, compSubsetEsymm_eq_sum]
    change MvPolynomial.eval w (∑ T ∈ (Finset.univ : Finset (Fin 3)).powersetCard 2,
      ∏ v ∈ T, (MvPolynomial.X ⟨0, v⟩ : MvPolynomial (Σ l, X l) ℤ)) = 5
    rw [hpow2, map_sum, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    simp only [map_mul, MvPolynomial.eval_X, Finset.prod_pair h01, Finset.prod_pair h02,
      Finset.prod_pair h12ne]
    change w ⟨0, (0 : Fin 3)⟩ * w ⟨0, (1 : Fin 3)⟩ +
      (w ⟨0, (0 : Fin 3)⟩ * w ⟨0, (2 : Fin 3)⟩ + w ⟨0, (1 : Fin 3)⟩ * w ⟨0, (2 : Fin 3)⟩) = 5
    rw [hw0 0, hw0 1, hw0 2]; simp
  have he0_3 : MvPolynomial.eval w (compEsymm X 0 ℤ 3) = 2 := by
    rw [compEsymm_def, compSubsetEsymm_eq_sum]
    change MvPolynomial.eval w (∑ T ∈ (Finset.univ : Finset (Fin 3)).powersetCard 3,
      ∏ v ∈ T, (MvPolynomial.X ⟨0, v⟩ : MvPolynomial (Σ l, X l) ℤ)) = 2
    rw [hpow3, Finset.sum_singleton, map_prod]
    change ∏ v : Fin 3, MvPolynomial.eval w
      (MvPolynomial.X ⟨0, (v : X 0)⟩ : MvPolynomial (Σ l, X l) ℤ) = 2
    rw [Fin.prod_univ_three]; simp only [MvPolynomial.eval_X]
    change w ⟨0, (0 : Fin 3)⟩ * w ⟨0, (1 : Fin 3)⟩ * w ⟨0, (2 : Fin 3)⟩ = 2
    rw [hw0 0, hw0 1, hw0 2]; simp
  have h12 : ∀ i : Fin 3, i ≠ 0 → ∀ j,
      MvPolynomial.eval w (compEsymm X i ℤ j) = ((![3, 4, 3] i).choose j : ℤ) := fun i hi j ↦ by
    have hwi : ∀ v : X i, w ⟨i, v⟩ = 1 := fun v ↦
      ite_eq_right_iff.mpr fun h ↦ absurd (congrArg Sigma.fst h) hi
    rw [eval_compEsymm_eq_choose X i w hwi, hc i]
  refine ⟨hX, inferInstance, hN, hcard, ⟨jointWitnessTuple, jointWitnessTuple_mem⟩, ?_,
    fun h0 ↦ ?_, hev1, by rw [← eval_ecNPoly_one, hev1], ?_⟩
  · rw [← eventuallyNCyclicSet_eq_lam X hN]; exact ⟨jointWitnessTuple, jointWitnessTuple_mem⟩
  · have h1 := congrArg (MvPolynomial.eval (fun _ ↦ (1 : ℤ))) h0
    rw [hev1, map_zero] at h1; exact (by decide : (22032 : ℤ) ≠ 0) h1
  · rw [ecNPoly_k3 X hN hcard]
    simp only [map_mul, map_sub, map_prod, map_pow, map_intCast, map_add, map_one, Int.cast_id]
    rw [Fin.prod_univ_three, Fin.prod_univ_three, hc 0, hc 1, hc 2, he0_1, he0_2, he0_3,
      h12 1 h10, h12 2 h20, h12 1 h10, h12 2 h20, h12 1 h10, h12 2 h20]
    simp [hc42]

end JointWitness

end Papers.arxiv_2604_16255
