module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francis Brown, "Multivariable Vandermonde
   determinants, amalgams of matrices and Specht modules", arXiv:2604.20390v1,
   https://arxiv.org/abs/2604.20390v1, DOI: https://doi.org/10.1016/j.jalgebra.2025.03.040.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2604_20390.AmalgamDet

import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Order.PiLex
import Mathlib.Order.Prod.Lex.Basic

/-!
# Homogeneous Multivariable Vandermonde Matrices and Amalgam Submatrix Identities

Formalization of Sections 2.4 and 5 of Francis Brown, *Multivariable Vandermonde determinants,
amalgams of matrices and Specht modules* (`arXiv:2604.20390v1`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

We define the homogeneous multivariable Vandermonde matrix $V^{\mathrm{hom}}_{N, r}$ ordered by
total degree and reverse-lexicographic tie-breaking, prove Pascal's conic characterization,
establish the general amalgam submatrix and iterated partial-derivative identities, deduce the
separated-variable determinant expansions for $V^{\mathrm{hom}}_{N, k+l}$, and verify the exact
six-derivative realizations for the conic matrix.

## Source correspondence

* Section 2.4 (definition of $V^{\mathrm{hom}}_{N, r}$): `homExponents`, `homDim`,
  `homDim_eq_choose`, `homExponentsEquiv`, `homVandermonde`.
* Section 2.4 (Example 2.8): `pascalConicMatrix`, `homVandermonde_two_two_eq`,
  `det_pascalConicMatrix_eq_zero_iff`, `det_homVandermonde_two_two_eq_zero_iff`.
* Section 2.4 (Theorem 2.9): `rectMultiVandermonde`, `homVandermonde_eq_amalgamSubmatrix`,
  `det_homVandermonde_eq_sum_fayersPhi`, `brownHookProd_mul_det_homVandermonde`.
* Section 5 (amalgam submatrix and iterated partial-derivative reduction): `amalgamSubmatrix`,
  `extendAmalgamLeft`, `extendAmalgamRight`, `det_extendAmalgam`,
  `det_amalgamSubmatrix_eq_sum_fayersPhi`, `brownHookProd_mul_det_amalgamSubmatrix`,
  `iteratedAmalgamPDeriv`, `iteratedAmalgamPDeriv_det_amalgam`,
  `amalgamEvalHom_iteratedAmalgamPDeriv_det`.
* Section 5 (Examples 5.1 and 5.2): `pderiv_amalgam_three_three_separate`,
  `pderiv_amalgam_three_three_collinear`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2604_20390

open TauCeti YoungDiagram

/-! ### 1. Homogeneous Exponents, Graded-Lex Order, and Pascal's Conic Matrix -/

/-- The finset of `r`-tuples of natural-number exponents of total degree at most `N`. -/
def homExponents (N r : ℕ) : Finset (Fin r → ℕ) :=
  (Fintype.piFinset fun _ : Fin r ↦ Finset.range (N + 1)).filter fun e ↦ (∑ i, e i) ≤ N

/-- Definitional unfolding of `homExponents`. -/
theorem homExponents_def (N r : ℕ) :
    homExponents N r =
      (Fintype.piFinset fun _ : Fin r ↦ Finset.range (N + 1)).filter fun e ↦ (∑ i, e i) ≤ N := by
  rfl

/-- Membership in `homExponents N r` is equivalent to having total degree at most `N`. -/
@[simp, grind =]
theorem mem_homExponents {N r : ℕ} {e : Fin r → ℕ} :
    e ∈ homExponents N r ↔ ∑ i, e i ≤ N := by
  rw [homExponents_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ Finset.mem_range.mpr ?_, h⟩⟩
  exact Nat.lt_succ_of_le
    ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans h)

/-- The number $\ell = \binom{N + r}{r}$ of monomials of total degree at most `N` in `r`
variables. -/
def homDim (N r : ℕ) : ℕ := (homExponents N r).card

/-- Definitional unfolding of `homDim`. -/
theorem homDim_def (N r : ℕ) : homDim N r = (homExponents N r).card := by rfl

private lemma homDim_zero_right (N : ℕ) : homDim N 0 = 1 := by
  rw [homDim_def]
  have h : homExponents N 0 = {Fin.elim0} := by
    ext e
    simp only [mem_homExponents, Fin.sum_univ_zero, Nat.zero_le, Finset.mem_singleton, true_iff]
    exact funext fun i ↦ i.elim0
  rw [h, Finset.card_singleton]

private lemma homDim_zero_left (r : ℕ) : homDim 0 r = 1 := by
  rw [homDim_def]
  have h : homExponents 0 r = {0} := by
    ext e
    simp only [mem_homExponents, Nat.le_zero, Finset.sum_eq_zero_iff, Finset.mem_univ,
      forall_true_left, Finset.mem_singleton]
    exact ⟨fun h0 ↦ funext h0, fun h0 i ↦ by simp [h0]⟩
  rw [h, Finset.card_singleton]

/-- Stars-and-bars dimension formula: `homDim N r = (N + r).choose r`. -/
theorem homDim_eq_choose (N r : ℕ) : homDim N r = (N + r).choose r := by
  induction r generalizing N with
  | zero => simp [homDim_zero_right]
  | succ r ihr =>
    induction N with
    | zero => simp [homDim_zero_left]
    | succ N ihN =>
      have hsplit : (homExponents (N + 1) (r + 1)).card =
          ((homExponents (N + 1) (r + 1)).filter fun e ↦ e 0 = 0).card +
          ((homExponents (N + 1) (r + 1)).filter fun e ↦ e 0 ≠ 0).card := by
        rw [Finset.card_filter_add_card_filter_not]
      have h0 : ((homExponents (N + 1) (r + 1)).filter fun e ↦ e 0 = 0).card =
          homDim (N + 1) r := by
        rw [homDim_def]
        refine Finset.card_bij (fun e _ ↦ Fin.tail e) (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ h ↦ ?_)
          (fun e he ↦ ?_)
        · rw [Finset.mem_filter, mem_homExponents, Fin.sum_univ_succ] at he
          rw [mem_homExponents]
          change ∑ i : Fin r, e i.succ ≤ N + 1
          omega
        · rw [Finset.mem_filter] at he₁ he₂
          ext i; refine Fin.cases ?_ (fun j ↦ congrFun h j) i; rw [he₁.2, he₂.2]
        · refine ⟨Fin.cons 0 e, ?_, by ext j; simp⟩
          rw [Finset.mem_filter, mem_homExponents, Fin.sum_univ_succ]
          exact ⟨by simpa using mem_homExponents.mp he, rfl⟩
      have hpos : ((homExponents (N + 1) (r + 1)).filter fun e ↦ e 0 ≠ 0).card =
          homDim N (r + 1) := by
        rw [homDim_def]
        refine Finset.card_bij (fun e _ ↦ Function.update e 0 (e 0 - 1))
          (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ h ↦ ?_) (fun e he ↦ ?_)
        · rw [Finset.mem_filter, mem_homExponents, Fin.sum_univ_succ] at he
          rw [mem_homExponents, Fin.sum_univ_succ]
          have htail : ∑ i : Fin r, Function.update e 0 (e 0 - 1) i.succ =
              ∑ i : Fin r, e i.succ := Finset.sum_congr rfl fun i _ ↦ by simp
          rw [Function.update_self, htail]; omega
        · rw [Finset.mem_filter] at he₁ he₂
          ext i; refine Fin.cases ?_ (fun j ↦ ?_) i
          · have h0' := congrFun h 0
            simp only [Function.update_self] at h0'; omega
          · have hj := congrFun h j.succ
            simpa [Function.update_of_ne (Fin.succ_ne_zero j)] using hj
        · refine ⟨Function.update e 0 (e 0 + 1), ?_, ?_⟩
          · rw [Finset.mem_filter, mem_homExponents, Fin.sum_univ_succ]
            have htail : ∑ i : Fin r, Function.update e 0 (e 0 + 1) i.succ =
                ∑ i : Fin r, e i.succ := Finset.sum_congr rfl fun i _ ↦ by simp
            have he' := mem_homExponents.mp he
            rw [Fin.sum_univ_succ] at he'
            refine ⟨by rw [Function.update_self, htail]; omega, by simp⟩
          · ext i; refine Fin.cases (by simp) (fun j ↦ by simp) i
      rw [homDim_def, hsplit, h0, hpos, ihr (N + 1), ihN]
      have hadd : N + 1 + (r + 1) = (N + (r + 1)) + 1 := by omega
      have hadd' : N + 1 + r = N + (r + 1) := by omega
      rw [hadd, hadd', Nat.choose_succ_succ, add_comm]

/-- For degree `N = 2` in `r = 2` variables, there are `homDim 2 2 = 6` monomials. -/
theorem homDim_two_two : homDim 2 2 = 6 := by
  rw [homDim_eq_choose]; decide

/-- Graded-lexicographic strict order on exponent tuples `Fin r → ℕ`: first by total degree
ascending, then within each degree lexicographically with `z^(1) > z^(2) > ⋯ > z^(r)`. -/
def homDegLexLT {r : ℕ} (e₁ e₂ : Fin r → ℕ) : Prop :=
  (∑ i, e₁ i < ∑ i, e₂ i) ∨
    ((∑ i, e₁ i = ∑ i, e₂ i) ∧ ∃ k : Fin r, (∀ j < k, e₁ j = e₂ j) ∧ e₂ k < e₁ k)

/-- Definitional unfolding of `homDegLexLT`. -/
theorem homDegLexLT_def {r : ℕ} (e₁ e₂ : Fin r → ℕ) :
    homDegLexLT e₁ e₂ = ((∑ i, e₁ i < ∑ i, e₂ i) ∨
      ((∑ i, e₁ i = ∑ i, e₂ i) ∧ ∃ k : Fin r, (∀ j < k, e₁ j = e₂ j) ∧ e₂ k < e₁ k)) := by rfl

private abbrev HomDegLexKey (r : ℕ) := ℕ ×ₗ Lex (Fin r → ℕᵒᵈ)

private def homDegLexKey {r : ℕ} (e : Fin r → ℕ) : HomDegLexKey r :=
  toLex (∑ i, e i, toLex fun i ↦ OrderDual.toDual (e i))

private def homDegLexUnkey {r : ℕ} (k : HomDegLexKey r) : Fin r → ℕ :=
  fun i ↦ OrderDual.ofDual ((ofLex (ofLex k).2) i)

private lemma homDegLexUnkey_key {r : ℕ} (e : Fin r → ℕ) :
    homDegLexUnkey (homDegLexKey e) = e := rfl

private lemma homDegLexKey_injective {r : ℕ} : Function.Injective (homDegLexKey (r := r)) :=
  Function.LeftInverse.injective homDegLexUnkey_key

private lemma homDegLexKey_lt_iff {r : ℕ} (e₁ e₂ : Fin r → ℕ) :
    homDegLexKey e₁ < homDegLexKey e₂ ↔ homDegLexLT e₁ e₂ := by
  rw [homDegLexKey, homDegLexKey, Prod.Lex.lt_iff, homDegLexLT_def]
  simp only [ofLex_toLex]
  rfl

/-- Canonical graded-lexicographic enumeration of `homExponents N r`. -/
noncomputable def homExponentsEquiv (N r : ℕ) :
    Fin (homDim N r) ≃ {e // e ∈ homExponents N r} :=
  let S := (homExponents N r).image (homDegLexKey (r := r))
  have hcard : S.card = homDim N r :=
    (Finset.card_image_of_injective _ homDegLexKey_injective).trans (homDim_def N r).symm
  (S.orderIsoOfFin hcard).toEquiv.trans
    { toFun := fun x ↦ ⟨homDegLexUnkey x.1, by
        obtain ⟨e, he, hke⟩ := Finset.mem_image.mp x.2
        rwa [← hke, homDegLexUnkey_key]⟩
      invFun := fun e ↦ ⟨homDegLexKey e.1, Finset.mem_image_of_mem _ e.2⟩
      left_inv := fun x ↦ Subtype.ext <| by
        obtain ⟨e, _, hke⟩ := Finset.mem_image.mp x.2
        dsimp only
        rw [← hke, homDegLexUnkey_key]
      right_inv := fun e ↦ Subtype.ext (homDegLexUnkey_key e.1) }

/-- The enumeration `homExponentsEquiv N r` is strictly increasing for `homDegLexLT`. -/
theorem homExponentsEquiv_strictMono {N r : ℕ} {i j : Fin (homDim N r)} :
    i < j ↔ homDegLexLT (homExponentsEquiv N r i).1 (homExponentsEquiv N r j).1 := by
  classical
  set S := (homExponents N r).image (homDegLexKey (r := r))
  have hcard : S.card = homDim N r :=
    (Finset.card_image_of_injective _ homDegLexKey_injective).trans (homDim_def N r).symm
  have hkey (t : Fin (homDim N r)) :
      homDegLexKey (homExponentsEquiv N r t).1 = (S.orderIsoOfFin hcard t).1 := by
    obtain ⟨e, _, he⟩ := Finset.mem_image.mp (S.orderIsoOfFin hcard t).2
    change homDegLexKey (homDegLexUnkey (S.orderIsoOfFin hcard t).1) = _
    rw [← he, homDegLexUnkey_key]
  rw [← homDegLexKey_lt_iff, hkey i, hkey j]
  exact (S.orderIsoOfFin hcard).lt_iff_lt.symm

/-- The homogeneous multivariable Vandermonde matrix $V^{\mathrm{hom}}_{N, r}(\underline{z}_1,
\dots, \underline{z}_\ell)$ of degree `N` in `r` variables. -/
noncomputable def homVandermonde {N r : ℕ} {R : Type*} [CommSemiring R]
    (z : Fin (homDim N r) → Fin r → R) :
    Matrix (Fin (homDim N r)) (Fin (homDim N r)) R :=
  Matrix.of fun i j ↦ ∏ k : Fin r, z i k ^ (homExponentsEquiv N r j).1 k

/-- Definitional unfolding of `homVandermonde`. -/
theorem homVandermonde_def {N r : ℕ} {R : Type*} [CommSemiring R]
    (z : Fin (homDim N r) → Fin r → R) :
    homVandermonde z =
      Matrix.of fun i j ↦ ∏ k : Fin r, z i k ^ (homExponentsEquiv N r j).1 k := by rfl

/-- Entrywise evaluation of `homVandermonde`. -/
@[simp, grind =]
theorem homVandermonde_apply {N r : ℕ} {R : Type*} [CommSemiring R]
    (z : Fin (homDim N r) → Fin r → R) (i j : Fin (homDim N r)) :
    homVandermonde z i j = ∏ k : Fin r, z i k ^ (homExponentsEquiv N r j).1 k := by rfl

/-- Pascal's $6 \times 6$ conic matrix with rows `(1, x_i, y_i, x_i^2, x_i y_i, y_i^2)` for six
points `p_i = (x_i, y_i)`. -/
def pascalConicMatrix {R : Type*} [CommSemiring R] (p : Fin 6 → R × R) :
    Matrix (Fin 6) (Fin 6) R :=
  Matrix.of fun i ↦
    ![1, (p i).1, (p i).2, (p i).1 ^ 2, (p i).1 * (p i).2, (p i).2 ^ 2]

/-- Definitional unfolding of `pascalConicMatrix`. -/
theorem pascalConicMatrix_def {R : Type*} [CommSemiring R] (p : Fin 6 → R × R) :
    pascalConicMatrix p = Matrix.of fun i ↦
      ![1, (p i).1, (p i).2, (p i).1 ^ 2, (p i).1 * (p i).2, (p i).2 ^ 2] := by rfl

/-- Entrywise evaluation of `pascalConicMatrix`. -/
@[simp, grind =]
theorem pascalConicMatrix_apply {R : Type*} [CommSemiring R] (p : Fin 6 → R × R)
    (i j : Fin 6) :
    pascalConicMatrix p i j =
      (![1, (p i).1, (p i).2, (p i).1 ^ 2, (p i).1 * (p i).2, (p i).2 ^ 2] : Fin 6 → R) j := by
  rfl

private def conicExponents : Fin 6 → Fin 2 → ℕ :=
  ![![0, 0], ![1, 0], ![0, 1], ![2, 0], ![1, 1], ![0, 2]]

private lemma homExponentsEquiv_two_two (j : Fin 6) :
    (homExponentsEquiv 2 2 (Fin.cast homDim_two_two.symm j)).1 = conicExponents j := by
  classical
  set S := (homExponents 2 2).image (homDegLexKey (r := 2))
  have hcard : S.card = 6 :=
    (Finset.card_image_of_injective _ homDegLexKey_injective).trans
      ((homDim_def 2 2).symm.trans homDim_two_two)
  have hmem : ∀ x : Fin 6, homDegLexKey (conicExponents x) ∈ S := fun x ↦ by
    refine Finset.mem_image_of_mem _ (mem_homExponents.mpr ?_)
    fin_cases x <;> decide
  have hmono : StrictMono fun x : Fin 6 ↦ homDegLexKey (conicExponents x) := by
    intro a b hab
    rw [homDegLexKey_lt_iff, homDegLexLT_def]
    fin_cases a <;> fin_cases b <;> simp_all [conicExponents, Fin.sum_univ_two]
  have heq : (fun x : Fin 6 ↦ homDegLexKey (conicExponents x)) = S.orderEmbOfFin hcard :=
    Finset.orderEmbOfFin_unique hcard hmem hmono
  have hstep := congrFun heq j
  have hcard' : S.card = homDim 2 2 :=
    (Finset.card_image_of_injective _ homDegLexKey_injective).trans (homDim_def 2 2).symm
  have hcast : S.orderEmbOfFin hcard j =
      (S.orderIsoOfFin hcard' (Fin.cast homDim_two_two.symm j)).1 := by
    have hu : (fun x : Fin 6 ↦
        (S.orderIsoOfFin hcard' (Fin.cast homDim_two_two.symm x)).1) = S.orderEmbOfFin hcard :=
      Finset.orderEmbOfFin_unique hcard (fun x ↦ (S.orderIsoOfFin hcard' _).2)
        (fun a b hab ↦ (S.orderIsoOfFin hcard').strictMono hab)
    exact (congrFun hu j).symm
  rw [hcast] at hstep
  change homDegLexUnkey (S.orderIsoOfFin hcard' (Fin.cast homDim_two_two.symm j)).1 = _
  rw [← hstep, homDegLexUnkey_key]

/-- For `N = 2, r = 2`, reindexing `homVandermonde` by `homDim_two_two` recovers Pascal's
conic matrix `pascalConicMatrix p` with rows `(1, x_i, y_i, x_i^2, x_i y_i, y_i^2)`. -/
theorem homVandermonde_two_two_eq {R : Type*} [CommSemiring R] (p : Fin 6 → R × R) :
    (homVandermonde (N := 2) (r := 2) fun i ↦
      ![(p (Fin.cast homDim_two_two i)).1, (p (Fin.cast homDim_two_two i)).2]).submatrix
        (finCongr homDim_two_two.symm) (finCongr homDim_two_two.symm) =
      pascalConicMatrix p := by
  ext i j
  simp only [Matrix.submatrix_apply, finCongr_apply, homVandermonde_apply,
    homExponentsEquiv_two_two, Fin.cast_cast, Fin.cast_refl, id_eq, Fin.prod_univ_two,
    pascalConicMatrix_apply]
  fin_cases j <;> simp [conicExponents, sq]

/-- Determinant equality between `homVandermonde` at `(2, 2)` and `pascalConicMatrix p`. -/
theorem det_homVandermonde_two_two_eq {R : Type*} [CommRing R] (p : Fin 6 → R × R) :
    (homVandermonde (N := 2) (r := 2) fun i ↦
      ![(p (Fin.cast homDim_two_two i)).1, (p (Fin.cast homDim_two_two i)).2]).det =
      (pascalConicMatrix p).det := by
  rw [← homVandermonde_two_two_eq p, Matrix.det_submatrix_equiv_self]

/-- **Pascal's Conic Criterion**: over a field `K`, the determinant of `pascalConicMatrix p`
vanishes if and only if the six points `p_i = (x_i, y_i)` lie on a common nonzero conic
`c₀ + c₁ x + c₂ y + c₃ x² + c₄ x y + c₅ y² = 0`. -/
theorem det_pascalConicMatrix_eq_zero_iff {K : Type*} [Field K] (p : Fin 6 → K × K) :
    (pascalConicMatrix p).det = 0 ↔
      ∃ c : Fin 6 → K, c ≠ 0 ∧ ∀ i : Fin 6,
        c 0 + c 1 * (p i).1 + c 2 * (p i).2 + c 3 * (p i).1 ^ 2 +
          c 4 * (p i).1 * (p i).2 + c 5 * (p i).2 ^ 2 = 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun c ↦ and_congr_right fun _ ↦ ?_
  rw [funext_iff]
  refine forall_congr' fun i ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six, pascalConicMatrix_apply,
    Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor <;> intro h <;> linear_combination h

/-- **Pascal's Conic Criterion** stated directly for `homVandermonde` at `(N, r) = (2, 2)`. -/
theorem det_homVandermonde_two_two_eq_zero_iff {K : Type*} [Field K] (p : Fin 6 → K × K) :
    (homVandermonde (N := 2) (r := 2) fun i ↦
      ![(p (Fin.cast homDim_two_two i)).1, (p (Fin.cast homDim_two_two i)).2]).det = 0 ↔
      ∃ c : Fin 6 → K, c ≠ 0 ∧ ∀ i : Fin 6,
        c 0 + c 1 * (p i).1 + c 2 * (p i).2 + c 3 * (p i).1 ^ 2 +
          c 4 * (p i).1 * (p i).2 + c 5 * (p i).2 ^ 2 = 0 := by
  rw [det_homVandermonde_two_two_eq, det_pascalConicMatrix_eq_zero_iff]

/-! ### 2. General Amalgam Submatrices and Iterated Partial-Derivative Identities -/

/-- Column permutation built from disjoint kept columns `colKeep : Fin ℓ ↪ Fin (m * n)` and
deleted columns `colDel : Fin (m * n - ℓ) ↪ Fin (m * n)`. -/
noncomputable def amalgamColPerm {m n ℓ : ℕ} (hℓ : ℓ ≤ m * n)
    (colKeep : Fin ℓ ↪ Fin (m * n)) (colDel : Fin (m * n - ℓ) ↪ Fin (m * n))
    (hdisj : ∀ a b, colKeep a ≠ colDel b) : Equiv.Perm (Fin (m * n)) :=
  Equiv.ofBijective
    (fun r : Fin (m * n) ↦
      if hr : r.1 < ℓ then colKeep ⟨r.1, hr⟩ else colDel ⟨r.1 - ℓ, by omega⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun r₁ r₂ h ↦ by
      by_cases h₁ : r₁.1 < ℓ <;> by_cases h₂ : r₂.1 < ℓ
      · simp only [h₁, h₂, ↓reduceDIte] at h
        have hv := congrArg Fin.val (colKeep.injective h)
        exact Fin.ext hv
      · simp only [h₁, h₂, ↓reduceDIte] at h
        exact (hdisj _ _ h).elim
      · simp only [h₁, h₂, ↓reduceDIte] at h
        exact (hdisj _ _ h.symm).elim
      · simp only [h₁, h₂, ↓reduceDIte] at h
        have hv := congrArg Fin.val (colDel.injective h)
        dsimp only at hv
        exact Fin.ext (by omega), rfl⟩)

/-- On indices `r < ℓ`, `amalgamColPerm` agrees with `colKeep`. -/
@[simp, grind =]
theorem amalgamColPerm_lt {m n ℓ : ℕ} (hℓ : ℓ ≤ m * n)
    (colKeep : Fin ℓ ↪ Fin (m * n)) (colDel : Fin (m * n - ℓ) ↪ Fin (m * n))
    (hdisj : ∀ a b, colKeep a ≠ colDel b) (r : Fin ℓ) :
    amalgamColPerm hℓ colKeep colDel hdisj (Fin.castLE hℓ r) = colKeep r := by
  simp [amalgamColPerm, r.2]

/-- On shifted indices `ℓ + t`, `amalgamColPerm` agrees with `colDel`. -/
@[simp, grind =]
theorem amalgamColPerm_add {m n ℓ : ℕ} (hℓ : ℓ ≤ m * n)
    (colKeep : Fin ℓ ↪ Fin (m * n)) (colDel : Fin (m * n - ℓ) ↪ Fin (m * n))
    (hdisj : ∀ a b, colKeep a ≠ colDel b) (t : Fin (m * n - ℓ)) :
    amalgamColPerm hℓ colKeep colDel hdisj ⟨ℓ + t.1, by omega⟩ = colDel t := by
  have hge : ¬ (ℓ + t.1 < ℓ) := by omega
  simp [amalgamColPerm, hge]

/-- The `ℓ × ℓ` amalgam submatrix obtained from `A : Matrix (Fin ℓ) (Fin m) R` and
`B : Matrix (Fin ℓ) (Fin n) R` by keeping the columns `π 0, …, π (ℓ - 1)`. -/
def amalgamSubmatrix {m n ℓ : ℕ} {R : Type*} [Mul R] (hℓ : ℓ ≤ m * n)
    (π : Equiv.Perm (Fin (m * n)))
    (A : Matrix (Fin ℓ) (Fin m) R) (B : Matrix (Fin ℓ) (Fin n) R) :
    Matrix (Fin ℓ) (Fin ℓ) R :=
  Matrix.of fun r c ↦
    A r ((amalgamEquiv m n).symm (π (Fin.castLE hℓ c))).1 *
      B r ((amalgamEquiv m n).symm (π (Fin.castLE hℓ c))).2

/-- Definitional unfolding of `amalgamSubmatrix`. -/
theorem amalgamSubmatrix_def {m n ℓ : ℕ} {R : Type*} [Mul R] (hℓ : ℓ ≤ m * n)
    (π : Equiv.Perm (Fin (m * n)))
    (A : Matrix (Fin ℓ) (Fin m) R) (B : Matrix (Fin ℓ) (Fin n) R) :
    amalgamSubmatrix hℓ π A B = Matrix.of fun r c ↦
      A r ((amalgamEquiv m n).symm (π (Fin.castLE hℓ c))).1 *
        B r ((amalgamEquiv m n).symm (π (Fin.castLE hℓ c))).2 := by rfl

/-- Entrywise evaluation of `amalgamSubmatrix`. -/
@[simp, grind =]
theorem amalgamSubmatrix_apply {m n ℓ : ℕ} {R : Type*} [Mul R] (hℓ : ℓ ≤ m * n)
    (π : Equiv.Perm (Fin (m * n)))
    (A : Matrix (Fin ℓ) (Fin m) R) (B : Matrix (Fin ℓ) (Fin n) R) (r c : Fin ℓ) :
    amalgamSubmatrix hℓ π A B r c =
      A r ((amalgamEquiv m n).symm (π (Fin.castLE hℓ c))).1 *
        B r ((amalgamEquiv m n).symm (π (Fin.castLE hℓ c))).2 := by rfl

/-- Standard-basis row extension of `A : Matrix (Fin ℓ) (Fin m) R` to `Fin (m * n)` rows:
for `r ≥ ℓ`, row `r` is the basis vector at the first coordinate of `(amalgamEquiv m n).symm (π r)`.
-/
def extendAmalgamLeft {m n ℓ : ℕ} {R : Type*} [Zero R] [One R] (_hℓ : ℓ ≤ m * n)
    (π : Equiv.Perm (Fin (m * n))) (A : Matrix (Fin ℓ) (Fin m) R) :
    Matrix (Fin (m * n)) (Fin m) R :=
  Matrix.of fun r i ↦
    if hr : r.1 < ℓ then A ⟨r.1, hr⟩ i
    else Pi.single (M := fun _ ↦ R) ((amalgamEquiv m n).symm (π r)).1 1 i

/-- Definitional unfolding of `extendAmalgamLeft`. -/
theorem extendAmalgamLeft_def {m n ℓ : ℕ} {R : Type*} [Zero R] [One R] (hℓ : ℓ ≤ m * n)
    (π : Equiv.Perm (Fin (m * n))) (A : Matrix (Fin ℓ) (Fin m) R) :
    extendAmalgamLeft hℓ π A = Matrix.of fun r i ↦
      if hr : r.1 < ℓ then A ⟨r.1, hr⟩ i
      else Pi.single (M := fun _ ↦ R) ((amalgamEquiv m n).symm (π r)).1 1 i := by rfl

/-- Evaluation of `extendAmalgamLeft` on kept rows `r < ℓ`. -/
@[simp]
theorem extendAmalgamLeft_apply_lt {m n ℓ : ℕ} {R : Type*} [Zero R] [One R] (hℓ : ℓ ≤ m * n)
    (π : Equiv.Perm (Fin (m * n))) (A : Matrix (Fin ℓ) (Fin m) R)
    {r : Fin (m * n)} (hr : r.1 < ℓ) (i : Fin m) :
    extendAmalgamLeft hℓ π A r i = A ⟨r.1, hr⟩ i := by
  simp [extendAmalgamLeft_def, hr]

/-- Evaluation of `extendAmalgamLeft` on padded rows `ℓ ≤ r`. -/
@[simp]
theorem extendAmalgamLeft_apply_ge {m n ℓ : ℕ} {R : Type*} [Zero R] [One R] (hℓ : ℓ ≤ m * n)
    (π : Equiv.Perm (Fin (m * n))) (A : Matrix (Fin ℓ) (Fin m) R)
    {r : Fin (m * n)} (hr : ℓ ≤ r.1) (i : Fin m) :
    extendAmalgamLeft hℓ π A r i =
      Pi.single (M := fun _ ↦ R) ((amalgamEquiv m n).symm (π r)).1 1 i := by
  have hnot : ¬ r.1 < ℓ := Nat.not_lt.mpr hr
  simp [extendAmalgamLeft_def, hnot]

/-- Standard-basis row extension of `B : Matrix (Fin ℓ) (Fin n) R` to `Fin (m * n)` rows:
for `r ≥ ℓ`, row `r` is the basis vector at coordinate 2 of `(amalgamEquiv m n).symm (π r)`. -/
def extendAmalgamRight {m n ℓ : ℕ} {R : Type*} [Zero R] [One R] (_hℓ : ℓ ≤ m * n)
    (π : Equiv.Perm (Fin (m * n))) (B : Matrix (Fin ℓ) (Fin n) R) :
    Matrix (Fin (m * n)) (Fin n) R :=
  Matrix.of fun r j ↦
    if hr : r.1 < ℓ then B ⟨r.1, hr⟩ j
    else Pi.single (M := fun _ ↦ R) ((amalgamEquiv m n).symm (π r)).2 1 j

/-- Definitional unfolding of `extendAmalgamRight`. -/
theorem extendAmalgamRight_def {m n ℓ : ℕ} {R : Type*} [Zero R] [One R] (hℓ : ℓ ≤ m * n)
    (π : Equiv.Perm (Fin (m * n))) (B : Matrix (Fin ℓ) (Fin n) R) :
    extendAmalgamRight hℓ π B = Matrix.of fun r j ↦
      if hr : r.1 < ℓ then B ⟨r.1, hr⟩ j
      else Pi.single (M := fun _ ↦ R) ((amalgamEquiv m n).symm (π r)).2 1 j := by rfl

/-- Evaluation of `extendAmalgamRight` on kept rows `r < ℓ`. -/
@[simp]
theorem extendAmalgamRight_apply_lt {m n ℓ : ℕ} {R : Type*} [Zero R] [One R] (hℓ : ℓ ≤ m * n)
    (π : Equiv.Perm (Fin (m * n))) (B : Matrix (Fin ℓ) (Fin n) R)
    {r : Fin (m * n)} (hr : r.1 < ℓ) (j : Fin n) :
    extendAmalgamRight hℓ π B r j = B ⟨r.1, hr⟩ j := by
  simp [extendAmalgamRight_def, hr]

/-- Evaluation of `extendAmalgamRight` on padded rows `ℓ ≤ r`. -/
@[simp]
theorem extendAmalgamRight_apply_ge {m n ℓ : ℕ} {R : Type*} [Zero R] [One R] (hℓ : ℓ ≤ m * n)
    (π : Equiv.Perm (Fin (m * n))) (B : Matrix (Fin ℓ) (Fin n) R)
    {r : Fin (m * n)} (hr : ℓ ≤ r.1) (j : Fin n) :
    extendAmalgamRight hℓ π B r j =
      Pi.single (M := fun _ ↦ R) ((amalgamEquiv m n).symm (π r)).2 1 j := by
  have hnot : ¬ r.1 < ℓ := Nat.not_lt.mpr hr
  simp [extendAmalgamRight_def, hnot]

/-- Block-triangular determinant reduction: padding `A` and `B` with standard basis rows gives
`(extendAmalgamLeft hℓ π A ⋆ extendAmalgamRight hℓ π B).det` equal to
`sign π * (amalgamSubmatrix hℓ π A B).det`. -/
theorem det_extendAmalgam {m n ℓ : ℕ} {R : Type*} [CommRing R] (hℓ : ℓ ≤ m * n)
    (π : Equiv.Perm (Fin (m * n)))
    (A : Matrix (Fin ℓ) (Fin m) R) (B : Matrix (Fin ℓ) (Fin n) R) :
    (extendAmalgamLeft hℓ π A ⋆ extendAmalgamRight hℓ π B).det =
      (Equiv.Perm.sign π : R) * (amalgamSubmatrix hℓ π A B).det := by
  let e : Fin ℓ ⊕ Fin (m * n - ℓ) ≃ Fin (m * n) :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hℓ))
  let M : Matrix (Fin (m * n)) (Fin (m * n)) R :=
    (extendAmalgamLeft hℓ π A ⋆ extendAmalgamRight hℓ π B).submatrix id π
  have hM : M.submatrix e e =
      Matrix.fromBlocks (amalgamSubmatrix hℓ π A B)
        (Matrix.of fun r c ↦ M (e (Sum.inl r)) (e (Sum.inr c)))
        0 (1 : Matrix (Fin (m * n - ℓ)) (Fin (m * n - ℓ)) R) := by
    ext x y
    rcases x with r | t <;> rcases y with c | s
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, M, id_eq, amalgam_apply,
        amalgamSubmatrix_apply]
      have hr : (e (Sum.inl r)).1 < ℓ := by simp [e, r.2]
      rw [extendAmalgamLeft_apply_lt hℓ π A hr, extendAmalgamRight_apply_lt hℓ π B hr]
      congr 2
    · rfl
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, M, id_eq,
        amalgam_apply]
      have ht : ℓ ≤ (e (Sum.inr t)).1 := by simp [e]
      rw [extendAmalgamLeft_apply_ge hℓ π A ht, extendAmalgamRight_apply_ge hℓ π B ht]
      by_cases h1 : ((amalgamEquiv m n).symm (π (e (Sum.inl c)))).1 =
          ((amalgamEquiv m n).symm (π (e (Sum.inr t)))).1
      · by_cases h2 : ((amalgamEquiv m n).symm (π (e (Sum.inl c)))).2 =
            ((amalgamEquiv m n).symm (π (e (Sum.inr t)))).2
        · exfalso
          have hp : (amalgamEquiv m n).symm (π (e (Sum.inl c))) =
              (amalgamEquiv m n).symm (π (e (Sum.inr t))) := Prod.ext h1 h2
          exact Sum.inl_ne_inr (e.injective (π.injective ((amalgamEquiv m n).symm.injective hp)))
        · simp [Pi.single_eq_of_ne h2]
      · simp [Pi.single_eq_of_ne h1]
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, Matrix.one_apply, M, id_eq,
        amalgam_apply]
      have ht : ℓ ≤ (e (Sum.inr t)).1 := by simp [e]
      rw [extendAmalgamLeft_apply_ge hℓ π A ht, extendAmalgamRight_apply_ge hℓ π B ht]
      by_cases hts : t = s
      · subst hts; simp
      · simp only [hts, ↓reduceIte]
        by_cases h1 : ((amalgamEquiv m n).symm (π (e (Sum.inr s)))).1 =
            ((amalgamEquiv m n).symm (π (e (Sum.inr t)))).1
        · by_cases h2 : ((amalgamEquiv m n).symm (π (e (Sum.inr s)))).2 =
              ((amalgamEquiv m n).symm (π (e (Sum.inr t)))).2
          · exfalso
            have hp : (amalgamEquiv m n).symm (π (e (Sum.inr s))) =
                (amalgamEquiv m n).symm (π (e (Sum.inr t))) := Prod.ext h1 h2
            exact hts (Sum.inr.inj (e.injective (π.injective
              ((amalgamEquiv m n).symm.injective hp)))).symm
          · simp [Pi.single_eq_of_ne h2]
        · simp [Pi.single_eq_of_ne h1]
  have hdetM : M.det = (amalgamSubmatrix hℓ π A B).det := by
    rw [← Matrix.det_submatrix_equiv_self e, hM, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one,
      mul_one]
  have hperm : M.det = (Equiv.Perm.sign π : R) *
      (extendAmalgamLeft hℓ π A ⋆ extendAmalgamRight hℓ π B).det := Matrix.det_permute' π _
  have hsq : ((Equiv.Perm.sign π : R)) * (Equiv.Perm.sign π : R) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
  calc
    (extendAmalgamLeft hℓ π A ⋆ extendAmalgamRight hℓ π B).det
        = 1 * (extendAmalgamLeft hℓ π A ⋆ extendAmalgamRight hℓ π B).det := (one_mul _).symm
    _ = (Equiv.Perm.sign π : R) * M.det := by rw [← hsq, mul_assoc, ← hperm]
    _ = (Equiv.Perm.sign π : R) * (amalgamSubmatrix hℓ π A B).det := by rw [hdetM]

/-- **First Amalgam Submatrix Determinant Identity**: expressing `(amalgamSubmatrix hℓ π A B).det`
via Brown's Fayers-matrix expansion of the standard-basis padded amalgam. -/
theorem det_amalgamSubmatrix_eq_sum_fayersPhi {m n ℓ : ℕ} {R : Type*} [CommRing R]
    (hℓ : ℓ ≤ m * n) (π : Equiv.Perm (Fin (m * n)))
    (A : Matrix (Fin ℓ) (Fin m) R) (B : Matrix (Fin ℓ) (Fin n) R) :
    (amalgamSubmatrix hℓ π A B).det =
      (Equiv.Perm.sign π : R) *
        ∑ α : StandardYoungTableau (YoungDiagram.rectangle m n),
          ∑ β : StandardYoungTableau (YoungDiagram.rectangle m n).transpose,
            (fayersPhi (YoungDiagram.rectangle m n) α β : R) *
              rectColMinor (extendAmalgamLeft hℓ π A) α.toTableau *
              rectConjColMinor (extendAmalgamRight hℓ π B) β.toTableau := by
  have hsq : ((Equiv.Perm.sign π : R)) * (Equiv.Perm.sign π : R) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
  rw [← det_amalgam_eq_sum_fayersPhi, det_extendAmalgam, ← mul_assoc, hsq, one_mul]

/-- **Symmetric Amalgam Submatrix Determinant Identity**: expressing
`H_{m, n} * (amalgamSubmatrix hℓ π A B).det` via Brown's antisymmetrized minor sum. -/
theorem brownHookProd_mul_det_amalgamSubmatrix {m n ℓ : ℕ} {R : Type*} [CommRing R]
    (hℓ : ℓ ≤ m * n) (π : Equiv.Perm (Fin (m * n)))
    (A : Matrix (Fin ℓ) (Fin m) R) (B : Matrix (Fin ℓ) (Fin n) R) :
    (brownHookProd m n : R) * (amalgamSubmatrix hℓ π A B).det =
      (Equiv.Perm.sign π : R) *
        ∑ σ : Equiv.Perm (Fin (YoungDiagram.rectangle m n).card),
          (Equiv.Perm.sign σ : R) *
            rectColMinor (extendAmalgamLeft hℓ π A) (YoungTableau.relabel σ
              (StandardYoungTableau.colSuperstandard (YoungDiagram.rectangle m n)).toTableau) *
            rectConjColMinor (extendAmalgamRight hℓ π B) (YoungTableau.relabel
              ((finCongr (YoungDiagram.card_transpose _).symm).permCongr σ)
              (StandardYoungTableau.colSuperstandard
                (YoungDiagram.rectangle m n)).transpose.toTableau) := by
  have hsq : ((Equiv.Perm.sign π : R)) * (Equiv.Perm.sign π : R) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
  rw [← brownHookProd_mul_det_amalgam, det_extendAmalgam]
  calc
    (brownHookProd m n : R) * (amalgamSubmatrix hℓ π A B).det
        = 1 * ((brownHookProd m n : R) * (amalgamSubmatrix hℓ π A B).det) := (one_mul _).symm
    _ = (Equiv.Perm.sign π : R) *
          ((brownHookProd m n : R) * ((Equiv.Perm.sign π : R) *
            (amalgamSubmatrix hℓ π A B).det)) := by rw [← hsq]; ring

/-- Generic variable index type for the `mn × m` left matrix and `mn × n` right matrix. -/
abbrev AmalgamGenVar (m n : ℕ) := Fin (m * n) × Fin m ⊕ Fin (m * n) × Fin n

/-- Generic `mn × m` left matrix with indeterminate entries `a_{r, i}`. -/
noncomputable def genericAmalgamLeft (m n : ℕ) :
    Matrix (Fin (m * n)) (Fin m) (MvPolynomial (AmalgamGenVar m n) ℤ) :=
  Matrix.of fun r i ↦ MvPolynomial.X (Sum.inl (r, i))

/-- Definitional unfolding of `genericAmalgamLeft`. -/
theorem genericAmalgamLeft_def (m n : ℕ) :
    genericAmalgamLeft m n = Matrix.of fun r i ↦ MvPolynomial.X (Sum.inl (r, i)) := by rfl

/-- Entrywise evaluation of `genericAmalgamLeft`. -/
@[simp, grind =]
theorem genericAmalgamLeft_apply (m n : ℕ) (r : Fin (m * n)) (i : Fin m) :
    genericAmalgamLeft m n r i = MvPolynomial.X (Sum.inl (r, i)) := by rfl

/-- Generic `mn × n` right matrix with indeterminate entries `b_{r, j}`. -/
noncomputable def genericAmalgamRight (m n : ℕ) :
    Matrix (Fin (m * n)) (Fin n) (MvPolynomial (AmalgamGenVar m n) ℤ) :=
  Matrix.of fun r j ↦ MvPolynomial.X (Sum.inr (r, j))

/-- Definitional unfolding of `genericAmalgamRight`. -/
theorem genericAmalgamRight_def (m n : ℕ) :
    genericAmalgamRight m n = Matrix.of fun r j ↦ MvPolynomial.X (Sum.inr (r, j)) := by rfl

/-- Entrywise evaluation of `genericAmalgamRight`. -/
@[simp, grind =]
theorem genericAmalgamRight_apply (m n : ℕ) (r : Fin (m * n)) (j : Fin n) :
    genericAmalgamRight m n r j = MvPolynomial.X (Sum.inr (r, j)) := by rfl

/-- Evaluation ring homomorphism specializing the generic matrices `(a_{r,i}, b_{r,j})` to `(A, B)`.
-/
noncomputable def amalgamEvalHom {m n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (m * n)) (Fin m) R) (B : Matrix (Fin (m * n)) (Fin n) R) :
    MvPolynomial (AmalgamGenVar m n) ℤ →+* R :=
  MvPolynomial.eval₂Hom (Int.castRingHom R)
    (Sum.elim (fun p ↦ A p.1 p.2) (fun p ↦ B p.1 p.2))

/-- Definitional unfolding of `amalgamEvalHom`. -/
theorem amalgamEvalHom_def {m n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (m * n)) (Fin m) R) (B : Matrix (Fin (m * n)) (Fin n) R) :
    amalgamEvalHom A B =
      MvPolynomial.eval₂Hom (Int.castRingHom R)
        (Sum.elim (fun p ↦ A p.1 p.2) (fun p ↦ B p.1 p.2)) := by rfl

/-- Evaluation of `amalgamEvalHom A B` on a left indeterminate `a_{r, i}`. -/
@[simp, grind =]
theorem amalgamEvalHom_X_inl {m n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (m * n)) (Fin m) R) (B : Matrix (Fin (m * n)) (Fin n) R)
    (r : Fin (m * n)) (i : Fin m) :
    amalgamEvalHom A B (MvPolynomial.X (Sum.inl (r, i))) = A r i := by
  simp [amalgamEvalHom_def]

/-- Evaluation of `amalgamEvalHom A B` on a right indeterminate `b_{r, j}`. -/
@[simp, grind =]
theorem amalgamEvalHom_X_inr {m n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (m * n)) (Fin m) R) (B : Matrix (Fin (m * n)) (Fin n) R)
    (r : Fin (m * n)) (j : Fin n) :
    amalgamEvalHom A B (MvPolynomial.X (Sum.inr (r, j))) = B r j := by
  simp [amalgamEvalHom_def]

/-- Second-order partial derivative `∂/∂a_{r, i} ∂/∂b_{r, j}` associated to deleting row `r` and
column `c = amalgamEquiv m n (i, j)`. -/
noncomputable def amalgamRowDeriv (m n : ℕ) (r c : Fin (m * n))
    (P : MvPolynomial (AmalgamGenVar m n) ℤ) : MvPolynomial (AmalgamGenVar m n) ℤ :=
  MvPolynomial.pderiv (Sum.inl (r, ((amalgamEquiv m n).symm c).1))
    (MvPolynomial.pderiv (Sum.inr (r, ((amalgamEquiv m n).symm c).2)) P)

/-- Definitional unfolding of `amalgamRowDeriv`. -/
theorem amalgamRowDeriv_def (m n : ℕ) (r c : Fin (m * n))
    (P : MvPolynomial (AmalgamGenVar m n) ℤ) :
    amalgamRowDeriv m n r c P =
      MvPolynomial.pderiv (Sum.inl (r, ((amalgamEquiv m n).symm c).1))
        (MvPolynomial.pderiv (Sum.inr (r, ((amalgamEquiv m n).symm c).2)) P) := by rfl

/-- Iterated partial derivative operator `∏_{t=0}^{mn-ℓ-1} ∂/∂a_{ℓ+t, i_t} ∂/∂b_{ℓ+t, j_t}`
associated to deleting rows `ℓ, …, mn - 1` and columns `π ℓ, …, π (mn - 1)`. -/
noncomputable def iteratedAmalgamPDeriv {m n ℓ : ℕ} (hℓ : ℓ ≤ m * n)
    (π : Equiv.Perm (Fin (m * n))) (P : MvPolynomial (AmalgamGenVar m n) ℤ) :
    MvPolynomial (AmalgamGenVar m n) ℤ :=
  (List.finRange (m * n - ℓ)).foldl
    (fun Q t ↦ amalgamRowDeriv m n ⟨ℓ + t.1, by omega⟩ (π ⟨ℓ + t.1, by omega⟩) Q) P

/-- Definitional unfolding of `iteratedAmalgamPDeriv`. -/
theorem iteratedAmalgamPDeriv_def {m n ℓ : ℕ} (hℓ : ℓ ≤ m * n)
    (π : Equiv.Perm (Fin (m * n))) (P : MvPolynomial (AmalgamGenVar m n) ℤ) :
    iteratedAmalgamPDeriv hℓ π P =
      (List.finRange (m * n - ℓ)).foldl
        (fun Q t ↦ amalgamRowDeriv m n ⟨ℓ + t.1, by omega⟩ (π ⟨ℓ + t.1, by omega⟩) Q) P := by rfl

private noncomputable def rowMonomial (m n : ℕ) (σ : Equiv.Perm (Fin (m * n)))
    (s : Finset (Fin (m * n))) : MvPolynomial (AmalgamGenVar m n) ℤ :=
  ∏ r ∈ s, MvPolynomial.X (Sum.inl (r, ((amalgamEquiv m n).symm (σ r)).1)) *
    MvPolynomial.X (Sum.inr (r, ((amalgamEquiv m n).symm (σ r)).2))

private lemma pderiv_rowMonomial_of_not_mem {m n : ℕ} (σ : Equiv.Perm (Fin (m * n)))
    {s : Finset (Fin (m * n))} {v : AmalgamGenVar m n}
    (hv : Sum.elim Prod.fst Prod.fst v ∉ s) :
    MvPolynomial.pderiv v (rowMonomial m n σ s) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rowMonomial]
  | @insert a s ha ih =>
    rw [rowMonomial, Finset.prod_insert ha, ← rowMonomial, Derivation.leibniz]
    have hnot : Sum.elim Prod.fst Prod.fst v ∉ s := fun h ↦ hv (Finset.mem_insert_of_mem h)
    have hneL : (Sum.inl (a, ((amalgamEquiv m n).symm (σ a)).1) : AmalgamGenVar m n) ≠ v := by
      intro h; subst h; exact hv (Finset.mem_insert_self a s)
    have hneR : (Sum.inr (a, ((amalgamEquiv m n).symm (σ a)).2) : AmalgamGenVar m n) ≠ v := by
      intro h; subst h; exact hv (Finset.mem_insert_self a s)
    rw [ih hnot, Derivation.leibniz, MvPolynomial.pderiv_X_of_ne hneL,
      MvPolynomial.pderiv_X_of_ne hneR]
    simp

private lemma amalgamRowDeriv_rowMonomial {m n : ℕ} (σ : Equiv.Perm (Fin (m * n)))
    {s : Finset (Fin (m * n))} {r₀ c₀ : Fin (m * n)} (hr₀ : r₀ ∈ s) :
    amalgamRowDeriv m n r₀ c₀ (rowMonomial m n σ s) =
      if σ r₀ = c₀ then rowMonomial m n σ (s.erase r₀) else 0 := by
  classical
  rw [amalgamRowDeriv_def, rowMonomial, ← Finset.mul_prod_erase s _ hr₀, ← rowMonomial]
  set i₀ := ((amalgamEquiv m n).symm c₀).1
  set j₀ := ((amalgamEquiv m n).symm c₀).2
  set i₁ := ((amalgamEquiv m n).symm (σ r₀)).1
  set j₁ := ((amalgamEquiv m n).symm (σ r₀)).2
  have hnot_r : MvPolynomial.pderiv (Sum.inr (r₀, j₀)) (rowMonomial m n σ (s.erase r₀)) = 0 :=
    pderiv_rowMonomial_of_not_mem σ (by simp)
  have hnot_l : MvPolynomial.pderiv (Sum.inl (r₀, i₀)) (rowMonomial m n σ (s.erase r₀)) = 0 :=
    pderiv_rowMonomial_of_not_mem σ (by simp)
  have hneLR : (Sum.inl (r₀, i₁) : AmalgamGenVar m n) ≠ Sum.inr (r₀, j₀) := Sum.inl_ne_inr
  rw [Derivation.leibniz, hnot_r, smul_zero, zero_add, Derivation.leibniz,
    MvPolynomial.pderiv_X_of_ne hneLR, smul_zero, add_zero, smul_eq_mul, smul_eq_mul]
  by_cases hj : j₁ = j₀
  · rw [hj, MvPolynomial.pderiv_X_self, mul_one, Derivation.leibniz, hnot_l, smul_zero, add_zero,
      smul_eq_mul]
    by_cases hi : i₁ = i₀
    · have hσ : σ r₀ = c₀ := (amalgamEquiv m n).symm.injective (Prod.ext hi hj)
      simp only [hσ, ↓reduceIte, hi, MvPolynomial.pderiv_X_self, mul_one]
    · have hσ : σ r₀ ≠ c₀ := fun h ↦ hi (by simp [i₁, i₀, h])
      simp only [hσ, ↓reduceIte,
        MvPolynomial.pderiv_X_of_ne (show (Sum.inl (r₀, i₁) : AmalgamGenVar m n) ≠
          Sum.inl (r₀, i₀) from fun h ↦ hi (Prod.mk.inj (Sum.inl.inj h)).2), mul_zero]
  · have hσ : σ r₀ ≠ c₀ := fun h ↦ hj (by simp [j₁, j₀, h])
    simp only [hσ, ↓reduceIte,
      MvPolynomial.pderiv_X_of_ne (show (Sum.inr (r₀, j₁) : AmalgamGenVar m n) ≠
        Sum.inr (r₀, j₀) from fun h ↦ hj (Prod.mk.inj (Sum.inr.inj h)).2), mul_zero, map_zero]

private lemma amalgamRowDeriv_sum {m n : ℕ} (r c : Fin (m * n)) {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (AmalgamGenVar m n) ℤ) :
    amalgamRowDeriv m n r c (∑ x ∈ s, f x) = ∑ x ∈ s, amalgamRowDeriv m n r c (f x) := by
  simp only [amalgamRowDeriv_def, map_sum]

private lemma amalgamRowDeriv_intCast_mul {m n : ℕ} (r c : Fin (m * n)) (k : ℤ)
    (P : MvPolynomial (AmalgamGenVar m n) ℤ) :
    amalgamRowDeriv m n r c ((k : MvPolynomial (AmalgamGenVar m n) ℤ) * P) =
      (k : MvPolynomial (AmalgamGenVar m n) ℤ) * amalgamRowDeriv m n r c P := by
  simp only [amalgamRowDeriv_def, ← zsmul_eq_mul, map_zsmul]

private lemma foldl_amalgamRowDeriv_sum {m n : ℕ} {ι : Type*} (s : Finset ι)
    (L : List (Fin (m * n) × Fin (m * n)))
    (f : ι → MvPolynomial (AmalgamGenVar m n) ℤ) :
    L.foldl (fun Q p ↦ amalgamRowDeriv m n p.1 p.2 Q) (∑ x ∈ s, f x) =
      ∑ x ∈ s, L.foldl (fun Q p ↦ amalgamRowDeriv m n p.1 p.2 Q) (f x) := by
  induction L generalizing f with
  | nil => rfl
  | cons p L ih =>
    simp only [List.foldl_cons, amalgamRowDeriv_sum]
    exact ih fun x ↦ amalgamRowDeriv m n p.1 p.2 (f x)

private lemma foldl_amalgamRowDeriv_intCast_mul {m n : ℕ}
    (L : List (Fin (m * n) × Fin (m * n))) (k : ℤ)
    (P : MvPolynomial (AmalgamGenVar m n) ℤ) :
    L.foldl (fun Q p ↦ amalgamRowDeriv m n p.1 p.2 Q)
        ((k : MvPolynomial (AmalgamGenVar m n) ℤ) * P) =
      (k : MvPolynomial (AmalgamGenVar m n) ℤ) *
        L.foldl (fun Q p ↦ amalgamRowDeriv m n p.1 p.2 Q) P := by
  induction L generalizing P with
  | nil => rfl
  | cons p L ih =>
    simp only [List.foldl_cons, amalgamRowDeriv_intCast_mul]
    exact ih (amalgamRowDeriv m n p.1 p.2 P)

private lemma foldl_amalgamRowDeriv_zero {m n : ℕ} (L : List (Fin (m * n) × Fin (m * n))) :
    L.foldl (fun Q p ↦ amalgamRowDeriv m n p.1 p.2 Q) 0 = 0 := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    simp only [List.foldl_cons]
    have h0 : amalgamRowDeriv m n p.1 p.2 0 = 0 := by simp [amalgamRowDeriv_def]
    rw [h0, ih]

private lemma foldl_amalgamRowDeriv_rowMonomial {m n : ℕ} (σ : Equiv.Perm (Fin (m * n)))
    (L : List (Fin (m * n) × Fin (m * n))) (s : Finset (Fin (m * n)))
    (hnodup : (L.map Prod.fst).Nodup) (hsub : ∀ p ∈ L, p.1 ∈ s) :
    L.foldl (fun Q p ↦ amalgamRowDeriv m n p.1 p.2 Q) (rowMonomial m n σ s) =
      if ∀ p ∈ L, σ p.1 = p.2 then
        rowMonomial m n σ (s \ (L.map Prod.fst).toFinset)
      else 0 := by
  classical
  induction L generalizing s with
  | nil => simp
  | cons p L ih =>
    rw [List.map_cons, List.nodup_cons] at hnodup
    have hp_mem : p.1 ∈ s := hsub p (List.mem_cons_self ..)
    simp only [List.foldl_cons, amalgamRowDeriv_rowMonomial σ hp_mem]
    by_cases hp : σ p.1 = p.2
    · simp only [hp, ↓reduceIte]
      have hsub' : ∀ q ∈ L, q.1 ∈ s.erase p.1 := fun q hq ↦
        Finset.mem_erase.mpr ⟨fun hEq ↦ hnodup.1 (hEq ▸ List.mem_map_of_mem hq),
          hsub q (List.mem_cons_of_mem p hq)⟩
      rw [ih (s.erase p.1) hnodup.2 hsub']
      by_cases hL : ∀ q ∈ L, σ q.1 = q.2
      · have hAll : ∀ q ∈ p :: L, σ q.1 = q.2 := List.forall_mem_cons.mpr ⟨hp, hL⟩
        simp only [eq_true hL, eq_true hAll, ↓reduceIte]
        congr 1; ext x; simp [Finset.mem_sdiff, List.mem_toFinset, not_or]; tauto
      · have hNotAll : ¬ ∀ q ∈ p :: L, σ q.1 = q.2 := fun h ↦ hL (List.forall_mem_cons.mp h).2
        simp only [hL, hNotAll, ↓reduceIte]
    · have hNotAll : ¬ ∀ q ∈ p :: L, σ q.1 = q.2 := fun h ↦ hp (List.forall_mem_cons.mp h).1
      simp only [hp, hNotAll, ↓reduceIte, foldl_amalgamRowDeriv_zero]

/-- **Iterated Partial-Derivative Identity**: differentiating
`det (genericAmalgamLeft m n ⋆ genericAmalgamRight m n)` with respect to the pairs
`(a_{ℓ+t, i_t}, b_{ℓ+t, j_t})` for `t = 0, …, mn - ℓ - 1` produces
`sign π * det (amalgamSubmatrix hℓ π A_gen B_gen)`, completely eliminating all variables from
rows `ℓ, …, mn - 1`. -/
theorem iteratedAmalgamPDeriv_det_amalgam {m n ℓ : ℕ} (hℓ : ℓ ≤ m * n)
    (π : Equiv.Perm (Fin (m * n))) :
    iteratedAmalgamPDeriv hℓ π (genericAmalgamLeft m n ⋆ genericAmalgamRight m n).det =
      (Equiv.Perm.sign π : MvPolynomial (AmalgamGenVar m n) ℤ) *
        (amalgamSubmatrix hℓ π
          ((genericAmalgamLeft m n).submatrix (Fin.castLE hℓ) id)
          ((genericAmalgamRight m n).submatrix (Fin.castLE hℓ) id)).det := by
  classical
  let L : List (Fin (m * n) × Fin (m * n)) :=
    (List.finRange (m * n - ℓ)).map fun t ↦ (⟨ℓ + t.1, by omega⟩, π ⟨ℓ + t.1, by omega⟩)
  have hfold : ∀ P, iteratedAmalgamPDeriv hℓ π P =
      L.foldl (fun Q p ↦ amalgamRowDeriv m n p.1 p.2 Q) P := fun P ↦ by
    rw [iteratedAmalgamPDeriv_def, List.foldl_map]
  have hdet_gen : (genericAmalgamLeft m n ⋆ genericAmalgamRight m n).det =
      ∑ σ : Equiv.Perm (Fin (m * n)),
        (Equiv.Perm.sign σ : MvPolynomial (AmalgamGenVar m n) ℤ) *
          rowMonomial m n σ Finset.univ := by
    rw [← Matrix.det_transpose, Matrix.det_apply']
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rfl
  have hnodup : (L.map Prod.fst).Nodup := by
    rw [List.map_map]
    refine (List.nodup_finRange (m * n - ℓ)).map ?_
    intro t₁ t₂ h
    simp only [Function.comp_apply, Fin.mk.injEq] at h
    exact Fin.ext (by omega)
  have hL_iff : ∀ σ : Equiv.Perm (Fin (m * n)),
      (∀ p ∈ L, σ p.1 = p.2) ↔ ∀ r : Fin (m * n), ℓ ≤ r.1 → σ r = π r := fun σ ↦ by
    constructor
    · intro h r hr
      exact h (r, π r) (List.mem_map.mpr ⟨⟨r.1 - ℓ, by omega⟩, List.mem_finRange _,
        Prod.ext (Fin.ext (by dsimp; omega)) (congrArg π (Fin.ext (by dsimp; omega)))⟩)
    · intro h p hp
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hp
      exact h ⟨ℓ + t.1, by omega⟩ (Nat.le_add_right ℓ t.1)
  have hsdiff : (Finset.univ : Finset (Fin (m * n))) \ (L.map Prod.fst).toFinset =
      Finset.univ.image (Fin.castLE hℓ) := by
    ext r
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, List.mem_toFinset, List.mem_map,
      Finset.mem_image, L]
    constructor
    · intro hr
      have hlt : r.1 < ℓ := by
        by_contra hge
        exact hr ⟨(r, π r), ⟨⟨r.1 - ℓ, by omega⟩, List.mem_finRange _,
          Prod.ext (Fin.ext (by dsimp; omega)) (congrArg π (Fin.ext (by dsimp; omega)))⟩, rfl⟩
      exact ⟨⟨r.1, hlt⟩, rfl⟩
    · rintro ⟨r', rfl⟩ ⟨_, ⟨t, _, rfl⟩, heq⟩
      have hv := congrArg Fin.val heq
      have hr' : r'.1 < ℓ := r'.2
      simp only [Fin.val_castLE] at hv
      omega
  rw [hfold, hdet_gen, foldl_amalgamRowDeriv_sum]
  have hterm : ∀ σ : Equiv.Perm (Fin (m * n)),
      L.foldl (fun Q p ↦ amalgamRowDeriv m n p.1 p.2 Q)
        ((Equiv.Perm.sign σ : MvPolynomial (AmalgamGenVar m n) ℤ) *
          rowMonomial m n σ Finset.univ) =
        if ∀ r : Fin (m * n), ℓ ≤ r.1 → σ r = π r then
          (Equiv.Perm.sign σ : MvPolynomial (AmalgamGenVar m n) ℤ) *
            rowMonomial m n σ (Finset.univ.image (Fin.castLE hℓ))
        else 0 := fun σ ↦ by
    rw [foldl_amalgamRowDeriv_intCast_mul,
      foldl_amalgamRowDeriv_rowMonomial σ L Finset.univ hnodup (fun _ _ ↦ Finset.mem_univ _),
      hsdiff]
    by_cases h : ∀ r : Fin (m * n), ℓ ≤ r.1 → σ r = π r
    · simp only [eq_true ((hL_iff σ).mpr h), eq_true h, ↓reduceIte]
    · have h' : ¬ ∀ p ∈ L, σ p.1 = p.2 := fun hL ↦ h ((hL_iff σ).mp hL)
      simp only [h', h, ↓reduceIte, mul_zero]
  simp_rw [hterm]
  rw [← det_extendAmalgam hℓ π
    ((genericAmalgamLeft m n).submatrix (Fin.castLE hℓ) id)
    ((genericAmalgamRight m n).submatrix (Fin.castLE hℓ) id),
    ← Matrix.det_transpose, Matrix.det_apply']
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [Matrix.transpose_apply]
  by_cases h : ∀ r : Fin (m * n), ℓ ≤ r.1 → σ r = π r
  · simp only [eq_true h, ↓reduceIte]
    congr 1
    have hsplit := (Finset.prod_filter_mul_prod_filter_not
      (s := (Finset.univ : Finset (Fin (m * n))))
      (p := fun r : Fin (m * n) ↦ r.1 < ℓ)
      (f := fun r ↦ (extendAmalgamLeft hℓ π ((genericAmalgamLeft m n).submatrix (Fin.castLE hℓ) id)
        ⋆ extendAmalgamRight hℓ π
          ((genericAmalgamRight m n).submatrix (Fin.castLE hℓ) id)) r (σ r))).symm
    rw [hsplit]
    have hge1 : ∏ r ∈ Finset.univ.filter (fun r : Fin (m * n) ↦ ¬ r.1 < ℓ),
        (extendAmalgamLeft hℓ π ((genericAmalgamLeft m n).submatrix (Fin.castLE hℓ) id) ⋆
          extendAmalgamRight hℓ π ((genericAmalgamRight m n).submatrix (Fin.castLE hℓ) id))
          r (σ r) = 1 := Finset.prod_eq_one fun r hr ↦ by
      have hge : ℓ ≤ r.1 := Nat.le_of_not_lt (Finset.mem_filter.mp hr).2
      simp only [amalgam_apply, extendAmalgamLeft_apply_ge hℓ π _ hge,
        extendAmalgamRight_apply_ge hℓ π _ hge, h r hge, Pi.single_eq_same, mul_one]
    rw [hge1, mul_one]
    have hflt : Finset.univ.filter (fun r : Fin (m * n) ↦ r.1 < ℓ) =
        Finset.univ.image (Fin.castLE hℓ) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hr ↦ ⟨⟨r.1, hr⟩, rfl⟩, fun ⟨r', hr'⟩ ↦ hr' ▸ r'.2⟩
    rw [hflt, rowMonomial]
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    obtain ⟨r', _, rfl⟩ := Finset.mem_image.mp hr
    simp [amalgam_apply]
  · simp only [h, ↓reduceIte]
    push Not at h
    obtain ⟨r₀, hr₀, hne⟩ := h
    have hzero : (extendAmalgamLeft hℓ π ((genericAmalgamLeft m n).submatrix (Fin.castLE hℓ) id) ⋆
        extendAmalgamRight hℓ π ((genericAmalgamRight m n).submatrix (Fin.castLE hℓ) id))
        r₀ (σ r₀) = 0 := by
      simp only [amalgam_apply, extendAmalgamLeft_apply_ge hℓ π _ hr₀,
        extendAmalgamRight_apply_ge hℓ π _ hr₀]
      by_cases h1 : ((amalgamEquiv m n).symm (σ r₀)).1 = ((amalgamEquiv m n).symm (π r₀)).1
      · by_cases h2 : ((amalgamEquiv m n).symm (σ r₀)).2 = ((amalgamEquiv m n).symm (π r₀)).2
        · exact (hne ((amalgamEquiv m n).symm.injective (Prod.ext h1 h2))).elim
        · simp [Pi.single_eq_of_ne h2]
      · simp [Pi.single_eq_of_ne h1]
    rw [Finset.prod_eq_zero (Finset.mem_univ r₀) hzero, mul_zero]

/-- Evaluating `iteratedAmalgamPDeriv hℓ π (det (A_gen ⋆ B_gen))` at any matrices `A₀, B₀` yields
`sign π * det (amalgamSubmatrix hℓ π A₀[0..ℓ-1] B₀[0..ℓ-1])`, independently of rows `ℓ, …, mn-1`.
-/
theorem amalgamEvalHom_iteratedAmalgamPDeriv_det {m n ℓ : ℕ} {R : Type*} [CommRing R]
    (hℓ : ℓ ≤ m * n) (π : Equiv.Perm (Fin (m * n)))
    (A₀ : Matrix (Fin (m * n)) (Fin m) R) (B₀ : Matrix (Fin (m * n)) (Fin n) R) :
    amalgamEvalHom A₀ B₀
        (iteratedAmalgamPDeriv hℓ π (genericAmalgamLeft m n ⋆ genericAmalgamRight m n).det) =
      (Equiv.Perm.sign π : R) *
        (amalgamSubmatrix hℓ π (A₀.submatrix (Fin.castLE hℓ) id)
          (B₀.submatrix (Fin.castLE hℓ) id)).det := by
  rw [iteratedAmalgamPDeriv_det_amalgam, map_mul, map_intCast, RingHom.map_det]
  congr 1; refine congrArg Matrix.det (Matrix.ext fun r c ↦ ?_)
  simp [RingHom.mapMatrix_apply]

/-! ### 3. Application to `V^{hom}_{N, k + l}` (Theorem 2.9) -/

/-- Rectangular multivariable Vandermonde matrix of size `ℓ × (N + 1)^k` in `k` variables. -/
def rectMultiVandermonde (N k ℓ : ℕ) {R : Type*} [CommSemiring R]
    (w : Fin ℓ → Fin k → R) : Matrix (Fin ℓ) (Fin ((N + 1) ^ k)) R :=
  Matrix.of fun r c ↦ ∏ i : Fin k, w r i ^ (finFunctionFinEquiv.symm c i).1

/-- Definitional unfolding of `rectMultiVandermonde`. -/
theorem rectMultiVandermonde_def (N k ℓ : ℕ) {R : Type*} [CommSemiring R]
    (w : Fin ℓ → Fin k → R) :
    rectMultiVandermonde N k ℓ w =
      Matrix.of fun r c ↦ ∏ i : Fin k, w r i ^ (finFunctionFinEquiv.symm c i).1 := by rfl

/-- Entrywise evaluation of `rectMultiVandermonde`. -/
@[simp, grind =]
theorem rectMultiVandermonde_apply (N k ℓ : ℕ) {R : Type*} [CommSemiring R]
    (w : Fin ℓ → Fin k → R) (r : Fin ℓ) (c : Fin ((N + 1) ^ k)) :
    rectMultiVandermonde N k ℓ w r c =
      ∏ i : Fin k, w r i ^ (finFunctionFinEquiv.symm c i).1 := by rfl

private lemma homExponent_coord_lt {N r : ℕ} {e : Fin r → ℕ} (he : e ∈ homExponents N r)
    (i : Fin r) : e i < N + 1 :=
  Nat.lt_succ_of_le
    ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans
      (mem_homExponents.mp he))

/-- Injective column embedding of the homogeneous monomials of degree `≤ N` in `k + l` variables
into the `(N + 1)^k * (N + 1)^l` columns of the amalgamated rectangular Vandermonde matrix. -/
noncomputable def homSplitColEmb (N k l : ℕ) :
    Fin (homDim N (k + l)) ↪ Fin ((N + 1) ^ k * (N + 1) ^ l) :=
  ⟨fun j ↦
    let e := homExponentsEquiv N (k + l) j
    amalgamEquiv ((N + 1) ^ k) ((N + 1) ^ l)
      (finFunctionFinEquiv fun i : Fin k ↦ ⟨e.1 (Fin.castAdd l i), homExponent_coord_lt e.2 _⟩,
       finFunctionFinEquiv fun i : Fin l ↦ ⟨e.1 (Fin.natAdd k i), homExponent_coord_lt e.2 _⟩),
   fun j₁ j₂ h ↦ by
     have hp := (amalgamEquiv ((N + 1) ^ k) ((N + 1) ^ l)).injective h
     have hL := finFunctionFinEquiv.injective (congrArg Prod.fst hp)
     have hR := finFunctionFinEquiv.injective (congrArg Prod.snd hp)
     apply (homExponentsEquiv N (k + l)).injective
     apply Subtype.ext; ext idx
     refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) idx
     · exact congrArg Fin.val (congrFun hL i)
     · exact congrArg Fin.val (congrFun hR i)⟩

/-- Dimension inequality `homDim N (k + l) ≤ (N + 1)^k * (N + 1)^l`. -/
theorem homDim_add_le (N k l : ℕ) : homDim N (k + l) ≤ (N + 1) ^ k * (N + 1) ^ l := by
  simpa using Fintype.card_le_of_injective (homSplitColEmb N k l) (homSplitColEmb N k l).injective

/-- Column permutation placing the `homDim N (k + l)` homogeneous columns first and the remaining
columns in increasing order. -/
noncomputable def homSplitColPerm (N k l : ℕ) : Equiv.Perm (Fin ((N + 1) ^ k * (N + 1) ^ l)) :=
  let kept := Finset.univ.image (homSplitColEmb N k l)
  let del := (Finset.univ : Finset (Fin ((N + 1) ^ k * (N + 1) ^ l))) \ kept
  have hcard : del.card = (N + 1) ^ k * (N + 1) ^ l - homDim N (k + l) := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injective _ (homSplitColEmb N k l).injective, Finset.card_univ,
      Fintype.card_fin]
  let colDel : Fin ((N + 1) ^ k * (N + 1) ^ l - homDim N (k + l)) ↪
      Fin ((N + 1) ^ k * (N + 1) ^ l) :=
    ⟨fun t ↦ (del.orderIsoOfFin hcard t).1,
     fun _ _ h ↦ (del.orderIsoOfFin hcard).injective (Subtype.ext h)⟩
  amalgamColPerm (homDim_add_le N k l) (homSplitColEmb N k l) colDel fun a b h ↦ by
    have hmem : homSplitColEmb N k l a ∈ del := h ▸ (del.orderIsoOfFin hcard b).2
    exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_image_of_mem _ (Finset.mem_univ a))

/-- Realization of `homVandermonde` in `k + l` variables as an amalgam submatrix of rectangular
Vandermonde matrices depending separately on the first `k` and last `l` variables. -/
theorem homVandermonde_eq_amalgamSubmatrix {N k l : ℕ} {R : Type*} [CommSemiring R]
    (z : Fin (homDim N (k + l)) → Fin (k + l) → R) :
    homVandermonde z =
      amalgamSubmatrix (homDim_add_le N k l) (homSplitColPerm N k l)
        (rectMultiVandermonde N k (homDim N (k + l)) fun r i ↦ z r (Fin.castAdd l i))
        (rectMultiVandermonde N l (homDim N (k + l)) fun r i ↦ z r (Fin.natAdd k i)) := by
  ext r c
  simp only [homVandermonde_apply, amalgamSubmatrix_apply, homSplitColPerm, amalgamColPerm_lt,
    rectMultiVandermonde_apply]
  change ∏ i : Fin (k + l), z r i ^ (homExponentsEquiv N (k + l) c).1 i = _
  rw [Fin.prod_univ_add]
  have hEmb : (amalgamEquiv ((N + 1) ^ k) ((N + 1) ^ l)).symm (homSplitColEmb N k l c) =
      (finFunctionFinEquiv fun i : Fin k ↦
          ⟨(homExponentsEquiv N (k + l) c).1 (Fin.castAdd l i),
            homExponent_coord_lt (homExponentsEquiv N (k + l) c).2 _⟩,
       finFunctionFinEquiv fun i : Fin l ↦
          ⟨(homExponentsEquiv N (k + l) c).1 (Fin.natAdd k i),
            homExponent_coord_lt (homExponentsEquiv N (k + l) c).2 _⟩) :=
    (amalgamEquiv ((N + 1) ^ k) ((N + 1) ^ l)).symm_apply_apply _
  rw [hEmb]
  simp only [Equiv.symm_apply_apply]

/-- **Homogeneous Vandermonde Determinant (First Formula)**: the homogeneous multivariable
Vandermonde determinant $\det V^{\mathrm{hom}}_{N, k + l}(\underline{z}_1, \dots,
\underline{z}_\ell)$ expands as an explicit $\mathbb{Z}$-linear combination of products of
degenerate Vandermonde minors in which the first `k` variables and last `l` variables separate. -/
theorem det_homVandermonde_eq_sum_fayersPhi {N k l : ℕ} {R : Type*} [CommRing R]
    (z : Fin (homDim N (k + l)) → Fin (k + l) → R) :
    (homVandermonde z).det =
      (Equiv.Perm.sign (homSplitColPerm N k l) : R) *
        ∑ α : StandardYoungTableau (YoungDiagram.rectangle ((N + 1) ^ k) ((N + 1) ^ l)),
          ∑ β : StandardYoungTableau
              (YoungDiagram.rectangle ((N + 1) ^ k) ((N + 1) ^ l)).transpose,
            (fayersPhi (YoungDiagram.rectangle ((N + 1) ^ k) ((N + 1) ^ l)) α β : R) *
              rectColMinor (extendAmalgamLeft (homDim_add_le N k l) (homSplitColPerm N k l)
                (rectMultiVandermonde N k (homDim N (k + l)) fun r i ↦ z r (Fin.castAdd l i)))
                α.toTableau *
              rectConjColMinor (extendAmalgamRight (homDim_add_le N k l) (homSplitColPerm N k l)
                (rectMultiVandermonde N l (homDim N (k + l)) fun r i ↦ z r (Fin.natAdd k i)))
                β.toTableau := by
  rw [homVandermonde_eq_amalgamSubmatrix z, det_amalgamSubmatrix_eq_sum_fayersPhi]

/-- **Homogeneous Vandermonde Determinant (Symmetric Formula)**: multiplying
$\det V^{\mathrm{hom}}_{N, k + l}$ by $H_{(N+1)^k, (N+1)^l}$ yields the antisymmetrized
separated-variable minor sum. -/
theorem brownHookProd_mul_det_homVandermonde {N k l : ℕ} {R : Type*} [CommRing R]
    (z : Fin (homDim N (k + l)) → Fin (k + l) → R) :
    (brownHookProd ((N + 1) ^ k) ((N + 1) ^ l) : R) * (homVandermonde z).det =
      (Equiv.Perm.sign (homSplitColPerm N k l) : R) *
        ∑ σ : Equiv.Perm
            (Fin (YoungDiagram.rectangle ((N + 1) ^ k) ((N + 1) ^ l)).card),
          (Equiv.Perm.sign σ : R) *
            rectColMinor (extendAmalgamLeft (homDim_add_le N k l) (homSplitColPerm N k l)
              (rectMultiVandermonde N k (homDim N (k + l)) fun r i ↦ z r (Fin.castAdd l i)))
              (YoungTableau.relabel σ (StandardYoungTableau.colSuperstandard
                (YoungDiagram.rectangle ((N + 1) ^ k) ((N + 1) ^ l))).toTableau) *
            rectConjColMinor (extendAmalgamRight (homDim_add_le N k l) (homSplitColPerm N k l)
              (rectMultiVandermonde N l (homDim N (k + l)) fun r i ↦ z r (Fin.natAdd k i)))
              (YoungTableau.relabel
                ((finCongr (YoungDiagram.card_transpose _).symm).permCongr σ)
                (StandardYoungTableau.colSuperstandard
                  (YoungDiagram.rectangle ((N + 1) ^ k) ((N + 1) ^ l))).transpose.toTableau) := by
  rw [homVandermonde_eq_amalgamSubmatrix z, brownHookProd_mul_det_amalgamSubmatrix]

/-! ### 4. Partial-Derivative Realizations of Examples 5.1 and 5.2 -/

private lemma amalgamEquiv_symm_eq {m n : ℕ} (c : Fin (m * n)) (p : Fin m × Fin n)
    (h1 : c.val % m = p.1.val) (h2 : c.val / m = p.2.val) :
    (amalgamEquiv m n).symm c = p :=
  Prod.ext (Fin.ext ((amalgamEquiv_symm_fst_val c).trans h1))
    (Fin.ext ((amalgamEquiv_symm_snd_val c).trans h2))

private def sepPerm33 : Equiv.Perm (Fin (3 * 3)) where
  toFun := (![0, 1, 3, 2, 4, 6, 7, 8, 5] : Fin 9 → Fin 9)
  invFun := (![0, 1, 3, 2, 4, 8, 5, 6, 7] : Fin 9 → Fin 9)
  left_inv := by decide
  right_inv := by decide

private lemma sign_sepPerm33 : Equiv.Perm.sign sepPerm33 = 1 := by decide

private def colPerm33 : Equiv.Perm (Fin (3 * 3)) where
  toFun := (![0, 1, 2, 4, 5, 8, 3, 6, 7] : Fin 9 → Fin 9)
  invFun := (![0, 1, 2, 6, 3, 4, 7, 8, 5] : Fin 9 → Fin 9)
  left_inv := by decide
  right_inv := by decide

private lemma sign_colPerm33 : Equiv.Perm.sign colPerm33 = -1 := by decide

/-- **Separated Conic Partial-Derivative Realization**: taking the six partial derivatives
`∂/∂a_{8,2} ∂/∂a_{7,2} ∂/∂a_{6,1} ∂/∂b_{6,2} ∂/∂b_{7,2} ∂/∂b_{8,1}` (0-indexed for
`a_{9,3}, a_{8,3}, a_{7,2}, b_{7,3}, b_{8,3}, b_{9,2}`) of `det(A ⋆ B)` for `9 × 3` matrices and
specializing `a_{i, j} = x_i^j`, `b_{i, j} = y_i^j` on the first six rows gives
`det V^{hom}_{2,2}(p_1, …, p_6)`. -/
theorem pderiv_amalgam_three_three_separate {R : Type*} [CommRing R]
    (p : Fin 6 → R × R)
    (A₀ B₀ : Matrix (Fin (3 * 3)) (Fin 3) R)
    (hA : ∀ (i : Fin 6) (j : Fin 3), A₀ ⟨i.1, by omega⟩ j = (p i).1 ^ j.1)
    (hB : ∀ (i : Fin 6) (j : Fin 3), B₀ ⟨i.1, by omega⟩ j = (p i).2 ^ j.1) :
    amalgamEvalHom A₀ B₀
      (MvPolynomial.pderiv (Sum.inl (8, 2))
        (MvPolynomial.pderiv (Sum.inl (7, 2))
          (MvPolynomial.pderiv (Sum.inl (6, 1))
            (MvPolynomial.pderiv (Sum.inr (6, 2))
              (MvPolynomial.pderiv (Sum.inr (7, 2))
                (MvPolynomial.pderiv (Sum.inr (8, 1))
                  (genericAmalgamLeft 3 3 ⋆ genericAmalgamRight 3 3).det)))))) =
      (pascalConicMatrix p).det := by
  have hℓ : (6 : ℕ) ≤ 3 * 3 := by omega
  have hiter :
      MvPolynomial.pderiv (Sum.inl (8, 2))
        (MvPolynomial.pderiv (Sum.inl (7, 2))
          (MvPolynomial.pderiv (Sum.inl (6, 1))
            (MvPolynomial.pderiv (Sum.inr (6, 2))
              (MvPolynomial.pderiv (Sum.inr (7, 2))
                (MvPolynomial.pderiv (Sum.inr (8, 1))
                  (genericAmalgamLeft 3 3 ⋆ genericAmalgamRight 3 3).det))))) =
      iteratedAmalgamPDeriv hℓ sepPerm33
        (genericAmalgamLeft 3 3 ⋆ genericAmalgamRight 3 3).det := by
    rw [iteratedAmalgamPDeriv_def]
    have hfin : List.finRange (3 * 3 - 6) = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] := by
      decide
    rw [hfin]
    simp only [List.foldl_cons, List.foldl_nil, amalgamRowDeriv_def]
    have h6 : (amalgamEquiv 3 3).symm (sepPerm33 ⟨6, by decide⟩) = (1, 2) :=
      amalgamEquiv_symm_eq _ _ (by decide) (by decide)
    have h7 : (amalgamEquiv 3 3).symm (sepPerm33 ⟨7, by decide⟩) = (2, 2) :=
      amalgamEquiv_symm_eq _ _ (by decide) (by decide)
    have h8 : (amalgamEquiv 3 3).symm (sepPerm33 ⟨8, by decide⟩) = (2, 1) :=
      amalgamEquiv_symm_eq _ _ (by decide) (by decide)
    rw [h6, h7, h8]
    dsimp only
    rw [MvPolynomial.pderiv_comm (Sum.inr (7, 2)) (Sum.inr (8, 1)),
      MvPolynomial.pderiv_comm (Sum.inr (6, 2)) (Sum.inr (8, 1)),
      MvPolynomial.pderiv_comm (Sum.inl (6, 1)) (Sum.inr (8, 1)),
      MvPolynomial.pderiv_comm (Sum.inl (7, 2)) (Sum.inr (8, 1)),
      MvPolynomial.pderiv_comm (Sum.inr (6, 2)) (Sum.inr (7, 2)),
      MvPolynomial.pderiv_comm (Sum.inl (6, 1)) (Sum.inr (7, 2))]
    rfl
  rw [hiter, amalgamEvalHom_iteratedAmalgamPDeriv_det hℓ sepPerm33 A₀ B₀, sign_sepPerm33]
  simp only [Units.val_one, Int.cast_one, one_mul]
  refine congrArg Matrix.det (Matrix.ext fun r c ↦ ?_)
  simp only [amalgamSubmatrix_apply, Matrix.submatrix_apply, id_eq, pascalConicMatrix_apply]
  have hAr : ∀ j : Fin 3, A₀ (Fin.castLE hℓ r) j = (p r).1 ^ j.1 := fun j ↦ hA r j
  have hBr : ∀ j : Fin 3, B₀ (Fin.castLE hℓ r) j = (p r).2 ^ j.1 := fun j ↦ hB r j
  rw [hAr, hBr]
  have hsep : ∀ c : Fin 6,
      (amalgamEquiv 3 3).symm (sepPerm33 (Fin.castLE (by decide : 6 ≤ 3 * 3) c)) =
      (![(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2)] : Fin 6 → Fin 3 × Fin 3) c := fun c ↦ by
    fin_cases c <;> exact amalgamEquiv_symm_eq _ _ (by decide) (by decide)
  rw [hsep c]
  fin_cases c <;> simp [sq]

/-- **Collinear Conic Partial-Derivative Realization**: taking the six partial derivatives
`∂/∂a_{6,0} ∂/∂a_{7,0} ∂/∂a_{8,1} ∂/∂b_{6,1} ∂/∂b_{7,2} ∂/∂b_{8,2}` (0-indexed for
`a_{7,1}, a_{8,1}, a_{9,2}, b_{7,2}, b_{8,3}, b_{9,3}`) of `det(A ⋆ B)` for `9 × 3` matrices and
specializing `a_{i, ·} = b_{i, ·} = (1, x_i, y_i)` on the first six rows gives
`- det V^{hom}_{2,2}(p_1, …, p_6)`. -/
theorem pderiv_amalgam_three_three_collinear {R : Type*} [CommRing R]
    (p : Fin 6 → R × R)
    (A₀ B₀ : Matrix (Fin (3 * 3)) (Fin 3) R)
    (hA : ∀ i : Fin 6, A₀ ⟨i.1, by omega⟩ = ![1, (p i).1, (p i).2])
    (hB : ∀ i : Fin 6, B₀ ⟨i.1, by omega⟩ = ![1, (p i).1, (p i).2]) :
    amalgamEvalHom A₀ B₀
      (MvPolynomial.pderiv (Sum.inl (6, 0))
        (MvPolynomial.pderiv (Sum.inl (7, 0))
          (MvPolynomial.pderiv (Sum.inl (8, 1))
            (MvPolynomial.pderiv (Sum.inr (6, 1))
              (MvPolynomial.pderiv (Sum.inr (7, 2))
                (MvPolynomial.pderiv (Sum.inr (8, 2))
                  (genericAmalgamLeft 3 3 ⋆ genericAmalgamRight 3 3).det)))))) =
      -(pascalConicMatrix p).det := by
  have hℓ : (6 : ℕ) ≤ 3 * 3 := by omega
  have hiter :
      MvPolynomial.pderiv (Sum.inl (6, 0))
        (MvPolynomial.pderiv (Sum.inl (7, 0))
          (MvPolynomial.pderiv (Sum.inl (8, 1))
            (MvPolynomial.pderiv (Sum.inr (6, 1))
              (MvPolynomial.pderiv (Sum.inr (7, 2))
                (MvPolynomial.pderiv (Sum.inr (8, 2))
                  (genericAmalgamLeft 3 3 ⋆ genericAmalgamRight 3 3).det))))) =
      iteratedAmalgamPDeriv hℓ colPerm33
        (genericAmalgamLeft 3 3 ⋆ genericAmalgamRight 3 3).det := by
    rw [iteratedAmalgamPDeriv_def]
    have hfin : List.finRange (3 * 3 - 6) = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] := by
      decide
    rw [hfin]
    simp only [List.foldl_cons, List.foldl_nil, amalgamRowDeriv_def]
    have h6 : (amalgamEquiv 3 3).symm (colPerm33 ⟨6, by decide⟩) = (0, 1) :=
      amalgamEquiv_symm_eq _ _ (by decide) (by decide)
    have h7 : (amalgamEquiv 3 3).symm (colPerm33 ⟨7, by decide⟩) = (0, 2) :=
      amalgamEquiv_symm_eq _ _ (by decide) (by decide)
    have h8 : (amalgamEquiv 3 3).symm (colPerm33 ⟨8, by decide⟩) = (1, 2) :=
      amalgamEquiv_symm_eq _ _ (by decide) (by decide)
    rw [h6, h7, h8]
    dsimp only
    rw [MvPolynomial.pderiv_comm (Sum.inl (7, 0)) (Sum.inl (8, 1)),
      MvPolynomial.pderiv_comm (Sum.inl (6, 0)) (Sum.inl (8, 1)),
      MvPolynomial.pderiv_comm (Sum.inr (7, 2)) (Sum.inr (8, 2)),
      MvPolynomial.pderiv_comm (Sum.inr (6, 1)) (Sum.inr (8, 2)),
      MvPolynomial.pderiv_comm (Sum.inl (7, 0)) (Sum.inr (8, 2)),
      MvPolynomial.pderiv_comm (Sum.inl (6, 0)) (Sum.inr (8, 2)),
      MvPolynomial.pderiv_comm (Sum.inl (6, 0)) (Sum.inl (7, 0)),
      MvPolynomial.pderiv_comm (Sum.inr (6, 1)) (Sum.inr (7, 2)),
      MvPolynomial.pderiv_comm (Sum.inl (6, 0)) (Sum.inr (7, 2))]
    rfl
  rw [hiter, amalgamEvalHom_iteratedAmalgamPDeriv_det hℓ colPerm33 A₀ B₀, sign_colPerm33]
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
  refine congrArg Neg.neg (congrArg Matrix.det (Matrix.ext fun r c ↦ ?_))
  simp only [amalgamSubmatrix_apply, Matrix.submatrix_apply, id_eq, pascalConicMatrix_apply]
  have hAr : A₀ (Fin.castLE hℓ r) = ![1, (p r).1, (p r).2] := hA r
  have hBr : B₀ (Fin.castLE hℓ r) = ![1, (p r).1, (p r).2] := hB r
  rw [hAr, hBr]
  have hcol : ∀ c : Fin 6,
      (amalgamEquiv 3 3).symm (colPerm33 (Fin.castLE (by decide : 6 ≤ 3 * 3) c)) =
      (![(0, 0), (1, 0), (2, 0), (1, 1), (2, 1), (2, 2)] : Fin 6 → Fin 3 × Fin 3) c := fun c ↦ by
    fin_cases c <;> exact amalgamEquiv_symm_eq _ _ (by decide) (by decide)
  rw [hcol c]
  fin_cases c <;> simp [sq, mul_comm]

end Papers.arxiv_2604_20390
