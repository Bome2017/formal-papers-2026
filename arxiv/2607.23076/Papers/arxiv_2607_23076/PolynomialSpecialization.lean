/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feihu Liu, "On the Frobenius Number of
   Quotients of Numerical Semigroups", arXiv:2607.23076, https://arxiv.org/abs/2607.23076.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Variety.AffineZariski
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Localization.FractionRing

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Polynomial

/-!
# Coordinate Specialization, Root Bounds, Asymptotic Vanishing, and Hyperplane Division

This module develops the multivariate polynomial algebra and asymptotic vanishing lemmas used
in Sections 4, 5, and 6 of Feihu Liu's *"On the Frobenius Number of Quotients of Numerical
Semigroups"* (`arXiv:2607.23076`):

1. **Coordinate equivalence, `Y`-degree, and root bounds**:
   - `Papers.arxiv_2607_23076.finSuccAboveEquivOption`,
     `Papers.arxiv_2607_23076.polyCoordEquiv`.
   - `Papers.arxiv_2607_23076.degLast`, `Papers.arxiv_2607_23076.substLast`,
     `Papers.arxiv_2607_23076.eval_substLast`.
   - `Papers.arxiv_2607_23076.card_roots_le_natDegree` (`lem:root-bound`),
     `Papers.arxiv_2607_23076.card_roots_substLast_le_degLast`.
2. **Coordinate specialization (`lem:specialization`, `lem:specialization2`)**:
   - `Papers.arxiv_2607_23076.specCoord`, `Papers.arxiv_2607_23076.eval_specCoord`,
     `Papers.arxiv_2607_23076.finite_specCoord_eq_zero`,
     `Papers.arxiv_2607_23076.degLast_specCoord_castSucc_le`,
     `Papers.arxiv_2607_23076.finite_specCoord_four_eq_zero`,
     `Papers.arxiv_2607_23076.specialization_three_var`.
3. **Asymptotic vanishing along slopes and hyperplane ideal division**:
   - `Papers.arxiv_2607_23076.eq_zero_of_tendsto_slope_zero` (`lem:asymptotic-vanishing`).
   - `Papers.arxiv_2607_23076.mem_ideal_span_X_one_sub_X_zero_sub_one_iff`
     (`thm:four-variable-ideal` division step).

## Main declarations

- `Papers.arxiv_2607_23076.finSuccAboveEquivOption`,
  `Papers.arxiv_2607_23076.polyCoordEquiv`,
  `Papers.arxiv_2607_23076.polyCoordEquiv_X_same`,
  `Papers.arxiv_2607_23076.polyCoordEquiv_X_succAbove`,
  `Papers.arxiv_2607_23076.polyCoordEquiv_C`.
- `Papers.arxiv_2607_23076.degLast`, `Papers.arxiv_2607_23076.degLast_def`,
  `Papers.arxiv_2607_23076.degLast_eq_degreeOf`,
  `Papers.arxiv_2607_23076.substLast`, `Papers.arxiv_2607_23076.substLast_def`,
  `Papers.arxiv_2607_23076.eval_substLast`,
  `Papers.arxiv_2607_23076.card_roots_le_natDegree`,
  `Papers.arxiv_2607_23076.card_roots_substLast_le_degLast`.
- `Papers.arxiv_2607_23076.specCoord`, `Papers.arxiv_2607_23076.specCoord_def`,
  `Papers.arxiv_2607_23076.eval_specCoord`,
  `Papers.arxiv_2607_23076.finite_specCoord_eq_zero`,
  `Papers.arxiv_2607_23076.degLast_specCoord_castSucc_le`,
  `Papers.arxiv_2607_23076.finite_specCoord_four_eq_zero`,
  `Papers.arxiv_2607_23076.specialization_three_var`.
- `Papers.arxiv_2607_23076.eq_zero_of_tendsto_slope_zero`,
  `Papers.arxiv_2607_23076.mem_ideal_span_X_one_sub_X_zero_sub_one_iff`.

## Source correspondence

Source: `FNQuotientNoExist.tex` (`arXiv:2607.23076`).

- `\label{lem:asymptotic-vanishing}`: `eq_zero_of_tendsto_slope_zero`.
- `\label{lem:root-bound}`: `card_roots_le_natDegree`, `card_roots_substLast_le_degLast`.
- `\label{lem:specialization}`: `finite_specCoord_eq_zero`, `finite_specCoord_four_eq_zero`.
- `\label{lem:specialization2}`: `degLast_specCoord_castSucc_le`, `specialization_three_var`.
- `\label{thm:four-variable-ideal}`: `mem_ideal_span_X_one_sub_X_zero_sub_one_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_23076

section CoordinateEquivAndSpecialization

/-- Coordinate equivalence `Fin (m + 1) ≃ Option (Fin m)` isolating coordinate `k` as `none`
and the remaining coordinates via `k.succAbove`. -/
def finSuccAboveEquivOption {m : ℕ} (k : Fin (m + 1)) : Fin (m + 1) ≃ Option (Fin m) where
  toFun := Fin.succAboveCases k none some
  invFun := Option.elim' k k.succAbove
  left_inv j := by
    revert j
    refine Fin.succAboveCases k ?_ ?_ <;> simp
  right_inv o := by
    rcases o with _ | i <;> simp

/-- Algebra equivalence viewing `R[X_0, …, X_m]` as univariate polynomials in `X_k` over the
remaining `m` variables. -/
noncomputable def polyCoordEquiv (R : Type*) [CommSemiring R] {m : ℕ} (k : Fin (m + 1)) :
    MvPolynomial (Fin (m + 1)) R ≃ₐ[R] Polynomial (MvPolynomial (Fin m) R) :=
  (MvPolynomial.renameEquiv R (finSuccAboveEquivOption k)).trans
    (MvPolynomial.optionEquivLeft R (Fin m))

@[simp]
lemma polyCoordEquiv_X_same (R : Type*) [CommSemiring R] {m : ℕ} (k : Fin (m + 1)) :
    polyCoordEquiv R k (MvPolynomial.X k) = Polynomial.X := by
  simp [polyCoordEquiv, finSuccAboveEquivOption]

@[simp]
lemma polyCoordEquiv_X_succAbove (R : Type*) [CommSemiring R] {m : ℕ} (k : Fin (m + 1))
    (i : Fin m) :
    polyCoordEquiv R k (MvPolynomial.X (k.succAbove i)) = Polynomial.C (MvPolynomial.X i) := by
  simp [polyCoordEquiv, finSuccAboveEquivOption]

@[simp]
lemma polyCoordEquiv_C (R : Type*) [CommSemiring R] {m : ℕ} (k : Fin (m + 1)) (r : R) :
    polyCoordEquiv R k (MvPolynomial.C r) = Polynomial.C (MvPolynomial.C r) := by
  simp [polyCoordEquiv]

/-- Degree of `F ∈ ℂ[X_1, …, X_n, Y]` with respect to the last variable `Y = X_{n + 1}`. -/
noncomputable def degLast {n : ℕ} (F : MvPolynomial (Fin (n + 1)) ℂ) : ℕ :=
  (polyCoordEquiv ℂ (Fin.last n) F).natDegree

/-- Definitional unfolding of `degLast`. -/
theorem degLast_def {n : ℕ} (F : MvPolynomial (Fin (n + 1)) ℂ) :
    degLast F = (polyCoordEquiv ℂ (Fin.last n) F).natDegree := by
  rfl

/-- `degLast F` agrees with `F.degreeOf (Fin.last n)`. -/
theorem degLast_eq_degreeOf {n : ℕ} (F : MvPolynomial (Fin (n + 1)) ℂ) :
    degLast F = F.degreeOf (Fin.last n) := by
  rw [degLast_def, polyCoordEquiv, AlgEquiv.trans_apply, MvPolynomial.natDegree_optionEquivLeft,
    MvPolynomial.renameEquiv_apply]
  have hnone : (none : Option (Fin n)) = finSuccAboveEquivOption (Fin.last n) (Fin.last n) := by
    simp [finSuccAboveEquivOption]
  rw [hnone, MvPolynomial.degreeOf_rename_of_injective
    (finSuccAboveEquivOption (Fin.last n)).injective]

private lemma eval_aeval_self {σ τ : Type*} (v : τ → ℂ) (f : σ → MvPolynomial τ ℂ)
    (F : MvPolynomial σ ℂ) :
    MvPolynomial.eval v (MvPolynomial.aeval f F) =
      MvPolynomial.eval (fun s ↦ MvPolynomial.eval v (f s)) F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p s hp => simp [map_mul, hp]

/-- Algebra endomorphism substituting `Y = Φ(X_1, …, X_n)` into `F ∈ ℂ[X_1, …, X_n, Y]`. -/
noncomputable def substLast {n : ℕ} (Φ : MvPolynomial (Fin n) ℂ) :
    MvPolynomial (Fin (n + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
  MvPolynomial.aeval (Fin.snoc MvPolynomial.X Φ)

/-- Definitional unfolding of `substLast`. -/
theorem substLast_def {n : ℕ} (Φ : MvPolynomial (Fin n) ℂ) :
    substLast Φ = MvPolynomial.aeval (Fin.snoc MvPolynomial.X Φ) := by
  rfl

/-- Evaluation of `substLast Φ F` at `v : Fin n → ℂ`. -/
theorem eval_substLast {n : ℕ} (Φ : MvPolynomial (Fin n) ℂ) (v : Fin n → ℂ)
    (F : MvPolynomial (Fin (n + 1)) ℂ) :
    MvPolynomial.eval v (substLast Φ F) =
      MvPolynomial.eval (Fin.snoc v (MvPolynomial.eval v Φ)) F := by
  rw [substLast_def, eval_aeval_self]
  have hcomp : (fun s : Fin (n + 1) ↦
      MvPolynomial.eval v ((Fin.snoc MvPolynomial.X Φ : Fin (n + 1) → MvPolynomial (Fin n) ℂ) s)) =
      Fin.snoc v (MvPolynomial.eval v Φ) := by
    funext j
    induction j using Fin.lastCases with
    | last => simp
    | cast i => simp
  rw [hcomp]

private lemma substLast_eq_poly_eval {n : ℕ} (Φ : MvPolynomial (Fin n) ℂ)
    (F : MvPolynomial (Fin (n + 1)) ℂ) :
    substLast Φ F = Polynomial.eval Φ (polyCoordEquiv ℂ (Fin.last n) F) := by
  let ψ : Polynomial (MvPolynomial (Fin n) ℂ) →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
    (Polynomial.aeval Φ).restrictScalars ℂ
  change substLast Φ F = (ψ.comp (polyCoordEquiv ℂ (Fin.last n)).toAlgHom) F
  congr 1
  apply MvPolynomial.algHom_ext
  intro j
  induction j using Fin.lastCases with
  | last =>
    simp [ψ, substLast_def]
  | cast i =>
    have hcast : Fin.castSucc i = (Fin.last n).succAbove i :=
      (Fin.succAbove_last_apply i).symm
    change substLast Φ (MvPolynomial.X i.castSucc) =
      ψ (polyCoordEquiv ℂ (Fin.last n) (MvPolynomial.X i.castSucc))
    rw [hcast, polyCoordEquiv_X_succAbove]
    simp [ψ, substLast_def, ← hcast]

/-- **Root bound (`lem:root-bound`)**: a nonzero univariate polynomial `H ∈ K[Y]` over a field `K`
has at most `H.natDegree` distinct roots in `K`. -/
theorem card_roots_le_natDegree {K : Type*} [Field K] {H : Polynomial K} (hH : H ≠ 0)
    (s : Finset K) (hs : ∀ x ∈ s, H.IsRoot x) :
    s.card ≤ H.natDegree := by
  have hle : s.val ≤ H.roots :=
    (Multiset.le_iff_subset s.nodup).mpr fun x hx ↦ (Polynomial.mem_roots hH).mpr (hs x hx)
  exact (Multiset.card_le_card hle).trans H.card_roots'

/-- If `F ∈ ℂ[X_1, …, X_n, Y]` is nonzero and `s ⊆ ℂ[X_1, …, X_n]` is a finite set of polynomials
`Φ` such that `F(X_1, …, X_n, Φ(X_1, …, X_n)) = 0`, then `|s| ≤ degLast F`. -/
theorem card_roots_substLast_le_degLast {n : ℕ} {F : MvPolynomial (Fin (n + 1)) ℂ}
    (hF : F ≠ 0) (s : Finset (MvPolynomial (Fin n) ℂ))
    (hs : ∀ Φ ∈ s, substLast Φ F = 0) :
    s.card ≤ degLast F := by
  let K := FractionRing (MvPolynomial (Fin n) ℂ)
  let ι : MvPolynomial (Fin n) ℂ →+* K := algebraMap (MvPolynomial (Fin n) ℂ) K
  have hι : Function.Injective ι := IsFractionRing.injective (MvPolynomial (Fin n) ℂ) K
  let P : Polynomial (MvPolynomial (Fin n) ℂ) := polyCoordEquiv ℂ (Fin.last n) F
  have hP : P ≠ 0 := by
    intro h0
    apply hF
    exact (polyCoordEquiv ℂ (Fin.last n)).injective (by simp [P, h0])
  let PK : Polynomial K := P.map ι
  have hPK : PK ≠ 0 := by
    intro h0
    apply hP
    exact Polynomial.map_injective ι hι (by simpa [PK] using h0)
  let sK : Finset K := s.image ι
  have hcard : sK.card = s.card := Finset.card_image_of_injective s hι
  have hroots : ∀ z ∈ sK, PK.IsRoot z := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨Φ, hΦ, rfl⟩
    rw [Polynomial.IsRoot, Polynomial.eval_map_algebraMap]
    change Polynomial.aeval (ι Φ) P = 0
    have haeval : Polynomial.aeval (ι Φ) P = ι (Polynomial.eval Φ P) := by
      rw [Polynomial.aeval_def, Polynomial.eval_eq_sum_range, Polynomial.eval₂_eq_sum_range,
        map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [ι, map_mul, map_pow]
    rw [haeval, ← substLast_eq_poly_eval Φ F, hs Φ hΦ, map_zero]
  have hle := card_roots_le_natDegree hPK sK hroots
  rw [hcard, show PK.natDegree = P.natDegree from Polynomial.natDegree_map_eq_of_injective hι P]
    at hle
  exact hle

/-- Specialization morphism setting coordinate `k : Fin (m + 1)` to `t : ℂ`. -/
noncomputable def specCoord {m : ℕ} (k : Fin (m + 1)) (t : ℂ) :
    MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin m) ℂ :=
  MvPolynomial.aeval (Fin.insertNth k (MvPolynomial.C t) MvPolynomial.X)

/-- Definitional unfolding of `specCoord`. -/
theorem specCoord_def {m : ℕ} (k : Fin (m + 1)) (t : ℂ) :
    specCoord k t = MvPolynomial.aeval (Fin.insertNth k (MvPolynomial.C t) MvPolynomial.X) := by
  rfl

/-- Evaluation of `specCoord k t F` at `v : Fin m → ℂ`. -/
theorem eval_specCoord {m : ℕ} (k : Fin (m + 1)) (t : ℂ) (v : Fin m → ℂ)
    (F : MvPolynomial (Fin (m + 1)) ℂ) :
    MvPolynomial.eval v (specCoord k t F) = MvPolynomial.eval (Fin.insertNth k t v) F := by
  rw [specCoord_def, eval_aeval_self]
  have hcomp : (fun j : Fin (m + 1) ↦ MvPolynomial.eval v
      ((Fin.insertNth k (MvPolynomial.C t) MvPolynomial.X :
        Fin (m + 1) → MvPolynomial (Fin m) ℂ) j)) =
      Fin.insertNth k t v := by
    funext j
    revert j
    refine Fin.succAboveCases k ?_ ?_ <;> simp
  rw [hcomp]

private lemma specCoord_eq_poly_eval {m : ℕ} (k : Fin (m + 1)) (t : ℂ)
    (F : MvPolynomial (Fin (m + 1)) ℂ) :
    specCoord k t F = Polynomial.eval (MvPolynomial.C t) (polyCoordEquiv ℂ k F) := by
  let ψ : Polynomial (MvPolynomial (Fin m) ℂ) →ₐ[ℂ] MvPolynomial (Fin m) ℂ :=
    (Polynomial.aeval (MvPolynomial.C t)).restrictScalars ℂ
  change specCoord k t F = (ψ.comp (polyCoordEquiv ℂ k).toAlgHom) F
  congr 1
  apply MvPolynomial.algHom_ext
  intro j
  revert j
  refine Fin.succAboveCases k ?_ ?_
  · simp [ψ, specCoord_def]
  · intro i
    simp [ψ, specCoord_def]

/-- **Specialization nonvanishing (`lem:specialization` and `lem:specialization2`)**: if
`F ∈ ℂ[X_0, …, X_m]` is nonzero, then `specCoord k t F = 0` for only finitely many `t ∈ ℂ`. -/
theorem finite_specCoord_eq_zero {m : ℕ} (k : Fin (m + 1)) {F : MvPolynomial (Fin (m + 1)) ℂ}
    (hF : F ≠ 0) :
    {t : ℂ | specCoord k t F = 0}.Finite := by
  let P : Polynomial (MvPolynomial (Fin m) ℂ) := polyCoordEquiv ℂ k F
  have hP : P ≠ 0 := by
    intro h0
    apply hF
    exact (polyCoordEquiv ℂ k).injective (by simp [P, h0])
  have hlead : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  have hex_v : ∃ v : Fin m → ℂ, MvPolynomial.eval v P.leadingCoeff ≠ 0 := by
    by_contra! hall
    apply hlead
    have hvan : P.leadingCoeff ∈ MvPolynomial.vanishingIdeal ℂ (Set.univ : Set (Fin m → ℂ)) := by
      intro v _
      rw [MvPolynomial.aeval_def, Algebra.algebraMap_self, MvPolynomial.eval₂_id]
      exact hall v
    rwa [MvPolynomial.vanishingIdeal_univ, Submodule.mem_bot] at hvan
  rcases hex_v with ⟨v, hv⟩
  let q : Polynomial ℂ := P.map (MvPolynomial.eval v)
  have hq : q ≠ 0 := by
    intro hq0
    have hc := congrArg (fun p : Polynomial ℂ ↦ p.coeff P.natDegree) hq0
    rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hc
    exact hv hc
  refine q.roots.toFinset.finite_toSet.subset fun t ht ↦ ?_
  rw [Set.mem_ofPred_eq] at ht
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq, Polynomial.IsRoot]
  have hev : q.eval t = MvPolynomial.eval v (specCoord k t F) := by
    rw [specCoord_eq_poly_eval k t F]
    change Polynomial.eval t (P.map (MvPolynomial.eval v)) =
      MvPolynomial.eval v (Polynomial.eval (MvPolynomial.C t) P)
    rw [Polynomial.eval_map, Polynomial.eval_eq_sum_range, Polynomial.eval₂_eq_sum_range, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [map_mul, map_pow]
  rw [hev, ht, map_zero]

private lemma specCoord_monomial {m : ℕ} (k : Fin (m + 1)) (t : ℂ) (d : Fin (m + 1) →₀ ℕ)
    (c : ℂ) :
    specCoord k t (MvPolynomial.monomial d c) =
      MvPolynomial.monomial
        (d.comapDomain k.succAbove (Fin.succAbove_right_injective (p := k)).injOn)
        (c * t ^ d k) := by
  classical
  have hinj : Function.Injective k.succAbove := Fin.succAbove_right_injective (p := k)
  rw [specCoord_def, MvPolynomial.aeval_monomial, MvPolynomial.monomial_eq]
  rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
  rw [← Finset.prod_mul_prod_compl {k}]
  have hsing : ∏ j ∈ ({k} : Finset (Fin (m + 1))),
      (Fin.insertNth k (MvPolynomial.C t) MvPolynomial.X j) ^ d j =
      MvPolynomial.C (t ^ d k) := by
    simp [map_pow]
  have hcompl : ∏ j ∈ ({k} : Finset (Fin (m + 1)))ᶜ,
      (Fin.insertNth k (MvPolynomial.C t) MvPolynomial.X j) ^ d j =
      ∏ i : Fin m, MvPolynomial.X i ^ d (k.succAbove i) := by
    refine (Finset.prod_bij (fun (i : Fin m) _ ↦ k.succAbove i) ?_ ?_ ?_ ?_).symm
    · intro i _
      rw [Finset.mem_compl, Finset.mem_singleton]
      exact Fin.succAbove_ne k i
    · intro i₁ _ i₂ _ h
      exact hinj h
    · intro j hj
      rw [Finset.mem_compl, Finset.mem_singleton] at hj
      revert j hj
      refine Fin.succAboveCases k ?_ ?_
      · intro h0
        exact False.elim (h0 rfl)
      · intro i _
        exact ⟨i, Finset.mem_univ i, rfl⟩
    · intro i _
      simp
  have hprod_eq : (∏ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) ℂ) ^
        (d.comapDomain k.succAbove hinj.injOn i)) =
      ∏ i : Fin m, MvPolynomial.X i ^ d (k.succAbove i) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Finsupp.comapDomain_apply]
  have hfin_prod : (d.comapDomain k.succAbove hinj.injOn).prod
      (fun i e ↦ (MvPolynomial.X i : MvPolynomial (Fin m) ℂ) ^ e) =
      ∏ i : Fin m, MvPolynomial.X i ^
        (d.comapDomain k.succAbove hinj.injOn i) := by
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
  rw [hsing, hcompl, ← hprod_eq, ← hfin_prod, MvPolynomial.algebraMap_eq]
  simp only [map_mul]
  ring

/-- **Specialization degree bound (`lem:specialization2`)**: specializing any parameter variable
`k.castSucc` (`k : Fin (n + 1)`) at `t : ℂ` cannot increase the `Y`-degree `degLast`. -/
theorem degLast_specCoord_castSucc_le {n : ℕ} (k : Fin (n + 1)) (t : ℂ)
    (F : MvPolynomial (Fin (n + 2)) ℂ) :
    degLast (specCoord k.castSucc t F) ≤ degLast F := by
  classical
  rw [degLast_eq_degreeOf, degLast_eq_degreeOf, MvPolynomial.degreeOf_le_iff]
  intro m hm
  have hsum : F = ∑ d ∈ F.support, MvPolynomial.monomial d (F.coeff d) :=
    (MvPolynomial.support_sum_monomial_coeff F).symm
  have hcoeff_ne : (∑ d ∈ F.support,
      specCoord k.castSucc t (MvPolynomial.monomial d (F.coeff d))).coeff m ≠ 0 := by
    rw [← map_sum, ← hsum]
    exact MvPolynomial.mem_support_iff.mp hm
  rw [MvPolynomial.coeff_sum] at hcoeff_ne
  obtain ⟨d, hd, hmd_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff_ne
  have hmd : m ∈ (specCoord k.castSucc t (MvPolynomial.monomial d (F.coeff d))).support :=
    MvPolynomial.mem_support_iff.mpr hmd_ne
  rw [specCoord_monomial] at hmd
  have hmeq : m = d.comapDomain k.castSucc.succAbove
      (Fin.succAbove_right_injective (p := k.castSucc)).injOn :=
    Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hmd)
  rw [hmeq, Finsupp.comapDomain_apply]
  have hlast : k.castSucc.succAbove (Fin.last n) = Fin.last (n + 1) :=
    Fin.succAbove_ne_last_last (Fin.castSucc_lt_last k).ne
  rw [hlast]
  exact MvPolynomial.degreeOf_le_iff.mp le_rfl d hd

/-- **Four-variable specialization (`lem:specialization`)**: for nonzero
`F ∈ ℂ[X_1, X_2, X_3, Y]`, `F(X_1, X_2, q, Y)` vanishes for only finitely many `q ∈ ℂ`. -/
theorem finite_specCoord_four_eq_zero {F : MvPolynomial (Fin 4) ℂ} (hF : F ≠ 0) :
    {q : ℂ | specCoord (2 : Fin 4) q F = 0}.Finite :=
  finite_specCoord_eq_zero (2 : Fin 4) hF

/-- **Three-variable specialization (`lem:specialization2`)**: for nonzero `F ∈ ℂ[X, T, Y]`,
`F_t(X, Y) = F(X, t, Y)` vanishes for only finitely many `t ∈ ℂ`, and
`degLast F_t ≤ degLast F` for every `t ∈ ℂ`. -/
theorem specialization_three_var {F : MvPolynomial (Fin 3) ℂ} (hF : F ≠ 0) :
    {t : ℂ | specCoord (1 : Fin 3) t F = 0}.Finite ∧
      ∀ t : ℂ, degLast (specCoord (1 : Fin 3) t F) ≤ degLast F :=
  ⟨finite_specCoord_eq_zero (1 : Fin 3) hF,
    fun t ↦ degLast_specCoord_castSucc_le (n := 1) (1 : Fin 2) t F⟩

end CoordinateEquivAndSpecialization

section AsymptoticVanishingAndHyperplane

private lemma deg_fin_two_of_isWeightedHomogeneous {m : Fin 2 →₀ ℕ} {j : ℕ}
    (hw : Finsupp.weight 1 m = j) : m 0 + m 1 = j := by
  have hsum : Finsupp.weight 1 m = ∑ i : Fin 2, m i := by
    change (Finsupp.linearCombination ℕ (1 : Fin 2 → ℕ) m) = _
    rw [Finsupp.linearCombination_apply]
    simpa using (Finsupp.sum_fintype m (fun _ k ↦ k) (fun _ ↦ rfl))
  rw [hsum, Fin.sum_univ_two] at hw
  exact hw

private lemma homogeneousComponent_eval_scale (H : MvPolynomial (Fin 2) ℂ) (j : ℕ)
    (hH : H.IsHomogeneous j) {x y : ℂ} (hx : x ≠ 0) :
    MvPolynomial.eval ![x, y] H =
      x ^ j * Polynomial.eval (y / x)
        (∑ m ∈ H.support, Polynomial.C (H.coeff m) * Polynomial.X ^ (m 1)) := by
  classical
  conv_lhs => rw [← H.support_sum_monomial_coeff, map_sum]
  have heval_sum : Polynomial.eval (y / x)
      (∑ m ∈ H.support, Polynomial.C (H.coeff m) * Polynomial.X ^ m 1) =
      ∑ m ∈ H.support, H.coeff m * (y / x) ^ m 1 := by
    change Polynomial.evalRingHom (y / x)
      (∑ m ∈ H.support, Polynomial.C (H.coeff m) * Polynomial.X ^ m 1) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp
  rw [heval_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hdeg : m 0 + m 1 = j :=
    deg_fin_two_of_isWeightedHomogeneous (hH (MvPolynomial.mem_support_iff.mp hm))
  rw [MvPolynomial.eval_monomial, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _
    (fun _ _ ↦ pow_zero _), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hy : y = x * (y / x) := (mul_div_cancel₀ y hx).symm
  calc H.coeff m * (x ^ m 0 * y ^ m 1)
      = H.coeff m * (x ^ m 0 * (x * (y / x)) ^ m 1) := by rw [← hy]
    _ = H.coeff m * (x ^ (m 0 + m 1) * (y / x) ^ m 1) := by rw [mul_pow, pow_add]; ring
    _ = x ^ j * (H.coeff m * (y / x) ^ m 1) := by rw [hdeg]; ring

private lemma homogeneousComponent_top_ne_zero {σ : Type*} (G : MvPolynomial σ ℂ) (hG : G ≠ 0) :
    MvPolynomial.homogeneousComponent G.totalDegree G ≠ 0 := by
  classical
  have hsupp : G.support.Nonempty := MvPolynomial.support_nonempty.mpr hG
  obtain ⟨m, hm, hdeg⟩ := Finset.exists_mem_eq_sup G.support hsupp Finsupp.degree
  intro hzero
  have hc := congrArg (fun p : MvPolynomial σ ℂ ↦ p.coeff m) hzero
  change (MvPolynomial.homogeneousComponent G.totalDegree G).coeff m = 0 at hc
  have hdeg_tot : m.degree = G.totalDegree := hdeg.symm
  rw [MvPolynomial.coeff_homogeneousComponent] at hc
  simp only [hdeg_tot, ↓reduceIte] at hc
  exact MvPolynomial.mem_support_iff.mp hm hc

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℂ)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦ ∑ i ∈ s, f i n) Filter.atTop (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simpa [Finset.sum_insert hi] using h1.add h2

/-- **Asymptotic vanishing along slopes (`lem:asymptotic-vanishing`)**: if `a < b` in `ℝ` and
`G ∈ ℂ[X_1, X_2]` vanishes along a sequence `(x_n, y_n) ∈ ℝ^2` with `x_n → +∞` and `y_n / x_n → α`
for every `α ∈ (a, b)`, then `G = 0`. -/
theorem eq_zero_of_tendsto_slope_zero {a b : ℝ} (hab : a < b) (G : MvPolynomial (Fin 2) ℂ)
    (hseq : ∀ α ∈ Set.Ioo a b, ∃ x y : ℕ → ℝ,
      Filter.Tendsto x Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun n ↦ y n / x n) Filter.atTop (nhds α) ∧
      ∀ n, MvPolynomial.eval ![((x n : ℝ) : ℂ), ((y n : ℝ) : ℂ)] G = 0) :
    G = 0 := by
  classical
  by_contra hG
  let D := G.totalDegree
  let H : ℕ → MvPolynomial (Fin 2) ℂ := fun j ↦ MvPolynomial.homogeneousComponent j G
  let h : ℕ → Polynomial ℂ := fun j ↦
    ∑ m ∈ (H j).support, Polynomial.C ((H j).coeff m) * Polynomial.X ^ (m 1)
  have hsumG : G = ∑ j ∈ Finset.range (D + 1), H j :=
    (MvPolynomial.sum_homogeneousComponent G).symm
  have hroot_Ioo : ∀ α ∈ Set.Ioo a b, (h D).IsRoot (α : ℂ) := by
    intro α hα
    rcases hseq α hα with ⟨x, y, hx_top, hslope, hvan⟩
    have hx_pos : ∀ᶠ n in Filter.atTop, (0 : ℝ) < x n :=
      hx_top.eventually (Filter.eventually_gt_atTop 0)
    have hinv_real : Filter.Tendsto (fun n ↦ (x n)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hx_top
    have hinv_cplx : Filter.Tendsto (fun n ↦ ((x n : ℝ) : ℂ)⁻¹) Filter.atTop (nhds 0) := by
      have hc := (Complex.continuous_ofReal.tendsto 0).comp hinv_real
      simpa [Function.comp_def] using hc
    have hslope_cplx : Filter.Tendsto (fun n ↦ ((y n : ℝ) : ℂ) / ((x n : ℝ) : ℂ))
        Filter.atTop (nhds (α : ℂ)) := by
      have hc := (Complex.continuous_ofReal.tendsto α).comp hslope
      simpa [Function.comp_def, Complex.ofReal_div] using hc
    have hterm_tendsto : ∀ j ∈ Finset.range D,
        Filter.Tendsto
          (fun n ↦ (((x n : ℝ) : ℂ)⁻¹) ^ (D - j) *
            Polynomial.eval (((y n : ℝ) : ℂ) / ((x n : ℝ) : ℂ)) (h j))
          Filter.atTop (nhds 0) := by
      intro j hj
      have hjD : 1 ≤ D - j := Nat.sub_pos_of_lt (Finset.mem_range.mp hj)
      have hpow : Filter.Tendsto (fun n ↦ (((x n : ℝ) : ℂ)⁻¹) ^ (D - j))
          Filter.atTop (nhds ((0 : ℂ) ^ (D - j))) :=
        (continuous_pow (D - j)).continuousAt.tendsto.comp hinv_cplx
      rw [zero_pow (by omega)] at hpow
      have hev : Filter.Tendsto
          (fun n ↦ Polynomial.eval (((y n : ℝ) : ℂ) / ((x n : ℝ) : ℂ)) (h j))
          Filter.atTop (nhds (Polynomial.eval (α : ℂ) (h j))) :=
        (h j).continuous.continuousAt.tendsto.comp hslope_cplx
      simpa using hpow.mul hev
    have hsum_tendsto : Filter.Tendsto
        (fun n ↦ ∑ j ∈ Finset.range D,
          (((x n : ℝ) : ℂ)⁻¹) ^ (D - j) *
            Polynomial.eval (((y n : ℝ) : ℂ) / ((x n : ℝ) : ℂ)) (h j))
        Filter.atTop (nhds 0) :=
      tendsto_finset_sum_zero (Finset.range D)
        (fun j n ↦ (((x n : ℝ) : ℂ)⁻¹) ^ (D - j) *
          Polynomial.eval (((y n : ℝ) : ℂ) / ((x n : ℝ) : ℂ)) (h j))
        hterm_tendsto
    have htop_tendsto : Filter.Tendsto
        (fun n ↦ Polynomial.eval (((y n : ℝ) : ℂ) / ((x n : ℝ) : ℂ)) (h D))
        Filter.atTop (nhds (Polynomial.eval (α : ℂ) (h D))) :=
      (h D).continuous.continuousAt.tendsto.comp hslope_cplx
    have htot_tendsto : Filter.Tendsto
        (fun n ↦ Polynomial.eval (((y n : ℝ) : ℂ) / ((x n : ℝ) : ℂ)) (h D) +
          ∑ j ∈ Finset.range D,
            (((x n : ℝ) : ℂ)⁻¹) ^ (D - j) *
              Polynomial.eval (((y n : ℝ) : ℂ) / ((x n : ℝ) : ℂ)) (h j))
        Filter.atTop (nhds (Polynomial.eval (α : ℂ) (h D) + 0)) :=
      htop_tendsto.add hsum_tendsto
    rw [add_zero] at htot_tendsto
    have hev_zero : ∀ᶠ n in Filter.atTop,
        Polynomial.eval (((y n : ℝ) : ℂ) / ((x n : ℝ) : ℂ)) (h D) +
          ∑ j ∈ Finset.range D,
            (((x n : ℝ) : ℂ)⁻¹) ^ (D - j) *
              Polynomial.eval (((y n : ℝ) : ℂ) / ((x n : ℝ) : ℂ)) (h j) = 0 := by
      filter_upwards [hx_pos] with n hn
      have hxn : ((x n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn.ne'
      have hG0 : MvPolynomial.eval ![((x n : ℝ) : ℂ), ((y n : ℝ) : ℂ)] G = 0 := hvan n
      rw [hsumG, map_sum, Finset.sum_range_succ, add_comm] at hG0
      have hdiv := congrArg (· * (((x n : ℝ) : ℂ)⁻¹) ^ D) hG0
      rw [zero_mul, add_mul, Finset.sum_mul] at hdiv
      have hD_term : MvPolynomial.eval ![((x n : ℝ) : ℂ), ((y n : ℝ) : ℂ)] (H D) *
          (((x n : ℝ) : ℂ)⁻¹) ^ D =
          Polynomial.eval (((y n : ℝ) : ℂ) / ((x n : ℝ) : ℂ)) (h D) := by
        rw [homogeneousComponent_eval_scale (H D) D
          (MvPolynomial.homogeneousComponent_isHomogeneous D G) hxn]
        have hmul1 : ((x n : ℝ) : ℂ) ^ D * (((x n : ℝ) : ℂ)⁻¹) ^ D = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ hxn, one_pow]
        calc ((x n : ℝ) : ℂ) ^ D * Polynomial.eval (((y n : ℝ) : ℂ) / ((x n : ℝ) : ℂ)) (h D) *
              (((x n : ℝ) : ℂ)⁻¹) ^ D
            = (((x n : ℝ) : ℂ) ^ D * (((x n : ℝ) : ℂ)⁻¹) ^ D) *
                Polynomial.eval (((y n : ℝ) : ℂ) / ((x n : ℝ) : ℂ)) (h D) := by ring
          _ = Polynomial.eval (((y n : ℝ) : ℂ) / ((x n : ℝ) : ℂ)) (h D) := by rw [hmul1, one_mul]
      have hj_terms : ∀ j ∈ Finset.range D,
          MvPolynomial.eval ![((x n : ℝ) : ℂ), ((y n : ℝ) : ℂ)] (H j) *
            (((x n : ℝ) : ℂ)⁻¹) ^ D =
            (((x n : ℝ) : ℂ)⁻¹) ^ (D - j) *
              Polynomial.eval (((y n : ℝ) : ℂ) / ((x n : ℝ) : ℂ)) (h j) := by
        intro j hj
        have hj_le : j ≤ D := Nat.le_of_lt (Finset.mem_range.mp hj)
        rw [homogeneousComponent_eval_scale (H j) j
          (MvPolynomial.homogeneousComponent_isHomogeneous j G) hxn]
        have hsplit : D = j + (D - j) := (Nat.add_sub_of_le hj_le).symm
        have hpow_split : (((x n : ℝ) : ℂ)⁻¹) ^ D =
            (((x n : ℝ) : ℂ)⁻¹) ^ j * (((x n : ℝ) : ℂ)⁻¹) ^ (D - j) := by
          conv_lhs => rw [hsplit, pow_add]
        have hmul1 : ((x n : ℝ) : ℂ) ^ j * (((x n : ℝ) : ℂ)⁻¹) ^ j = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ hxn, one_pow]
        calc ((x n : ℝ) : ℂ) ^ j * Polynomial.eval (((y n : ℝ) : ℂ) / ((x n : ℝ) : ℂ)) (h j) *
              (((x n : ℝ) : ℂ)⁻¹) ^ D
            = (((x n : ℝ) : ℂ) ^ j * (((x n : ℝ) : ℂ)⁻¹) ^ j) *
                ((((x n : ℝ) : ℂ)⁻¹) ^ (D - j) *
                  Polynomial.eval (((y n : ℝ) : ℂ) / ((x n : ℝ) : ℂ)) (h j)) := by
              rw [hpow_split]; ring
          _ = (((x n : ℝ) : ℂ)⁻¹) ^ (D - j) *
                Polynomial.eval (((y n : ℝ) : ℂ) / ((x n : ℝ) : ℂ)) (h j) := by
              rw [hmul1, one_mul]
      rw [hD_term, Finset.sum_congr rfl hj_terms] at hdiv
      exact hdiv
    exact tendsto_nhds_unique htot_tendsto
      (tendsto_const_nhds.congr' (hev_zero.mono fun _ h ↦ h.symm))
  have hinf_roots : {z : ℂ | (h D).IsRoot z}.Infinite := by
    refine ((Set.Ioo_infinite hab).image Complex.ofReal_injective.injOn).mono ?_
    rintro _ ⟨α, hα, rfl⟩
    exact hroot_Ioo α hα
  have hhD_zero : h D = 0 := Polynomial.eq_zero_of_infinite_isRoot (h D) hinf_roots
  have hHD_ne : H D ≠ 0 := homogeneousComponent_top_ne_zero G hG
  obtain ⟨m₀, hm₀⟩ := MvPolynomial.exists_coeff_ne_zero hHD_ne
  have hm₀_supp : m₀ ∈ (H D).support := MvPolynomial.mem_support_iff.mpr hm₀
  have hdeg₀ : m₀ 0 + m₀ 1 = D :=
    deg_fin_two_of_isWeightedHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous D G hm₀)
  have hcoeff := congrArg (fun p : Polynomial ℂ ↦ p.coeff (m₀ 1)) hhD_zero
  rw [Polynomial.coeff_zero] at hcoeff
  dsimp only [h] at hcoeff
  change (Polynomial.lcoeff ℂ (m₀ 1))
    (∑ m ∈ (H D).support, Polynomial.C ((H D).coeff m) * Polynomial.X ^ m 1) = 0 at hcoeff
  rw [map_sum] at hcoeff
  have hsum_single : ∑ m ∈ (H D).support,
      (Polynomial.lcoeff ℂ (m₀ 1)) (Polynomial.C ((H D).coeff m) * Polynomial.X ^ m 1) =
      (H D).coeff m₀ := by
    refine Finset.sum_eq_single_of_mem m₀ hm₀_supp ?_ |>.trans (by
      change (Polynomial.C ((H D).coeff m₀) * Polynomial.X ^ m₀ 1).coeff (m₀ 1) = (H D).coeff m₀
      simp)
    intro m hm hne
    change (Polynomial.C ((H D).coeff m) * Polynomial.X ^ m 1).coeff (m₀ 1) = 0
    rw [Polynomial.coeff_C_mul_X_pow]
    refine ite_eq_right fun heq ↦ False.elim (hne ?_)
    have hdeg_m : m 0 + m 1 = D :=
      deg_fin_two_of_isWeightedHomogeneous
        (MvPolynomial.homogeneousComponent_isHomogeneous D G (MvPolynomial.mem_support_iff.mp hm))
    ext i
    fin_cases i
    · dsimp; omega
    · exact heq.symm
  change ∑ m ∈ (H D).support,
      (Polynomial.lcoeff ℂ (m₀ 1)) (Polynomial.C ((H D).coeff m) * Polynomial.X ^ m 1) = 0 at hcoeff
  rw [hsum_single] at hcoeff
  exact hm₀ hcoeff

/-- **Hyperplane ideal division (`thm:four-variable-ideal`)**: a polynomial
`H ∈ ℂ[X_1, X_2, T, Y]` belongs to `(X_2 - X_1 - 1)` if and only if
`H(X_1, X_1 + 1, T, Y) = 0` in `ℂ[X_1, T, Y]`. -/
theorem mem_ideal_span_X_one_sub_X_zero_sub_one_iff (H : MvPolynomial (Fin 4) ℂ) :
    H ∈ Ideal.span ({MvPolynomial.X 1 - MvPolynomial.X 0 - 1} : Set (MvPolynomial (Fin 4) ℂ)) ↔
      MvPolynomial.aeval
        (![MvPolynomial.X 0, MvPolynomial.X 0 + 1, MvPolynomial.X 1, MvPolynomial.X 2] :
          Fin 4 → MvPolynomial (Fin 3) ℂ) H = 0 := by
  let e := polyCoordEquiv ℂ (1 : Fin 4)
  let a : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 0 + 1
  have hgen : e (MvPolynomial.X 1 - MvPolynomial.X 0 - 1) = Polynomial.X - Polynomial.C a := by
    have h0 : (1 : Fin 4).succAbove 0 = 0 := rfl
    have h1 : e (MvPolynomial.X 1) = Polynomial.X := polyCoordEquiv_X_same ℂ (1 : Fin 4)
    have h2 : e (MvPolynomial.X 0) = Polynomial.C (MvPolynomial.X 0) := by
      rw [← h0]
      exact polyCoordEquiv_X_succAbove ℂ (1 : Fin 4) 0
    have h3 : e 1 = 1 := map_one e
    rw [map_sub, map_sub, h1, h2, h3]
    simp only [a, map_add, map_one]
    ring
  have heval_eq : Polynomial.eval a (e H) =
      MvPolynomial.aeval
        (![MvPolynomial.X 0, MvPolynomial.X 0 + 1, MvPolynomial.X 1, MvPolynomial.X 2] :
          Fin 4 → MvPolynomial (Fin 3) ℂ) H := by
    let ψ : Polynomial (MvPolynomial (Fin 3) ℂ) →ₐ[ℂ] MvPolynomial (Fin 3) ℂ :=
      (Polynomial.aeval a).restrictScalars ℂ
    change (ψ.comp e.toAlgHom) H = _
    congr 1
    apply MvPolynomial.algHom_ext
    intro j
    fin_cases j
    · change Polynomial.eval a (e (MvPolynomial.X ((1 : Fin 4).succAbove 0))) = _
      rw [polyCoordEquiv_X_succAbove, Polynomial.eval_C]
      simp
    · simp [ψ, e, a]
    · change Polynomial.eval a (e (MvPolynomial.X ((1 : Fin 4).succAbove 1))) = _
      rw [polyCoordEquiv_X_succAbove, Polynomial.eval_C]
      simp
    · change Polynomial.eval a (e (MvPolynomial.X ((1 : Fin 4).succAbove 2))) = _
      rw [polyCoordEquiv_X_succAbove, Polynomial.eval_C]
      simp
  have hdvd : (MvPolynomial.X 1 - MvPolynomial.X 0 - 1 ∣ H) ↔
      (e (MvPolynomial.X 1 - MvPolynomial.X 0 - 1) ∣ e H) :=
    ⟨fun ⟨q, hq⟩ ↦ ⟨e q, by rw [hq, map_mul]⟩,
     fun ⟨q, hq⟩ ↦ ⟨e.symm q, by
       have hc := congrArg e.symm hq
       simpa [map_mul] using hc⟩⟩
  rw [Ideal.mem_span_singleton, hdvd, hgen, Polynomial.dvd_iff_isRoot,
    Polynomial.IsRoot, heval_eq]

end AsymptoticVanishingAndHyperplane

end Papers.arxiv_2607_23076
