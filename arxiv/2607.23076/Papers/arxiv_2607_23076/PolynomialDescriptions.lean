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

import Mathlib.Tactic.Ring

/-!
# Polynomial Relations, Rational Descriptions, and Zariski Density of Graphs

This module formalizes the definitions and reduction lemmas for polynomial relations, finite
polynomial and rational-function descriptions, and affine Zariski density of graphs from
Sections 2, 4, and 6 of Feihu Liu's *"On the Frobenius Number of Quotients of Numerical
Semigroups"* (`arXiv:2607.23076`):

1. **Polynomial relations and finite polynomial descriptions (`def:polynomial-description`)**:
   - `Papers.arxiv_2607_23076.HasPolyRelation`,
     `Papers.arxiv_2607_23076.HasFinitePolyDescription`,
     `Papers.arxiv_2607_23076.hasPolyRelation_of_hasFinitePolyDescription`.
2. **Finite rational-function descriptions (`cor:rational`, `cor:no-finite-rational`)**:
   - `Papers.arxiv_2607_23076.RationalEvalAt`,
     `Papers.arxiv_2607_23076.HasFiniteRationalDescription`,
     `Papers.arxiv_2607_23076.hasPolyRelation_of_hasFiniteRationalDescription`.
3. **Zariski density of graphs (`def:zariski`)**:
   - `Papers.arxiv_2607_23076.graphPoint`,
     `Papers.arxiv_2607_23076.graphSet`,
     `Papers.arxiv_2607_23076.dense_affineZariski_graphSet_iff`.

## Main declarations

- `Papers.arxiv_2607_23076.HasPolyRelation`,
  `Papers.arxiv_2607_23076.hasPolyRelation_iff`,
  `Papers.arxiv_2607_23076.HasFinitePolyDescription`,
  `Papers.arxiv_2607_23076.hasFinitePolyDescription_iff`,
  `Papers.arxiv_2607_23076.hasPolyRelation_of_hasFinitePolyDescription`.
- `Papers.arxiv_2607_23076.RationalEvalAt`,
  `Papers.arxiv_2607_23076.rationalEvalAt_iff`,
  `Papers.arxiv_2607_23076.HasFiniteRationalDescription`,
  `Papers.arxiv_2607_23076.hasFiniteRationalDescription_iff`,
  `Papers.arxiv_2607_23076.hasPolyRelation_of_hasFiniteRationalDescription`.
- `Papers.arxiv_2607_23076.graphPoint`, `Papers.arxiv_2607_23076.graphPoint_def`,
  `Papers.arxiv_2607_23076.graphSet`, `Papers.arxiv_2607_23076.graphSet_def`,
  `Papers.arxiv_2607_23076.dense_affineZariski_graphSet_iff`.

## Source correspondence

Source: `FNQuotientNoExist.tex` (`arXiv:2607.23076`).

- `\label{def:polynomial-description}`: `HasPolyRelation`, `HasFinitePolyDescription`,
  `hasPolyRelation_of_hasFinitePolyDescription`.
- `\label{def:zariski}`: `graphPoint`, `graphSet`, `dense_affineZariski_graphSet_iff`.
- `\label{cor:rational}`, `\label{cor:no-finite-rational}`: `RationalEvalAt`,
  `HasFiniteRationalDescription`, `hasPolyRelation_of_hasFiniteRationalDescription`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_23076

section PolynomialAndRationalDescriptions

/-- A function `H : (Fin n → ℕ) → ℂ` satisfies a polynomial relation on `D ⊆ ℕ^n` if there is a
nonzero polynomial `F ∈ ℂ[X_1, …, X_n, Y]` vanishing at `(x_1, …, x_n, H(x))` for all `x ∈ D`. -/
def HasPolyRelation {n : ℕ} (D : Set (Fin n → ℕ)) (H : (Fin n → ℕ) → ℂ) : Prop :=
  ∃ F : MvPolynomial (Fin (n + 1)) ℂ,
    F ≠ 0 ∧ ∀ x ∈ D, MvPolynomial.eval (Fin.snoc (fun i ↦ (x i : ℂ)) (H x)) F = 0

/-- Unfolding characterization of `HasPolyRelation`. -/
theorem hasPolyRelation_iff {n : ℕ} (D : Set (Fin n → ℕ)) (H : (Fin n → ℕ) → ℂ) :
    HasPolyRelation D H ↔
      ∃ F : MvPolynomial (Fin (n + 1)) ℂ,
        F ≠ 0 ∧ ∀ x ∈ D, MvPolynomial.eval (Fin.snoc (fun i ↦ (x i : ℂ)) (H x)) F = 0 :=
  Iff.rfl

/-- A function `H : (Fin n → ℕ) → ℂ` admits a finite polynomial description on `D ⊆ ℕ^n` if there
are finitely many polynomials `f_1, …, f_m ∈ ℂ[X_1, …, X_n]` such that for every `x ∈ D`,
`H(x) = f_i(x)` for at least one `i`. -/
def HasFinitePolyDescription {n : ℕ} (D : Set (Fin n → ℕ)) (H : (Fin n → ℕ) → ℂ) : Prop :=
  ∃ (m : ℕ) (f : Fin m → MvPolynomial (Fin n) ℂ),
    ∀ x ∈ D, ∃ i : Fin m, H x = MvPolynomial.eval (fun j ↦ (x j : ℂ)) (f i)

/-- Unfolding characterization of `HasFinitePolyDescription`. -/
theorem hasFinitePolyDescription_iff {n : ℕ} (D : Set (Fin n → ℕ)) (H : (Fin n → ℕ) → ℂ) :
    HasFinitePolyDescription D H ↔
      ∃ (m : ℕ) (f : Fin m → MvPolynomial (Fin n) ℂ),
        ∀ x ∈ D, ∃ i : Fin m, H x = MvPolynomial.eval (fun j ↦ (x j : ℂ)) (f i) :=
  Iff.rfl

private lemma X_last_sub_rename_ne_zero {n : ℕ} (g : MvPolynomial (Fin n) ℂ) :
    (MvPolynomial.X (Fin.last n) - MvPolynomial.rename Fin.castSucc g :
      MvPolynomial (Fin (n + 1)) ℂ) ≠ 0 := by
  intro hzero
  have hc := congrArg (fun p : MvPolynomial (Fin (n + 1)) ℂ ↦
    p.coeff (Finsupp.single (Fin.last n) 1)) hzero
  have hsub : (MvPolynomial.X (Fin.last n) - MvPolynomial.rename Fin.castSucc g :
      MvPolynomial (Fin (n + 1)) ℂ).coeff (Finsupp.single (Fin.last n) 1) =
      (MvPolynomial.X (Fin.last n) : MvPolynomial (Fin (n + 1)) ℂ).coeff
        (Finsupp.single (Fin.last n) 1) -
      (MvPolynomial.rename Fin.castSucc g).coeff (Finsupp.single (Fin.last n) 1) := by
    change AddMonoidAlgebra.coeff
      (MvPolynomial.X (Fin.last n) - MvPolynomial.rename Fin.castSucc g)
      (Finsupp.single (Fin.last n) 1) = _
    rw [AddMonoidAlgebra.coeff_sub]
    rfl
  have hzero_c : (0 : MvPolynomial (Fin (n + 1)) ℂ).coeff (Finsupp.single (Fin.last n) 1) = 0 :=
    rfl
  rw [hsub, hzero_c, MvPolynomial.coeff_X] at hc
  simp only [↓reduceIte] at hc
  have hnot : ¬ ∃ u : Fin n →₀ ℕ, Finsupp.mapDomain Fin.castSucc u =
      Finsupp.single (Fin.last n) 1 := by
    rintro ⟨u, hu⟩
    have hlast := congrArg (fun d : Fin (n + 1) →₀ ℕ ↦ d (Fin.last n)) hu
    rw [Finsupp.single_eq_same, Finsupp.mapDomain_of_notMem_range] at hlast
    · exact Nat.zero_ne_one hlast
    · rintro ⟨j, hj⟩
      exact Fin.castSucc_ne_last j hj
  rw [MvPolynomial.coeff_rename_eq_zero _ _ _ (fun u hu ↦ False.elim (hnot ⟨u, hu⟩)),
    sub_zero] at hc
  exact one_ne_zero hc

/-- Any finite polynomial description produces a nonzero polynomial relation
`∏_i (Y - f_i(X_1, …, X_n)) = 0`. -/
theorem hasPolyRelation_of_hasFinitePolyDescription {n : ℕ} {D : Set (Fin n → ℕ)}
    {H : (Fin n → ℕ) → ℂ} (h : HasFinitePolyDescription D H) :
    HasPolyRelation D H := by
  rcases h with ⟨m, f, hf⟩
  let P : MvPolynomial (Fin (n + 1)) ℂ :=
    ∏ i : Fin m, (MvPolynomial.X (Fin.last n) - MvPolynomial.rename Fin.castSucc (f i))
  refine ⟨P, ?_, fun x hx ↦ ?_⟩
  · dsimp only [P]
    rw [Finset.prod_ne_zero_iff]
    intro i _
    exact X_last_sub_rename_ne_zero (f i)
  · rcases hf x hx with ⟨i, hi⟩
    dsimp only [P]
    rw [map_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp only [map_sub, MvPolynomial.eval_X, Fin.snoc_last, MvPolynomial.eval_rename]
    have hcomp : (Fin.snoc (fun j ↦ (x j : ℂ)) (H x) ∘ Fin.castSucc) = fun j ↦ (x j : ℂ) := by
      funext j
      exact Fin.snoc_castSucc (α := fun _ ↦ ℂ) (H x) (fun j : Fin n ↦ (x j : ℂ)) j
    rw [hcomp, ← hi, sub_self]

/-- A rational function `R ∈ ℂ(X_1, …, X_n)` is defined at `v : Fin n → ℂ` with value `y : ℂ` if
`R = A / B` for polynomials `A, B ∈ ℂ[X_1, …, X_n]` with `B ≠ 0`, `B(v) ≠ 0`, and
`A(v) / B(v) = y`. -/
def RationalEvalAt {n : ℕ} (R : FractionRing (MvPolynomial (Fin n) ℂ))
    (v : Fin n → ℂ) (y : ℂ) : Prop :=
  ∃ A B : MvPolynomial (Fin n) ℂ,
    B ≠ 0 ∧ MvPolynomial.eval v B ≠ 0 ∧
      R = algebraMap _ _ A / algebraMap _ _ B ∧
      MvPolynomial.eval v A / MvPolynomial.eval v B = y

/-- Unfolding characterization of `RationalEvalAt`. -/
theorem rationalEvalAt_iff {n : ℕ} (R : FractionRing (MvPolynomial (Fin n) ℂ))
    (v : Fin n → ℂ) (y : ℂ) :
    RationalEvalAt R v y ↔
      ∃ A B : MvPolynomial (Fin n) ℂ,
        B ≠ 0 ∧ MvPolynomial.eval v B ≠ 0 ∧
          R = algebraMap _ _ A / algebraMap _ _ B ∧
          MvPolynomial.eval v A / MvPolynomial.eval v B = y :=
  Iff.rfl

/-- A function `H : (Fin n → ℕ) → ℂ` admits a finite rational description on `D ⊆ ℕ^n` if there
are finitely many rational functions `R_1, …, R_m ∈ ℂ(X_1, …, X_n)` such that for every `x ∈ D`,
at least one `R_i` is defined at `x` with value `H(x)`. -/
def HasFiniteRationalDescription {n : ℕ} (D : Set (Fin n → ℕ)) (H : (Fin n → ℕ) → ℂ) : Prop :=
  ∃ (m : ℕ) (R : Fin m → FractionRing (MvPolynomial (Fin n) ℂ)),
    ∀ x ∈ D, ∃ i : Fin m, RationalEvalAt (R i) (fun j ↦ (x j : ℂ)) (H x)

/-- Unfolding characterization of `HasFiniteRationalDescription`. -/
theorem hasFiniteRationalDescription_iff {n : ℕ} (D : Set (Fin n → ℕ)) (H : (Fin n → ℕ) → ℂ) :
    HasFiniteRationalDescription D H ↔
      ∃ (m : ℕ) (R : Fin m → FractionRing (MvPolynomial (Fin n) ℂ)),
        ∀ x ∈ D, ∃ i : Fin m, RationalEvalAt (R i) (fun j ↦ (x j : ℂ)) (H x) :=
  Iff.rfl

private lemma nonzero_fraction_rep {n : ℕ} (R : FractionRing (MvPolynomial (Fin n) ℂ)) :
    ∃ A B : MvPolynomial (Fin n) ℂ, B ≠ 0 ∧ R = algebraMap _ _ A / algebraMap _ _ B := by
  obtain ⟨⟨A, ⟨B, hB⟩⟩, hR⟩ := IsLocalization.mk'_surjective
    (nonZeroDivisors (MvPolynomial (Fin n) ℂ)) R
  refine ⟨A, B, nonZeroDivisors.ne_zero hB, ?_⟩
  dsimp only at hR
  rw [← hR, IsFractionRing.mk'_eq_div]

private lemma rename_mul_X_last_sub_rename_ne_zero {n : ℕ}
    {A B : MvPolynomial (Fin n) ℂ} (hB : B ≠ 0) :
    (MvPolynomial.rename Fin.castSucc B * MvPolynomial.X (Fin.last n) -
      MvPolynomial.rename Fin.castSucc A : MvPolynomial (Fin (n + 1)) ℂ) ≠ 0 := by
  intro hzero
  obtain ⟨u, hu⟩ := MvPolynomial.exists_coeff_ne_zero hB
  let d : Fin (n + 1) →₀ ℕ := Finsupp.mapDomain Fin.castSucc u + Finsupp.single (Fin.last n) 1
  have hc := congrArg (fun p : MvPolynomial (Fin (n + 1)) ℂ ↦ p.coeff d) hzero
  have hsub : (MvPolynomial.rename Fin.castSucc B * MvPolynomial.X (Fin.last n) -
      MvPolynomial.rename Fin.castSucc A : MvPolynomial (Fin (n + 1)) ℂ).coeff d =
      (MvPolynomial.rename Fin.castSucc B * MvPolynomial.X (Fin.last n)).coeff d -
      (MvPolynomial.rename Fin.castSucc A).coeff d := by
    change AddMonoidAlgebra.coeff
      (MvPolynomial.rename Fin.castSucc B * MvPolynomial.X (Fin.last n) -
        MvPolynomial.rename Fin.castSucc A) d = _
    rw [AddMonoidAlgebra.coeff_sub]
    rfl
  have hzero_c : (0 : MvPolynomial (Fin (n + 1)) ℂ).coeff d = 0 := rfl
  rw [hsub, hzero_c] at hc
  have hd_last : d (Fin.last n) = 1 := by
    simp only [d, Finsupp.add_apply, Finsupp.single_eq_same]
    rw [Finsupp.mapDomain_of_notMem_range]
    · rintro ⟨j, hj⟩
      exact Fin.castSucc_ne_last j hj
  have hnot_A : ¬ ∃ w : Fin n →₀ ℕ, Finsupp.mapDomain Fin.castSucc w = d := by
    rintro ⟨w, hw⟩
    have h1 := congrArg (fun e : Fin (n + 1) →₀ ℕ ↦ e (Fin.last n)) hw
    rw [hd_last, Finsupp.mapDomain_of_notMem_range] at h1
    · exact Nat.zero_ne_one h1
    · rintro ⟨j, hj⟩
      exact Fin.castSucc_ne_last j hj
  rw [MvPolynomial.coeff_rename_eq_zero _ _ _ (fun w hw ↦ False.elim (hnot_A ⟨w, hw⟩)),
    sub_zero] at hc
  have hmul : (MvPolynomial.rename Fin.castSucc B * MvPolynomial.X (Fin.last n)).coeff d =
      (MvPolynomial.rename Fin.castSucc B).coeff (Finsupp.mapDomain Fin.castSucc u) := by
    rw [MvPolynomial.coeff_mul_X']
    simp [d]
  rw [hmul, MvPolynomial.coeff_rename_mapDomain Fin.castSucc (Fin.castSucc_injective n)] at hc
  exact hu hc

/-- Any finite rational description produces a nonzero polynomial relation
`∏_i (B_i(X_1, …, X_n) Y - A_i(X_1, …, X_n)) = 0`. -/
theorem hasPolyRelation_of_hasFiniteRationalDescription {n : ℕ} {D : Set (Fin n → ℕ)}
    {H : (Fin n → ℕ) → ℂ} (h : HasFiniteRationalDescription D H) :
    HasPolyRelation D H := by
  classical
  rcases h with ⟨m, R, hR⟩
  choose A₀ B₀ hB₀ _ using fun i : Fin m ↦ nonzero_fraction_rep (R i)
  let A : Fin m → MvPolynomial (Fin n) ℂ := fun i ↦
    if hex : ∃ x ∈ D, RationalEvalAt (R i) (fun j ↦ (x j : ℂ)) (H x) then
      Classical.choose hex.choose_spec.2
    else A₀ i
  let B : Fin m → MvPolynomial (Fin n) ℂ := fun i ↦
    if hex : ∃ x ∈ D, RationalEvalAt (R i) (fun j ↦ (x j : ℂ)) (H x) then
      (Classical.choose_spec hex.choose_spec.2).choose
    else B₀ i
  have hB_ne : ∀ i : Fin m, B i ≠ 0 := by
    intro i
    dsimp only [B]
    split_ifs with hex
    · exact (Classical.choose_spec hex.choose_spec.2).choose_spec.1
    · exact hB₀ i
  let P : MvPolynomial (Fin (n + 1)) ℂ :=
    ∏ i : Fin m, (MvPolynomial.rename Fin.castSucc (B i) * MvPolynomial.X (Fin.last n) -
      MvPolynomial.rename Fin.castSucc (A i))
  refine ⟨P, ?_, fun x hx ↦ ?_⟩
  · dsimp only [P]
    rw [Finset.prod_ne_zero_iff]
    intro i _
    exact rename_mul_X_last_sub_rename_ne_zero (hB_ne i)
  · rcases hR x hx with ⟨i, hi⟩
    have hex : ∃ y ∈ D, RationalEvalAt (R i) (fun j ↦ (y j : ℂ)) (H y) := ⟨x, hx, hi⟩
    let A' := Classical.choose hex.choose_spec.2
    let B' := (Classical.choose_spec hex.choose_spec.2).choose
    have hspec' := (Classical.choose_spec hex.choose_spec.2).choose_spec
    have hAi : A i = A' := by dsimp only [A]; split_ifs; rfl
    have hBi : B i = B' := by dsimp only [B]; split_ifs; rfl
    rcases hi with ⟨A₁, B₁, _, hB₁_eval, hR_eq₁, hdiv₁⟩
    rcases hspec' with ⟨hB'_ne, _, hR_eq', _⟩
    have hfrac : algebraMap _ _ A' / algebraMap _ _ B' =
        algebraMap _ _ A₁ / algebraMap _ _ B₁ := hR_eq'.symm.trans hR_eq₁
    have hB'_alg : algebraMap (MvPolynomial (Fin n) ℂ)
        (FractionRing (MvPolynomial (Fin n) ℂ)) B' ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hB'_ne
    have hB₁_alg : algebraMap (MvPolynomial (Fin n) ℂ)
        (FractionRing (MvPolynomial (Fin n) ℂ)) B₁ ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
        fun h0 ↦ hB₁_eval (by simp [h0])
    have hcross_alg : algebraMap (MvPolynomial (Fin n) ℂ)
        (FractionRing (MvPolynomial (Fin n) ℂ)) (A' * B₁) =
        algebraMap (MvPolynomial (Fin n) ℂ)
          (FractionRing (MvPolynomial (Fin n) ℂ)) (A₁ * B') := by
      simp only [map_mul]
      exact (div_eq_div_iff hB'_alg hB₁_alg).mp hfrac
    have hcross : A' * B₁ = A₁ * B' := IsFractionRing.injective _ _ hcross_alg
    let v : Fin n → ℂ := fun j ↦ (x j : ℂ)
    have hcross_eval : MvPolynomial.eval v A' * MvPolynomial.eval v B₁ =
        MvPolynomial.eval v A₁ * MvPolynomial.eval v B' := by
      have hc := congrArg (MvPolynomial.eval v) hcross
      simpa only [map_mul] using hc
    have hBA_eval : MvPolynomial.eval v B' * H x = MvPolynomial.eval v A' := by
      have hA₁ : MvPolynomial.eval v A₁ = H x * MvPolynomial.eval v B₁ :=
        (div_eq_iff hB₁_eval).mp hdiv₁
      apply mul_right_cancel₀ hB₁_eval
      calc MvPolynomial.eval v B' * H x * MvPolynomial.eval v B₁
          = H x * MvPolynomial.eval v B₁ * MvPolynomial.eval v B' := by ring
        _ = MvPolynomial.eval v A₁ * MvPolynomial.eval v B' := by rw [hA₁]
        _ = MvPolynomial.eval v A' * MvPolynomial.eval v B₁ := hcross_eval.symm
    dsimp only [P]
    rw [map_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp only [map_sub, map_mul, MvPolynomial.eval_X, Fin.snoc_last, MvPolynomial.eval_rename,
      hAi, hBi]
    have hcomp : (Fin.snoc v (H x) ∘ Fin.castSucc) = v := by
      funext j
      exact Fin.snoc_castSucc (α := fun _ ↦ ℂ) (H x) v j
    rw [hcomp, hBA_eval, sub_self]

/-- Graph point `(x_1, …, x_n, H(x)) ∈ ℂ^{n + 1}` attached to `x : Fin n → ℕ`. -/
def graphPoint {n : ℕ} (H : (Fin n → ℕ) → ℂ) (x : Fin n → ℕ) : Fin (n + 1) → ℂ :=
  Fin.snoc (fun i ↦ (x i : ℂ)) (H x)

/-- Definitional unfolding of `graphPoint`. -/
theorem graphPoint_def {n : ℕ} (H : (Fin n → ℕ) → ℂ) (x : Fin n → ℕ) :
    graphPoint H x = Fin.snoc (fun i ↦ (x i : ℂ)) (H x) := by
  rfl

/-- Graph subset `{(x_1, …, x_n, H(x)) : x ∈ D} ⊆ ℂ^{n + 1}` of `H` over `D`. -/
def graphSet {n : ℕ} (D : Set (Fin n → ℕ)) (H : (Fin n → ℕ) → ℂ) : Set (Fin (n + 1) → ℂ) :=
  graphPoint H '' D

/-- Definitional unfolding of `graphSet`. -/
theorem graphSet_def {n : ℕ} (D : Set (Fin n → ℕ)) (H : (Fin n → ℕ) → ℂ) :
    graphSet D H = graphPoint H '' D := by
  rfl

/-- The graph of `H` over `D` is Zariski dense in `ℂ^{n + 1}` if and only if `H` satisfies no
nonzero polynomial relation on `D`. -/
theorem dense_affineZariski_graphSet_iff {n : ℕ} (D : Set (Fin n → ℕ)) (H : (Fin n → ℕ) → ℂ) :
    @Dense (Fin (n + 1) → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ (Fin (n + 1)))
      (graphSet D H) ↔ ¬ HasPolyRelation D H := by
  rw [AlgebraicGeometry.dense_affineZariski_iff_vanishingIdeal_eq_bot, Submodule.eq_bot_iff,
    hasPolyRelation_iff]
  push Not
  constructor
  · intro hbot F hF0
    by_contra! hall
    apply hF0
    refine hbot F fun P hP ↦ ?_
    rcases hP with ⟨x, hx, rfl⟩
    rw [MvPolynomial.aeval_def, Algebra.algebraMap_self, MvPolynomial.eval₂_id]
    exact hall x hx
  · intro hno F hF
    by_contra hF0
    obtain ⟨x, hx, hne⟩ := hno F hF0
    exact hne (by
      have hev := hF (graphPoint H x) ⟨x, hx, rfl⟩
      rwa [MvPolynomial.aeval_def, Algebra.algebraMap_self, MvPolynomial.eval₂_id] at hev)

end PolynomialAndRationalDescriptions

end Papers.arxiv_2607_23076
