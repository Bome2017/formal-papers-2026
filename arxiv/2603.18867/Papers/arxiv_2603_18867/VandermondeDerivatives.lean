module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael S. Floater, "A divided difference
   identity for a class of multiple integrals", arXiv:2603.18867,
   https://arxiv.org/abs/2603.18867. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.DividedDifference
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import TauCeti.Analysis.MvPolynomial.Jacobian

/-!
# Partial Derivatives of the Vandermonde Polynomial

This module formalizes Section 3 of Michael S. Floater, *A divided difference identity for a class
of multiple integrals* (`arXiv:2603.18867`), establishing that all sums of pure and mixed partial
derivatives of fixed positive order `k ≤ n` of the `n`-variable Vandermonde polynomial vanish
identically.

## Main declarations

* `Papers.arxiv_2603_18867.omegaPoly`, `Papers.arxiv_2603_18867.esymmEval`: the nodal product
  `∏ i, (u - t i)` and evaluated elementary symmetric polynomials.
* `Papers.arxiv_2603_18867.hasDerivAt_esymmEval_sub`,
  `Papers.arxiv_2603_18867.deriv_esymmEval_sub`,
  `Papers.arxiv_2603_18867.iteratedDeriv_omegaPoly`: differentiation formulas for elementary
  symmetric polynomials of shifted arguments and iterated derivatives of `omegaPoly`.
* `Papers.arxiv_2603_18867.vandermondeMvPoly`, `Papers.arxiv_2603_18867.partialDeriv`,
  `Papers.arxiv_2603_18867.iteratedPartialDeriv`: the multivariate Vandermonde polynomial and
  global coordinate partial derivative operators on `(Fin n → ℝ) → ℝ`.
* `Papers.arxiv_2603_18867.iteratedPartialDeriv_vandermondeProd_of_injective`,
  `Papers.arxiv_2603_18867.iteratedPartialDeriv_n_vandermondeProd`,
  `Papers.arxiv_2603_18867.pderiv_iterate_n_vandermondeMvPoly`: explicit formula for pure
  partial derivatives of `Lagrange.vandermondeProd` at distinct points and vanishing of order `n`.
* `Papers.arxiv_2603_18867.dividedDiff_const_one_eq_zero`,
  `Papers.arxiv_2603_18867.sum_iteratedPartialDeriv_vandermondeProd_eq_zero`,
  `Papers.arxiv_2603_18867.sum_pderiv_iterate_vandermondeMvPoly_eq_zero`: vanishing of sums of
  pure partial derivatives of order `1 ≤ k ≤ n`.
* `Papers.arxiv_2603_18867.mixedPartialList`, `Papers.arxiv_2603_18867.diffOpE`,
  `Papers.arxiv_2603_18867.diffOpP`, `Papers.arxiv_2603_18867.diffOp`,
  `Papers.arxiv_2603_18867.esymmDiffOp`, `Papers.arxiv_2603_18867.psumDiffOp`,
  `Papers.arxiv_2603_18867.diffOp_esymmDiffOp_vandermondeMvPoly`,
  `Papers.arxiv_2603_18867.diffOpE_vandermondeProd_eq_zero`: polynomial differential operators,
  Newton's identities for `diffOp`, and vanishing of sums of mixed partial derivatives of
  `Lagrange.vandermondeProd`.

## Source correspondence

* `ddvand.tex` (Section 3, lines 251–469):
  - Equation `(eq:omega)`: `omegaPoly`.
  - Equation `(eq:elem_seq)`: `esymmEval`, `esymmEval_eq_eval_esymm`.
  - Lemma 1 (`lem:ederivs`): `hasDerivAt_esymmEval_sub`, `deriv_esymmEval_sub`.
  - Lemma 2 (`lem:pderivs`): `iteratedDeriv_omegaPoly`.
  - Lemma 3 (`lem:Vderivs`): `iteratedPartialDeriv_vandermondeProd_of_injective`,
    `iteratedPartialDeriv_vandermondeProd_of_injective_succ`.
  - Equation `(eq:Vderivn)`: `iteratedPartialDeriv_n_vandermondeProd`,
    `pderiv_iterate_n_vandermondeMvPoly`.
  - Lemma 4 (`lem:Vderivsums`): `dividedDiff_const_one_eq_zero`,
    `sum_iteratedPartialDeriv_vandermondeProd_eq_zero`,
    `sum_pderiv_iterate_vandermondeMvPoly_eq_zero`.
  - Equation `(eq:Ek)` and Lemma 5 (`lem:Vmixedderivsums`): `mixedPartialList`, `diffOpE`,
    `diffOpP`, `diffOp`, `diffOp_esymmDiffOp_vandermondeMvPoly`,
    `diffOpE_vandermondeProd_eq_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_18867

open Finset

section OmegaDerivatives

/-- The monic nodal polynomial `∏ i, (u - t i)` associated to a tuple `t : Fin m → ℝ`. -/
def omegaPoly {m : ℕ} (t : Fin m → ℝ) (u : ℝ) : ℝ :=
  ∏ i : Fin m, (u - t i)

/-- Unapplied unfolding equation for `omegaPoly`. -/
theorem omegaPoly_def {m : ℕ} (t : Fin m → ℝ) :
    omegaPoly t = fun u ↦ ∏ i : Fin m, (u - t i) :=
  rfl

/-- Evaluates `omegaPoly t u` as `∏ i : Fin m, (u - t i)`. -/
@[simp, grind =]
theorem omegaPoly_apply {m : ℕ} (t : Fin m → ℝ) (u : ℝ) :
    omegaPoly t u = ∏ i : Fin m, (u - t i) :=
  rfl

/-- `omegaPoly t` is smooth of arbitrary order. -/
theorem contDiff_omegaPoly {m : ℕ} (t : Fin m → ℝ) (r : WithTop ℕ∞) :
    ContDiff ℝ r (omegaPoly t) := by
  unfold omegaPoly
  exact contDiff_prod fun i _ ↦ contDiff_id.sub contDiff_const

/-- The `k`-th elementary symmetric polynomial evaluated at a finite family `t : ι → ℝ`. -/
def esymmEval {ι : Type*} [Fintype ι] (k : ℕ) (t : ι → ℝ) : ℝ :=
  ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset ι), ∏ i ∈ S, t i

/-- Unapplied unfolding equation for `esymmEval`. -/
theorem esymmEval_def {ι : Type*} [Fintype ι] (k : ℕ) :
    esymmEval (ι := ι) k =
      fun t ↦ ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset ι), ∏ i ∈ S, t i :=
  rfl

/-- Evaluates `esymmEval k t` as the sum over `k`-element subsets of `Finset.univ`. -/
@[simp, grind =]
theorem esymmEval_apply {ι : Type*} [Fintype ι] (k : ℕ) (t : ι → ℝ) :
    esymmEval k t = ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset ι), ∏ i ∈ S, t i :=
  rfl

/-- Bridge identifying `esymmEval k t` with `MvPolynomial.eval t (MvPolynomial.esymm ι ℝ k)`. -/
theorem esymmEval_eq_eval_esymm {ι : Type*} [Fintype ι] (k : ℕ) (t : ι → ℝ) :
    esymmEval k t = MvPolynomial.eval t (MvPolynomial.esymm ι ℝ k) := by
  simp [esymmEval, MvPolynomial.esymm]

/-- The `0`-th elementary symmetric evaluation is `1`. -/
theorem esymmEval_zero {ι : Type*} [Fintype ι] (t : ι → ℝ) :
    esymmEval 0 t = 1 := by
  simp [esymmEval]

/-- `esymmEval k t` vanishes when `k` exceeds the number of variables. -/
theorem esymmEval_eq_zero_of_lt {ι : Type*} [Fintype ι] {k : ℕ}
    (hk : Fintype.card ι < k) (t : ι → ℝ) :
    esymmEval k t = 0 := by
  have hempty : Finset.powersetCard k (Finset.univ : Finset ι) = ∅ :=
    Finset.powersetCard_eq_empty.mpr (by simpa using hk)
  rw [esymmEval_apply, hempty, Finset.sum_empty]

/-- Evaluating `esymmEval` at the cardinality of `ι` gives the full product `∏ i, t i`. -/
theorem esymmEval_card {ι : Type*} [Fintype ι] (t : ι → ℝ) :
    esymmEval (Fintype.card ι) t = ∏ i : ι, t i := by
  have hself : Finset.powersetCard (Fintype.card ι) (Finset.univ : Finset ι) = {Finset.univ} :=
    Finset.powersetCard_self (Finset.univ : Finset ι)
  rw [esymmEval_apply, hself, Finset.sum_singleton]

/-- `esymmEval` is invariant under reindexing by an equivalence `e : ι₁ ≃ ι₂`. -/
theorem esymmEval_equiv {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (e : ι₁ ≃ ι₂) (k : ℕ) (t : ι₂ → ℝ) :
    esymmEval k (t ∘ e) = esymmEval k t := by
  simp only [esymmEval_eq_eval_esymm]
  rw [← MvPolynomial.rename_esymm ι₁ ℝ k e, MvPolynomial.eval_rename]

/-- Reindexing double sum `(S, i)` over `S` of cardinality `k` and `i ∈ S` to `(T, i)` over
`T` of cardinality `k - 1` and `i ∉ T`. -/
private theorem sum_powersetCard_sum_erase {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} (hk : 1 ≤ k) (g : Finset ι → ℝ) :
    ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset ι), ∑ i ∈ S, g (S.erase i) =
      ∑ T ∈ Finset.powersetCard (k - 1) (Finset.univ : Finset ι),
        ∑ _i ∈ Finset.univ \ T, g T := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ ↦ ⟨p.1.erase p.2, p.2⟩) ?_ ?_ ?_ ?_
  · intro ⟨S, i⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hp ⊢
    refine ⟨?_, ?_⟩
    · rw [Finset.card_erase_of_mem hp.2, hp.1]
    · simp [Finset.mem_sdiff]
  · intro ⟨S₁, i₁⟩ hp₁ ⟨S₂, i₂⟩ hp₂ h
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hp₁ hp₂
    have hi : i₁ = i₂ := congrArg Sigma.snd h
    have hS : S₁.erase i₁ = S₂.erase i₂ := congrArg Sigma.fst h
    subst hi
    refine Sigma.ext ?_ HEq.rfl
    ext x
    by_cases hx : x = i₁
    · subst hx; simp [hp₁.2, hp₂.2]
    · have := Finset.ext_iff.mp hS x
      simpa [Finset.mem_erase, hx] using this
  · intro ⟨T, i⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_sdiff] at hp
    refine ⟨⟨insert i T, i⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_insert, true_or, and_true]
      rw [Finset.card_insert_of_notMem hp.2.2, hp.1]
      omega
    · simp [Finset.erase_insert hp.2.2]
  · intro _ _; rfl

/-- Derivative formula for elementary symmetric polynomials of shifted variables
`u ↦ esymmEval k (fun i ↦ u - t i)`. -/
theorem hasDerivAt_esymmEval_sub {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (t : Fin m → ℝ) (u : ℝ) :
    HasDerivAt (fun u ↦ esymmEval k (fun i ↦ u - t i))
      (((m - k + 1 : ℕ) : ℝ) * esymmEval (k - 1) (fun i ↦ u - t i)) u := by
  have hsum : HasDerivAt (fun v ↦ ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin m)),
      ∏ i ∈ S, (v - t i))
      (∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin m)),
        ∑ i ∈ S, (∏ j ∈ S.erase i, (u - t j)) • (1 : ℝ)) u := by
    refine HasDerivAt.fun_sum fun S _ ↦ HasDerivAt.fun_finsetProd fun i _ ↦ ?_
    exact (hasDerivAt_id' u).sub_const (t i)
  have hval : (∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin m)),
        ∑ i ∈ S, (∏ j ∈ S.erase i, (u - t j)) • (1 : ℝ)) =
      ((m - k + 1 : ℕ) : ℝ) * esymmEval (k - 1) (fun i ↦ u - t i) := by
    simp only [smul_eq_mul, mul_one]
    rw [sum_powersetCard_sum_erase hk1 (fun T ↦ ∏ j ∈ T, (u - t j)), esymmEval_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    have hcardT : #T = k - 1 := (Finset.mem_powersetCard.mp hT).2
    have hcard_sdiff : #(Finset.univ \ T) = m - k + 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin,
        hcardT]
      omega
    rw [Finset.sum_const, nsmul_eq_mul, hcard_sdiff]
  simpa only [esymmEval_apply, hval] using hsum

/-- Derivative of `u ↦ esymmEval k (fun i ↦ u - t i)` for `1 ≤ k ≤ m`. -/
theorem deriv_esymmEval_sub {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (t : Fin m → ℝ) (u : ℝ) :
    deriv (fun u ↦ esymmEval k (fun i ↦ u - t i)) u =
      ((m - k + 1 : ℕ) : ℝ) * esymmEval (k - 1) (fun i ↦ u - t i) :=
  (hasDerivAt_esymmEval_sub hk1 hkm t u).deriv

/-- The `k`-th derivative of `omegaPoly t` at `u` equals
`k! * esymmEval (m - k) (fun i ↦ u - t i)` for `k ≤ m`. -/
theorem iteratedDeriv_omegaPoly {m k : ℕ} (hk : k ≤ m) (t : Fin m → ℝ) (u : ℝ) :
    iteratedDeriv k (omegaPoly t) u =
      (k.factorial : ℝ) * esymmEval (m - k) (fun i ↦ u - t i) := by
  induction k generalizing u with
  | zero =>
    rw [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, one_mul, Nat.sub_zero,
      omegaPoly_apply]
    simpa [Fintype.card_fin] using (esymmEval_card (fun i : Fin m ↦ u - t i)).symm
  | succ k ih =>
    have hkm : k ≤ m := Nat.le_of_succ_le hk
    have hfun : iteratedDeriv k (omegaPoly t) =
        fun v ↦ (k.factorial : ℝ) * esymmEval (m - k) (fun i ↦ v - t i) :=
      funext fun v ↦ ih hkm v
    rw [iteratedDeriv_succ, hfun]
    have hderiv := (hasDerivAt_esymmEval_sub (by omega : 1 ≤ m - k) (Nat.sub_le m k) t u).const_mul
      (k.factorial : ℝ)
    rw [hderiv.deriv]
    have hsub1 : m - (m - k) + 1 = k + 1 := by omega
    have hsub2 : m - k - 1 = m - (k + 1) := by omega
    rw [hsub1, hsub2, Nat.factorial_succ, Nat.cast_mul]
    ring

end OmegaDerivatives

section PureVandermondeDerivatives

/-- The `n`-variable Vandermonde polynomial `∏ i < j, (X j - X i)` in `MvPolynomial (Fin n) ℝ`. -/
noncomputable def vandermondeMvPoly (n : ℕ) : MvPolynomial (Fin n) ℝ :=
  ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), (MvPolynomial.X j - MvPolynomial.X i)

/-- Unfolding equation for `vandermondeMvPoly`. -/
theorem vandermondeMvPoly_def (n : ℕ) :
    vandermondeMvPoly n =
      ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), (MvPolynomial.X j - MvPolynomial.X i) :=
  rfl

/-- Evaluation of `vandermondeMvPoly n` at `t` agrees with `Lagrange.vandermondeProd t`. -/
@[simp, grind =]
theorem eval_vandermondeMvPoly {n : ℕ} (t : Fin n → ℝ) :
    MvPolynomial.eval t (vandermondeMvPoly n) = Lagrange.vandermondeProd t := by
  simp [vandermondeMvPoly, Lagrange.vandermondeProd_apply]

/-- Any multivariate polynomial evaluation `s ↦ MvPolynomial.eval s P` is smooth of arbitrary
order. -/
theorem contDiff_eval_mvPolynomial {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ ℝ) (r : WithTop ℕ∞) :
    ContDiff ℝ r (fun s : σ → ℝ ↦ MvPolynomial.eval s P) := by
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simpa only [map_add] using hp.add hq
  | monomial m a =>
    simp only [MvPolynomial.eval_monomial]
    refine contDiff_const.mul (contDiff_prod fun i _ ↦ ?_)
    exact (contDiff_apply ℝ (fun _ : σ ↦ ℝ) i).pow (m i)

/-- `Lagrange.vandermondeProd` on `Fin n → ℝ` is smooth of arbitrary order. -/
theorem contDiff_vandermondeProd {n : ℕ} (r : WithTop ℕ∞) :
    ContDiff ℝ r (Lagrange.vandermondeProd (R := ℝ) (m := n)) := by
  have heq : Lagrange.vandermondeProd (R := ℝ) (m := n) =
      fun s ↦ MvPolynomial.eval s (vandermondeMvPoly n) :=
    funext fun s ↦ (eval_vandermondeMvPoly s).symm
  rw [heq]
  exact contDiff_eval_mvPolynomial (vandermondeMvPoly n) r

/-- Global coordinate partial derivative `∂φ/∂tᵢ(t)` defined via `fderiv ℝ φ t (Pi.single i 1)`.
-/
noncomputable def partialDeriv {n : ℕ} (i : Fin n)
    (φ : (Fin n → ℝ) → ℝ) (t : Fin n → ℝ) : ℝ :=
  fderiv ℝ φ t (Pi.single i 1)

/-- Unapplied unfolding equation for `partialDeriv`. -/
theorem partialDeriv_def {n : ℕ} (i : Fin n) :
    partialDeriv i = fun φ t ↦ fderiv ℝ φ t (Pi.single i 1) :=
  rfl

/-- Evaluates `partialDeriv i φ t` as `fderiv ℝ φ t (Pi.single i 1)`. -/
@[simp, grind =]
theorem partialDeriv_apply {n : ℕ} (i : Fin n) (φ : (Fin n → ℝ) → ℝ) (t : Fin n → ℝ) :
    partialDeriv i φ t = fderiv ℝ φ t (Pi.single i 1) :=
  rfl

/-- Applying `partialDeriv i` to polynomial evaluation evaluates `MvPolynomial.pderiv i`. -/
theorem partialDeriv_eval_mvPolynomial {n : ℕ} (i : Fin n)
    (P : MvPolynomial (Fin n) ℝ) (t : Fin n → ℝ) :
    partialDeriv i (fun s ↦ MvPolynomial.eval s P) t =
      MvPolynomial.eval t (MvPolynomial.pderiv i P) := by
  rw [partialDeriv_apply, (P.hasFDerivAt_eval t).fderiv]
  simp [Pi.single_apply]

/-- Iterated pure coordinate partial derivative `(∂/∂tᵢ)^k φ`. -/
noncomputable def iteratedPartialDeriv {n : ℕ} (i : Fin n) (k : ℕ)
    (φ : (Fin n → ℝ) → ℝ) : (Fin n → ℝ) → ℝ :=
  (partialDeriv i)^[k] φ

/-- Unapplied unfolding equation for `iteratedPartialDeriv`. -/
theorem iteratedPartialDeriv_def {n : ℕ} (i : Fin n) (k : ℕ) :
    iteratedPartialDeriv (n := n) i k = (partialDeriv i)^[k] :=
  rfl

/-- Zeroth iterated partial derivative is the identity. -/
@[simp]
theorem iteratedPartialDeriv_zero {n : ℕ} (i : Fin n) (φ : (Fin n → ℝ) → ℝ) :
    iteratedPartialDeriv i 0 φ = φ :=
  rfl

/-- Step equation for `iteratedPartialDeriv`. -/
theorem iteratedPartialDeriv_succ {n : ℕ} (i : Fin n) (k : ℕ) (φ : (Fin n → ℝ) → ℝ) :
    iteratedPartialDeriv i (k + 1) φ = iteratedPartialDeriv i k (partialDeriv i φ) :=
  Function.iterate_succ_apply (partialDeriv i) k φ

/-- Applying `iteratedPartialDeriv i k` to polynomial evaluation evaluates
`(MvPolynomial.pderiv i)^[k] P`. -/
theorem iteratedPartialDeriv_eval_mvPolynomial {n : ℕ} (i : Fin n) (k : ℕ)
    (P : MvPolynomial (Fin n) ℝ) (t : Fin n → ℝ) :
    iteratedPartialDeriv i k (fun s ↦ MvPolynomial.eval s P) t =
      MvPolynomial.eval t ((MvPolynomial.pderiv i)^[k] P) := by
  induction k generalizing P with
  | zero => rfl
  | succ k ih =>
    rw [iteratedPartialDeriv_succ]
    have hfun : partialDeriv i (fun s ↦ MvPolynomial.eval s P) =
        fun s ↦ MvPolynomial.eval s (MvPolynomial.pderiv i P) :=
      funext fun s ↦ partialDeriv_eval_mvPolynomial i P s
    rw [hfun, ih (MvPolynomial.pderiv i P), Function.iterate_succ_apply]

/-- Expresses `Function.update t i u` as `t + (u - t i) • Pi.single i 1`. -/
private theorem update_eq_add_smul_single {n : ℕ} (t : Fin n → ℝ) (i : Fin n) (u : ℝ) :
    Function.update t i u = t + (u - t i) • Pi.single i 1 := by
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [Function.update_of_ne h, Pi.single_eq_of_ne h]

/-- Derivative along a single coordinate slice equals `partialDeriv`. -/
private theorem hasDerivAt_update {n : ℕ} {φ : (Fin n → ℝ) → ℝ} (i : Fin n)
    (t : Fin n → ℝ) (u : ℝ) (hφ : DifferentiableAt ℝ φ (Function.update t i u)) :
    HasDerivAt (fun v ↦ φ (Function.update t i v))
      (partialDeriv i φ (Function.update t i u)) u := by
  have hsub : HasDerivAt (fun v : ℝ ↦ v - t i) 1 u := (hasDerivAt_id' u).sub_const (t i)
  have hline : HasDerivAt (fun v : ℝ ↦ Function.update t i v)
      (Pi.single i (1 : ℝ) : Fin n → ℝ) u := by
    have heq : (fun v : ℝ ↦ Function.update t i v) =
        fun v ↦ t + (v - t i) • (Pi.single i (1 : ℝ) : Fin n → ℝ) :=
      funext (update_eq_add_smul_single t i)
    rw [heq]
    have hsmul : HasDerivAt (fun v : ℝ ↦ (v - t i) • (Pi.single i (1 : ℝ) : Fin n → ℝ))
        (Pi.single i (1 : ℝ) : Fin n → ℝ) u := by
      simpa only [one_smul] using hsub.smul_const (Pi.single i (1 : ℝ) : Fin n → ℝ)
    simpa only [zero_add] using hsmul.const_add t
  have hcomp := hφ.hasFDerivAt.comp_hasDerivAt u hline
  simpa only [Function.comp_def, partialDeriv_apply] using hcomp

/-- For `ContDiff ℝ k φ`, `iteratedPartialDeriv i k φ t` equals the one-dimensional
`iteratedDeriv k` along `u ↦ φ (Function.update t i u)` at `u = t i`. -/
theorem iteratedPartialDeriv_eq_iteratedDeriv_update {n : ℕ} (i : Fin n) (k : ℕ)
    {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ (k : ℕ) φ) (t : Fin n → ℝ) :
    iteratedPartialDeriv i k φ t =
      iteratedDeriv k (fun u ↦ φ (Function.update t i u)) (t i) := by
  induction k generalizing φ with
  | zero =>
    simp
  | succ k ih =>
    rw [iteratedPartialDeriv_succ]
    have hpd_cd : ContDiff ℝ (k : ℕ) (partialDeriv i φ) := by
      have hfderiv : ContDiff ℝ (k : ℕ) (fderiv ℝ φ) :=
        hφ.fderiv_right (m := (k : ℕ)) (by exact_mod_cast le_rfl)
      exact hfderiv.clm_apply contDiff_const
    rw [ih hpd_cd]
    have hdiff : ∀ u : ℝ, DifferentiableAt ℝ φ (Function.update t i u) := fun u ↦
      hφ.differentiable (by exact_mod_cast Nat.succ_ne_zero k) (Function.update t i u)
    have hderiv_eq : (fun u ↦ partialDeriv i φ (Function.update t i u)) =
        deriv (fun v ↦ φ (Function.update t i v)) :=
      funext fun u ↦ (hasDerivAt_update i t u (hdiff u)).deriv.symm
    rw [hderiv_eq, ← iteratedDeriv_succ']

/-- `vandermondeCofactor (Function.update t i u) i` is independent of `u`. -/
private theorem vandermondeCofactor_update_self {n : ℕ} (t : Fin n → ℝ) (i : Fin n) (u : ℝ) :
    Lagrange.vandermondeCofactor (Function.update t i u) i =
      Lagrange.vandermondeCofactor t i := by
  rw [Lagrange.vandermondeCofactor_apply, Lagrange.vandermondeCofactor_apply]
  congr 1
  refine Finset.prod_congr rfl fun r hr ↦ Finset.prod_congr rfl fun s hs ↦ ?_
  have hri : r ≠ i := (Finset.mem_erase.mp hr).1
  have hsi : s ≠ i := (Finset.mem_erase.mp hs).1
  rw [Function.update_of_ne hsi, Function.update_of_ne hri]

/-- Algebraic identity `(∏ a, x a) * esymmEval k (fun a ↦ (x a)⁻¹) = esymmEval (m - k) x`
for nonzero `x : α → ℝ` when `k ≤ Fintype.card α`. -/
private theorem prod_mul_esymmEval_inv {α : Type*} [Fintype α]
    {k : ℕ} (hk : k ≤ Fintype.card α) {x : α → ℝ} (hx : ∀ a, x a ≠ 0) :
    (∏ a : α, x a) * esymmEval k (fun a ↦ (x a)⁻¹) =
      esymmEval (Fintype.card α - k) x := by
  classical
  rw [esymmEval_apply, esymmEval_apply, Finset.mul_sum]
  refine Finset.sum_bij (fun S _ ↦ Finset.univ \ S) ?_ ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_powersetCard] at hS ⊢
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, hS.2]
  · intro S₁ _ S₂ _ h
    ext a
    have ha := Finset.ext_iff.mp h a
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at ha
    exact not_iff_not.mp ha
  · intro T hT
    rw [Finset.mem_powersetCard] at hT
    refine ⟨Finset.univ \ T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, hT.2]
      omega
    · simp
  · intro S _
    have hprod : ∏ a : α, x a =
        (∏ a ∈ Finset.univ \ S, x a) * (∏ a ∈ S, x a) := by
      rw [← Finset.prod_sdiff (Finset.subset_univ S)]
    rw [hprod, mul_assoc, ← Finset.prod_mul_distrib]
    have hid : ∏ a ∈ S, x a * (x a)⁻¹ = 1 :=
      Finset.prod_eq_one fun a _ ↦ mul_inv_cancel₀ (hx a)
    rw [hid, mul_one]

/-- Formula for the `k`-th pure partial derivative of `Lagrange.vandermondeProd` at an injective
tuple `t : Fin n → ℝ` for `k < n`. -/
theorem iteratedPartialDeriv_vandermondeProd_of_injective {n k : ℕ}
    {t : Fin n → ℝ} (ht : Function.Injective t) (i : Fin n) (hkn : k < n) :
    iteratedPartialDeriv i k (Lagrange.vandermondeProd (R := ℝ) (m := n)) t =
      (k.factorial : ℝ) * Lagrange.vandermondeProd t *
        esymmEval k (fun j : {j : Fin n // j ≠ i} ↦ (t i - t j.1)⁻¹) := by
  have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le k) hkn
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
  subst hm
  have hkm : k ≤ m := Nat.le_of_lt_succ hkn
  have hcd : ContDiff ℝ (k : ℕ) (Lagrange.vandermondeProd (R := ℝ) (m := m + 1)) :=
    contDiff_vandermondeProd (k : ℕ)
  rw [iteratedPartialDeriv_eq_iteratedDeriv_update i k hcd t]
  have hfac : (fun u : ℝ ↦ Lagrange.vandermondeProd (Function.update t i u)) =
      fun u ↦ Lagrange.vandermondeCofactor t i *
        omegaPoly (fun r : Fin m ↦ t (i.succAbove r)) u := by
    ext u
    rw [Lagrange.vandermondeProd_eq_vandermondeCofactor_mul (Function.update t i u) i,
      vandermondeCofactor_update_self]
    congr 1
    rw [omegaPoly_apply]
    refine (Finset.prod_bij (fun r _ ↦ i.succAbove r) ?_ ?_ ?_ ?_).symm
    · intro r _
      exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne i r, Finset.mem_univ _⟩
    · intro r₁ _ r₂ _ h
      exact Fin.succAbove_right_injective h
    · intro j hj
      obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hj).1
      exact ⟨r, Finset.mem_univ r, hr⟩
    · intro r _
      rw [Function.update_self, Function.update_of_ne (Fin.succAbove_ne i r)]
  rw [hfac, iteratedDeriv_const_mul_field, iteratedDeriv_omegaPoly hkm]
  have heq_sub : esymmEval (m - k) (fun r : Fin m ↦ t i - t (i.succAbove r)) =
      esymmEval (m - k) (fun j : {j : Fin (m + 1) // j ≠ i} ↦ t i - t j.1) := by
    let e : Fin m ≃ {j : Fin (m + 1) // j ≠ i} :=
      { toFun := fun r ↦ ⟨i.succAbove r, Fin.succAbove_ne i r⟩
        invFun := fun j ↦ (Fin.exists_succAbove_eq j.2).choose
        left_inv := fun r ↦ Fin.succAbove_right_injective
          (Fin.exists_succAbove_eq (Fin.succAbove_ne i r)).choose_spec
        right_inv := fun j ↦ Subtype.ext (Fin.exists_succAbove_eq j.2).choose_spec }
    exact esymmEval_equiv e (m - k) (fun j : {j : Fin (m + 1) // j ≠ i} ↦ t i - t j.1)
  have hcard : Fintype.card {j : Fin (m + 1) // j ≠ i} = m := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    omega
  have hne : ∀ j : {j : Fin (m + 1) // j ≠ i}, t i - t j.1 ≠ 0 := fun j ↦
    sub_ne_zero.mpr (ht.ne j.2.symm)
  have hinv := prod_mul_esymmEval_inv (α := {j : Fin (m + 1) // j ≠ i})
    (k := k) (by rw [hcard]; exact hkm) hne
  rw [hcard] at hinv
  rw [heq_sub, ← hinv]
  have hprod_sub : (∏ j : {j : Fin (m + 1) // j ≠ i}, (t i - t j.1)) =
      ∏ j ∈ Finset.univ.erase i, (t i - t j) :=
    (Finset.prod_subtype (Finset.univ.erase i) (fun j ↦ by simp) (fun j ↦ t i - t j)).symm
  rw [hprod_sub, Lagrange.vandermondeProd_eq_vandermondeCofactor_mul t i]
  ring

/-- `Fin m`-indexed version of `iteratedPartialDeriv_vandermondeProd_of_injective` using
`Fin.succAbove`. -/
theorem iteratedPartialDeriv_vandermondeProd_of_injective_succ {m k : ℕ}
    {t : Fin (m + 1) → ℝ} (ht : Function.Injective t) (i : Fin (m + 1)) (hkm : k ≤ m) :
    iteratedPartialDeriv i k (Lagrange.vandermondeProd (R := ℝ) (m := m + 1)) t =
      (k.factorial : ℝ) * Lagrange.vandermondeProd t *
        esymmEval k (fun r : Fin m ↦ (t i - t (i.succAbove r))⁻¹) := by
  rw [iteratedPartialDeriv_vandermondeProd_of_injective ht i (Nat.lt_succ_of_le hkm)]
  congr 1
  let e : Fin m ≃ {j : Fin (m + 1) // j ≠ i} :=
    { toFun := fun r ↦ ⟨i.succAbove r, Fin.succAbove_ne i r⟩
      invFun := fun j ↦ (Fin.exists_succAbove_eq j.2).choose
      left_inv := fun r ↦ Fin.succAbove_right_injective
        (Fin.exists_succAbove_eq (Fin.succAbove_ne i r)).choose_spec
      right_inv := fun j ↦ Subtype.ext (Fin.exists_succAbove_eq j.2).choose_spec }
  exact (esymmEval_equiv e k (fun j : {j : Fin (m + 1) // j ≠ i} ↦ (t i - t j.1)⁻¹)).symm

/-- The `n`-th pure partial derivative of `Lagrange.vandermondeProd` in `n` variables vanishes
identically. -/
theorem iteratedPartialDeriv_n_vandermondeProd {n : ℕ} (i : Fin n) (t : Fin n → ℝ) :
    iteratedPartialDeriv i n (Lagrange.vandermondeProd (R := ℝ) (m := n)) t = 0 := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    have hcd : ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞)
        (Lagrange.vandermondeProd (R := ℝ) (m := m + 1)) :=
      contDiff_vandermondeProd (m + 1 : ℕ)
    rw [iteratedPartialDeriv_eq_iteratedDeriv_update i (m + 1) hcd t]
    have hfac : (fun u : ℝ ↦ Lagrange.vandermondeProd (Function.update t i u)) =
        fun u ↦ Lagrange.vandermondeCofactor t i *
          omegaPoly (fun r : Fin m ↦ t (i.succAbove r)) u := by
      ext u
      rw [Lagrange.vandermondeProd_eq_vandermondeCofactor_mul (Function.update t i u) i,
        vandermondeCofactor_update_self]
      congr 1
      rw [omegaPoly_apply]
      refine (Finset.prod_bij (fun r _ ↦ i.succAbove r) ?_ ?_ ?_ ?_).symm
      · intro r _; exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne i r, Finset.mem_univ _⟩
      · intro r₁ _ r₂ _ h; exact Fin.succAbove_right_injective h
      · intro j hj
        obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hj).1
        exact ⟨r, Finset.mem_univ r, hr⟩
      · intro r _; rw [Function.update_self, Function.update_of_ne (Fin.succAbove_ne i r)]
    rw [hfac, iteratedDeriv_const_mul_field, iteratedDeriv_succ]
    have hconst : iteratedDeriv m (omegaPoly (fun r : Fin m ↦ t (i.succAbove r))) =
        fun _ ↦ (m.factorial : ℝ) := by
      ext u
      rw [iteratedDeriv_omegaPoly le_rfl, Nat.sub_self, esymmEval_zero, mul_one]
    rw [hconst, deriv_const, mul_zero]

/-- The `n`-th formal partial derivative `(MvPolynomial.pderiv i)^[n]` of `vandermondeMvPoly n`
is `0`. -/
theorem pderiv_iterate_n_vandermondeMvPoly {n : ℕ} (i : Fin n) :
    (MvPolynomial.pderiv i)^[n] (vandermondeMvPoly n) = 0 := by
  apply MvPolynomial.funext
  intro t
  rw [map_zero, ← iteratedPartialDeriv_eval_mvPolynomial]
  have heq : (fun s : Fin n → ℝ ↦ MvPolynomial.eval s (vandermondeMvPoly n)) =
      Lagrange.vandermondeProd (R := ℝ) (m := n) :=
    funext eval_vandermondeMvPoly
  rw [heq]
  exact iteratedPartialDeriv_n_vandermondeProd i t

end PureVandermondeDerivatives

section PureDerivativeSums

/-- For `2 ≤ m` and an injective node tuple `x : Fin m → ℝ`, the divided difference of the
constant function `1` vanishes. -/
theorem dividedDiff_const_one_eq_zero {m : ℕ} (hm : 2 ≤ m)
    {x : Fin m → ℝ} (hx : Function.Injective x) :
    Lagrange.dividedDiff x (fun _ ↦ (1 : ℝ)) = 0 := by
  rw [Lagrange.dividedDiff_eq_coeff_interpolate hx]
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hcomp : ((fun _ : ℝ ↦ (1 : ℝ)) ∘ x) = (1 : Fin m → ℝ) := rfl
  rw [hcomp, Lagrange.interpolate_one hx.injOn hne, Polynomial.coeff_one]
  simp [show m - 1 ≠ 0 by omega]

/-- Reindexing double sum over `(i, T)` with `#T = k` and `i ∉ T` to `(J, i)` with `#J = k + 1`
and `i ∈ J`. -/
private theorem sum_univ_sum_powersetCard_erase {n k : ℕ} (f : Fin n → Finset (Fin n) → ℝ) :
    ∑ i : Fin n, ∑ T ∈ Finset.powersetCard k (Finset.univ.erase i), f i T =
      ∑ J ∈ Finset.powersetCard (k + 1) (Finset.univ : Finset (Fin n)),
        ∑ i ∈ J, f i (J.erase i) := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ ↦ ⟨insert p.1 p.2, p.1⟩) ?_ ?_ ?_ ?_
  · intro ⟨i, T⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_powersetCard,
      Finset.subset_erase, Finset.subset_univ, true_and] at hp ⊢
    refine ⟨?_, Finset.mem_insert_self i T⟩
    rw [Finset.card_insert_of_notMem hp.1, hp.2]
  · intro ⟨i₁, T₁⟩ hp₁ ⟨i₂, T₂⟩ hp₂ h
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_powersetCard,
      Finset.subset_erase, Finset.subset_univ, true_and] at hp₁ hp₂
    have hi : i₁ = i₂ := congrArg Sigma.snd h
    have hJ : insert i₁ T₁ = insert i₂ T₂ := congrArg Sigma.fst h
    subst hi
    have hT : T₁ = T₂ := by
      have := congrArg (fun S : Finset (Fin n) ↦ S.erase i₁) hJ
      simpa [Finset.erase_insert hp₁.1, Finset.erase_insert hp₂.1] using this
    subst hT
    rfl
  · intro ⟨J, i⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hp
    refine ⟨⟨i, J.erase i⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_powersetCard,
        Finset.subset_erase, Finset.subset_univ, Finset.mem_erase, ne_eq,
        not_true_eq_false, false_and, not_false_eq_true, Finset.card_erase_of_mem hp.2, hp.1,
        Nat.add_sub_cancel, and_self]
    · simp [Finset.insert_erase hp.2]
  · intro ⟨i, T⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_powersetCard,
      Finset.subset_erase, Finset.subset_univ, true_and] at hp
    rw [Finset.erase_insert hp.1]

/-- Vanishing of the sum of `k`-th pure partial derivatives of `Lagrange.vandermondeProd` on
injective tuples `t : Fin n → ℝ` for `1 ≤ k ≤ n`. -/
private theorem sum_iteratedPartialDeriv_vandermondeProd_eq_zero_of_injective {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) {t : Fin n → ℝ} (ht : Function.Injective t) :
    ∑ i : Fin n, iteratedPartialDeriv i k
      (Lagrange.vandermondeProd (R := ℝ) (m := n)) t = 0 := by
  rcases eq_or_lt_of_le hkn with rfl | hlt
  · exact Finset.sum_eq_zero fun i _ ↦ iteratedPartialDeriv_n_vandermondeProd i t
  · have hrewrite : ∀ i : Fin n,
        iteratedPartialDeriv i k (Lagrange.vandermondeProd (R := ℝ) (m := n)) t =
          (k.factorial : ℝ) * Lagrange.vandermondeProd t *
            ∑ T ∈ Finset.powersetCard k (Finset.univ.erase i), ∏ j ∈ T, (t i - t j)⁻¹ := by
      intro i
      rw [iteratedPartialDeriv_vandermondeProd_of_injective ht i hlt, esymmEval_apply]
      congr 1
      refine Finset.sum_bij (fun S _ ↦ S.map ⟨Subtype.val, Subtype.val_injective⟩) ?_ ?_ ?_ ?_
      · intro S hS
        rw [Finset.mem_powersetCard] at hS ⊢
        refine ⟨fun j hj ↦ ?_, by simp [hS.2]⟩
        rcases Finset.mem_map.mp hj with ⟨⟨j', hj'⟩, _, rfl⟩
        exact Finset.mem_erase.mpr ⟨hj', Finset.mem_univ j'⟩
      · intro S₁ _ S₂ _ h
        exact Finset.map_injective ⟨Subtype.val, Subtype.val_injective⟩ h
      · intro T hT
        rw [Finset.mem_powersetCard] at hT
        refine ⟨T.subtype (· ≠ i), Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
        · rw [Finset.card_subtype]
          have hsub : T.filter (· ≠ i) = T := Finset.filter_eq_self.mpr fun j hj ↦
            (Finset.mem_erase.mp (hT.1 hj)).1
          rw [hsub, hT.2]
        · ext j
          simp only [Finset.mem_map, Finset.mem_subtype, Function.Embedding.coeFn_mk,
            Subtype.exists, exists_and_right, exists_eq_right]
          exact ⟨fun ⟨_, hj⟩ ↦ hj, fun hj ↦ ⟨(Finset.mem_erase.mp (hT.1 hj)).1, hj⟩⟩
      · intro S _; simp
    simp_rw [hrewrite, ← Finset.mul_sum]
    rw [sum_univ_sum_powersetCard_erase]
    have hinner : ∀ J ∈ Finset.powersetCard (k + 1) (Finset.univ : Finset (Fin n)),
        (∑ i ∈ J, ∏ j ∈ J.erase i, (t i - t j)⁻¹) = 0 := by
      intro J hJ
      have hcardJ : #J = k + 1 := (Finset.mem_powersetCard.mp hJ).2
      let e : Fin (k + 1) ≃ J := (J.equivFinOfCardEq hcardJ).symm
      have hx_inj : Function.Injective (fun r : Fin (k + 1) ↦ t (e r).1) :=
        ht.comp (Subtype.val_injective.comp e.injective)
      have hdd := dividedDiff_const_one_eq_zero (by omega : 2 ≤ k + 1) hx_inj
      rw [Lagrange.dividedDiff_apply] at hdd
      simp only [one_mul] at hdd
      rw [← hdd]
      refine (Finset.sum_bij (fun r _ ↦ (e r).1) (fun r _ ↦ (e r).2)
        (fun r₁ _ r₂ _ h ↦ e.injective (Subtype.ext h)) ?_ ?_).symm
      · intro i hi
        obtain ⟨r, hr⟩ := e.surjective ⟨i, hi⟩
        exact ⟨r, Finset.mem_univ r, congrArg Subtype.val hr⟩
      · intro r _
        refine Finset.prod_bij (fun s _ ↦ (e s).1) ?_ ?_ ?_ ?_
        · intro s hs
          exact Finset.mem_erase.mpr
            ⟨fun h ↦ (Finset.mem_erase.mp hs).1 (e.injective (Subtype.ext h)), (e s).2⟩
        · intro s₁ _ s₂ _ h; exact e.injective (Subtype.ext h)
        · intro j hj
          obtain ⟨s, hs⟩ := e.surjective ⟨j, (Finset.mem_erase.mp hj).2⟩
          refine ⟨s, Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.mem_univ s⟩, congrArg Subtype.val hs⟩
          subst h
          exact (Finset.mem_erase.mp hj).1 (congrArg Subtype.val hs.symm)
        · intro s _; rfl
    rw [Finset.sum_eq_zero hinner, mul_zero]

/-- The sum of the `k`-th formal partial derivatives `∑ i, (MvPolynomial.pderiv i)^[k]` of
`vandermondeMvPoly n` is `0` for `1 ≤ k ≤ n`. -/
theorem sum_pderiv_iterate_vandermondeMvPoly_eq_zero {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∑ i : Fin n, (MvPolynomial.pderiv i)^[k] (vandermondeMvPoly n) = 0 := by
  let s : Fin n → Set ℝ := fun i ↦ Set.Ioo (i : ℝ) ((i : ℝ) + 1)
  have hs : ∀ i : Fin n, (s i).Infinite := fun i ↦ Set.Ioo_infinite (by linarith)
  refine MvPolynomial.funext_set s hs fun t ht ↦ ?_
  have ht_inj : Function.Injective t := by
    have ht_mono : StrictMono t := by
      intro a b hab
      have ha : t a ∈ s a := ht a (Set.mem_univ a)
      have hb : t b ∈ s b := ht b (Set.mem_univ b)
      have hab' : ((a : ℝ) + 1) ≤ (b : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hab
      linarith [ha.2, hb.1]
    exact ht_mono.injective
  rw [map_zero, map_sum]
  have hzero := sum_iteratedPartialDeriv_vandermondeProd_eq_zero_of_injective hk1 hkn ht_inj
  convert hzero using 2 with i _
  rw [← iteratedPartialDeriv_eval_mvPolynomial]
  have heq : (fun u : Fin n → ℝ ↦ MvPolynomial.eval u (vandermondeMvPoly n)) =
      Lagrange.vandermondeProd (R := ℝ) (m := n) :=
    funext eval_vandermondeMvPoly
  rw [heq]

/-- For every `t : Fin n → ℝ` and `1 ≤ k ≤ n`, the sum of `k`-th pure partial derivatives of
`Lagrange.vandermondeProd` vanishes. -/
theorem sum_iteratedPartialDeriv_vandermondeProd_eq_zero {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (t : Fin n → ℝ) :
    ∑ i : Fin n, iteratedPartialDeriv i k
      (Lagrange.vandermondeProd (R := ℝ) (m := n)) t = 0 := by
  have heq : Lagrange.vandermondeProd (R := ℝ) (m := n) =
      fun s ↦ MvPolynomial.eval s (vandermondeMvPoly n) :=
    funext fun s ↦ (eval_vandermondeMvPoly s).symm
  rw [heq]
  simp_rw [iteratedPartialDeriv_eval_mvPolynomial]
  rw [← map_sum, sum_pderiv_iterate_vandermondeMvPoly_eq_zero hk1 hkn, map_zero]

end PureDerivativeSums

section MixedDerivativeSums

/-- Iterated partial derivative of `φ : (Fin n → ℝ) → ℝ` along a list of coordinate indices. -/
noncomputable def mixedPartialList {n : ℕ} :
    List (Fin n) → ((Fin n → ℝ) → ℝ) → (Fin n → ℝ) → ℝ
  | [], φ => φ
  | i :: is, φ => partialDeriv i (mixedPartialList is φ)

/-- Empty-list simplification for `mixedPartialList`. -/
@[simp]
theorem mixedPartialList_nil {n : ℕ} (φ : (Fin n → ℝ) → ℝ) :
    mixedPartialList [] φ = φ :=
  rfl

/-- Cons simplification for `mixedPartialList`. -/
@[simp]
theorem mixedPartialList_cons {n : ℕ} (i : Fin n) (is : List (Fin n)) (φ : (Fin n → ℝ) → ℝ) :
    mixedPartialList (i :: is) φ = partialDeriv i (mixedPartialList is φ) :=
  rfl

/-- The `k`-th elementary symmetric differential operator `E_k` acting on `φ : (Fin n → ℝ) → ℝ`. -/
noncomputable def diffOpE {n : ℕ} (k : ℕ) (φ : (Fin n → ℝ) → ℝ) (t : Fin n → ℝ) : ℝ :=
  ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
    mixedPartialList (S.sort (· ≤ ·)) φ t

/-- Unapplied unfolding equation for `diffOpE`. -/
theorem diffOpE_def {n : ℕ} (k : ℕ) :
    diffOpE (n := n) k = fun φ t ↦
      ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        mixedPartialList (S.sort (· ≤ ·)) φ t :=
  rfl

/-- Evaluates `diffOpE k φ t`. -/
@[simp, grind =]
theorem diffOpE_apply {n : ℕ} (k : ℕ) (φ : (Fin n → ℝ) → ℝ) (t : Fin n → ℝ) :
    diffOpE k φ t = ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
      mixedPartialList (S.sort (· ≤ ·)) φ t :=
  rfl

/-- The `k`-th power-sum pure differential operator `P_k` acting on `φ : (Fin n → ℝ) → ℝ`. -/
noncomputable def diffOpP {n : ℕ} (k : ℕ) (φ : (Fin n → ℝ) → ℝ) (t : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, iteratedPartialDeriv i k φ t

/-- Unapplied unfolding equation for `diffOpP`. -/
theorem diffOpP_def {n : ℕ} (k : ℕ) :
    diffOpP (n := n) k = fun φ t ↦ ∑ i : Fin n, iteratedPartialDeriv i k φ t :=
  rfl

/-- Evaluates `diffOpP k φ t`. -/
@[simp, grind =]
theorem diffOpP_apply {n : ℕ} (k : ℕ) (φ : (Fin n → ℝ) → ℝ) (t : Fin n → ℝ) :
    diffOpP k φ t = ∑ i : Fin n, iteratedPartialDeriv i k φ t :=
  rfl

/-- Formal partial derivatives `MvPolynomial.pderiv i` and `MvPolynomial.pderiv j` commute as
linear endomorphisms. -/
private theorem commute_pderiv_lin {σ R : Type*} [CommSemiring R] (i j : σ) :
    Commute ((MvPolynomial.pderiv i).toLinearMap : Module.End R (MvPolynomial σ R))
      (MvPolynomial.pderiv j).toLinearMap := by
  refine LinearMap.ext fun p ↦ ?_
  exact MvPolynomial.pderiv_comm i j p

private theorem commute_noncommProd_pderiv {σ R : Type*} [CommSemiring R]
    (s : Finset σ) (e : σ → ℕ) (a : σ) (k : ℕ) :
    Commute ((MvPolynomial.pderiv a).toLinearMap ^ k : Module.End R (MvPolynomial σ R))
      (s.noncommProd (fun i ↦ (MvPolynomial.pderiv i).toLinearMap ^ e i)
        (fun i _ j _ _ ↦ (commute_pderiv_lin i j).pow_pow (e i) (e j))) :=
  Finset.noncommProd_commute _ _ _ _ fun i _ ↦ (commute_pderiv_lin a i).pow_pow k (e i)

private theorem noncommProd_pow_add_pderiv {σ R : Type*} [CommSemiring R]
    (s : Finset σ) (e₁ e₂ : σ → ℕ) :
    s.noncommProd (fun i ↦ (MvPolynomial.pderiv i).toLinearMap ^ (e₁ i + e₂ i))
        (fun i _ j _ _ ↦
          (commute_pderiv_lin (σ := σ) (R := R) i j).pow_pow (e₁ i + e₂ i) (e₁ j + e₂ j)) =
      (s.noncommProd (fun i ↦ (MvPolynomial.pderiv i).toLinearMap ^ e₁ i)
        (fun i _ j _ _ ↦ (commute_pderiv_lin i j).pow_pow (e₁ i) (e₁ j))) *
      (s.noncommProd (fun i ↦ (MvPolynomial.pderiv i).toLinearMap ^ e₂ i)
        (fun i _ j _ _ ↦ (commute_pderiv_lin i j).pow_pow (e₂ i) (e₂ j))) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 : (∅ : Finset σ).noncommProd
          (fun i ↦ ((MvPolynomial.pderiv i).toLinearMap :
            Module.End R (MvPolynomial σ R)) ^ (e₁ i + e₂ i))
          (fun i _ j _ _ ↦
            (commute_pderiv_lin (σ := σ) (R := R) i j).pow_pow (e₁ i + e₂ i) (e₁ j + e₂ j)) = 1 :=
      Finset.noncommProd_empty _ _
    have h2 : (∅ : Finset σ).noncommProd
          (fun i ↦ ((MvPolynomial.pderiv i).toLinearMap :
            Module.End R (MvPolynomial σ R)) ^ e₁ i)
          (fun i _ j _ _ ↦ (commute_pderiv_lin i j).pow_pow (e₁ i) (e₁ j)) = 1 :=
      Finset.noncommProd_empty _ _
    have h3 : (∅ : Finset σ).noncommProd
          (fun i ↦ ((MvPolynomial.pderiv i).toLinearMap :
            Module.End R (MvPolynomial σ R)) ^ e₂ i)
          (fun i _ j _ _ ↦ (commute_pderiv_lin i j).pow_pow (e₂ i) (e₂ j)) = 1 :=
      Finset.noncommProd_empty _ _
    rw [h1, h2, h3, mul_one]
  | insert a s has ih =>
    have h1 : (insert a s).noncommProd
          (fun i ↦ ((MvPolynomial.pderiv i).toLinearMap :
            Module.End R (MvPolynomial σ R)) ^ (e₁ i + e₂ i))
          (fun i _ j _ _ ↦
            (commute_pderiv_lin (σ := σ) (R := R) i j).pow_pow (e₁ i + e₂ i) (e₁ j + e₂ j)) =
        (MvPolynomial.pderiv a).toLinearMap ^ (e₁ a + e₂ a) *
          s.noncommProd (fun i ↦ (MvPolynomial.pderiv i).toLinearMap ^ (e₁ i + e₂ i))
            (fun i _ j _ _ ↦
              (commute_pderiv_lin (σ := σ) (R := R) i j).pow_pow (e₁ i + e₂ i) (e₁ j + e₂ j)) :=
      Finset.noncommProd_insert_of_notMem s a _ _ has
    have h2 : (insert a s).noncommProd
          (fun i ↦ ((MvPolynomial.pderiv i).toLinearMap :
            Module.End R (MvPolynomial σ R)) ^ e₁ i)
          (fun i _ j _ _ ↦ (commute_pderiv_lin i j).pow_pow (e₁ i) (e₁ j)) =
        (MvPolynomial.pderiv a).toLinearMap ^ e₁ a *
          s.noncommProd (fun i ↦ (MvPolynomial.pderiv i).toLinearMap ^ e₁ i)
            (fun i _ j _ _ ↦ (commute_pderiv_lin i j).pow_pow (e₁ i) (e₁ j)) :=
      Finset.noncommProd_insert_of_notMem s a _ _ has
    have h3 : (insert a s).noncommProd
          (fun i ↦ ((MvPolynomial.pderiv i).toLinearMap :
            Module.End R (MvPolynomial σ R)) ^ e₂ i)
          (fun i _ j _ _ ↦ (commute_pderiv_lin i j).pow_pow (e₂ i) (e₂ j)) =
        (MvPolynomial.pderiv a).toLinearMap ^ e₂ a *
          s.noncommProd (fun i ↦ (MvPolynomial.pderiv i).toLinearMap ^ e₂ i)
            (fun i _ j _ _ ↦ (commute_pderiv_lin i j).pow_pow (e₂ i) (e₂ j)) :=
      Finset.noncommProd_insert_of_notMem s a _ _ has
    rw [h1, h2, h3, pow_add, ih]
    have hcomm := commute_noncommProd_pderiv (R := R) s e₁ a (e₂ a)
    exact hcomm.mul_mul_mul_comm _ _

/-- Monomial partial-derivative operator `∏ i, (pderiv i)^(m i)` on `MvPolynomial σ R`. -/
noncomputable def powDeriv {σ R : Type*} [CommSemiring R] (m : σ →₀ ℕ) :
    Module.End R (MvPolynomial σ R) :=
  m.support.noncommProd (fun i ↦ (MvPolynomial.pderiv i).toLinearMap ^ m i)
    (fun i _ j _ _ ↦
      Commute.pow_pow (LinearMap.ext (MvPolynomial.pderiv_comm i j) :
        Commute ((MvPolynomial.pderiv i).toLinearMap : Module.End R (MvPolynomial σ R)) _)
        (m i) (m j))

private theorem powDeriv_zero {σ R : Type*} [CommSemiring R] :
    powDeriv (σ := σ) (R := R) 0 = 1 := by
  simp [powDeriv]

private theorem powDeriv_single {σ R : Type*} [CommSemiring R] (i : σ) (k : ℕ) :
    powDeriv (σ := σ) (R := R) (Finsupp.single i k) = (MvPolynomial.pderiv i).toLinearMap ^ k := by
  by_cases hk : k = 0
  · subst hk; simp [powDeriv]
  · simp [powDeriv, Finsupp.support_single, hk]

private theorem powDeriv_eq_noncommProd_subset {σ R : Type*} [CommSemiring R] (m : σ →₀ ℕ)
    {S : Finset σ} (hS : m.support ⊆ S) :
    powDeriv (R := R) m =
      S.noncommProd (fun i ↦ (MvPolynomial.pderiv i).toLinearMap ^ m i)
        (fun i _ j _ _ ↦ (commute_pderiv_lin i j).pow_pow (m i) (m j)) := by
  classical
  induction S using Finset.induction_on generalizing m with
  | empty =>
    have hm0 : m.support = ∅ := Finset.subset_empty.mp hS
    have hm : m = 0 := Finsupp.support_eq_empty.mp hm0
    subst hm
    simp [powDeriv_zero]
  | insert a s has ih =>
    by_cases ha : a ∈ m.support
    · have hsub : m.support.erase a ⊆ s := by
        intro x hx
        have hx' := hS (Finset.mem_of_mem_erase hx)
        exact (Finset.mem_insert.mp hx').resolve_left (Finset.mem_erase.mp hx).1
      have hcomm_set : Set.Pairwise (↑(m.support) : Set σ)
          (Function.onFun Commute fun i ↦ ((MvPolynomial.pderiv i).toLinearMap :
            Module.End R (MvPolynomial σ R)) ^ m i) :=
        fun i _ j _ _ ↦ (commute_pderiv_lin i j).pow_pow (m i) (m j)
      have hm' : powDeriv (R := R) m =
          ((MvPolynomial.pderiv a).toLinearMap ^ m a) *
            ((m.support.erase a).noncommProd (fun i ↦ (MvPolynomial.pderiv i).toLinearMap ^ m i)
              (hcomm_set.mono (Finset.coe_subset.mpr (Finset.erase_subset a _)))) := by
        unfold powDeriv
        exact (Finset.mul_noncommProd_erase m.support ha _ hcomm_set).symm
      let m' : σ →₀ ℕ := m.erase a
      have hm'_supp : m'.support = m.support.erase a := Finsupp.support_erase
      have hm'_val : ∀ i ∈ m.support.erase a, m' i = m i := fun i hi ↦
        Finsupp.erase_ne (Finset.mem_erase.mp hi).1
      have hm'_sub : m'.support ⊆ s := by rw [hm'_supp]; exact hsub
      have ih_m' := ih m' hm'_sub
      have hprod_eq : (m.support.erase a).noncommProd
            (fun i ↦ ((MvPolynomial.pderiv i).toLinearMap :
              Module.End R (MvPolynomial σ R)) ^ m i)
            (hcomm_set.mono (Finset.coe_subset.mpr (Finset.erase_subset a _))) =
          s.noncommProd (fun i ↦ (MvPolynomial.pderiv i).toLinearMap ^ m i)
            (fun i _ j _ _ ↦ (commute_pderiv_lin i j).pow_pow (m i) (m j)) := by
        calc (m.support.erase a).noncommProd
              (fun i ↦ ((MvPolynomial.pderiv i).toLinearMap :
                Module.End R (MvPolynomial σ R)) ^ m i) _
          _ = m'.support.noncommProd (fun i ↦ (MvPolynomial.pderiv i).toLinearMap ^ m' i) _ := by
              refine Finset.noncommProd_congr hm'_supp.symm (fun x hx ↦ ?_) _
              rw [hm'_val x hx]
          _ = powDeriv (R := R) m' := rfl
          _ = s.noncommProd (fun i ↦ (MvPolynomial.pderiv i).toLinearMap ^ m' i) _ := ih_m'
          _ = s.noncommProd (fun i ↦ (MvPolynomial.pderiv i).toLinearMap ^ m i) _ := by
              refine Finset.noncommProd_congr rfl (fun x hx ↦ ?_) _
              have hxa : x ≠ a := fun h ↦ has (h ▸ hx)
              rw [show m' x = m x from Finsupp.erase_ne hxa]
      have hins : (insert a s).noncommProd
            (fun i ↦ ((MvPolynomial.pderiv i).toLinearMap :
              Module.End R (MvPolynomial σ R)) ^ m i)
            (fun i _ j _ _ ↦ (commute_pderiv_lin i j).pow_pow (m i) (m j)) =
          (MvPolynomial.pderiv a).toLinearMap ^ m a *
            s.noncommProd (fun i ↦ (MvPolynomial.pderiv i).toLinearMap ^ m i)
              (fun i _ j _ _ ↦ (commute_pderiv_lin i j).pow_pow (m i) (m j)) :=
        Finset.noncommProd_insert_of_notMem s a _ _ has
      rw [hm', hprod_eq, hins]
    · have hsub : m.support ⊆ s := fun x hx ↦ by
        rcases Finset.mem_insert.mp (hS hx) with rfl | hx'
        · exact absurd hx ha
        · exact hx'
      have hins : (insert a s).noncommProd
            (fun i ↦ ((MvPolynomial.pderiv i).toLinearMap :
              Module.End R (MvPolynomial σ R)) ^ m i)
            (fun i _ j _ _ ↦ (commute_pderiv_lin i j).pow_pow (m i) (m j)) =
          (MvPolynomial.pderiv a).toLinearMap ^ m a *
            s.noncommProd (fun i ↦ (MvPolynomial.pderiv i).toLinearMap ^ m i)
              (fun i _ j _ _ ↦ (commute_pderiv_lin i j).pow_pow (m i) (m j)) :=
        Finset.noncommProd_insert_of_notMem s a _ _ has
      rw [ih m hsub, hins, Finsupp.notMem_support_iff.mp ha, pow_zero, one_mul]

private theorem powDeriv_add {σ R : Type*} [CommSemiring R] (m₁ m₂ : σ →₀ ℕ) :
    powDeriv (R := R) (m₁ + m₂) = powDeriv m₁ * powDeriv m₂ := by
  classical
  let S := m₁.support ∪ m₂.support
  have h12 : (m₁ + m₂).support ⊆ S := Finsupp.support_add
  rw [powDeriv_eq_noncommProd_subset (m₁ + m₂) h12,
    powDeriv_eq_noncommProd_subset m₁ Finset.subset_union_left,
    powDeriv_eq_noncommProd_subset m₂ Finset.subset_union_right]
  exact noncommProd_pow_add_pderiv S m₁ m₂

/-- Constant-coefficient differential operator `D(∂)` associated to `D : MvPolynomial σ R`,
acting on `MvPolynomial σ R`. -/
noncomputable def diffOp {σ R : Type*} [CommSemiring R] (D : MvPolynomial σ R) :
    Module.End R (MvPolynomial σ R) :=
  ∑ m ∈ D.support, D.coeff m • powDeriv m

/-- Unapplied unfolding equation for `diffOp`. -/
theorem diffOp_def {σ R : Type*} [CommSemiring R] :
    diffOp (σ := σ) (R := R) = fun D ↦ ∑ m ∈ D.support, D.coeff m • powDeriv m :=
  rfl

private theorem diffOp_eq_sum_subset {σ R : Type*} [CommSemiring R] (D : MvPolynomial σ R)
    {S : Finset (σ →₀ ℕ)} (hS : D.support ⊆ S) :
    diffOp D = ∑ m ∈ S, D.coeff m • powDeriv m := by
  unfold diffOp
  refine Finset.sum_subset hS fun m _ hm ↦ ?_
  rw [MvPolynomial.notMem_support_iff.mp hm, zero_smul]

/-- Differential operator of a monomial `a * X^m`. -/
@[simp]
theorem diffOp_monomial {σ R : Type*} [CommSemiring R] (m : σ →₀ ℕ) (a : R) :
    diffOp (MvPolynomial.monomial m a : MvPolynomial σ R) = a • powDeriv m := by
  classical
  rw [diffOp_eq_sum_subset _ MvPolynomial.support_monomial_subset, Finset.sum_singleton,
    MvPolynomial.coeff_monomial, ite_eq_left rfl]

/-- Differential operator of a constant polynomial `C a`. -/
@[simp]
theorem diffOp_C {σ R : Type*} [CommSemiring R] (a : R) :
    diffOp (MvPolynomial.C a : MvPolynomial σ R) = a • (1 : Module.End R (MvPolynomial σ R)) := by
  rw [MvPolynomial.C_apply, diffOp_monomial, powDeriv_zero]

/-- Differential operator of `1` is the identity operator. -/
@[simp]
theorem diffOp_one {σ R : Type*} [CommSemiring R] :
    diffOp (1 : MvPolynomial σ R) = 1 := by
  change diffOp (MvPolynomial.C (1 : R) : MvPolynomial σ R) = 1
  rw [diffOp_C, one_smul]

/-- Differential operator of `0` is the zero operator. -/
@[simp]
theorem diffOp_zero {σ R : Type*} [CommSemiring R] :
    diffOp (0 : MvPolynomial σ R) = 0 := by
  simp [diffOp]

/-- Differential operator of `X i` is `MvPolynomial.pderiv i`. -/
@[simp]
theorem diffOp_X {σ R : Type*} [CommSemiring R] (i : σ) :
    diffOp (MvPolynomial.X i : MvPolynomial σ R) = (MvPolynomial.pderiv i).toLinearMap := by
  rw [MvPolynomial.X, diffOp_monomial, one_smul, powDeriv_single, pow_one]

/-- Additivity of `diffOp`. -/
@[simp]
theorem diffOp_add {σ R : Type*} [CommSemiring R] (D₁ D₂ : MvPolynomial σ R) :
    diffOp (D₁ + D₂) = diffOp D₁ + diffOp D₂ := by
  classical
  rw [diffOp_eq_sum_subset (D₁ + D₂) (MvPolynomial.support_add.trans subset_rfl),
    diffOp_eq_sum_subset D₁ Finset.subset_union_left,
    diffOp_eq_sum_subset D₂ Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [AddMonoidAlgebra.coeff_add]
  exact add_smul (D₁.coeff m) (D₂.coeff m) (powDeriv m)

/-- Scalar compatibility of `diffOp`. -/
@[simp]
theorem diffOp_smul {σ R : Type*} [CommSemiring R] (a : R) (D : MvPolynomial σ R) :
    diffOp (a • D) = a • diffOp D := by
  rw [diffOp_eq_sum_subset (a • D) MvPolynomial.support_smul, diffOp, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_smul]

/-- Multiplicativity of `diffOp`. -/
@[simp]
theorem diffOp_mul {σ R : Type*} [CommSemiring R] (D₁ D₂ : MvPolynomial σ R) :
    diffOp (D₁ * D₂) = diffOp D₁ * diffOp D₂ := by
  induction D₁ using MvPolynomial.induction_on' with
  | add p q hp hq => simp [add_mul, hp, hq]
  | monomial m₁ a₁ =>
    induction D₂ using MvPolynomial.induction_on' with
    | add p q hp hq => simp [mul_add, hp, hq]
    | monomial m₂ a₂ =>
      rw [MvPolynomial.monomial_mul_monomial, diffOp_monomial, diffOp_monomial,
        diffOp_monomial, powDeriv_add]
      ext p
      simp [Algebra.smul_mul_assoc, smul_smul, mul_comm]

/-- Negation compatibility of `diffOp`. -/
theorem diffOp_neg {σ R : Type*} [CommRing R] (D : MvPolynomial σ R) :
    diffOp (-D) = -diffOp D := by
  rw [← neg_one_smul R D, diffOp_smul, neg_one_smul]

/-- Subtraction compatibility of `diffOp`. -/
theorem diffOp_sub {σ R : Type*} [CommRing R] (D₁ D₂ : MvPolynomial σ R) :
    diffOp (D₁ - D₂) = diffOp D₁ - diffOp D₂ := by
  rw [sub_eq_add_neg, diffOp_add, diffOp_neg, ← sub_eq_add_neg]

/-- Power compatibility of `diffOp`. -/
@[simp]
theorem diffOp_pow {σ R : Type*} [CommSemiring R] (D : MvPolynomial σ R) (k : ℕ) :
    diffOp (D ^ k) = diffOp D ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, diffOp_mul, ih, pow_succ]

/-- Sum compatibility of `diffOp`. -/
theorem diffOp_sum {σ R ι : Type*} [CommSemiring R] (s : Finset ι) (f : ι → MvPolynomial σ R) :
    diffOp (∑ i ∈ s, f i) = ∑ i ∈ s, diffOp (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih => rw [Finset.sum_insert has, Finset.sum_insert has, diffOp_add, ih]

/-- Natural-number cast compatibility of `diffOp`. -/
theorem diffOp_natCast {σ R : Type*} [CommSemiring R] (k : ℕ) :
    diffOp (k : MvPolynomial σ R) = (k : R) • (1 : Module.End R (MvPolynomial σ R)) := by
  change diffOp (MvPolynomial.C (k : R) : MvPolynomial σ R) = _
  rw [diffOp_C]

/-- The `k`-th elementary symmetric polynomial as a symbol for `diffOp`. -/
noncomputable def esymmDiffOp (n k : ℕ) : MvPolynomial (Fin n) ℝ :=
  MvPolynomial.esymm (Fin n) ℝ k

/-- The `k`-th power-sum polynomial as a symbol for `diffOp`. -/
noncomputable def psumDiffOp (n k : ℕ) : MvPolynomial (Fin n) ℝ :=
  MvPolynomial.psum (Fin n) ℝ k

/-- Unfolding equation for `esymmDiffOp`. -/
theorem esymmDiffOp_def (n k : ℕ) :
    esymmDiffOp n k = MvPolynomial.esymm (Fin n) ℝ k :=
  rfl

/-- Unfolding equation for `psumDiffOp`. -/
theorem psumDiffOp_def (n k : ℕ) :
    psumDiffOp n k = MvPolynomial.psum (Fin n) ℝ k :=
  rfl

/-- `mixedPartialList is` on polynomial evaluation evaluates `diffOp ((is.map X).prod) P`. -/
theorem mixedPartialList_eval_mvPolynomial {n : ℕ} (is : List (Fin n))
    (P : MvPolynomial (Fin n) ℝ) (t : Fin n → ℝ) :
    mixedPartialList is (fun s ↦ MvPolynomial.eval s P) t =
      MvPolynomial.eval t (diffOp ((is.map MvPolynomial.X).prod) P) := by
  induction is generalizing t with
  | nil => simp
  | cons i is ih =>
    rw [mixedPartialList_cons]
    have hfun : mixedPartialList is (fun s ↦ MvPolynomial.eval s P) =
        fun s ↦ MvPolynomial.eval s (diffOp ((is.map MvPolynomial.X).prod) P) :=
      funext fun s ↦ ih s
    rw [hfun, partialDeriv_eval_mvPolynomial]
    congr 1
    rw [List.map_cons, List.prod_cons, diffOp_mul, diffOp_X]
    rfl

/-- Evaluation of `diffOp (esymmDiffOp n k) P` agrees with `diffOpE k` applied to `eval · P`. -/
theorem eval_diffOp_esymmDiffOp {n k : ℕ} (P : MvPolynomial (Fin n) ℝ) (t : Fin n → ℝ) :
    MvPolynomial.eval t (diffOp (esymmDiffOp n k) P) =
      diffOpE k (fun s ↦ MvPolynomial.eval s P) t := by
  rw [esymmDiffOp_def, MvPolynomial.esymm, diffOp_sum, LinearMap.sum_apply, map_sum, diffOpE_apply]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [mixedPartialList_eval_mvPolynomial]
  have hprod : ((S.sort (· ≤ ·)).map MvPolynomial.X).prod =
      ∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) := by
    rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.sort_eq]
    rfl
  rw [hprod]

private theorem pderiv_pow_apply {σ R : Type*} [CommSemiring R] (i : σ) (k : ℕ)
    (P : MvPolynomial σ R) :
    ((MvPolynomial.pderiv i).toLinearMap ^ k) P = (MvPolynomial.pderiv i)^[k] P := by
  induction k generalizing P with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, Function.iterate_succ_apply']
    rfl

/-- Evaluation of `diffOp (psumDiffOp n k) P` agrees with `diffOpP k` applied to `eval · P`. -/
theorem eval_diffOp_psumDiffOp {n k : ℕ} (P : MvPolynomial (Fin n) ℝ) (t : Fin n → ℝ) :
    MvPolynomial.eval t (diffOp (psumDiffOp n k) P) =
      diffOpP k (fun s ↦ MvPolynomial.eval s P) t := by
  rw [psumDiffOp_def, MvPolynomial.psum, diffOp_sum, LinearMap.sum_apply, map_sum, diffOpP_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [diffOp_pow, diffOp_X, pderiv_pow_apply, ← iteratedPartialDeriv_eval_mvPolynomial]

/-- `diffOp (psumDiffOp n k)` annihilates `vandermondeMvPoly n` for `1 ≤ k ≤ n`. -/
theorem diffOp_psumDiffOp_vandermondeMvPoly {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    diffOp (psumDiffOp n k) (vandermondeMvPoly n) = 0 := by
  rw [psumDiffOp_def, MvPolynomial.psum, diffOp_sum, LinearMap.sum_apply]
  have hterm : ∀ i : Fin n, (((diffOp (MvPolynomial.X i ^ k)) :
      Module.End ℝ (MvPolynomial (Fin n) ℝ)) (vandermondeMvPoly n)) =
      (MvPolynomial.pderiv i)^[k] (vandermondeMvPoly n) := fun i ↦ by
    rw [diffOp_pow, diffOp_X, pderiv_pow_apply]
  simp_rw [hterm]
  exact sum_pderiv_iterate_vandermondeMvPoly_eq_zero hk1 hkn

/-- `diffOp (esymmDiffOp n k)` annihilates `vandermondeMvPoly n` for `1 ≤ k ≤ n`. -/
theorem diffOp_esymmDiffOp_vandermondeMvPoly {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    diffOp (esymmDiffOp n k) (vandermondeMvPoly n) = 0 := by
  have hnewton := MvPolynomial.mul_esymm_eq_sum (Fin n) ℝ k
  have happly := congrArg (fun D ↦ diffOp D (vandermondeMvPoly n)) hnewton
  have hlhs : diffOp ((k : MvPolynomial (Fin n) ℝ) * MvPolynomial.esymm (Fin n) ℝ k)
      (vandermondeMvPoly n) = (k : ℝ) • diffOp (esymmDiffOp n k) (vandermondeMvPoly n) := by
    rw [diffOp_mul, diffOp_natCast, mul_apply_eq_comp, LinearMap.smul_apply,
      one_apply_eq_self, esymmDiffOp_def]
  have hrhs : diffOp ((-1) ^ (k + 1) *
      ∑ a ∈ Finset.antidiagonal k with a.1 < k,
        (-1) ^ a.1 * MvPolynomial.esymm (Fin n) ℝ a.1 * MvPolynomial.psum (Fin n) ℝ a.2)
      (vandermondeMvPoly n) = 0 := by
    rw [diffOp_mul, mul_apply_eq_comp, diffOp_sum, LinearMap.sum_apply]
    have hzero_term : ∀ a ∈ (Finset.antidiagonal k).filter (·.1 < k),
        diffOp ((-1) ^ a.1 * MvPolynomial.esymm (Fin n) ℝ a.1 * MvPolynomial.psum (Fin n) ℝ a.2)
          (vandermondeMvPoly n) = 0 := by
      intro a ha
      rw [Finset.mem_filter, Finset.mem_antidiagonal] at ha
      have ha2_1 : 1 ≤ a.2 := by omega
      have ha2_n : a.2 ≤ n := by omega
      rw [diffOp_mul, mul_apply_eq_comp]
      change diffOp ((-1) ^ a.1 * MvPolynomial.esymm (Fin n) ℝ a.1)
        (diffOp (psumDiffOp n a.2) (vandermondeMvPoly n)) = 0
      rw [diffOp_psumDiffOp_vandermondeMvPoly ha2_1 ha2_n, map_zero]
    rw [Finset.sum_eq_zero hzero_term, map_zero]
  rw [hlhs, hrhs] at happly
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact (smul_eq_zero.mp happly).resolve_left hk_ne

/-- For every `t : Fin n → ℝ` and `1 ≤ k ≤ n`, the sum `E_k V(t)` of all `k`-th order mixed
partial derivatives of `Lagrange.vandermondeProd` vanishes identically. -/
theorem diffOpE_vandermondeProd_eq_zero {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (t : Fin n → ℝ) :
    diffOpE k (Lagrange.vandermondeProd (R := ℝ) (m := n)) t = 0 := by
  have heq : Lagrange.vandermondeProd (R := ℝ) (m := n) =
      fun s ↦ MvPolynomial.eval s (vandermondeMvPoly n) :=
    funext fun s ↦ (eval_vandermondeMvPoly s).symm
  rw [heq, ← eval_diffOp_esymmDiffOp, diffOp_esymmDiffOp_vandermondeMvPoly hk1 hkn, map_zero]

end MixedDerivativeSums

end Papers.arxiv_2603_18867
