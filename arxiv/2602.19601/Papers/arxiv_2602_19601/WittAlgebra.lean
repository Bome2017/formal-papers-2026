module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Y. Chapovskyi and A. Petravchuk, "A family of maximal subalgebras of the Lie algebra $W_n(K)$",
arXiv:2602.19601 (arXiv:2602.19601v1), https://arxiv.org/abs/2602.19601v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Algebra.Lie.WittAlgebra.Basic
public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Algebra.Lie.Semisimple.Defs
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.Algebra.Lie.Graded.Subalgebra

import Mathlib.Data.Fintype.BigOperators
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# The Witt Algebra $W_n(K)$, Standard Grading, and Simplicity

This module sets up the Lie algebra $W_n(K) = \mathrm{Der}_K(K[x_1, \dots, x_n])$ on canonical
Mathlib, TauCeti, and PaperLib carriers, establishes the elementary bracket identities and Euler
derivation formulas, proves that every Lie subalgebra containing the Euler derivation is graded,
and proves that $W_n(K)$ is a simple Lie algebra for $n \ge 1$ over any characteristic-zero
field $K$.

## Main declarations

- `Papers.arxiv_2602_19601.Poly`, `Papers.arxiv_2602_19601.Witt`: the polynomial ring
  $P_n = K[x_1, \dots, x_n]$ and the Witt Lie algebra $W_n(K) = \mathrm{Der}_K(P_n)$.
- `Papers.arxiv_2602_19601.wittBasis`: the free $P_n$-module basis $\{\partial_{x_1}, \dots,
  \partial_{x_n}\}$ of $W_n(K)$.
- `Papers.arxiv_2602_19601.eulerDerivation`: the Euler derivation $E_n = \sum_{j=1}^n x_j
  \partial_{x_j}$ (`MvPolynomial.wittEuler`).
- `Papers.arxiv_2602_19601.bracket_smul_smul`,
  `Papers.arxiv_2602_19601.bracket_smul_smul_of_comm`,
  `Papers.arxiv_2602_19601.eulerDerivation_apply_of_isHomogeneous`,
  `Papers.arxiv_2602_19601.bracket_eulerDerivation_of_mem_homogeneous`: elementary bracket and
  Euler derivation identities (`lm:elem`).
- `Papers.arxiv_2602_19601.wittHomogeneousSubmodule`, `Papers.arxiv_2602_19601.wittComponent`,
  `Papers.arxiv_2602_19601.IsGradedSubalgebra`,
  `Papers.arxiv_2602_19601.isGradedSubalgebra_of_eulerDerivation_mem`,
  `Papers.arxiv_2602_19601.gradedLieAlgebraOfEulerMem`: standard grading on $W_n(K)$ and
  gradedness of subalgebras containing $E_n$ (`lm:grading`).
- `Papers.arxiv_2602_19601.isSimple_witt`: simplicity of $W_n(K)$ for $n \ge 1$ over a field $K$
  of characteristic zero.

## Source correspondence

- Section 1 (`arXiv:2602.19601v1`): `Poly`, `Witt`, `wittBasis`, `wittHomogeneousSubmodule`.
- `lm:elem` (`arXiv:2602.19601v1`): `bracket_smul_smul`, `bracket_smul_smul_of_comm`,
  `eulerDerivation_apply_of_isHomogeneous`, `bracket_eulerDerivation_of_mem_homogeneous`.
- `lm:grading` (`arXiv:2602.19601v1`): `isGradedSubalgebra_of_eulerDerivation_mem`,
  `gradedLieAlgebraOfEulerMem`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2602_19601

open MvPolynomial

/-- The multivariate polynomial ring $P_n = K[x_1, \dots, x_n]$. -/
abbrev Poly (K : Type*) (n : ℕ) [CommSemiring K] : Type _ :=
  MvPolynomial (Fin n) K

/-- The Witt Lie algebra $W_n(K) = \mathrm{Der}_K(P_n)$ of $K$-derivations of $P_n$. -/
abbrev Witt (K : Type*) (n : ℕ) [CommRing K] : Type _ :=
  Derivation K (Poly K n) (Poly K n)

section Defs

/-- Coordinatewise $P_n$-linear equivalence between `(Fin n → Poly K n)` and `Witt K n`,
wrapping `MvPolynomial.derivationEvalEquiv`. -/
noncomputable def wittFunEquiv (K : Type*) (n : ℕ) [CommRing K] :
    (Fin n → Poly K n) ≃ₗ[Poly K n] Witt K n where
  toFun := (MvPolynomial.derivationEvalEquiv K (Fin n)).symm
  map_add' f g := (MvPolynomial.derivationEvalEquiv K (Fin n)).symm.map_add f g
  map_smul' p f := by
    apply MvPolynomial.derivation_ext
    intro i
    have h1 : ((MvPolynomial.derivationEvalEquiv K (Fin n)).symm (p • f)) (X i) = p * f i := by
      rw [← MvPolynomial.derivationEvalEquiv_apply, LinearEquiv.apply_symm_apply]; rfl
    have h2 : (p • (MvPolynomial.derivationEvalEquiv K (Fin n)).symm f) (X i) = p * f i := by
      rw [smul_apply, smul_eq_mul, ← MvPolynomial.derivationEvalEquiv_apply,
        LinearEquiv.apply_symm_apply]
    exact h1.trans h2.symm
  invFun := MvPolynomial.derivationEvalEquiv K (Fin n)
  left_inv f := (MvPolynomial.derivationEvalEquiv K (Fin n)).apply_symm_apply f
  right_inv D := (MvPolynomial.derivationEvalEquiv K (Fin n)).symm_apply_apply D

/-- The standard free `Poly K n`-module basis of `Witt K n` given by partial derivatives
$\partial_{x_1}, \dots, \partial_{x_n}$. -/
noncomputable def wittBasis (K : Type*) (n : ℕ) [CommRing K] :
    Module.Basis (Fin n) (Poly K n) (Witt K n) :=
  Module.Basis.ofEquivFun (wittFunEquiv K n).symm

/-- The Euler derivation $E_n = \sum_{j=1}^n x_j \frac{\partial}{\partial x_j} \in W_n(K)$. -/
noncomputable abbrev eulerDerivation (K : Type*) (n : ℕ) [CommRing K] : Witt K n :=
  MvPolynomial.wittEuler K (Fin n)

/-- Definitional unfolding of `eulerDerivation`. -/
lemma eulerDerivation_def (K : Type*) (n : ℕ) [CommRing K] :
    eulerDerivation K n = ∑ j : Fin n, (X j : Poly K n) • (MvPolynomial.pderiv j : Witt K n) := by
  rw [eulerDerivation, MvPolynomial.wittEuler_def]
  rfl

/-- The $j$-th standard homogeneous component $W_n^{[j]}$ of $W_n(K)$ ($j \in \mathbb{Z}$),
consisting of derivations whose coefficients are homogeneous of degree $j + 1$ when $j \ge -1$,
and $0$ when $j < -1$. -/
abbrev wittHomogeneousSubmodule (K : Type*) (n : ℕ) [CommRing K] (j : ℤ) :
    Submodule K (Witt K n) :=
  MvPolynomial.wittPiece K (Fin n) j

/-- Homogeneous projection $W_n(K) \to W_n^{[j]}$ extracting the degree-$j$ component
(with $0$ for $j < -1$). -/
noncomputable def wittComponent (K : Type*) (n : ℕ) [CommRing K] (j : ℤ) :
    Witt K n →ₗ[K] Witt K n :=
  (Submodule.subtype _).comp
    ((DirectSum.component K ℤ (fun i : ℤ => MvPolynomial.wittPiece K (Fin n) i) j).comp
      (DirectSum.decomposeLinearEquiv (MvPolynomial.wittPiece K (Fin n))).toLinearMap)

/-- Maximal homogeneous degree bound of a derivation $D \in W_n(K)$. -/
noncomputable def wittDegreeBound {K : Type*} [CommRing K] {n : ℕ} (D : Witt K n) : ℕ :=
  Finset.univ.sup fun i : Fin n => (D (X i)).totalDegree

/-- A Lie subalgebra $L \le W_n(K)$ is graded with respect to the standard grading if for every
$D \in L$ and every $j \in \mathbb{Z}$, its degree-$j$ homogeneous component lies in $L$. -/
abbrev IsGradedSubalgebra {K : Type*} [CommRing K] {n : ℕ}
    (L : LieSubalgebra K (Witt K n)) : Prop :=
  DirectSum.SetLike.IsHomogeneous (MvPolynomial.wittPiece K (Fin n)) L

end Defs

section BasicIdentities

variable {K : Type*} [CommRing K] {n : ℕ}

@[simp]
lemma wittFunEquiv_apply (f : Fin n → Poly K n) (i : Fin n) :
    wittFunEquiv K n f (X i) = f i := by
  change (MvPolynomial.derivationEvalEquiv K (Fin n))
    ((MvPolynomial.derivationEvalEquiv K (Fin n)).symm f) i = f i
  rw [LinearEquiv.apply_symm_apply]

@[simp]
lemma wittFunEquiv_symm_apply (D : Witt K n) (i : Fin n) :
    (wittFunEquiv K n).symm D i = D (X i) := by
  rw [wittFunEquiv]
  rfl

@[simp]
lemma wittBasis_apply (i : Fin n) :
    wittBasis K n i = (MvPolynomial.pderiv i : Witt K n) := by
  apply MvPolynomial.derivation_ext
  intro j
  classical
  simp [wittBasis, Module.Basis.coe_ofEquivFun, pderiv_X]

@[simp]
lemma wittBasis_repr (D : Witt K n) (i : Fin n) :
    (wittBasis K n).repr D i = D (X i) := by
  simp [wittBasis]

/-- Evaluating a finite sum of derivations at a polynomial equals the sum of their values. -/
lemma sum_derivation_apply {ι : Type*} (s : Finset ι) (F : ι → Witt K n) (f : Poly K n) :
    (∑ i ∈ s, F i) f = ∑ i ∈ s, F i f := by
  have h := congrFun (congrArg (fun (g : Poly K n →ₗ[K] Poly K n) => (g : Poly K n → Poly K n))
    (Derivation.coe_sum_linearMap s F)) f
  simp only [LinearMap.sum_apply, Derivation.coeFn_coe] at h
  exact h

/-- Every derivation $D \in W_n(K)$ expands uniquely as $\sum_{i=1}^n D(x_i) \partial_{x_i}$. -/
lemma sum_smul_pderiv (D : Witt K n) :
    ∑ i : Fin n, D (X i) • (MvPolynomial.pderiv i : Witt K n) = D :=
  (MvPolynomial.derivation_eq_sum_pderiv K (Fin n) D).symm

/-- Every partial derivative $\partial_{x_i}$ commutes with $\partial_{x_j}$ in $W_n(K)$. -/
@[scoped simp]
lemma bracket_pderiv (i j : Fin n) :
    ⁅(MvPolynomial.pderiv i : Witt K n), (MvPolynomial.pderiv j : Witt K n)⁆ = 0 := by
  apply Derivation.ext
  intro f
  rw [Derivation.commutator_apply, zero_apply]
  exact sub_eq_zero.mpr (pderiv_comm i j f)

/-- Bracket of $P_n$-multiples of derivations:
$[f D_1, g D_2] = f D_1(g) D_2 - g D_2(f) D_1 + fg [D_1, D_2]$. -/
theorem bracket_smul_smul (f g : Poly K n) (D₁ D₂ : Witt K n) :
    ⁅f • D₁, g • D₂⁆ = (f * D₁ g) • D₂ - (g * D₂ f) • D₁ + (f * g) • ⁅D₁, D₂⁆ := by
  apply Derivation.ext
  intro h
  simp only [Derivation.commutator_apply, add_apply, sub_apply, smul_apply, smul_eq_mul]
  rw [D₁.leibniz g (D₂ h), D₂.leibniz f (D₁ h)]
  simp only [smul_eq_mul]
  ring

/-- Bracket of $P_n$-multiples of commuting derivations:
$[f D_1, g D_2] = f D_1(g) D_2 - g D_2(f) D_1$. -/
theorem bracket_smul_smul_of_comm {f g : Poly K n} {D₁ D₂ : Witt K n}
    (hcomm : ⁅D₁, D₂⁆ = 0) :
    ⁅f • D₁, g • D₂⁆ = (f * D₁ g) • D₂ - (g * D₂ f) • D₁ := by
  rw [bracket_smul_smul, hcomm, smul_zero, add_zero]

/-- Specialization of the bracket formula to coordinate partial derivatives. -/
theorem bracket_smul_pderiv (f g : Poly K n) (i j : Fin n) :
    ⁅f • (MvPolynomial.pderiv i : Witt K n), g • (MvPolynomial.pderiv j : Witt K n)⁆ =
      (f * MvPolynomial.pderiv i g) • (MvPolynomial.pderiv j : Witt K n) -
        (g * MvPolynomial.pderiv j f) • (MvPolynomial.pderiv i : Witt K n) :=
  bracket_smul_smul_of_comm (bracket_pderiv i j)

/-- Evaluation of `eulerDerivation` on a polynomial $f$: $E_n(f) = \sum_j x_j \partial_{x_j} f$. -/
lemma eulerDerivation_apply (f : Poly K n) :
    eulerDerivation K n f = ∑ j : Fin n, X j * MvPolynomial.pderiv j f := by
  rw [eulerDerivation_def, sum_derivation_apply]
  rfl

/-- Evaluation of `eulerDerivation` on a coordinate indeterminate $x_i$: $E_n(x_i) = x_i$. -/
lemma eulerDerivation_X (i : Fin n) :
    eulerDerivation K n (X i : Poly K n) = X i :=
  MvPolynomial.wittEuler_X K (Fin n) i

/-- Euler's identity: $E_n(f) = m f$ for any homogeneous polynomial $f$ of degree $m$. -/
theorem eulerDerivation_apply_of_isHomogeneous {f : Poly K n} {m : ℕ}
    (hf : f.IsHomogeneous m) :
    eulerDerivation K n f = (m : Poly K n) * f := by
  rw [eulerDerivation_apply, hf.sum_X_mul_pderiv, nsmul_eq_mul]

/-- Each variable image `D (X i)` of a derivation `D ∈ wittHomogeneousSubmodule K n k` is
homogeneous of degree `(k + 1).toNat`. -/
lemma isHomogeneous_coeff_of_mem_wittPiece {D : Witt K n} {k : ℤ}
    (hD : D ∈ wittHomogeneousSubmodule K n k) (i : Fin n) :
    (D (X i)).IsHomogeneous (k + 1).toNat := by
  by_cases hk : -1 ≤ k
  · intro d hd
    have hdeg : (d.degree : ℤ) = k + 1 := by
      by_contra hne
      exact hd ((MvPolynomial.mem_wittPiece_iff K (Fin n)).mp hD i d hne)
    have hdeg' : d.degree = (k + 1).toNat := by omega
    rw [Finsupp.degree_eq_weight_one] at hdeg'
    exact hdeg'
  · have hklt : k < -1 := by omega
    have hbot : D ∈ (⊥ : Submodule K (Witt K n)) := by
      rw [← MvPolynomial.wittPiece_eq_bot_of_lt_neg_one K (Fin n) hklt]
      exact hD
    rw [(Submodule.mem_bot K).mp hbot, zero_apply]
    exact isHomogeneous_zero _ _ _

/-- Coordinate partial derivatives $\partial_{x_r}$ lie in $W_n^{[-1]}$. -/
lemma pderiv_mem_wittHomogeneousSubmodule (r : Fin n) :
    (MvPolynomial.pderiv r : Witt K n) ∈ wittHomogeneousSubmodule K n (-1) :=
  MvPolynomial.pderiv_mem_wittPiece_neg_one K (Fin n) r

/-- Membership criterion for `wittHomogeneousSubmodule`. -/
lemma mem_wittHomogeneousSubmodule_iff {D : Witt K n} {j : ℤ} :
    D ∈ wittHomogeneousSubmodule K n j ↔
      (-1 ≤ j ∧ ∀ i : Fin n, (D (X i)).IsHomogeneous (j + 1).toNat) ∨ D = 0 := by
  refine ⟨fun hD => ?_, fun h => ?_⟩
  · by_cases hj : -1 ≤ j
    · exact Or.inl ⟨hj, fun i => isHomogeneous_coeff_of_mem_wittPiece hD i⟩
    · have hjlt : j < -1 := by omega
      refine Or.inr ((Submodule.mem_bot K).mp ?_)
      rw [← MvPolynomial.wittPiece_eq_bot_of_lt_neg_one K (Fin n) hjlt]
      exact hD
  · rcases h with ⟨hj, hhom⟩ | rfl
    · rw [wittHomogeneousSubmodule, MvPolynomial.mem_wittPiece_iff]
      intro i α hα
      apply (hhom i).coeff_eq_zero
      omega
    · exact zero_mem _

/-- For any homogeneous derivation $D \in W_n^{[k]}$, $[E_n, D] = k D$. -/
theorem bracket_eulerDerivation_of_mem_homogeneous {D : Witt K n} {k : ℤ}
    (hD : D ∈ wittHomogeneousSubmodule K n k) :
    ⁅eulerDerivation K n, D⁆ = k • D := by
  rw [eulerDerivation, MvPolynomial.lie_wittEuler_of_mem_wittPiece K (Fin n) hD,
    Int.cast_smul_eq_zsmul]

/-- Standard grading bracket compatibility: $[W_n^{[i]}, W_n^{[j]}] \subseteq W_n^{[i + j]}$. -/
theorem bracket_mem_wittHomogeneousSubmodule {D₁ D₂ : Witt K n} {i j : ℤ}
    (h₁ : D₁ ∈ wittHomogeneousSubmodule K n i) (h₂ : D₂ ∈ wittHomogeneousSubmodule K n j) :
    ⁅D₁, D₂⁆ ∈ wittHomogeneousSubmodule K n (i + j) :=
  MvPolynomial.lie_mem_wittPiece K (Fin n) h₁ h₂

/-- Evaluation of `wittComponent K n j` on a derivation $D$. -/
@[simp]
lemma wittComponent_apply (D : Witt K n) (j : ℤ) :
    wittComponent K n j D =
      (DirectSum.decompose (MvPolynomial.wittPiece K (Fin n)) D j : Witt K n) := by
  rw [wittComponent]
  rfl

/-- The degree-$j$ projection `wittComponent K n j D` belongs to
`wittHomogeneousSubmodule K n j`. -/
lemma wittComponent_mem (D : Witt K n) (j : ℤ) :
    wittComponent K n j D ∈ wittHomogeneousSubmodule K n j := by
  rw [wittComponent_apply]
  exact (DirectSum.decompose (MvPolynomial.wittPiece K (Fin n)) D j).2

/-- Homogeneous components of degree strictly less than $-1$ vanish identically. -/
lemma wittComponent_of_lt {D : Witt K n} {j : ℤ} (hj : j < -1) :
    wittComponent K n j D = 0 := by
  have hmem := wittComponent_mem D j
  rw [wittHomogeneousSubmodule, MvPolynomial.wittPiece_eq_bot_of_lt_neg_one K (Fin n) hj] at hmem
  exact (Submodule.mem_bot K).mp hmem

/-- `wittComponent K n j` fixes elements of `wittHomogeneousSubmodule K n k` when $j = k$ and
annihilates them when $j \ne k$. -/
lemma wittComponent_of_mem {D : Witt K n} {k j : ℤ}
    (hD : D ∈ wittHomogeneousSubmodule K n k) :
    wittComponent K n j D = if j = k then D else 0 := by
  rw [wittComponent_apply]
  split_ifs with hjk
  · subst hjk
    exact DirectSum.decompose_of_mem_same (MvPolynomial.wittPiece K (Fin n)) hD
  · exact DirectSum.decompose_of_mem_ne (MvPolynomial.wittPiece K (Fin n)) hD (Ne.symm hjk)

/-- Definitional unfolding of `wittDegreeBound`. -/
lemma wittDegreeBound_def (D : Witt K n) :
    wittDegreeBound D = Finset.univ.sup fun i : Fin n => (D (X i)).totalDegree := by
  rw [wittDegreeBound]

/-- Every derivation $D \in W_n(K)$ equals the sum of its nonzero homogeneous components over
the direct-sum decomposition support. -/
private lemma sum_support_wittComponent
    [∀ j (x : MvPolynomial.wittPiece K (Fin n) j), Decidable (x ≠ 0)] (D : Witt K n) :
    ∑ j ∈ (DirectSum.decompose (MvPolynomial.wittPiece K (Fin n)) D).support,
      wittComponent K n j D = D := by
  simpa only [wittComponent_apply] using
    DirectSum.sum_support_decompose (MvPolynomial.wittPiece K (Fin n)) D

private lemma wittComponent_eq_zero_of_wittDegreeBound_lt {D : Witt K n} {j : ℤ}
    (hgt : (wittDegreeBound D : ℤ) - 1 < j) :
    wittComponent K n j D = 0 := by
  have hDeq : D = ∑ i : Fin n, ∑ α ∈ (D (X i)).support,
      (D (X i)).coeff α • MvPolynomial.derivationMonomial K α i := by
    conv_lhs => rw [← sum_smul_pderiv D]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [(D (X i)).as_sum]
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [MvPolynomial.derivationMonomial_def, monomial_eq, monomial_eq, C_1, one_mul,
      ← smul_eq_C_mul, smul_assoc]
  rw [hDeq, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun α hα => ?_
  rw [map_smul]
  have hdeg_le : α.degree ≤ wittDegreeBound D :=
    (le_totalDegree hα).trans
      (Finset.le_sup (f := fun r : Fin n => (D (X r)).totalDegree) (Finset.mem_univ i))
  have hmem : MvPolynomial.derivationMonomial K α i ∈
      wittHomogeneousSubmodule K n ((α.degree : ℤ) - 1) :=
    MvPolynomial.derivationMonomial_mem_wittPiece K (Fin n) (by omega) i
  rw [wittComponent_of_mem hmem, ite_eq_right (by omega), smul_zero]

/-- Every derivation $D \in W_n(K)$ is the finite sum of its homogeneous components
`wittComponent K n (m - 1 : ℤ) D` for $0 \le m \le \mathrm{wittDegreeBound}\,D$. -/
lemma sum_wittComponent (D : Witt K n) :
    ∑ m ∈ Finset.range (wittDegreeBound D + 1), wittComponent K n ((m : ℤ) - 1) D = D := by
  classical
  let d := DirectSum.decompose (MvPolynomial.wittPiece K (Fin n)) D
  let s : Finset ℤ := Finset.image (fun m : ℕ => (m : ℤ) - 1)
    (Finset.range (wittDegreeBound D + 1))
  have hsub : d.support ⊆ s := by
    intro j hj
    have hne : wittComponent K n j D ≠ 0 := by
      intro hz
      apply (DFinsupp.mem_support_iff (f := d)).mp hj
      exact Subtype.ext hz
    have hge : -1 ≤ j := by
      by_contra hlt
      exact hne (wittComponent_of_lt (by omega))
    have hle : j ≤ (wittDegreeBound D : ℤ) - 1 := by
      by_contra hgt
      exact hne (wittComponent_eq_zero_of_wittDegreeBound_lt (by omega))
    refine Finset.mem_image.mpr ⟨(j + 1).toNat, Finset.mem_range.mpr ?_, ?_⟩ <;> omega
  have hzero : ∀ j ∈ s, j ∉ d.support → wittComponent K n j D = 0 := by
    intro j _ hj
    exact congrArg Subtype.val ((DFinsupp.notMem_support_iff (f := d)).mp hj)
  have himg : ∑ j ∈ s, wittComponent K n j D =
      ∑ m ∈ Finset.range (wittDegreeBound D + 1), wittComponent K n ((m : ℤ) - 1) D :=
    Finset.sum_image fun m₁ _ m₂ _ hm => by omega
  rw [← himg, ← Finset.sum_subset hsub hzero]
  exact sum_support_wittComponent D

/-- Characterization of `IsGradedSubalgebra`. -/
lemma isGradedSubalgebra_iff (L : LieSubalgebra K (Witt K n)) :
    IsGradedSubalgebra L ↔ ∀ D ∈ L, ∀ j : ℤ, wittComponent K n j D ∈ L :=
  ⟨fun h D hD j => by rw [wittComponent_apply]; exact h (i := j) hD,
    fun h j D hD => by simpa only [wittComponent_apply] using h D hD j⟩

/-- Commutator with $\partial_{x_j}$ differentiates coefficients with respect to $x_j$:
$[\partial_{x_j}, D](x_i) = \partial_{x_j}(D(x_i))$. -/
lemma bracket_pderiv_left_X (j i : Fin n) (D : Witt K n) :
    ⁅(MvPolynomial.pderiv j : Witt K n), D⁆ (X i) = MvPolynomial.pderiv j (D (X i)) := by
  rw [Derivation.commutator_apply]
  classical
  simp only [pderiv_X, Pi.single_apply]
  split_ifs with hij
  · subst hij
    rw [Derivation.map_one_eq_zero, sub_zero]
  · rw [Derivation.map_zero, sub_zero]

/-- Partial differentiation does not increase total degree. -/
lemma totalDegree_pderiv_le (j : Fin n) (f : Poly K n) :
    (MvPolynomial.pderiv j f).totalDegree ≤ f.totalDegree := by
  classical
  rw [totalDegree]
  refine Finset.sup_le fun m hm => ?_
  have hm0 : (MvPolynomial.pderiv j f).coeff m ≠ 0 := Finsupp.mem_support_iff.mp hm
  rw [coeff_pderiv] at hm0
  have hsupp : m + Finsupp.single j 1 ∈ f.support :=
    Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul hm0)
  have hle : m.sum (fun _ e => e) ≤ (m + Finsupp.single j 1).sum (fun _ e => e) := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    exact Nat.le_add_right _ _
  exact hle.trans (le_totalDegree hsupp)

/-- Nonzero partial derivative strictly decreases total degree. -/
lemma totalDegree_pderiv_lt {j : Fin n} {f : Poly K n} (hf : MvPolynomial.pderiv j f ≠ 0) :
    (MvPolynomial.pderiv j f).totalDegree < f.totalDegree := by
  classical
  have hne : (MvPolynomial.pderiv j f).support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    apply hf
    rw [← MvPolynomial.support_eq_empty (p := MvPolynomial.pderiv j f)]
    exact h0
  rw [totalDegree, ← Finset.sup'_eq_sup hne, Finset.sup'_lt_iff]
  intro m hm
  have hm0 : (MvPolynomial.pderiv j f).coeff m ≠ 0 := Finsupp.mem_support_iff.mp hm
  rw [coeff_pderiv] at hm0
  have hsupp : m + Finsupp.single j 1 ∈ f.support :=
    Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul hm0)
  have hlt : m.sum (fun _ e => e) < (m + Finsupp.single j 1).sum (fun _ e => e) := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl]
    omega
  exact hlt.trans_le (le_totalDegree hsupp)

/-- $W_n(R)$ is non-abelian for every $n \ge 1$ over any nontrivial commutative ring $R$:
$[\partial_{x_0}, x_0 \partial_{x_0}] = \partial_{x_0} \neq 0$. -/
theorem witt_not_isLieAbelian [Nontrivial K] (hn : 0 < n) :
    ¬ IsLieAbelian (Witt K n) := by
  intro hab
  let i₀ : Fin n := ⟨0, hn⟩
  have h0 : ⁅(MvPolynomial.pderiv i₀ : Witt K n),
      (X i₀ : Poly K n) • (MvPolynomial.pderiv i₀ : Witt K n)⁆ = 0 :=
    hab.trivial _ _
  have h1 : ⁅(MvPolynomial.pderiv i₀ : Witt K n),
      (X i₀ : Poly K n) • (MvPolynomial.pderiv i₀ : Witt K n)⁆ =
        (MvPolynomial.pderiv i₀ : Witt K n) := by
    have h := bracket_smul_pderiv (1 : Poly K n) (X i₀) i₀ i₀
    rw [one_smul, one_mul, pderiv_X_self, Derivation.map_one_eq_zero, mul_zero, zero_smul,
      sub_zero, one_smul] at h
    exact h
  have hval := congrArg (fun D : Witt K n => D (X i₀)) (h1.symm.trans h0)
  simp only [pderiv_X_self, zero_apply] at hval
  exact one_ne_zero hval

end BasicIdentities

section GradedCharZero

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

/-- Any Lie subalgebra $L \le W_n(K)$ over a characteristic-zero field containing the Euler
derivation $E_n$ is graded with respect to the standard grading (`lm:grading`). -/
theorem isGradedSubalgebra_of_eulerDerivation_mem
    {L : LieSubalgebra K (Witt K n)} (hE : eulerDerivation K n ∈ L) :
    IsGradedSubalgebra L := by
  classical
  rw [isGradedSubalgebra_iff]
  intro D hD
  have hmain : ∀ k : ℕ, ∀ s : Finset ℤ, s.card = k →
      ∀ (c : ℤ → Witt K n), (∀ j ∈ s, c j ∈ wittHomogeneousSubmodule K n j) →
      (∑ j ∈ s, c j) ∈ L → ∀ j ∈ s, c j ∈ L := by
    intro k
    induction k with
    | zero =>
      intro s hs _ _ _ j hj
      rw [Finset.card_eq_zero.mp hs] at hj
      exact (Finset.notMem_empty j hj).elim
    | succ k ih =>
      intro s hs c hc hsum j hj
      rcases k with _ | k
      · obtain ⟨j₀, rfl⟩ := Finset.card_eq_one.mp hs
        rw [Finset.mem_singleton] at hj
        subst hj
        simpa using hsum
      · obtain ⟨a, ha, ha_ne⟩ : ∃ a ∈ s, a ≠ j := by
          by_contra hnone
          push Not at hnone
          have hsub : s ⊆ {j} := fun x hx => Finset.mem_singleton.mpr (hnone x hx)
          have hcard : s.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
          omega
        let s' := s.erase a
        have hs'_card : s'.card = k + 1 := by
          rw [Finset.card_erase_of_mem ha, hs]
          omega
        have hbracket_in : ⁅eulerDerivation K n, ∑ x ∈ s, c x⁆ ∈ L := L.lie_mem hE hsum
        have hdiff_in : ⁅eulerDerivation K n, ∑ x ∈ s, c x⁆ - (a : K) • (∑ x ∈ s, c x) ∈ L :=
          L.sub_mem hbracket_in (L.smul_mem (a : K) hsum)
        have hdecomp :
            ⁅eulerDerivation K n, ∑ x ∈ s, c x⁆ - (a : K) • (∑ x ∈ s, c x) =
              ∑ x ∈ s', (x - a) • c x := by
          rw [lie_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
          have hterms : ∀ x ∈ s,
              ⁅eulerDerivation K n, c x⁆ - (a : K) • c x = (x - a) • c x := by
            intro x hx
            rw [bracket_eulerDerivation_of_mem_homogeneous (hc x hx), sub_smul,
              Int.cast_smul_eq_zsmul]
          rw [Finset.sum_congr rfl hterms]
          rw [← Finset.add_sum_erase s _ ha, sub_self, zero_smul, zero_add]
        rw [hdecomp] at hdiff_in
        have hc' : ∀ x ∈ s', (x - a) • c x ∈ wittHomogeneousSubmodule K n x := by
          intro x hx
          rw [← Int.cast_smul_eq_zsmul K (x - a) (c x)]
          exact (wittHomogeneousSubmodule K n x).smul_mem ((x - a : ℤ) : K)
            (hc x (Finset.mem_of_mem_erase hx))
        have hj' : j ∈ s' := Finset.mem_erase.mpr ⟨ha_ne.symm, hj⟩
        have hscaled := ih s' hs'_card (fun x => (x - a) • c x) hc' hdiff_in j hj'
        have hne_z : ((j - a : ℤ) : K) ≠ 0 := by
          intro hz
          apply ha_ne
          have hsub0 : (j - a : ℤ) = 0 := Int.cast_injective (by simpa using hz)
          omega
        have hinv : ((j - a : ℤ) : K)⁻¹ • ((j - a) • c j) ∈ L :=
          L.smul_mem _ hscaled
        have hsmul_id : ((j - a : ℤ) : K)⁻¹ • ((j - a) • c j) = c j := by
          rw [← Int.cast_smul_eq_zsmul K (j - a) (c j), smul_smul, inv_mul_cancel₀ hne_z,
            one_smul]
        rwa [hsmul_id] at hinv
  let d := DirectSum.decompose (MvPolynomial.wittPiece K (Fin n)) D
  have hcomp_in : ∀ x ∈ d.support, wittComponent K n x D ∈ L :=
    hmain d.support.card d.support rfl (fun x => wittComponent K n x D)
      (fun x _ => wittComponent_mem D x) (by rwa [sum_support_wittComponent D])
  intro j
  by_cases hj : j ∈ d.support
  · exact hcomp_in j hj
  · have h0 : wittComponent K n j D = 0 :=
      congrArg Subtype.val ((DFinsupp.notMem_support_iff (f := d)).mp hj)
    rw [h0]
    exact L.zero_mem

/-- Canonical $\mathbb{Z}$-graded Lie algebra structure inherited by a Lie subalgebra
$L \le W_n(K)$ containing the Euler derivation $E_n$. -/
@[instance_reducible]
noncomputable def gradedLieAlgebraOfEulerMem
    {L : LieSubalgebra K (Witt K n)} (hE : eulerDerivation K n ∈ L) :
    GradedLieAlgebra
      (fun i : ℤ => (MvPolynomial.wittPiece K (Fin n) i).comap L.incl.toLinearMap) :=
  LieSubalgebra.gradedLieAlgebra L (MvPolynomial.wittPiece K (Fin n))
    (isGradedSubalgebra_of_eulerDerivation_mem hE)

end GradedCharZero

section Simplicity

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

/-- Formal partial antiderivative $\int \cdot \, dx_k$ on $P_n = K[x_1, \dots, x_n]$ in
characteristic zero, sending $\sum_\alpha c_\alpha x^\alpha$ to
$\sum_\alpha \frac{c_\alpha}{\alpha_k + 1} x^{\alpha + e_k}$. -/
noncomputable def polyIntegral (k : Fin n) (f : Poly K n) : Poly K n :=
  ∑ d ∈ f.support, monomial (d + Finsupp.single k 1) (f.coeff d * ((d k + 1 : ℕ) : K)⁻¹)

/-- Differentiating the partial antiderivative `polyIntegral k f` with respect to $x_k$ recovers
$f$. -/
@[simp]
lemma pderiv_polyIntegral (k : Fin n) (f : Poly K n) :
    MvPolynomial.pderiv k (polyIntegral k f) = f := by
  classical
  rw [polyIntegral, map_sum]
  calc
    ∑ d ∈ f.support, MvPolynomial.pderiv k
        (monomial (d + Finsupp.single k 1) (f.coeff d * ((d k + 1 : ℕ) : K)⁻¹))
      = ∑ d ∈ f.support, monomial d (f.coeff d) := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [pderiv_monomial]
          simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
            add_tsub_cancel_right, Nat.cast_add, Nat.cast_one]
          have hne : ((d k : K) + 1) ≠ 0 := by
            norm_cast
          rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]
    _ = f := f.as_sum.symm

omit [CharZero K] in
/-- If $k \in s$ and $f$ uses only variables in $s$, then `polyIntegral k f` also uses only
variables in $s$. -/
lemma polyIntegral_mem_supported {k : Fin n} {s : Set (Fin n)} (hks : k ∈ s)
    {f : Poly K n} (hf : f ∈ supported K s) :
    polyIntegral k f ∈ supported K s := by
  classical
  rw [polyIntegral]
  refine Subalgebra.sum_mem _ fun d hd => ?_
  have hmem : ∀ i ∈ (d + Finsupp.single k 1).support, i ∈ s := by
    intro i hi
    have hdisj := Finsupp.support_add hi
    rcases Finset.mem_union.mp hdisj with hid | hik
    · have hiv : i ∈ f.vars := (mem_vars_iff_mem_support i).mpr ⟨d, hd, hid⟩
      exact (mem_supported.mp hf) hiv
    · have : i = k := Finset.mem_singleton.mp (Finsupp.support_single_subset hik)
      exact this ▸ hks
  rw [monomial_eq]
  refine Subalgebra.mul_mem _ (algebraMap_mem (supported K s) _) ?_
  refine Subalgebra.prod_mem _ fun i hi => ?_
  refine Subalgebra.pow_mem _ ?_ _
  exact X_mem_supported.mpr (hmem i hi)

/-- Over a characteristic-zero field, `pderiv j f = 0 ↔ j ∉ f.vars`. -/
lemma pderiv_eq_zero_iff_notMem_vars {j : Fin n} {f : Poly K n} :
    MvPolynomial.pderiv j f = 0 ↔ j ∉ f.vars := by
  classical
  refine ⟨fun hp hj => ?_, pderiv_eq_zero_of_notMem_vars⟩
  obtain ⟨d, hd, hdj⟩ := (mem_vars_iff_mem_support j).mp hj
  have hdj_ne : d j ≠ 0 := Finsupp.mem_support_iff.mp hdj
  set m : Fin n →₀ ℕ := d - Finsupp.single j 1
  have hdm : m + Finsupp.single j 1 = d := by
    ext k
    by_cases hkj : k = j
    · subst hkj
      simp only [m, Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_eq_same]
      omega
    · simp [m, Finsupp.single_eq_of_ne hkj]
  have h0 : (MvPolynomial.pderiv j f).coeff m = 0 := by simp [hp]
  rw [coeff_pderiv, hdm, ← Nat.cast_succ] at h0
  have hne : ((m j + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  exact (mem_support_iff.mp hd) ((mul_eq_zero.mp h0).resolve_right hne)

/-- Any nonzero Lie ideal $I \trianglelefteq W_n(K)$ ($K$ field of characteristic $0$) contains a
nonzero constant-coefficient derivation $\sum_i c_i \partial_{x_i}$ with $c_i \in K$. -/
lemma exists_const_mem_of_ne_bot {I : LieIdeal K (Witt K n)} (hI : I ≠ ⊥) :
    ∃ (c : Fin n → K) (k : Fin n), c k ≠ 0 ∧
      (∑ i : Fin n, (C (c i) : Poly K n) • (MvPolynomial.pderiv i : Witt K n)) ∈ I := by
  obtain ⟨D, hDI, hD0⟩ : ∃ D ∈ I, D ≠ 0 := by
    by_contra h
    push Not at h
    apply hI
    ext x
    simp only [LieSubmodule.mem_bot]
    exact ⟨fun hx => h x hx, fun hx => hx ▸ I.zero_mem⟩
  have hind : ∀ (m : ℕ) (D : Witt K n), D ∈ I → D ≠ 0 →
      (∑ i : Fin n, (D (X i)).totalDegree) ≤ m →
      ∃ (c : Fin n → K) (k : Fin n), c k ≠ 0 ∧
        (∑ i : Fin n, (C (c i) : Poly K n) • (MvPolynomial.pderiv i : Witt K n)) ∈ I := by
    intro m
    induction m with
    | zero =>
      intro D hDI hD0 hsum0
      have hdeg0 : ∀ i : Fin n, (D (X i)).totalDegree = 0 := by
        intro i
        have hi := Finset.single_le_sum (fun j _ => Nat.zero_le (D (X j)).totalDegree)
          (Finset.mem_univ i)
        omega
      let c : Fin n → K := fun i => (D (X i)).coeff 0
      have hc_eq : ∀ i : Fin n, D (X i) = C (c i) := fun i =>
        totalDegree_eq_zero_iff_eq_C.mp (hdeg0 i)
      obtain ⟨k, hk⟩ : ∃ k : Fin n, c k ≠ 0 := by
        by_contra hnone
        push Not at hnone
        apply hD0
        apply MvPolynomial.derivation_ext
        intro i
        rw [hc_eq i, hnone i, map_zero, zero_apply]
      have hDeq : D = ∑ i : Fin n, (C (c i) : Poly K n) • (MvPolynomial.pderiv i : Witt K n) := by
        conv_lhs => rw [← sum_smul_pderiv D]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hc_eq i]
      exact ⟨c, k, hk, hDeq ▸ hDI⟩
    | succ m ih =>
      intro D hDI hD0 hle
      by_cases hzero : (∑ i : Fin n, (D (X i)).totalDegree) = 0
      · exact ih D hDI hD0 (hzero ▸ Nat.zero_le m)
      · have hex_pos : ∃ i₀ : Fin n, 0 < (D (X i₀)).totalDegree := by
          by_contra hnone
          push Not at hnone
          apply hzero
          exact Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (by
            have := hnone i
            omega)
        obtain ⟨i₀, hi₀⟩ := hex_pos
        have hvars : (D (X i₀)).vars.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          have hC := vars_eq_empty_iff_eq_C.mp hempty
          have hdeg : (D (X i₀)).totalDegree = 0 := by rw [hC, totalDegree_C]
          omega
        obtain ⟨j, hj⟩ := hvars
        have hpne : MvPolynomial.pderiv j (D (X i₀)) ≠ 0 := by
          intro h0
          rw [pderiv_eq_zero_iff_notMem_vars] at h0
          exact h0 hj
        let D' : Witt K n := ⁅(MvPolynomial.pderiv j : Witt K n), D⁆
        have hD'I : D' ∈ I := I.lie_mem hDI
        have hD'_X : ∀ i : Fin n, D' (X i) = MvPolynomial.pderiv j (D (X i)) := fun i =>
          bracket_pderiv_left_X j i D
        have hD'0 : D' ≠ 0 := by
          intro h0
          apply hpne
          rw [← hD'_X i₀, h0, zero_apply]
        have hdeg_le : ∀ i : Fin n, (D' (X i)).totalDegree ≤ (D (X i)).totalDegree := by
          intro i
          rw [hD'_X i]
          exact totalDegree_pderiv_le j (D (X i))
        have hdeg_lt : (D' (X i₀)).totalDegree < (D (X i₀)).totalDegree := by
          rw [hD'_X i₀]
          exact totalDegree_pderiv_lt hpne
        have hsum_lt : (∑ i : Fin n, (D' (X i)).totalDegree) <
            ∑ i : Fin n, (D (X i)).totalDegree :=
          Finset.sum_lt_sum (fun i _ => hdeg_le i) ⟨i₀, Finset.mem_univ i₀, hdeg_lt⟩
        exact ih D' hD'I hD'0 (by omega)
  exact hind (∑ i : Fin n, (D (X i)).totalDegree) D hDI hD0 le_rfl

/-- Any nonzero Lie ideal $I \trianglelefteq W_n(K)$ over a characteristic-zero field $K$ is
equal to $\top$. -/
theorem ideal_eq_top_of_ne_bot {I : LieIdeal K (Witt K n)} (hI : I ≠ ⊥) : I = ⊤ := by
  obtain ⟨c, k, hck, hCmem⟩ := exists_const_mem_of_ne_bot hI
  let D₀ : Witt K n := ∑ i : Fin n, (C (c i) : Poly K n) • (MvPolynomial.pderiv i : Witt K n)
  have hD0_X : ∀ i : Fin n, D₀ (X i) = C (c i) := by
    intro i
    classical
    simp [D₀, pderiv_X, Pi.single_apply]
  have hpderiv_k : (MvPolynomial.pderiv k : Witt K n) ∈ I := by
    let Y : Witt K n := ((c k)⁻¹ : K) • ((X k : Poly K n) • (MvPolynomial.pderiv k : Witt K n))
    have hbr : ⁅D₀, Y⁆ ∈ I := by
      have hneg := I.lie_mem (x := Y) hCmem
      rw [← lie_skew D₀ Y]
      exact I.neg_mem hneg
    have hbr_eq : ⁅D₀, Y⁆ = (MvPolynomial.pderiv k : Witt K n) := by
      dsimp [Y]
      rw [lie_smul]
      have hbr0 : ⁅D₀, (X k : Poly K n) • (MvPolynomial.pderiv k : Witt K n)⁆ =
          (C (c k) : Poly K n) • (MvPolynomial.pderiv k : Witt K n) := by
        have hcomm : ⁅D₀, (MvPolynomial.pderiv k : Witt K n)⁆ = 0 := by
          apply MvPolynomial.derivation_ext
          intro j
          have hskew : ⁅D₀, (MvPolynomial.pderiv k : Witt K n)⁆ =
              -⁅(MvPolynomial.pderiv k : Witt K n), D₀⁆ := (lie_skew _ _).symm
          rw [hskew, neg_apply, bracket_pderiv_left_X, hD0_X j, pderiv_C, neg_zero, zero_apply]
        have h1 : ⁅(1 : Poly K n) • D₀, (X k : Poly K n) • (MvPolynomial.pderiv k : Witt K n)⁆ =
            (1 * D₀ (X k)) • (MvPolynomial.pderiv k : Witt K n) -
              (X k * (MvPolynomial.pderiv k : Witt K n) 1) • D₀ +
            (1 * X k) • ⁅D₀, (MvPolynomial.pderiv k : Witt K n)⁆ :=
          bracket_smul_smul 1 (X k) D₀ (MvPolynomial.pderiv k)
        rw [one_smul, one_mul, one_mul, Derivation.map_one_eq_zero, mul_zero, zero_smul, sub_zero,
          hcomm, smul_zero, add_zero, hD0_X k] at h1
        exact h1
      rw [hbr0]
      apply MvPolynomial.derivation_ext
      intro j
      simp only [smul_apply, smul_eq_mul, smul_eq_C_mul, ← mul_assoc, ← C_mul]
      rw [inv_mul_cancel₀ hck, C_1, one_mul]
    rwa [hbr_eq] at hbr
  have hall_smul : ∀ (f : Poly K n) (i : Fin n),
      f • (MvPolynomial.pderiv i : Witt K n) ∈ I := by
    intro f i
    let g : Poly K n := polyIntegral k f
    have hmem_br : ⁅g • (MvPolynomial.pderiv i : Witt K n),
        (MvPolynomial.pderiv k : Witt K n)⁆ ∈ I :=
      I.lie_mem hpderiv_k
    have hbr_eq :
        ⁅g • (MvPolynomial.pderiv i : Witt K n), (MvPolynomial.pderiv k : Witt K n)⁆ =
          -(f • (MvPolynomial.pderiv i : Witt K n)) := by
      have h := bracket_smul_pderiv g 1 i k
      rw [one_smul] at h
      rw [h, Derivation.map_one_eq_zero, mul_zero, zero_smul, zero_sub, one_mul,
        pderiv_polyIntegral k f]
    rw [hbr_eq] at hmem_br
    exact I.neg_mem_iff.mp hmem_br
  rw [eq_top_iff]
  intro D _
  rw [← sum_smul_pderiv D]
  exact I.sum_mem fun i _ => hall_smul (D (X i)) i

/-- For $n \ge 1$ and $K$ a field of characteristic zero, the Witt Lie algebra $W_n(K)$ is a
simple Lie algebra (`LieAlgebra.IsSimple K (Witt K n)`). -/
theorem isSimple_witt (hn : 0 < n) :
    LieAlgebra.IsSimple K (Witt K n) where
  eq_bot_or_eq_top I := by
    by_cases hI : I = ⊥
    · exact Or.inl hI
    · exact Or.inr (ideal_eq_top_of_ne_bot hI)
  non_abelian := witt_not_isLieAbelian hn

end Simplicity

end Papers.arxiv_2602_19601
