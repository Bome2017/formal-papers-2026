module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Cid, "Semisimple derivations, rational
   slice and kernels over affine domains", arXiv:2603.19587 (v1),
   https://arxiv.org/abs/2603.19587. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.CharP.Derivation
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.FiniteType
public import Papers.arxiv_2603_19587.SemisimpleDerivations

import Mathlib.Algebra.Polynomial.Degree.TrailingDegree

/-!
# Examples and Counterexamples for Semisimple Derivations

This module formalizes the concrete examples and boundary witnesses from Luis Cid's preprint
*Semisimple derivations, rational slices, and kernels over affine domains* (`arXiv:2603.19587v1`),
together with a formal counterexample to Remark 4.1. All results
are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `remark_2_9_witness`, `X_zero_notMem_range_algebraMap`,
  `X_zero_mul_X_one_notMem_range_algebraMap`, `isSemisimpleDerivation_C_smul_example210Deriv`,
  `remark_2_9_smul_algClosed_witness`: $D \ne 0$ necessity and `isSemisimpleDerivation_smul_iff`
  witnesses.
- `example210Deriv`, `example210RescaledDeriv`, `isSemisimpleDerivation_example210Deriv`,
  `isIntSemisimpleDerivation_example210Deriv`,
  `not_isLocallyFiniteDerivation_example210RescaledDeriv`,
  `not_isSemisimpleDerivation_example210RescaledDeriv`: $x \partial_x - y \partial_y$ and
  non-semisimplicity of $(xy)D$.
- `twiceEulerDeriv`, `twiceEulerDeriv_ne_zero`, `isIntSemisimpleDerivation_twiceEulerDeriv`,
  `no_nonzero_rational_slice_twiceEulerDeriv`, `remark_4_1_counterexample`,
  `not_forall_isIntSemisimpleDerivation_exists_nonzero_rational_slice`:
  $2 x \frac{d}{dx} \in \mathrm{SSD}^*(\overline{\mathbb{Q}}[x]) \setminus \{0\}$ with no
  nonzero rational slice $s \in \overline{\mathbb{Q}}(x)$ satisfying $D(s) = s$.

## Source correspondence

- Remark 2.9 (lines 302–305): `remark_2_9_witness`, `X_zero_notMem_range_algebraMap`,
  `X_zero_mul_X_one_notMem_range_algebraMap`, `isSemisimpleDerivation_C_smul_example210Deriv`,
  `remark_2_9_smul_algClosed_witness`.
- Example 2.10 (lines 307–315): `example210Deriv*`, `isSemisimpleDerivation_example210Deriv`,
  `isIntSemisimpleDerivation_example210Deriv`, `example210Deriv_ne_zero`,
  `xy_mem_kerSubalgebra_example210Deriv`, `example210RescaledDeriv*`,
  `iterate_example210RescaledDeriv_X_*`, `totalDegree_iterate_example210RescaledDeriv_X_*`,
  `not_isLocallyFiniteDerivation_example210RescaledDeriv`,
  `not_isSemisimpleDerivation_example210RescaledDeriv`.
- Remark 4.1 (`\label{rem:CiLi-rational}`, lines 534–546): `twiceEulerDeriv*`,
  `isIntSemisimpleDerivation_twiceEulerDeriv`, `no_nonzero_rational_slice_twiceEulerDeriv`,
  `remark_4_1_counterexample`,
  `not_forall_isIntSemisimpleDerivation_exists_nonzero_rational_slice`.

## Formalization notes

- Remark 4.1 (`\label{rem:CiLi-rational}`, `arXiv:2603.19587v1`, lines 534–546) claims every
  $D \in \mathrm{SSD}^*(B)$ admits $s \in \mathrm{Frac}(B)$ with $D(s) = s$ (used as a nonzero
  rational slice in Section 4). Without faithfulness of the $\mathbb{G}_m$-action, even nonzero
  $D \in \mathrm{SSD}^*(B)$ need not admit $s \ne 0$ with $D(s) = s$: `twiceEulerDeriv` on
  $\overline{\mathbb{Q}}[x]$ is a counterexample (`remark_4_1_counterexample`).
-/

public section

namespace Papers.arxiv_2603_19587

section Example210

/-- The planar derivation $x \frac{\partial}{\partial x} - y \frac{\partial}{\partial y}$ on
the two-variable polynomial ring $k[x, y]$. -/
noncomputable def example210Deriv (k : Type*) [Field k] :
    Derivation k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k) :=
  (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) • MvPolynomial.pderiv 0 -
    (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) • MvPolynomial.pderiv 1

/-- Explicit definitional unfolding of `example210Deriv`. -/
theorem example210Deriv_def (k : Type*) [Field k] :
    example210Deriv k =
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) • MvPolynomial.pderiv 0 -
        (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) • MvPolynomial.pderiv 1 := by
  rfl

/-- Pointwise evaluation of `example210Deriv`. -/
@[simp]
theorem example210Deriv_apply {k : Type*} [Field k] (f : MvPolynomial (Fin 2) k) :
    example210Deriv k f =
      MvPolynomial.X (0 : Fin 2) * MvPolynomial.pderiv 0 f -
        MvPolynomial.X (1 : Fin 2) * MvPolynomial.pderiv 1 f := by
  rw [example210Deriv_def]
  simp [smul_eq_mul]

/-- Evaluation of `example210Deriv` on the first coordinate $X_0$. -/
theorem example210Deriv_X_zero (k : Type*) [Field k] :
    example210Deriv k (MvPolynomial.X 0) = MvPolynomial.X 0 := by
  simp

/-- Evaluation of `example210Deriv` on the second coordinate $X_1$. -/
theorem example210Deriv_X_one (k : Type*) [Field k] :
    example210Deriv k (MvPolynomial.X 1) = -MvPolynomial.X 1 := by
  simp

/-- Every monomial $c x^{e_0} y^{e_1}$ is an eigenvector of `example210Deriv` with integer
eigenvalue $e_0 - e_1$. -/
theorem example210Deriv_monomial (k : Type*) [Field k] (e : Fin 2 →₀ ℕ) (c : k) :
    example210Deriv k (MvPolynomial.monomial e c) =
      (((e 0 : ℤ) - (e 1 : ℤ) : ℤ) : k) • MvPolynomial.monomial e c := by
  rw [example210Deriv_apply, MvPolynomial.X_mul_pderiv_monomial,
    MvPolynomial.X_mul_pderiv_monomial, ← Nat.cast_smul_eq_nsmul k, ← Nat.cast_smul_eq_nsmul k,
    ← sub_smul]
  push_cast
  rfl

/-- The derivation $x \frac{\partial}{\partial x} - y \frac{\partial}{\partial y}$ is
semisimple on $k[x, y]$. -/
theorem isSemisimpleDerivation_example210Deriv (k : Type*) [Field k] :
    IsSemisimpleDerivation (example210Deriv k) := by
  rw [isSemisimpleDerivation_iff, isSemisimpleEndo_def, eq_top_iff]
  rintro f -
  induction f using MvPolynomial.induction_on' with
  | monomial e c =>
    refine Submodule.mem_iSup_of_mem (((e 0 : ℤ) - (e 1 : ℤ) : ℤ) : k) ?_
    rw [Module.End.mem_eigenspace_iff]
    exact example210Deriv_monomial k e c
  | add f g hf hg => exact Submodule.add_mem _ hf hg

/-- The derivation $x \frac{\partial}{\partial x} - y \frac{\partial}{\partial y}$ belongs to
$\mathrm{SSD}^*(k[x, y])$: it is semisimple and every eigenvalue is an integer image in $k$. -/
theorem isIntSemisimpleDerivation_example210Deriv (k : Type*) [Field k] :
    IsIntSemisimpleDerivation (example210Deriv k) := by
  rw [isIntSemisimpleDerivation_iff]
  refine ⟨isSemisimpleDerivation_example210Deriv k, ?_⟩
  intro μ hμ
  obtain ⟨f, hfeig⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hμ
  obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr hfeig.2
  have hcoeff : (example210Deriv k f).coeff e = (μ • f).coeff e :=
    congrArg (·.coeff e) hfeig.apply_eq_smul
  have hderiv_sum :
      example210Deriv k f =
        ∑ e' ∈ f.support, (((e' 0 : ℤ) - (e' 1 : ℤ) : ℤ) : k) •
          MvPolynomial.monomial e' (f.coeff e') := by
    conv_lhs => rw [f.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun e' _ ↦ example210Deriv_monomial k e' (f.coeff e')
  rw [hderiv_sum, MvPolynomial.coeff_sum] at hcoeff
  have hsingle :
      (∑ e' ∈ f.support,
          ((((e' 0 : ℤ) - (e' 1 : ℤ) : ℤ) : k) • MvPolynomial.monomial e' (f.coeff e')).coeff e) =
        (((e 0 : ℤ) - (e 1 : ℤ) : ℤ) : k) * f.coeff e := by
    rw [Finset.sum_eq_single e]
    · simp [MvPolynomial.coeff_monomial, smul_eq_mul]
    · intro e' _ hne; simp [MvPolynomial.coeff_monomial, hne]
    · intro hnot; exact False.elim (hnot he)
  rw [hsingle, MvPolynomial.coeff_smul, smul_eq_mul] at hcoeff
  exact ⟨(e 0 : ℤ) - (e 1 : ℤ), mul_right_cancel₀ (MvPolynomial.mem_support_iff.mp he) hcoeff⟩

/-- The derivation $x \frac{\partial}{\partial x} - y \frac{\partial}{\partial y}$ is nonzero. -/
theorem example210Deriv_ne_zero (k : Type*) [Field k] : example210Deriv k ≠ 0 := by
  intro h
  have h0 := Derivation.congr_fun h (MvPolynomial.X 0)
  rw [example210Deriv_X_zero, zero_apply] at h0
  exact MvPolynomial.X_ne_zero 0 h0

/-- The monomial $xy$ lies in the kernel of $x \frac{\partial}{\partial x} - y
\frac{\partial}{\partial y}$. -/
theorem xy_mem_kerSubalgebra_example210Deriv (k : Type*) [Field k] :
    MvPolynomial.X 0 * MvPolynomial.X 1 ∈ (example210Deriv k).kerSubalgebra := by
  rw [Derivation.mem_kerSubalgebra_iff, Derivation.leibniz, example210Deriv_X_zero,
    example210Deriv_X_one, smul_eq_mul, smul_eq_mul]
  ring

/-- The rescaled derivation $\delta = (xy) \bigl(x \frac{\partial}{\partial x} -
y \frac{\partial}{\partial y}\bigr)$ on $k[x, y]$. -/
noncomputable def example210RescaledDeriv (k : Type*) [Field k] :
    Derivation k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k) :=
  (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) k) • example210Deriv k

/-- Explicit definitional unfolding of `example210RescaledDeriv`. -/
theorem example210RescaledDeriv_def (k : Type*) [Field k] :
    example210RescaledDeriv k =
      (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) k) • example210Deriv k := by
  rfl

/-- Pointwise evaluation of `example210RescaledDeriv`. -/
@[simp]
theorem example210RescaledDeriv_apply {k : Type*} [Field k] (f : MvPolynomial (Fin 2) k) :
    example210RescaledDeriv k f =
      (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2)) * example210Deriv k f := by
  rw [example210RescaledDeriv_def]
  simp [smul_eq_mul]

/-- Evaluation of $\delta = (xy)D$ on $x$: $\delta(x) = x^2 y$. -/
theorem example210RescaledDeriv_X_zero (k : Type*) [Field k] :
    example210RescaledDeriv k (MvPolynomial.X 0) =
      MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 := by
  rw [example210RescaledDeriv_apply, example210Deriv_X_zero]
  ring

/-- Evaluation of $\delta = (xy)D$ on $y$: $\delta(y) = -x y^2$. -/
theorem example210RescaledDeriv_X_one (k : Type*) [Field k] :
    example210RescaledDeriv k (MvPolynomial.X 1) =
      -(MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2) := by
  rw [example210RescaledDeriv_apply, example210Deriv_X_one]
  ring

private lemma X_zero_pow_mul_X_one_pow_eq_monomial (k : Type*) [CommSemiring k] (a b : ℕ) :
    (MvPolynomial.X (0 : Fin 2) ^ a * MvPolynomial.X (1 : Fin 2) ^ b : MvPolynomial (Fin 2) k) =
      MvPolynomial.monomial (Finsupp.single 0 a + Finsupp.single 1 b) 1 := by
  simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]

private lemma example210Deriv_X_pow_mul_X_pow (k : Type*) [Field k] (m n : ℕ) :
    example210Deriv k (MvPolynomial.X 0 ^ m * MvPolynomial.X 1 ^ n) =
      ((m : ℤ) - (n : ℤ) : k) • (MvPolynomial.X 0 ^ m * MvPolynomial.X 1 ^ n) := by
  rw [X_zero_pow_mul_X_one_pow_eq_monomial, example210Deriv_monomial]
  have h0 : (Finsupp.single (0 : Fin 2) m + Finsupp.single (1 : Fin 2) n) 0 = m := by simp
  have h1 : (Finsupp.single (0 : Fin 2) m + Finsupp.single (1 : Fin 2) n) 1 = n := by simp
  rw [h0, h1]
  push_cast
  rfl

/-- Closed-form formula for the $n$-th iterate of $\delta = (xy)D$ on $x$:
$\delta^n(x) = x^{n + 1} y^n$. -/
theorem iterate_example210RescaledDeriv_X_zero (k : Type*) [Field k] (n : ℕ) :
    ((example210RescaledDeriv k).toLinearMap ^ n) (MvPolynomial.X 0) =
      MvPolynomial.X 0 ^ (n + 1) * MvPolynomial.X 1 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    change example210RescaledDeriv k (((example210RescaledDeriv k).toLinearMap ^ n)
      (MvPolynomial.X 0)) = MvPolynomial.X 0 ^ (n + 2) * MvPolynomial.X 1 ^ (n + 1)
    rw [ih, example210RescaledDeriv_apply, example210Deriv_X_pow_mul_X_pow]
    have hdiff : (((n + 1 : ℕ) : ℤ) - (n : ℤ) : k) = 1 := by push_cast; ring
    push_cast at hdiff ⊢
    rw [hdiff, one_smul]
    ring

/-- Closed-form formula for the $n$-th iterate of $\delta = (xy)D$ on $y$:
$\delta^n(y) = (-1)^n x^n y^{n + 1}$. -/
theorem iterate_example210RescaledDeriv_X_one (k : Type*) [Field k] (n : ℕ) :
    ((example210RescaledDeriv k).toLinearMap ^ n) (MvPolynomial.X 1) =
      ((-1 : k) ^ n) • (MvPolynomial.X 0 ^ n * MvPolynomial.X 1 ^ (n + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    change example210RescaledDeriv k (((example210RescaledDeriv k).toLinearMap ^ n)
      (MvPolynomial.X 1)) = ((-1 : k) ^ (n + 1)) • (MvPolynomial.X 0 ^ (n + 1) *
        MvPolynomial.X 1 ^ (n + 2))
    rw [ih, Derivation.map_smul, example210RescaledDeriv_apply, example210Deriv_X_pow_mul_X_pow]
    have hdiff : ((n : ℤ) - ((n + 1 : ℕ) : ℤ) : k) = (-1 : k) := by push_cast; ring
    rw [hdiff, mul_smul_comm, smul_smul, ← pow_succ]
    congr 1
    simp only [pow_succ]
    ring

/-- The total degree of $\delta^n(x)$ is $2n + 1$, growing without bound as $n \to \infty$. -/
theorem totalDegree_iterate_example210RescaledDeriv_X_zero (k : Type*) [Field k] (n : ℕ) :
    MvPolynomial.totalDegree (((example210RescaledDeriv k).toLinearMap ^ n) (MvPolynomial.X 0)) =
      2 * n + 1 := by
  rw [iterate_example210RescaledDeriv_X_zero, X_zero_pow_mul_X_one_pow_eq_monomial,
    MvPolynomial.totalDegree_monomial _ (one_ne_zero (α := k)),
    Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl,
    Finsupp.sum_single_index rfl]
  omega

/-- The total degree of $\delta^n(y)$ is $2n + 1$, growing without bound as $n \to \infty$. -/
theorem totalDegree_iterate_example210RescaledDeriv_X_one (k : Type*) [Field k] (n : ℕ) :
    MvPolynomial.totalDegree (((example210RescaledDeriv k).toLinearMap ^ n) (MvPolynomial.X 1)) =
      2 * n + 1 := by
  rw [iterate_example210RescaledDeriv_X_one, X_zero_pow_mul_X_one_pow_eq_monomial,
    MvPolynomial.smul_monomial, smul_eq_mul, mul_one,
    MvPolynomial.totalDegree_monomial _ (pow_ne_zero n (neg_ne_zero.mpr one_ne_zero)),
    Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl,
    Finsupp.sum_single_index rfl]
  omega

/-- The rescaled derivation $\delta = (xy)D$ is not locally finite because the total degrees of
$\delta^n(x)$ are unbounded. -/
theorem not_isLocallyFiniteDerivation_example210RescaledDeriv (k : Type*) [Field k] :
    ¬ IsLocallyFiniteDerivation (example210RescaledDeriv k) := by
  intro hlf
  set S : Submodule k (MvPolynomial (Fin 2) k) :=
    Submodule.span k (Set.range fun n : ℕ ↦
      ((example210RescaledDeriv k).toLinearMap ^ n) (MvPolynomial.X 0))
  have hfd : FiniteDimensional k S :=
    isLocallyFiniteDerivation_iff_forall_finiteDimensional.mp hlf (MvPolynomial.X 0)
  obtain ⟨T, hT⟩ := (Submodule.fg_iff_finiteDimensional S).mpr hfd
  set N : ℕ := T.sup MvPolynomial.totalDegree
  let U : Submodule k (MvPolynomial (Fin 2) k) :=
    { carrier := { p | p.totalDegree ≤ N }
      zero_mem' := by simp
      add_mem' := fun ha hb ↦ (MvPolynomial.totalDegree_add _ _).trans (max_le ha hb)
      smul_mem' := fun c _ ha ↦ (MvPolynomial.totalDegree_smul_le c _).trans ha }
  have hS_le_U : S ≤ U := by
    rw [← hT]
    exact Submodule.span_le.mpr fun t ht ↦ Finset.le_sup (f := MvPolynomial.totalDegree) ht
  have hdeg_le :
      MvPolynomial.totalDegree
          (((example210RescaledDeriv k).toLinearMap ^ (N + 1)) (MvPolynomial.X 0)) ≤ N :=
    hS_le_U (Submodule.subset_span ⟨N + 1, rfl⟩)
  rw [totalDegree_iterate_example210RescaledDeriv_X_zero] at hdeg_le
  omega

/-- Multiplication by the nonconstant invariant $xy$ destroys semisimplicity:
$\delta = (xy)D$ is not semisimple. -/
theorem not_isSemisimpleDerivation_example210RescaledDeriv (k : Type*) [Field k] :
    ¬ IsSemisimpleDerivation (example210RescaledDeriv k) :=
  fun h ↦ not_isLocallyFiniteDerivation_example210RescaledDeriv k h.isLocallyFiniteDerivation

end Example210

section Remark29

/-- The indeterminate $X_0 \in k[x, y]$ is not in the image of $k \hookrightarrow k[x, y]$. -/
theorem X_zero_notMem_range_algebraMap (k : Type*) [CommSemiring k] [Nontrivial k] :
    (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) k) ∉
      Set.range (algebraMap k (MvPolynomial (Fin 2) k)) := by
  rintro ⟨c, hc⟩
  have hdeg := congrArg MvPolynomial.totalDegree hc
  rw [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X] at hdeg
  exact zero_ne_one hdeg

/-- The monomial $X_0 X_1 \in k[x, y]$ is not in the image of $k \hookrightarrow k[x, y]$. -/
theorem X_zero_mul_X_one_notMem_range_algebraMap (k : Type*) [CommSemiring k] [Nontrivial k] :
    (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ∉
      Set.range (algebraMap k (MvPolynomial (Fin 2) k)) := by
  rintro ⟨c, hc⟩
  have hdeg := congrArg MvPolynomial.totalDegree hc
  have hmul : (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) :
      MvPolynomial (Fin 2) k) =
      MvPolynomial.X (0 : Fin 2) ^ 1 * MvPolynomial.X (1 : Fin 2) ^ 1 := by ring
  rw [hmul, X_zero_pow_mul_X_one_pow_eq_monomial, MvPolynomial.algebraMap_eq,
    MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_monomial _ (one_ne_zero (α := k)),
    Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl,
    Finsupp.sum_single_index rfl] at hdeg
  omega

/-- Necessity of $D \ne 0$ for the scalar-multiple semisimplicity criterion: for $D = 0$ on
$k[x, y]$ and $a = x \notin k$, we have $a \in \ker(D)$ and
$a D = 0 \in \mathrm{SSD}(k[x, y])$. -/
theorem remark_2_9_witness (k : Type*) [Field k] :
    let D : Derivation k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k) := 0
    let a : MvPolynomial (Fin 2) k := MvPolynomial.X 0
    a ∈ D.kerSubalgebra ∧
      a ∉ Set.range (algebraMap k (MvPolynomial (Fin 2) k)) ∧
      IsSemisimpleDerivation (a • D) := by
  refine ⟨?_, X_zero_notMem_range_algebraMap k, isSemisimpleDerivation_smul_of_zero rfl _⟩
  rw [Derivation.mem_kerSubalgebra_iff, zero_apply]

/-- Positive instantiation of `isSemisimpleDerivation_smul_iff`: for any scalar $c \in k$ over an
algebraically closed field $k$, $(C(c)) \cdot (x \partial_x - y \partial_y)$ is semisimple. -/
theorem isSemisimpleDerivation_C_smul_example210Deriv (k : Type*) [Field k] [IsAlgClosed k]
    (c : k) :
    IsSemisimpleDerivation
      ((MvPolynomial.C c : MvPolynomial (Fin 2) k) • example210Deriv k) := by
  have hker : MvPolynomial.C c ∈ (example210Deriv k).kerSubalgebra := by
    rw [Derivation.mem_kerSubalgebra_iff, ← MvPolynomial.algebraMap_eq,
      Derivation.map_algebraMap]
  rw [isSemisimpleDerivation_smul_iff (example210Deriv_ne_zero k)
    (isSemisimpleDerivation_example210Deriv k) hker]
  exact ⟨c, rfl⟩

/-- Combined witness over $\overline{\mathbb{Q}}$ illustrating both the $D = 0$ boundary witness
and the positive/negative branches of `isSemisimpleDerivation_smul_iff`. -/
theorem remark_2_9_smul_algClosed_witness (c : AlgebraicClosure ℚ) :
    IsSemisimpleDerivation
        ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) (AlgebraicClosure ℚ)) •
          (0 : Derivation (AlgebraicClosure ℚ) (MvPolynomial (Fin 2) (AlgebraicClosure ℚ))
            (MvPolynomial (Fin 2) (AlgebraicClosure ℚ)))) ∧
      IsSemisimpleDerivation
        ((MvPolynomial.C c : MvPolynomial (Fin 2) (AlgebraicClosure ℚ)) •
          example210Deriv (AlgebraicClosure ℚ)) ∧
      ¬ IsSemisimpleDerivation
        ((MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) :
            MvPolynomial (Fin 2) (AlgebraicClosure ℚ)) •
          example210Deriv (AlgebraicClosure ℚ)) := by
  refine ⟨(remark_2_9_witness (AlgebraicClosure ℚ)).2.2,
    isSemisimpleDerivation_C_smul_example210Deriv (AlgebraicClosure ℚ) c, ?_⟩
  rw [isSemisimpleDerivation_smul_iff (example210Deriv_ne_zero (AlgebraicClosure ℚ))
    (isSemisimpleDerivation_example210Deriv (AlgebraicClosure ℚ))
    (xy_mem_kerSubalgebra_example210Deriv (AlgebraicClosure ℚ))]
  exact X_zero_mul_X_one_notMem_range_algebraMap (AlgebraicClosure ℚ)

end Remark29

section Remark41

/-- Twice the Euler derivation $2 x \frac{d}{dx}$ on the univariate polynomial ring $k[x]$. -/
noncomputable def twiceEulerDeriv (k : Type*) [Field k] :
    Derivation k (Polynomial k) (Polynomial k) :=
  (2 : ℕ) • Polynomial.eulerDerivation k

/-- Explicit definitional unfolding of `twiceEulerDeriv`. -/
theorem twiceEulerDeriv_def (k : Type*) [Field k] :
    twiceEulerDeriv k = (2 : ℕ) • Polynomial.eulerDerivation k := by
  rfl

/-- Pointwise evaluation of `twiceEulerDeriv`. -/
@[simp]
theorem twiceEulerDeriv_apply {k : Type*} [Field k] (f : Polynomial k) :
    twiceEulerDeriv k f = 2 * Polynomial.X * f.derivative := by
  rw [twiceEulerDeriv_def, smul_apply, Polynomial.eulerDerivation_apply,
    nsmul_eq_mul, Nat.cast_ofNat, mul_assoc]

/-- Evaluation of `twiceEulerDeriv` on the indeterminate $x$: $(2 x \frac{d}{dx})(x) = 2x$. -/
theorem twiceEulerDeriv_X (k : Type*) [Field k] :
    twiceEulerDeriv k Polynomial.X = 2 * Polynomial.X := by
  simp

/-- Every monomial $c x^n$ is an eigenvector of `twiceEulerDeriv` with even integer eigenvalue
$2n$. -/
theorem twiceEulerDeriv_monomial (k : Type*) [Field k] (n : ℕ) (c : k) :
    twiceEulerDeriv k (Polynomial.monomial n c) =
      ((2 * n : ℤ) : k) • Polynomial.monomial n c := by
  rw [twiceEulerDeriv_apply]
  cases n with
  | zero => simp [Polynomial.monomial_zero_left]
  | succ n =>
    rw [Polynomial.derivative_monomial, Nat.add_sub_cancel,
      ← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
      Algebra.smul_def, Polynomial.algebraMap_eq, Polynomial.C_mul, Polynomial.C_eq_natCast,
      Polynomial.C_eq_intCast]
    push_cast
    ring

/-- Over a field of characteristic zero, $2 x \frac{d}{dx}$ is nonzero. -/
theorem twiceEulerDeriv_ne_zero (k : Type*) [Field k] [CharZero k] : twiceEulerDeriv k ≠ 0 := by
  intro h
  have hX := Derivation.congr_fun h Polynomial.X
  rw [twiceEulerDeriv_X, zero_apply] at hX
  have h1 := congrArg (fun f : Polynomial k ↦ f.coeff 1) hX
  simp at h1

private lemma coeff_X_mul_derivative_eq {k : Type*} [Field k] (f : Polynomial k) (i : ℕ) :
    (Polynomial.X * f.derivative).coeff i = (i : k) * f.coeff i := by
  cases i with
  | zero => simp
  | succ m =>
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
    push_cast
    ring

/-- Over any field $k$, $2 x \frac{d}{dx}$ belongs to $\mathrm{SSD}^*(k[x])$: it is semisimple
and every eigenvalue is an integer image in $k$ (specifically an even integer). -/
theorem isIntSemisimpleDerivation_twiceEulerDeriv (k : Type*) [Field k] :
    IsIntSemisimpleDerivation (twiceEulerDeriv k) := by
  rw [isIntSemisimpleDerivation_iff]
  refine ⟨?_, ?_⟩
  · rw [isSemisimpleDerivation_iff, isSemisimpleEndo_def, eq_top_iff]
    rintro f -
    induction f using Polynomial.induction_on' with
    | add p q hp hq => exact Submodule.add_mem _ hp hq
    | monomial n c =>
      refine Submodule.mem_iSup_of_mem ((2 * n : ℤ) : k) ?_
      rw [Module.End.mem_eigenspace_iff]
      exact twiceEulerDeriv_monomial k n c
  · intro μ hμ
    obtain ⟨f, hfeig⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hμ
    obtain ⟨n, hn⟩ := Polynomial.support_nonempty.mpr hfeig.2
    have hfeq : twiceEulerDeriv k f = μ • f := hfeig.apply_eq_smul
    have hcoeff := congrArg (fun p : Polynomial k ↦ p.coeff n) hfeq
    have htwo : (2 : Polynomial k) = Polynomial.C 2 := rfl
    rw [twiceEulerDeriv_apply, mul_assoc, htwo, Polynomial.coeff_C_mul,
      coeff_X_mul_derivative_eq, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul] at hcoeff
    have hcn : f.coeff n ≠ 0 := Polynomial.mem_support_iff.mp hn
    have hmu : ((2 * (n : ℤ) : ℤ) : k) = μ := by
      apply mul_right_cancel₀ hcn
      push_cast
      simpa [mul_assoc] using hcoeff
    exact ⟨2 * (n : ℤ), hmu⟩

private lemma coeff_X_mul_derivative_mul_trailing {k : Type*} [Field k] (f g : Polynomial k) :
    (Polynomial.X * f.derivative * g).coeff (f.natTrailingDegree + g.natTrailingDegree) =
      (f.natTrailingDegree : k) * f.coeff f.natTrailingDegree * g.coeff g.natTrailingDegree := by
  rw [Polynomial.coeff_mul]
  trans (Polynomial.X * f.derivative).coeff f.natTrailingDegree * g.coeff g.natTrailingDegree
  · refine Finset.sum_eq_single (f.natTrailingDegree, g.natTrailingDegree) ?_ fun h ↦
      (h (Finset.mem_antidiagonal.mpr rfl)).elim
    rintro ⟨i, j⟩ hij hne
    rw [Finset.mem_antidiagonal] at hij
    by_cases hi : i < f.natTrailingDegree
    · rw [coeff_X_mul_derivative_eq, Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hi,
        mul_zero, zero_mul]
    · by_cases hj : j < g.natTrailingDegree
      · rw [Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hj, mul_zero]
      · exfalso; apply hne; ext <;> omega
  · rw [coeff_X_mul_derivative_eq]

/-- Over any field $k$ of characteristic zero, the localization of $2 x \frac{d}{dx}$ to $k(x)$
admits no nonzero element $s$ satisfying $D(s) = s$. -/
theorem no_nonzero_rational_slice_twiceEulerDeriv (k : Type*) [Field k] [CharZero k]
    (s : RatFunc k)
    (hs : (twiceEulerDeriv k).localization (nonZeroDivisors (Polynomial k)) (RatFunc k) s = s) :
    s = 0 := by
  by_contra hs0
  set D := twiceEulerDeriv k
  set DK := D.localization (nonZeroDivisors (Polynomial k)) (RatFunc k)
  set p : Polynomial k := s.num
  set q : Polynomial k := s.denom
  have hp0 : p ≠ 0 := RatFunc.num_ne_zero hs0
  have hq0 : q ≠ 0 := RatFunc.denom_ne_zero s
  have hq_alg : algebraMap (Polynomial k) (RatFunc k) q ≠ 0 := RatFunc.algebraMap_ne_zero hq0
  have hsq : s * algebraMap (Polynomial k) (RatFunc k) q =
      algebraMap (Polynomial k) (RatFunc k) p := by
    rw [← RatFunc.num_div_denom s, div_mul_cancel₀ _ hq_alg]
  have hDK_eq := congrArg DK hsq
  rw [DK.leibniz, hs, Derivation.localization_algebraMap, Derivation.localization_algebraMap,
    smul_eq_mul, smul_eq_mul] at hDK_eq
  have hmul_q := congrArg (· * algebraMap (Polynomial k) (RatFunc k) q) hDK_eq
  have hpoly_alg :
      algebraMap (Polynomial k) (RatFunc k) (p * D q + q * p) =
        algebraMap (Polynomial k) (RatFunc k) (D p * q) := by
    rw [map_add, map_mul, map_mul, map_mul, ← hsq]
    linear_combination hmul_q
  have hpoly : p * D q + q * p = D p * q := RatFunc.algebraMap_injective k hpoly_alg
  have hdiff : 2 * (Polynomial.X * p.derivative * q - Polynomial.X * q.derivative * p) =
      p * q := by
    have h1 : D p = 2 * Polynomial.X * p.derivative := twiceEulerDeriv_apply p
    have h2 : D q = 2 * Polynomial.X * q.derivative := twiceEulerDeriv_apply q
    rw [h1, h2] at hpoly
    linear_combination -hpoly
  set a : ℕ := p.natTrailingDegree
  set b : ℕ := q.natTrailingDegree
  have hcoeff := congrArg (fun f : Polynomial k ↦ f.coeff (a + b)) hdiff
  have htwo : (2 : Polynomial k) = Polynomial.C 2 := rfl
  rw [htwo, Polynomial.coeff_C_mul, Polynomial.coeff_sub,
    coeff_X_mul_derivative_mul_trailing p q,
    add_comm a b, coeff_X_mul_derivative_mul_trailing q p,
    ← add_comm a b, Polynomial.coeff_mul_natTrailingDegree_add_natTrailingDegree,
    Polynomial.trailingCoeff, Polynomial.trailingCoeff] at hcoeff
  have hfactor :
      ((2 * ((a : ℤ) - (b : ℤ)) : ℤ) : k) * (p.coeff a * q.coeff b) =
        ((1 : ℤ) : k) * (p.coeff a * q.coeff b) := by
    push_cast
    linear_combination hcoeff
  have hpa : p.coeff a ≠ 0 := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hp0
  have hqb : q.coeff b ≠ 0 := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hq0
  have hint : 2 * ((a : ℤ) - (b : ℤ)) = 1 :=
    Int.cast_injective (mul_right_cancel₀ (mul_ne_zero hpa hqb) hfactor)
  omega

/-- Concrete counterexample over $\overline{\mathbb{Q}}$: $B = \overline{\mathbb{Q}}[x]$ is a
finitely generated domain over an algebraically closed field of characteristic zero with fraction
field $K = \overline{\mathbb{Q}}(x)$, and $D = 2 x \frac{d}{dx} \in \mathrm{SSD}^*(B) \setminus
\{0\}$, yet $D(s) = s$ has no nonzero solution in $K$. -/
theorem remark_4_1_counterexample :
    IsAlgClosed (AlgebraicClosure ℚ) ∧
      CharZero (AlgebraicClosure ℚ) ∧
      Algebra.FiniteType (AlgebraicClosure ℚ) (Polynomial (AlgebraicClosure ℚ)) ∧
      IsDomain (Polynomial (AlgebraicClosure ℚ)) ∧
      IsFractionRing (Polynomial (AlgebraicClosure ℚ)) (RatFunc (AlgebraicClosure ℚ)) ∧
      twiceEulerDeriv (AlgebraicClosure ℚ) ≠ 0 ∧
      IsIntSemisimpleDerivation (twiceEulerDeriv (AlgebraicClosure ℚ)) ∧
      ∀ s : RatFunc (AlgebraicClosure ℚ),
        (twiceEulerDeriv (AlgebraicClosure ℚ)).localization
          (nonZeroDivisors (Polynomial (AlgebraicClosure ℚ)))
          (RatFunc (AlgebraicClosure ℚ)) s = s → s = 0 :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    twiceEulerDeriv_ne_zero (AlgebraicClosure ℚ),
    isIntSemisimpleDerivation_twiceEulerDeriv (AlgebraicClosure ℚ),
    no_nonzero_rational_slice_twiceEulerDeriv (AlgebraicClosure ℚ)⟩

/-- Refutation of the universal rational-slice existence claim: not every nonzero derivation in
$\mathrm{SSD}^*(B)$ over an algebraically closed field of characteristic zero admits a nonzero
rational slice $s \in \mathrm{Frac}(B)$ with $D(s) = s$. -/
theorem not_forall_isIntSemisimpleDerivation_exists_nonzero_rational_slice :
    ¬ ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
        (B : Type) [CommRing B] [Algebra k B] [Algebra.FiniteType k B] [IsDomain B]
        (K : Type) [Field K] [Algebra k K] [Algebra B K] [IsScalarTower k B K]
        [IsFractionRing B K] (D : Derivation k B B),
        D ≠ 0 → IsIntSemisimpleDerivation D →
          ∃ s : K, s ≠ 0 ∧ D.localization (nonZeroDivisors B) K s = s := by
  intro hall
  obtain ⟨s, hs0, hs⟩ := hall (AlgebraicClosure ℚ) (Polynomial (AlgebraicClosure ℚ))
    (RatFunc (AlgebraicClosure ℚ)) (twiceEulerDeriv (AlgebraicClosure ℚ))
    (twiceEulerDeriv_ne_zero (AlgebraicClosure ℚ))
    (isIntSemisimpleDerivation_twiceEulerDeriv (AlgebraicClosure ℚ))
  exact hs0 (no_nonzero_rational_slice_twiceEulerDeriv (AlgebraicClosure ℚ) s hs)

end Remark41

end Papers.arxiv_2603_19587
