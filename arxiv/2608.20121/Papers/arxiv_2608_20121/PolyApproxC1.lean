module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renato Loureiro, Torbjørn Cunis,
   "Worst-Case Probability Bounds for Finite-Horizon Safety under Moment Uncertainty",
   arXiv:2608.20121, https://arxiv.org/abs/2608.20121. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.ShallowNetwork.PolynomialSynthesis
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Fin.Tuple.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Polynomial C1 Approximation and Differential Operators

Space-time polynomial evaluation, algebraic lift and time-slice homomorphisms, polynomial partial
derivatives and Lie derivatives, and compact $C^1$ polynomial approximation on
`ℝ × EuclideanSpace ℝ (Fin n)`.

Polynomials in `MvPolynomial (Fin (n + 1)) ℝ` represent scalar test functions `v(t, x)` with
spatial variables indexed by `Fin.castSucc i` (`i : Fin n`) and the time variable indexed by
`Fin.last n`. Compact $C^1$ density of space-time polynomials is obtained by transporting
`ShallowNetwork.exists_mvPolynomial_iteratedFDeriv_sub_lt_of_contDiffOn` across the continuous
linear equivalence `toJointCLE n`.

## Main declarations

* `evalSpace`, `contDiff_evalSpace`, `continuous_evalSpace`: spatial polynomial evaluation on
  `EuclideanSpace ℝ (Fin n)` and smoothness.
* `toJointCLE`, `evalXT`, `evalXT_eq_eval_toJointCLE`, `contDiff_evalXT`, `continuous_evalXT`:
  continuous linear identification between `ℝ × EuclideanSpace ℝ (Fin n)` and
  `EuclideanSpace ℝ (Fin (n + 1))`, and space-time polynomial evaluation.
* `liftSpacePoly`, `timePoly`, `liftTimePoly`, `evalTimeZeroPoly`, `evalTimeConstPoly`,
  `totalDegree_evalTimeZeroPoly_le`: algebra homomorphisms lifting spatial/temporal polynomials and
  evaluating time at `0` or a constant `τ` without increasing total degree.
* `polyPartialTime`, `polyPartialSpace`, `polyLieDeriv`, `fderiv_evalXT_apply`,
  `evalXT_polyLieDeriv`: polynomial partial derivatives and polynomial Lie derivative matching the
  Fréchet derivative along polynomial vector fields.
* `exists_poly_approx_c1`, `exists_poly_approx_c1_global`, `exists_poly_approx_c1_lieDeriv`:
  compact $C^1$ polynomial approximation and uniform Lie-derivative error bounds.

## Source correspondence

* `sn-article.tex` (`arXiv:2608.20121`), Sect. 2 (space-time test
  functions and Lie operator $\mathcal{L}_f$) and Sect. 3.2 (time-zero substitution and polynomial
  constraints).

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open scoped ContDiff

namespace Papers.arxiv_2608_20121

/-! ### Spatial polynomial evaluation -/

section EvalSpace

variable {n : ℕ}

/-- Evaluate a spatial multivariate polynomial `p : MvPolynomial (Fin n) ℝ` at
`x : EuclideanSpace ℝ (Fin n)`. -/
def evalSpace (p : MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  MvPolynomial.eval x.ofLp p

/-- Definitional equation for `evalSpace`. -/
theorem evalSpace_def (p : MvPolynomial (Fin n) ℝ) :
    evalSpace p = fun x ↦ MvPolynomial.eval x.ofLp p := by rfl

/-- Pointwise evaluation formula for `evalSpace` (kept outside `@[simp]` so algebraic rewrite rules
such as `evalSpace_C` and `evalSpace_evalTimeZeroPoly` remain in simp-normal form). -/
@[grind =]
theorem evalSpace_apply (p : MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    evalSpace p x = MvPolynomial.eval x.ofLp p := by rfl

/-- Spatial evaluation of zero vanishes. -/
@[simp, grind =]
theorem evalSpace_zero (x : EuclideanSpace ℝ (Fin n)) :
    evalSpace (0 : MvPolynomial (Fin n) ℝ) x = 0 := by
  simp [evalSpace_apply]

/-- Spatial evaluation of one equals one. -/
@[simp, grind =]
theorem evalSpace_one (x : EuclideanSpace ℝ (Fin n)) :
    evalSpace (1 : MvPolynomial (Fin n) ℝ) x = 1 := by
  simp [evalSpace_apply]

/-- Spatial evaluation of a constant polynomial. -/
@[simp, grind =]
theorem evalSpace_C (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    evalSpace (MvPolynomial.C c) x = c := by
  simp [evalSpace_apply]

/-- Spatial evaluation of a coordinate indeterminate. -/
@[simp, grind =]
theorem evalSpace_X (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    evalSpace (MvPolynomial.X i) x = x.ofLp i := by
  simp [evalSpace_apply]

/-- Spatial evaluation distributes over addition. -/
@[simp, grind =]
theorem evalSpace_add (p q : MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    evalSpace (p + q) x = evalSpace p x + evalSpace q x := by
  simp [evalSpace_apply]

/-- Spatial evaluation preserves negation. -/
@[simp, grind =]
theorem evalSpace_neg (p : MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    evalSpace (-p) x = -evalSpace p x := by
  simp [evalSpace_apply]

/-- Spatial evaluation distributes over subtraction. -/
@[simp, grind =]
theorem evalSpace_sub (p q : MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    evalSpace (p - q) x = evalSpace p x - evalSpace q x := by
  simp [evalSpace_apply]

/-- Spatial evaluation distributes over multiplication. -/
@[simp, grind =]
theorem evalSpace_mul (p q : MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    evalSpace (p * q) x = evalSpace p x * evalSpace q x := by
  simp [evalSpace_apply]

/-- Spatial evaluation preserves scalar multiplication. -/
@[simp, grind =]
theorem evalSpace_smul (c : ℝ) (p : MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    evalSpace (c • p) x = c * evalSpace p x := by
  simp [evalSpace_apply]

/-- Spatial evaluation preserves powers. -/
@[simp, grind =]
theorem evalSpace_pow (p : MvPolynomial (Fin n) ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    evalSpace (p ^ k) x = evalSpace p x ^ k := by
  simp [evalSpace_apply]

/-- Spatial evaluation of a monomial. -/
@[simp, grind =]
theorem evalSpace_monomial (s : Fin n →₀ ℕ) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    evalSpace (MvPolynomial.monomial s c) x = c * s.prod fun i e ↦ x.ofLp i ^ e := by
  rw [evalSpace_apply, MvPolynomial.eval_monomial]

/-- Spatial evaluation distributes over finite sums. -/
@[simp, grind =]
theorem evalSpace_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    evalSpace (∑ i ∈ s, f i) x = ∑ i ∈ s, evalSpace (f i) x := by
  simp [evalSpace_apply, map_sum]

/-- Every spatial polynomial defines a `C^∞` function on `EuclideanSpace ℝ (Fin n)`. -/
theorem contDiff_evalSpace (p : MvPolynomial (Fin n) ℝ) :
    ContDiff ℝ ∞ (evalSpace p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have heq : evalSpace (MvPolynomial.C a) = fun _ : EuclideanSpace ℝ (Fin n) ↦ a :=
      funext fun x ↦ evalSpace_C a x
    rw [heq]
    exact contDiff_const
  | add p q hp hq =>
    have heq : evalSpace (p + q) = fun x ↦ evalSpace p x + evalSpace q x :=
      funext fun x ↦ evalSpace_add p q x
    rw [heq]
    exact hp.add hq
  | mul_X p i hp =>
    have heq : evalSpace (p * MvPolynomial.X i) = fun x ↦ evalSpace p x * x.ofLp i :=
      funext fun x ↦ by rw [evalSpace_mul, evalSpace_X]
    rw [heq]
    exact hp.mul (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

/-- Every spatial polynomial defines a continuous function on `EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_evalSpace (p : MvPolynomial (Fin n) ℝ) :
    Continuous (evalSpace p) :=
  (contDiff_evalSpace p).continuous

end EvalSpace

/-! ### Space-time identification and evaluation -/

section EvalXT

/-- Continuous linear equivalence identifying `ℝ × EuclideanSpace ℝ (Fin n)` with
`EuclideanSpace ℝ (Fin (n + 1))` by placing the spatial coordinates at `Fin.castSucc i` and
the time coordinate at `Fin.last n`. -/
def toJointCLE (n : ℕ) :
    (ℝ × EuclideanSpace ℝ (Fin n)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) where
  toFun z := WithLp.toLp 2 (Fin.snoc z.2.ofLp z.1)
  invFun y := (y.ofLp (Fin.last n), WithLp.toLp 2 (Fin.init y.ofLp))
  map_add' z₁ z₂ := by
    ext i
    refine Fin.lastCases ?_ ?_ i <;> simp
  map_smul' c z := by
    ext i
    refine Fin.lastCases ?_ ?_ i <;> simp
  left_inv z := by
    ext
    · simp
    · simp [Fin.init_snoc]
  right_inv y := by
    ext i
    simp [Fin.snoc_init_self]
  continuous_toFun := by
    let f : (ℝ × EuclideanSpace ℝ (Fin n)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
      { toFun := fun z ↦ WithLp.toLp 2 (Fin.snoc z.2.ofLp z.1)
        map_add' := fun z₁ z₂ ↦ by ext i; refine Fin.lastCases ?_ ?_ i <;> simp
        map_smul' := fun c z ↦ by ext i; refine Fin.lastCases ?_ ?_ i <;> simp }
    exact f.continuous_of_finiteDimensional
  continuous_invFun := by
    let g : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin n)) :=
      { toFun := fun y ↦ (y.ofLp (Fin.last n), WithLp.toLp 2 (Fin.init y.ofLp))
        map_add' := fun y₁ y₂ ↦ by ext <;> simp [Fin.init]
        map_smul' := fun c y ↦ by ext <;> simp [Fin.init] }
    exact g.continuous_of_finiteDimensional

/-- Forward action of `toJointCLE n`. -/
@[simp, grind =]
theorem toJointCLE_apply (n : ℕ) (z : ℝ × EuclideanSpace ℝ (Fin n)) :
    toJointCLE n z = WithLp.toLp 2 (Fin.snoc z.2.ofLp z.1) := by rfl

/-- Inverse action of `toJointCLE n`. -/
@[simp, grind =]
theorem toJointCLE_symm_apply (n : ℕ) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    (toJointCLE n).symm y = (y.ofLp (Fin.last n), WithLp.toLp 2 (Fin.init y.ofLp)) := by rfl

variable {n : ℕ}

/-- Evaluate a space-time polynomial `p : MvPolynomial (Fin (n + 1)) ℝ` at
`z = (t, x) : ℝ × EuclideanSpace ℝ (Fin n)`, assigning spatial coordinates `Fin.castSucc i` to
`x.ofLp i` and the last coordinate `Fin.last n` to `t`. -/
def evalXT (p : MvPolynomial (Fin (n + 1)) ℝ) (z : ℝ × EuclideanSpace ℝ (Fin n)) : ℝ :=
  MvPolynomial.eval (Fin.snoc z.2.ofLp z.1) p

/-- Definitional equation for `evalXT`. -/
theorem evalXT_def (p : MvPolynomial (Fin (n + 1)) ℝ) :
    evalXT p = fun z ↦ MvPolynomial.eval (Fin.snoc z.2.ofLp z.1) p := by rfl

/-- Pointwise evaluation formula for `evalXT` (kept outside `@[simp]` so lift and slice rules
such as `evalXT_liftSpacePoly` remain in simp-normal form). -/
@[grind =]
theorem evalXT_apply (p : MvPolynomial (Fin (n + 1)) ℝ) (z : ℝ × EuclideanSpace ℝ (Fin n)) :
    evalXT p z = MvPolynomial.eval (Fin.snoc z.2.ofLp z.1) p := by rfl

/-- Space-time polynomial evaluation equals spatial evaluation composed with `toJointCLE n`. -/
theorem evalXT_eq_eval_toJointCLE (p : MvPolynomial (Fin (n + 1)) ℝ)
    (z : ℝ × EuclideanSpace ℝ (Fin n)) :
    evalXT p z = MvPolynomial.eval (toJointCLE n z).ofLp p := by rfl

/-- Space-time evaluation of zero vanishes. -/
@[simp, grind =]
theorem evalXT_zero (z : ℝ × EuclideanSpace ℝ (Fin n)) :
    evalXT (0 : MvPolynomial (Fin (n + 1)) ℝ) z = 0 := by
  simp [evalXT_apply]

/-- Space-time evaluation of one equals one. -/
@[simp, grind =]
theorem evalXT_one (z : ℝ × EuclideanSpace ℝ (Fin n)) :
    evalXT (1 : MvPolynomial (Fin (n + 1)) ℝ) z = 1 := by
  simp [evalXT_apply]

/-- Space-time evaluation of a constant polynomial. -/
@[simp, grind =]
theorem evalXT_C (c : ℝ) (z : ℝ × EuclideanSpace ℝ (Fin n)) :
    evalXT (MvPolynomial.C c) z = c := by
  simp [evalXT_apply]

/-- Space-time evaluation of a spatial indeterminate `X (Fin.castSucc i)`. -/
@[simp, grind =]
theorem evalXT_X_castSucc (i : Fin n) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    evalXT (MvPolynomial.X (Fin.castSucc i)) (t, x) = x.ofLp i := by
  simp [evalXT_apply]

/-- Space-time evaluation of the time indeterminate `X (Fin.last n)`. -/
@[simp, grind =]
theorem evalXT_X_last (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    evalXT (MvPolynomial.X (Fin.last n)) (t, x) = t := by
  simp [evalXT_apply]

/-- Space-time evaluation distributes over addition. -/
@[simp, grind =]
theorem evalXT_add (p q : MvPolynomial (Fin (n + 1)) ℝ) (z : ℝ × EuclideanSpace ℝ (Fin n)) :
    evalXT (p + q) z = evalXT p z + evalXT q z := by
  simp [evalXT_apply]

/-- Space-time evaluation preserves negation. -/
@[simp, grind =]
theorem evalXT_neg (p : MvPolynomial (Fin (n + 1)) ℝ) (z : ℝ × EuclideanSpace ℝ (Fin n)) :
    evalXT (-p) z = -evalXT p z := by
  simp [evalXT_apply]

/-- Space-time evaluation distributes over subtraction. -/
@[simp, grind =]
theorem evalXT_sub (p q : MvPolynomial (Fin (n + 1)) ℝ) (z : ℝ × EuclideanSpace ℝ (Fin n)) :
    evalXT (p - q) z = evalXT p z - evalXT q z := by
  simp [evalXT_apply]

/-- Space-time evaluation distributes over multiplication. -/
@[simp, grind =]
theorem evalXT_mul (p q : MvPolynomial (Fin (n + 1)) ℝ) (z : ℝ × EuclideanSpace ℝ (Fin n)) :
    evalXT (p * q) z = evalXT p z * evalXT q z := by
  simp [evalXT_apply]

/-- Space-time evaluation preserves scalar multiplication. -/
@[simp, grind =]
theorem evalXT_smul (c : ℝ) (p : MvPolynomial (Fin (n + 1)) ℝ)
    (z : ℝ × EuclideanSpace ℝ (Fin n)) :
    evalXT (c • p) z = c * evalXT p z := by
  simp [evalXT_apply]

/-- Space-time evaluation preserves powers. -/
@[simp, grind =]
theorem evalXT_pow (p : MvPolynomial (Fin (n + 1)) ℝ) (k : ℕ)
    (z : ℝ × EuclideanSpace ℝ (Fin n)) :
    evalXT (p ^ k) z = evalXT p z ^ k := by
  simp [evalXT_apply]

/-- Space-time evaluation distributes over finite sums. -/
@[simp, grind =]
theorem evalXT_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin (n + 1)) ℝ)
    (z : ℝ × EuclideanSpace ℝ (Fin n)) :
    evalXT (∑ i ∈ s, f i) z = ∑ i ∈ s, evalXT (f i) z := by
  simp [evalXT_apply, map_sum]

/-- Every space-time polynomial defines a `C^∞` function on `ℝ × EuclideanSpace ℝ (Fin n)`. -/
theorem contDiff_evalXT (p : MvPolynomial (Fin (n + 1)) ℝ) :
    ContDiff ℝ ∞ (evalXT p) := by
  have heq : evalXT p = (evalSpace p) ∘ (toJointCLE n) := rfl
  rw [heq]
  exact (contDiff_evalSpace p).comp (toJointCLE n).contDiff

/-- Every space-time polynomial defines a continuous function on `ℝ × EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_evalXT (p : MvPolynomial (Fin (n + 1)) ℝ) :
    Continuous (evalXT p) :=
  (contDiff_evalXT p).continuous

end EvalXT

/-! ### Lift and time-slice algebra homomorphisms -/

section PolyHoms

/-- Algebra homomorphism embedding spatial polynomials `MvPolynomial (Fin n) ℝ` into space-time
polynomials `MvPolynomial (Fin (n + 1)) ℝ` via `Fin.castSucc`. -/
def liftSpacePoly (n : ℕ) : MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin (n + 1)) ℝ :=
  MvPolynomial.rename Fin.castSucc

/-- Definitional equation for `liftSpacePoly`. -/
theorem liftSpacePoly_def (n : ℕ) :
    liftSpacePoly n = MvPolynomial.rename Fin.castSucc := by rfl

/-- Evaluating a lifted spatial polynomial at `(t, x)` recovers `evalSpace p x`. -/
@[simp, grind =]
theorem evalXT_liftSpacePoly (n : ℕ) (p : MvPolynomial (Fin n) ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    evalXT (liftSpacePoly n p) (t, x) = evalSpace p x := by
  have hfn : (Fin.snoc x.ofLp t ∘ Fin.castSucc) = x.ofLp := funext fun i ↦ by simp
  rw [evalXT_apply, liftSpacePoly_def, MvPolynomial.eval_rename, evalSpace_apply]
  exact congrArg (fun g ↦ MvPolynomial.eval g p) hfn

/-- Algebra homomorphism embedding univariate time polynomials `Polynomial ℝ` into space-time
polynomials `MvPolynomial (Fin (n + 1)) ℝ` via the time variable `MvPolynomial.X (Fin.last n)`. -/
def timePoly (n : ℕ) : Polynomial ℝ →ₐ[ℝ] MvPolynomial (Fin (n + 1)) ℝ :=
  Polynomial.aeval (MvPolynomial.X (Fin.last n))

/-- Definitional equation for `timePoly`. -/
theorem timePoly_def (n : ℕ) :
    timePoly n = Polynomial.aeval (MvPolynomial.X (Fin.last n)) := by rfl

/-- Evaluating an embedded univariate time polynomial at `(t, x)` equals `Polynomial.eval t q`. -/
@[simp, grind =]
theorem evalXT_timePoly (n : ℕ) (q : Polynomial ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    evalXT (timePoly n q) (t, x) = Polynomial.eval t q := by
  rw [evalXT_apply, timePoly_def, ← MvPolynomial.coe_aeval_eq_eval]
  change (MvPolynomial.aeval (Fin.snoc x.ofLp t))
    (Polynomial.aeval (MvPolynomial.X (Fin.last n)) q) = Polynomial.eval t q
  rw [← Polynomial.aeval_algHom_apply]
  simp

/-- Algebra homomorphism embedding one-variable polynomials `MvPolynomial (Fin 1) ℝ` into
space-time polynomials `MvPolynomial (Fin (n + 1)) ℝ` as polynomials in `Fin.last n`. -/
def liftTimePoly (n : ℕ) : MvPolynomial (Fin 1) ℝ →ₐ[ℝ] MvPolynomial (Fin (n + 1)) ℝ :=
  MvPolynomial.rename (fun _ ↦ Fin.last n)

/-- Definitional equation for `liftTimePoly`. -/
theorem liftTimePoly_def (n : ℕ) :
    liftTimePoly n = MvPolynomial.rename (fun _ ↦ Fin.last n) := by rfl

/-- Evaluating a lifted 1-variable time polynomial at `(t, x)` evaluates `q` at `fun _ ↦ t`. -/
@[simp, grind =]
theorem evalXT_liftTimePoly (n : ℕ) (q : MvPolynomial (Fin 1) ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    evalXT (liftTimePoly n q) (t, x) = MvPolynomial.eval (fun _ ↦ t) q := by
  have hfn : (Fin.snoc x.ofLp t ∘ fun _ : Fin 1 ↦ Fin.last n) = fun _ ↦ t :=
    funext fun _ ↦ by simp
  rw [evalXT_apply, liftTimePoly_def, MvPolynomial.eval_rename]
  exact congrArg (fun g ↦ MvPolynomial.eval g q) hfn

/-- Algebra homomorphism substituting a constant time `τ : ℝ` into a space-time polynomial,
producing a spatial polynomial in `MvPolynomial (Fin n) ℝ`. -/
def evalTimeConstPoly (n : ℕ) (τ : ℝ) :
    MvPolynomial (Fin (n + 1)) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ :=
  MvPolynomial.aeval (Fin.lastCases (MvPolynomial.C τ) MvPolynomial.X)

/-- Definitional equation for `evalTimeConstPoly`. -/
theorem evalTimeConstPoly_def (n : ℕ) (τ : ℝ) :
    evalTimeConstPoly n τ =
      MvPolynomial.aeval (Fin.lastCases (MvPolynomial.C τ) MvPolynomial.X) := by rfl

/-- Spatial evaluation of `evalTimeConstPoly n τ p` at `x` equals `evalXT p (τ, x)`. -/
@[simp, grind =]
theorem evalSpace_evalTimeConstPoly (n : ℕ) (τ : ℝ) (p : MvPolynomial (Fin (n + 1)) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    evalSpace (evalTimeConstPoly n τ p) x = evalXT p (τ, x) := by
  rw [evalSpace_apply, evalXT_apply, ← MvPolynomial.coe_aeval_eq_eval,
    ← MvPolynomial.coe_aeval_eq_eval, evalTimeConstPoly_def]
  change ((MvPolynomial.aeval x.ofLp).comp
    (MvPolynomial.aeval (Fin.lastCases (MvPolynomial.C τ) MvPolynomial.X))) p =
    (MvPolynomial.aeval (Fin.snoc x.ofLp τ)) p
  exact DFunLike.congr_fun
    (MvPolynomial.algHom_ext fun k ↦ Fin.lastCases (by simp) (fun i ↦ by simp) k) p

/-- Substituting constant time `τ` does not increase total polynomial degree. -/
theorem totalDegree_evalTimeConstPoly_le (n : ℕ) (τ : ℝ) (p : MvPolynomial (Fin (n + 1)) ℝ) :
    (evalTimeConstPoly n τ p).totalDegree ≤ p.totalDegree := by
  let g : Fin (n + 1) → MvPolynomial (Fin n) ℝ :=
    Fin.lastCases (MvPolynomial.C τ) MvPolynomial.X
  change (MvPolynomial.aeval g p).totalDegree ≤ p.totalDegree
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine MvPolynomial.totalDegree_finsetSum_le fun d hd ↦ ?_
  have h1 : (MvPolynomial.C (p.coeff d) * ∏ i : Fin (n + 1), g i ^ d i).totalDegree ≤
      (MvPolynomial.C (p.coeff d)).totalDegree +
        (∏ i : Fin (n + 1), g i ^ d i).totalDegree :=
    MvPolynomial.totalDegree_mul _ _
  rw [MvPolynomial.totalDegree_C, zero_add] at h1
  refine h1.trans ((MvPolynomial.totalDegree_finsetProd _ _).trans ?_)
  have hdeg (k : Fin (n + 1)) : (g k).totalDegree ≤ 1 := by
    refine Fin.lastCases (motive := fun k ↦ (g k).totalDegree ≤ 1) ?_ ?_ k
    · simp [g]
    · intro j
      simp [g, MvPolynomial.totalDegree_X]
  have hterm (i : Fin (n + 1)) : (g i ^ d i).totalDegree ≤ d i :=
    (MvPolynomial.totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (d i) (hdeg i))
  refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans ?_
  simpa [Finsupp.sum_fintype] using MvPolynomial.le_totalDegree hd

/-- Algebra homomorphism substituting time `t = 0` into a space-time polynomial, producing a
spatial polynomial in `MvPolynomial (Fin n) ℝ`. -/
def evalTimeZeroPoly (n : ℕ) : MvPolynomial (Fin (n + 1)) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ :=
  MvPolynomial.aeval (Fin.lastCases (0 : MvPolynomial (Fin n) ℝ) MvPolynomial.X)

/-- Definitional equation for `evalTimeZeroPoly`. -/
theorem evalTimeZeroPoly_def (n : ℕ) :
    evalTimeZeroPoly n =
      MvPolynomial.aeval (Fin.lastCases (0 : MvPolynomial (Fin n) ℝ) MvPolynomial.X) := by rfl

/-- `evalTimeZeroPoly n` coincides with `evalTimeConstPoly n 0`. -/
theorem evalTimeZeroPoly_eq_evalTimeConstPoly (n : ℕ) :
    evalTimeZeroPoly n = evalTimeConstPoly n 0 := by
  simp [evalTimeZeroPoly_def, evalTimeConstPoly_def]

/-- Spatial evaluation of `evalTimeZeroPoly n p` at `x` equals `evalXT p (0, x)`. -/
@[simp, grind =]
theorem evalSpace_evalTimeZeroPoly (n : ℕ) (p : MvPolynomial (Fin (n + 1)) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    evalSpace (evalTimeZeroPoly n p) x = evalXT p (0, x) := by
  rw [evalTimeZeroPoly_eq_evalTimeConstPoly, evalSpace_evalTimeConstPoly]

/-- Substituting time `t = 0` does not increase total polynomial degree. -/
theorem totalDegree_evalTimeZeroPoly_le (n : ℕ) (p : MvPolynomial (Fin (n + 1)) ℝ) :
    (evalTimeZeroPoly n p).totalDegree ≤ p.totalDegree := by
  rw [evalTimeZeroPoly_eq_evalTimeConstPoly]
  exact totalDegree_evalTimeConstPoly_le n 0 p

end PolyHoms

/-! ### Polynomial differential operators and Lie derivative -/

section PolyDeriv

variable {n : ℕ}

/-- Partial derivative of a space-time polynomial with respect to the time variable `Fin.last n`. -/
def polyPartialTime (p : MvPolynomial (Fin (n + 1)) ℝ) : MvPolynomial (Fin (n + 1)) ℝ :=
  MvPolynomial.pderiv (Fin.last n) p

/-- Definitional equation for `polyPartialTime`. -/
theorem polyPartialTime_def (p : MvPolynomial (Fin (n + 1)) ℝ) :
    polyPartialTime p = MvPolynomial.pderiv (Fin.last n) p := by rfl

/-- Partial derivative of a space-time polynomial with respect to spatial coordinate
`Fin.castSucc i`. -/
def polyPartialSpace (i : Fin n) (p : MvPolynomial (Fin (n + 1)) ℝ) :
    MvPolynomial (Fin (n + 1)) ℝ :=
  MvPolynomial.pderiv (Fin.castSucc i) p

/-- Definitional equation for `polyPartialSpace`. -/
theorem polyPartialSpace_def (i : Fin n) (p : MvPolynomial (Fin (n + 1)) ℝ) :
    polyPartialSpace i p = MvPolynomial.pderiv (Fin.castSucc i) p := by rfl

/-- Polynomial Lie derivative `∂_t p + ∑ i, (∂_{x_i} p) * f_i` along a polynomial vector field
`fPoly : Fin n → MvPolynomial (Fin (n + 1)) ℝ`. -/
def polyLieDeriv (fPoly : Fin n → MvPolynomial (Fin (n + 1)) ℝ)
    (p : MvPolynomial (Fin (n + 1)) ℝ) : MvPolynomial (Fin (n + 1)) ℝ :=
  polyPartialTime p + ∑ i : Fin n, polyPartialSpace i p * fPoly i

/-- Definitional equation for `polyLieDeriv`. -/
theorem polyLieDeriv_def (fPoly : Fin n → MvPolynomial (Fin (n + 1)) ℝ)
    (p : MvPolynomial (Fin (n + 1)) ℝ) :
    polyLieDeriv fPoly p = polyPartialTime p + ∑ i : Fin n, polyPartialSpace i p * fPoly i := by rfl

/-- The Fréchet derivative of `evalXT p` at `(t, x)` in direction `(dt, dx)` equals the directional
combination of the polynomial time and spatial partial derivatives. -/
theorem fderiv_evalXT_apply (p : MvPolynomial (Fin (n + 1)) ℝ) (t dt : ℝ)
    (x dx : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (evalXT p) (t, x) (dt, dx) =
      evalXT (polyPartialTime p) (t, x) * dt +
        ∑ i : Fin n, evalXT (polyPartialSpace i p) (t, x) * dx.ofLp i := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have heq : evalXT (MvPolynomial.C (σ := Fin (n + 1)) a) = fun _ ↦ a :=
      funext fun z ↦ evalXT_C a z
    simp [heq, polyPartialTime_def, polyPartialSpace_def]
  | add p q hp hq =>
    have heq : evalXT (p + q) = evalXT p + evalXT q := funext fun z ↦ evalXT_add p q z
    have hdp : DifferentiableAt ℝ (evalXT p) (t, x) :=
      ((contDiff_evalXT p).differentiable (by simp)) (t, x)
    have hdq : DifferentiableAt ℝ (evalXT q) (t, x) :=
      ((contDiff_evalXT q).differentiable (by simp)) (t, x)
    rw [heq, fderiv_add hdp hdq, add_apply, hp, hq]
    simp only [polyPartialTime_def, polyPartialSpace_def, map_add, evalXT_add, add_mul,
      Finset.sum_add_distrib]
    ring
  | mul_X p k hp =>
    have heq : evalXT (p * MvPolynomial.X k) = evalXT p * evalXT (MvPolynomial.X k) :=
      funext fun z ↦ evalXT_mul p (MvPolynomial.X k) z
    have hdp : DifferentiableAt ℝ (evalXT p) (t, x) :=
      ((contDiff_evalXT p).differentiable (by simp)) (t, x)
    have hdxk : DifferentiableAt ℝ (evalXT (MvPolynomial.X k)) (t, x) :=
      ((contDiff_evalXT (MvPolynomial.X k)).differentiable (by simp)) (t, x)
    rw [heq, fderiv_mul hdp hdxk, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hp]
    refine Fin.lastCases ?_ ?_ k
    · have hXlast : evalXT (MvPolynomial.X (Fin.last n)) =
          (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin n)) :
            ℝ × EuclideanSpace ℝ (Fin n) → ℝ) :=
        funext fun ⟨s, y⟩ ↦ evalXT_X_last s y
      rw [hXlast, ContinuousLinearMap.fderiv, ContinuousLinearMap.coe_fst']
      simp only [polyPartialTime_def, polyPartialSpace_def, MvPolynomial.pderiv_mul,
        MvPolynomial.pderiv_X_self, mul_one, evalXT_add, evalXT_mul, evalXT_X_last]
      have hzero : (∑ i : Fin n,
          (evalXT (MvPolynomial.pderiv (Fin.castSucc i) p) (t, x) * t +
            evalXT p (t, x) *
              evalXT (MvPolynomial.pderiv (Fin.castSucc i)
                (MvPolynomial.X (Fin.last n))) (t, x)) * dx.ofLp i) =
          t * ∑ i : Fin n, evalXT (MvPolynomial.pderiv (Fin.castSucc i) p) (t, x) * dx.ofLp i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [MvPolynomial.pderiv_X_of_ne (Fin.castSucc_ne_last i).symm]
        simp only [evalXT_zero, mul_zero, add_zero]
        ring
      rw [hzero]
      ring
    · intro j
      have hXj : evalXT (MvPolynomial.X (Fin.castSucc j)) =
          ((EuclideanSpace.proj (𝕜 := ℝ) j).comp
            (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n))) :
            ℝ × EuclideanSpace ℝ (Fin n) → ℝ) :=
        funext fun ⟨s, y⟩ ↦ evalXT_X_castSucc j s y
      rw [hXj, ContinuousLinearMap.fderiv, ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearMap.coe_snd']
      change evalXT p (t, x) * dx.ofLp j +
          x.ofLp j * (evalXT (polyPartialTime p) (t, x) * dt +
            ∑ i : Fin n, evalXT (polyPartialSpace i p) (t, x) * dx.ofLp i) = _
      simp only [polyPartialTime_def, polyPartialSpace_def, MvPolynomial.pderiv_mul,
        MvPolynomial.pderiv_X_of_ne (Fin.castSucc_ne_last j), mul_zero, evalXT_zero,
        evalXT_add, evalXT_mul, evalXT_X_castSucc]
      have hsum : (∑ i : Fin n,
          (evalXT (MvPolynomial.pderiv (Fin.castSucc i) p) (t, x) * x.ofLp j +
            evalXT p (t, x) *
              evalXT (MvPolynomial.pderiv (Fin.castSucc i)
                (MvPolynomial.X (Fin.castSucc j))) (t, x)) * dx.ofLp i) =
          evalXT p (t, x) * dx.ofLp j +
            x.ofLp j * ∑ i : Fin n,
              evalXT (MvPolynomial.pderiv (Fin.castSucc i) p) (t, x) * dx.ofLp i := by
        have hsplit : (∑ i : Fin n,
            (evalXT (MvPolynomial.pderiv (Fin.castSucc i) p) (t, x) * x.ofLp j +
              evalXT p (t, x) *
                evalXT (MvPolynomial.pderiv (Fin.castSucc i)
                  (MvPolynomial.X (Fin.castSucc j))) (t, x)) * dx.ofLp i) =
            (∑ i : Fin n, evalXT p (t, x) *
              evalXT (MvPolynomial.pderiv (Fin.castSucc i)
                (MvPolynomial.X (Fin.castSucc j))) (t, x) * dx.ofLp i) +
            (∑ i : Fin n, x.ofLp j *
              evalXT (MvPolynomial.pderiv (Fin.castSucc i) p) (t, x) * dx.ofLp i) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hsplit]
        congr 1
        · rw [Finset.sum_eq_single j]
          · simp
          · intro i _ hij
            have hne : Fin.castSucc j ≠ Fin.castSucc i :=
              fun h ↦ hij (Fin.castSucc_injective n h).symm
            simp [MvPolynomial.pderiv_X_of_ne hne]
          · intro hj
            exact absurd (Finset.mem_univ j) hj
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsum]
      ring

/-- Evaluating `polyLieDeriv fPoly p` at `(t, x)` equals the Fréchet derivative of `evalXT p` at
`(t, x)` evaluated on `(1, fPoly(t, x))`. -/
theorem evalXT_polyLieDeriv (fPoly : Fin n → MvPolynomial (Fin (n + 1)) ℝ)
    (p : MvPolynomial (Fin (n + 1)) ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    evalXT (polyLieDeriv fPoly p) (t, x) =
      fderiv ℝ (evalXT p) (t, x) (1, WithLp.toLp 2 fun i ↦ evalXT (fPoly i) (t, x)) := by
  rw [fderiv_evalXT_apply, polyLieDeriv_def, evalXT_add, evalXT_sum, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [evalXT_mul]

end PolyDeriv

/-! ### Compact $C^1$ polynomial approximation -/

section ApproxC1

/-- Compact $C^1$ polynomial approximation on `ℝ × EuclideanSpace ℝ (Fin n)` over an open
neighborhood `U` containing a compact set `K`. -/
theorem exists_poly_approx_c1 {n : ℕ} {U K : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiffOn ℝ 1 ψ U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : MvPolynomial (Fin (n + 1)) ℝ, ∀ z ∈ K,
      |evalXT p z - ψ z| < ε ∧ ‖fderiv ℝ (evalXT p) z - fderiv ℝ ψ z‖ < ε := by
  let E := toJointCLE n
  let U' : Set (EuclideanSpace ℝ (Fin (n + 1))) := E.symm ⁻¹' U
  let K' : Set (EuclideanSpace ℝ (Fin (n + 1))) := E '' K
  let ψ' : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := ψ ∘ E.symm
  have hU' : IsOpen U' := hU.preimage E.symm.continuous
  have hK' : IsCompact K' := hK.image E.continuous
  have hKU' : K' ⊆ U' := by
    rintro _ ⟨z, hz, rfl⟩
    simpa [U'] using hKU hz
  have hψ' : ContDiffOn ℝ ((1 : ℕ) : WithTop ℕ∞) ψ' U' := by
    have hE : ContDiffOn ℝ 1 (E.symm : EuclideanSpace ℝ (Fin (n + 1)) → _) U' :=
      (E.symm.contDiff.of_le le_top).contDiffOn
    exact hψ.comp hE (Set.mapsTo_preimage _ _)
  let C : ℝ := max 1 ‖(E : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))‖
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hC1 : 1 ≤ C := le_max_left _ _
  obtain ⟨p, hp⟩ := ShallowNetwork.exists_mvPolynomial_iteratedFDeriv_sub_lt_of_contDiffOn
    (k := 1) hU' hK' hKU' hψ' (div_pos hε hC)
  refine ⟨p, fun z hz ↦ ?_⟩
  have hzK' : E z ∈ K' := ⟨z, hz, rfl⟩
  have h0 := hp 0 (Nat.zero_le 1) (E z) hzK'
  have h1 := hp 1 le_rfl (E z) hzK'
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
  rw [norm_iteratedFDeriv_one] at h1
  have hval : MvPolynomial.eval (E z).ofLp p - ψ' (E z) = evalXT p z - ψ z := by
    simp [ψ', E, evalXT_eq_eval_toJointCLE]
  rw [hval] at h0
  refine ⟨h0.trans_le (div_le_self hε.le hC1), ?_⟩
  let g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun y ↦ MvPolynomial.eval y.ofLp p - ψ' y
  have hcomp : evalXT p - ψ = g ∘ E := funext fun w ↦ by
    simp [g, ψ', E, evalXT_eq_eval_toJointCLE]
  have hp_diff : DifferentiableAt ℝ (evalXT p) z :=
    ((contDiff_evalXT p).differentiable (by simp)) z
  have hψ_diff : DifferentiableAt ℝ ψ z :=
    (hψ.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hKU hz))
  have hg_diff : DifferentiableAt ℝ g (E z) := by
    have hp'_diff : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦
        MvPolynomial.eval y.ofLp p) (E z) :=
      ((contDiff_evalSpace p).differentiable (by simp)) (E z)
    have hψ'_diff : DifferentiableAt ℝ ψ' (E z) :=
      (hψ'.differentiableOn one_ne_zero).differentiableAt (hU'.mem_nhds (hKU' hzK'))
    exact hp'_diff.sub hψ'_diff
  have hfderiv_eq : fderiv ℝ (evalXT p) z - fderiv ℝ ψ z =
      (fderiv ℝ g (E z)).comp
        (E : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) := by
    have hEf : fderiv ℝ (⇑E) z =
        (E : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :=
      E.toContinuousLinearMap.fderiv
    rw [← fderiv_sub hp_diff hψ_diff, hcomp,
      fderiv_comp z hg_diff E.toContinuousLinearMap.differentiableAt, hEf]
  rw [hfderiv_eq]
  calc ‖(fderiv ℝ g (E z)).comp
          (E : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))‖
      ≤ ‖fderiv ℝ g (E z)‖ *
          ‖(E : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖fderiv ℝ g (E z)‖ * C :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _)
    _ < (ε / C) * C := mul_lt_mul_of_pos_right h1 hC
    _ = ε := div_mul_cancel₀ ε hC.ne'

/-- Global compact $C^1$ polynomial approximation on `ℝ × EuclideanSpace ℝ (Fin n)` for
`ContDiff ℝ 1 ψ`. -/
theorem exists_poly_approx_c1_global {n : ℕ} {K : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact K) {ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ 1 ψ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : MvPolynomial (Fin (n + 1)) ℝ, ∀ z ∈ K,
      |evalXT p z - ψ z| < ε ∧ ‖fderiv ℝ (evalXT p) z - fderiv ℝ ψ z‖ < ε :=
  exists_poly_approx_c1 isOpen_univ hK (Set.subset_univ K) hψ.contDiffOn hε

/-- Uniform $C^1$ and Lie-derivative polynomial approximation along a continuous time-dependent
vector field `f` on a compact set `K ⊆ U`. -/
theorem exists_poly_approx_c1_lieDeriv {n : ℕ} {U K : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiffOn ℝ 1 ψ U)
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ContinuousOn (fun z : ℝ × EuclideanSpace ℝ (Fin n) ↦ f z.1 z.2) K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : MvPolynomial (Fin (n + 1)) ℝ, ∀ z ∈ K,
      |evalXT p z - ψ z| < ε ∧
        ‖fderiv ℝ (evalXT p) z - fderiv ℝ ψ z‖ < ε ∧
        |fderiv ℝ (evalXT p - ψ) z (1, f z.1 z.2)| < ε := by
  have h1f : ContinuousOn (fun z : ℝ × EuclideanSpace ℝ (Fin n) ↦ ((1 : ℝ), f z.1 z.2)) K :=
    (continuousOn_const : ContinuousOn (fun _ : ℝ × EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ)) K).prodMk
      hf
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn h1f
  let M' : ℝ := max 1 M
  have hM' : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM'1 : 1 ≤ M' := le_max_left _ _
  obtain ⟨p, hp⟩ := exists_poly_approx_c1 hU hK hKU hψ (div_pos hε hM')
  refine ⟨p, fun z hz ↦ ?_⟩
  obtain ⟨h0, h1⟩ := hp z hz
  have h0' : |evalXT p z - ψ z| < ε := h0.trans_le (div_le_self hε.le hM'1)
  have h1' : ‖fderiv ℝ (evalXT p) z - fderiv ℝ ψ z‖ < ε := h1.trans_le (div_le_self hε.le hM'1)
  have hp_diff : DifferentiableAt ℝ (evalXT p) z :=
    ((contDiff_evalXT p).differentiable (by simp)) z
  have hψ_diff : DifferentiableAt ℝ ψ z :=
    (hψ.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hKU hz))
  have hdiff : fderiv ℝ (evalXT p - ψ) z = fderiv ℝ (evalXT p) z - fderiv ℝ ψ z :=
    fderiv_sub hp_diff hψ_diff
  have hlie : |fderiv ℝ (evalXT p - ψ) z (1, f z.1 z.2)| < ε := by
    rw [hdiff, ← Real.norm_eq_abs]
    calc ‖(fderiv ℝ (evalXT p) z - fderiv ℝ ψ z) (1, f z.1 z.2)‖
        ≤ ‖fderiv ℝ (evalXT p) z - fderiv ℝ ψ z‖ * ‖((1 : ℝ), f z.1 z.2)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖fderiv ℝ (evalXT p) z - fderiv ℝ ψ z‖ * M' :=
          mul_le_mul_of_nonneg_left ((hM z hz).trans (le_max_right _ _)) (norm_nonneg _)
      _ < (ε / M') * M' := mul_lt_mul_of_pos_right h1 hM'
      _ = ε := div_mul_cancel₀ ε hM'.ne'
  exact ⟨h0', h1', hlie⟩

end ApproxC1

end Papers.arxiv_2608_20121
