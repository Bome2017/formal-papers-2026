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

public import Papers.arxiv_2608_20121.MeasureProgram

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Measure.Real

/-!
# Algebraic Lifting and Measure Program for Rational Dynamical Systems

This module formalizes (in Lean with standard axioms) the algebraic lifting extension of the
occupation-measure framework to rational dynamical systems `ẋ(t) = p(x, t) / q(x, t)`:
- augmented `(t, x, u)` polynomial evaluation `evalXUT`, embedding homomorphisms `liftXTPoly` and
  `liftAuxPoly`, and the lifted Lie derivative `lieDerivLifted` together with its polynomial
  counterpart `liftedLiePoly`;
- Assumption 5 (`HasConstantStrictSignOn`), smoothness of `q⁻¹ • p`, the algebraic lifting
  specification `IsRationalLift`, and canonical construction `exists_rationalLift_of_quotient` for
  rational vector fields with polynomial denominators;
- the repaired rational measure program (`manifoldLocus`, `IsRationalWeakLiouville`,
  `IsRationalMeasureFeasible`, `rationalMeasureOpt`, `rationalMeasureOptEReal`), uniform mass
  bounds, and the relaxation upper bound `worstCaseFixedTimeProb_le_rationalMeasureOpt`.

## Main declarations

- `Papers.arxiv_2608_20121.evalXUT`, `Papers.arxiv_2608_20121.liftXTPoly`,
  `Papers.arxiv_2608_20121.lieDerivLifted`, `Papers.arxiv_2608_20121.liftedLiePoly`:
  augmented `(t, x, u)` polynomial evaluation and lifted Lie derivative.
- `Papers.arxiv_2608_20121.HasConstantStrictSignOn`,
  `Papers.arxiv_2608_20121.IsRationalLift`,
  `Papers.arxiv_2608_20121.exists_rationalLift_of_quotient`:
  strict-sign denominator smoothness and canonical algebraic lifting.
- `Papers.arxiv_2608_20121.manifoldLocus`,
  `Papers.arxiv_2608_20121.IsRationalWeakLiouville`,
  `Papers.arxiv_2608_20121.IsRationalMeasureFeasible`,
  `Papers.arxiv_2608_20121.rationalMeasureOpt`,
  `Papers.arxiv_2608_20121.worstCaseFixedTimeProb_le_rationalMeasureOpt`:
  repaired lifted rational measure program and relaxation upper bound.

## Source correspondence

- `sn-article.tex`: `\label{sec:appendix_C}`, and
  `\label{ass:strictly_sign_on_denominator}`.

## Formalization Notes

- In `sn-article.tex` (`\label{sec:appendix_C}`, and
  `\label{eq:moment-program-rational}`), the weak Liouville operator is written as
  `\mathcal{L}^\dagger_\zeta \pi_\#^{x,t} \mu` (marginalizing `u` out before pairing with
  `\zeta(x, u, t)`). Because `\zeta` depends on the auxiliary variable `u`, pairing
  `\mathcal{L}_\zeta v` with `\pi_\#^{x,t}\mu` is ill-typed; the formalization repairs this
  to `\pi_\#^{x,t}(\mathcal{L}^\dagger_\zeta \mu)`, i.e., testing `lieDerivLifted ζ v` directly
  against the lifted occupation measure `\mu` on `[0, T] × X × U`.
-/

@[expose] public section

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal NNReal

namespace Papers.arxiv_2608_20121

noncomputable section

/-! ### 1. Augmented (t, x, u) Polynomials and Lifted Lie Operator -/

section AugmentedPoly

variable {n : ℕ}

/-- Evaluate a polynomial `p : MvPolynomial (Fin (n + 2)) ℝ` at `(t, x, u) : ℝ × StateSpace n × ℝ`,
assigning `x_i` to `Fin.castSucc (Fin.castSucc i)`, `u` to `Fin.castSucc (Fin.last n)`, and `t` to
`Fin.last (n + 1)`. -/
def evalXUT (p : MvPolynomial (Fin (n + 2)) ℝ) (z : ℝ × StateSpace n × ℝ) : ℝ :=
  MvPolynomial.eval (Fin.snoc (Fin.snoc z.2.1.ofLp z.2.2) z.1) p

/-- Defining equality for `evalXUT`. -/
theorem evalXUT_def (p : MvPolynomial (Fin (n + 2)) ℝ) :
    evalXUT p = fun z ↦ MvPolynomial.eval (Fin.snoc (Fin.snoc z.2.1.ofLp z.2.2) z.1) p := rfl

/-- Pointwise evaluation formula for `evalXUT`. -/
@[grind =]
theorem evalXUT_apply (p : MvPolynomial (Fin (n + 2)) ℝ) (z : ℝ × StateSpace n × ℝ) :
    evalXUT p z = MvPolynomial.eval (Fin.snoc (Fin.snoc z.2.1.ofLp z.2.2) z.1) p := rfl

/-- Evaluation of zero vanishes. -/
@[simp, grind =]
theorem evalXUT_zero (z : ℝ × StateSpace n × ℝ) :
    evalXUT (0 : MvPolynomial (Fin (n + 2)) ℝ) z = 0 := by simp [evalXUT_apply]

/-- Evaluation of one equals one. -/
@[simp, grind =]
theorem evalXUT_one (z : ℝ × StateSpace n × ℝ) :
    evalXUT (1 : MvPolynomial (Fin (n + 2)) ℝ) z = 1 := by simp [evalXUT_apply]

/-- Evaluation of a constant polynomial. -/
@[simp, grind =]
theorem evalXUT_C (c : ℝ) (z : ℝ × StateSpace n × ℝ) :
    evalXUT (MvPolynomial.C c : MvPolynomial (Fin (n + 2)) ℝ) z = c := by simp [evalXUT_apply]

/-- Evaluation of a spatial coordinate indeterminate `x_i`. -/
@[simp, grind =]
theorem evalXUT_X_state (i : Fin n) (t : ℝ) (x : StateSpace n) (u : ℝ) :
    evalXUT (MvPolynomial.X (Fin.castSucc (Fin.castSucc i))) (t, x, u) = x.ofLp i := by
  simp [evalXUT_apply]

/-- Evaluation of the auxiliary coordinate indeterminate `u`. -/
@[simp, grind =]
theorem evalXUT_X_aux (t : ℝ) (x : StateSpace n) (u : ℝ) :
    evalXUT (MvPolynomial.X (Fin.castSucc (Fin.last n))) (t, x, u) = u := by
  simp [evalXUT_apply]

/-- Evaluation of the time coordinate indeterminate `t`. -/
@[simp, grind =]
theorem evalXUT_X_time (t : ℝ) (x : StateSpace n) (u : ℝ) :
    evalXUT (MvPolynomial.X (Fin.last (n + 1))) (t, x, u) = t := by
  simp [evalXUT_apply]

/-- Evaluation distributes over addition. -/
@[simp, grind =]
theorem evalXUT_add (p q : MvPolynomial (Fin (n + 2)) ℝ) (z : ℝ × StateSpace n × ℝ) :
    evalXUT (p + q) z = evalXUT p z + evalXUT q z := by simp [evalXUT_apply]

/-- Evaluation preserves negation. -/
@[simp, grind =]
theorem evalXUT_neg (p : MvPolynomial (Fin (n + 2)) ℝ) (z : ℝ × StateSpace n × ℝ) :
    evalXUT (-p) z = -evalXUT p z := by simp [evalXUT_apply]

/-- Evaluation distributes over subtraction. -/
@[simp, grind =]
theorem evalXUT_sub (p q : MvPolynomial (Fin (n + 2)) ℝ) (z : ℝ × StateSpace n × ℝ) :
    evalXUT (p - q) z = evalXUT p z - evalXUT q z := by simp [evalXUT_apply]

/-- Evaluation distributes over multiplication. -/
@[simp, grind =]
theorem evalXUT_mul (p q : MvPolynomial (Fin (n + 2)) ℝ) (z : ℝ × StateSpace n × ℝ) :
    evalXUT (p * q) z = evalXUT p z * evalXUT q z := by simp [evalXUT_apply]

/-- Evaluation preserves scalar multiplication. -/
@[simp, grind =]
theorem evalXUT_smul (c : ℝ) (p : MvPolynomial (Fin (n + 2)) ℝ) (z : ℝ × StateSpace n × ℝ) :
    evalXUT (c • p) z = c * evalXUT p z := by simp [evalXUT_apply]

/-- Evaluation preserves powers. -/
@[simp, grind =]
theorem evalXUT_pow (p : MvPolynomial (Fin (n + 2)) ℝ) (k : ℕ) (z : ℝ × StateSpace n × ℝ) :
    evalXUT (p ^ k) z = evalXUT p z ^ k := by simp [evalXUT_apply]

/-- Evaluation distributes over finite sums. -/
@[simp, grind =]
theorem evalXUT_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin (n + 2)) ℝ)
    (z : ℝ × StateSpace n × ℝ) :
    evalXUT (∑ i ∈ s, f i) z = ∑ i ∈ s, evalXUT (f i) z := by simp [evalXUT_apply, map_sum]

/-- Every polynomial in `(t, x, u)` defines a `C^∞` function on `ℝ × StateSpace n × ℝ`. -/
theorem contDiff_evalXUT (p : MvPolynomial (Fin (n + 2)) ℝ) :
    ContDiff ℝ ∞ (evalXUT p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have heq : evalXUT (MvPolynomial.C a : MvPolynomial (Fin (n + 2)) ℝ) = fun _ ↦ a :=
      funext fun z ↦ evalXUT_C a z
    rw [heq]
    exact contDiff_const
  | add p q hp hq =>
    have heq : evalXUT (p + q) = fun z ↦ evalXUT p z + evalXUT q z :=
      funext fun z ↦ evalXUT_add p q z
    rw [heq]
    exact hp.add hq
  | mul_X p k hp =>
    have hcoord : ContDiff ℝ ∞ (fun z : ℝ × StateSpace n × ℝ ↦
        (Fin.snoc (Fin.snoc z.2.1.ofLp z.2.2) z.1 : Fin (n + 2) → ℝ) k) := by
      refine Fin.lastCases ?_ ?_ k
      · simpa using (contDiff_fst : ContDiff ℝ ∞ fun z : ℝ × StateSpace n × ℝ ↦ z.1)
      · intro j
        refine Fin.lastCases ?_ ?_ j
        · have hu : ContDiff ℝ ∞ (fun z : ℝ × StateSpace n × ℝ ↦ z.2.2) :=
            contDiff_snd.comp contDiff_snd
          simpa using hu
        · intro i
          have hpi : ContDiff ℝ ∞ (fun x : StateSpace n ↦ x.ofLp i) :=
            (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
          have hsub : ContDiff ℝ ∞ (fun z : ℝ × StateSpace n × ℝ ↦ z.2.1.ofLp i) :=
            hpi.comp (contDiff_fst.comp contDiff_snd)
          simpa using hsub
    have heq : evalXUT (p * MvPolynomial.X k) = fun z ↦
        evalXUT p z * (Fin.snoc (Fin.snoc z.2.1.ofLp z.2.2) z.1 : Fin (n + 2) → ℝ) k :=
      funext fun z ↦ by simp [evalXUT_apply]
    rw [heq]
    exact hp.mul hcoord

/-- Every polynomial in `(t, x, u)` defines a continuous function on `ℝ × StateSpace n × ℝ`. -/
theorem continuous_evalXUT (p : MvPolynomial (Fin (n + 2)) ℝ) : Continuous (evalXUT p) :=
  (contDiff_evalXUT p).continuous

end AugmentedPoly

/-- Algebra homomorphism embedding space-time polynomials `MvPolynomial (Fin (n + 1)) ℝ` into
augmented polynomials `MvPolynomial (Fin (n + 2)) ℝ`. -/
def liftXTPoly (n : ℕ) : MvPolynomial (Fin (n + 1)) ℝ →ₐ[ℝ] MvPolynomial (Fin (n + 2)) ℝ :=
  MvPolynomial.rename (Fin.lastCases (Fin.last (n + 1)) (fun i ↦ Fin.castSucc (Fin.castSucc i)))

/-- Defining equality for `liftXTPoly`. -/
theorem liftXTPoly_def (n : ℕ) :
    liftXTPoly n =
      MvPolynomial.rename
        (Fin.lastCases (Fin.last (n + 1)) (fun i ↦ Fin.castSucc (Fin.castSucc i))) := rfl

/-- Evaluating a lifted space-time polynomial at `(t, x, u)` recovers `evalXT v (t, x)`. -/
@[simp, grind =]
theorem evalXUT_liftXTPoly (n : ℕ) (v : MvPolynomial (Fin (n + 1)) ℝ)
    (t : ℝ) (x : StateSpace n) (u : ℝ) :
    evalXUT (liftXTPoly n v) (t, x, u) = evalXT v (t, x) := by
  have hfn : (Fin.snoc (Fin.snoc x.ofLp u) t ∘
      Fin.lastCases (Fin.last (n + 1)) (fun i ↦ Fin.castSucc (Fin.castSucc i))) =
      Fin.snoc x.ofLp t := by
    ext k
    refine Fin.lastCases (by simp) (fun i ↦ by simp) k
  rw [evalXUT_apply, liftXTPoly_def, MvPolynomial.eval_rename, evalXT_apply, hfn]

/-- Lifting space-time polynomials does not increase total degree. -/
theorem totalDegree_liftXTPoly_le (n : ℕ) (v : MvPolynomial (Fin (n + 1)) ℝ) :
    (liftXTPoly n v).totalDegree ≤ v.totalDegree :=
  MvPolynomial.totalDegree_rename_le _ v

/-- Algebra homomorphism embedding univariate auxiliary-variable polynomials
`MvPolynomial (Fin 1) ℝ` into `MvPolynomial (Fin (n + 2)) ℝ` via coordinate `u`. -/
def liftAuxPoly (n : ℕ) : MvPolynomial (Fin 1) ℝ →ₐ[ℝ] MvPolynomial (Fin (n + 2)) ℝ :=
  MvPolynomial.rename (fun _ ↦ Fin.castSucc (Fin.last n))

/-- Defining equality for `liftAuxPoly`. -/
theorem liftAuxPoly_def (n : ℕ) :
    liftAuxPoly n = MvPolynomial.rename (fun _ ↦ Fin.castSucc (Fin.last n)) := rfl

/-- Evaluating a lifted auxiliary-variable polynomial at `(t, x, u)` evaluates `q` at `u`. -/
@[simp, grind =]
theorem evalXUT_liftAuxPoly (n : ℕ) (q : MvPolynomial (Fin 1) ℝ)
    (t : ℝ) (x : StateSpace n) (u : ℝ) :
    evalXUT (liftAuxPoly n q) (t, x, u) = MvPolynomial.eval (fun _ ↦ u) q := by
  have hfn : (Fin.snoc (Fin.snoc x.ofLp u) t ∘ fun _ : Fin 1 ↦ Fin.castSucc (Fin.last n)) =
      fun _ ↦ u := by
    ext _
    simp
  rw [evalXUT_apply, liftAuxPoly_def, MvPolynomial.eval_rename, hfn]

/-- The lifted Lie derivative `L_ζ v(t, x, u) := Dv(t, x)(1, ζ(t, x, u))` of a space-time test
function `v(t, x)` along an augmented vector field `ζ : ℝ × StateSpace n × ℝ → StateSpace n`. -/
def lieDerivLifted {n : ℕ} (ζ : ℝ × StateSpace n × ℝ → StateSpace n)
    (v : ℝ × StateSpace n → ℝ) (z : ℝ × StateSpace n × ℝ) : ℝ :=
  fderiv ℝ v (z.1, z.2.1) (1, ζ z)

/-- Defining equality for `lieDerivLifted`. -/
theorem lieDerivLifted_def {n : ℕ} (ζ : ℝ × StateSpace n × ℝ → StateSpace n)
    (v : ℝ × StateSpace n → ℝ) (z : ℝ × StateSpace n × ℝ) :
    lieDerivLifted ζ v z = fderiv ℝ v (z.1, z.2.1) (1, ζ z) := rfl

/-- The lifted Lie derivative of a constant test function vanishes. -/
@[simp]
theorem lieDerivLifted_const {n : ℕ} (ζ : ℝ × StateSpace n × ℝ → StateSpace n)
    (c : ℝ) (z : ℝ × StateSpace n × ℝ) :
    lieDerivLifted ζ (fun _ ↦ c) z = 0 := by simp [lieDerivLifted_def]

/-- The lifted Lie derivative of the time coordinate function equals `1`. -/
@[simp]
theorem lieDerivLifted_fst {n : ℕ} (ζ : ℝ × StateSpace n × ℝ → StateSpace n)
    (z : ℝ × StateSpace n × ℝ) :
    lieDerivLifted ζ Prod.fst z = 1 := by
  have hfst : (Prod.fst : ℝ × StateSpace n → ℝ) =
      ContinuousLinearMap.fst ℝ ℝ (StateSpace n) := rfl
  rw [lieDerivLifted_def, hfst, ContinuousLinearMap.fderiv]
  simp

/-- When `ζ (t, x, u) = f t x`, `lieDerivLifted ζ v (t, x, u)` coincides with `lieDeriv f v t x`. -/
theorem lieDerivLifted_eq_lieDeriv {n : ℕ} {f : ℝ → StateSpace n → StateSpace n}
    {ζ : ℝ × StateSpace n × ℝ → StateSpace n} {v : ℝ × StateSpace n → ℝ}
    {t : ℝ} {x : StateSpace n} {u : ℝ} (hζ : ζ (t, x, u) = f t x) :
    lieDerivLifted ζ v (t, x, u) = lieDeriv f v t x := by
  rw [lieDerivLifted_def, lieDeriv_def, hζ]

/-- Continuity of `lieDerivLifted ζ v` on a subset `S` where `v` is `C^1` on an open set `U`
containing `(z.1, z.2.1)` for `z ∈ S` and `ζ` is continuous on `S`. -/
theorem continuousOn_lieDerivLifted {n : ℕ} {ζ : ℝ × StateSpace n × ℝ → StateSpace n}
    {v : ℝ × StateSpace n → ℝ} {U : Set (ℝ × StateSpace n)} {S : Set (ℝ × StateSpace n × ℝ)}
    (hU : IsOpen U) (hv : ContDiffOn ℝ 1 v U)
    (hSU : MapsTo (fun z : ℝ × StateSpace n × ℝ ↦ (z.1, z.2.1)) S U)
    (hζ : ContinuousOn ζ S) :
    ContinuousOn (lieDerivLifted ζ v) S := by
  have hproj : Continuous (fun z : ℝ × StateSpace n × ℝ ↦ (z.1, z.2.1)) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hdf : ContinuousOn (fun z : ℝ × StateSpace n × ℝ ↦ fderiv ℝ v (z.1, z.2.1)) S :=
    (hv.continuousOn_fderiv_of_isOpen hU le_rfl).comp hproj.continuousOn hSU
  exact hdf.clm_apply (continuousOn_const.prodMk hζ)

/-- Global continuity of `lieDerivLifted ζ v` when `v` is `C^1` and `ζ` is continuous. -/
theorem continuous_lieDerivLifted {n : ℕ} {ζ : ℝ × StateSpace n × ℝ → StateSpace n}
    {v : ℝ × StateSpace n → ℝ} (hv : ContDiff ℝ 1 v) (hζ : Continuous ζ) :
    Continuous (lieDerivLifted ζ v) :=
  continuousOn_univ.mp
    (continuousOn_lieDerivLifted isOpen_univ hv.contDiffOn (mapsTo_univ _ _) hζ.continuousOn)

/-- Polynomial lifted Lie derivative `∂_t v + ∑ i, (∂_{x_i} v) * ζ_i` in
`MvPolynomial (Fin (n + 2)) ℝ` along an augmented polynomial vector field `ζPoly`. -/
def liftedLiePoly {n : ℕ} (ζPoly : Fin n → MvPolynomial (Fin (n + 2)) ℝ)
    (v : MvPolynomial (Fin (n + 1)) ℝ) : MvPolynomial (Fin (n + 2)) ℝ :=
  liftXTPoly n (polyPartialTime v) + ∑ i : Fin n, liftXTPoly n (polyPartialSpace i v) * ζPoly i

/-- Defining equality for `liftedLiePoly`. -/
theorem liftedLiePoly_def {n : ℕ} (ζPoly : Fin n → MvPolynomial (Fin (n + 2)) ℝ)
    (v : MvPolynomial (Fin (n + 1)) ℝ) :
    liftedLiePoly ζPoly v =
      liftXTPoly n (polyPartialTime v) +
        ∑ i : Fin n, liftXTPoly n (polyPartialSpace i v) * ζPoly i := rfl

/-- Evaluating `liftedLiePoly ζPoly v` at `(t, x, u)` matches the Fréchet derivative of
`evalXT v` at `(t, x)` along `(1, ζPoly(t, x, u))`. -/
theorem evalXUT_liftedLiePoly {n : ℕ} (ζPoly : Fin n → MvPolynomial (Fin (n + 2)) ℝ)
    (v : MvPolynomial (Fin (n + 1)) ℝ) (z : ℝ × StateSpace n × ℝ) :
    evalXUT (liftedLiePoly ζPoly v) z =
      fderiv ℝ (evalXT v) (z.1, z.2.1) (1, WithLp.toLp 2 fun i ↦ evalXUT (ζPoly i) z) := by
  rw [liftedLiePoly_def, evalXUT_add, evalXUT_sum, fderiv_evalXT_apply, mul_one,
    evalXUT_liftXTPoly]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [evalXUT_mul, evalXUT_liftXTPoly]

/-- Agreement between the analytical `lieDerivLifted` and algebraic `liftedLiePoly` when the
components of `ζ` agree with `ζPoly` at `z`. -/
theorem lieDerivLifted_evalXT_eq {n : ℕ} {ζ : ℝ × StateSpace n × ℝ → StateSpace n}
    (ζPoly : Fin n → MvPolynomial (Fin (n + 2)) ℝ) (v : MvPolynomial (Fin (n + 1)) ℝ)
    {z : ℝ × StateSpace n × ℝ} (hζ : ∀ i : Fin n, ζ z i = evalXUT (ζPoly i) z) :
    lieDerivLifted ζ (evalXT v) z = evalXUT (liftedLiePoly ζPoly v) z := by
  have hvec : ζ z = WithLp.toLp 2 fun i ↦ evalXUT (ζPoly i) z := by
    ext i
    exact hζ i
  rw [lieDerivLifted_def, hvec, ← evalXUT_liftedLiePoly]

/-! ### 2. Strict-Sign Denominators and Algebraic Rational Lifting -/

/-- A scalar denominator `q` has constant strict sign on `S` if it is strictly positive everywhere
on `S` or strictly negative everywhere on `S` (`Assumption 5`). -/
def HasConstantStrictSignOn {E : Type*} (S : Set E) (q : E → ℝ) : Prop :=
  (∀ z ∈ S, 0 < q z) ∨ (∀ z ∈ S, q z < 0)

/-- Defining equality for `HasConstantStrictSignOn`. -/
theorem hasConstantStrictSignOn_def {E : Type*} (S : Set E) (q : E → ℝ) :
    HasConstantStrictSignOn S q = ((∀ z ∈ S, 0 < q z) ∨ (∀ z ∈ S, q z < 0)) := rfl

/-- Characterization of `HasConstantStrictSignOn`. -/
@[simp, grind =]
theorem hasConstantStrictSignOn_iff {E : Type*} (S : Set E) (q : E → ℝ) :
    HasConstantStrictSignOn S q ↔ (∀ z ∈ S, 0 < q z) ∨ (∀ z ∈ S, q z < 0) := Iff.rfl

/-- A function with constant strict sign on `S` is nonzero on `S`. -/
theorem HasConstantStrictSignOn.ne_zero {E : Type*} {S : Set E} {q : E → ℝ}
    (hq : HasConstantStrictSignOn S q) {z : E} (hz : z ∈ S) : q z ≠ 0 := by
  rcases hq with hpos | hneg
  · exact (hpos z hz).ne'
  · exact (hneg z hz).ne

/-- A rational vector field `f(t, x) = q(t, x)⁻¹ • p(t, x)` is smooth on `S` whenever `p` is
smooth on `S`, `q` is smooth on an open neighborhood of `S`, and `q` does not vanish on `S`. -/
theorem isSmoothOn_inv_smul {n : ℕ} {S : Set (ℝ × StateSpace n)}
    {p : ℝ → StateSpace n → StateSpace n} {q : ℝ × StateSpace n → ℝ}
    (hp : IsSmoothOn S p)
    (hq : ∃ Uq : Set (ℝ × StateSpace n), IsOpen Uq ∧ S ⊆ Uq ∧ ContDiffOn ℝ ∞ q Uq)
    (hq_ne : ∀ z ∈ S, q z ≠ 0) :
    IsSmoothOn S (fun t x ↦ (q (t, x))⁻¹ • p t x) := by
  obtain ⟨Up, hUp_open, hSUp, hp_cd⟩ := hp
  obtain ⟨Uq, hUq_open, hSUq, hq_cd⟩ := hq
  let U : Set (ℝ × StateSpace n) := Up ∩ (Uq ∩ q ⁻¹' ({0}ᶜ))
  have hopen_nz : IsOpen (Uq ∩ q ⁻¹' ({0}ᶜ)) := by
    have hpre : IsOpen ((Uq.domRestrict q) ⁻¹' ({0}ᶜ)) :=
      isOpen_compl_singleton.preimage
        (continuousOn_iff_continuous_domRestrict.mp hq_cd.continuousOn)
    rw [isOpen_induced_iff] at hpre
    obtain ⟨V, hV_open, hV_eq⟩ := hpre
    have heq : Uq ∩ q ⁻¹' ({0}ᶜ) = Uq ∩ V := by
      ext z
      by_cases hz : z ∈ Uq
      · have hzV : z ∈ V ↔ q z ≠ 0 := by simpa using Set.ext_iff.mp hV_eq ⟨z, hz⟩
        simp [hz, hzV]
      · simp [hz]
    rw [heq]
    exact hUq_open.inter hV_open
  refine ⟨U, hUp_open.inter hopen_nz, fun z hz ↦ ⟨hSUp hz, hSUq hz, hq_ne z hz⟩, ?_⟩
  have hinv : ContDiffOn ℝ ∞ (fun z ↦ (q z)⁻¹) U :=
    ContDiffOn.inv (hq_cd.mono (fun z (hz : z ∈ Up ∩ (Uq ∩ q ⁻¹' ({0}ᶜ))) ↦ hz.2.1))
      (fun z (hz : z ∈ Up ∩ (Uq ∩ q ⁻¹' ({0}ᶜ))) ↦ hz.2.2)
  exact hinv.smul (hp_cd.mono (fun z (hz : z ∈ Up ∩ (Uq ∩ q ⁻¹' ({0}ᶜ))) ↦ hz.1))

/-- Under Assumption 5 (`HasConstantStrictSignOn`), `f(t, x) = q(t, x)⁻¹ • p(t, x)` is smooth on
`S` whenever `p` and `q` are smooth around `S`. -/
theorem HasConstantStrictSignOn.isSmoothOn_inv_smul {n : ℕ} {S : Set (ℝ × StateSpace n)}
    {p : ℝ → StateSpace n → StateSpace n} {q : ℝ × StateSpace n → ℝ}
    (hp : IsSmoothOn S p)
    (hq : ∃ Uq : Set (ℝ × StateSpace n), IsOpen Uq ∧ S ⊆ Uq ∧ ContDiffOn ℝ ∞ q Uq)
    (hsign : HasConstantStrictSignOn S q) :
    IsSmoothOn S (fun t x ↦ (q (t, x))⁻¹ • p t x) :=
  Papers.arxiv_2608_20121.isSmoothOn_inv_smul hp hq (fun _ hz ↦ hsign.ne_zero hz)

/-- Algebraic lifting specification `(ζ, φ, U, liftU)` for a vector field `f` on `[0, T] × X`:
`liftU` maps `[0, T] × X` continuously into `U` such that `(t, x, liftU(t, x))` lies on the
algebraic manifold `{φ = 0}` and `ζ(t, x, liftU(t, x)) = f t x`. -/
def IsRationalLift {n : ℕ} (T : ℝ) (X : Set (StateSpace n)) (U : Set ℝ)
    (f : ℝ → StateSpace n → StateSpace n) (ζ : ℝ × StateSpace n × ℝ → StateSpace n)
    (φ : MvPolynomial (Fin (n + 2)) ℝ) (liftU : ℝ × StateSpace n → ℝ) : Prop :=
  ContinuousOn liftU (Icc 0 T ×ˢ X) ∧
    (∀ z ∈ Icc 0 T ×ˢ X, liftU z ∈ U) ∧
    (∀ z ∈ Icc 0 T ×ˢ X, evalXUT φ (z.1, z.2, liftU z) = 0 ∧ ζ (z.1, z.2, liftU z) = f z.1 z.2)

/-- Defining equality for `IsRationalLift`. -/
theorem isRationalLift_def {n : ℕ} (T : ℝ) (X : Set (StateSpace n)) (U : Set ℝ)
    (f : ℝ → StateSpace n → StateSpace n) (ζ : ℝ × StateSpace n × ℝ → StateSpace n)
    (φ : MvPolynomial (Fin (n + 2)) ℝ) (liftU : ℝ × StateSpace n → ℝ) :
    IsRationalLift T X U f ζ φ liftU =
      (ContinuousOn liftU (Icc 0 T ×ˢ X) ∧
        (∀ z ∈ Icc 0 T ×ˢ X, liftU z ∈ U) ∧
        (∀ z ∈ Icc 0 T ×ˢ X,
          evalXUT φ (z.1, z.2, liftU z) = 0 ∧ ζ (z.1, z.2, liftU z) = f z.1 z.2)) := rfl

/-- Characterization of `IsRationalLift`. -/
@[simp, grind =]
theorem isRationalLift_iff {n : ℕ} (T : ℝ) (X : Set (StateSpace n)) (U : Set ℝ)
    (f : ℝ → StateSpace n → StateSpace n) (ζ : ℝ × StateSpace n × ℝ → StateSpace n)
    (φ : MvPolynomial (Fin (n + 2)) ℝ) (liftU : ℝ × StateSpace n → ℝ) :
    IsRationalLift T X U f ζ φ liftU ↔
      ContinuousOn liftU (Icc 0 T ×ˢ X) ∧
        (∀ z ∈ Icc 0 T ×ˢ X, liftU z ∈ U) ∧
        (∀ z ∈ Icc 0 T ×ˢ X,
          evalXUT φ (z.1, z.2, liftU z) = 0 ∧ ζ (z.1, z.2, liftU z) = f z.1 z.2) := Iff.rfl

/-- Canonical algebraic lift of a polynomial quotient `f(t, x) = q(t, x)⁻¹ • p(t, x)` under
Assumption 5 (`HasConstantStrictSignOn`) and compactness of `X`, taking `φ = q(t, x) * u - 1`,
`ζ(t, x, u) = u • p(t, x)`, `liftU(t, x) = q(t, x)⁻¹`, and a compact ball `U = closedBall 0 M`. -/
theorem exists_rationalLift_of_quotient {n : ℕ} {T : ℝ} {X : Set (StateSpace n)}
    (hX : IsCompact X) (pPoly : Fin n → MvPolynomial (Fin (n + 1)) ℝ)
    (qPoly : MvPolynomial (Fin (n + 1)) ℝ)
    (hq : HasConstantStrictSignOn (Icc 0 T ×ˢ X) (evalXT qPoly)) :
    let f : ℝ → StateSpace n → StateSpace n := fun t x ↦
      (evalXT qPoly (t, x))⁻¹ • WithLp.toLp 2 fun i ↦ evalXT (pPoly i) (t, x)
    let φ : MvPolynomial (Fin (n + 2)) ℝ :=
      liftXTPoly n qPoly * MvPolynomial.X (Fin.castSucc (Fin.last n)) - 1
    let ζPoly : Fin n → MvPolynomial (Fin (n + 2)) ℝ := fun i ↦
      MvPolynomial.X (Fin.castSucc (Fin.last n)) * liftXTPoly n (pPoly i)
    let ζ : ℝ × StateSpace n × ℝ → StateSpace n := fun z ↦
      WithLp.toLp 2 fun i ↦ evalXUT (ζPoly i) z
    let liftU : ℝ × StateSpace n → ℝ := fun z ↦ (evalXT qPoly z)⁻¹
    ∃ M : ℝ, 0 ≤ M ∧
      IsCompact (Metric.closedBall (0 : ℝ) M) ∧
      IsRationalLift T X (Metric.closedBall (0 : ℝ) M) f ζ φ liftU ∧
      IsSmoothOn (Icc 0 T ×ˢ X) f := by
  intro f φ ζPoly ζ liftU
  have hliftU_cont : ContinuousOn liftU (Icc 0 T ×ˢ X) :=
    (continuous_evalXT qPoly).continuousOn.inv₀ fun z hz ↦ hq.ne_zero hz
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.prod hX).exists_bound_of_continuousOn hliftU_cont
  let M : ℝ := max M₀ 0
  refine ⟨M, le_max_right _ _, isCompact_closedBall 0 M, ?_, ?_⟩
  · refine ⟨hliftU_cont, fun z hz ↦ ?_, fun z hz ↦ ⟨?_, ?_⟩⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact (hM₀ z hz).trans (le_max_left _ _)
    · simp only [φ, evalXUT_sub, evalXUT_mul, evalXUT_liftXTPoly, evalXUT_X_aux, evalXUT_one,
        liftU]
      rw [mul_inv_cancel₀ (hq.ne_zero hz), sub_self]
    · ext i
      simp [ζ, ζPoly, f, liftU, mul_comm]
  · have hp_cd : ContDiffOn ℝ ∞ (fun z : ℝ × StateSpace n ↦
        WithLp.toLp 2 fun i ↦ evalXT (pPoly i) z) Set.univ := by
      rw [contDiffOn_univ]
      exact (EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff.comp
        (contDiff_pi.mpr fun i ↦ contDiff_evalXT (pPoly i))
    have hp_sm : IsSmoothOn (Icc 0 T ×ˢ X)
        (fun t x ↦ WithLp.toLp 2 fun i ↦ evalXT (pPoly i) (t, x)) :=
      ⟨Set.univ, isOpen_univ, subset_univ _, hp_cd⟩
    exact hq.isSmoothOn_inv_smul hp_sm
      ⟨Set.univ, isOpen_univ, subset_univ _, (contDiff_evalXT qPoly).contDiffOn⟩

/-! ### 3. Repaired Rational Measure Program and Upper Bound -/

section RationalMeasureDefs

variable {n : ℕ} (T : ℝ) (X : Set (StateSpace n)) (U : Set ℝ)
  (φ : MvPolynomial (Fin (n + 2)) ℝ)

/-- The algebraic manifold locus `([0, T] × X × U) ∩ {φ = 0}`. -/
def manifoldLocus : Set (ℝ × StateSpace n × ℝ) :=
  {z | z.1 ∈ Icc 0 T ∧ z.2.1 ∈ X ∧ z.2.2 ∈ U ∧ evalXUT φ z = 0}

/-- Defining equality for `manifoldLocus`. -/
theorem manifoldLocus_def :
    manifoldLocus T X U φ =
      {z | z.1 ∈ Icc 0 T ∧ z.2.1 ∈ X ∧ z.2.2 ∈ U ∧ evalXUT φ z = 0} := rfl

/-- Membership characterization for `manifoldLocus`. -/
@[simp, grind =]
theorem mem_manifoldLocus_iff {T : ℝ} {X : Set (StateSpace n)} {U : Set ℝ}
    {φ : MvPolynomial (Fin (n + 2)) ℝ} {z : ℝ × StateSpace n × ℝ} :
    z ∈ manifoldLocus T X U φ ↔
      z.1 ∈ Icc 0 T ∧ z.2.1 ∈ X ∧ z.2.2 ∈ U ∧ evalXUT φ z = 0 := Iff.rfl

/-- `manifoldLocus` is closed whenever `X` and `U` are closed. -/
theorem isClosed_manifoldLocus {X : Set (StateSpace n)} {U : Set ℝ}
    (hX : IsClosed X) (hU : IsClosed U) (φ : MvPolynomial (Fin (n + 2)) ℝ) :
    IsClosed (manifoldLocus T X U φ) := by
  have heq : manifoldLocus T X U φ = (Icc 0 T ×ˢ (X ×ˢ U)) ∩ (evalXUT φ ⁻¹' {0}) := by
    ext z; simp [manifoldLocus, and_assoc]
  rw [heq]
  exact (isClosed_Icc.prod (hX.prod hU)).inter (isClosed_singleton.preimage (continuous_evalXUT φ))

/-- `manifoldLocus` is Borel measurable whenever `X` and `U` are Borel measurable. -/
theorem measurableSet_manifoldLocus {X : Set (StateSpace n)} {U : Set ℝ}
    (hX : MeasurableSet X) (hU : MeasurableSet U) (φ : MvPolynomial (Fin (n + 2)) ℝ) :
    MeasurableSet (manifoldLocus T X U φ) := by
  have heq : manifoldLocus T X U φ = (Icc 0 T ×ˢ (X ×ˢ U)) ∩ (evalXUT φ ⁻¹' {0}) := by
    ext z; simp [manifoldLocus, and_assoc]
  rw [heq]
  exact (measurableSet_Icc.prod (hX.prod hU)).inter
    ((continuous_evalXUT φ).measurable (measurableSet_singleton (0 : ℝ)))

/-- `manifoldLocus` is compact whenever `X` and `U` are compact. -/
theorem isCompact_manifoldLocus {X : Set (StateSpace n)} {U : Set ℝ}
    (hX : IsCompact X) (hU : IsCompact U) (φ : MvPolynomial (Fin (n + 2)) ℝ) :
    IsCompact (manifoldLocus T X U φ) := by
  have heq : manifoldLocus T X U φ = (Icc 0 T ×ˢ (X ×ˢ U)) ∩ (evalXUT φ ⁻¹' {0}) := by
    ext z; simp [manifoldLocus, and_assoc]
  rw [heq]
  exact (isCompact_Icc.prod (hX.prod hU)).inter_right
    (isClosed_singleton.preimage (continuous_evalXUT φ))

end RationalMeasureDefs

section RationalWeakLiouville

variable {n : ℕ} (ζ : ℝ × StateSpace n × ℝ → StateSpace n)
  (μ₀ : Measure (StateSpace n)) (μ : Measure (ℝ × StateSpace n × ℝ))
  (μ_T : Measure (ℝ × StateSpace n))

/-- Repaired weak Liouville equation for rational systems: testing `lieDerivLifted ζ v` directly
against the lifted occupation measure `μ` on `[0, T] × X × U`. -/
def IsRationalWeakLiouville : Prop :=
  ∀ v : ℝ × StateSpace n → ℝ, ContDiff ℝ 1 v →
    ∫ z, v z ∂μ_T - ∫ x, v (0, x) ∂μ₀ = ∫ w, lieDerivLifted ζ v w ∂μ

/-- Defining equality for `IsRationalWeakLiouville`. -/
theorem isRationalWeakLiouville_def :
    IsRationalWeakLiouville ζ μ₀ μ μ_T =
      (∀ v : ℝ × StateSpace n → ℝ, ContDiff ℝ 1 v →
        ∫ z, v z ∂μ_T - ∫ x, v (0, x) ∂μ₀ = ∫ w, lieDerivLifted ζ v w ∂μ) := rfl

/-- Characterization of `IsRationalWeakLiouville`. -/
@[simp, grind =]
theorem isRationalWeakLiouville_iff :
    IsRationalWeakLiouville ζ μ₀ μ μ_T ↔
      ∀ v : ℝ × StateSpace n → ℝ, ContDiff ℝ 1 v →
        ∫ z, v z ∂μ_T - ∫ x, v (0, x) ∂μ₀ = ∫ w, lieDerivLifted ζ v w ∂μ := Iff.rfl

end RationalWeakLiouville

section RationalMeasureProg

variable {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
  (ζ : ℝ × StateSpace n × ℝ → StateSpace n) (φ : MvPolynomial (Fin (n + 2)) ℝ)
  (U : Set ℝ) (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ)

/-- Feasibility predicate for the lifted rational measure program. -/
def IsRationalMeasureFeasible (μ₀ : Measure (StateSpace n)) (μ : Measure (ℝ × StateSpace n × ℝ))
    (μ_T : Measure (ℝ × StateSpace n)) (μ_a : Measure (StateSpace n)) : Prop :=
  IsFeasibleInitMeasure X₀ A b μ₀ ∧
    SupportedOn (manifoldLocus T X U φ) μ ∧
    SupportedOn (Icc 0 T ×ˢ X) μ_T ∧
    SupportedOn K μ_a ∧
    IsRationalWeakLiouville ζ μ₀ μ μ_T ∧
    μ_a ≤ projX μ_T

/-- Defining equality for `IsRationalMeasureFeasible`. -/
theorem isRationalMeasureFeasible_def (μ₀ : Measure (StateSpace n))
    (μ : Measure (ℝ × StateSpace n × ℝ)) (μ_T : Measure (ℝ × StateSpace n))
    (μ_a : Measure (StateSpace n)) :
    IsRationalMeasureFeasible T X X₀ K ζ φ U A b μ₀ μ μ_T μ_a =
      (IsFeasibleInitMeasure X₀ A b μ₀ ∧ SupportedOn (manifoldLocus T X U φ) μ ∧
        SupportedOn (Icc 0 T ×ˢ X) μ_T ∧ SupportedOn K μ_a ∧
        IsRationalWeakLiouville ζ μ₀ μ μ_T ∧ μ_a ≤ projX μ_T) := rfl

/-- Characterization of `IsRationalMeasureFeasible`. -/
@[simp, grind =]
theorem isRationalMeasureFeasible_iff (μ₀ : Measure (StateSpace n))
    (μ : Measure (ℝ × StateSpace n × ℝ)) (μ_T : Measure (ℝ × StateSpace n))
    (μ_a : Measure (StateSpace n)) :
    IsRationalMeasureFeasible T X X₀ K ζ φ U A b μ₀ μ μ_T μ_a ↔
      IsFeasibleInitMeasure X₀ A b μ₀ ∧ SupportedOn (manifoldLocus T X U φ) μ ∧
        SupportedOn (Icc 0 T ×ˢ X) μ_T ∧ SupportedOn K μ_a ∧
        IsRationalWeakLiouville ζ μ₀ μ μ_T ∧ μ_a ≤ projX μ_T := Iff.rfl

/-- Achievable objective values `μ_a.real Set.univ` of the rational measure program. -/
def rationalMeasureSet : Set ℝ :=
  {p | ∃ μ₀ μ μ_T μ_a,
    IsRationalMeasureFeasible T X X₀ K ζ φ U A b μ₀ μ μ_T μ_a ∧ p = μ_a.real Set.univ}

/-- Defining equality for `rationalMeasureSet`. -/
theorem rationalMeasureSet_def :
    rationalMeasureSet T X X₀ K ζ φ U A b =
      {p | ∃ μ₀ μ μ_T μ_a,
        IsRationalMeasureFeasible T X X₀ K ζ φ U A b μ₀ μ μ_T μ_a ∧
          p = μ_a.real Set.univ} := rfl

/-- Membership characterization for `rationalMeasureSet`. -/
@[simp, grind =]
theorem mem_rationalMeasureSet_iff {T : ℝ} {X X₀ K : Set (StateSpace n)}
    {ζ : ℝ × StateSpace n × ℝ → StateSpace n} {φ : MvPolynomial (Fin (n + 2)) ℝ}
    {U : Set ℝ} {A : Finset (Fin n →₀ ℕ)} {b : (Fin n →₀ ℕ) → ℝ} {p : ℝ} :
    p ∈ rationalMeasureSet T X X₀ K ζ φ U A b ↔
      ∃ μ₀ μ μ_T μ_a,
        IsRationalMeasureFeasible T X X₀ K ζ φ U A b μ₀ μ μ_T μ_a ∧
          p = μ_a.real Set.univ := Iff.rfl

/-- Real-valued supremum of the rational measure program. -/
def rationalMeasureOpt : ℝ :=
  sSup (rationalMeasureSet T X X₀ K ζ φ U A b)

/-- Defining equality for `rationalMeasureOpt`. -/
theorem rationalMeasureOpt_def :
    rationalMeasureOpt T X X₀ K ζ φ U A b = sSup (rationalMeasureSet T X X₀ K ζ φ U A b) := rfl

/-- `EReal`-valued supremum of the rational measure program (`⊥` when infeasible). -/
def rationalMeasureOptEReal : EReal :=
  sSup ((fun p : ℝ ↦ (p : EReal)) '' rationalMeasureSet T X X₀ K ζ φ U A b)

/-- Defining equality for `rationalMeasureOptEReal`. -/
theorem rationalMeasureOptEReal_def :
    rationalMeasureOptEReal T X X₀ K ζ φ U A b =
      sSup ((fun p : ℝ ↦ (p : EReal)) '' rationalMeasureSet T X X₀ K ζ φ U A b) := rfl

end RationalMeasureProg

section RationalMeasureBounds

variable {n : ℕ} {T : ℝ} {X X₀ K : Set (StateSpace n)}
  {ζ : ℝ × StateSpace n × ℝ → StateSpace n} {φ : MvPolynomial (Fin (n + 2)) ℝ}
  {U : Set ℝ} {A : Finset (Fin n →₀ ℕ)} {b : (Fin n →₀ ℕ) → ℝ}

/-- Every feasible initial measure in the rational measure program has mass `1`. -/
theorem IsRationalMeasureFeasible.measureReal_init
    {μ₀ : Measure (StateSpace n)} {μ : Measure (ℝ × StateSpace n × ℝ)}
    {μ_T : Measure (ℝ × StateSpace n)} {μ_a : Measure (StateSpace n)}
    (h : IsRationalMeasureFeasible T X X₀ K ζ φ U A b μ₀ μ μ_T μ_a) :
    μ₀.real Set.univ = 1 := h.1.measureReal_univ

/-- Every feasible terminal measure in the rational measure program has mass `1`. -/
theorem IsRationalMeasureFeasible.measureReal_terminal
    {μ₀ : Measure (StateSpace n)} {μ : Measure (ℝ × StateSpace n × ℝ)}
    {μ_T : Measure (ℝ × StateSpace n)} {μ_a : Measure (StateSpace n)}
    (h : IsRationalMeasureFeasible T X X₀ K ζ φ U A b μ₀ μ μ_T μ_a) :
    μ_T.real Set.univ = 1 := by
  have h1 := h.2.2.2.2.1 (fun _ ↦ 1) contDiff_const
  simp only [lieDerivLifted_const, integral_zero, integral_const, smul_eq_mul, mul_one,
    h.measureReal_init, sub_eq_zero] at h1
  exact h1

/-- The mass of the lifted occupation measure equals `∫ z, z.1 ∂μ_T`. -/
theorem IsRationalMeasureFeasible.measureReal_occupation_eq
    {μ₀ : Measure (StateSpace n)} {μ : Measure (ℝ × StateSpace n × ℝ)}
    {μ_T : Measure (ℝ × StateSpace n)} {μ_a : Measure (StateSpace n)}
    (h : IsRationalMeasureFeasible T X X₀ K ζ φ U A b μ₀ μ μ_T μ_a) :
    μ.real Set.univ = ∫ z, z.1 ∂μ_T := by
  have ht := h.2.2.2.2.1 Prod.fst contDiff_fst
  simp_rw [lieDerivLifted_fst] at ht
  simpa using ht.symm

/-- Every feasible lifted occupation measure has total mass at most `T`. -/
theorem IsRationalMeasureFeasible.measureReal_occupation_le
    {μ₀ : Measure (StateSpace n)} {μ : Measure (ℝ × StateSpace n × ℝ)}
    {μ_T : Measure (ℝ × StateSpace n)} {μ_a : Measure (StateSpace n)}
    (h : IsRationalMeasureFeasible T X X₀ K ζ φ U A b μ₀ μ μ_T μ_a) :
    μ.real Set.univ ≤ T := by
  have : IsFiniteMeasure μ_T := h.2.2.1.1
  have h_ae : ∀ᵐ z ∂μ_T, z ∈ Icc 0 T ×ˢ X := ae_iff.mpr h.2.2.1.2
  have hfst_int : Integrable (fun z : ℝ × StateSpace n ↦ z.1) μ_T := by
    refine ⟨continuous_fst.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := max 0 T) ?_⟩
    filter_upwards [h_ae] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg hz.1.1]
    exact hz.1.2.trans (le_max_right 0 T)
  calc μ.real Set.univ
      = ∫ z, z.1 ∂μ_T := h.measureReal_occupation_eq
    _ ≤ ∫ _z, T ∂μ_T := by
        refine integral_mono_ae hfst_int (integrable_const T) ?_
        filter_upwards [h_ae] with z hz
        exact hz.1.2
    _ = T := by simp [h.measureReal_terminal]

/-- Every feasible auxiliary measure `μ_a` in the rational measure program has mass at most `1`. -/
theorem IsRationalMeasureFeasible.measureReal_aux_le_one
    {μ₀ : Measure (StateSpace n)} {μ : Measure (ℝ × StateSpace n × ℝ)}
    {μ_T : Measure (ℝ × StateSpace n)} {μ_a : Measure (StateSpace n)}
    (h : IsRationalMeasureFeasible T X X₀ K ζ φ U A b μ₀ μ μ_T μ_a) :
    μ_a.real Set.univ ≤ 1 := by
  have : IsFiniteMeasure μ_T := h.2.2.1.1
  calc μ_a.real Set.univ
      ≤ (projX μ_T).real Set.univ :=
        ENNReal.toReal_mono (measure_ne_top (projX μ_T) Set.univ) (h.2.2.2.2.2 Set.univ)
    _ = μ_T.real Set.univ := projX_real_univ μ_T
    _ = 1 := h.measureReal_terminal

/-- Total variation mass bounds for any feasible tuple in the rational measure program. -/
theorem rationalMeasure_tv_bounds
    {μ₀ : Measure (StateSpace n)} {μ : Measure (ℝ × StateSpace n × ℝ)}
    {μ_T : Measure (ℝ × StateSpace n)} {μ_a : Measure (StateSpace n)}
    (h : IsRationalMeasureFeasible T X X₀ K ζ φ U A b μ₀ μ μ_T μ_a) :
    μ₀.real Set.univ = 1 ∧ μ_T.real Set.univ = 1 ∧
      μ.real Set.univ ≤ T ∧ μ_a.real Set.univ ≤ 1 :=
  ⟨h.measureReal_init, h.measureReal_terminal, h.measureReal_occupation_le,
    h.measureReal_aux_le_one⟩

end RationalMeasureBounds

section RationalMeasureProps

variable {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
  (ζ : ℝ × StateSpace n × ℝ → StateSpace n) (φ : MvPolynomial (Fin (n + 2)) ℝ)
  (U : Set ℝ) (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ)

/-- Every feasible objective value of the rational measure program lies in `[0, 1]`. -/
theorem rationalMeasureSet_subset_Icc :
    rationalMeasureSet T X X₀ K ζ φ U A b ⊆ Icc 0 1 := by
  rintro p ⟨μ₀, μ, μ_T, μ_a, hfeas, rfl⟩
  exact ⟨measureReal_nonneg, hfeas.measureReal_aux_le_one⟩

/-- `rationalMeasureSet` is bounded above by `1`. -/
theorem rationalMeasureSet_bddAbove :
    BddAbove (rationalMeasureSet T X X₀ K ζ φ U A b) :=
  ⟨1, fun _ hp ↦ (rationalMeasureSet_subset_Icc T X X₀ K ζ φ U A b hp).2⟩

/-- The real-valued optimum of the rational measure program is nonnegative. -/
theorem rationalMeasureOpt_nonneg :
    0 ≤ rationalMeasureOpt T X X₀ K ζ φ U A b :=
  Real.sSup_nonneg fun _ hp ↦ (rationalMeasureSet_subset_Icc T X X₀ K ζ φ U A b hp).1

/-- The real-valued optimum of the rational measure program is at most `1`. -/
theorem rationalMeasureOpt_le_one :
    rationalMeasureOpt T X X₀ K ζ φ U A b ≤ 1 :=
  Real.sSup_le (fun _ hp ↦ (rationalMeasureSet_subset_Icc T X X₀ K ζ φ U A b hp).2) zero_le_one

/-- The `EReal`-valued optimum of the rational measure program is at most `1`. -/
theorem rationalMeasureOptEReal_le_one :
    rationalMeasureOptEReal T X X₀ K ζ φ U A b ≤ 1 := by
  refine sSup_le ?_
  rintro _ ⟨p, hp, rfl⟩
  exact EReal.coe_le_coe_iff.mpr (rationalMeasureSet_subset_Icc T X X₀ K ζ φ U A b hp).2

end RationalMeasureProps

/-- When feasible, `rationalMeasureOptEReal` equals the coercion of `rationalMeasureOpt`. -/
theorem rationalMeasureOptEReal_eq_coe {n : ℕ} {T : ℝ} {X X₀ K : Set (StateSpace n)}
    {ζ : ℝ × StateSpace n × ℝ → StateSpace n} {φ : MvPolynomial (Fin (n + 2)) ℝ}
    {U : Set ℝ} {A : Finset (Fin n →₀ ℕ)} {b : (Fin n →₀ ℕ) → ℝ}
    (hne : (rationalMeasureSet T X X₀ K ζ φ U A b).Nonempty) :
    rationalMeasureOptEReal T X X₀ K ζ φ U A b =
      (rationalMeasureOpt T X X₀ K ζ φ U A b : EReal) := by
  refine le_antisymm ?_ ?_
  · refine sSup_le ?_
    rintro _ ⟨p, hp, rfl⟩
    exact EReal.coe_le_coe_iff.mpr
      (le_csSup (rationalMeasureSet_bddAbove T X X₀ K ζ φ U A b) hp)
  · obtain ⟨p₀, hp₀⟩ := hne
    have hbot : rationalMeasureOptEReal T X X₀ K ζ φ U A b ≠ ⊥ := by
      have hle : (p₀ : EReal) ≤ rationalMeasureOptEReal T X X₀ K ζ φ U A b :=
        le_sSup ⟨p₀, hp₀, rfl⟩
      exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot p₀) hle
    have htop : rationalMeasureOptEReal T X X₀ K ζ φ U A b ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top 1)
        (rationalMeasureOptEReal_le_one T X X₀ K ζ φ U A b)
    rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff]
    refine csSup_le ⟨p₀, hp₀⟩ fun p hp ↦ ?_
    rw [← EReal.coe_le_coe_iff, EReal.coe_toReal htop hbot]
    exact le_sSup ⟨p, hp, rfl⟩

/-- Lift a space-time measure `μ` on `[0, T] × X` along `(t, x) ↦ (t, x, liftU (t, x))` to a
measure on `[0, T] × X × U`. -/
def liftOccupationMeasure {n : ℕ} (liftU : ℝ × StateSpace n → ℝ)
    (μ : Measure (ℝ × StateSpace n)) : Measure (ℝ × StateSpace n × ℝ) :=
  μ.map (fun z ↦ (z.1, z.2, liftU z))

/-- Defining equality for `liftOccupationMeasure`. -/
theorem liftOccupationMeasure_def {n : ℕ} (liftU : ℝ × StateSpace n → ℝ)
    (μ : Measure (ℝ × StateSpace n)) :
    liftOccupationMeasure liftU μ = μ.map (fun z ↦ (z.1, z.2, liftU z)) := rfl

private lemma aemeasurable_liftMap {n : ℕ} {T : ℝ} {X : Set (StateSpace n)}
    {liftU : ℝ × StateSpace n → ℝ} (hlift : ContinuousOn liftU (Icc 0 T ×ˢ X))
    {μ : Measure (ℝ × StateSpace n)} (hμ : SupportedOn (Icc 0 T ×ˢ X) μ)
    (hX : IsClosed X) :
    AEMeasurable (fun z : ℝ × StateSpace n ↦ (z.1, z.2, liftU z)) μ := by
  have hclosed : IsClosed (Icc 0 T ×ˢ X) := isClosed_Icc.prod hX
  let uExt : ℝ × StateSpace n → ℝ := (Icc 0 T ×ˢ X).indicator liftU
  have huExt_meas : Measurable uExt := by
    refine measurable_of_isOpen fun W hW ↦ ?_
    have hopen : IsOpen (((Icc 0 T ×ˢ X).domRestrict liftU) ⁻¹' W) :=
      hW.preimage (continuousOn_iff_continuous_domRestrict.mp hlift)
    rw [isOpen_induced_iff] at hopen
    obtain ⟨V, hV_open, hV_eq⟩ := hopen
    have hpre : uExt ⁻¹' W =
        ((Icc 0 T ×ˢ X) ∩ V) ∪
          ((Icc 0 T ×ˢ X)ᶜ ∩ ((fun _ : ℝ × StateSpace n ↦ (0 : ℝ)) ⁻¹' W)) := by
      ext z
      by_cases hz : z ∈ Icc 0 T ×ˢ X
      · have hzV : z ∈ V ↔ liftU z ∈ W := Set.ext_iff.mp hV_eq ⟨z, hz⟩
        simp [uExt, hz, hzV]
      · simp [uExt, hz]
    rw [hpre]
    exact (hclosed.measurableSet.inter hV_open.measurableSet).union
      (hclosed.measurableSet.compl.inter (measurable_const hW.measurableSet))
  let ψ : ℝ × StateSpace n → ℝ × StateSpace n × ℝ := fun z ↦ (z.1, z.2, uExt z)
  have hψ_meas : Measurable ψ := measurable_fst.prodMk (measurable_snd.prodMk huExt_meas)
  refine ⟨ψ, hψ_meas, ?_⟩
  filter_upwards [ae_iff.mpr hμ.2] with z hz
  simp [ψ, uExt, hz]

section RationalLiftTransport

variable {n : ℕ} {T : ℝ} {X X₀ K : Set (StateSpace n)} {U : Set ℝ}
  {f : ℝ → StateSpace n → StateSpace n} {ζ : ℝ × StateSpace n × ℝ → StateSpace n}
  {φ : MvPolynomial (Fin (n + 2)) ℝ} {liftU : ℝ × StateSpace n → ℝ}

/-- Pushing forward a measure `μ` supported on `[0, T] × X` along `liftU` yields a measure
supported on `manifoldLocus T X U φ` under `IsRationalLift`. -/
theorem supportedOn_liftOccupationMeasure (hX : IsClosed X) (hU : IsClosed U)
    (hlift : IsRationalLift T X U f ζ φ liftU)
    {μ : Measure (ℝ × StateSpace n)} (hμ : SupportedOn (Icc 0 T ×ˢ X) μ) :
    SupportedOn (manifoldLocus T X U φ) (liftOccupationMeasure liftU μ) := by
  rw [liftOccupationMeasure_def]
  refine supportedOn_map hμ (aemeasurable_liftMap hlift.1 hμ hX)
    (measurableSet_manifoldLocus T hX.measurableSet hU.measurableSet φ) ?_
  intro z hz
  exact ⟨hz.1, hz.2, hlift.2.1 z hz, (hlift.2.2 z hz).1⟩

/-- The lifted measure `liftOccupationMeasure liftU μ` satisfies `IsRationalWeakLiouville`
whenever `(μ₀, μ, μ_T)` satisfies `IsWeakLiouville`. -/
theorem isRationalWeakLiouville_liftOccupationMeasure (hX : IsCompact X) (hU : IsClosed U)
    (hζ_cont : ContinuousOn ζ (manifoldLocus T X U φ))
    (hlift : IsRationalLift T X U f ζ φ liftU)
    {μ₀ : Measure (StateSpace n)} {μ μ_T : Measure (ℝ × StateSpace n)}
    (hμ : SupportedOn (Icc 0 T ×ˢ X) μ) (hliouv : IsWeakLiouville T X f μ₀ μ μ_T) :
    IsRationalWeakLiouville ζ μ₀ (liftOccupationMeasure liftU μ) μ_T := by
  intro v hv
  have hsupp_lifted : SupportedOn (manifoldLocus T X U φ) (liftOccupationMeasure liftU μ) :=
    supportedOn_liftOccupationMeasure hX.isClosed hU hlift hμ
  have hlie_cont : ContinuousOn (lieDerivLifted ζ v) (manifoldLocus T X U φ) :=
    continuousOn_lieDerivLifted isOpen_univ hv.contDiffOn (mapsTo_univ _ _) hζ_cont
  have hlie_aesm :
      AEStronglyMeasurable (lieDerivLifted ζ v) (liftOccupationMeasure liftU μ) := by
    have hK_meas : MeasurableSet (manifoldLocus T X U φ) :=
      measurableSet_manifoldLocus T hX.isClosed.measurableSet hU.measurableSet φ
    let g_ind : ℝ × StateSpace n × ℝ → ℝ := (manifoldLocus T X U φ).indicator (lieDerivLifted ζ v)
    have hg_meas : Measurable g_ind := by
      refine measurable_of_isOpen fun W hW ↦ ?_
      have hopen : IsOpen (((manifoldLocus T X U φ).domRestrict (lieDerivLifted ζ v)) ⁻¹' W) :=
        hW.preimage (continuousOn_iff_continuous_domRestrict.mp hlie_cont)
      rw [isOpen_induced_iff] at hopen
      obtain ⟨V, hV_open, hV_eq⟩ := hopen
      have hpre : g_ind ⁻¹' W =
          ((manifoldLocus T X U φ) ∩ V) ∪
            ((manifoldLocus T X U φ)ᶜ ∩
              ((fun _ : ℝ × StateSpace n × ℝ ↦ (0 : ℝ)) ⁻¹' W)) := by
        ext w
        by_cases hw : w ∈ manifoldLocus T X U φ
        · have hwV : w ∈ V ↔ lieDerivLifted ζ v w ∈ W := Set.ext_iff.mp hV_eq ⟨w, hw⟩
          simp [g_ind, hw, hwV]
        · simp [g_ind, hw]
      rw [hpre]
      exact (hK_meas.inter hV_open.measurableSet).union
        (hK_meas.compl.inter (measurable_const hW.measurableSet))
    refine ⟨g_ind, hg_meas.stronglyMeasurable, ?_⟩
    filter_upwards [ae_iff.mpr hsupp_lifted.2] with w hw
    simp [g_ind, hw]
  have hint_map :
      ∫ w, lieDerivLifted ζ v w ∂(liftOccupationMeasure liftU μ) =
        ∫ z, lieDerivLifted ζ v (z.1, z.2, liftU z) ∂μ := by
    rw [liftOccupationMeasure_def]
    exact MeasureTheory.integral_map (aemeasurable_liftMap hlift.1 hμ hX.isClosed) hlie_aesm
  have hint_eq :
      ∫ z, lieDerivLifted ζ v (z.1, z.2, liftU z) ∂μ = ∫ z, lieDeriv f v z.1 z.2 ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_iff.mpr hμ.2] with z hz
    exact lieDerivLifted_eq_lieDeriv (hlift.2.2 z hz).2
  rw [hint_map, hint_eq]
  exact hliouv v hv

/-- Every feasible tuple of the standard measure program lifts to a feasible tuple of the rational
measure program with the same objective value. -/
theorem feasible_rational_of_measureProgram (hX : IsCompact X) (hU : IsClosed U)
    (hζ_cont : ContinuousOn ζ (manifoldLocus T X U φ))
    (hlift : IsRationalLift T X U f ζ φ liftU)
    {A : Finset (Fin n →₀ ℕ)} {b : (Fin n →₀ ℕ) → ℝ}
    {μ₀ : Measure (StateSpace n)} {μ μ_T : Measure (ℝ × StateSpace n)}
    {μ_a : Measure (StateSpace n)}
    (hfeas : IsMeasureProgramFeasible T X X₀ K f A b μ₀ μ μ_T μ_a) :
    IsRationalMeasureFeasible T X X₀ K ζ φ U A b μ₀ (liftOccupationMeasure liftU μ) μ_T μ_a :=
  ⟨hfeas.1, supportedOn_liftOccupationMeasure hX.isClosed hU hlift hfeas.2.1,
    hfeas.2.2.1, hfeas.2.2.2.1,
    isRationalWeakLiouville_liftOccupationMeasure hX hU hζ_cont hlift hfeas.2.1 hfeas.2.2.2.2.1,
    hfeas.2.2.2.2.2⟩

/-- `measureProgramSet` is contained in `rationalMeasureSet` under `IsRationalLift`. -/
theorem measureProgramSet_subset_rationalMeasureSet (hX : IsCompact X) (hU : IsClosed U)
    (hζ_cont : ContinuousOn ζ (manifoldLocus T X U φ))
    (hlift : IsRationalLift T X U f ζ φ liftU)
    (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    measureProgramSet T X X₀ K f A b ⊆ rationalMeasureSet T X X₀ K ζ φ U A b := by
  rintro p ⟨μ₀, μ, μ_T, μ_a, hfeas, rfl⟩
  exact ⟨μ₀, liftOccupationMeasure liftU μ, μ_T, μ_a,
    feasible_rational_of_measureProgram hX hU hζ_cont hlift hfeas, rfl⟩

/-- The rational measure program dominates the standard measure program under `IsRationalLift`. -/
theorem measureProgramOpt_le_rationalMeasureOpt (hX : IsCompact X) (hU : IsClosed U)
    (hζ_cont : ContinuousOn ζ (manifoldLocus T X U φ))
    (hlift : IsRationalLift T X U f ζ φ liftU)
    (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    measureProgramOpt T X X₀ K f A b ≤ rationalMeasureOpt T X X₀ K ζ φ U A b := by
  refine Real.sSup_le (fun p hp ↦ ?_) (rationalMeasureOpt_nonneg T X X₀ K ζ φ U A b)
  exact le_csSup (rationalMeasureSet_bddAbove T X X₀ K ζ φ U A b)
    (measureProgramSet_subset_rationalMeasureSet hX hU hζ_cont hlift A b hp)

/-- The `EReal`-valued rational measure program dominates `measureProgramOptEReal`. -/
theorem measureProgramOptEReal_le_rationalMeasureOptEReal (hX : IsCompact X) (hU : IsClosed U)
    (hζ_cont : ContinuousOn ζ (manifoldLocus T X U φ))
    (hlift : IsRationalLift T X U f ζ φ liftU)
    (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    measureProgramOptEReal T X X₀ K f A b ≤ rationalMeasureOptEReal T X X₀ K ζ φ U A b := by
  refine sSup_le ?_
  rintro _ ⟨p, hp, rfl⟩
  exact le_sSup ⟨p, measureProgramSet_subset_rationalMeasureSet hX hU hζ_cont hlift A b hp, rfl⟩

/-- Every feasible fixed-time pair `(μ₀, τ)` for the rational ODE lifts to a feasible tuple in
`IsRationalMeasureFeasible` with objective value `μ₀.real {x₀ | trajectory T X f x₀ τ ∈ K}`. -/
theorem feasible_rational_of_fixedTime {τ : ℝ} (hT : 0 ≤ T) (hX : IsCompact X) (hU : IsClosed U)
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (hinv : IsInvariantOn T X X₀ f) (hK : MeasurableSet K)
    (hζ_cont : ContinuousOn ζ (manifoldLocus T X U φ))
    (hlift : IsRationalLift T X U f ζ φ liftU)
    {A : Finset (Fin n →₀ ℕ)} {b : (Fin n →₀ ℕ) → ℝ}
    {μ₀ : Measure (StateSpace n)} (hμ₀ : IsFeasibleInitMeasure X₀ A b μ₀)
    (hτ : τ ∈ Icc 0 T) :
    IsRationalMeasureFeasible T X X₀ K ζ φ U A b μ₀
      (liftOccupationMeasure liftU (occupationMeasureUpTo T τ X f μ₀))
      (terminalMeasureAt T τ X f μ₀)
      ((projX (terminalMeasureAt T τ X f μ₀)).restrict K) ∧
      ((projX (terminalMeasureAt T τ X f μ₀)).restrict K).real Set.univ =
        μ₀.real {x₀ | trajectory T X f x₀ τ ∈ K} := by
  obtain ⟨hfeas, hobj⟩ := feasible_of_fixedTime hT hX hf hinv hK hμ₀ hτ
  exact ⟨feasible_rational_of_measureProgram hX hU hζ_cont hlift hfeas, hobj⟩

/-- Every achievable fixed-time unsafe probability belongs to `rationalMeasureSet`. -/
theorem worstCaseFixedTimeSet_subset_rationalMeasureSet (hT : 0 ≤ T) (hX : IsCompact X)
    (hU : IsClosed U) (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (hinv : IsInvariantOn T X X₀ f)
    (hK : MeasurableSet K) (hζ_cont : ContinuousOn ζ (manifoldLocus T X U φ))
    (hlift : IsRationalLift T X U f ζ φ liftU)
    (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    worstCaseFixedTimeSet T X X₀ K f A b ⊆ rationalMeasureSet T X X₀ K ζ φ U A b :=
  (worstCaseFixedTimeSet_subset_measureProgramSet hT hX hf hinv hK).trans
    (measureProgramSet_subset_rationalMeasureSet hX hU hζ_cont hlift A b)

/-- **Appendix C Theorem**: the lifted rational measure program provides a valid upper bound on
the worst-case fixed-time unsafe probability of Problem 1. -/
theorem worstCaseFixedTimeProb_le_rationalMeasureOpt (hT : 0 ≤ T) (hX : IsCompact X)
    (hU : IsClosed U) (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (hinv : IsInvariantOn T X X₀ f)
    (hK : MeasurableSet K) (hζ_cont : ContinuousOn ζ (manifoldLocus T X U φ))
    (hlift : IsRationalLift T X U f ζ φ liftU)
    (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    worstCaseFixedTimeProb T X X₀ K f A b ≤ rationalMeasureOpt T X X₀ K ζ φ U A b :=
  (worstCaseFixedTimeProb_le_measureProgramOpt hT hX hf hinv hK A b).trans
    (measureProgramOpt_le_rationalMeasureOpt hX hU hζ_cont hlift A b)

/-- `EReal`-valued Appendix C upper bound on the worst-case fixed-time unsafe probability. -/
theorem worstCaseFixedTimeProbEReal_le_rationalMeasureOptEReal (hT : 0 ≤ T) (hX : IsCompact X)
    (hU : IsClosed U) (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (hinv : IsInvariantOn T X X₀ f)
    (hK : MeasurableSet K) (hζ_cont : ContinuousOn ζ (manifoldLocus T X U φ))
    (hlift : IsRationalLift T X U f ζ φ liftU)
    (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    worstCaseFixedTimeProbEReal T X X₀ K f A b ≤
      rationalMeasureOptEReal T X X₀ K ζ φ U A b :=
  (worstCaseFixedTimeProbEReal_le_measureProgramOptEReal hT hX hf hinv hK A b).trans
    (measureProgramOptEReal_le_rationalMeasureOptEReal hX hU hζ_cont hlift A b)

end RationalLiftTransport

/-- Under Assumptions 1 and 5, a polynomial quotient system `f = p / q` admits a compact `U` and
canonical lift `(ζ, φ, U)` whose rational measure program bounds Problem 1 from above. -/
theorem worstCaseFixedTimeProb_le_rationalMeasureOpt_of_quotient {n : ℕ} {T : ℝ}
    (hT : 0 ≤ T) {X X₀ K : Set (StateSpace n)} (hX : IsCompact X)
    (pPoly : Fin n → MvPolynomial (Fin (n + 1)) ℝ) (qPoly : MvPolynomial (Fin (n + 1)) ℝ)
    (hq : HasConstantStrictSignOn (Icc 0 T ×ˢ X) (evalXT qPoly))
    (hinv : IsInvariantOn T X X₀
      (fun t x ↦ (evalXT qPoly (t, x))⁻¹ • WithLp.toLp 2 fun i ↦ evalXT (pPoly i) (t, x)))
    (hK : MeasurableSet K) (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    let f : ℝ → StateSpace n → StateSpace n := fun t x ↦
      (evalXT qPoly (t, x))⁻¹ • WithLp.toLp 2 fun i ↦ evalXT (pPoly i) (t, x)
    let φ : MvPolynomial (Fin (n + 2)) ℝ :=
      liftXTPoly n qPoly * MvPolynomial.X (Fin.castSucc (Fin.last n)) - 1
    let ζPoly : Fin n → MvPolynomial (Fin (n + 2)) ℝ := fun i ↦
      MvPolynomial.X (Fin.castSucc (Fin.last n)) * liftXTPoly n (pPoly i)
    let ζ : ℝ × StateSpace n × ℝ → StateSpace n := fun z ↦
      WithLp.toLp 2 fun i ↦ evalXUT (ζPoly i) z
    ∃ U : Set ℝ, IsCompact U ∧
      worstCaseFixedTimeProb T X X₀ K f A b ≤ rationalMeasureOpt T X X₀ K ζ φ U A b := by
  intro f φ ζPoly ζ
  obtain ⟨M, _, hU_cpt, hlift, hf_sm⟩ := exists_rationalLift_of_quotient hX pPoly qPoly hq
  have hζ_cont : Continuous ζ :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp
      (continuous_pi fun i ↦ continuous_evalXUT (ζPoly i))
  refine ⟨Metric.closedBall 0 M, hU_cpt, ?_⟩
  exact worstCaseFixedTimeProb_le_rationalMeasureOpt hT hX hU_cpt.isClosed hf_sm hinv hK
    hζ_cont.continuousOn hlift A b

end

end Papers.arxiv_2608_20121
