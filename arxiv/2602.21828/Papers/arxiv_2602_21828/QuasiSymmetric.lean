module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ariel Avital, Aryeh Kontorovich, George
   Salafatinos, "TV over Bernoulli products: the small parameter regime", arXiv:2602.21828 (v1),
   https://arxiv.org/abs/2602.21828v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Percolation.BernoulliProduct
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import Mathlib.Analysis.Normed.Lp.PiLp

import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
import PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation

/-!
# Quasi-Symmetric Bernoulli Product Pairs and the Euclidean Total-Variation Bound

This module formalizes the Euclidean $\ell_2$ upper bound on the total variation distance between
$n$-fold inhomogeneous Bernoulli product measures whose parameter vectors straddle $1/2$ in each
coordinate (quasi-symmetric pairs), proved in Lean with standard axioms.

For scalar parameters $u, v \in [0, 1]$, the pair $(u, v)$ is quasi-symmetric when $u$ and $v$ lie
on opposite sides of $1/2$ (weakly), generalizing exact reflection symmetry $v = 1 - u$. Combining
the Bhattacharyya–Hellinger upper bound on finite-space total variation with multiplicative
tensorization of Hellinger affinity across independent Bernoulli coordinates and the scalar bound
$1 - b(p, q)^2 \le 2 (p - q)^2$ for $p \ge 1/2 \ge q$ yields
$$
  \mathrm{TV}(\mathrm{Ber}(\mathbf{p}), \mathrm{Ber}(\mathbf{q}))
  \le \sqrt{2}\,\|\mathbf{p} - \mathbf{q}\|_2
$$
for all quasi-symmetric parameter profiles $\mathbf{p}, \mathbf{q} \in [0, 1]^n$. We also formalize
the two-coordinate benchmark $\mathbf{p} = (1, 1)$, $\mathbf{q} = (1/2, 1/2)$ showing that any
dimension-free constant $C$ in $\mathrm{TV} \le C \|\mathbf{p} - \mathbf{q}\|_2$ over
quasi-symmetric pairs satisfies $3 / \sqrt{8} \le C$, together with tiny-regime counterexamples
$p_i = 1 / n^2$, $q_i = 0$ demonstrating that no dimension-free $\ell_2$ upper bound holds on
$[0, 1]^n$ once quasi-symmetry is dropped.

## Main declarations

- `Papers.arxiv_2602_21828.IsQuasiSymmetricScalar`,
  `Papers.arxiv_2602_21828.IsQuasiSymmetric`: scalar and coordinatewise quasi-symmetry predicates
  around $1/2$ on `unitInterval` and `Fin n → unitInterval`, together with symmetry and reflection
  invariance (`isQuasiSymmetricScalar_symm_unitInterval`, `isQuasiSymmetricScalar_symm_right`,
  `isQuasiSymmetric_symm_unitInterval`, `isQuasiSymmetric_symm_right`).
- `Papers.arxiv_2602_21828.probTvDist_le_sqrt_one_sub_sq_sum_sqrt`: finite-space Bhattacharyya
  upper bound $\mathrm{TV}(P, Q) \le \sqrt{1 - (\sum_\omega \sqrt{P(\omega) Q(\omega)})^2}$.
- `Papers.arxiv_2602_21828.bernoulliAffinity`,
  `Papers.arxiv_2602_21828.one_sub_sq_bernoulliAffinity_eq`,
  `Papers.arxiv_2602_21828.one_sub_sq_bernoulliAffinity_eq_div`,
  `Papers.arxiv_2602_21828.one_sub_sq_bernoulliAffinity_le`,
  `Papers.arxiv_2602_21828.IsQuasiSymmetricScalar.one_sub_sq_bernoulliAffinity_le`: scalar
  Bernoulli Bhattacharyya affinity $b(p, q) = \sqrt{p q} + \sqrt{(1 - p)(1 - q)}$, algebraic
  identities for $1 - b(p, q)^2$, and the quadratic bound $1 - b(p, q)^2 \le 2 (p - q)^2$.
- `Papers.arxiv_2602_21828.sum_sqrt_bernoulliProdMeasure_eq_prod`,
  `Papers.arxiv_2602_21828.sum_sqrt_bernoulliProdMeasure_eq_prod_bernoulliAffinity`: exact
  tensorization of the Bhattacharyya sum for `bernoulliProdMeasure` on `Fin n → Bool`.
- `Papers.arxiv_2602_21828.probTvDist_bernoulliProdMeasure_le_sqrt_two_mul_l2`,
  `Papers.arxiv_2602_21828.probTvDist_bernoulliProdMeasure_le_sqrt_two_mul_sqrt_sum`: the
  quasi-symmetric Euclidean $\ell_2$ bound on total variation distance.
- `Papers.arxiv_2602_21828.quasiSymmetric_constant_lower_bound_fin2`,
  `Papers.arxiv_2602_21828.three_div_sqrt_eight_le_of_quasiSymmetric_l2_bound`,
  `Papers.arxiv_2602_21828.probTvDist_gt_sqrt_two_mul_l2_of_tiny_regime`,
  `Papers.arxiv_2602_21828.exists_not_isQuasiSymmetric_probTvDist_gt_mul_l2`,
  `Papers.arxiv_2602_21828.exists_quasiSymmetric_nontrivial_witness`: lower bound
  $3 / \sqrt{8}$ on the optimal universal constant, failure of dimension-free $\ell_2$ bounds
  without quasi-symmetry, and a strictly interior $n = 3$ non-vacuity witness.

## Source correspondence

In `arxiv.tex` (`arXiv:2602.21828v1`, Appendix A):
- Definition A.1 (Quasi-symmetric pairs): `IsQuasiSymmetricScalar`, `isQuasiSymmetricScalar_def`,
  `isQuasiSymmetricScalar_iff`, `IsQuasiSymmetricScalar.symm`, `isQuasiSymmetricScalar_comm`,
  `isQuasiSymmetricScalar_symm_unitInterval`, `isQuasiSymmetricScalar_symm_right`,
  `isQuasiSymmetricScalar_symm_left`, `IsQuasiSymmetric`, `isQuasiSymmetric_def`,
  `isQuasiSymmetric_iff`, `IsQuasiSymmetric.symm`, `isQuasiSymmetric_comm`,
  `isQuasiSymmetric_symm_unitInterval`, `isQuasiSymmetric_symm_right`.
- Theorem A.2: `probTvDist_bernoulliProdMeasure_le_sqrt_two_mul_l2`,
  `probTvDist_bernoulliProdMeasure_le_sqrt_two_mul_sqrt_sum`.
- Remark following `\label{thm:sqrt2}`: `quasiSymmetric_constant_lower_bound_fin2`,
  `three_div_sqrt_eight_le_of_quasiSymmetric_l2_bound`,
  `probTvDist_gt_sqrt_two_mul_l2_of_tiny_regime`,
  `exists_not_isQuasiSymmetric_probTvDist_gt_mul_l2`.
- Lemma A.3: `probTvDist_le_sqrt_one_sub_sq_sum_sqrt`.
- Lemma A.4: `sum_sqrt_bernoulliProdMeasure_eq_prod`,
  `sum_sqrt_bernoulliProdMeasure_eq_prod_bernoulliAffinity`.
- Lemma A.5 (`\label{lem:1d}`, `\eqref{eq:identity}`, `\eqref{eq:frac}`): `bernoulliAffinity`,
  `bernoulliAffinity_def`, `bernoulliAffinity_nonneg`, `bernoulliAffinity_comm`,
  `bernoulliAffinity_self`, `bernoulliAffinity_symm_unitInterval`,
  `one_sub_sq_bernoulliAffinity_eq`, `one_sub_sq_bernoulliAffinity_eq_div`,
  `bernoulliAffinity_le_one`, `one_sub_sq_bernoulliAffinity_le`,
  `IsQuasiSymmetricScalar.one_sub_sq_bernoulliAffinity_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_21828

open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped BigOperators

/-! ### Quasi-symmetric scalar and vector parameter pairs -/

section QuasiSymmetricDefs

/-- A pair $(u, v) \in [0, 1]^2$ is quasi-symmetric if $u$ and $v$ lie on opposite sides of
$1 / 2$, i.e., either $u \le 1 / 2 \le v$ or $v \le 1 / 2 \le u$. -/
def IsQuasiSymmetricScalar (u v : unitInterval) : Prop :=
  ((u : ℝ) ≤ 1 / 2 ∧ 1 / 2 ≤ (v : ℝ)) ∨ ((v : ℝ) ≤ 1 / 2 ∧ 1 / 2 ≤ (u : ℝ))

/-- Definitional expansion of `IsQuasiSymmetricScalar`. -/
theorem isQuasiSymmetricScalar_def (u v : unitInterval) :
    IsQuasiSymmetricScalar u v =
      (((u : ℝ) ≤ 1 / 2 ∧ 1 / 2 ≤ (v : ℝ)) ∨ ((v : ℝ) ≤ 1 / 2 ∧ 1 / 2 ≤ (u : ℝ))) := by rfl

/-- Characterization of scalar quasi-symmetry by straddling $1 / 2$. -/
@[simp, grind =]
theorem isQuasiSymmetricScalar_iff {u v : unitInterval} :
    IsQuasiSymmetricScalar u v ↔
      ((u : ℝ) ≤ 1 / 2 ∧ 1 / 2 ≤ (v : ℝ)) ∨ ((v : ℝ) ≤ 1 / 2 ∧ 1 / 2 ≤ (u : ℝ)) := by rfl

/-- Scalar quasi-symmetry is symmetric in its two arguments. -/
theorem IsQuasiSymmetricScalar.symm {u v : unitInterval} (h : IsQuasiSymmetricScalar u v) :
    IsQuasiSymmetricScalar v u :=
  Or.symm h

/-- Commutativity of scalar quasi-symmetry. -/
theorem isQuasiSymmetricScalar_comm {u v : unitInterval} :
    IsQuasiSymmetricScalar u v ↔ IsQuasiSymmetricScalar v u :=
  ⟨IsQuasiSymmetricScalar.symm, IsQuasiSymmetricScalar.symm⟩

/-- Scalar quasi-symmetry is invariant under simultaneous reflection $x \mapsto 1 - x$ about
$1 / 2$. -/
theorem isQuasiSymmetricScalar_symm_unitInterval {u v : unitInterval} :
    IsQuasiSymmetricScalar (unitInterval.symm u) (unitInterval.symm v) ↔
      IsQuasiSymmetricScalar u v := by
  simp only [isQuasiSymmetricScalar_iff, unitInterval.coe_symm_eq]
  constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact Or.inr ⟨by linarith, by linarith⟩
  · exact Or.inl ⟨by linarith, by linarith⟩
  · exact Or.inr ⟨by linarith, by linarith⟩
  · exact Or.inl ⟨by linarith, by linarith⟩

/-- Every symmetric pair $(u, 1 - u)$ with $u \in [0, 1]$ is quasi-symmetric. -/
theorem isQuasiSymmetricScalar_symm_right (u : unitInterval) :
    IsQuasiSymmetricScalar u (unitInterval.symm u) := by
  rw [isQuasiSymmetricScalar_iff, unitInterval.coe_symm_eq]
  rcases le_total (u : ℝ) (1 / 2) with hu | hu
  · exact Or.inl ⟨hu, by linarith⟩
  · exact Or.inr ⟨by linarith, hu⟩

/-- Every reflected symmetric pair $(1 - u, u)$ with $u \in [0, 1]$ is quasi-symmetric. -/
theorem isQuasiSymmetricScalar_symm_left (u : unitInterval) :
    IsQuasiSymmetricScalar (unitInterval.symm u) u :=
  (isQuasiSymmetricScalar_symm_right u).symm

/-- Parameter profiles $p, q : \mathrm{Fin}\,n \to [0, 1]$ are quasi-symmetric if every coordinate
pair $(p_i, q_i)$ is quasi-symmetric. -/
def IsQuasiSymmetric {n : ℕ} (p q : Fin n → unitInterval) : Prop :=
  ∀ i : Fin n, IsQuasiSymmetricScalar (p i) (q i)

/-- Definitional expansion of `IsQuasiSymmetric`. -/
theorem isQuasiSymmetric_def {n : ℕ} (p q : Fin n → unitInterval) :
    IsQuasiSymmetric p q = ∀ i : Fin n, IsQuasiSymmetricScalar (p i) (q i) := by rfl

/-- Coordinatewise characterization of `IsQuasiSymmetric`. -/
@[simp, grind =]
theorem isQuasiSymmetric_iff {n : ℕ} {p q : Fin n → unitInterval} :
    IsQuasiSymmetric p q ↔ ∀ i : Fin n, IsQuasiSymmetricScalar (p i) (q i) := by rfl

/-- Coordinatewise quasi-symmetry is symmetric in the two parameter profiles. -/
theorem IsQuasiSymmetric.symm {n : ℕ} {p q : Fin n → unitInterval} (h : IsQuasiSymmetric p q) :
    IsQuasiSymmetric q p :=
  fun i ↦ (h i).symm

/-- Commutativity of coordinatewise quasi-symmetry. -/
theorem isQuasiSymmetric_comm {n : ℕ} {p q : Fin n → unitInterval} :
    IsQuasiSymmetric p q ↔ IsQuasiSymmetric q p :=
  ⟨IsQuasiSymmetric.symm, IsQuasiSymmetric.symm⟩

/-- Coordinatewise quasi-symmetry is invariant under simultaneous reflection of all coordinates
about $1 / 2$. -/
theorem isQuasiSymmetric_symm_unitInterval {n : ℕ} {p q : Fin n → unitInterval} :
    IsQuasiSymmetric (fun i ↦ unitInterval.symm (p i)) (fun i ↦ unitInterval.symm (q i)) ↔
      IsQuasiSymmetric p q :=
  forall_congr' fun _ ↦ isQuasiSymmetricScalar_symm_unitInterval

/-- Every symmetric parameter profile pair $(\mathbf{p}, \mathbf{1} - \mathbf{p})$ is
quasi-symmetric. -/
theorem isQuasiSymmetric_symm_right {n : ℕ} (p : Fin n → unitInterval) :
    IsQuasiSymmetric p (fun i ↦ unitInterval.symm (p i)) :=
  fun i ↦ isQuasiSymmetricScalar_symm_right (p i)

end QuasiSymmetricDefs

/-! ### Bhattacharyya total-variation bound and Bernoulli tensorization -/

section BhattacharyyaAndScalarBound

/-- For any probability measures $P, Q$ on a finite measurable space $\Omega$ with measurable
singletons, the normalized total variation distance satisfies
$\mathrm{TV}(P, Q) \le \sqrt{1 - (\sum_{\omega \in \Omega} \sqrt{P(\{\omega\}) Q(\{\omega\})})^2}$.
-/
theorem probTvDist_le_sqrt_one_sub_sq_sum_sqrt {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (P Q : Measure Ω) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] :
    probTvDist P Q ≤ √(1 - (∑ ω : Ω, √(P.real {ω} * Q.real {ω})) ^ 2) := by
  have hle := tvDist_sq_le_four_mul_one_sub_sq_hellingerAffinity P Q
  rw [hellingerAffinity_eq_sum_sqrt P Q] at hle
  have hsq : probTvDist P Q ^ 2 ≤ 1 - (∑ ω : Ω, √(P.real {ω} * Q.real {ω})) ^ 2 := by
    rw [probTvDist_def]
    linarith
  calc probTvDist P Q = √(probTvDist P Q ^ 2) := (Real.sqrt_sq (probTvDist_nonneg P Q)).symm
    _ ≤ √(1 - (∑ ω : Ω, √(P.real {ω} * Q.real {ω})) ^ 2) := Real.sqrt_le_sqrt hsq

/-- Scalar Bernoulli Bhattacharyya affinity
$b(p, q) = \sqrt{p q} + \sqrt{(1 - p)(1 - q)}$ for $p, q \in [0, 1]$. -/
noncomputable def bernoulliAffinity (p q : unitInterval) : ℝ :=
  √((p : ℝ) * (q : ℝ)) + √((1 - (p : ℝ)) * (1 - (q : ℝ)))

/-- Definitional expansion of `bernoulliAffinity`. -/
theorem bernoulliAffinity_def (p q : unitInterval) :
    bernoulliAffinity p q = √((p : ℝ) * (q : ℝ)) + √((1 - (p : ℝ)) * (1 - (q : ℝ))) := by rfl

/-- Nonnegativity of the scalar Bernoulli Bhattacharyya affinity. -/
theorem bernoulliAffinity_nonneg (p q : unitInterval) : 0 ≤ bernoulliAffinity p q :=
  add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Symmetry of the scalar Bernoulli Bhattacharyya affinity in its two parameters. -/
theorem bernoulliAffinity_comm (p q : unitInterval) :
    bernoulliAffinity p q = bernoulliAffinity q p := by
  simp only [bernoulliAffinity_def, mul_comm]

/-- The scalar Bernoulli Bhattacharyya affinity of any parameter with itself equals $1$. -/
@[simp, grind =]
theorem bernoulliAffinity_self (p : unitInterval) : bernoulliAffinity p p = 1 := by
  rw [bernoulliAffinity_def, Real.sqrt_mul_self (unitInterval.nonneg p),
    Real.sqrt_mul_self (unitInterval.one_sub_nonneg p)]
  ring

/-- Reflection invariance $b(1 - p, 1 - q) = b(p, q)$ of the scalar Bernoulli Bhattacharyya
affinity. -/
theorem bernoulliAffinity_symm_unitInterval (p q : unitInterval) :
    bernoulliAffinity (unitInterval.symm p) (unitInterval.symm q) = bernoulliAffinity p q := by
  rw [bernoulliAffinity_def, bernoulliAffinity_def, unitInterval.coe_symm_eq,
    unitInterval.coe_symm_eq]
  have hp : 1 - (1 - (p : ℝ)) = (p : ℝ) := by ring
  have hq : 1 - (1 - (q : ℝ)) = (q : ℝ) := by ring
  rw [hp, hq, add_comm]

/-- Exact algebraic identity
$1 - b(p, q)^2 = (\sqrt{p (1 - q)} - \sqrt{q (1 - p)})^2$ for all $p, q \in [0, 1]$. -/
theorem one_sub_sq_bernoulliAffinity_eq (p q : unitInterval) :
    1 - bernoulliAffinity p q ^ 2 =
      (√((p : ℝ) * (1 - (q : ℝ))) - √((q : ℝ) * (1 - (p : ℝ)))) ^ 2 := by
  have hp0 : 0 ≤ (p : ℝ) := unitInterval.nonneg p
  have hq0 : 0 ≤ (q : ℝ) := unitInterval.nonneg q
  have hp1 : 0 ≤ 1 - (p : ℝ) := unitInterval.one_sub_nonneg p
  have hq1 : 0 ≤ 1 - (q : ℝ) := unitInterval.one_sub_nonneg q
  have hsqrt : √((p : ℝ) * (q : ℝ)) * √((1 - (p : ℝ)) * (1 - (q : ℝ))) =
      √((p : ℝ) * (1 - (q : ℝ))) * √((q : ℝ) * (1 - (p : ℝ))) := by
    rw [← Real.sqrt_mul (mul_nonneg hp0 hq0), ← Real.sqrt_mul (mul_nonneg hp0 hq1)]
    congr 1
    ring
  rw [bernoulliAffinity_def, add_sq, sub_sq, Real.sq_sqrt (mul_nonneg hp0 hq0),
    Real.sq_sqrt (mul_nonneg hp1 hq1), Real.sq_sqrt (mul_nonneg hp0 hq1),
    Real.sq_sqrt (mul_nonneg hq0 hp1), mul_assoc 2, mul_assoc 2, hsqrt]
  ring

private lemma one_sub_sq_bernoulliAffinity_mul_sq_add (p q : unitInterval) :
    (1 - bernoulliAffinity p q ^ 2) *
      (√((p : ℝ) * (1 - (q : ℝ))) + √((q : ℝ) * (1 - (p : ℝ)))) ^ 2 =
      ((p : ℝ) - (q : ℝ)) ^ 2 := by
  have hp0 : 0 ≤ (p : ℝ) := unitInterval.nonneg p
  have hq0 : 0 ≤ (q : ℝ) := unitInterval.nonneg q
  have hp1 : 0 ≤ 1 - (p : ℝ) := unitInterval.one_sub_nonneg p
  have hq1 : 0 ≤ 1 - (q : ℝ) := unitInterval.one_sub_nonneg q
  set A : ℝ := (p : ℝ) * (1 - (q : ℝ))
  set B : ℝ := (q : ℝ) * (1 - (p : ℝ))
  have hdiff : (√A - √B) * (√A + √B) = (p : ℝ) - (q : ℝ) := by
    calc (√A - √B) * (√A + √B) = √A ^ 2 - √B ^ 2 := by ring
      _ = A - B := by rw [Real.sq_sqrt (mul_nonneg hp0 hq1), Real.sq_sqrt (mul_nonneg hq0 hp1)]
      _ = (p : ℝ) - (q : ℝ) := by dsimp [A, B]; ring
  rw [one_sub_sq_bernoulliAffinity_eq, ← mul_pow, hdiff]

/-- Quotient representation
$1 - b(p, q)^2 = (p - q)^2 / (\sqrt{p (1 - q)} + \sqrt{q (1 - p)})^2$ whenever the denominator is
nonzero. -/
theorem one_sub_sq_bernoulliAffinity_eq_div {p q : unitInterval}
    (h : √((p : ℝ) * (1 - (q : ℝ))) + √((q : ℝ) * (1 - (p : ℝ))) ≠ 0) :
    1 - bernoulliAffinity p q ^ 2 =
      ((p : ℝ) - (q : ℝ)) ^ 2 /
        (√((p : ℝ) * (1 - (q : ℝ))) + √((q : ℝ) * (1 - (p : ℝ)))) ^ 2 := by
  rw [eq_div_iff (pow_ne_zero 2 h)]
  exact one_sub_sq_bernoulliAffinity_mul_sq_add p q

/-- The scalar Bernoulli Bhattacharyya affinity is bounded above by $1$. -/
theorem bernoulliAffinity_le_one (p q : unitInterval) : bernoulliAffinity p q ≤ 1 := by
  have h0 : 0 ≤ 1 - bernoulliAffinity p q ^ 2 := by
    rw [one_sub_sq_bernoulliAffinity_eq]
    exact sq_nonneg _
  nlinarith [bernoulliAffinity_nonneg p q]

/-- For $p, q \in [0, 1]$ satisfying $1 / 2 \le p$ and $q \le 1 / 2$, the scalar Bernoulli
Bhattacharyya affinity satisfies $1 - b(p, q)^2 \le 2 (p - q)^2$. -/
theorem one_sub_sq_bernoulliAffinity_le {p q : unitInterval}
    (hp : 1 / 2 ≤ (p : ℝ)) (hq : (q : ℝ) ≤ 1 / 2) :
    1 - bernoulliAffinity p q ^ 2 ≤ 2 * ((p : ℝ) - (q : ℝ)) ^ 2 := by
  have hp0 : 0 ≤ (p : ℝ) := unitInterval.nonneg p
  have hq0 : 0 ≤ (q : ℝ) := unitInterval.nonneg q
  have hp1 : 0 ≤ 1 - (p : ℝ) := unitInterval.one_sub_nonneg p
  have hq1 : 0 ≤ 1 - (q : ℝ) := unitInterval.one_sub_nonneg q
  set A : ℝ := (p : ℝ) * (1 - (q : ℝ))
  set B : ℝ := (q : ℝ) * (1 - (p : ℝ))
  have hAB : 1 / 2 ≤ A + B := by
    have hprod : 0 ≤ ((p : ℝ) - 1 / 2) * (1 - 2 * (q : ℝ)) :=
      mul_nonneg (by linarith) (by linarith)
    dsimp [A, B]
    linarith
  have hden : 1 / 2 ≤ (√A + √B) ^ 2 := by
    have hcross : 0 ≤ √A * √B := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hexp : (√A + √B) ^ 2 = A + B + 2 * (√A * √B) := by
      rw [add_sq, Real.sq_sqrt (mul_nonneg hp0 hq1), Real.sq_sqrt (mul_nonneg hq0 hp1)]
      ring
    linarith
  have hnonneg : 0 ≤ 1 - bernoulliAffinity p q ^ 2 := by
    rw [one_sub_sq_bernoulliAffinity_eq]
    exact sq_nonneg _
  have hmul : (1 - bernoulliAffinity p q ^ 2) * (1 / 2) ≤ ((p : ℝ) - (q : ℝ)) ^ 2 := by
    calc (1 - bernoulliAffinity p q ^ 2) * (1 / 2)
        ≤ (1 - bernoulliAffinity p q ^ 2) * (√A + √B) ^ 2 :=
          mul_le_mul_of_nonneg_left hden hnonneg
      _ = ((p : ℝ) - (q : ℝ)) ^ 2 := one_sub_sq_bernoulliAffinity_mul_sq_add p q
  linarith

/-- For any quasi-symmetric pair $(p, q) \in [0, 1]^2$, the scalar Bernoulli Bhattacharyya affinity
satisfies $1 - b(p, q)^2 \le 2 (p - q)^2$. -/
theorem IsQuasiSymmetricScalar.one_sub_sq_bernoulliAffinity_le {p q : unitInterval}
    (h : IsQuasiSymmetricScalar p q) :
    1 - bernoulliAffinity p q ^ 2 ≤ 2 * ((p : ℝ) - (q : ℝ)) ^ 2 := by
  rcases h with ⟨hp, hq⟩ | ⟨hq, hp⟩
  · rw [bernoulliAffinity_comm]
    calc 1 - bernoulliAffinity q p ^ 2 ≤ 2 * ((q : ℝ) - (p : ℝ)) ^ 2 :=
          Papers.arxiv_2602_21828.one_sub_sq_bernoulliAffinity_le hq hp
      _ = 2 * ((p : ℝ) - (q : ℝ)) ^ 2 := by ring
  · exact Papers.arxiv_2602_21828.one_sub_sq_bernoulliAffinity_le hp hq

/-- Tensorization of the Bhattacharyya sum across independent Bernoulli coordinates on
$\mathrm{Fin}\,n \to \mathrm{Bool}$:
$\sum_{x} \sqrt{P(\{x\}) Q(\{x\})} = \prod_{i=1}^n (\sqrt{p_i q_i} + \sqrt{(1 - p_i)(1 - q_i)})$.
-/
theorem sum_sqrt_bernoulliProdMeasure_eq_prod {n : ℕ} (p q : Fin n → unitInterval) :
    ∑ x : Fin n → Bool,
      √((bernoulliProdMeasure p).real {x} * (bernoulliProdMeasure q).real {x}) =
      ∏ i : Fin n, (√((p i : ℝ) * (q i : ℝ)) + √((1 - (p i : ℝ)) * (1 - (q i : ℝ)))) := by
  let f : Fin n → Bool → ℝ := fun i b ↦
    √((if b then (p i : ℝ) else 1 - (p i : ℝ)) * (if b then (q i : ℝ) else 1 - (q i : ℝ)))
  have hterm (x : Fin n → Bool) :
      √((bernoulliProdMeasure p).real {x} * (bernoulliProdMeasure q).real {x}) =
        ∏ i : Fin n, f i (x i) := by
    rw [bernoulliProdMeasure_real_singleton, bernoulliProdMeasure_real_singleton,
      ← Finset.prod_mul_distrib, Real.sqrt_prod]
    intro i _
    cases x i
    · exact mul_nonneg (unitInterval.one_sub_nonneg (p i)) (unitInterval.one_sub_nonneg (q i))
    · exact mul_nonneg (unitInterval.nonneg (p i)) (unitInterval.nonneg (q i))
  simp_rw [hterm, ← Fintype.prod_sum f]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_bool]
  dsimp [f]

/-- Tensorization of the Bhattacharyya sum for `bernoulliProdMeasure` written in terms of
`bernoulliAffinity`. -/
theorem sum_sqrt_bernoulliProdMeasure_eq_prod_bernoulliAffinity {n : ℕ}
    (p q : Fin n → unitInterval) :
    ∑ x : Fin n → Bool,
      √((bernoulliProdMeasure p).real {x} * (bernoulliProdMeasure q).real {x}) =
      ∏ i : Fin n, bernoulliAffinity (p i) (q i) := by
  rw [sum_sqrt_bernoulliProdMeasure_eq_prod]
  simp only [bernoulliAffinity_def]

end BhattacharyyaAndScalarBound

/-! ### Euclidean $\ell_2$ total-variation bound for quasi-symmetric pairs and sharpness -/

section MainTheoremAndSharpness

private lemma prod_bounds_and_one_sub_le_sum {ι : Type*} (s : Finset ι) {y : ι → ℝ}
    (hy0 : ∀ i ∈ s, 0 ≤ y i) (hy1 : ∀ i ∈ s, y i ≤ 1) :
    (0 ≤ ∏ i ∈ s, y i ∧ ∏ i ∈ s, y i ≤ 1) ∧ 1 - ∏ i ∈ s, y i ≤ ∑ i ∈ s, (1 - y i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.sum_cons]
    have ha0 : 0 ≤ y a := hy0 a (Finset.mem_cons_self a s)
    have ha1 : y a ≤ 1 := hy1 a (Finset.mem_cons_self a s)
    obtain ⟨⟨hp0, hp1⟩, hsum⟩ := ih (fun i hi ↦ hy0 i (Finset.mem_cons_of_mem hi))
      (fun i hi ↦ hy1 i (Finset.mem_cons_of_mem hi))
    exact ⟨⟨mul_nonneg ha0 hp0, by nlinarith⟩, by nlinarith⟩

private lemma norm_toLp_two_sub_eq_sqrt_sum {n : ℕ} (p q : Fin n → unitInterval) :
    ‖WithLp.toLp 2 (fun i : Fin n ↦ (p i : ℝ)) - WithLp.toLp 2 (fun i : Fin n ↦ (q i : ℝ))‖ =
      √(∑ i : Fin n, ((p i : ℝ) - (q i : ℝ)) ^ 2) := by
  rw [PiLp.norm_eq_of_L2]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ‖(p i : ℝ) - (q i : ℝ)‖ ^ 2 = ((p i : ℝ) - (q i : ℝ)) ^ 2
  rw [Real.norm_eq_abs, sq_abs]

/-- Coordinate-sum form of the Euclidean $\ell_2$ upper bound on total variation distance for
quasi-symmetric Bernoulli product measures:
$\mathrm{TV}(\mathrm{Ber}(\mathbf{p}), \mathrm{Ber}(\mathbf{q})) \le
\sqrt{2} \sqrt{\sum_{i=1}^n (p_i - q_i)^2}$. -/
theorem probTvDist_bernoulliProdMeasure_le_sqrt_two_mul_sqrt_sum {n : ℕ}
    {p q : Fin n → unitInterval} (h : IsQuasiSymmetric p q) :
    probTvDist (bernoulliProdMeasure p) (bernoulliProdMeasure q) ≤
      √2 * √(∑ i : Fin n, ((p i : ℝ) - (q i : ℝ)) ^ 2) := by
  have hbc := probTvDist_le_sqrt_one_sub_sq_sum_sqrt
    (bernoulliProdMeasure p) (bernoulliProdMeasure q)
  rw [sum_sqrt_bernoulliProdMeasure_eq_prod_bernoulliAffinity, ← Finset.prod_pow] at hbc
  have htele : 1 - ∏ i : Fin n, bernoulliAffinity (p i) (q i) ^ 2 ≤
      ∑ i : Fin n, (1 - bernoulliAffinity (p i) (q i) ^ 2) := by
    refine (prod_bounds_and_one_sub_le_sum Finset.univ (fun i _ ↦ sq_nonneg _) fun i _ ↦ ?_).2
    nlinarith [bernoulliAffinity_nonneg (p i) (q i), bernoulliAffinity_le_one (p i) (q i)]
  have hcoord : ∑ i : Fin n, (1 - bernoulliAffinity (p i) (q i) ^ 2) ≤
      2 * ∑ i : Fin n, ((p i : ℝ) - (q i : ℝ)) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ (h i).one_sub_sq_bernoulliAffinity_le
  calc probTvDist (bernoulliProdMeasure p) (bernoulliProdMeasure q)
      ≤ √(1 - ∏ i : Fin n, bernoulliAffinity (p i) (q i) ^ 2) := hbc
    _ ≤ √(2 * ∑ i : Fin n, ((p i : ℝ) - (q i : ℝ)) ^ 2) :=
        Real.sqrt_le_sqrt (htele.trans hcoord)
    _ = √2 * √(∑ i : Fin n, ((p i : ℝ) - (q i : ℝ)) ^ 2) :=
        Real.sqrt_mul (by norm_num) _

/-- If $\mathbf{p}, \mathbf{q} \in [0, 1]^n$ are quasi-symmetric, then the total variation distance
between their Bernoulli product measures satisfies
$\mathrm{TV}(\mathrm{Ber}(\mathbf{p}), \mathrm{Ber}(\mathbf{q})) \le
\sqrt{2}\,\|\mathbf{p} - \mathbf{q}\|_2$. -/
theorem probTvDist_bernoulliProdMeasure_le_sqrt_two_mul_l2 {n : ℕ}
    {p q : Fin n → unitInterval} (h : IsQuasiSymmetric p q) :
    probTvDist (bernoulliProdMeasure p) (bernoulliProdMeasure q) ≤
      √2 * ‖WithLp.toLp 2 (fun i : Fin n ↦ (p i : ℝ)) -
        WithLp.toLp 2 (fun i : Fin n ↦ (q i : ℝ))‖ := by
  rw [norm_toLp_two_sub_eq_sqrt_sum]
  exact probTvDist_bernoulliProdMeasure_le_sqrt_two_mul_sqrt_sum h

/-- Two-coordinate quasi-symmetric benchmark $\mathbf{p} = (1, 1)$ and $\mathbf{q} = (1/2, 1/2)$
achieving $\mathrm{TV}(\mathrm{Ber}(\mathbf{p}), \mathrm{Ber}(\mathbf{q})) =
(3 / \sqrt{8})\,\|\mathbf{p} - \mathbf{q}\|_2$ with $\|\mathbf{p} - \mathbf{q}\|_2 > 0$. -/
theorem quasiSymmetric_constant_lower_bound_fin2 :
    let p : Fin 2 → unitInterval := fun _ ↦ 1
    let q : Fin 2 → unitInterval := fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩
    IsQuasiSymmetric p q ∧
      0 < ‖WithLp.toLp 2 (fun i : Fin 2 ↦ (p i : ℝ)) -
        WithLp.toLp 2 (fun i : Fin 2 ↦ (q i : ℝ))‖ ∧
      probTvDist (bernoulliProdMeasure p) (bernoulliProdMeasure q) =
        (3 / √8) * ‖WithLp.toLp 2 (fun i : Fin 2 ↦ (p i : ℝ)) -
          WithLp.toLp 2 (fun i : Fin 2 ↦ (q i : ℝ))‖ := by
  intro p q
  have hqs : IsQuasiSymmetric p q := by
    intro _
    exact Or.inr ⟨by norm_num [q], by norm_num [p]⟩
  have hnorm : ‖WithLp.toLp 2 (fun i : Fin 2 ↦ (p i : ℝ)) -
      WithLp.toLp 2 (fun i : Fin 2 ↦ (q i : ℝ))‖ = √(1 / 2) := by
    rw [norm_toLp_two_sub_eq_sqrt_sum]
    congr 1
    rw [Fin.sum_univ_two]
    norm_num [p, q]
  have hpos : 0 < ‖WithLp.toLp 2 (fun i : Fin 2 ↦ (p i : ℝ)) -
      WithLp.toLp 2 (fun i : Fin 2 ↦ (q i : ℝ))‖ := by
    rw [hnorm]
    exact Real.sqrt_pos.mpr (by norm_num)
  have hdirac : bernoulliProdMeasure p = Measure.dirac (fun _ : Fin 2 ↦ true) := by
    rw [← bernoulliHomMeasure_def, bernoulliHomMeasure_one]
  have htv : probTvDist (bernoulliProdMeasure p) (bernoulliProdMeasure q) = 3 / 4 := by
    rw [hdirac, probTvDist_dirac_left, bernoulliProdMeasure_real_singleton, Fin.prod_univ_two]
    norm_num [q]
  refine ⟨hqs, hpos, ?_⟩
  rw [htv, hnorm, div_mul_eq_mul_div, mul_div_assoc, ← Real.sqrt_div (by norm_num) 8,
    show (1 / 2 : ℝ) / 8 = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Any universal constant $C$ such that $\mathrm{TV}(\mathrm{Ber}(\mathbf{p}),
\mathrm{Ber}(\mathbf{q})) \le C \|\mathbf{p} - \mathbf{q}\|_2$ for all quasi-symmetric pairs
satisfies $3 / \sqrt{8} \le C$. -/
theorem three_div_sqrt_eight_le_of_quasiSymmetric_l2_bound {C : ℝ}
    (hC : ∀ (n : ℕ) (p q : Fin n → unitInterval), IsQuasiSymmetric p q →
      probTvDist (bernoulliProdMeasure p) (bernoulliProdMeasure q) ≤
        C * ‖WithLp.toLp 2 (fun i : Fin n ↦ (p i : ℝ)) -
          WithLp.toLp 2 (fun i : Fin n ↦ (q i : ℝ))‖) :
    3 / √8 ≤ C := by
  obtain ⟨hqs, hpos, heq⟩ := quasiSymmetric_constant_lower_bound_fin2
  have hle := hC 2 _ _ hqs
  rw [heq] at hle
  exact le_of_mul_le_mul_right hle hpos

private lemma one_add_mul_le_pow_nonneg {x : ℝ} (hx : 0 ≤ x) :
    ∀ k : ℕ, 1 + (k : ℝ) * x ≤ (1 + x) ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := one_add_mul_le_pow_nonneg hx k
    have hkx : 0 ≤ (k : ℝ) * (x * x) := mul_nonneg (Nat.cast_nonneg k) (mul_self_nonneg x)
    push_cast
    rw [pow_succ]
    calc 1 + ((k : ℝ) + 1) * x
        ≤ 1 + ((k : ℝ) + 1) * x + (k : ℝ) * (x * x) := le_add_of_nonneg_right hkx
      _ = (1 + (k : ℝ) * x) * (1 + x) := by ring
      _ ≤ (1 + x) ^ k * (1 + x) := mul_le_mul_of_nonneg_right ih (by linarith)

private noncomputable def tinyParam {n : ℕ} (hn : 4 ≤ n) : unitInterval :=
  ⟨1 / (n : ℝ) ^ 2, by positivity, by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    exact div_le_one_of_le₀ (by nlinarith) (by positivity)⟩

private lemma tinyParam_bounds {n : ℕ} (hn : 4 ≤ n) :
    let p : Fin n → unitInterval := fun _ ↦ tinyParam hn
    let q : Fin n → unitInterval := fun _ ↦ 0
    ¬ IsQuasiSymmetric p q ∧
      1 / ((n : ℝ) + 1) ≤ probTvDist (bernoulliProdMeasure p) (bernoulliProdMeasure q) ∧
      ‖WithLp.toLp 2 (fun i : Fin n ↦ (p i : ℝ)) -
        WithLp.toLp 2 (fun i : Fin n ↦ (q i : ℝ))‖ ^ 2 = 1 / (n : ℝ) ^ 3 := by
  intro p q
  have hn_real : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  set x : ℝ := 1 / (n : ℝ) ^ 2
  have hx0 : 0 ≤ x := by positivity
  have hx_le : x ≤ 1 / 16 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
  have hnot_qs : ¬ IsQuasiSymmetric p q := by
    intro hqs
    have h0 := hqs ⟨0, by omega⟩
    rw [isQuasiSymmetricScalar_iff] at h0
    have hp0 : (p ⟨0, by omega⟩ : ℝ) = x := rfl
    have hq0 : (q ⟨0, by omega⟩ : ℝ) = 0 := rfl
    rw [hp0, hq0] at h0
    rcases h0 with ⟨_, hbad⟩ | ⟨_, hbad⟩ <;> linarith
  have hdirac : bernoulliProdMeasure q = Measure.dirac (fun _ : Fin n ↦ false) := by
    rw [← bernoulliHomMeasure_def, bernoulliHomMeasure_zero]
  have htv_eq : probTvDist (bernoulliProdMeasure p) (bernoulliProdMeasure q) =
      1 - (1 - x) ^ n := by
    rw [probTvDist_comm, hdirac, probTvDist_dirac_left, bernoulliProdMeasure_real_singleton]
    have hpt : ∀ i : Fin n, (if false then (p i : ℝ) else 1 - (p i : ℝ)) = 1 - x := fun _ ↦ rfl
    simp_rw [hpt, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hprod_le : (1 - x) ^ n * (1 + (n : ℝ) * x) ≤ 1 := by
    calc (1 - x) ^ n * (1 + (n : ℝ) * x)
        ≤ (1 - x) ^ n * (1 + x) ^ n :=
          mul_le_mul_of_nonneg_left (one_add_mul_le_pow_nonneg hx0 n)
            (pow_nonneg (by linarith) n)
      _ = ((1 - x) * (1 + x)) ^ n := (mul_pow (1 - x) (1 + x) n).symm
      _ = (1 - x ^ 2) ^ n := by ring_nf
      _ ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)
  have hnx : 1 + (n : ℝ) * x = ((n : ℝ) + 1) / (n : ℝ) := by
    dsimp [x]
    field_simp
  have htv_lower : 1 / ((n : ℝ) + 1) ≤
      probTvDist (bernoulliProdMeasure p) (bernoulliProdMeasure q) := by
    rw [htv_eq]
    rw [hnx] at hprod_le
    have hpow_le : (1 - x) ^ n ≤ (n : ℝ) / ((n : ℝ) + 1) := by
      rw [le_div_iff₀ (by positivity)]
      have hrewrite : (1 - x) ^ n * (((n : ℝ) + 1) / (n : ℝ)) * (n : ℝ) =
          (1 - x) ^ n * ((n : ℝ) + 1) := by field_simp
      nlinarith
    have hsub : 1 - (n : ℝ) / ((n : ℝ) + 1) = 1 / ((n : ℝ) + 1) := by
      rw [sub_eq_iff_eq_add, ← add_div, add_comm 1, div_self (by positivity)]
    linarith
  have hnorm_sq : ‖WithLp.toLp 2 (fun i : Fin n ↦ (p i : ℝ)) -
      WithLp.toLp 2 (fun i : Fin n ↦ (q i : ℝ))‖ ^ 2 = 1 / (n : ℝ) ^ 3 := by
    rw [norm_toLp_two_sub_eq_sqrt_sum, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have hterm : ∀ i : Fin n, ((p i : ℝ) - (q i : ℝ)) ^ 2 = x ^ 2 := by
      intro i
      have hp : (p i : ℝ) = x := rfl
      have hq : (q i : ℝ) = 0 := rfl
      rw [hp, hq, sub_zero]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [x]
    field_simp
  exact ⟨hnot_qs, htv_lower, hnorm_sq⟩

/-- In the tiny regime $p_i = 1 / n^2$ and $q_i = 0$ with $n \ge 4$, the pair $(\mathbf{p},
\mathbf{q})$ is not quasi-symmetric and strictly violates the $\sqrt{2}\,\|\mathbf{p} -
\mathbf{q}\|_2$ upper bound. -/
theorem probTvDist_gt_sqrt_two_mul_l2_of_tiny_regime {n : ℕ} (hn : 4 ≤ n) :
    let p : Fin n → unitInterval := fun _ ↦
      ⟨1 / (n : ℝ) ^ 2, by positivity, by
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
        exact div_le_one_of_le₀ (by nlinarith) (by positivity)⟩
    let q : Fin n → unitInterval := fun _ ↦ 0
    ¬ IsQuasiSymmetric p q ∧
      √2 * ‖WithLp.toLp 2 (fun i : Fin n ↦ (p i : ℝ)) -
        WithLp.toLp 2 (fun i : Fin n ↦ (q i : ℝ))‖ <
        probTvDist (bernoulliProdMeasure p) (bernoulliProdMeasure q) := by
  obtain ⟨hnot_qs, htv_lower, hnorm_sq⟩ := tinyParam_bounds hn
  have hn_real : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hsq : (√2 * ‖WithLp.toLp 2 (fun i : Fin n ↦ (tinyParam hn : ℝ)) -
      WithLp.toLp 2 (fun _ : Fin n ↦ ((0 : unitInterval) : ℝ))‖) ^ 2 <
      (1 / ((n : ℝ) + 1)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), hnorm_sq, one_div_pow, mul_one_div,
      div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg ((n : ℝ) - 4)]
  refine ⟨hnot_qs, ?_⟩
  have hlhs : 0 ≤ √2 * ‖WithLp.toLp 2 (fun i : Fin n ↦ (tinyParam hn : ℝ)) -
      WithLp.toLp 2 (fun _ : Fin n ↦ ((0 : unitInterval) : ℝ))‖ := by positivity
  have hlt : √2 * ‖WithLp.toLp 2 (fun i : Fin n ↦ (tinyParam hn : ℝ)) -
      WithLp.toLp 2 (fun _ : Fin n ↦ ((0 : unitInterval) : ℝ))‖ < 1 / ((n : ℝ) + 1) := by
    nlinarith [hsq, show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
  exact hlt.trans_le htv_lower

/-- Without the quasi-symmetry hypothesis, no dimension-free constant $C$ can satisfy
$\mathrm{TV}(\mathrm{Ber}(\mathbf{p}), \mathrm{Ber}(\mathbf{q})) \le C \|\mathbf{p} -
\mathbf{q}\|_2$ across all $n \in \mathbb{N}$ and $\mathbf{p}, \mathbf{q} \in [0, 1]^n$. -/
theorem exists_not_isQuasiSymmetric_probTvDist_gt_mul_l2 (C : ℝ) :
    ∃ (n : ℕ) (p q : Fin n → unitInterval),
      ¬ IsQuasiSymmetric p q ∧
        C * ‖WithLp.toLp 2 (fun i : Fin n ↦ (p i : ℝ)) -
          WithLp.toLp 2 (fun i : Fin n ↦ (q i : ℝ))‖ <
          probTvDist (bernoulliProdMeasure p) (bernoulliProdMeasure q) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max 4 (4 * max C 0 ^ 2))
  have hm4 : 4 ≤ m := by
    have : (4 : ℝ) < m := (le_max_left _ _).trans_lt hm
    exact_mod_cast this.le
  have hmC : 4 * max C 0 ^ 2 < (m : ℝ) := (le_max_right _ _).trans_lt hm
  have hm_real : (4 : ℝ) ≤ m := by exact_mod_cast hm4
  obtain ⟨hnot_qs, htv_lower, hnorm_sq⟩ := tinyParam_bounds hm4
  refine ⟨m, fun _ ↦ tinyParam hm4, fun _ ↦ 0, hnot_qs, ?_⟩
  set M : ℝ := max C 0
  have hM0 : 0 ≤ M := le_max_right C 0
  have hsq : (M * ‖WithLp.toLp 2 (fun _ : Fin m ↦ (tinyParam hm4 : ℝ)) -
      WithLp.toLp 2 (fun _ : Fin m ↦ ((0 : unitInterval) : ℝ))‖) ^ 2 <
      (1 / ((m : ℝ) + 1)) ^ 2 := by
    rw [mul_pow, hnorm_sq, one_div_pow, mul_one_div,
      div_lt_div_iff₀ (by positivity) (by positivity)]
    have h1 : ((m : ℝ) + 1) ^ 2 ≤ 4 * (m : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hM_lt : M * ‖WithLp.toLp 2 (fun _ : Fin m ↦ (tinyParam hm4 : ℝ)) -
      WithLp.toLp 2 (fun _ : Fin m ↦ ((0 : unitInterval) : ℝ))‖ < 1 / ((m : ℝ) + 1) := by
    have hlhs : 0 ≤ M * ‖WithLp.toLp 2 (fun _ : Fin m ↦ (tinyParam hm4 : ℝ)) -
        WithLp.toLp 2 (fun _ : Fin m ↦ ((0 : unitInterval) : ℝ))‖ := by positivity
    nlinarith [hsq, show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity]
  have hCM : C * ‖WithLp.toLp 2 (fun _ : Fin m ↦ (tinyParam hm4 : ℝ)) -
      WithLp.toLp 2 (fun _ : Fin m ↦ ((0 : unitInterval) : ℝ))‖ ≤
      M * ‖WithLp.toLp 2 (fun _ : Fin m ↦ (tinyParam hm4 : ℝ)) -
        WithLp.toLp 2 (fun _ : Fin m ↦ ((0 : unitInterval) : ℝ))‖ :=
    mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _)
  exact (hCM.trans_lt hM_lt).trans_le htv_lower

/-- Concrete $n = 3$ strictly interior non-constant, non-symmetric witness exercising both
straddling directions $p_i < 1 / 2 < q_i$ and $q_i < 1 / 2 < p_i$ of `IsQuasiSymmetric`, with
positive Euclidean norm and positive total variation distance. -/
theorem exists_quasiSymmetric_nontrivial_witness :
    ∃ p q : Fin 3 → unitInterval,
      Function.Injective p ∧
      (∀ i : Fin 3, 0 < (p i : ℝ) ∧ (p i : ℝ) < 1) ∧
      (∀ i : Fin 3, 0 < (q i : ℝ) ∧ (q i : ℝ) < 1) ∧
      (∃ i : Fin 3, (p i : ℝ) < 1 / 2 ∧ 1 / 2 < (q i : ℝ)) ∧
      (∃ j : Fin 3, (q j : ℝ) < 1 / 2 ∧ 1 / 2 < (p j : ℝ)) ∧
      IsQuasiSymmetric p q ∧
      0 < ‖WithLp.toLp 2 (fun i : Fin 3 ↦ (p i : ℝ)) -
        WithLp.toLp 2 (fun i : Fin 3 ↦ (q i : ℝ))‖ ∧
      0 < probTvDist (bernoulliProdMeasure p) (bernoulliProdMeasure q) := by
  let p : Fin 3 → unitInterval :=
    ![⟨1 / 4, by norm_num⟩, ⟨3 / 4, by norm_num⟩, ⟨2 / 3, by norm_num⟩]
  let q : Fin 3 → unitInterval :=
    ![⟨2 / 3, by norm_num⟩, ⟨1 / 3, by norm_num⟩, ⟨1 / 4, by norm_num⟩]
  have hp_inj : Function.Injective p := by
    intro i j hij
    have hval : (p i : ℝ) = (p j : ℝ) := congrArg Subtype.val hij
    fin_cases i <;> fin_cases j <;> simp [p] at hval ⊢ <;> norm_num at hval
  have hp_int : ∀ i : Fin 3, 0 < (p i : ℝ) ∧ (p i : ℝ) < 1 := by
    intro i; fin_cases i <;> norm_num [p]
  have hq_int : ∀ i : Fin 3, 0 < (q i : ℝ) ∧ (q i : ℝ) < 1 := by
    intro i; fin_cases i <;> norm_num [q]
  have hdir1 : ∃ i : Fin 3, (p i : ℝ) < 1 / 2 ∧ 1 / 2 < (q i : ℝ) :=
    ⟨0, by norm_num [p], by norm_num [q]⟩
  have hdir2 : ∃ j : Fin 3, (q j : ℝ) < 1 / 2 ∧ 1 / 2 < (p j : ℝ) :=
    ⟨1, by norm_num [q], by norm_num [p]⟩
  have hqs : IsQuasiSymmetric p q := by
    intro i
    fin_cases i
    · exact Or.inl ⟨by norm_num [p], by norm_num [q]⟩
    · exact Or.inr ⟨by norm_num [q], by norm_num [p]⟩
    · exact Or.inr ⟨by norm_num [q], by norm_num [p]⟩
  have hnorm_pos : 0 < ‖WithLp.toLp 2 (fun i : Fin 3 ↦ (p i : ℝ)) -
      WithLp.toLp 2 (fun i : Fin 3 ↦ (q i : ℝ))‖ := by
    rw [norm_toLp_two_sub_eq_sqrt_sum]
    apply Real.sqrt_pos.mpr
    rw [Fin.sum_univ_three]
    norm_num [p, q]
  have htv_pos : 0 < probTvDist (bernoulliProdMeasure p) (bernoulliProdMeasure q) := by
    have hev : MeasurableSet ({ω : Fin 3 → Bool | ω 0 = true} : Set (Fin 3 → Bool)) :=
      measurableSet_eq_fun (measurable_pi_apply 0) measurable_const
    have hle := abs_measureReal_sub_le_probTvDist (bernoulliProdMeasure p)
      (bernoulliProdMeasure q) hev
    rw [bernoulliProdMeasure_real_eval_true, bernoulliProdMeasure_real_eval_true] at hle
    have hpos : (0 : ℝ) < |(p 0 : ℝ) - (q 0 : ℝ)| := by norm_num [p, q]
    exact hpos.trans_le hle
  exact ⟨p, q, hp_inj, hp_int, hq_int, hdir1, hdir2, hqs, hnorm_pos, htv_pos⟩

end MainTheoremAndSharpness

end Papers.arxiv_2602_21828
