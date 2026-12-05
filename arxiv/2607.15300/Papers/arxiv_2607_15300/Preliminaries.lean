module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bailyn Hall, Kimsear Lor, "Theory and
   Computation of Discrete Sturm--Liouville Problems on Non-Uniform Grids via the Prüfer
   Transformation", arXiv:2607.15300, https://arxiv.org/abs/2607.15300. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preliminaries for Non-Uniform Discrete Sturm--Liouville Problems

This module formalizes the problem setup and Section 2 preliminaries of Hall--Lor
(`arXiv:2607.15300`): the non-uniform forward difference operator $\Delta_h$, the product rule and
summation-by-parts identities, the weighted discrete $\ell^2$ inner product, the self-adjoint
principal operator $\mathcal{L}_0$, potential operator $Q$, Sturm--Liouville operator
$\mathcal{A} = Q - \mathcal{L}_0$, and weight operator $W$, together with the Dirichlet boundary
value problem and eigenvalue predicate.

## Main declarations

- `deltaH`: non-uniform divided difference `(f (k + 1) - f k) / h k`, with linearity, product rule
  `deltaH_mul`, telescoping summation `sum_mul_deltaH_mul`, and Dirichlet summation by parts
  `summation_by_parts`.
- `slInner`: weighted complex discrete inner product $\sum_{k=0}^n h_k u_{k+1} \overline{v_{k+1}}$,
  with conjugate symmetry, left-linearity, nonnegativity, and positive definiteness.
- `principalOp`, `potentialOp`, `sturmOp`, `weightOp`: discrete Sturm--Liouville operators
  $\mathcal{L}_0$, $Q$, $\mathcal{A}$, and $W$, with self-adjointness theorems
  `principalOp_selfAdjoint`, `potentialOp_selfAdjoint`, `sturmOp_selfAdjoint`, and
  `weightOp_selfAdjoint`.
- `IsDirichletOn`, `IsNontrivialOn`, `SatisfiesSLDiffEq`, `IsSturmLiouvilleSol`, `IsEigenvalue`,
  real counterparts `IsDirichletOnR`, `IsNontrivialOnR`, `SatisfiesSLDiffEqR`,
  `IsSturmLiouvilleSolR`, and `lem_opL0_proof_conj_counterexample`.

## Source correspondence

- Equation `\eqref{eq:main}` and `\eqref{def:2.2}`: `deltaH`, `IsDirichletOn`,
  `SatisfiesSLDiffEq`, `IsSturmLiouvilleSol`, `IsEigenvalue`.
- Proposition `\label{pro: product rule}`: `deltaH_mul`.
- Proposition `\label{pro:summation}`: `sum_mul_deltaH_mul`.
- Corollary `\label{cor:summation}`: `summation_by_parts`.
- Equation `\eqref{eq:inner-product}` and inner-product proposition: `slInner`,
  `slInner_conj_symm`, `slInner_linear_left`, `slInner_self_re_nonneg`,
  `slInner_self_eq_zero_iff`.
- Definition `\label{def:op}`, Lemma `\label{lem:opL0}`, Lemma `\label{lem:opA}`:
  `principalOp`, `potentialOp`, `sturmOp`, `principalOp_selfAdjoint`, `sturmOp_selfAdjoint`.
-/

@[expose] public section

namespace Papers.arxiv_2607_15300

noncomputable section

/-! ### Non-Uniform Difference Operator and Discrete Calculus -/

section DiscreteCalculus

/-- Non-uniform forward divided difference $\Delta_h f_k = (f_{k+1} - f_k) / h_k$. -/
def deltaH {𝕜 : Type*} [Field 𝕜] (h : ℕ → 𝕜) (f : ℕ → 𝕜) (k : ℕ) : 𝕜 :=
  (f (k + 1) - f k) / h k

/-- Definitional unfolding of `deltaH`. -/
lemma deltaH_def {𝕜 : Type*} [Field 𝕜] (h : ℕ → 𝕜) (f : ℕ → 𝕜) :
    deltaH h f = fun k ↦ (f (k + 1) - f k) / h k := rfl

/-- Evaluation formula for `deltaH`. -/
@[simp, grind =]
lemma deltaH_apply {𝕜 : Type*} [Field 𝕜] (h : ℕ → 𝕜) (f : ℕ → 𝕜) (k : ℕ) :
    deltaH h f k = (f (k + 1) - f k) / h k := rfl

/-- Compatibility of `deltaH` with coercion from `ℝ` to `ℂ`. -/
lemma deltaH_ofReal (h f : ℕ → ℝ) (k : ℕ) :
    (deltaH (𝕜 := ℝ) h f k : ℂ) =
      deltaH (fun j ↦ (h j : ℂ)) (fun j ↦ (f j : ℂ)) k := by
  simp [deltaH]

/-- Compatibility of `deltaH` with pointwise complex conjugation. -/
lemma star_deltaH (h : ℕ → ℝ) (f : ℕ → ℂ) (k : ℕ) :
    star (deltaH (fun j ↦ (h j : ℂ)) f k) =
      deltaH (fun j ↦ (h j : ℂ)) (fun j ↦ star (f j)) k := by
  simp [deltaH]

/-- Additivity of `deltaH`. -/
lemma deltaH_add {𝕜 : Type*} [Field 𝕜] (h : ℕ → 𝕜) (f g : ℕ → 𝕜) (k : ℕ) :
    deltaH h (f + g) k = deltaH h f k + deltaH h g k := by
  simp only [deltaH, Pi.add_apply]
  ring

/-- Negation of `deltaH`. -/
lemma deltaH_neg {𝕜 : Type*} [Field 𝕜] (h : ℕ → 𝕜) (f : ℕ → 𝕜) (k : ℕ) :
    deltaH h (-f) k = -deltaH h f k := by
  simp only [deltaH, Pi.neg_apply]
  ring

/-- Subtraction of `deltaH`. -/
lemma deltaH_sub {𝕜 : Type*} [Field 𝕜] (h : ℕ → 𝕜) (f g : ℕ → 𝕜) (k : ℕ) :
    deltaH h (f - g) k = deltaH h f k - deltaH h g k := by
  simp only [deltaH, Pi.sub_apply]
  ring

/-- Scalar multiplication of `deltaH`. -/
lemma deltaH_smul {𝕜 : Type*} [Field 𝕜] (h : ℕ → 𝕜) (c : 𝕜) (f : ℕ → 𝕜) (k : ℕ) :
    deltaH h (fun j ↦ c * f j) k = c * deltaH h f k := by
  simp only [deltaH]
  ring

/-- Difference of a constant sequence vanishes. -/
lemma deltaH_const {𝕜 : Type*} [Field 𝕜] (h : ℕ → 𝕜) (c : 𝕜) (k : ℕ) :
    deltaH h (fun _ ↦ c) k = 0 := by
  simp [deltaH]

/-- Discrete product rule for `deltaH`:
$\Delta_h(f_k g_k) = g_{k+1} \Delta_h f_k + f_k \Delta_h g_k
= f_{k+1} \Delta_h g_k + g_k \Delta_h f_k$. -/
theorem deltaH_mul {𝕜 : Type*} [Field 𝕜] (h : ℕ → 𝕜) (f g : ℕ → 𝕜) (k : ℕ) :
    deltaH h (fun j ↦ f j * g j) k = g (k + 1) * deltaH h f k + f k * deltaH h g k ∧
      deltaH h (fun j ↦ f j * g j) k = f (k + 1) * deltaH h g k + g k * deltaH h f k ∧
      deltaH h (fun j ↦ f j * g j) k = deltaH h (fun j ↦ g j * f j) k := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [deltaH]; ring
  · simp only [deltaH]; ring
  · simp only [deltaH, mul_comm]

/-- Forward form of the discrete product rule for `deltaH`. -/
lemma deltaH_mul_left {𝕜 : Type*} [Field 𝕜] (h : ℕ → 𝕜) (f g : ℕ → 𝕜) (k : ℕ) :
    deltaH h (fun j ↦ f j * g j) k = g (k + 1) * deltaH h f k + f k * deltaH h g k :=
  (deltaH_mul h f g k).1

/-- Symmetric form of the discrete product rule for `deltaH`. -/
lemma deltaH_mul_right {𝕜 : Type*} [Field 𝕜] (h : ℕ → 𝕜) (f g : ℕ → 𝕜) (k : ℕ) :
    deltaH h (fun j ↦ f j * g j) k = f (k + 1) * deltaH h g k + g k * deltaH h f k :=
  (deltaH_mul h f g k).2.1

/-- Discrete fundamental theorem of calculus for `deltaH` on non-uniform grids. -/
theorem sum_mul_deltaH_mul {𝕜 : Type*} [Field 𝕜] {h : ℕ → 𝕜} {n : ℕ}
    (hh : ∀ k ≤ n, h k ≠ 0) (a b : ℕ → 𝕜) :
    ∑ k ∈ Finset.range (n + 1), h k * deltaH h (fun j ↦ a j * b j) k =
      a (n + 1) * b (n + 1) - a 0 * b 0 := by
  have hterm : ∀ k ∈ Finset.range (n + 1),
      h k * deltaH h (fun j ↦ a j * b j) k = a (k + 1) * b (k + 1) - a k * b k := by
    intro k hk
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [deltaH_apply, mul_div_cancel₀ _ (hh k hk_le)]
  rw [Finset.sum_congr rfl hterm]
  exact Finset.sum_range_sub (fun k ↦ a k * b k) (n + 1)

/-- Summation by parts under Dirichlet boundary conditions `b 0 = 0` and `b (n + 1) = 0`. -/
theorem summation_by_parts {𝕜 : Type*} [Field 𝕜] {h : ℕ → 𝕜} {n : ℕ}
    (hh : ∀ k ≤ n, h k ≠ 0) {a b : ℕ → 𝕜} (hb0 : b 0 = 0) (hbN : b (n + 1) = 0) :
    ∑ k ∈ Finset.range (n + 1), h k * b (k + 1) * deltaH h a k =
      -∑ k ∈ Finset.range (n + 1), h k * a k * deltaH h b k := by
  have hsum :
      ∑ k ∈ Finset.range (n + 1), h k * deltaH h (fun j ↦ a j * b j) k = 0 := by
    rw [sum_mul_deltaH_mul hh a b, hb0, hbN, mul_zero, mul_zero, sub_self]
  have hsplit :
      ∑ k ∈ Finset.range (n + 1), h k * deltaH h (fun j ↦ a j * b j) k =
        ∑ k ∈ Finset.range (n + 1), h k * a k * deltaH h b k +
          ∑ k ∈ Finset.range (n + 1), h k * b (k + 1) * deltaH h a k := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [deltaH_mul_left]
    ring
  rw [hsplit] at hsum
  exact eq_neg_of_add_eq_zero_right hsum

end DiscreteCalculus

/-! ### Weighted Discrete Inner Product and Operators -/

section InnerProductAndOperators

/-- Weighted complex discrete inner product
$\langle u, v \rangle = \sum_{k=0}^n h_k u_{k+1} \overline{v_{k+1}}$. -/
def slInner (h : ℕ → ℝ) (n : ℕ) (u v : ℕ → ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), (h k : ℂ) * u (k + 1) * star (v (k + 1))

/-- Definitional unfolding of `slInner`. -/
lemma slInner_def (h : ℕ → ℝ) (n : ℕ) (u v : ℕ → ℂ) :
    slInner h n u v =
      ∑ k ∈ Finset.range (n + 1), (h k : ℂ) * u (k + 1) * star (v (k + 1)) := rfl

/-- Evaluation formula for `slInner`. -/
@[simp, grind =]
lemma slInner_apply (h : ℕ → ℝ) (n : ℕ) (u v : ℕ → ℂ) :
    slInner h n u v =
      ∑ k ∈ Finset.range (n + 1), (h k : ℂ) * u (k + 1) * star (v (k + 1)) := rfl

/-- Conjugate symmetry of `slInner`. -/
theorem slInner_conj_symm (h : ℕ → ℝ) (n : ℕ) (u v : ℕ → ℂ) :
    slInner h n u v = star (slInner h n v u) := by
  simp only [slInner, star_sum, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Additivity of `slInner` in the first argument. -/
lemma slInner_add_left (h : ℕ → ℝ) (n : ℕ) (u₁ u₂ v : ℕ → ℂ) :
    slInner h n (u₁ + u₂) v = slInner h n u₁ v + slInner h n u₂ v := by
  simp only [slInner, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Left-homogeneity of `slInner`. -/
lemma slInner_smul_left (h : ℕ → ℝ) (n : ℕ) (α : ℂ) (u v : ℕ → ℂ) :
    slInner h n (fun k ↦ α * u k) v = α * slInner h n u v := by
  simp only [slInner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Full linearity of `slInner` in the first argument. -/
theorem slInner_linear_left (h : ℕ → ℝ) (n : ℕ) (α β : ℂ) (x z y : ℕ → ℂ) :
    slInner h n (fun k ↦ α * x k + β * z k) y =
      α * slInner h n x y + β * slInner h n z y := by
  simp only [slInner, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Real part of `slInner h n x x` as a sum of weighted squared norms. -/
lemma slInner_self_eq_ofReal (h : ℕ → ℝ) (n : ℕ) (x : ℕ → ℂ) :
    slInner h n x x =
      ((∑ k ∈ Finset.range (n + 1), h k * ‖x (k + 1)‖ ^ 2 : ℝ) : ℂ) := by
  simp only [slInner, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_assoc, Complex.star_def, Complex.mul_conj']

/-- Nonnegativity of `(slInner h n x x).re` when all step sizes `h k` are nonnegative. -/
theorem slInner_self_re_nonneg {h : ℕ → ℝ} {n : ℕ} (hh : ∀ k ≤ n, 0 ≤ h k) (x : ℕ → ℂ) :
    0 ≤ (slInner h n x x).re := by
  rw [slInner_self_eq_ofReal, Complex.ofReal_re]
  refine Finset.sum_nonneg fun k hk ↦ ?_
  exact mul_nonneg (hh k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) (sq_nonneg _)

/-- Vanishing of the imaginary part of `slInner h n x x`. -/
lemma slInner_self_im (h : ℕ → ℝ) (n : ℕ) (x : ℕ → ℂ) :
    (slInner h n x x).im = 0 := by
  rw [slInner_self_eq_ofReal, Complex.ofReal_im]

/-- Positive definiteness of `slInner` on indices `1, ..., n + 1` when `0 < h k`. -/
theorem slInner_self_eq_zero_iff {h : ℕ → ℝ} {n : ℕ} (hh : ∀ k ≤ n, 0 < h k) (x : ℕ → ℂ) :
    slInner h n x x = 0 ↔ ∀ k ≤ n, x (k + 1) = 0 := by
  rw [slInner_self_eq_ofReal, Complex.ofReal_eq_zero]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun k hk ↦
    mul_nonneg (hh k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).le (sq_nonneg _)]
  constructor
  · intro hsum k hk
    have hk_mem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
    rcases mul_eq_zero.mp (hsum k hk_mem) with hh0 | hns
    · exact absurd hh0 (hh k hk).ne'
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hns)
  · intro hx k hk
    rw [hx k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), norm_zero, sq, mul_zero, mul_zero]

/-- Principal operator $(\mathcal{L}_0 x)_{k+1} = \Delta_h(r_k \Delta_h x_k)$ (and $0$ at $0$). -/
def principalOp (h r : ℕ → ℝ) (x : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | k + 1 =>
    deltaH (fun j ↦ (h j : ℂ))
      (fun j ↦ (r j : ℂ) * deltaH (fun m ↦ (h m : ℂ)) x j) k

/-- Definitional evaluation of `principalOp` at `0`. -/
@[simp]
lemma principalOp_zero (h r : ℕ → ℝ) (x : ℕ → ℂ) : principalOp h r x 0 = 0 := rfl

/-- Evaluation of `principalOp` at `k + 1`. -/
@[simp, grind =]
lemma principalOp_succ (h r : ℕ → ℝ) (x : ℕ → ℂ) (k : ℕ) :
    principalOp h r x (k + 1) =
      deltaH (fun j ↦ (h j : ℂ))
        (fun j ↦ (r j : ℂ) * deltaH (fun m ↦ (h m : ℂ)) x j) k := rfl

/-- Potential multiplication operator $(Q x)_{k+1} = q_k x_{k+1}$ (and $0$ at $0$). -/
def potentialOp (q : ℕ → ℝ) (x : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | k + 1 => (q k : ℂ) * x (k + 1)

/-- Evaluation of `potentialOp` at `0`. -/
@[simp]
lemma potentialOp_zero (q : ℕ → ℝ) (x : ℕ → ℂ) : potentialOp q x 0 = 0 := rfl

/-- Evaluation of `potentialOp` at `k + 1`. -/
@[simp, grind =]
lemma potentialOp_succ (q : ℕ → ℝ) (x : ℕ → ℂ) (k : ℕ) :
    potentialOp q x (k + 1) = (q k : ℂ) * x (k + 1) := rfl

/-- Full Sturm--Liouville operator $\mathcal{A} x = Q x - \mathcal{L}_0 x$. -/
def sturmOp (h r q : ℕ → ℝ) (x : ℕ → ℂ) (k : ℕ) : ℂ :=
  potentialOp q x k - principalOp h r x k

/-- Definitional unfolding of `sturmOp`. -/
lemma sturmOp_def (h r q : ℕ → ℝ) (x : ℕ → ℂ) :
    sturmOp h r q x = fun k ↦ potentialOp q x k - principalOp h r x k := rfl

/-- Evaluation of `sturmOp` at `0`. -/
@[simp]
lemma sturmOp_zero (h r q : ℕ → ℝ) (x : ℕ → ℂ) : sturmOp h r q x 0 = 0 := by
  simp [sturmOp]

/-- Evaluation of `sturmOp` at `k + 1`. -/
@[simp, grind =]
lemma sturmOp_succ (h r q : ℕ → ℝ) (x : ℕ → ℂ) (k : ℕ) :
    sturmOp h r q x (k + 1) =
      (q k : ℂ) * x (k + 1) -
        deltaH (fun j ↦ (h j : ℂ))
          (fun j ↦ (r j : ℂ) * deltaH (fun m ↦ (h m : ℂ)) x j) k := rfl

/-- Weight multiplication operator $(W x)_{k+1} = w_k x_{k+1}$ (and $0$ at $0$). -/
def weightOp (w : ℕ → ℝ) (x : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | k + 1 => (w k : ℂ) * x (k + 1)

/-- Evaluation of `weightOp` at `0`. -/
@[simp]
lemma weightOp_zero (w : ℕ → ℝ) (x : ℕ → ℂ) : weightOp w x 0 = 0 := rfl

/-- Evaluation of `weightOp` at `k + 1`. -/
@[simp, grind =]
lemma weightOp_succ (w : ℕ → ℝ) (x : ℕ → ℂ) (k : ℕ) :
    weightOp w x (k + 1) = (w k : ℂ) * x (k + 1) := rfl

/-- Dirichlet boundary condition predicate `x 0 = 0 ∧ x (n + 1) = 0` for complex sequences. -/
def IsDirichletOn (n : ℕ) (x : ℕ → ℂ) : Prop :=
  x 0 = 0 ∧ x (n + 1) = 0

/-- Definitional unfolding of `IsDirichletOn`. -/
lemma isDirichletOn_def (n : ℕ) (x : ℕ → ℂ) :
    IsDirichletOn n x = (x 0 = 0 ∧ x (n + 1) = 0) := rfl

/-- Characterization of `IsDirichletOn`. -/
@[simp, grind =]
lemma isDirichletOn_iff (n : ℕ) (x : ℕ → ℂ) :
    IsDirichletOn n x ↔ x 0 = 0 ∧ x (n + 1) = 0 := Iff.rfl

/-- Self-adjointness of `principalOp` on sequences satisfying Dirichlet boundary conditions. -/
theorem principalOp_selfAdjoint {h : ℕ → ℝ} (r : ℕ → ℝ) {n : ℕ}
    (hh : ∀ k ≤ n, h k ≠ 0) {x y : ℕ → ℂ}
    (hx : IsDirichletOn n x) (hy : IsDirichletOn n y) :
    slInner h n (principalOp h r x) y = slInner h n x (principalOp h r y) := by
  have hhC : ∀ k ≤ n, (h k : ℂ) ≠ 0 := fun k hk ↦ Complex.ofReal_ne_zero.mpr (hh k hk)
  have hxy :
      slInner h n (principalOp h r x) y =
        -∑ k ∈ Finset.range (n + 1),
          (h k : ℂ) * ((r k : ℂ) * deltaH (fun j ↦ (h j : ℂ)) x k) *
            deltaH (fun j ↦ (h j : ℂ)) (fun j ↦ star (y j)) k := by
    have hcomm :
        slInner h n (principalOp h r x) y =
          ∑ k ∈ Finset.range (n + 1),
            (h k : ℂ) * (fun j ↦ star (y j)) (k + 1) *
              deltaH (fun j ↦ (h j : ℂ))
                (fun j ↦ (r j : ℂ) * deltaH (fun m ↦ (h m : ℂ)) x j) k := by
      simp only [slInner_apply, principalOp_succ]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hcomm]
    exact summation_by_parts hhC (b := fun j ↦ star (y j))
      (by simp [hy.1]) (by simp [hy.2])
  have hyx :
      slInner h n (principalOp h r y) x =
        -∑ k ∈ Finset.range (n + 1),
          (h k : ℂ) * ((r k : ℂ) * deltaH (fun j ↦ (h j : ℂ)) y k) *
            deltaH (fun j ↦ (h j : ℂ)) (fun j ↦ star (x j)) k := by
    have hcomm :
        slInner h n (principalOp h r y) x =
          ∑ k ∈ Finset.range (n + 1),
            (h k : ℂ) * (fun j ↦ star (x j)) (k + 1) *
              deltaH (fun j ↦ (h j : ℂ))
                (fun j ↦ (r j : ℂ) * deltaH (fun m ↦ (h m : ℂ)) y j) k := by
      simp only [slInner_apply, principalOp_succ]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hcomm]
    exact summation_by_parts hhC (b := fun j ↦ star (x j))
      (by simp [hx.1]) (by simp [hx.2])
  rw [slInner_conj_symm h n x (principalOp h r y), hyx, star_neg, star_sum, hxy]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [star_mul']
  rw [← star_deltaH (f := y), star_deltaH (f := fun j ↦ star (x j))]
  simp only [Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
  ring

/-- Self-adjointness of `potentialOp` with real potential `q`. -/
theorem potentialOp_selfAdjoint (h q : ℕ → ℝ) (n : ℕ) (x y : ℕ → ℂ) :
    slInner h n (potentialOp q x) y = slInner h n x (potentialOp q y) := by
  simp only [slInner_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [potentialOp_succ, star_mul', Complex.star_def, Complex.conj_ofReal]
  ring

/-- Self-adjointness of `sturmOp` on sequences satisfying Dirichlet boundary conditions. -/
theorem sturmOp_selfAdjoint {h : ℕ → ℝ} (r q : ℕ → ℝ) {n : ℕ}
    (hh : ∀ k ≤ n, h k ≠ 0) {x y : ℕ → ℂ}
    (hx : IsDirichletOn n x) (hy : IsDirichletOn n y) :
    slInner h n (sturmOp h r q x) y = slInner h n x (sturmOp h r q y) := by
  have hl : slInner h n (sturmOp h r q x) y =
      slInner h n (potentialOp q x) y - slInner h n (principalOp h r x) y := by
    simp only [slInner_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [sturmOp_succ, potentialOp_succ, principalOp_succ]
    ring
  have hr : slInner h n x (sturmOp h r q y) =
      slInner h n x (potentialOp q y) - slInner h n x (principalOp h r y) := by
    simp only [slInner_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [sturmOp_succ, potentialOp_succ, principalOp_succ, star_sub]
    ring
  rw [hl, hr, potentialOp_selfAdjoint, principalOp_selfAdjoint r hh hx hy]

/-- Self-adjointness of `weightOp` with real weights `w`. -/
theorem weightOp_selfAdjoint (h w : ℕ → ℝ) (n : ℕ) (x y : ℕ → ℂ) :
    slInner h n (weightOp w x) y = slInner h n x (weightOp w y) := by
  simp only [slInner_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [weightOp_succ, star_mul', Complex.star_def, Complex.conj_ofReal]
  ring

/-- Positivity of $\langle W x, x \rangle$ for nontrivial Dirichlet sequences when `h k > 0` and
`w k > 0`. -/
theorem weightOp_inner_self_pos {h w : ℕ → ℝ} {n : ℕ}
    (hh : ∀ k ≤ n, 0 < h k) (hw : ∀ k ≤ n, 0 < w k) {x : ℕ → ℂ}
    (hx_dir : IsDirichletOn n x) (hx_ne : ∃ k ≤ n + 1, x k ≠ 0) :
    0 < (slInner h n (weightOp w x) x).re ∧ (slInner h n (weightOp w x) x).im = 0 := by
  have hreal : slInner h n (weightOp w x) x =
      ((∑ k ∈ Finset.range (n + 1), h k * w k * ‖x (k + 1)‖ ^ 2 : ℝ) : ℂ) := by
    simp only [slInner_apply, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [weightOp_succ]
    calc
      (h k : ℂ) * ((w k : ℂ) * x (k + 1)) * star (x (k + 1)) =
          (h k : ℂ) * (w k : ℂ) * (x (k + 1) * star (x (k + 1))) := by ring
      _ = (h k : ℂ) * (w k : ℂ) * (‖x (k + 1)‖ ^ 2 : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj']
  rw [hreal, Complex.ofReal_re, Complex.ofReal_im]
  refine ⟨?_, rfl⟩
  rcases hx_ne with ⟨m, hm_le, hm_ne⟩
  have hm_pos : 0 < m := by
    by_contra hm0
    exact hm_ne ((Nat.eq_zero_of_not_pos hm0) ▸ hx_dir.1)
  have hm_lt : m < n + 1 := by
    by_contra hm_ge
    exact hm_ne ((Nat.le_antisymm hm_le (Nat.not_lt.mp hm_ge)) ▸ hx_dir.2)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
  have hk_le : k ≤ n := by omega
  have hk_lt : k < n + 1 := by omega
  have hk_mem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr hk_lt
  have hterm_pos : 0 < h k * w k * ‖x (k + 1)‖ ^ 2 :=
    mul_pos (mul_pos (hh k hk_le) (hw k hk_le)) (sq_pos_of_pos (norm_pos_iff.mpr hm_ne))
  exact Finset.sum_pos'
    (fun j hj ↦ mul_nonneg (mul_nonneg (hh j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).le
      (hw j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).le) (sq_nonneg _))
    ⟨k, hk_mem, hterm_pos⟩

end InnerProductAndOperators

/-! ### Sturm--Liouville Boundary Value Problem and Eigenvalues -/

section ProblemFormulation

/-- Nontriviality of a complex sequence on `{0, ..., n + 1}`. -/
def IsNontrivialOn (n : ℕ) (x : ℕ → ℂ) : Prop :=
  ∃ k ≤ n + 1, x k ≠ 0

/-- Definitional unfolding of `IsNontrivialOn`. -/
lemma isNontrivialOn_def (n : ℕ) (x : ℕ → ℂ) :
    IsNontrivialOn n x = (∃ k ≤ n + 1, x k ≠ 0) := rfl

/-- Complex difference equation $\Delta_h(r_k \Delta_h x_k) + (\lambda w_k - q_k) x_{k+1} = 0$
for $k = 0, \dots, n - 1$. -/
def SatisfiesSLDiffEq (h r w q : ℕ → ℝ) (n : ℕ) (lam : ℂ) (x : ℕ → ℂ) : Prop :=
  ∀ k < n, principalOp h r x (k + 1) + (lam * (w k : ℂ) - (q k : ℂ)) * x (k + 1) = 0

/-- Definitional unfolding of `SatisfiesSLDiffEq`. -/
lemma satisfiesSLDiffEq_def (h r w q : ℕ → ℝ) (n : ℕ) (lam : ℂ) (x : ℕ → ℂ) :
    SatisfiesSLDiffEq h r w q n lam x =
      (∀ k < n, principalOp h r x (k + 1) +
        (lam * (w k : ℂ) - (q k : ℂ)) * x (k + 1) = 0) := rfl

/-- Full complex Dirichlet Sturm--Liouville boundary value problem. -/
def IsSturmLiouvilleSol (h r w q : ℕ → ℝ) (n : ℕ) (lam : ℂ) (x : ℕ → ℂ) : Prop :=
  SatisfiesSLDiffEq h r w q n lam x ∧ IsDirichletOn n x

/-- Definitional unfolding of `IsSturmLiouvilleSol`. -/
lemma isSturmLiouvilleSol_def (h r w q : ℕ → ℝ) (n : ℕ) (lam : ℂ) (x : ℕ → ℂ) :
    IsSturmLiouvilleSol h r w q n lam x =
      (SatisfiesSLDiffEq h r w q n lam x ∧ IsDirichletOn n x) := rfl

/-- Operator form $(\mathcal{A} x)_{k+1} = \lambda (W x)_{k+1}$ equivalence for Dirichlet
solutions. -/
theorem isSturmLiouvilleSol_iff_opEq (h r w q : ℕ → ℝ) (n : ℕ) (lam : ℂ) (x : ℕ → ℂ) :
    IsSturmLiouvilleSol h r w q n lam x ↔
      (∀ k < n, sturmOp h r q x (k + 1) = lam * weightOp w x (k + 1)) ∧
        IsDirichletOn n x := by
  simp only [IsSturmLiouvilleSol, SatisfiesSLDiffEq, sturmOp_succ, weightOp_succ, principalOp_succ]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨fun k hk ↦ ?_, h2⟩
  · have hstep := h1 k hk
    linear_combination -hstep
  · have hstep := h1 k hk
    linear_combination -hstep

/-- Eigenvalue predicate for the discrete Sturm--Liouville Dirichlet problem. -/
def IsEigenvalue (h r w q : ℕ → ℝ) (n : ℕ) (lam : ℂ) : Prop :=
  ∃ x : ℕ → ℂ, IsNontrivialOn n x ∧ IsSturmLiouvilleSol h r w q n lam x

/-- Definitional unfolding of `IsEigenvalue`. -/
lemma isEigenvalue_def (h r w q : ℕ → ℝ) (n : ℕ) (lam : ℂ) :
    IsEigenvalue h r w q n lam =
      (∃ x : ℕ → ℂ, IsNontrivialOn n x ∧ IsSturmLiouvilleSol h r w q n lam x) := rfl

/-- Real Dirichlet boundary condition predicate `x 0 = 0 ∧ x (n + 1) = 0`. -/
def IsDirichletOnR (n : ℕ) (x : ℕ → ℝ) : Prop :=
  x 0 = 0 ∧ x (n + 1) = 0

/-- Definitional unfolding of `IsDirichletOnR`. -/
lemma isDirichletOnR_def (n : ℕ) (x : ℕ → ℝ) :
    IsDirichletOnR n x = (x 0 = 0 ∧ x (n + 1) = 0) := rfl

/-- Nontriviality of a real sequence on `{0, ..., n + 1}`. -/
def IsNontrivialOnR (n : ℕ) (x : ℕ → ℝ) : Prop :=
  ∃ k ≤ n + 1, x k ≠ 0

/-- Definitional unfolding of `IsNontrivialOnR`. -/
lemma isNontrivialOnR_def (n : ℕ) (x : ℕ → ℝ) :
    IsNontrivialOnR n x = (∃ k ≤ n + 1, x k ≠ 0) := rfl

/-- Real difference equation $\Delta_h(r_k \Delta_h x_k) + (\lambda w_k - q_k) x_{k+1} = 0$ for
$k = 0, \dots, n - 1$. -/
def SatisfiesSLDiffEqR (h r w q : ℕ → ℝ) (n : ℕ) (lam : ℝ) (x : ℕ → ℝ) : Prop :=
  ∀ k < n, deltaH h (fun j ↦ r j * deltaH h x j) k + (lam * w k - q k) * x (k + 1) = 0

/-- Definitional unfolding of `SatisfiesSLDiffEqR`. -/
lemma satisfiesSLDiffEqR_def (h r w q : ℕ → ℝ) (n : ℕ) (lam : ℝ) (x : ℕ → ℝ) :
    SatisfiesSLDiffEqR h r w q n lam x =
      (∀ k < n, deltaH h (fun j ↦ r j * deltaH h x j) k +
        (lam * w k - q k) * x (k + 1) = 0) := rfl

/-- Real Dirichlet Sturm--Liouville boundary value problem. -/
def IsSturmLiouvilleSolR (h r w q : ℕ → ℝ) (n : ℕ) (lam : ℝ) (x : ℕ → ℝ) : Prop :=
  SatisfiesSLDiffEqR h r w q n lam x ∧ IsDirichletOnR n x

/-- Definitional unfolding of `IsSturmLiouvilleSolR`. -/
lemma isSturmLiouvilleSolR_def (h r w q : ℕ → ℝ) (n : ℕ) (lam : ℝ) (x : ℕ → ℝ) :
    IsSturmLiouvilleSolR h r w q n lam x =
      (SatisfiesSLDiffEqR h r w q n lam x ∧ IsDirichletOnR n x) := rfl

/-- Embedding a real solution into `ℕ → ℂ` preserves `IsSturmLiouvilleSol`. -/
theorem isSturmLiouvilleSolR_iff_complex (h r w q : ℕ → ℝ) (n : ℕ) (lam : ℝ) (x : ℕ → ℝ) :
    IsSturmLiouvilleSolR h r w q n lam x ↔
      IsSturmLiouvilleSol h r w q n (lam : ℂ) (fun k ↦ (x k : ℂ)) := by
  simp only [IsSturmLiouvilleSolR, SatisfiesSLDiffEqR, IsDirichletOnR,
    IsSturmLiouvilleSol, SatisfiesSLDiffEq, IsDirichletOn, principalOp_succ]
  constructor
  · rintro ⟨hde, h0, hN⟩
    refine ⟨fun k hk ↦ ?_, by simp [h0], by simp [hN]⟩
    have hk_eq := hde k hk
    have hcast :
        deltaH (fun j ↦ (h j : ℂ))
            (fun j ↦ (r j : ℂ) * deltaH (fun m ↦ (h m : ℂ)) (fun m ↦ (x m : ℂ)) j) k +
          ((lam : ℂ) * (w k : ℂ) - (q k : ℂ)) * (x (k + 1) : ℂ) =
        ((deltaH h (fun j ↦ r j * deltaH h x j) k +
          (lam * w k - q k) * x (k + 1) : ℝ) : ℂ) := by
      simp [deltaH]
    rw [hcast, hk_eq, Complex.ofReal_zero]
  · rintro ⟨hde, h0, hN⟩
    refine ⟨fun k hk ↦ ?_, Complex.ofReal_eq_zero.mp h0, Complex.ofReal_eq_zero.mp hN⟩
    have hk_eq := hde k hk
    have hcast :
        deltaH (fun j ↦ (h j : ℂ))
            (fun j ↦ (r j : ℂ) * deltaH (fun m ↦ (h m : ℂ)) (fun m ↦ (x m : ℂ)) j) k +
          ((lam : ℂ) * (w k : ℂ) - (q k : ℂ)) * (x (k + 1) : ℂ) =
        ((deltaH h (fun j ↦ r j * deltaH h x j) k +
          (lam * w k - q k) * x (k + 1) : ℝ) : ℂ) := by
      simp [deltaH]
    rw [hcast, Complex.ofReal_eq_zero] at hk_eq
    exact hk_eq

/-- A real nontrivial solution yields an eigenvalue `(lam : ℂ)`. -/
theorem isEigenvalue_of_real {h r w q : ℕ → ℝ} {n : ℕ} {lam : ℝ} {x : ℕ → ℝ}
    (hne : IsNontrivialOnR n x) (hsol : IsSturmLiouvilleSolR h r w q n lam x) :
    IsEigenvalue h r w q n (lam : ℂ) := by
  refine ⟨fun k ↦ (x k : ℂ), ?_, (isSturmLiouvilleSolR_iff_complex h r w q n lam x).mp hsol⟩
  rcases hne with ⟨k, hk, hxk⟩
  exact ⟨k, hk, Complex.ofReal_ne_zero.mpr hxk⟩

end ProblemFormulation

section ErrataWitness

/-- Counterexample showing that, on complex Dirichlet sequences, the unconjugated sum
$\sum_{k=0}^n h_k (\mathcal{L}_0 y)_{k+1} \overline{x_{k+1}}$ equals
`slInner h n (principalOp h r y) x` rather than `slInner h n x (principalOp h r y)`, and differs
from `slInner h n (principalOp h r x) y` even when all standing assumptions (`0 < h`, `r ≠ 0`,
`0 < w`) hold. -/
theorem lem_opL0_proof_conj_counterexample :
    ∃ (h r w : ℕ → ℝ) (n : ℕ) (x y : ℕ → ℂ),
      (∀ k, 0 < h k) ∧ (∀ k, r k ≠ 0) ∧ (∀ k, 0 < w k) ∧
        IsDirichletOn n x ∧ IsDirichletOn n y ∧
        slInner h n x (principalOp h r y) ≠
          ∑ k ∈ Finset.range (n + 1),
            (h k : ℂ) * principalOp h r y (k + 1) * star (x (k + 1)) ∧
        slInner h n (principalOp h r x) y ≠
          ∑ k ∈ Finset.range (n + 1),
            (h k : ℂ) * principalOp h r y (k + 1) * star (x (k + 1)) := by
  let h : ℕ → ℝ := fun _ ↦ 1
  let r : ℕ → ℝ := fun _ ↦ 1
  let w : ℕ → ℝ := fun _ ↦ 1
  let x : ℕ → ℂ := fun k ↦ if k = 1 then 1 else 0
  let y : ℕ → ℂ := fun k ↦ if k = 1 then Complex.I else 0
  refine ⟨h, r, w, 1, x, y, fun _ ↦ zero_lt_one, fun _ ↦ one_ne_zero, fun _ ↦ zero_lt_one,
    ?_, ?_, ?_, ?_⟩
  · exact ⟨by simp [x], by simp [x]⟩
  · exact ⟨by simp [y], by simp [y]⟩
  · have h_lhs : slInner h 1 x (principalOp h r y) = 2 * Complex.I := by
      rw [slInner_apply, Finset.sum_range_succ, Finset.sum_range_one]
      simp [h, r, x, y, deltaH_apply]
      ring
    have h_rhs :
        ∑ k ∈ Finset.range 2, (h k : ℂ) * principalOp h r y (k + 1) * star (x (k + 1)) =
          -(2 * Complex.I) := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp [h, r, x, y, deltaH_apply]
      ring
    rw [h_lhs, h_rhs]
    intro heq
    have him := congrArg Complex.im heq
    norm_num at him
  · have h_lhs : slInner h 1 (principalOp h r x) y = 2 * Complex.I := by
      rw [slInner_apply, Finset.sum_range_succ, Finset.sum_range_one]
      simp [h, r, x, y, deltaH_apply]
      ring
    have h_rhs :
        ∑ k ∈ Finset.range 2, (h k : ℂ) * principalOp h r y (k + 1) * star (x (k + 1)) =
          -(2 * Complex.I) := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp [h, r, x, y, deltaH_apply]
      ring
    rw [h_lhs, h_rhs]
    intro heq
    have him := congrArg Complex.im heq
    norm_num at him

end ErrataWitness

end

end Papers.arxiv_2607_15300
