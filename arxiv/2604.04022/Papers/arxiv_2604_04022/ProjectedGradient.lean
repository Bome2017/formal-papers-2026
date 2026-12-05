module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashkan Javaherian, "A
   Reciprocity-Law-Compliant Photoacoustic Forward-Adjoint Operator", arXiv:2604.04022,
   https://arxiv.org/abs/2604.04022. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Positivity-Constrained Least-Squares Minimization (`arXiv:2604.04022`)

Formalizes the positivity-constrained least-squares objective functional $\chi[p_0]$, its Fréchet
gradient formula in terms of the adjoint PAT operator, the projected gradient descent iteration
$p_0^{n+1} = \max(p_0^n + \tau d^n, 0)$, monotone objective decrease, first-order variational
optimality at fixed points, and the relative discrepancy / error metrics.

## Main declarations

- `Papers.arxiv_2604_04022.patObjective`: least-squares objective functional
  $\chi[p_0] = \|F p_0 - y_{\mathrm{meas}}\|^2$.
- `Papers.arxiv_2604_04022.patGradDirection`: negative gradient step direction
  $d = -2 F^*(F p_0 - y_{\mathrm{meas}})$.
- `Papers.arxiv_2604_04022.hasFDerivAt_patObjective`, `patObjective_sub_eq`: Fréchet
  differentiability and exact quadratic expansion of $\chi$.
- `Papers.arxiv_2604_04022.posPartProj`, `posPartProj_variational`: pointwise nonnegative
  projection $\max(\cdot, 0)$ and its variational inequality characterization.
- `Papers.arxiv_2604_04022.pgdStep`, `patObjective_pgdStep_le`, `pgdStep_fixedPoint_iff`:
  projected gradient descent update, monotone decrease of $\chi[p_0^n]$ for $\tau\|F\|^2 \le 1$,
  and equivalence of fixed points with the first-order optimality inequality.
- `Papers.arxiv_2604_04022.relativeDiscrepancyPercent`, `relativeErrorPercent`: relative
  adjoint-consistency discrepancy $RD(\%)$ and image-reconstruction relative error $RE^n(\%)$.

## Source correspondence

- `main.tex`, Section 3.2 (`\label{eq:objective-function}`, lines 298–326): `patObjective`,
  `patGradDirection`, `pgdStep`, `patObjective_pgdStep_le`.
- `main.tex`, Section 4.1 (`\label{eq:inner-product-test-measure}`,
  lines 552–556): `relativeDiscrepancyPercent`.
- `main.tex`, Section 4.2.2 (lines 624–628):
  `relativeErrorPercent`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_04022

/-! ### Least-Squares Objective Functional and Fréchet Gradient -/

/-- Scaled positivity-constrained least-squares objective functional
(Section 3.2, Eq. `\label{eq:objective-function}`):
$$\chi[p_0] = \|F[p_0] - y_{\mathrm{meas}}\|^2.$$ -/
def patObjective {H Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (F : H →L[ℝ] Y) (yMeas : Y) (p : H) : ℝ :=
  ‖F p - yMeas‖ ^ 2

/-- Unfolding lemma for `patObjective`. -/
theorem patObjective_def {H Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (F : H →L[ℝ] Y) (yMeas : Y) (p : H) :
    patObjective F yMeas p = ‖F p - yMeas‖ ^ 2 :=
  rfl

/-- Nonnegativity of `patObjective`. -/
theorem patObjective_nonneg {H Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (F : H →L[ℝ] Y) (yMeas : Y) (p : H) :
    0 ≤ patObjective F yMeas p :=
  sq_nonneg _

/-- Negative gradient step direction (Section 3.2, Eq. `\label{eq:step-direction}`):
$$d = -2\,F^*\!\left(F[p_0] - y_{\mathrm{meas}}\right).$$ -/
noncomputable def patGradDirection {H Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (F : H →L[ℝ] Y) (yMeas : Y) (p : H) : H :=
  -((2 : ℝ) • ContinuousLinearMap.adjoint F (F p - yMeas))

/-- Fréchet derivative of `patObjective F yMeas` at `p`, represented via the Riesz map
`innerSL ℝ (2 • F* (F p - yMeas))`. -/
theorem hasFDerivAt_patObjective {H Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (F : H →L[ℝ] Y) (yMeas : Y) (p : H) :
    HasFDerivAt (patObjective F yMeas)
      (innerSL ℝ ((2 : ℝ) • ContinuousLinearMap.adjoint F (F p - yMeas))) p := by
  have hsub : HasFDerivAt (fun x ↦ F x - yMeas) F p :=
    F.hasFDerivAt.sub_const yMeas
  have hsq := hsub.norm_sq
  have heq : ((2 : ℕ) • (innerSL ℝ (F p - yMeas)).comp F) =
      innerSL ℝ ((2 : ℝ) • ContinuousLinearMap.adjoint F (F p - yMeas)) := by
    ext h
    simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      nsmul_eq_mul, Nat.cast_ofNat, real_inner_smul_left]
    rw [ContinuousLinearMap.adjoint_inner_left]
  rwa [heq] at hsq

/-- Exact quadratic expansion of `patObjective`:
$$\chi[q] - \chi[p] =
\langle 2\,F^*(F p - y_{\mathrm{meas}}),\, q - p \rangle + \|F(q - p)\|^2.$$ -/
theorem patObjective_sub_eq {H Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (F : H →L[ℝ] Y) (yMeas : Y) (p q : H) :
    patObjective F yMeas q - patObjective F yMeas p =
      inner ℝ ((2 : ℝ) • ContinuousLinearMap.adjoint F (F p - yMeas)) (q - p) +
        ‖F (q - p)‖ ^ 2 := by
  simp only [patObjective_def]
  have hdecomp : F q - yMeas = (F p - yMeas) + F (q - p) := by
    rw [map_sub]
    abel
  rw [hdecomp, norm_add_sq_real, real_inner_smul_left,
    ContinuousLinearMap.adjoint_inner_left]
  ring

/-! ### Nonnegative Cone Projection and Projected Gradient Descent -/

/-- Pointwise projection onto the nonnegative orthant $v \mapsto \max(v, 0)$. -/
def posPartProj {ι : Type*} (v : ι → ℝ) : ι → ℝ :=
  fun i ↦ max (v i) 0

/-- Every entry of `posPartProj v` is nonnegative. -/
theorem posPartProj_nonneg {ι : Type*} (v : ι → ℝ) (i : ι) :
    0 ≤ posPartProj v i :=
  le_max_right (v i) 0

/-- `posPartProj` fixes vectors that are already componentwise nonnegative. -/
theorem posPartProj_eq_self {ι : Type*} {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) :
    posPartProj v = v := by
  ext i
  exact max_eq_left (hv i)

/-- Idempotence of `posPartProj`. -/
@[simp]
theorem posPartProj_idempotent {ι : Type*} (v : ι → ℝ) :
    posPartProj (posPartProj v) = posPartProj v :=
  posPartProj_eq_self (posPartProj_nonneg v)

/-- Variational inequality characterizing the Euclidean projection `posPartProj v` onto the
nonnegative cone $\{w : \forall i, 0 \le w_i\}$:
$$\sum_i (v_i - \max(v_i, 0))(w_i - \max(v_i, 0)) \le 0.$$ -/
theorem posPartProj_variational {ι : Type*} [Fintype ι] (v w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∑ i : ι, (v i - posPartProj v i) * (w i - posPartProj v i) ≤ 0 := by
  refine Finset.sum_nonpos fun i _ ↦ ?_
  dsimp [posPartProj]
  rcases le_total (v i) 0 with hle | hge
  · rw [max_eq_right hle]
    have hw0 : 0 ≤ w i := hw i
    nlinarith
  · rw [max_eq_left hge]
    simp

/-- One step of projected gradient descent on `EuclideanSpace ℝ ι`
(Section 3.2, Eq. `\label{eq:iterate}`):
$$p^{n+1} = \max(p^n + \tau d^n,\, 0).$$ -/
noncomputable def pgdStep {ι Y : Type*} [Fintype ι]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (F : EuclideanSpace ℝ ι →L[ℝ] Y) (yMeas : Y) (τ : ℝ)
    (p : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (WithLp.equiv 2 (ι → ℝ)).symm
    (posPartProj (fun i ↦ p.ofLp i + τ * (patGradDirection F yMeas p).ofLp i))

/-- Every projected gradient descent iterate satisfies $p^{n+1} \ge 0$ componentwise. -/
theorem pgdStep_nonneg {ι Y : Type*} [Fintype ι]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (F : EuclideanSpace ℝ ι →L[ℝ] Y) (yMeas : Y) (τ : ℝ)
    (p : EuclideanSpace ℝ ι) (i : ι) :
    0 ≤ (pgdStep F yMeas τ p).ofLp i := by
  unfold pgdStep
  simp only [WithLp.equiv_symm_apply]
  exact posPartProj_nonneg _ i

/-- Monotone decrease of the least-squares objective $\chi[p_0^n]$ under projected gradient
descent whenever $p^n \ge 0$, $0 < \tau$, and $\tau \|F\|^2 \le 1$
(formalizing the monotone descent shown in Figure 3(e), line 624). -/
theorem patObjective_pgdStep_le {ι Y : Type*} [Fintype ι]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (F : EuclideanSpace ℝ ι →L[ℝ] Y) (yMeas : Y) {τ : ℝ} (hτ : 0 < τ)
    (hstep : τ * ‖F‖ ^ 2 ≤ 1) {p : EuclideanSpace ℝ ι} (hp : ∀ i, 0 ≤ p.ofLp i) :
    patObjective F yMeas (pgdStep F yMeas τ p) ≤ patObjective F yMeas p := by
  set pNext := pgdStep F yMeas τ p
  set g := (2 : ℝ) • ContinuousLinearMap.adjoint F (F p - yMeas)
  have hvar := posPartProj_variational
    (fun i ↦ p.ofLp i + τ * (patGradDirection F yMeas p).ofLp i) p.ofLp hp
  have hinner_grad : τ * inner ℝ g (pNext - p) ≤ -‖pNext - p‖ ^ 2 := by
    have hcoord : ∀ i : ι,
        ((p.ofLp i + τ * (patGradDirection F yMeas p).ofLp i) -
          posPartProj (fun j ↦ p.ofLp j + τ * (patGradDirection F yMeas p).ofLp j) i) *
          (p.ofLp i -
            posPartProj (fun j ↦ p.ofLp j + τ * (patGradDirection F yMeas p).ofLp j) i) =
        (pNext.ofLp i - p.ofLp i) ^ 2 + τ * (g.ofLp i * (pNext.ofLp i - p.ofLp i)) := by
      intro i
      have hpNext_i : pNext.ofLp i =
          posPartProj (fun j ↦ p.ofLp j + τ * (patGradDirection F yMeas p).ofLp j) i := rfl
      have hdir_i : (patGradDirection F yMeas p).ofLp i = -g.ofLp i := by
        simp [patGradDirection, g]
      rw [← hpNext_i, hdir_i]
      ring
    simp_rw [hcoord] at hvar
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hvar
    have hnorm_sq : ‖pNext - p‖ ^ 2 = ∑ i : ι, (pNext.ofLp i - p.ofLp i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Real.norm_eq_abs, sq_abs]
    have hinner_eq : inner ℝ g (pNext - p) = ∑ i : ι, g.ofLp i * (pNext.ofLp i - p.ofLp i) := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [mul_comm]
    rw [← hnorm_sq, ← hinner_eq] at hvar
    linarith
  have hop : ‖F (pNext - p)‖ ^ 2 ≤ ‖F‖ ^ 2 * ‖pNext - p‖ ^ 2 := by
    calc
      ‖F (pNext - p)‖ ^ 2 ≤ (‖F‖ * ‖pNext - p‖) ^ 2 := by
        gcongr
        exact F.le_opNorm (pNext - p)
      _ = ‖F‖ ^ 2 * ‖pNext - p‖ ^ 2 := by ring
  have hsub := patObjective_sub_eq F yMeas p pNext
  have hτ_inv : inner ℝ g (pNext - p) + ‖F‖ ^ 2 * ‖pNext - p‖ ^ 2 ≤ 0 := by
    have h1 : τ * (inner ℝ g (pNext - p) + ‖F‖ ^ 2 * ‖pNext - p‖ ^ 2) ≤
        (τ * ‖F‖ ^ 2 - 1) * ‖pNext - p‖ ^ 2 := by
      nlinarith
    have h2 : (τ * ‖F‖ ^ 2 - 1) * ‖pNext - p‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
    have h3 : τ * (inner ℝ g (pNext - p) + ‖F‖ ^ 2 * ‖pNext - p‖ ^ 2) ≤ 0 := le_trans h1 h2
    exact nonpos_of_mul_nonpos_right h3 hτ
  linarith

/-- First-order variational optimality characterization of projected gradient fixed points:
for $p \ge 0$ and $\tau > 0$, $p$ is a fixed point of `pgdStep F yMeas τ` if and only if
$$\forall w \ge 0,\quad \langle 2\,F^*(F p - y_{\mathrm{meas}}),\, w - p \rangle \ge 0.$$ -/
theorem pgdStep_fixedPoint_iff {ι Y : Type*} [Fintype ι]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (F : EuclideanSpace ℝ ι →L[ℝ] Y) (yMeas : Y) {τ : ℝ} (hτ : 0 < τ)
    {p : EuclideanSpace ℝ ι} (hp : ∀ i, 0 ≤ p.ofLp i) :
    pgdStep F yMeas τ p = p ↔
      ∀ w : EuclideanSpace ℝ ι, (∀ i, 0 ≤ w.ofLp i) →
        0 ≤ inner ℝ ((2 : ℝ) • ContinuousLinearMap.adjoint F (F p - yMeas)) (w - p) := by
  classical
  set g := (2 : ℝ) • ContinuousLinearMap.adjoint F (F p - yMeas)
  constructor
  · intro hfix w hw
    have hvar := posPartProj_variational
      (fun i ↦ p.ofLp i + τ * (patGradDirection F yMeas p).ofLp i) w.ofLp hw
    have hcoord : ∀ i : ι,
        ((p.ofLp i + τ * (patGradDirection F yMeas p).ofLp i) -
          posPartProj (fun j ↦ p.ofLp j + τ * (patGradDirection F yMeas p).ofLp j) i) *
          (w.ofLp i -
            posPartProj (fun j ↦ p.ofLp j + τ * (patGradDirection F yMeas p).ofLp j) i) =
        -τ * (g.ofLp i * (w.ofLp i - p.ofLp i)) := by
      intro i
      have hp_i : posPartProj (fun j ↦ p.ofLp j + τ * (patGradDirection F yMeas p).ofLp j) i =
          p.ofLp i := congrArg (fun q : EuclideanSpace ℝ ι ↦ q.ofLp i) hfix
      have hdir_i : (patGradDirection F yMeas p).ofLp i = -g.ofLp i := by
        simp [patGradDirection, g]
      rw [hp_i, hdir_i]
      ring
    simp_rw [hcoord, ← Finset.mul_sum] at hvar
    have hinner_eq : inner ℝ g (w - p) = ∑ i : ι, g.ofLp i * (w.ofLp i - p.ofLp i) := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [mul_comm]
    rw [hinner_eq]
    nlinarith
  · intro hopt
    ext i
    have htest : ∀ val : ℝ, 0 ≤ val → 0 ≤ g.ofLp i * (val - p.ofLp i) := by
      intro val hval
      let w : EuclideanSpace ℝ ι :=
        (WithLp.equiv 2 (ι → ℝ)).symm (Function.update p.ofLp i val)
      have hw : ∀ j, 0 ≤ w.ofLp j := by
        intro j
        by_cases hji : j = i
        · subst hji
          simpa [w] using hval
        · simp [w, Function.update_of_ne hji, hp j]
      have hSingle := hopt w hw
      have hinner_eq : inner ℝ g (w - p) = g.ofLp i * (val - p.ofLp i) := by
        rw [PiLp.inner_apply, Finset.sum_eq_single i]
        · simp [w, mul_comm]
        · intro j _ hji
          simp [w, Function.update_of_ne hji]
        · intro hi
          exact False.elim (hi (Finset.mem_univ i))
      rwa [hinner_eq] at hSingle
    have hg_nonneg : 0 ≤ g.ofLp i := by
      have h1 := htest (p.ofLp i + 1) (by linarith [hp i])
      linarith
    have hgp_eq : g.ofLp i * p.ofLp i = 0 := by
      have h0 := htest 0 le_rfl
      have hle : g.ofLp i * p.ofLp i ≤ 0 := by linarith
      exact le_antisymm hle (mul_nonneg hg_nonneg (hp i))
    have hpgd_i : (pgdStep F yMeas τ p).ofLp i = max (p.ofLp i - τ * g.ofLp i) 0 := by
      have hdir_i : (patGradDirection F yMeas p).ofLp i = -g.ofLp i := by
        simp [patGradDirection, g]
      change max (p.ofLp i + τ * (patGradDirection F yMeas p).ofLp i) 0 = _
      rw [hdir_i]
      ring_nf
    rw [hpgd_i]
    rcases eq_or_lt_of_le (hp i) with hp0 | hp_pos
    · rw [← hp0]
      simp only [zero_sub, max_eq_right_iff, Left.neg_nonpos_iff]
      exact mul_nonneg (le_of_lt hτ) hg_nonneg
    · have hg0 : g.ofLp i = 0 := (mul_eq_zero.mp hgp_eq).resolve_right hp_pos.ne'
      rw [hg0, mul_zero, sub_zero, max_eq_left (le_of_lt hp_pos)]

/-! ### Relative Discrepancy and Reconstruction Error Metrics (Eqs. 30–31) -/

/-- Relative discrepancy percentage $RD(\%)$ measuring inner-product consistency between
left-hand side $LHS$ and right-hand side $RHS$
(Section 4.1, Eq. `\label{eq:inner-product-test-measure}`):
$$RD(\%) = \frac{\|LHS - RHS\|}{\|LHS\|} \times 100.$$ -/
noncomputable def relativeDiscrepancyPercent {E : Type*} [NormedAddCommGroup E]
    (lhs rhs : E) : ℝ :=
  (‖lhs - rhs‖ / ‖lhs‖) * 100

/-- Nonnegativity of `relativeDiscrepancyPercent`. -/
theorem relativeDiscrepancyPercent_nonneg {E : Type*} [NormedAddCommGroup E]
    (lhs rhs : E) :
    0 ≤ relativeDiscrepancyPercent lhs rhs := by
  unfold relativeDiscrepancyPercent
  positivity

/-- Exact inner-product agreement ($LHS = RHS$) implies $RD(\%) = 0$. -/
theorem relativeDiscrepancyPercent_eq_zero {E : Type*} [NormedAddCommGroup E]
    (x : E) :
    relativeDiscrepancyPercent x x = 0 := by
  simp [relativeDiscrepancyPercent]

/-- Relative reconstruction error percentage $RE^n(\%)$ against the ground-truth phantom
(Section 4.2.2, Eq. 31):
$$RE^n(\%) = \frac{\|(p_0^n)_{\mathrm{interp}} - (p_0)_{\mathrm{phantom}}\|}
{\|(p_0)_{\mathrm{phantom}}\|} \times 100.$$ -/
noncomputable def relativeErrorPercent {E : Type*} [NormedAddCommGroup E]
    (pInterp pPhantom : E) : ℝ :=
  (‖pInterp - pPhantom‖ / ‖pPhantom‖) * 100

/-- Nonnegativity of `relativeErrorPercent`. -/
theorem relativeErrorPercent_nonneg {E : Type*} [NormedAddCommGroup E]
    (pInterp pPhantom : E) :
    0 ≤ relativeErrorPercent pInterp pPhantom := by
  unfold relativeErrorPercent
  positivity

end Papers.arxiv_2604_04022
