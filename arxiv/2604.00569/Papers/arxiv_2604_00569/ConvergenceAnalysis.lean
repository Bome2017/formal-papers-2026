module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zhuoqing Zheng, Junshan Yin, Shaofu Yang, and
Xuyang Wu, "An Accelerated Proximal Bundle Method with Momentum", arXiv:2604.00569 (v1),
https://arxiv.org/abs/2604.00569v1. Original paper copyright (c) 2026 Zhuoqing Zheng, Junshan Yin,
Shaofu Yang, and Xuyang Wu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2604_00569.BundleModels
public import Papers.arxiv_2604_00569.SubproblemDuality

/-!
# Convergence Analysis of the Accelerated Proximal Bundle Method

This module formalizes Section III, Appendices B–C, and the least-squares formulation of
Section IV of `arXiv:2604.00569v1` on $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`).

## Main declarations

* `Papers.arxiv_2604_00569.IsAPBMProblem`: standing problem assumption (Assumption 2) that
  $f : \mathbb{R}^n \to \mathbb{R}$ is globally convex, $L$-smooth ($L > 0$), and attains a
  global minimum at $x^\star \in \mathbb{R}^n$.
* `Papers.arxiv_2604_00569.apbmStep_apply_le_proxBundleObj`,
  `Papers.arxiv_2604_00569.proxBundleObj_le_obj_add_half_norm_sq`,
  `Papers.arxiv_2604_00569.apbm_three_point_descent_norm`,
  `Papers.arxiv_2604_00569.apbm_three_point_descent_inner`: step-wise majorization and three-point
  descent bounds (`\eqref{eq:Lk-1}`, `\eqref{eq:Lk-2}`, `\eqref{eq:A}`, `\eqref{eq:111}`,
  `\eqref{eq:222}`).
* `Papers.arxiv_2604_00569.apbmPotential`,
  `Papers.arxiv_2604_00569.apbmPotential_succ_le`,
  `Papers.arxiv_2604_00569.apbmPotential_le_one`,
  `Papers.arxiv_2604_00569.apbmPotential_one_le`: Lyapunov potential sequence and telescoping
  monotonicity (`\eqref{eq:NNN}`).
* `Papers.arxiv_2604_00569.apbm_sublinear_tk`: Theorem 1 (`\label{theo:sublinear}`,
  `\eqref{eq:result-tk}`), establishing $f(x^k) - f(x^\star) \le L \|x^0 - x^\star\|^2 / (2 t_k^2)$
  for all $k \ge 1$.
* `Papers.arxiv_2604_00569.apbm_momentum_lower_bound`: Lemma 2 (`\label{lem:tk}`,
  `\eqref{eq:tk_geq_k+1}`), proving $t_k \ge (k + 1) / 2$ for all $k \ge 1$.
* `Papers.arxiv_2604_00569.apbm_convergence_rate`: Corollary 1 (`\label{cor:APBM}`,
  `\eqref{eq:result}`), proving $f(x^k) - f(x^\star) \le 2 L \|x^0 - x^\star\|^2 / (k + 1)^2$
  for all $k \ge 0$.
* `Papers.arxiv_2604_00569.polyakAPBM_convergence_rate`,
  `Papers.arxiv_2604_00569.cuttingPlaneAPBM_convergence_rate`,
  `Papers.arxiv_2604_00569.polyakCuttingPlaneAPBM_convergence_rate`,
  `Papers.arxiv_2604_00569.twoCutAPBM_convergence_rate`: end-to-end $O(1/k^2)$ convergence rates
  for APBM instantiated with each of the four surrogate models in Section II-B.
* `Papers.arxiv_2604_00569.leastSquaresObj`,
  `Papers.arxiv_2604_00569.isLSmooth_leastSquaresObj`,
  `Papers.arxiv_2604_00569.exists_nondegenerate_apbm_leastSquares_witness`: Section IV
  least-squares objective `\eqref{problem:LS}` with smoothness constant $L = \|E\|^2 / N$ and a
  concrete non-degenerate 2D instance jointly satisfying all assumptions.

## Source correspondence

Read against `root.tex`:

* Section III (`\label{sec:convergence}`,
  `\eqref{eq:result-tk}`, `\eqref{eq:tk_geq_k+1}`,
  `\eqref{eq:result}`, lines 301–355): `IsAPBMProblem`, `apbm_sublinear_tk`,
  `apbm_momentum_lower_bound`, `apbm_convergence_rate`.
* Appendices B–C (`\label{appe:theo1}`, `\eqref{eq:Lk-1}`–`\eqref{eq:NNN}`,
  `\eqref{eq:result-1}`–`\eqref{eq:result-2}`, lines 472–571):
  `apbmStep_apply_le_proxBundleObj`, `proxBundleObj_le_obj_add_half_norm_sq`,
  `apbm_three_point_descent_norm`, `apbm_three_point_descent_inner`, `apbmPotential`,
  `apbmPotential_succ_le`, `apbmPotential_le_one`, `apbmPotential_one_le`, `apbm_sublinear_tk`,
  `apbm_convergence_rate`.
* Section IV (`\label{sec:numrical}`, `\eqref{problem:LS}`, Fig. 2(b) & 3(b) captions, lines
  369, 385, 391–404): `leastSquaresObj`, `convexOn_leastSquaresObj`,
  `hasGradientAt_leastSquaresObj`, `isLSmooth_leastSquaresObj`, `isMinOn_leastSquaresObj_of_eq`,
  `exists_nondegenerate_apbm_leastSquares_witness`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology
open scoped BigOperators Matrix RealInnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2604_00569

/-! ### Standing Problem Assumptions (Assumption 2) -/

section ProblemAssumptions

variable {n : ℕ}

/-- Standing problem assumption (Assumption 2): $f : \mathbb{R}^n \to \mathbb{R}$ is globally
convex, $L$-smooth for some $L > 0$, and attains a global minimum at $x^\star \in \mathbb{R}^n$. -/
def IsAPBMProblem (L : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  ConvexOn ℝ univ f ∧ IsLSmooth L f ∧ IsMinOn f univ xStar

/-- Definitional unfolding of `Papers.arxiv_2604_00569.IsAPBMProblem`. -/
theorem isAPBMProblem_def (L : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    IsAPBMProblem L f xStar = (ConvexOn ℝ univ f ∧ IsLSmooth L f ∧ IsMinOn f univ xStar) := by
  rfl

@[simp, grind =]
theorem isAPBMProblem_iff {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} :
    IsAPBMProblem L f xStar ↔ ConvexOn ℝ univ f ∧ IsLSmooth L f ∧ IsMinOn f univ xStar :=
  Iff.rfl

/-- Global convexity of $f$ under `IsAPBMProblem`. -/
theorem IsAPBMProblem.convexOn {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} (h : IsAPBMProblem L f xStar) : ConvexOn ℝ univ f :=
  h.1

/-- Global $L$-smoothness of $f$ under `IsAPBMProblem`. -/
theorem IsAPBMProblem.isLSmooth {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} (h : IsAPBMProblem L f xStar) : IsLSmooth L f :=
  h.2.1

/-- Global optimality of $x^\star$ under `IsAPBMProblem`. -/
theorem IsAPBMProblem.isMinOn {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} (h : IsAPBMProblem L f xStar) : IsMinOn f univ xStar :=
  h.2.2

/-- Positivity $0 < L$ under `IsAPBMProblem`. -/
theorem IsAPBMProblem.pos {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} (h : IsAPBMProblem L f xStar) : 0 < L :=
  h.isLSmooth.pos

/-- Global Fréchet differentiability of $f$ under `IsAPBMProblem`. -/
theorem IsAPBMProblem.differentiable {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} (h : IsAPBMProblem L f xStar) : Differentiable ℝ f :=
  h.isLSmooth.differentiable

end ProblemAssumptions

/-! ### Step-wise Descent, Lyapunov Potential, Theorem 1, Lemma 2, and Corollary 1 -/

section ConvergenceTheorems

variable {n : ℕ}

/-- Upper bound $f(x^{k+1}) \le \phi^{k+1}(x^{k+1})$ (`\eqref{eq:Lk-1}`) combining the first-order
cutting-plane bound on $\hat{f}^{k+1}$ with quadratic descent of $L$-smooth $f$. -/
theorem apbmStep_apply_le_proxBundleObj {L : ℝ} {f fHatNext : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsLSmooth L f) {yNext xNext : EuclideanSpace ℝ (Fin n)}
    (hmod : IsBundleModel f yNext fHatNext) :
    f xNext ≤ proxBundleObj L fHatNext yNext xNext := by
  have h1 : f yNext + ⟪gradient f yNext, xNext - yNext⟫ ≤ fHatNext xNext :=
    hmod.firstOrder_le xNext
  have h2 : f xNext ≤ f yNext + ⟪gradient f yNext, xNext - yNext⟫ + L / 2 * ‖xNext - yNext‖ ^ 2 :=
    hf.apply_le_add_inner_gradient_add_half xNext yNext
  rw [proxBundleObj_apply]
  linarith

/-- Upper bound $\phi^{k+1}(x) \le f(x) + \frac{L}{2}\|x - y^{k+1}\|^2$ (`\eqref{eq:Lk-2}`) from
objective minorization $\hat{f}^{k+1}(x) \le f(x)$. -/
theorem proxBundleObj_le_obj_add_half_norm_sq (L : ℝ) {f fHatNext : EuclideanSpace ℝ (Fin n) → ℝ}
    {yNext : EuclideanSpace ℝ (Fin n)} (hmod : IsBundleModel f yNext fHatNext)
    (x : EuclideanSpace ℝ (Fin n)) :
    proxBundleObj L fHatNext yNext x ≤ f x + L / 2 * ‖x - yNext‖ ^ 2 := by
  rw [proxBundleObj_apply]
  linarith [hmod.le_obj x]

/-- Three-point norm descent inequality (`\eqref{eq:A}`):
$f(x^{k+1}) - f(x) \le \frac{L}{2}\|x - y^{k+1}\|^2 - \frac{L}{2}\|x - x^{k+1}\|^2$. -/
theorem apbm_three_point_descent_norm {L : ℝ} {f fHatNext : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsLSmooth L f) {yNext xNext : EuclideanSpace ℝ (Fin n)}
    (hmod : IsBundleModel f yNext fHatNext)
    (hmin : IsMinOn (proxBundleObj L fHatNext yNext) univ xNext)
    (x : EuclideanSpace ℝ (Fin n)) :
    f xNext - f x ≤ L / 2 * ‖x - yNext‖ ^ 2 - L / 2 * ‖x - xNext‖ ^ 2 := by
  have hqg := proxBundleObj_sub_le_neg_half_norm_sq hmod.convexOn hmin x
  have h1 := apbmStep_apply_le_proxBundleObj hf hmod (xNext := xNext)
  have h2 := proxBundleObj_le_obj_add_half_norm_sq L hmod x
  rw [norm_sub_rev xNext x] at hqg
  linarith

/-- Three-point inner-product descent inequality (`\eqref{eq:111}`, `\eqref{eq:222}`):
$f(x^{k+1}) - f(x) \le \frac{L}{2}\|x^{k+1} - y^{k+1}\|^2 +
L \langle x - x^{k+1}, x^{k+1} - y^{k+1} \rangle$. -/
theorem apbm_three_point_descent_inner {L : ℝ} {f fHatNext : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsLSmooth L f) {yNext xNext : EuclideanSpace ℝ (Fin n)}
    (hmod : IsBundleModel f yNext fHatNext)
    (hmin : IsMinOn (proxBundleObj L fHatNext yNext) univ xNext)
    (x : EuclideanSpace ℝ (Fin n)) :
    f xNext - f x ≤
      L / 2 * ‖xNext - yNext‖ ^ 2 + L * ⟪x - xNext, xNext - yNext⟫ := by
  have hnorm := apbm_three_point_descent_norm hf hmod hmin x
  have hid : ‖x - yNext‖ ^ 2 - ‖x - xNext‖ ^ 2 =
      ‖xNext - yNext‖ ^ 2 + 2 * ⟪x - xNext, xNext - yNext⟫ := by
    have hsplit : x - yNext = (x - xNext) + (xNext - yNext) := by abel
    rw [hsplit, norm_add_sq_real]
    ring
  have hmul : L / 2 * ‖x - yNext‖ ^ 2 - L / 2 * ‖x - xNext‖ ^ 2 =
      L / 2 * ‖xNext - yNext‖ ^ 2 + L * ⟪x - xNext, xNext - yNext⟫ := by
    calc L / 2 * ‖x - yNext‖ ^ 2 - L / 2 * ‖x - xNext‖ ^ 2
        = L / 2 * (‖x - yNext‖ ^ 2 - ‖x - xNext‖ ^ 2) := by ring
      _ = L / 2 * (‖xNext - yNext‖ ^ 2 + 2 * ⟪x - xNext, xNext - yNext⟫) := by rw [hid]
      _ = L / 2 * ‖xNext - yNext‖ ^ 2 + L * ⟪x - xNext, xNext - yNext⟫ := by ring
  linarith

/-- Lyapunov potential energy
$\mathcal{E}_k = t_k^2 (f(x^k) - f(x^\star)) +
\frac{L}{2}\|x^\star + (t_k - 1) x^{k-1} - t_k x^k\|^2$
tracking the convergence of APBM for $k \ge 1$. -/
def apbmPotential (L : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) (x : ℕ → EuclideanSpace ℝ (Fin n))
    (t : ℕ → ℝ) (k : ℕ) : ℝ :=
  t k ^ 2 * (f (x k) - f xStar) +
    L / 2 * ‖xStar + (t k - 1) • x (k - 1) - t k • x k‖ ^ 2

/-- Definitional unfolding of `Papers.arxiv_2604_00569.apbmPotential`. -/
theorem apbmPotential_def (L : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) (x : ℕ → EuclideanSpace ℝ (Fin n))
    (t : ℕ → ℝ) (k : ℕ) :
    apbmPotential L f xStar x t k =
      t k ^ 2 * (f (x k) - f xStar) +
        L / 2 * ‖xStar + (t k - 1) • x (k - 1) - t k • x k‖ ^ 2 := by rfl

/-- Single-step Lyapunov monotonicity `apbmPotential ... (k + 1) ≤ apbmPotential ... k` for all
$k \ge 1$ along an admissible APBM trajectory (`\eqref{eq:NNN}`). -/
theorem apbmPotential_succ_le {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ xStar : EuclideanSpace ℝ (Fin n)} {fHat : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    {x y : ℕ → EuclideanSpace ℝ (Fin n)} {t : ℕ → ℝ}
    (hf : IsLSmooth L f) (hapbm : IsAPBMSeq L x₀ fHat x y t)
    (hmod : ∀ k : ℕ, 1 ≤ k → IsBundleModel f (y k) (fHat k))
    {k : ℕ} (hk : 1 ≤ k) :
    apbmPotential L f xStar x t (k + 1) ≤ apbmPotential L f xStar x t k := by
  have hk1 : 1 ≤ k + 1 := Nat.le_add_left 1 k
  have ht_k : t k = apbmMomentum k := hapbm.momentum_eq hk
  have ht_k1 : t (k + 1) = apbmMomentum (k + 1) := hapbm.momentum_eq hk1
  have ht1_ge : 1 ≤ t (k + 1) := ht_k1 ▸ one_le_apbmMomentum hk1
  have ht1_pos : 0 < t (k + 1) := zero_lt_one.trans_le ht1_ge
  have ht1_sub_nn : 0 ≤ t (k + 1) - 1 := sub_nonneg.mpr ht1_ge
  have htsq : t k ^ 2 = t (k + 1) * (t (k + 1) - 1) := by
    rw [ht_k, ht_k1]
    exact apbmMomentum_sq_eq_mul_sub_one k
  set d : EuclideanSpace ℝ (Fin n) := x (k + 1) - y (k + 1)
  have h111 :=
    apbm_three_point_descent_inner hf (hmod (k + 1) hk1) (hapbm.isMinOn_x hk1) (x k)
  have h222 :=
    apbm_three_point_descent_inner hf (hmod (k + 1) hk1) (hapbm.isMinOn_x hk1) xStar
  set v : ℕ → ℝ := fun m ↦ f (x m) - f xStar
  have hcomb1 : t (k + 1) * v (k + 1) - (t (k + 1) - 1) * v k ≤
      t (k + 1) * (L / 2) * ‖d‖ ^ 2 +
        L * ⟪(t (k + 1) - 1) • (x k - x (k + 1)) + (xStar - x (k + 1)), d⟫ := by
    have hm1 := mul_le_mul_of_nonneg_left h111 ht1_sub_nn
    have hlin : (t (k + 1) - 1) * (f (x (k + 1)) - f (x k)) + (f (x (k + 1)) - f xStar) =
        t (k + 1) * v (k + 1) - (t (k + 1) - 1) * v k := by
      simp only [v]
      ring
    have hrin : (t (k + 1) - 1) * (L / 2 * ‖d‖ ^ 2 + L * ⟪x k - x (k + 1), d⟫) +
        (L / 2 * ‖d‖ ^ 2 + L * ⟪xStar - x (k + 1), d⟫) =
        t (k + 1) * (L / 2) * ‖d‖ ^ 2 +
          L * ⟪(t (k + 1) - 1) • (x k - x (k + 1)) + (xStar - x (k + 1)), d⟫ := by
      rw [inner_add_left, real_inner_smul_left]
      ring
    linarith
  set a : EuclideanSpace ℝ (Fin n) := (t (k + 1) - 1) • x k - t (k + 1) • x (k + 1) + xStar
  set b : EuclideanSpace ℝ (Fin n) := t (k + 1) • d
  have ha_eq : (t (k + 1) - 1) • (x k - x (k + 1)) + (xStar - x (k + 1)) = a := by
    simp only [a]
    module
  have hcomb2 : t (k + 1) ^ 2 * v (k + 1) - t k ^ 2 * v k ≤
      L / 2 * ‖b‖ ^ 2 + L * ⟪a, b⟫ := by
    have hm2 := mul_le_mul_of_nonneg_left hcomb1 ht1_pos.le
    have hlhs : t (k + 1) * (t (k + 1) * v (k + 1) - (t (k + 1) - 1) * v k) =
        t (k + 1) ^ 2 * v (k + 1) - t k ^ 2 * v k := by
      calc t (k + 1) * (t (k + 1) * v (k + 1) - (t (k + 1) - 1) * v k)
          = t (k + 1) ^ 2 * v (k + 1) - (t (k + 1) * (t (k + 1) - 1)) * v k := by ring
        _ = t (k + 1) ^ 2 * v (k + 1) - t k ^ 2 * v k := by rw [← htsq]
    have hrhs : t (k + 1) * (t (k + 1) * (L / 2) * ‖d‖ ^ 2 +
          L * ⟪(t (k + 1) - 1) • (x k - x (k + 1)) + (xStar - x (k + 1)), d⟫) =
        L / 2 * ‖b‖ ^ 2 + L * ⟪a, b⟫ := by
      rw [ha_eq]
      simp only [b, norm_smul, Real.norm_of_nonneg ht1_pos.le, mul_pow, real_inner_smul_right]
      ring
    linarith
  have hsq_ab : L / 2 * ‖b‖ ^ 2 + L * ⟪a, b⟫ = L / 2 * ‖a + b‖ ^ 2 - L / 2 * ‖a‖ ^ 2 := by
    rw [norm_add_sq_real]
    ring
  have hy_vec : t (k + 1) • y (k + 1) =
      t (k + 1) • x k + (t k - 1) • (x k - x (k - 1)) := by
    rw [hapbm.y_succ hk, smul_add, smul_smul, mul_div_cancel₀ _ ht1_pos.ne']
  have hab_vec : a + b = xStar + (t k - 1) • x (k - 1) - t k • x k := by
    have hab0 : a + b = xStar + (t (k + 1) - 1) • x k - t (k + 1) • y (k + 1) := by
      simp only [a, b, d]
      module
    rw [hab0, hy_vec]
    module
  have ha_vec : a = xStar + (t (k + 1) - 1) • x k - t (k + 1) • x (k + 1) := by
    simp only [a]
    module
  rw [apbmPotential_def, apbmPotential_def, Nat.add_sub_cancel]
  rw [hsq_ab, hab_vec, ha_vec] at hcomb2
  change t (k + 1) ^ 2 * v (k + 1) - t k ^ 2 * v k ≤
    L / 2 * ‖xStar + (t k - 1) • x (k - 1) - t k • x k‖ ^ 2 -
      L / 2 * ‖xStar + (t (k + 1) - 1) • x k - t (k + 1) • x (k + 1)‖ ^ 2 at hcomb2
  linarith

/-- Telescoping bound `apbmPotential ... k ≤ apbmPotential ... 1` for all $k \ge 1$. -/
theorem apbmPotential_le_one {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ xStar : EuclideanSpace ℝ (Fin n)} {fHat : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    {x y : ℕ → EuclideanSpace ℝ (Fin n)} {t : ℕ → ℝ}
    (hf : IsLSmooth L f) (hapbm : IsAPBMSeq L x₀ fHat x y t)
    (hmod : ∀ k : ℕ, 1 ≤ k → IsBundleModel f (y k) (fHat k))
    {k : ℕ} (hk : 1 ≤ k) :
    apbmPotential L f xStar x t k ≤ apbmPotential L f xStar x t 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    exact (apbmPotential_succ_le hf hapbm hmod (Nat.le_add_left 1 m)).trans
      (ih (Nat.le_add_left 1 m))

/-- Initial Lyapunov potential bound `apbmPotential ... 1 ≤ (L / 2) * ‖x 0 - xStar‖ ^ 2` using
$t_1 = 1$ and $y^1 = x^0$. -/
theorem apbmPotential_one_le {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ xStar : EuclideanSpace ℝ (Fin n)} {fHat : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    {x y : ℕ → EuclideanSpace ℝ (Fin n)} {t : ℕ → ℝ}
    (hf : IsLSmooth L f) (hapbm : IsAPBMSeq L x₀ fHat x y t)
    (hmod : ∀ k : ℕ, 1 ≤ k → IsBundleModel f (y k) (fHat k)) :
    apbmPotential L f xStar x t 1 ≤ L / 2 * ‖x 0 - xStar‖ ^ 2 := by
  have hstep1 := apbm_three_point_descent_norm hf (hmod 1 le_rfl) (hapbm.isMinOn_x le_rfl) xStar
  rw [hapbm.y_one, ← hapbm.x_zero, norm_sub_rev xStar (x 0)] at hstep1
  rw [apbmPotential_def, hapbm.t_one]
  have hvec : xStar + ((1 : ℝ) - 1) • x (1 - 1) - (1 : ℝ) • x 1 = xStar - x 1 := by
    simp
  rw [hvec]
  linarith

/-- **Theorem 1** (`\label{theo:sublinear}`, `\eqref{eq:result-tk}`):
Under Assumptions 1 and 2 (`IsBundleModel` and `IsAPBMProblem`), for any APBM trajectory
`(x, y, t)` and every $k \ge 1$,
$$f(x^k) - f(x^\star) \le \frac{L \|x^0 - x^\star\|^2}{2 t_k^2}.$$ -/
theorem apbm_sublinear_tk {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ xStar : EuclideanSpace ℝ (Fin n)} {fHat : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    {x y : ℕ → EuclideanSpace ℝ (Fin n)} {t : ℕ → ℝ}
    (hprob : IsAPBMProblem L f xStar) (hapbm : IsAPBMSeq L x₀ fHat x y t)
    (hmod : ∀ k : ℕ, 1 ≤ k → IsBundleModel f (y k) (fHat k))
    {k : ℕ} (hk : 1 ≤ k) :
    f (x k) - f xStar ≤ (L * ‖x 0 - xStar‖ ^ 2) / (2 * t k ^ 2) := by
  have hpot_le : apbmPotential L f xStar x t k ≤ L / 2 * ‖x 0 - xStar‖ ^ 2 :=
    (apbmPotential_le_one hprob.isLSmooth hapbm hmod hk).trans
      (apbmPotential_one_le hprob.isLSmooth hapbm hmod)
  have hL : 0 < L := hprob.pos
  have hterm_nn : 0 ≤ L / 2 * ‖xStar + (t k - 1) • x (k - 1) - t k • x k‖ ^ 2 :=
    mul_nonneg (half_pos hL).le (sq_nonneg _)
  have hmul_le : t k ^ 2 * (f (x k) - f xStar) ≤ L / 2 * ‖x 0 - xStar‖ ^ 2 := by
    rw [apbmPotential_def] at hpot_le
    linarith
  have htk_eq : t k = apbmMomentum k := hapbm.momentum_eq hk
  have htk_pos : 0 < t k := htk_eq ▸ apbmMomentum_pos hk
  have hden_pos : 0 < 2 * t k ^ 2 := by positivity
  rw [le_div_iff₀ hden_pos]
  nlinarith

/-- **Lemma 2** (`\label{lem:tk}`, `\eqref{eq:tk_geq_k+1}`, Beck–Teboulle 2009 Lemma 4.3):
Any momentum sequence $(t_k)$ initialized at $t_1 = 1$ and satisfying
$t_{k+1} = (1 + \sqrt{1 + 4 t_k^2}) / 2$ for all $k \ge 1$ satisfies $t_k \ge (k + 1) / 2$ for
every $k \ge 1$. -/
theorem apbm_momentum_lower_bound {t : ℕ → ℝ} (ht1 : t 1 = 1)
    (hrec : ∀ k : ℕ, 1 ≤ k → t (k + 1) = (1 + Real.sqrt (1 + 4 * t k ^ 2)) / 2)
    {k : ℕ} (hk : 1 ≤ k) :
    ((k : ℝ) + 1) / 2 ≤ t k :=
  (half_add_one_le_of_momentum_rec ht1 hrec hk).2

/-- **Corollary 1** (`\label{cor:APBM}`, `\eqref{eq:result}`):
Under all hypotheses of Theorem 1, for every $k \ge 0$,
$$f(x^k) - f(x^\star) \le \frac{2 L \|x^0 - x^\star\|^2}{(k + 1)^2}.$$ -/
theorem apbm_convergence_rate {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ xStar : EuclideanSpace ℝ (Fin n)} {fHat : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    {x y : ℕ → EuclideanSpace ℝ (Fin n)} {t : ℕ → ℝ}
    (hprob : IsAPBMProblem L f xStar) (hapbm : IsAPBMSeq L x₀ fHat x y t)
    (hmod : ∀ k : ℕ, 1 ≤ k → IsBundleModel f (y k) (fHat k))
    (k : ℕ) :
    f (x k) - f xStar ≤ (2 * L * ‖x 0 - xStar‖ ^ 2) / ((k : ℝ) + 1) ^ 2 := by
  have hL : 0 < L := hprob.pos
  cases k with
  | zero =>
    have h0 := hprob.isLSmooth.sub_le_half_mul_norm_sub_sq_of_isMinOn hprob.isMinOn (x 0)
    have hnorm_nn : 0 ≤ ‖x 0 - xStar‖ ^ 2 := sq_nonneg _
    simp only [Nat.cast_zero, zero_add, one_pow, div_one]
    nlinarith
  | succ m =>
    have hk : 1 ≤ m + 1 := Nat.succ_pos m
    have hth1 := apbm_sublinear_tk hprob hapbm hmod hk
    have hlem2 := apbm_momentum_lower_bound hapbm.t_one (fun _ hj ↦ hapbm.t_succ hj) hk
    have hk_cast : ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 := by push_cast; ring
    have hhalf_pos : 0 < ((m : ℝ) + 2) / 2 := by positivity
    have hsq_half : (((m : ℝ) + 2) / 2) ^ 2 ≤ t (m + 1) ^ 2 :=
      pow_le_pow_left₀ hhalf_pos.le (hk_cast ▸ hlem2) 2
    have hden1 : 0 < ((m : ℝ) + 2) ^ 2 := by positivity
    have hden2 : 0 < 2 * t (m + 1) ^ 2 := by
      have ht_pos : 0 < t (m + 1) := hhalf_pos.trans_le (hk_cast ▸ hlem2)
      positivity
    have hnum_nn : 0 ≤ L * ‖x 0 - xStar‖ ^ 2 := mul_nonneg hL.le (sq_nonneg _)
    have hbr : (L * ‖x 0 - xStar‖ ^ 2) / (2 * t (m + 1) ^ 2) ≤
        (2 * L * ‖x 0 - xStar‖ ^ 2) / ((m : ℝ) + 2) ^ 2 := by
      rw [div_le_div_iff₀ hden2 hden1]
      nlinarith
    rw [hk_cast]
    exact hth1.trans hbr

end ConvergenceTheorems

/-! ### End-to-End Convergence Guarantees for the Four Candidate Bundle Models -/

section CandidateModelRates

variable {n : ℕ}

/-- End-to-end $O(1/k^2)$ convergence guarantee for APBM instantiated with the **Polyak model**
(`\eqref{eq:pol_model}`) for all $k \ge 0$. -/
theorem polyakAPBM_convergence_rate {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {ℓf : ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} (hprob : IsAPBMProblem L f xStar)
    (hℓ : ∀ x : EuclideanSpace ℝ (Fin n), ℓf ≤ f x)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    f (polyakAPBMX L f ℓf x₀ k) - f xStar ≤ (2 * L * ‖x₀ - xStar‖ ^ 2) / ((k : ℝ) + 1) ^ 2 := by
  have h := apbm_convergence_rate hprob (isAPBMSeq_polyakAPBM hprob.pos f ℓf x₀)
    (fun j _ ↦ isBundleModel_polyakAPBMModel L hprob.convexOn hprob.differentiable hℓ x₀ j) k
  rwa [polyakAPBMX_zero] at h

/-- End-to-end $O(1/k^2)$ convergence guarantee for APBM instantiated with the **cutting-plane
model** (`\eqref{eq:cpm}`) under any causal index-set schedule $S$ ($k \in S(k)$ and
$\forall t \in S(k), t \le k$) for all $k \ge 0$. -/
theorem cuttingPlaneAPBM_convergence_rate {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} (hprob : IsAPBMProblem L f xStar)
    {S : ℕ → Finset ℕ} (hS : ∀ k : ℕ, 1 ≤ k → k ∈ S k ∧ ∀ t ∈ S k, t ≤ k)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    f (cuttingPlaneAPBMX L f S x₀ k) - f xStar ≤
      (2 * L * ‖x₀ - xStar‖ ^ 2) / ((k : ℝ) + 1) ^ 2 := by
  have h := apbm_convergence_rate hprob (isAPBMSeq_cuttingPlaneAPBM hprob.pos f hS x₀)
    (fun j hj ↦ isBundleModel_cuttingPlaneAPBMModel L hprob.convexOn hprob.differentiable x₀
      (hS j hj).1) k
  rwa [cuttingPlaneAPBMX_zero] at h

/-- End-to-end $O(1/k^2)$ convergence guarantee for APBM instantiated with the **Polyak
cutting-plane model** (`\eqref{eq:pcpm}`) under any causal index-set schedule $S$ for all
$k \ge 0$. -/
theorem polyakCuttingPlaneAPBM_convergence_rate {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {ℓf : ℝ} {xStar : EuclideanSpace ℝ (Fin n)} (hprob : IsAPBMProblem L f xStar)
    (hℓ : ∀ x : EuclideanSpace ℝ (Fin n), ℓf ≤ f x)
    {S : ℕ → Finset ℕ} (hS : ∀ k : ℕ, 1 ≤ k → k ∈ S k ∧ ∀ t ∈ S k, t ≤ k)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    f (polyakCuttingPlaneAPBMX L f ℓf S x₀ k) - f xStar ≤
      (2 * L * ‖x₀ - xStar‖ ^ 2) / ((k : ℝ) + 1) ^ 2 := by
  have h := apbm_convergence_rate hprob (isAPBMSeq_polyakCuttingPlaneAPBM hprob.pos f ℓf hS x₀)
    (fun j hj ↦ isBundleModel_polyakCuttingPlaneAPBMModel L hprob.convexOn hprob.differentiable
      hℓ x₀ (hS j hj).1) k
  rwa [polyakCuttingPlaneAPBMX_zero] at h

/-- End-to-end $O(1/k^2)$ convergence guarantee for APBM instantiated with the **iterative two-cut
model** (`\eqref{eq:two-cut}`) for all $k \ge 0$. -/
theorem twoCutAPBM_convergence_rate {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} (hprob : IsAPBMProblem L f xStar)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    f (twoCutAPBMX L f x₀ k) - f xStar ≤ (2 * L * ‖x₀ - xStar‖ ^ 2) / ((k : ℝ) + 1) ^ 2 := by
  have h := apbm_convergence_rate hprob (isAPBMSeq_twoCutAPBM hprob.pos f x₀)
    (fun j hj ↦ isBundleModel_twoCutAPBMModel hprob.pos hprob.convexOn hprob.differentiable x₀ hj)
    k
  rwa [twoCutAPBMX_zero] at h

end CandidateModelRates

/-! ### Section IV Least-Squares Problem and Concrete Non-Vacuity Witness -/

section LeastSquaresBenchmark

/-- Least-squares objective function $f(x) = \frac{1}{2N}\|E x - w\|^2$ from Section IV
(`\eqref{problem:LS}`) for $E \in \mathbb{R}^{N \times n}$ and $w \in \mathbb{R}^N$. -/
def leastSquaresObj {N n : ℕ} (E : Matrix (Fin N) (Fin n) ℝ)
    (w : EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / (2 * (N : ℝ))) * ‖Matrix.toEuclideanLin E x - w‖ ^ 2

theorem leastSquaresObj_def {N n : ℕ} (E : Matrix (Fin N) (Fin n) ℝ)
    (w : EuclideanSpace ℝ (Fin N)) :
    leastSquaresObj E w = fun x ↦ (1 / (2 * (N : ℝ))) * ‖Matrix.toEuclideanLin E x - w‖ ^ 2 := by
  rfl

@[simp, grind =]
theorem leastSquaresObj_apply {N n : ℕ} (E : Matrix (Fin N) (Fin n) ℝ)
    (w : EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin n)) :
    leastSquaresObj E w x = (1 / (2 * (N : ℝ))) * ‖Matrix.toEuclideanLin E x - w‖ ^ 2 := by
  rfl

/-- Nonnegativity of `leastSquaresObj E w x` for any $N \in \mathbb{N}$. -/
theorem leastSquaresObj_nonneg {N n : ℕ} (E : Matrix (Fin N) (Fin n) ℝ)
    (w : EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ leastSquaresObj E w x := by
  rw [leastSquaresObj_apply]
  positivity

/-- Exact Fréchet gradient $\nabla f(x) = \frac{1}{N} E^T (E x - w)$ of `leastSquaresObj E w`
when $N \ne 0$. -/
theorem hasGradientAt_leastSquaresObj {N n : ℕ} [NeZero N] (E : Matrix (Fin N) (Fin n) ℝ)
    (w : EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (leastSquaresObj E w)
      ((1 / (N : ℝ)) • Matrix.toEuclideanLin Eᵀ (Matrix.toEuclideanLin E x - w)) x := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [hasGradientAt_iff_isLittleO_nhds_zero]
  have hexp : ∀ h : EuclideanSpace ℝ (Fin n),
      leastSquaresObj E w (x + h) - leastSquaresObj E w x -
        ⟪(1 / (N : ℝ)) • Matrix.toEuclideanLin Eᵀ (Matrix.toEuclideanLin E x - w), h⟫ =
      (1 / (2 * (N : ℝ))) * ‖Matrix.toEuclideanLin E h‖ ^ 2 := fun h ↦ by
    set r := Matrix.toEuclideanLin E x - w
    set Eh := Matrix.toEuclideanLin E h
    have hdiff : Matrix.toEuclideanLin E (x + h) - w = r + Eh := by
      simp only [r, Eh, map_add]
      abel
    have hadj : ⟪Matrix.toEuclideanLin Eᵀ r, h⟫ = ⟪r, Eh⟫ :=
      inner_toEuclideanLin_transpose E r h
    rw [leastSquaresObj_apply, leastSquaresObj_apply, hdiff, norm_add_sq_real,
      real_inner_smul_left, hadj]
    have htwo : (1 / (2 * (N : ℝ))) * (2 * ⟪r, Eh⟫) = (1 / (N : ℝ)) * ⟪r, Eh⟫ := by
      field_simp [hN]
    linarith
  simp_rw [hexp]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  set K : ℝ := (1 / (2 * (N : ℝ))) * ‖E‖ ^ 2
  have hK : 0 ≤ K := by positivity
  rw [Metric.eventually_nhds_iff]
  refine ⟨c / (K + 1), by positivity, fun h hh ↦ ?_⟩
  rw [dist_zero_right] at hh
  have hEh : ‖Matrix.toEuclideanLin E h‖ ^ 2 ≤ ‖E‖ ^ 2 * ‖h‖ ^ 2 := by
    have h1 : ‖Matrix.toEuclideanLin E h‖ ≤ ‖E‖ * ‖h‖ := E.l2_opNorm_mulVec h
    have hsq := mul_self_le_mul_self (norm_nonneg _) h1
    nlinarith
  have hnorm : ‖(1 / (2 * (N : ℝ))) * ‖Matrix.toEuclideanLin E h‖ ^ 2‖ ≤ (K * ‖h‖) * ‖h‖ := by
    rw [norm_mul, Real.norm_of_nonneg (one_div_nonneg.mpr (by positivity)),
      Real.norm_of_nonneg (sq_nonneg _)]
    calc (1 / (2 * (N : ℝ))) * ‖Matrix.toEuclideanLin E h‖ ^ 2
        ≤ (1 / (2 * (N : ℝ))) * (‖E‖ ^ 2 * ‖h‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hEh (by positivity)
      _ = (K * ‖h‖) * ‖h‖ := by ring
  have hKh : K * ‖h‖ ≤ c := by
    have hlt : ‖h‖ * (K + 1) < c := (lt_div_iff₀ (by positivity)).mp hh
    nlinarith [norm_nonneg h]
  exact hnorm.trans (mul_le_mul_of_nonneg_right hKh (norm_nonneg h))

/-- Gradient formula $\nabla f(x) = \frac{1}{N} E^T (E x - w)$ for `leastSquaresObj E w`. -/
theorem gradient_leastSquaresObj {N n : ℕ} [NeZero N] (E : Matrix (Fin N) (Fin n) ℝ)
    (w : EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin n)) :
    gradient (leastSquaresObj E w) x =
      (1 / (N : ℝ)) • Matrix.toEuclideanLin Eᵀ (Matrix.toEuclideanLin E x - w) :=
  (hasGradientAt_leastSquaresObj E w x).gradient

/-- Global differentiability of `leastSquaresObj E w` when $N \ne 0$. -/
theorem differentiable_leastSquaresObj {N n : ℕ} [NeZero N] (E : Matrix (Fin N) (Fin n) ℝ)
    (w : EuclideanSpace ℝ (Fin N)) :
    Differentiable ℝ (leastSquaresObj E w) :=
  fun x ↦ (hasGradientAt_leastSquaresObj E w x).differentiableAt

/-- Global convexity of `leastSquaresObj E w` on $\mathbb{R}^n$. -/
theorem convexOn_leastSquaresObj {N n : ℕ} (E : Matrix (Fin N) (Fin n) ℝ)
    (w : EuclideanSpace ℝ (Fin N)) :
    ConvexOn ℝ univ (leastSquaresObj E w) := by
  refine ⟨convex_univ, fun x _ y _ α β hα hβ hαβ ↦ ?_⟩
  simp only [leastSquaresObj_apply, smul_eq_mul]
  have hlin : Matrix.toEuclideanLin E (α • x + β • y) - w =
      α • (Matrix.toEuclideanLin E x - w) + β • (Matrix.toEuclideanLin E y - w) := by
    calc Matrix.toEuclideanLin E (α • x + β • y) - w
        = α • Matrix.toEuclideanLin E x + β • Matrix.toEuclideanLin E y - (α + β) • w := by
          rw [map_add, map_smul, map_smul, hαβ, one_smul]
      _ = α • (Matrix.toEuclideanLin E x - w) + β • (Matrix.toEuclideanLin E y - w) := by module
  rw [hlin]
  generalize hu : Matrix.toEuclideanLin E x - w = u
  generalize hv : Matrix.toEuclideanLin E y - w = v
  have hconv_sq : ‖α • u + β • v‖ ^ 2 ≤ α * ‖u‖ ^ 2 + β * ‖v‖ ^ 2 := by
    have hdiff : α * ‖u‖ ^ 2 + β * ‖v‖ ^ 2 - ‖α • u + β • v‖ ^ 2 = α * β * ‖u - v‖ ^ 2 := by
      rw [norm_add_sq_real, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right,
        norm_smul, norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ]
      have hα1 : α = 1 - β := by linarith
      rw [hα1]
      ring
    nlinarith [mul_nonneg (mul_nonneg hα hβ) (sq_nonneg ‖u - v‖)]
  have hcoef_nn : 0 ≤ 1 / (2 * (N : ℝ)) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hconv_sq hcoef_nn
  linarith

/-- Global $L$-smoothness of `leastSquaresObj E w` with $L = \|E\|^2 / N$ (matching the spectral
Lipschitz constant in Fig. 2(b) and Fig. 3(b) of Section IV) whenever $N \ne 0$ and $E \ne 0$. -/
theorem isLSmooth_leastSquaresObj {N n : ℕ} [NeZero N] {E : Matrix (Fin N) (Fin n) ℝ}
    (hE : E ≠ 0) (w : EuclideanSpace ℝ (Fin N)) :
    IsLSmooth (‖E‖ ^ 2 / (N : ℝ)) (leastSquaresObj E w) := by
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hE_pos : 0 < ‖E‖ := norm_pos_iff.mpr hE
  rw [isLSmooth_iff]
  refine ⟨by positivity, differentiable_leastSquaresObj E w, fun x y ↦ ?_⟩
  rw [gradient_leastSquaresObj, gradient_leastSquaresObj]
  have hdiff :
      (1 / (N : ℝ)) • Matrix.toEuclideanLin Eᵀ (Matrix.toEuclideanLin E x - w) -
        (1 / (N : ℝ)) • Matrix.toEuclideanLin Eᵀ (Matrix.toEuclideanLin E y - w) =
      (1 / (N : ℝ)) • Matrix.toEuclideanLin Eᵀ (Matrix.toEuclideanLin E (x - y)) := by
    rw [← smul_sub]
    congr 1
    simp only [map_sub]
    abel
  rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hAT : ‖Eᵀ‖ = ‖E‖ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose E
  have h1 : ‖Matrix.toEuclideanLin Eᵀ (Matrix.toEuclideanLin E (x - y))‖ ≤
      ‖Eᵀ‖ * ‖Matrix.toEuclideanLin E (x - y)‖ :=
    Eᵀ.l2_opNorm_mulVec (Matrix.toEuclideanLin E (x - y))
  have h2 : ‖Matrix.toEuclideanLin E (x - y)‖ ≤ ‖E‖ * ‖x - y‖ :=
    E.l2_opNorm_mulVec (x - y)
  rw [hAT] at h1
  calc (1 / (N : ℝ)) * ‖Matrix.toEuclideanLin Eᵀ (Matrix.toEuclideanLin E (x - y))‖
      ≤ (1 / (N : ℝ)) * (‖E‖ * ‖Matrix.toEuclideanLin E (x - y)‖) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ (1 / (N : ℝ)) * (‖E‖ * (‖E‖ * ‖x - y‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (norm_nonneg E)) (by positivity)
    _ = (‖E‖ ^ 2 / (N : ℝ)) * ‖x - y‖ := by ring

/-- Any consistent solution $x^\star$ with $E x^\star = w$ globally minimizes
`leastSquaresObj E w`. -/
theorem isMinOn_leastSquaresObj_of_eq {N n : ℕ} (E : Matrix (Fin N) (Fin n) ℝ)
    (w : EuclideanSpace ℝ (Fin N)) {xStar : EuclideanSpace ℝ (Fin n)}
    (hx : Matrix.toEuclideanLin E xStar = w) :
    IsMinOn (leastSquaresObj E w) univ xStar := by
  intro x _
  change leastSquaresObj E w xStar ≤ leastSquaresObj E w x
  have hz : leastSquaresObj E w xStar = 0 := by simp [leastSquaresObj_apply, hx]
  rw [hz]
  exact leastSquaresObj_nonneg E w x

/-- Concrete non-vacuity witness on $\mathbb{R}^2$ ($N = 2, n = 2$) for the Section IV
least-squares problem `\eqref{problem:LS}`: exhibits a nontrivial matrix $E \ne 0$, distinct
initial and optimal vectors $x_0 \ne x^\star$, smoothness constant $L = \|E\|^2 / 2 > 0$,
`IsAPBMProblem L f xStar`, and active $O(1/k^2)$ convergence under the two-cut APBM trajectory. -/
theorem exists_nondegenerate_apbm_leastSquares_witness :
    ∃ (L : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x₀ xStar : EuclideanSpace ℝ (Fin 2)),
      x₀ ≠ xStar ∧
      0 < L ∧
      IsAPBMProblem L f xStar ∧
      IsAPBMSeq L x₀ (twoCutAPBMModel L f x₀) (twoCutAPBMX L f x₀) (twoCutAPBMY L f x₀)
        apbmMomentum ∧
      (∀ k : ℕ, 1 ≤ k →
        IsBundleModel f (twoCutAPBMY L f x₀ k) (twoCutAPBMModel L f x₀ k)) ∧
      (∀ k : ℕ,
        f (twoCutAPBMX L f x₀ k) - f xStar ≤ (2 * L * ‖x₀ - xStar‖ ^ 2) / ((k : ℝ) + 1) ^ 2) := by
  let E : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦ if i = j then (2 : ℝ) else 0
  let xStar : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else -1)
  let x₀ : EuclideanSpace ℝ (Fin 2) := 0
  let w : EuclideanSpace ℝ (Fin 2) := Matrix.toEuclideanLin E xStar
  let L : ℝ := ‖E‖ ^ 2 / (2 : ℕ)
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := leastSquaresObj E w
  have hE : E ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    simp [E] at h00
  have hx_ne : x₀ ≠ xStar := by
    intro h0
    have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp [x₀, xStar] at h00
  have hsmooth : IsLSmooth L f := isLSmooth_leastSquaresObj hE w
  have hprob : IsAPBMProblem L f xStar :=
    ⟨convexOn_leastSquaresObj E w, hsmooth, isMinOn_leastSquaresObj_of_eq E w rfl⟩
  exact ⟨L, f, x₀, xStar, hx_ne, hsmooth.pos, hprob,
    isAPBMSeq_twoCutAPBM hsmooth.pos f x₀,
    fun k hk ↦ isBundleModel_twoCutAPBMModel hsmooth.pos hprob.convexOn hprob.differentiable x₀ hk,
    twoCutAPBM_convergence_rate hprob x₀⟩

end LeastSquaresBenchmark

end Papers.arxiv_2604_00569

end
