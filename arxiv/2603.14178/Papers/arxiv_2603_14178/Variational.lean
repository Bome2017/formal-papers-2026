module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hafida Abbas, Abdelhalim Azzouz, Gauhar
   Rahman, Khidir Shaib Mohamed, "A fractional variational problem on a continuous-discrete time
   scale: coercivity and weak solvability", arXiv:2603.14178v2, https://arxiv.org/abs/2603.14178.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import «Papers».arxiv_2603_14178.Coercivity
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram

/-!
# Variational Problem, Well-Posedness, and Hybrid Transmission System

This module formalizes Section 3 of Hafida Abbas, Abdelhalim Azzouz, Gauhar Rahman, and Khidir
Shaib Mohamed, *A fractional variational problem on a continuous-discrete time scale: coercivity
and weak solvability* (`arXiv:2603.14178v2`), including:

- Section 3.1 (`\eqref{eq:def-functional}`, `\eqref{eq:weak-solution}`, lines 406–431):
  the quadratic energy functional `hybridFunctional` ($\mathcal{J}$), the energy Cauchy--Schwarz
  inequality `abs_hybridBilin_le_sqrt_energy` (lines 419–423), `IsWeakSolution`, and
  `IsMinimizer`.
- Theorem 3.2 (`\label{thm:existence-uniqueness}`, lines 437–439): existence and uniqueness of a
  minimizer of $\mathcal{J}$ in $\mathcal{H}_\alpha(\mathbb{T})$ for every $\lambda > 0$ and
  $f \in L^2(\mathbb{T}, \mu)$.
- Theorem 3.4 (`\label{thm:weak-var-equivalence}`, lines 473–475): equivalence between being the
  unique minimizer of $\mathcal{J}$ and being the unique weak solution of
  `\eqref{eq:weak-solution}`.
- Theorem 3.5 (`\label{thm:weak-EL}`, `\eqref{eq:split-weak-form}`, lines 504–516): weak
  Euler--Lagrange identity splitting $\mathfrak{a}(u, \varphi)$ into continuous--continuous,
  continuous--discrete, and discrete--discrete contributions.
- Remark 3.6 (`\label{rem:pointwise}`, `\eqref{eq:strong-continuous}`,
  `\eqref{eq:strong-discrete}`, lines 588–606): continuous-phase weak transmission identity and
  discrete nodal balance equations.

## Main declarations

- `Papers.«arxiv-2603.14178».hybridFunctional`,
  `Papers.«arxiv-2603.14178».abs_hybridBilin_le_sqrt_energy`,
  `Papers.«arxiv-2603.14178».IsWeakSolution`,
  `Papers.«arxiv-2603.14178».IsMinimizer`.
- `Papers.«arxiv-2603.14178».existsUnique_minimizer`,
  `Papers.«arxiv-2603.14178».isMinimizer_iff_isWeakSolution`,
  `Papers.«arxiv-2603.14178».existsUnique_weakSolution`.
- `Papers.«arxiv-2603.14178».weakSolution_iff_split`,
  `Papers.«arxiv-2603.14178».weak_euler_lagrange_split`,
  `Papers.«arxiv-2603.14178».weak_euler_lagrange_split_integral`,
  `Papers.«arxiv-2603.14178».weakSolution_continuous_equation`,
  `Papers.«arxiv-2603.14178».weakSolution_discrete_balance`.

## Source correspondence

Formalizes Section 3.1 (`\eqref{eq:def-functional}`, `\eqref{eq:weak-solution}`, lines 406–431,
including the energy Cauchy--Schwarz inequality `abs_hybridBilin_le_sqrt_energy` at lines
419–423), Theorem 3.2 (`\label{thm:existence-uniqueness}`, lines 437–439), Theorem 3.4
(`\label{thm:weak-var-equivalence}`, lines 473–475), Theorem 3.5 (`\label{thm:weak-EL}`,
`\eqref{eq:split-weak-form}`, lines 504–516), and Remark 3.6 (`\label{rem:pointwise}`,
`\eqref{eq:strong-continuous}`, `\eqref{eq:strong-discrete}`, lines 588–606) of Hafida Abbas,
Abdelhalim Azzouz, Gauhar Rahman, and Khidir Shaib Mohamed, *A fractional variational problem on a
continuous-discrete time scale: coercivity and weak solvability* (`arXiv:2603.14178v2`).
-/

public section

noncomputable section

namespace Papers.arxiv_2603_14178

open MeasureTheory
open scoped ENNReal InnerProductSpace

/-! ### 1. Quadratic functional $\mathcal{J}$, weak solutions, and minimizers (Section 3.1) -/

/-- The hybrid $L^2(\mathbb{T}, \mu)$ integral $\int_{\mathbb{T}} f u\,d\mu$ equals the inner
product $\langle f, u.\mathrm{toHybridL2} \rangle_{L^2(\mathbb{T}, \mu)}$. -/
theorem integral_mul_hybridMeasure_eq_inner {N : ℕ} {α : ℝ}
    (f : Lp ℝ 2 (hybridMeasure N)) (u : HybridSpace N α) :
    ∫ x, (f : ℝ → ℝ) x * (u.toHybridL2 : ℝ → ℝ) x ∂hybridMeasure N = ⟪f, u.toHybridL2⟫_ℝ := by
  rw [L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [RCLike.inner_apply, RCLike.conj_to_real, mul_comm]

/-- The quadratic energy functional (`\eqref{eq:def-functional}`):
$\mathcal{J}(u) := \frac{1}{2} \mathcal{E}_\alpha(u) +
\frac{\lambda}{2} \|u\|_{L^2(\mathbb{T}, \mu)}^2 - \int_{\mathbb{T}} f u\,d\mu$. -/
def hybridFunctional {N : ℕ} (α lam : ℝ) (f : Lp ℝ 2 (hybridMeasure N))
    (u : HybridSpace N α) : ℝ :=
  (1 / 2 : ℝ) * hybridEnergy α u + (lam / 2) * ‖u.toHybridL2‖ ^ 2 -
    ∫ x, (f : ℝ → ℝ) x * (u.toHybridL2 : ℝ → ℝ) x ∂hybridMeasure N

theorem hybridFunctional_def {N : ℕ} (α lam : ℝ) (f : Lp ℝ 2 (hybridMeasure N))
    (u : HybridSpace N α) :
    hybridFunctional α lam f u =
      (1 / 2 : ℝ) * hybridEnergy α u + (lam / 2) * ‖u.toHybridL2‖ ^ 2 -
        ∫ x, (f : ℝ → ℝ) x * (u.toHybridL2 : ℝ → ℝ) x ∂hybridMeasure N := by
  unfold hybridFunctional; rfl

theorem hybridFunctional_eq_inner {N : ℕ} (α lam : ℝ) (f : Lp ℝ 2 (hybridMeasure N))
    (u : HybridSpace N α) :
    hybridFunctional α lam f u =
      (1 / 2 : ℝ) * hybridBilin α u u + (lam / 2) * ⟪u.toHybridL2, u.toHybridL2⟫_ℝ -
        ⟪f, u.toHybridL2⟫_ℝ := by
  rw [hybridFunctional_def, hybridBilin_self, real_inner_self_eq_norm_sq,
    integral_mul_hybridMeasure_eq_inner]

/-- Definition 3.1 (`\eqref{eq:weak-solution}`, lines 400–405):
$u \in \mathcal{H}_\alpha(\mathbb{T})$ is a weak solution of the hybrid nonlocal problem
associated with $(\lambda, f)$ if
$\mathfrak{a}(u, \varphi) + \lambda \int_{\mathbb{T}} u \varphi\,d\mu =
\int_{\mathbb{T}} f \varphi\,d\mu$ for every $\varphi \in \mathcal{H}_\alpha(\mathbb{T})$. -/
def IsWeakSolution {N : ℕ} (α lam : ℝ) (f : Lp ℝ 2 (hybridMeasure N))
    (u : HybridSpace N α) : Prop :=
  ∀ φ : HybridSpace N α,
    hybridBilin α u φ +
      lam * ∫ x, (u.toHybridL2 : ℝ → ℝ) x * (φ.toHybridL2 : ℝ → ℝ) x ∂hybridMeasure N =
    ∫ x, (f : ℝ → ℝ) x * (φ.toHybridL2 : ℝ → ℝ) x ∂hybridMeasure N

theorem isWeakSolution_iff {N : ℕ} (α lam : ℝ) (f : Lp ℝ 2 (hybridMeasure N))
    (u : HybridSpace N α) :
    IsWeakSolution α lam f u ↔
      ∀ φ : HybridSpace N α,
        hybridBilin α u φ +
          lam * ∫ x, (u.toHybridL2 : ℝ → ℝ) x * (φ.toHybridL2 : ℝ → ℝ) x ∂hybridMeasure N =
        ∫ x, (f : ℝ → ℝ) x * (φ.toHybridL2 : ℝ → ℝ) x ∂hybridMeasure N :=
  Iff.rfl

theorem isWeakSolution_iff_inner {N : ℕ} (α lam : ℝ) (f : Lp ℝ 2 (hybridMeasure N))
    (u : HybridSpace N α) :
    IsWeakSolution α lam f u ↔
      ∀ φ : HybridSpace N α,
        hybridBilin α u φ + lam * ⟪u.toHybridL2, φ.toHybridL2⟫_ℝ = ⟪f, φ.toHybridL2⟫_ℝ := by
  simp only [isWeakSolution_iff, integral_mul_hybridMeasure_eq_inner]

/-- Predicate asserting that $u \in \mathcal{H}_\alpha(\mathbb{T})$ is a global minimizer of
$\mathcal{J}$ on $\mathcal{H}_\alpha(\mathbb{T})$. -/
def IsMinimizer {N : ℕ} (α lam : ℝ) (f : Lp ℝ 2 (hybridMeasure N))
    (u : HybridSpace N α) : Prop :=
  ∀ w : HybridSpace N α, hybridFunctional α lam f u ≤ hybridFunctional α lam f w

theorem isMinimizer_iff {N : ℕ} (α lam : ℝ) (f : Lp ℝ 2 (hybridMeasure N))
    (u : HybridSpace N α) :
    IsMinimizer α lam f u ↔
      ∀ w : HybridSpace N α, hybridFunctional α lam f u ≤ hybridFunctional α lam f w :=
  Iff.rfl

/-! ### 2. Continuous coercive bilinear form and quadratic expansion -/

private lemma hybridBilin_right_add {N : ℕ} {α : ℝ}
    (u φ₁ φ₂ : HybridSpace N α) :
    hybridBilin α u (φ₁ + φ₂) = hybridBilin α u φ₁ + hybridBilin α u φ₂ := by
  rw [hybridBilin_comm, hybridBilin_add_left, hybridBilin_comm α φ₁ u, hybridBilin_comm α φ₂ u]

private lemma hybridBilin_right_smul {N : ℕ} {α : ℝ} (c : ℝ)
    (u φ : HybridSpace N α) :
    hybridBilin α u (c • φ) = c * hybridBilin α u φ := by
  rw [hybridBilin_comm, hybridBilin_smul_left, hybridBilin_comm α φ u]

private lemma toHybridL2_norm_le {N : ℕ} {α : ℝ} (u : HybridSpace N α) :
    ‖u.toHybridL2‖ ≤ ‖u‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [u.norm_sq_eq]
  linarith [hybridEnergy_nonneg α u]

/-- Energy Cauchy--Schwarz inequality for the hybrid bilinear form:
$|\mathfrak{a}(u, \varphi)| \le \mathcal{E}_\alpha(u)^{1/2} \mathcal{E}_\alpha(\varphi)^{1/2}$
for all $u, \varphi \in \mathcal{H}_\alpha(\mathbb{T})$. -/
theorem abs_hybridBilin_le_sqrt_energy {N : ℕ} (α : ℝ) (u φ : HybridSpace N α) :
    |hybridBilin α u φ| ≤ Real.sqrt (hybridEnergy α u) * Real.sqrt (hybridEnergy α φ) := by
  have hexp (s : ℝ) :
      0 ≤ hybridEnergy α u + 2 * s * hybridBilin α u φ + s ^ 2 * hybridEnergy α φ := by
    have h0 : 0 ≤ hybridEnergy α (u + s • φ) := hybridEnergy_nonneg α _
    have heq : hybridEnergy α (u + s • φ) =
        hybridEnergy α u + 2 * s * hybridBilin α u φ + s ^ 2 * hybridEnergy α φ := by
      rw [← hybridBilin_self, hybridBilin_add_left, hybridBilin_right_add,
        hybridBilin_right_add, hybridBilin_smul_left, hybridBilin_smul_left,
        hybridBilin_right_smul, hybridBilin_right_smul, hybridBilin_comm α φ u,
        hybridBilin_self α u, hybridBilin_self α φ]
      ring
    linarith
  rcases eq_or_lt_of_le (hybridEnergy_nonneg α φ) with hφ0 | hφpos
  · have hφz : hybridEnergy α φ = 0 := hφ0.symm
    have hbz : hybridBilin α u φ = 0 := by
      by_contra hb
      set s : ℝ := -(hybridEnergy α u + 1) / (2 * hybridBilin α u φ)
      have hneg := hexp s
      have h2b : 2 * hybridBilin α u φ ≠ 0 := mul_ne_zero two_ne_zero hb
      have hid :
          hybridEnergy α u + 2 * s * hybridBilin α u φ + s ^ 2 * hybridEnergy α φ = -1 := by
        have hs : 2 * s * hybridBilin α u φ = -(hybridEnergy α u + 1) := by
          calc 2 * s * hybridBilin α u φ
              = s * (2 * hybridBilin α u φ) := by ring
            _ = -(hybridEnergy α u + 1) := by
                dsimp only [s]
                exact div_mul_cancel₀ _ h2b
        rw [hφz, mul_zero, add_zero, hs]
        ring
      linarith
    rw [hbz, abs_zero, hφz, Real.sqrt_zero, mul_zero]
  · set t : ℝ := -(hybridBilin α u φ) / hybridEnergy α φ
    have hsq : (hybridBilin α u φ) ^ 2 ≤ hybridEnergy α u * hybridEnergy α φ := by
      have hid :
          (hybridEnergy α u + 2 * t * hybridBilin α u φ + t ^ 2 * hybridEnergy α φ) *
            hybridEnergy α φ =
          hybridEnergy α u * hybridEnergy α φ - (hybridBilin α u φ) ^ 2 := by
        have ht : t * hybridEnergy α φ = -(hybridBilin α u φ) := by
          dsimp only [t]
          exact div_mul_cancel₀ _ hφpos.ne'
        calc (hybridEnergy α u + 2 * t * hybridBilin α u φ + t ^ 2 * hybridEnergy α φ) *
              hybridEnergy α φ
            = hybridEnergy α u * hybridEnergy α φ +
                2 * (t * hybridEnergy α φ) * hybridBilin α u φ +
                (t * hybridEnergy α φ) ^ 2 := by ring
          _ = hybridEnergy α u * hybridEnergy α φ - (hybridBilin α u φ) ^ 2 := by
              rw [ht]; ring
      have hmul :
          0 ≤ (hybridEnergy α u + 2 * t * hybridBilin α u φ + t ^ 2 * hybridEnergy α φ) *
            hybridEnergy α φ :=
        mul_nonneg (hexp t) hφpos.le
      linarith
    have hsq' : |hybridBilin α u φ| ^ 2 ≤
        (Real.sqrt (hybridEnergy α u) * Real.sqrt (hybridEnergy α φ)) ^ 2 := by
      calc |hybridBilin α u φ| ^ 2
          = (hybridBilin α u φ) ^ 2 := sq_abs _
        _ ≤ hybridEnergy α u * hybridEnergy α φ := hsq
        _ = Real.sqrt (hybridEnergy α u) ^ 2 * Real.sqrt (hybridEnergy α φ) ^ 2 := by
            rw [Real.sq_sqrt (hybridEnergy_nonneg α u), Real.sq_sqrt hφpos.le]
        _ = (Real.sqrt (hybridEnergy α u) * Real.sqrt (hybridEnergy α φ)) ^ 2 := by ring
    exact (sq_le_sq₀ (abs_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp hsq'

private lemma abs_hybridBilin_le {N : ℕ} {α : ℝ} (u φ : HybridSpace N α) :
    |hybridBilin α u φ| ≤ ‖u‖ * ‖φ‖ := by
  have hE_le : ∀ w : HybridSpace N α, Real.sqrt (hybridEnergy α w) ≤ ‖w‖ := fun w ↦ by
    rw [← Real.sqrt_sq (norm_nonneg w)]
    refine Real.sqrt_le_sqrt ?_
    rw [w.norm_sq_eq]
    linarith [sq_nonneg ‖w.toHybridL2‖]
  calc |hybridBilin α u φ|
      ≤ Real.sqrt (hybridEnergy α u) * Real.sqrt (hybridEnergy α φ) :=
        abs_hybridBilin_le_sqrt_energy α u φ
    _ ≤ ‖u‖ * ‖φ‖ :=
        mul_le_mul (hE_le u) (hE_le φ) (Real.sqrt_nonneg _) (norm_nonneg _)

/-- Continuous bilinear form $B_\lambda(u, \varphi) = \mathfrak{a}(u, \varphi) +
\lambda \langle u, \varphi \rangle_{L^2(\mathbb{T}, \mu)}$ on $\mathcal{H}_\alpha(\mathbb{T})$. -/
def hybridWeakFormBilin (N : ℕ) (α lam : ℝ) :
    HybridSpace N α →L[ℝ] HybridSpace N α →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun φ ↦ hybridBilin α u φ + lam * ⟪u.toHybridL2, φ.toHybridL2⟫_ℝ
          map_add' := fun φ₁ φ₂ ↦ by
            simp only [hybridBilin_right_add, HybridSpace.toHybridL2_add, inner_add_right]
            ring
          map_smul' := fun c φ ↦ by
            simp only [hybridBilin_right_smul, HybridSpace.toHybridL2_smul,
              real_inner_smul_right, RingHom.id_apply]
            ring }
      map_add' := fun u₁ u₂ ↦ by
        ext φ
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
          hybridBilin_add_left, HybridSpace.toHybridL2_add, inner_add_left]
        ring
      map_smul' := fun c u ↦ by
        ext φ
        simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply,
          smul_eq_mul, hybridBilin_smul_left, HybridSpace.toHybridL2_smul,
          real_inner_smul_left]
        ring }
    (1 + |lam|)
    fun u φ ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      have h1 := abs_hybridBilin_le u φ
      have h2 : |lam * ⟪u.toHybridL2, φ.toHybridL2⟫_ℝ| ≤ |lam| * ‖u‖ * ‖φ‖ := by
        rw [abs_mul]
        calc |lam| * |⟪u.toHybridL2, φ.toHybridL2⟫_ℝ|
            ≤ |lam| * (‖u.toHybridL2‖ * ‖φ.toHybridL2‖) :=
              mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
          _ ≤ |lam| * (‖u‖ * ‖φ‖) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul (toHybridL2_norm_le u) (toHybridL2_norm_le φ)
                  (norm_nonneg _) (norm_nonneg _))
                (abs_nonneg _)
          _ = |lam| * ‖u‖ * ‖φ‖ := by ring
      calc |hybridBilin α u φ + lam * ⟪u.toHybridL2, φ.toHybridL2⟫_ℝ|
          ≤ |hybridBilin α u φ| + |lam * ⟪u.toHybridL2, φ.toHybridL2⟫_ℝ| := abs_add_le _ _
        _ ≤ ‖u‖ * ‖φ‖ + |lam| * ‖u‖ * ‖φ‖ := add_le_add h1 h2
        _ = (1 + |lam|) * ‖u‖ * ‖φ‖ := by ring

theorem hybridWeakFormBilin_apply (N : ℕ) (α lam : ℝ)
    (u φ : HybridSpace N α) :
    hybridWeakFormBilin N α lam u φ =
      hybridBilin α u φ + lam * ⟪u.toHybridL2, φ.toHybridL2⟫_ℝ :=
  LinearMap.mkContinuous₂_apply _ _ u φ

theorem hybridWeakFormBilin_isCoercive {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : 0 < α)
    {lam : ℝ} (hlam : 0 < lam) :
    IsCoercive (hybridWeakFormBilin N α lam) := by
  rcases hybridEnergy_add_mul_L2_coercive hN hα hlam with ⟨c, hc, hcoerc⟩
  refine ⟨c, hc, fun u ↦ ?_⟩
  rw [hybridWeakFormBilin_apply, hybridBilin_self, real_inner_self_eq_norm_sq]
  simpa only [sq, mul_assoc] using hcoerc u

/-- Continuous linear functional $\ell_f(\varphi) = \int_{\mathbb{T}} f \varphi\,d\mu =
\langle f, \varphi \rangle_{L^2(\mathbb{T}, \mu)}$ on $\mathcal{H}_\alpha(\mathbb{T})$. -/
def hybridRhsFunctional (N : ℕ) (α : ℝ) (f : Lp ℝ 2 (hybridMeasure N)) :
    StrongDual ℝ (HybridSpace N α) :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ ⟪f, φ.toHybridL2⟫_ℝ
      map_add' := fun φ₁ φ₂ ↦ by simp [HybridSpace.toHybridL2_add, inner_add_right]
      map_smul' := fun c φ ↦ by simp [HybridSpace.toHybridL2_smul, real_inner_smul_right] }
    ‖f‖
    fun φ ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
      calc |⟪f, φ.toHybridL2⟫_ℝ|
          ≤ ‖f‖ * ‖φ.toHybridL2‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖f‖ * ‖φ‖ := mul_le_mul_of_nonneg_left (toHybridL2_norm_le φ) (norm_nonneg _)

theorem hybridRhsFunctional_apply (N : ℕ) (α : ℝ)
    (f : Lp ℝ 2 (hybridMeasure N)) (φ : HybridSpace N α) :
    hybridRhsFunctional N α f φ = ⟪f, φ.toHybridL2⟫_ℝ := by
  unfold hybridRhsFunctional
  exact LinearMap.mkContinuous_apply _ _ _ φ

/-- Exact quadratic expansion of $\mathcal{J}(u + h) - \mathcal{J}(u)$ around any
$u \in \mathcal{H}_\alpha(\mathbb{T})$. -/
theorem hybridFunctional_add_sub {N : ℕ} {α : ℝ} (lam : ℝ)
    (f : Lp ℝ 2 (hybridMeasure N)) (u h : HybridSpace N α) :
    hybridFunctional α lam f (u + h) - hybridFunctional α lam f u =
      (hybridBilin α u h + lam * ⟪u.toHybridL2, h.toHybridL2⟫_ℝ - ⟪f, h.toHybridL2⟫_ℝ) +
        (1 / 2 : ℝ) * (hybridEnergy α h + lam * ‖h.toHybridL2‖ ^ 2) := by
  rw [hybridFunctional_eq_inner, hybridFunctional_eq_inner,
    hybridBilin_add_left, hybridBilin_right_add, hybridBilin_right_add,
    hybridBilin_comm α h u, hybridBilin_self α u, hybridBilin_self α h,
    HybridSpace.toHybridL2_add, inner_add_left, inner_add_right, inner_add_right,
    inner_add_right, real_inner_comm h.toHybridL2 u.toHybridL2,
    real_inner_self_eq_norm_sq u.toHybridL2, real_inner_self_eq_norm_sq h.toHybridL2]
  ring

/-! ### 3. Well-posedness and variational equivalence (Theorems 3.2 and 3.4) -/

/-- Existence and uniqueness of the weak solution of `\eqref{eq:weak-solution}` via Lax--Milgram
for every $1 \le N$, $\alpha > 0$, $\lambda > 0$, and $f \in L^2(\mathbb{T}, \mu)$. -/
theorem existsUnique_weakSolution {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : 0 < α)
    {lam : ℝ} (hlam : 0 < lam) (f : Lp ℝ 2 (hybridMeasure N)) :
    ∃! u : HybridSpace N α, IsWeakSolution α lam f u := by
  have hcoerc := hybridWeakFormBilin_isCoercive hN hα hlam
  simpa only [isWeakSolution_iff_inner, hybridWeakFormBilin_apply, hybridRhsFunctional_apply] using
    hcoerc.existsUnique_forall_eq (hybridRhsFunctional N α f)

/-- Theorem 3.4 (`\label{thm:weak-var-equivalence}`, lines 473–475): for every
$\alpha \in \mathbb{R}$, $\lambda > 0$, and $f \in L^2(\mathbb{T}, \mu)$, a function
$u \in \mathcal{H}_\alpha(\mathbb{T})$ is a minimizer of $\mathcal{J}$ if and only if it is a
weak solution of `\eqref{eq:weak-solution}`. -/
theorem isMinimizer_iff_isWeakSolution {N : ℕ} {α : ℝ}
    {lam : ℝ} (hlam : 0 < lam) (f : Lp ℝ 2 (hybridMeasure N))
    (u : HybridSpace N α) :
    IsMinimizer α lam f u ↔ IsWeakSolution α lam f u := by
  constructor
  · intro hmin
    rw [isWeakSolution_iff_inner]
    intro φ
    set L : ℝ := hybridBilin α u φ + lam * ⟪u.toHybridL2, φ.toHybridL2⟫_ℝ - ⟪f, φ.toHybridL2⟫_ℝ
    set Q : ℝ := hybridEnergy α φ + lam * ‖φ.toHybridL2‖ ^ 2
    have hQ0 : 0 ≤ Q :=
      add_nonneg (hybridEnergy_nonneg α φ) (mul_nonneg hlam.le (sq_nonneg _))
    have hquad : ∀ t : ℝ, 0 ≤ t * L + (1 / 2 : ℝ) * t ^ 2 * Q := by
      intro t
      have hdiff := hybridFunctional_add_sub lam f u (t • φ)
      have hge : 0 ≤ hybridFunctional α lam f (u + t • φ) - hybridFunctional α lam f u :=
        sub_nonneg.mpr (hmin (u + t • φ))
      rw [hybridBilin_right_smul, HybridSpace.toHybridL2_smul, real_inner_smul_right,
        real_inner_smul_right] at hdiff
      have hE_smul : hybridEnergy α (t • φ) = t ^ 2 * hybridEnergy α φ := by
        rw [← hybridBilin_self, hybridBilin_smul_left, hybridBilin_right_smul,
          hybridBilin_self]
        ring
      have hL2_smul : ‖t • φ.toHybridL2‖ ^ 2 = t ^ 2 * ‖φ.toHybridL2‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [hE_smul, hL2_smul] at hdiff
      have halg : (hybridBilin α u φ + lam * ⟪u.toHybridL2, φ.toHybridL2⟫_ℝ - ⟪f, φ.toHybridL2⟫_ℝ) *
            t + (1 / 2 : ℝ) * (t ^ 2 * hybridEnergy α φ + lam * (t ^ 2 * ‖φ.toHybridL2‖ ^ 2)) =
          t * L + (1 / 2 : ℝ) * t ^ 2 * Q := by
        dsimp only [L, Q]; ring
      linarith
    have hL_le : L ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have ht := hquad (-(L / (Q + 1)))
      have hQ1 : 0 < Q + 1 := by linarith
      have hstrict : -(L / (Q + 1)) * L + (1 / 2 : ℝ) * (-(L / (Q + 1))) ^ 2 * Q < 0 := by
        have h1 : -(L / (Q + 1)) * L + (1 / 2 : ℝ) * (-(L / (Q + 1))) ^ 2 * Q =
            -(L ^ 2 * (Q + 2)) / (2 * (Q + 1) ^ 2) := by
          field_simp [hQ1.ne']
          ring
        rw [h1]
        exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)
      linarith
    have hL_ge : 0 ≤ L := by
      by_contra hneg
      push Not at hneg
      have ht := hquad (-L / (Q + 1))
      have hQ1 : 0 < Q + 1 := by linarith
      have hstrict : (-L / (Q + 1)) * L + (1 / 2 : ℝ) * (-L / (Q + 1)) ^ 2 * Q < 0 := by
        have h1 : (-L / (Q + 1)) * L + (1 / 2 : ℝ) * (-L / (Q + 1)) ^ 2 * Q =
            -(L ^ 2 * (Q + 2)) / (2 * (Q + 1) ^ 2) := by
          field_simp [hQ1.ne']
          ring
        rw [h1]
        exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)
      linarith
    have hL0 : L = 0 := le_antisymm hL_le hL_ge
    dsimp only [L] at hL0
    linarith
  · intro hweak w
    rw [isWeakSolution_iff_inner] at hweak
    have hw_eq : w = u + (w - u) := (add_sub_cancel u w).symm
    have hdiff := hybridFunctional_add_sub lam f u (w - u)
    rw [← hw_eq] at hdiff
    have hlin : hybridBilin α u (w - u) + lam * ⟪u.toHybridL2, (w - u).toHybridL2⟫_ℝ -
        ⟪f, (w - u).toHybridL2⟫_ℝ = 0 := sub_eq_zero.mpr (hweak (w - u))
    have hquad : 0 ≤ hybridEnergy α (w - u) + lam * ‖(w - u).toHybridL2‖ ^ 2 :=
      add_nonneg (hybridEnergy_nonneg α _) (mul_nonneg hlam.le (sq_nonneg _))
    linarith

/-- Theorem 3.2 (`\label{thm:existence-uniqueness}`, lines 437–439): for every $1 \le N$
(in particular $N \ge 2$), $\alpha > 0$, $\lambda > 0$, and $f \in L^2(\mathbb{T}, \mu)$,
the functional $\mathcal{J}$ admits a unique minimizer in $\mathcal{H}_\alpha(\mathbb{T})$. -/
theorem existsUnique_minimizer {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : 0 < α)
    {lam : ℝ} (hlam : 0 < lam) (f : Lp ℝ 2 (hybridMeasure N)) :
    ∃! u : HybridSpace N α, IsMinimizer α lam f u := by
  simpa only [isMinimizer_iff_isWeakSolution hlam f] using
    existsUnique_weakSolution hN hα hlam f

/-! ### 4. Hybrid transmission system: weak Euler--Lagrange identity and pointwise split -/

/-- Equivalence between the weak formulation `\eqref{eq:weak-solution}` and the split weak
Euler--Lagrange identity `\eqref{eq:split-weak-form}` (Theorem 3.5, lines 504–516). -/
theorem weakSolution_iff_split {N : ℕ} (α lam : ℝ) (f : Lp ℝ 2 (hybridMeasure N))
    (u : HybridSpace N α) :
    IsWeakSolution α lam f u ↔
      ∀ φ : HybridSpace N α,
        gagliardoBilin α (Set.Ioo (0 : ℝ) 1) u.cont φ.cont +
          2 * ∑ k ∈ hybridDiscreteNodes N,
            (∫ x in Set.Ioo (0 : ℝ) 1,
              (u.coeff k - (u.cont.toLp : ℝ → ℝ) x) * (φ.coeff k - (φ.cont.toLp : ℝ → ℝ) x) /
                |(k : ℝ) - x| ^ (1 + 2 * α)) +
          ∑ p ∈ (hybridDiscreteNodes N ×ˢ hybridDiscreteNodes N).filter (fun p ↦ p.1 ≠ p.2),
            (u.coeff p.1 - u.coeff p.2) * (φ.coeff p.1 - φ.coeff p.2) /
              |(p.1 : ℝ) - (p.2 : ℝ)| ^ (1 + 2 * α) +
          lam * ∫ x, (u.toHybridL2 : ℝ → ℝ) x * (φ.toHybridL2 : ℝ → ℝ) x ∂hybridMeasure N =
        ∫ x, (f : ℝ → ℝ) x * (φ.toHybridL2 : ℝ → ℝ) x ∂hybridMeasure N := by
  simp only [isWeakSolution_iff, hybridBilin_decomposition, bilinCC_def, bilinCD_eq_sum_nodes,
    bilinDD_eq_sum_nodes]

/-- Theorem 3.5 (`\label{thm:weak-EL}`, `\eqref{eq:split-weak-form}`, lines 504–516): if
$u = (v, a_2, \dots, a_{N+1}) \in \mathcal{H}_\alpha(\mathbb{T})$ is a minimizer of $\mathcal{J}$,
then $u$ satisfies the split weak Euler--Lagrange identity for every
$\varphi = (\psi, b_2, \dots, b_{N+1}) \in \mathcal{H}_\alpha(\mathbb{T})$. -/
theorem weak_euler_lagrange_split {N : ℕ} {α : ℝ}
    {lam : ℝ} (hlam : 0 < lam) (f : Lp ℝ 2 (hybridMeasure N))
    {u : HybridSpace N α} (hu : IsMinimizer α lam f u) (φ : HybridSpace N α) :
    gagliardoBilin α (Set.Ioo (0 : ℝ) 1) u.cont φ.cont +
      2 * ∑ k ∈ hybridDiscreteNodes N,
        (∫ x in Set.Ioo (0 : ℝ) 1,
          (u.coeff k - (u.cont.toLp : ℝ → ℝ) x) * (φ.coeff k - (φ.cont.toLp : ℝ → ℝ) x) /
            |(k : ℝ) - x| ^ (1 + 2 * α)) +
      ∑ p ∈ (hybridDiscreteNodes N ×ˢ hybridDiscreteNodes N).filter (fun p ↦ p.1 ≠ p.2),
        (u.coeff p.1 - u.coeff p.2) * (φ.coeff p.1 - φ.coeff p.2) /
          |(p.1 : ℝ) - (p.2 : ℝ)| ^ (1 + 2 * α) +
      lam * ∫ x, (u.toHybridL2 : ℝ → ℝ) x * (φ.toHybridL2 : ℝ → ℝ) x ∂hybridMeasure N =
    ∫ x, (f : ℝ → ℝ) x * (φ.toHybridL2 : ℝ → ℝ) x ∂hybridMeasure N :=
  (weakSolution_iff_split α lam f u).mp
    ((isMinimizer_iff_isWeakSolution hlam f u).mp hu) φ

/-- Theorem 3.5 (`\label{thm:weak-EL}`, `\eqref{eq:split-weak-form}`, lines 504–516), iterated
double-integral spelling on $(0, 1) \times (0, 1)$. -/
theorem weak_euler_lagrange_split_integral {N : ℕ} {α : ℝ}
    {lam : ℝ} (hlam : 0 < lam) (f : Lp ℝ 2 (hybridMeasure N))
    {u : HybridSpace N α} (hu : IsMinimizer α lam f u) (φ : HybridSpace N α) :
    (∫ x in Set.Ioo (0 : ℝ) 1, ∫ y in Set.Ioo (0 : ℝ) 1,
      ((u.cont.toLp : ℝ → ℝ) x - (u.cont.toLp : ℝ → ℝ) y) *
        ((φ.cont.toLp : ℝ → ℝ) x - (φ.cont.toLp : ℝ → ℝ) y) /
        |x - y| ^ (1 + 2 * α)) +
      2 * ∑ k ∈ hybridDiscreteNodes N,
        (∫ x in Set.Ioo (0 : ℝ) 1,
          (u.coeff k - (u.cont.toLp : ℝ → ℝ) x) * (φ.coeff k - (φ.cont.toLp : ℝ → ℝ) x) /
            |(k : ℝ) - x| ^ (1 + 2 * α)) +
      ∑ p ∈ (hybridDiscreteNodes N ×ˢ hybridDiscreteNodes N).filter (fun p ↦ p.1 ≠ p.2),
        (u.coeff p.1 - u.coeff p.2) * (φ.coeff p.1 - φ.coeff p.2) /
          |(p.1 : ℝ) - (p.2 : ℝ)| ^ (1 + 2 * α) +
      lam * ∫ x, (u.toHybridL2 : ℝ → ℝ) x * (φ.toHybridL2 : ℝ → ℝ) x ∂hybridMeasure N =
    ∫ x, (f : ℝ → ℝ) x * (φ.toHybridL2 : ℝ → ℝ) x ∂hybridMeasure N := by
  rw [← gagliardoBilin_real_eq_integral α (Set.Ioo (0 : ℝ) 1) u.cont φ.cont]
  exact weak_euler_lagrange_split hlam f hu φ

/-- Continuous-phase weak equation (Remark 3.6, `\eqref{eq:strong-continuous}`, lines 592–597):
testing `\eqref{eq:split-weak-form}` with purely continuous $\varphi = (\psi, 0, \dots, 0)$ yields
the nonlocal continuous transmission identity on $(0, 1)$. -/
theorem weakSolution_continuous_equation {N : ℕ} (α lam : ℝ)
    (f : Lp ℝ 2 (hybridMeasure N)) {u : HybridSpace N α} (hu : IsWeakSolution α lam f u)
    (ψ : GagliardoH α (Set.Ioo (0 : ℝ) 1)) :
    gagliardoBilin α (Set.Ioo (0 : ℝ) 1) u.cont ψ +
      2 * ∑ k ∈ hybridDiscreteNodes N,
        (∫ x in Set.Ioo (0 : ℝ) 1,
          ((u.cont.toLp : ℝ → ℝ) x - u.coeff k) * (ψ.toLp : ℝ → ℝ) x /
            |(k : ℝ) - x| ^ (1 + 2 * α)) +
      lam * ∫ x in Set.Ioo (0 : ℝ) 1, (u.cont.toLp : ℝ → ℝ) x * (ψ.toLp : ℝ → ℝ) x =
    ∫ x in Set.Ioo (0 : ℝ) 1, (f : ℝ → ℝ) x * (ψ.toLp : ℝ → ℝ) x := by
  let φ : HybridSpace N α := ⟨ψ, 0⟩
  have hsplit := (weakSolution_iff_split α lam f u).mp hu φ
  have hφ_coeff : ∀ k : ℕ, φ.coeff k = 0 := fun k ↦ by
    rw [HybridSpace.coeff_def]
    split_ifs <;> rfl
  have hdd : (∑ p ∈ (hybridDiscreteNodes N ×ˢ hybridDiscreteNodes N).filter (fun p ↦ p.1 ≠ p.2),
        (u.coeff p.1 - u.coeff p.2) * (φ.coeff p.1 - φ.coeff p.2) /
          |(p.1 : ℝ) - (p.2 : ℝ)| ^ (1 + 2 * α)) = 0 := by
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [hφ_coeff p.1, hφ_coeff p.2]
    ring
  have huφ_int : (∫ x, (u.toHybridL2 : ℝ → ℝ) x * (φ.toHybridL2 : ℝ → ℝ) x ∂hybridMeasure N) =
      ∫ x in Set.Ioo (0 : ℝ) 1, (u.cont.toLp : ℝ → ℝ) x * (ψ.toLp : ℝ → ℝ) x := by
    rw [integral_mul_hybridMeasure_eq_inner, u.inner_toHybridL2 φ]
    have hdisc : (∑ i : Fin N, u.disc i * φ.disc i) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      dsimp only [φ]
      simp
    rw [hdisc, add_zero, L2.inner_def]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [φ]
    rw [RCLike.inner_apply, RCLike.conj_to_real, mul_comm]
  have hfφ_int : (∫ x, (f : ℝ → ℝ) x * (φ.toHybridL2 : ℝ → ℝ) x ∂hybridMeasure N) =
      ∫ x in Set.Ioo (0 : ℝ) 1, (f : ℝ → ℝ) x * (ψ.toLp : ℝ → ℝ) x := by
    have hfφ_mem :
        Integrable (fun x ↦ (f : ℝ → ℝ) x * (φ.toHybridL2 : ℝ → ℝ) x) (hybridMeasure N) :=
      (Lp.memLp f).integrable_mul (Lp.memLp φ.toHybridL2)
    rw [integral_hybridMeasure (integrable_hybridMeasure_iff.mp hfφ_mem)]
    have hcont_eq : (∫ x in Set.Ioo (0 : ℝ) 1, (f : ℝ → ℝ) x * (φ.toHybridL2 : ℝ → ℝ) x) =
        ∫ x in Set.Ioo (0 : ℝ) 1, (f : ℝ → ℝ) x * (ψ.toLp : ℝ → ℝ) x := by
      refine integral_congr_ae ?_
      filter_upwards [φ.toHybridL2_ae_eq_restrict_Ioo] with x hx
      rw [hx]
    have hdisc_zero : (∑ k ∈ hybridDiscreteNodes N,
        (f : ℝ → ℝ) (k : ℝ) * (φ.toHybridL2 : ℝ → ℝ) (k : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [φ.toHybridL2_natCast_of_mem hk, hφ_coeff k, mul_zero]
    rw [hcont_eq, hdisc_zero, add_zero]
  rw [hdd, huφ_int, hfφ_int] at hsplit
  rw [← hsplit]
  congr 1
  rw [add_zero]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1 with x
  rw [hφ_coeff k]
  dsimp only [φ]
  ring

/-- Discrete nodal balance equation (Remark 3.6, `\eqref{eq:strong-discrete}`, lines 598–603):
for every $m \in \{2, \dots, N + 1\}$,
$2 \int_0^1 \frac{a_m - v(x)}{|m - x|^{1 + 2\alpha}}\,dx +
2 \sum_{j = 2,\, j \neq m}^{N + 1} \frac{a_m - a_j}{|m - j|^{1 + 2\alpha}} + \lambda a_m = f(m)$. -/
theorem weakSolution_discrete_balance {N : ℕ} (α lam : ℝ)
    (f : Lp ℝ 2 (hybridMeasure N)) {u : HybridSpace N α} (hu : IsWeakSolution α lam f u)
    {m : ℕ} (hm : m ∈ hybridDiscreteNodes N) :
    2 * (∫ x in Set.Ioo (0 : ℝ) 1,
          (u.coeff m - (u.cont.toLp : ℝ → ℝ) x) / |(m : ℝ) - x| ^ (1 + 2 * α)) +
      2 * ∑ j ∈ (hybridDiscreteNodes N).erase m,
            (u.coeff m - u.coeff j) / |(m : ℝ) - (j : ℝ)| ^ (1 + 2 * α) +
      lam * u.coeff m =
    (f : ℝ → ℝ) (m : ℝ) := by
  let i₀ : Fin N := (hybridNodeEquiv N).symm ⟨m, hm⟩
  let φ : HybridSpace N α := ⟨0, WithLp.toLp 2 fun i : Fin N ↦ if i = i₀ then (1 : ℝ) else 0⟩
  have hφ_coeff : ∀ k : ℕ, φ.coeff k = if k = m then 1 else 0 := by
    intro k
    rw [HybridSpace.coeff_def]
    split_ifs with hk hkm hkm2
    · subst hkm
      dsimp only [φ, i₀]
      simp
    · dsimp only [φ, i₀]
      have hne_i : (hybridNodeEquiv N).symm ⟨k, hk⟩ ≠ (hybridNodeEquiv N).symm ⟨m, hm⟩ := by
        intro heq
        have hsub : (⟨k, hk⟩ : hybridDiscreteNodes N) = ⟨m, hm⟩ :=
          (hybridNodeEquiv N).symm.injective heq
        exact hkm (congrArg Subtype.val hsub)
      simp [hne_i]
    · exact False.elim (hk (hkm2 ▸ hm))
    · rfl
  have hsplit := (weakSolution_iff_split α lam f u).mp hu φ
  have hcc : gagliardoBilin α (Set.Ioo (0 : ℝ) 1) u.cont φ.cont = 0 := by
    dsimp only [φ]
    rw [gagliardoBilin_def]
    simp
  have hzero_φ : (φ.cont.toLp : ℝ → ℝ) =ᵐ[(volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)] 0 := by
    dsimp only [φ]
    rw [GagliardoH.toLp_zero]
    exact Lp.coeFn_zero _ _ _
  have hcd : (∑ k ∈ hybridDiscreteNodes N,
        ∫ x in Set.Ioo (0 : ℝ) 1,
          (u.coeff k - (u.cont.toLp : ℝ → ℝ) x) * (φ.coeff k - (φ.cont.toLp : ℝ → ℝ) x) /
            |(k : ℝ) - x| ^ (1 + 2 * α)) =
      ∫ x in Set.Ioo (0 : ℝ) 1,
        (u.coeff m - (u.cont.toLp : ℝ → ℝ) x) / |(m : ℝ) - x| ^ (1 + 2 * α) := by
    rw [← Finset.add_sum_erase _ _ hm]
    have hrest : (∑ k ∈ (hybridDiscreteNodes N).erase m,
        ∫ x in Set.Ioo (0 : ℝ) 1,
          (u.coeff k - (u.cont.toLp : ℝ → ℝ) x) * (φ.coeff k - (φ.cont.toLp : ℝ → ℝ) x) /
            |(k : ℝ) - x| ^ (1 + 2 * α)) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkm : k ≠ m := (Finset.mem_erase.mp hk).1
      have hae :
          (fun x : ℝ ↦
            (u.coeff k - (u.cont.toLp : ℝ → ℝ) x) * (φ.coeff k - (φ.cont.toLp : ℝ → ℝ) x) /
              |(k : ℝ) - x| ^ (1 + 2 * α)) =ᵐ[
            (volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)] 0 := by
        filter_upwards [hzero_φ] with x hx
        simp [hφ_coeff k, hkm, hx]
      rw [integral_congr_ae hae]
      simp
    rw [hrest, add_zero]
    refine integral_congr_ae ?_
    filter_upwards [hzero_φ] with x hx
    simp only [hφ_coeff m, ↓reduceIte, hx, Pi.zero_apply, sub_zero, mul_one]
  have hdd : (∑ p ∈ (hybridDiscreteNodes N ×ˢ hybridDiscreteNodes N).filter (fun p ↦ p.1 ≠ p.2),
        (u.coeff p.1 - u.coeff p.2) * (φ.coeff p.1 - φ.coeff p.2) /
          |(p.1 : ℝ) - (p.2 : ℝ)| ^ (1 + 2 * α)) =
      2 * ∑ j ∈ (hybridDiscreteNodes N).erase m,
        (u.coeff m - u.coeff j) / |(m : ℝ) - (j : ℝ)| ^ (1 + 2 * α) := by
    rw [Finset.sum_filter, Finset.sum_product]
    have houter : (∑ k ∈ hybridDiscreteNodes N, ∑ j ∈ hybridDiscreteNodes N,
        if k ≠ j then
          (u.coeff k - u.coeff j) * (φ.coeff k - φ.coeff j) /
            |(k : ℝ) - (j : ℝ)| ^ (1 + 2 * α)
        else 0) =
      (∑ j ∈ hybridDiscreteNodes N,
        if m ≠ j then
          (u.coeff m - u.coeff j) * (1 - φ.coeff j) / |(m : ℝ) - (j : ℝ)| ^ (1 + 2 * α)
        else 0) +
      ∑ k ∈ (hybridDiscreteNodes N).erase m, ∑ j ∈ hybridDiscreteNodes N,
        if k ≠ j then
          (u.coeff k - u.coeff j) * (0 - φ.coeff j) / |(k : ℝ) - (j : ℝ)| ^ (1 + 2 * α)
        else 0 := by
      rw [← Finset.add_sum_erase _ _ hm]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs
        · simp [hφ_coeff m]
        · rfl
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkm : k ≠ m := (Finset.mem_erase.mp hk).1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs
        · simp [hφ_coeff k, hkm]
        · rfl
    rw [houter]
    have hfirst : (∑ j ∈ hybridDiscreteNodes N,
        if m ≠ j then
          (u.coeff m - u.coeff j) * (1 - φ.coeff j) / |(m : ℝ) - (j : ℝ)| ^ (1 + 2 * α)
        else 0) =
      ∑ j ∈ (hybridDiscreteNodes N).erase m,
        (u.coeff m - u.coeff j) / |(m : ℝ) - (j : ℝ)| ^ (1 + 2 * α) := by
      rw [← Finset.add_sum_erase _ _ hm]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j ≠ m := (Finset.mem_erase.mp hj).1
      simp [hjm.symm, hφ_coeff j, hjm]
    have hsecond : (∑ k ∈ (hybridDiscreteNodes N).erase m, ∑ j ∈ hybridDiscreteNodes N,
        if k ≠ j then
          (u.coeff k - u.coeff j) * (0 - φ.coeff j) / |(k : ℝ) - (j : ℝ)| ^ (1 + 2 * α)
        else 0) =
      ∑ k ∈ (hybridDiscreteNodes N).erase m,
        (u.coeff m - u.coeff k) / |(m : ℝ) - (k : ℝ)| ^ (1 + 2 * α) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≠ m := (Finset.mem_erase.mp hk).1
      rw [← Finset.add_sum_erase _ _ hm]
      have hrest : (∑ j ∈ (hybridDiscreteNodes N).erase m,
          if k ≠ j then
            (u.coeff k - u.coeff j) * (0 - φ.coeff j) / |(k : ℝ) - (j : ℝ)| ^ (1 + 2 * α)
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hjm : j ≠ m := (Finset.mem_erase.mp hj).1
        split_ifs
        · simp [hφ_coeff j, hjm]
        · rfl
      rw [hrest, add_zero, abs_sub_comm]
      simp only [ne_eq, hkm, not_false_eq_true, ↓reduceIte, hφ_coeff m, zero_sub, mul_neg,
        mul_one, neg_sub]
    rw [hfirst, hsecond, ← two_mul]
  have huφ_int : (∫ x, (u.toHybridL2 : ℝ → ℝ) x * (φ.toHybridL2 : ℝ → ℝ) x ∂hybridMeasure N) =
      u.coeff m := by
    have huφ_mem : Integrable (fun x ↦ (u.toHybridL2 : ℝ → ℝ) x * (φ.toHybridL2 : ℝ → ℝ) x)
        (hybridMeasure N) :=
      (Lp.memLp u.toHybridL2).integrable_mul (Lp.memLp φ.toHybridL2)
    rw [integral_hybridMeasure (integrable_hybridMeasure_iff.mp huφ_mem)]
    have hcont_zero : (∫ x in Set.Ioo (0 : ℝ) 1,
        (u.toHybridL2 : ℝ → ℝ) x * (φ.toHybridL2 : ℝ → ℝ) x) = 0 := by
      have hae : (fun x ↦ (u.toHybridL2 : ℝ → ℝ) x * (φ.toHybridL2 : ℝ → ℝ) x) =ᵐ[
          (volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)] 0 := by
        filter_upwards [φ.toHybridL2_ae_eq_restrict_Ioo, hzero_φ] with x hx1 hx2
        simp [hx1, hx2]
      rw [integral_congr_ae hae]
      simp
    rw [hcont_zero, zero_add, ← Finset.add_sum_erase _ _ hm,
      u.toHybridL2_natCast_of_mem hm, φ.toHybridL2_natCast_of_mem hm]
    have hrest : (∑ k ∈ (hybridDiscreteNodes N).erase m,
        (u.toHybridL2 : ℝ → ℝ) (k : ℝ) * (φ.toHybridL2 : ℝ → ℝ) (k : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkm : k ≠ m := (Finset.mem_erase.mp hk).1
      rw [φ.toHybridL2_natCast_of_mem (Finset.mem_of_mem_erase hk)]
      simp [hφ_coeff k, hkm]
    rw [hrest, add_zero]
    simp [hφ_coeff m]
  have hfφ_int : (∫ x, (f : ℝ → ℝ) x * (φ.toHybridL2 : ℝ → ℝ) x ∂hybridMeasure N) =
      (f : ℝ → ℝ) (m : ℝ) := by
    have hfφ_mem :
        Integrable (fun x ↦ (f : ℝ → ℝ) x * (φ.toHybridL2 : ℝ → ℝ) x) (hybridMeasure N) :=
      (Lp.memLp f).integrable_mul (Lp.memLp φ.toHybridL2)
    rw [integral_hybridMeasure (integrable_hybridMeasure_iff.mp hfφ_mem)]
    have hcont_zero : (∫ x in Set.Ioo (0 : ℝ) 1,
        (f : ℝ → ℝ) x * (φ.toHybridL2 : ℝ → ℝ) x) = 0 := by
      have hae : (fun x ↦ (f : ℝ → ℝ) x * (φ.toHybridL2 : ℝ → ℝ) x) =ᵐ[
          (volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)] 0 := by
        filter_upwards [φ.toHybridL2_ae_eq_restrict_Ioo, hzero_φ] with x hx1 hx2
        simp [hx1, hx2]
      rw [integral_congr_ae hae]
      simp
    rw [hcont_zero, zero_add, ← Finset.add_sum_erase _ _ hm,
      φ.toHybridL2_natCast_of_mem hm]
    have hrest : (∑ k ∈ (hybridDiscreteNodes N).erase m,
        (f : ℝ → ℝ) (k : ℝ) * (φ.toHybridL2 : ℝ → ℝ) (k : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkm : k ≠ m := (Finset.mem_erase.mp hk).1
      rw [φ.toHybridL2_natCast_of_mem (Finset.mem_of_mem_erase hk)]
      simp [hφ_coeff k, hkm]
    rw [hrest, add_zero]
    simp [hφ_coeff m]
  rw [hcc, hdd, huφ_int, hfφ_int] at hsplit
  rw [← hsplit, zero_add]
  simp only [hcd]

end Papers.arxiv_2603_14178
