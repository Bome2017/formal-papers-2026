module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hemanta Ban, Seddik M. Djouadi, Kevin
   Tomsovic, "Distributed Attraction-Repulsion Potential for Multi-Agent Formation Control",
   arXiv:2605.01161 (v1), https://arxiv.org/abs/2605.01161v1, DOI:
   https://doi.org/10.1109/ACC62118.2026.11615769. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_01161.Potential

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Multi-Agent Equilibrium Formations and Two-Agent Hessian Analysis (Sections II and IV)

This module formalizes the multi-agent equilibrium formation analyses of Section II and the
associated Hessian and equilibrium energy calculations of Section IV of Hemanta Ban, Seddik M.
Djouadi, and Kevin Tomsovic, *"Distributed Attraction-Repulsion Potential for Multi-Agent Formation
Control"* (`arXiv:2605.01161v1`), under standard Lean axioms:

1. Counterexample (`errata_eq9_exponent_typo_counterexample`) to the typographical exponent `12`
   (in place of `6`) in the second numerator of the displayed Eq. (6).
2. Complete characterization of two-agent ($N = 2$) equilibria (`mem_equilibriumSet_two_iff`),
   their minimum potential value $-a$ (`totalPotential_two_equilibrium`), and the exact Fréchet
   derivative `twoAgentEquilibriumHessian` of `potentialGrad` at every two-agent equilibrium
   (`hasFDerivAt_potentialGrad_two_equilibrium`), together with its eigenvalue
   $\lambda_{\min}(H) = 2\phi''(\sigma, r^*) = 144a / (2^{1/3}\sigma^2)$ along the inter-agent
   separation mode `twoAgentSeparationMode`, its kernel on uniform translations and orthogonal
   perturbations, and its exact quadratic form.
3. Explicit construction and equilibrium verification of the three-agent ($N = 3$) equilateral
   triangle formation (`equilateralTriangleConfig`) and symmetric collinear formation
   (`collinearThreeConfig`), proving that the exact collinear equilibrium spacing
   $b^\star(\sigma) = (2731/1376)^{1/6}\sigma \in (1.1210\,\sigma, 1.1211\,\sigma)$ satisfies
   $r_{01} = r_{12} = b^\star(\sigma) < 2^{1/6}\sigma < 2b^\star(\sigma) = r_{02}$
   (`collinearThreeConfig_equilibrium_pairDist_bounds`,
   `pairDist_collinearThreeConfig_equilibrium_ne_ljEquilibriumDist`) — verifying that this
   equilibrium is non-equilateral and places no pair at the $N = 2$ zero-force distance
   $2^{1/6}\sigma$ — while achieving exact potential energy $-(5547/2731)\,a$ strictly above the
   equilateral triangle minimum $-3a$ (`totalPotential_equilateral_lt_collinear`).
4. Verification that the 4-digit decimal configuration
   `collinearThreeConfig ((11213 / 10000 : ℝ) * σ)` displayed in Section II
   (`ACC2026_arxiv2.tex`, line 359) is a rounding approximation rather than an exact equilibrium
   (`collinearThreeConfig_11213_ne_equilibrium`,
   `potentialGrad_collinearThreeConfig_11213_ne_zero`).

## Main declarations

- `Papers.arxiv_2605_01161.errata_eq9_exponent_typo_counterexample`: counterexample to the
  exponent `12` in the attractive term of the printed Eq. (6).
- `Papers.arxiv_2605_01161.mem_equilibriumSet_two_iff`,
  `Papers.arxiv_2605_01161.totalPotential_two_equilibrium`,
  `Papers.arxiv_2605_01161.twoAgentHessianEigenvalue`,
  `Papers.arxiv_2605_01161.twoAgentEquilibriumHessian`,
  `Papers.arxiv_2605_01161.hasFDerivAt_potentialGrad_two_equilibrium`,
  `Papers.arxiv_2605_01161.twoAgentSeparationMode`,
  `Papers.arxiv_2605_01161.twoAgentEquilibriumHessian_apply_separationMode`,
  `Papers.arxiv_2605_01161.twoAgentEquilibriumHessian_apply_translation`,
  `Papers.arxiv_2605_01161.twoAgentEquilibriumHessian_apply_orthogonal`,
  `Papers.arxiv_2605_01161.twoAgentEquilibriumHessian_quadraticForm`: $N = 2$ equilibrium
  characterization, minimum energy, and exact Fréchet Hessian spectrum and quadratic form.
- `Papers.arxiv_2605_01161.planarVec`, `Papers.arxiv_2605_01161.equilateralTriangleConfig`,
  `Papers.arxiv_2605_01161.mem_equilibriumSet_equilateralTriangleConfig_iff`,
  `Papers.arxiv_2605_01161.equilateralTriangleConfig_mem_equilibriumSet`,
  `Papers.arxiv_2605_01161.totalPotential_equilateralTriangleConfig_equilibrium`: $N = 3$
  equilateral triangle equilibrium formation and global minimum energy $-3a$.
- `Papers.arxiv_2605_01161.collinearThreeConfig`,
  `Papers.arxiv_2605_01161.collinearEquilibriumSpacing`,
  `Papers.arxiv_2605_01161.collinearEquilibriumSpacing_bounds`,
  `Papers.arxiv_2605_01161.mem_equilibriumSet_collinearThreeConfig_iff`,
  `Papers.arxiv_2605_01161.collinearThreeConfig_mem_equilibriumSet`,
  `Papers.arxiv_2605_01161.collinearThreeConfig_11213_ne_equilibrium`,
  `Papers.arxiv_2605_01161.potentialGrad_collinearThreeConfig_11213_ne_zero`,
  `Papers.arxiv_2605_01161.totalPotential_collinearThreeConfig_equilibrium`,
  `Papers.arxiv_2605_01161.collinearThreeConfig_equilibrium_pairDist_bounds`,
  `Papers.arxiv_2605_01161.pairDist_collinearThreeConfig_equilibrium_ne_ljEquilibriumDist`,
  `Papers.arxiv_2605_01161.totalPotential_equilateral_lt_collinear`: $N = 3$ collinear
  equilibrium spacing, non-equilateral and non-$2^{1/6}\sigma$ distance bounds, $1.1213\,\sigma$
  numerical rounding verification, and energy comparison.

## Source correspondence

From `ACC2026_arxiv2.tex`:
- `\label{eq9}` (line 230): `errata_eq9_exponent_typo_counterexample`.
- Lines 334–350: `equilateralTriangleConfig`,
  `pairDist_equilateralTriangleConfig`, `mem_equilibriumSet_equilateralTriangleConfig_iff`,
  `equilateralTriangleConfig_mem_equilibriumSet`,
  `totalPotential_equilateralTriangleConfig_equilibrium`.
- Lines 352–366: `collinearThreeConfig`, `collinearEquilibriumSpacing`,
  `collinearEquilibriumSpacing_bounds`, `mem_equilibriumSet_collinearThreeConfig_iff`,
  `collinearThreeConfig_mem_equilibriumSet`, `collinearThreeConfig_11213_ne_equilibrium`,
  `potentialGrad_collinearThreeConfig_11213_ne_zero`,
  `totalPotential_collinearThreeConfig_equilibrium`,
  `collinearThreeConfig_equilibrium_pairDist_bounds`,
  `pairDist_collinearThreeConfig_equilibrium_ne_ljEquilibriumDist`,
  `totalPotential_equilateral_lt_collinear`.
- Section IV-E (lines 651–672): `mem_equilibriumSet_two_iff`, `totalPotential_two_equilibrium`,
  `twoAgentHessianEigenvalue`, `twoAgentHessianEigenvalue_eq`, `twoAgentEquilibriumHessian`,
  `hasFDerivAt_potentialGrad_two_equilibrium`, `twoAgentSeparationMode`,
  `twoAgentEquilibriumHessian_apply_separationMode`,
  `twoAgentEquilibriumHessian_apply_translation`,
  `twoAgentEquilibriumHessian_apply_orthogonal`, `twoAgentEquilibriumHessian_quadraticForm`.

## Formalization notes

- In Section II (`ACC2026_arxiv2.tex`, line 359), the collinear
  equilibrium coordinates are printed with the 4-digit decimal factor $1.1213\,\sigma$, whereas
  the exact root of the outer-agent force balance $\phi'(\sigma, b) + \phi'(\sigma, 2b) = 0$ is
  $b^\star(\sigma) = (2731/1376)^{1/6}\sigma \in (1.1210\,\sigma, 1.1211\,\sigma)$ (approximately
  $1.12103\,\sigma$, matching Section IV-B, line 616, which reports $r_{12} = r_{23} = 0.5605$ and
  $r_{13} = 1.1210$ at $\sigma = 0.50$). `collinearThreeConfig_11213_ne_equilibrium` and
  `potentialGrad_collinearThreeConfig_11213_ne_zero` certify that `1.1213 * σ` is not an exact
  equilibrium spacing.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_01161

open Filter Function Metric Set Topology
open scoped ContDiff InnerProductSpace Topology

/-! ### 1. Eq. (6) Typographical Exponent Counterexample -/

/-- Counterexample to the unedited display in Eq. (6), where the second term inside the square
brackets is printed with numerator $6\sigma_{ij}^{12}$ instead of $6\sigma_{ij}^6$. For the
benchmark parameters $a = 1$ and $\sigma_{ij} = 1/2$ at the pair equilibrium distance
$r = 2^{1/6}\sigma_{ij}$, the true derivative `ljPairDeriv 1 (1 / 2) r` vanishes, whereas the
unedited formula evaluates to a strictly negative number. -/
theorem errata_eq9_exponent_typo_counterexample :
    ∃ a σ r : ℝ, 0 < a ∧ 0 < σ ∧ 0 < r ∧
      r = ljEquilibriumDist σ ∧
      ljPairDeriv a σ r = 0 ∧
      4 * a * (-12 * σ ^ 12 / r ^ 13 + 6 * σ ^ 12 / r ^ 7) < 0 := by
  have hσ : (0 : ℝ) < 1 / 2 := by norm_num
  have hr_pos : 0 < ljEquilibriumDist (1 / 2) := ljEquilibriumDist_pos hσ
  refine ⟨1, 1 / 2, ljEquilibriumDist (1 / 2), one_pos, hσ, hr_pos, rfl, ?_, ?_⟩
  · exact (ljPairDeriv_eq_zero_iff one_pos hσ hr_pos).2 rfl
  · have hr6 : (ljEquilibriumDist (1 / 2)) ^ 6 = 1 / 32 := by
      rw [ljEquilibriumDist_pow_six]
      norm_num
    have h_eq : 4 * (1 : ℝ) * (-12 * (1 / 2 : ℝ) ^ 12 / (ljEquilibriumDist (1 / 2)) ^ 13 +
        6 * (1 / 2 : ℝ) ^ 12 / (ljEquilibriumDist (1 / 2)) ^ 7) =
        24 * (1 / 2 : ℝ) ^ 12 * ((ljEquilibriumDist (1 / 2)) ^ 6 - 2) /
          (ljEquilibriumDist (1 / 2)) ^ 13 := by
      have hr13 : (ljEquilibriumDist (1 / 2)) ^ 13 ≠ 0 := pow_ne_zero 13 hr_pos.ne'
      have hr7 : (ljEquilibriumDist (1 / 2)) ^ 7 ≠ 0 := pow_ne_zero 7 hr_pos.ne'
      field_simp [hr13, hr7]
      ring
    rw [h_eq, hr6]
    exact div_neg_of_neg_of_pos (by norm_num) (pow_pos hr_pos 13)

/-! ### 2. Two-Agent ($N = 2$) Equilibrium Characterization and Hessian -/

section TwoAgentEquilibrium

variable {d : ℕ}

/-- Explicit enumeration `upperPairs 2 = {(0, 1)}`. -/
lemma upperPairs_two : upperPairs 2 = {(0, 1)} := by
  decide

/-- For $N = 2$ agents, the total Lennard-Jones potential reduces to the single pair term
$\phi(\sigma_{01}, r_{01})$. -/
theorem totalPotential_two_eq (a : ℝ) (σ : Fin 2 → Fin 2 → ℝ) (x : Config 2 d) :
    totalPotential a σ x = ljPairPotential a (σ 0 1) (pairDist x 0 1) := by
  rw [totalPotential_def, upperPairs_two, Finset.sum_singleton]

private lemma finTwo_erase_zero : Finset.univ.erase (0 : Fin 2) = {1} := by decide

private lemma finTwo_erase_one : Finset.univ.erase (1 : Fin 2) = {0} := by decide

/-- Partial gradient of the $N = 2$ total potential with respect to agent $0$:
$\nabla_{\mathbf{x}_0} U(\mathbf{x}) = \phi'(\sigma_{01}, r_{01})\,\mathbf{r}_{01}$. -/
theorem potentialGrad_two_zero (a : ℝ) (σ : Fin 2 → Fin 2 → ℝ) (x : Config 2 d) :
    potentialGrad a σ x 0 = ljPairDeriv a (σ 0 1) (pairDist x 0 1) • unitDir x 0 1 := by
  rw [potentialGrad_apply, finTwo_erase_zero, Finset.sum_singleton]

/-- Partial gradient of the $N = 2$ total potential with respect to agent $1$:
$\nabla_{\mathbf{x}_1} U(\mathbf{x}) = \phi'(\sigma_{10}, r_{10})\,\mathbf{r}_{10}$. -/
theorem potentialGrad_two_one (a : ℝ) (σ : Fin 2 → Fin 2 → ℝ) (x : Config 2 d) :
    potentialGrad a σ x 1 = ljPairDeriv a (σ 1 0) (pairDist x 1 0) • unitDir x 1 0 := by
  rw [potentialGrad_apply, finTwo_erase_one, Finset.sum_singleton]

/-- A two-agent configuration $\mathbf{x} \in (\mathbb{R}^d)^2$ is collision-free if and only if
$r_{01} > 0$ ($\mathbf{x}_0 \ne \mathbf{x}_1$). -/
theorem isCollisionFreeConfig_two_iff (x : Config 2 d) :
    IsCollisionFreeConfig x ↔ 0 < pairDist x 0 1 := by
  rw [pairDist_pos_iff]
  refine ⟨fun hx ↦ hx 0 1 (by decide), fun h01 i j hij ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> first | contradiction | exact h01 | exact h01.symm

/-- Two-agent equilibrium characterization: for $N = 2$ with $a > 0$ and symmetric contact
distance $\sigma_{01} = \sigma_{10} > 0$, a stationary state $(\mathbf{x}, 0)$ belongs to the
equilibrium set $\Omega_e$ if and only if the inter-agent distance equals the zero-force distance
$r_{01} = \sigma_{0,01} = 2^{1/6}\sigma_{01}$. -/
theorem mem_equilibriumSet_two_iff {a : ℝ} {σ : Fin 2 → Fin 2 → ℝ} (ha : 0 < a)
    (hσ_pos : 0 < σ 0 1) (hσ_symm : σ 1 0 = σ 0 1) (x : Config 2 d) :
    (x, (0 : Config 2 d)) ∈ equilibriumSet a σ ↔ pairDist x 0 1 = ljEquilibriumDist (σ 0 1) := by
  rw [mem_equilibriumSet_iff, isCollisionFreeConfig_two_iff]
  constructor
  · rintro ⟨hr_pos, _, hgrad⟩
    have hg0 : potentialGrad a σ x 0 = 0 := congr_fun hgrad 0
    rw [potentialGrad_two_zero] at hg0
    have hnorm : ‖ljPairDeriv a (σ 0 1) (pairDist x 0 1) • unitDir x 0 1‖ = 0 := by
      rw [hg0, norm_zero]
    rw [norm_smul, norm_unitDir (pairDist_pos_iff.mp hr_pos), mul_one, norm_eq_zero] at hnorm
    exact (ljPairDeriv_eq_zero_iff ha hσ_pos hr_pos).mp hnorm
  · intro hr_eq
    have hr_pos : 0 < pairDist x 0 1 := hr_eq ▸ ljEquilibriumDist_pos hσ_pos
    refine ⟨hr_pos, rfl, ?_⟩
    have hd0 := (ljPairDeriv_eq_zero_iff ha hσ_pos hr_pos).mpr hr_eq
    ext i : 1
    fin_cases i
    · change potentialGrad a σ x 0 = 0
      rw [potentialGrad_two_zero, hd0, zero_smul]
    · change potentialGrad a σ x 1 = 0
      rw [potentialGrad_two_one, hσ_symm, pairDist_comm x 1 0, hd0, zero_smul]

/-- At any two-agent equilibrium state $(\mathbf{x}_e, 0) \in \Omega_e$ ($a > 0$,
$\sigma_{01} = \sigma_{10} > 0$), the total potential energy achieves its global minimum $-a$. -/
theorem totalPotential_two_equilibrium {a : ℝ} {σ : Fin 2 → Fin 2 → ℝ} (ha : 0 < a)
    (hσ_pos : 0 < σ 0 1) (hσ_symm : σ 1 0 = σ 0 1) {x : Config 2 d}
    (hx : (x, (0 : Config 2 d)) ∈ equilibriumSet a σ) :
    totalPotential a σ x = -a := by
  have hr_eq := (mem_equilibriumSet_two_iff ha hσ_pos hσ_symm x).mp hx
  rw [totalPotential_two_eq, hr_eq, ljPairPotential_equilibrium a hσ_pos]

/-- Minimum positive eigenvalue $\lambda_{\min}(H) = 2\phi''(\sigma, r^*)$ of the two-agent Hessian
$H = \nabla^2_{\mathbf{x}} U(\mathbf{x}^\star)$ along the inter-agent separation mode at the
equilibrium distance $r^* = 2^{1/6}\sigma$. -/
def twoAgentHessianEigenvalue (a σ : ℝ) : ℝ :=
  2 * ljPairSecondDeriv a σ (ljEquilibriumDist σ)

/-- Definitional equality for `twoAgentHessianEigenvalue`. -/
lemma twoAgentHessianEigenvalue_def (a σ : ℝ) :
    twoAgentHessianEigenvalue a σ = 2 * ljPairSecondDeriv a σ (ljEquilibriumDist σ) := rfl

/-- Closed-form expression $\lambda_{\min}(H) = 144a / (2^{1/3}\sigma^2)$ for
`twoAgentHessianEigenvalue` when $\sigma > 0$. -/
theorem twoAgentHessianEigenvalue_eq (a : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    twoAgentHessianEigenvalue a σ = 144 * a / ((2 : ℝ) ^ ((1 : ℝ) / 3) * σ ^ 2) := by
  rw [twoAgentHessianEigenvalue, ljPairSecondDeriv_equilibrium a hσ]; ring

/-- Explicit two-agent Hessian linear operator $H = \nabla^2_{\mathbf{x}} U(\mathbf{x}^\star)$
at an equilibrium configuration $\mathbf{x} \in (\mathbb{R}^d)^2$, mapping a displacement
$\mathbf{h} = (\mathbf{h}_0, \mathbf{h}_1)$ to
$\pm (\phi''(s, r^*)\langle \mathbf{r}_{01}, \mathbf{h}_0 - \mathbf{h}_1 \rangle)\,\mathbf{r}_{01}$.
-/
def twoAgentEquilibriumHessian (a s : ℝ) (x : Config 2 d) :
    Config 2 d →L[ℝ] Config 2 d :=
  let proj := fun i : Fin 2 ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ AgentPos d) i
  let L₀ : Config 2 d →L[ℝ] AgentPos d :=
    (ljPairSecondDeriv a s (ljEquilibriumDist s) •
      ((innerSL ℝ (unitDir x 0 1)).comp (proj 0 - proj 1))).smulRight (unitDir x 0 1)
  ContinuousLinearMap.pi fun i : Fin 2 ↦ if i = 0 then L₀ else -L₀

/-- Agent $0$ component of `twoAgentEquilibriumHessian`. -/
@[simp, grind =]
lemma twoAgentEquilibriumHessian_apply_zero (a s : ℝ) (x h : Config 2 d) :
    twoAgentEquilibriumHessian a s x h 0 =
      (ljPairSecondDeriv a s (ljEquilibriumDist s) * ⟪unitDir x 0 1, h 0 - h 1⟫_ℝ) •
        unitDir x 0 1 := by
  simp [twoAgentEquilibriumHessian, inner_sub_right]

/-- Agent $1$ component of `twoAgentEquilibriumHessian`. -/
@[simp, grind =]
lemma twoAgentEquilibriumHessian_apply_one (a s : ℝ) (x h : Config 2 d) :
    twoAgentEquilibriumHessian a s x h 1 =
      -((ljPairSecondDeriv a s (ljEquilibriumDist s) * ⟪unitDir x 0 1, h 0 - h 1⟫_ℝ) •
        unitDir x 0 1) := by
  simp [twoAgentEquilibriumHessian, inner_sub_right]

/-- The explicit linear operator `twoAgentEquilibriumHessian a (σ 0 1) x` is the Fréchet
derivative of `potentialGrad a σ` at every two-agent equilibrium $(\mathbf{x}, 0) \in \Omega_e$. -/
theorem hasFDerivAt_potentialGrad_two_equilibrium {a : ℝ} (ha : 0 < a)
    {σ : Fin 2 → Fin 2 → ℝ} (hσ_symm : σ 0 1 = σ 1 0) (hσ_pos : 0 < σ 0 1)
    {x : Config 2 d} (hx : (x, (0 : Config 2 d)) ∈ equilibriumSet a σ) :
    HasFDerivAt (potentialGrad a σ) (twoAgentEquilibriumHessian a (σ 0 1) x) x := by
  have hr_eq : pairDist x 0 1 = ljEquilibriumDist (σ 0 1) :=
    (mem_equilibriumSet_two_iff ha hσ_pos hσ_symm.symm x).mp hx
  have hr_pos : 0 < pairDist x 0 1 := hr_eq ▸ ljEquilibriumDist_pos hσ_pos
  have hsub : x 0 - x 1 ≠ 0 := sub_ne_zero.mpr (pairDist_pos_iff.mp hr_pos)
  have hd0 : ljPairDeriv a (σ 0 1) (ljEquilibriumDist (σ 0 1)) = 0 :=
    hr_eq ▸ (ljPairDeriv_eq_zero_iff ha hσ_pos hr_pos).mpr hr_eq
  let proj := fun i : Fin 2 ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ AgentPos d) i
  let L₀ : Config 2 d →L[ℝ] AgentPos d :=
    (ljPairSecondDeriv a (σ 0 1) (ljEquilibriumDist (σ 0 1)) •
      ((innerSL ℝ (unitDir x 0 1)).comp (proj 0 - proj 1))).smulRight (unitDir x 0 1)
  have hproj : HasFDerivAt (fun y : Config 2 d ↦ y 0 - y 1) (proj 0 - proj 1) x :=
    (proj 0 - proj 1).hasFDerivAt
  have hdist : HasFDerivAt (fun y : Config 2 d ↦ pairDist y 0 1)
      ((‖x 0 - x 1‖⁻¹ • innerSL ℝ (x 0 - x 1)).comp (proj 0 - proj 1)) x :=
    (TauCeti.hasFDerivAt_norm_of_ne hsub).comp x hproj
  have hderiv := (hasDerivAt_ljPairDeriv a (σ 0 1) hr_pos.ne').comp_hasFDerivAt x hdist
  have hunit_diff : DifferentiableAt ℝ (fun y : Config 2 d ↦ unitDir y 0 1) x :=
    (hdist.differentiableAt.inv hr_pos.ne').smul hproj.differentiableAt
  have h0 : HasFDerivAt (fun y : Config 2 d ↦ potentialGrad a σ y 0) L₀ x := by
    refine ((hderiv.smul hunit_diff.hasFDerivAt).congr_of_eventuallyEq
      (.of_forall fun y ↦ potentialGrad_two_zero a σ y)).congr_fderiv ?_
    ext h : 1
    simp only [L₀, proj, Function.comp_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.proj_apply,
      innerSL_apply_apply, smul_eq_mul, unitDir_def, real_inner_smul_left, hr_eq, hd0, zero_smul,
      zero_add]
  have h1 : HasFDerivAt (fun y : Config 2 d ↦ potentialGrad a σ y 1) (-L₀) x := by
    refine h0.neg.congr_of_eventuallyEq (.of_forall fun y ↦ ?_)
    dsimp only [Pi.neg_apply]
    rw [potentialGrad_two_one, ← hσ_symm, pairDist_comm y 1 0, unitDir_swap y 0 1, smul_neg,
      ← potentialGrad_two_zero]
  refine hasFDerivAt_pi.mpr fun i ↦ ?_
  fin_cases i
  · exact h0
  · exact h1

/-- Inter-agent separation mode $(\mathbf{r}_{01}, -\mathbf{r}_{01}) \in (\mathbb{R}^d)^2$ for a
two-agent configuration $\mathbf{x}$. -/
def twoAgentSeparationMode (x : Config 2 d) : Config 2 d := ![unitDir x 0 1, -unitDir x 0 1]

/-- Definitional equality for `twoAgentSeparationMode`. -/
lemma twoAgentSeparationMode_def (x : Config 2 d) :
    twoAgentSeparationMode x = ![unitDir x 0 1, -unitDir x 0 1] := rfl

/-- Agent $0$ component of `twoAgentSeparationMode`. -/
@[simp, grind =]
lemma twoAgentSeparationMode_zero (x : Config 2 d) : twoAgentSeparationMode x 0 = unitDir x 0 1 :=
  rfl

/-- Agent $1$ component of `twoAgentSeparationMode`. -/
@[simp, grind =]
lemma twoAgentSeparationMode_one (x : Config 2 d) : twoAgentSeparationMode x 1 = -unitDir x 0 1 :=
  rfl

/-- The inter-agent separation mode is nonzero whenever $\mathbf{x}_0 \ne \mathbf{x}_1$. -/
theorem twoAgentSeparationMode_ne_zero {x : Config 2 d} (h01 : x 0 ≠ x 1) :
    twoAgentSeparationMode x ≠ 0 := by
  intro h
  have h0 : unitDir x 0 1 = 0 := by simpa [twoAgentSeparationMode_zero] using congr_fun h 0
  have hnorm := norm_unitDir h01
  rw [h0, norm_zero] at hnorm
  norm_num at hnorm

/-- The inter-agent separation mode $(\mathbf{r}_{01}, -\mathbf{r}_{01})$ is an eigenvector of the
two-agent equilibrium Hessian $H = \nabla^2_{\mathbf{x}} U(\mathbf{x}^\star)$ with eigenvalue
`twoAgentHessianEigenvalue a s` $= 2\phi''(s, r^*)$. -/
theorem twoAgentEquilibriumHessian_apply_separationMode (a s : ℝ) {x : Config 2 d}
    (h01 : x 0 ≠ x 1) :
    twoAgentEquilibriumHessian a s x (twoAgentSeparationMode x) =
      twoAgentHessianEigenvalue a s • twoAgentSeparationMode x := by
  have hinner : ⟪unitDir x 0 1, twoAgentSeparationMode x 0 - twoAgentSeparationMode x 1⟫_ℝ = 2 := by
    rw [twoAgentSeparationMode_zero, twoAgentSeparationMode_one, sub_neg_eq_add, inner_add_right,
      real_inner_self_eq_norm_sq, norm_unitDir h01]
    norm_num
  ext i : 1
  fin_cases i
  · change twoAgentEquilibriumHessian a s x (twoAgentSeparationMode x) 0 =
      twoAgentHessianEigenvalue a s • twoAgentSeparationMode x 0
    rw [twoAgentEquilibriumHessian_apply_zero, hinner, twoAgentSeparationMode_zero,
      twoAgentHessianEigenvalue_def, mul_comm]
  · change twoAgentEquilibriumHessian a s x (twoAgentSeparationMode x) 1 =
      twoAgentHessianEigenvalue a s • twoAgentSeparationMode x 1
    rw [twoAgentEquilibriumHessian_apply_one, hinner, twoAgentSeparationMode_one,
      twoAgentHessianEigenvalue_def, smul_neg, mul_comm]

/-- Uniform spatial translations $(u, u)$ lie in the kernel of the two-agent equilibrium Hessian. -/
theorem twoAgentEquilibriumHessian_apply_translation (a s : ℝ) (x : Config 2 d) (u : AgentPos d) :
    twoAgentEquilibriumHessian a s x (fun _ ↦ u) = 0 := by
  ext i : 1
  fin_cases i
  · exact (twoAgentEquilibriumHessian_apply_zero a s x (fun _ ↦ u)).trans (by simp)
  · exact (twoAgentEquilibriumHessian_apply_one a s x (fun _ ↦ u)).trans (by simp)

/-- Perturbations whose relative displacement $\mathbf{h}_0 - \mathbf{h}_1$ is orthogonal to the
inter-agent axis $\mathbf{r}_{01}$ lie in the kernel of the two-agent equilibrium Hessian. -/
theorem twoAgentEquilibriumHessian_apply_orthogonal (a s : ℝ) (x h : Config 2 d)
    (horth : ⟪unitDir x 0 1, h 0 - h 1⟫_ℝ = 0) :
    twoAgentEquilibriumHessian a s x h = 0 := by
  ext i : 1
  fin_cases i
  · exact (twoAgentEquilibriumHessian_apply_zero a s x h).trans (by simp [horth])
  · exact (twoAgentEquilibriumHessian_apply_one a s x h).trans (by simp [horth])

/-- Exact quadratic form of the two-agent equilibrium Hessian:
$\langle H\mathbf{h}, \mathbf{h} \rangle = \phi''(s, r^*)\,\langle \mathbf{r}_{01},
\mathbf{h}_0 - \mathbf{h}_1 \rangle^2$. -/
theorem twoAgentEquilibriumHessian_quadraticForm (a s : ℝ) (x h : Config 2 d) :
    ∑ i : Fin 2, ⟪twoAgentEquilibriumHessian a s x h i, h i⟫_ℝ =
      ljPairSecondDeriv a s (ljEquilibriumDist s) * ⟪unitDir x 0 1, h 0 - h 1⟫_ℝ ^ 2 := by
  rw [Fin.sum_univ_two, twoAgentEquilibriumHessian_apply_zero,
    twoAgentEquilibriumHessian_apply_one, inner_neg_left, real_inner_smul_left,
    real_inner_smul_left, inner_sub_right]
  ring

/-- Every nonzero real eigenvalue of `twoAgentEquilibriumHessian a s x` (when
$\mathbf{x}_0 \ne \mathbf{x}_1$) equals `twoAgentHessianEigenvalue a s` $= 2\phi''(s, r^*)$,
confirming that `twoAgentHessianEigenvalue a s` is the unique nonzero (hence minimum
positive) eigenvalue of the two-agent Hessian $H = \nabla^2_{\mathbf{x}} U(\mathbf{x}^\star)$. -/
theorem twoAgentEquilibriumHessian_eigenvalue_eq_of_ne_zero (a s : ℝ)
    {x : Config 2 d} (h01 : x 0 ≠ x 1) {μ : ℝ} (hμ : μ ≠ 0)
    {h : Config 2 d} (hh_ne : h ≠ 0)
    (hh : twoAgentEquilibriumHessian a s x h = μ • h) :
    μ = twoAgentHessianEigenvalue a s := by
  let r : AgentPos d := unitDir x 0 1
  let k : ℝ := ljPairSecondDeriv a s (ljEquilibriumDist s)
  have hh0 : μ • h 0 = (k * ⟪r, h 0 - h 1⟫_ℝ) • r := by
    rw [← Pi.smul_apply, ← hh, twoAgentEquilibriumHessian_apply_zero]
  have hh1 : μ • h 1 = -((k * ⟪r, h 0 - h 1⟫_ℝ) • r) := by
    rw [← Pi.smul_apply, ← hh, twoAgentEquilibriumHessian_apply_one]
  by_cases hinner : ⟪r, h 0 - h 1⟫_ℝ = 0
  · rw [hinner, mul_zero, zero_smul] at hh0 hh1
    have h0 : h 0 = 0 := (smul_eq_zero.mp hh0).resolve_left hμ
    have h1 : h 1 = 0 := (smul_eq_zero.mp (hh1.trans neg_zero)).resolve_left hμ
    refine absurd ?_ hh_ne
    ext i : 1
    fin_cases i
    · exact h0
    · exact h1
  · have hsub : μ • (h 0 - h 1) = (2 * (k * ⟪r, h 0 - h 1⟫_ℝ)) • r := by
      rw [smul_sub, hh0, hh1, sub_neg_eq_add, two_mul, add_smul]
    have hdot : ⟪r, μ • (h 0 - h 1)⟫_ℝ = ⟪r, (2 * (k * ⟪r, h 0 - h 1⟫_ℝ)) • r⟫_ℝ :=
      congrArg (fun v ↦ ⟪r, v⟫_ℝ) hsub
    rw [real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_unitDir h01, one_pow, mul_one, ← mul_assoc, ← twoAgentHessianEigenvalue_def] at hdot
    exact mul_right_cancel₀ hinner hdot

end TwoAgentEquilibrium

/-! ### 3. Planar Two-Dimensional Vectors and Three-Agent ($N = 3$) Equilibrium Formations -/

section ThreeAgentFormations

/-- Planar position vector $(u, v) \in \mathbb{R}^2$ in `AgentPos 2 = EuclideanSpace ℝ (Fin 2)`. -/
def planarVec (u v : ℝ) : AgentPos 2 := WithLp.toLp 2 ![u, v]

/-- Definitional equality for `planarVec`. -/
lemma planarVec_def (u v : ℝ) : planarVec u v = WithLp.toLp 2 ![u, v] := rfl

/-- First coordinate of `planarVec u v`. -/
@[simp, grind =]
lemma planarVec_apply_zero (u v : ℝ) : planarVec u v 0 = u := rfl

/-- Second coordinate of `planarVec u v`. -/
@[simp, grind =]
lemma planarVec_apply_one (u v : ℝ) : planarVec u v 1 = v := rfl

/-- Zero vector as `planarVec 0 0`. -/
@[simp, grind =]
lemma planarVec_zero : planarVec 0 0 = 0 := by ext i; fin_cases i <;> rfl

/-- Equality of `planarVec` vectors by coordinates. -/
@[simp, grind =]
lemma planarVec_eq_iff {u₁ v₁ u₂ v₂ : ℝ} :
    planarVec u₁ v₁ = planarVec u₂ v₂ ↔ u₁ = u₂ ∧ v₁ = v₂ :=
  ⟨fun h ↦ ⟨congr_fun (congr_arg WithLp.ofLp h) 0, congr_fun (congr_arg WithLp.ofLp h) 1⟩,
    fun ⟨hu, hv⟩ ↦ by rw [hu, hv]⟩

/-- Characterization of `planarVec u v = 0`. -/
@[simp, grind =]
lemma planarVec_eq_zero_iff {u v : ℝ} : planarVec u v = 0 ↔ u = 0 ∧ v = 0 := by
  rw [← planarVec_zero, planarVec_eq_iff]

/-- Componentwise addition of `planarVec`. -/
@[simp, grind =]
lemma planarVec_add (u₁ v₁ u₂ v₂ : ℝ) :
    planarVec u₁ v₁ + planarVec u₂ v₂ = planarVec (u₁ + u₂) (v₁ + v₂) := by
  ext i; fin_cases i <;> rfl

/-- Componentwise subtraction of `planarVec`. -/
@[simp, grind =]
lemma planarVec_sub (u₁ v₁ u₂ v₂ : ℝ) :
    planarVec u₁ v₁ - planarVec u₂ v₂ = planarVec (u₁ - u₂) (v₁ - v₂) := by
  ext i; fin_cases i <;> rfl

/-- Componentwise negation of `planarVec`. -/
@[simp, grind =]
lemma planarVec_neg (u v : ℝ) : -planarVec u v = planarVec (-u) (-v) := by
  ext i; fin_cases i <;> rfl

/-- Scalar multiplication of `planarVec`. -/
@[simp, grind =]
lemma planarVec_smul (c u v : ℝ) : c • planarVec u v = planarVec (c * u) (c * v) := by
  ext i; fin_cases i <;> rfl

/-- Squared Euclidean norm of `planarVec u v`: $\|(u, v)\|^2 = u^2 + v^2$. -/
theorem norm_planarVec_sq (u v : ℝ) : ‖planarVec u v‖ ^ 2 = u ^ 2 + v ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp

/-- Euclidean norm of `planarVec u v`: $\|(u, v)\| = \sqrt{u^2 + v^2}$. -/
theorem norm_planarVec (u v : ℝ) : ‖planarVec u v‖ = Real.sqrt (u ^ 2 + v ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (planarVec u v)), norm_planarVec_sq]

/-- Explicit enumeration `upperPairs 3 = {(0, 1), (0, 2), (1, 2)}`. -/
lemma upperPairs_three : upperPairs 3 = {(0, 1), (0, 2), (1, 2)} := by decide

/-- For $N = 3$ agents, the total Lennard-Jones potential is the sum over the three pairs
$(0, 1)$, $(0, 2)$, and $(1, 2)$. -/
theorem totalPotential_three_eq (a : ℝ) (σ : Fin 3 → Fin 3 → ℝ) (x : Config 3 2) :
    totalPotential a σ x =
      ljPairPotential a (σ 0 1) (pairDist x 0 1) +
        ljPairPotential a (σ 0 2) (pairDist x 0 2) +
        ljPairPotential a (σ 1 2) (pairDist x 1 2) := by
  rw [totalPotential_def, upperPairs_three]
  have h01 : ((0 : Fin 3), (1 : Fin 3)) ∉ ({(0, 2), (1, 2)} : Finset (Fin 3 × Fin 3)) := by decide
  have h02 : ((0 : Fin 3), (2 : Fin 3)) ∉ ({(1, 2)} : Finset (Fin 3 × Fin 3)) := by decide
  rw [Finset.sum_insert h01, Finset.sum_insert h02, Finset.sum_singleton, add_assoc]

private lemma finThree_erase_zero : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
private lemma finThree_erase_one : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
private lemma finThree_erase_two : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide

/-- Partial gradient of the $N = 3$ total potential with respect to agent $0$. -/
theorem potentialGrad_three_zero (a : ℝ) (σ : Fin 3 → Fin 3 → ℝ) (x : Config 3 2) :
    potentialGrad a σ x 0 =
      ljPairDeriv a (σ 0 1) (pairDist x 0 1) • unitDir x 0 1 +
        ljPairDeriv a (σ 0 2) (pairDist x 0 2) • unitDir x 0 2 := by
  rw [potentialGrad_apply, finThree_erase_zero, Finset.sum_pair (by decide)]

/-- Partial gradient of the $N = 3$ total potential with respect to agent $1$. -/
theorem potentialGrad_three_one (a : ℝ) (σ : Fin 3 → Fin 3 → ℝ) (x : Config 3 2) :
    potentialGrad a σ x 1 =
      ljPairDeriv a (σ 1 0) (pairDist x 1 0) • unitDir x 1 0 +
        ljPairDeriv a (σ 1 2) (pairDist x 1 2) • unitDir x 1 2 := by
  rw [potentialGrad_apply, finThree_erase_one, Finset.sum_pair (by decide)]

/-- Partial gradient of the $N = 3$ total potential with respect to agent $2$. -/
theorem potentialGrad_three_two (a : ℝ) (σ : Fin 3 → Fin 3 → ℝ) (x : Config 3 2) :
    potentialGrad a σ x 2 =
      ljPairDeriv a (σ 2 0) (pairDist x 2 0) • unitDir x 2 0 +
        ljPairDeriv a (σ 2 1) (pairDist x 2 1) • unitDir x 2 1 := by
  rw [potentialGrad_apply, finThree_erase_two, Finset.sum_pair (by decide)]

/-! #### 3A. Three-Agent Equilateral Triangle Formation -/

/-- Three-agent equilateral triangle configuration of side length $L$ in $\mathbb{R}^2$:
$x_0 = (0, 0)$, $x_1 = (L, 0)$, $x_2 = (L / 2, (\sqrt{3} / 2) L)$. -/
def equilateralTriangleConfig (L : ℝ) : Config 3 2 :=
  ![planarVec 0 0, planarVec L 0, planarVec (L / 2) (Real.sqrt 3 / 2 * L)]

/-- Agent $0$ position in `equilateralTriangleConfig L`. -/
@[simp, grind =]
lemma equilateralTriangleConfig_zero (L : ℝ) :
    equilateralTriangleConfig L 0 = planarVec 0 0 := rfl

/-- Agent $1$ position in `equilateralTriangleConfig L`. -/
@[simp, grind =]
lemma equilateralTriangleConfig_one (L : ℝ) :
    equilateralTriangleConfig L 1 = planarVec L 0 := rfl

/-- Agent $2$ position in `equilateralTriangleConfig L`. -/
@[simp, grind =]
lemma equilateralTriangleConfig_two (L : ℝ) :
    equilateralTriangleConfig L 2 = planarVec (L / 2) (Real.sqrt 3 / 2 * L) := rfl

/-- In `equilateralTriangleConfig L` with $L \ge 0$, every distinct pair of agents is separated by
Euclidean distance $r_{ij} = L$. -/
theorem pairDist_equilateralTriangleConfig {L : ℝ} (hL : 0 ≤ L) {i j : Fin 3} (hij : i ≠ j) :
    pairDist (equilateralTriangleConfig L) i j = L := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hL_sqrt : Real.sqrt (L ^ 2) = L := Real.sqrt_sq hL
  have h01 : pairDist (equilateralTriangleConfig L) 0 1 = L := by
    rw [pairDist_def, equilateralTriangleConfig_zero, equilateralTriangleConfig_one,
      planarVec_sub, norm_planarVec, show (0 - L) ^ 2 + (0 - 0) ^ 2 = L ^ 2 by ring, hL_sqrt]
  have h02 : pairDist (equilateralTriangleConfig L) 0 2 = L := by
    rw [pairDist_def, equilateralTriangleConfig_zero, equilateralTriangleConfig_two,
      planarVec_sub, norm_planarVec]
    rw [show (0 - L / 2) ^ 2 + (0 - Real.sqrt 3 / 2 * L) ^ 2 = L ^ 2 by nlinarith [hsq3], hL_sqrt]
  have h12 : pairDist (equilateralTriangleConfig L) 1 2 = L := by
    rw [pairDist_def, equilateralTriangleConfig_one, equilateralTriangleConfig_two,
      planarVec_sub, norm_planarVec]
    rw [show (L - L / 2) ^ 2 + (0 - Real.sqrt 3 / 2 * L) ^ 2 = L ^ 2 by nlinarith [hsq3], hL_sqrt]
  fin_cases i <;> fin_cases j <;>
    first | contradiction | exact h01 | exact h02 | exact h12 |
      (rw [pairDist_comm]; first | exact h01 | exact h02 | exact h12)

/-- For $L > 0$, `equilateralTriangleConfig L` is collision-free. -/
theorem isCollisionFreeConfig_equilateralTriangleConfig {L : ℝ} (hL : 0 < L) :
    IsCollisionFreeConfig (equilateralTriangleConfig L) := fun _ _ hij ↦ by
  rw [← pairDist_pos_iff, pairDist_equilateralTriangleConfig hL.le hij]; exact hL

/-- Total potential of `equilateralTriangleConfig L` ($L \ge 0$) under uniform contact distance
$\sigma_{ij} = \sigma$: $U = 3 \phi(\sigma, L)$. -/
theorem totalPotential_equilateralTriangleConfig (a σ : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    totalPotential a (fun _ _ ↦ σ) (equilateralTriangleConfig L) =
      3 * ljPairPotential a σ L := by
  rw [totalPotential_three_eq,
    pairDist_equilateralTriangleConfig hL (by decide : (0 : Fin 3) ≠ 1),
    pairDist_equilateralTriangleConfig hL (by decide : (0 : Fin 3) ≠ 2),
    pairDist_equilateralTriangleConfig hL (by decide : (1 : Fin 3) ≠ 2)]
  ring

/-- Unit direction vector $\mathbf{r}_{01}$ in `equilateralTriangleConfig L` for $L > 0$. -/
lemma unitDir_equilateralTriangleConfig_01 {L : ℝ} (hL : 0 < L) :
    unitDir (equilateralTriangleConfig L) 0 1 = planarVec (-1) 0 := by
  rw [unitDir_def, ← pairDist_def,
    pairDist_equilateralTriangleConfig hL.le (by decide : (0 : Fin 3) ≠ 1),
    equilateralTriangleConfig_zero, equilateralTriangleConfig_one, planarVec_sub, planarVec_smul]
  congr 1 <;> · field_simp [hL.ne']; ring

/-- Unit direction vector $\mathbf{r}_{02}$ in `equilateralTriangleConfig L` for $L > 0$. -/
lemma unitDir_equilateralTriangleConfig_02 {L : ℝ} (hL : 0 < L) :
    unitDir (equilateralTriangleConfig L) 0 2 = planarVec (-1 / 2) (-Real.sqrt 3 / 2) := by
  rw [unitDir_def, ← pairDist_def,
    pairDist_equilateralTriangleConfig hL.le (by decide : (0 : Fin 3) ≠ 2),
    equilateralTriangleConfig_zero, equilateralTriangleConfig_two, planarVec_sub, planarVec_smul]
  congr 1 <;> · field_simp [hL.ne']; ring

/-- Partial gradient at agent $0$ for `equilateralTriangleConfig L` ($L > 0$):
$\nabla_{\mathbf{x}_0} U = \phi'(\sigma, L)\,(-3/2, -\sqrt{3}/2)$. -/
theorem potentialGrad_equilateralTriangleConfig_zero (a σ : ℝ) {L : ℝ} (hL : 0 < L) :
    potentialGrad a (fun _ _ ↦ σ) (equilateralTriangleConfig L) 0 =
      ljPairDeriv a σ L • planarVec (-3 / 2) (-Real.sqrt 3 / 2) := by
  rw [potentialGrad_three_zero,
    pairDist_equilateralTriangleConfig hL.le (by decide : (0 : Fin 3) ≠ 1),
    pairDist_equilateralTriangleConfig hL.le (by decide : (0 : Fin 3) ≠ 2),
    unitDir_equilateralTriangleConfig_01 hL, unitDir_equilateralTriangleConfig_02 hL,
    ← smul_add, planarVec_add]
  congr 2 <;> ring

/-- Equilateral triangle equilibrium characterization: for $a > 0$, $\sigma > 0$, and side length
$L > 0$, the equilateral triangle configuration $(\mathbf{x}_{\triangle}(L), 0)$ is an equilibrium
state if and only if $L$ equals the zero-force distance $2^{1/6}\sigma$. -/
theorem mem_equilibriumSet_equilateralTriangleConfig_iff {a σ L : ℝ}
    (ha : 0 < a) (hσ : 0 < σ) (hL : 0 < L) :
    (equilateralTriangleConfig L, (0 : Config 3 2)) ∈ equilibriumSet a (fun _ _ ↦ σ) ↔
      L = ljEquilibriumDist σ := by
  rw [mem_equilibriumSet_iff]
  constructor
  · rintro ⟨_, _, hgrad⟩
    have hg0 : potentialGrad a (fun _ _ ↦ σ) (equilateralTriangleConfig L) 0 = 0 :=
      congr_fun hgrad 0
    rw [potentialGrad_equilateralTriangleConfig_zero a σ hL, planarVec_smul,
      planarVec_eq_zero_iff] at hg0
    exact (ljPairDeriv_eq_zero_iff ha hσ hL).mp (by linarith [hg0.1])
  · intro hL_eq
    refine ⟨isCollisionFreeConfig_equilateralTriangleConfig hL, rfl, ?_⟩
    have hd0 := (ljPairDeriv_eq_zero_iff ha hσ hL).mpr hL_eq
    ext i : 1
    rw [Pi.zero_apply, potentialGrad_apply]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [pairDist_equilateralTriangleConfig hL.le (Finset.mem_erase.mp hj).1.symm, hd0, zero_smul]

/-- The equilateral triangle of side $L = 2^{1/6}\sigma$ is an equilibrium configuration of the
three-agent Lennard-Jones system. -/
theorem equilateralTriangleConfig_mem_equilibriumSet (a : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (equilateralTriangleConfig (ljEquilibriumDist σ), (0 : Config 3 2)) ∈
      equilibriumSet a (fun _ _ ↦ σ) := by
  have hL : 0 < ljEquilibriumDist σ := ljEquilibriumDist_pos hσ
  refine ⟨isCollisionFreeConfig_equilateralTriangleConfig hL, rfl, ?_⟩
  have hd0 : ljPairDeriv a σ (ljEquilibriumDist σ) = 0 := by
    rw [ljPairDeriv_def, show (ljEquilibriumDist σ) ^ 13 =
      (ljEquilibriumDist σ) ^ 12 * ljEquilibriumDist σ by ring,
      show (ljEquilibriumDist σ) ^ 7 = (ljEquilibriumDist σ) ^ 6 * ljEquilibriumDist σ by ring,
      ljEquilibriumDist_pow_twelve, ljEquilibriumDist_pow_six]
    field_simp [hσ.ne', hL.ne']; ring
  ext i : 1
  rw [Pi.zero_apply, potentialGrad_apply]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [pairDist_equilateralTriangleConfig hL.le (Finset.mem_erase.mp hj).1.symm, hd0, zero_smul]

/-- At the equilateral triangle equilibrium $L = 2^{1/6}\sigma$, the total potential energy
achieves the global three-agent minimum $-3a$. -/
theorem totalPotential_equilateralTriangleConfig_equilibrium (a : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    totalPotential a (fun _ _ ↦ σ) (equilateralTriangleConfig (ljEquilibriumDist σ)) = -3 * a := by
  rw [totalPotential_equilateralTriangleConfig a σ (ljEquilibriumDist_pos hσ).le,
    ljPairPotential_equilibrium a hσ]
  ring

/-- Global potential lower bound for three agents: for $a \ge 0$ and any configuration
$\mathbf{x} \in (\mathbb{R}^d)^3$, $U(\mathbf{x}) \ge -3a$, achieved at the equilateral
triangle equilibrium. -/
theorem neg_three_mul_le_totalPotential {d : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (σ : Fin 3 → Fin 3 → ℝ) (x : Config 3 d) :
    -3 * a ≤ totalPotential a σ x := by
  have h := totalPotential_ge_neg_mul_choose ha σ x
  rw [show Nat.choose 3 2 = 3 by decide] at h
  norm_num at h
  linarith

/-! #### 3B. Three-Agent Collinear Formation -/

/-- Three-agent symmetric collinear configuration with adjacent spacing $b$ along the $x$-axis in
$\mathbb{R}^2$: $x_0 = (-b, 0)$, $x_1 = (0, 0)$, $x_2 = (b, 0)$. -/
def collinearThreeConfig (b : ℝ) : Config 3 2 :=
  ![planarVec (-b) 0, planarVec 0 0, planarVec b 0]

/-- Agent $0$ position in `collinearThreeConfig b`. -/
@[simp, grind =]
lemma collinearThreeConfig_zero (b : ℝ) : collinearThreeConfig b 0 = planarVec (-b) 0 := rfl

/-- Agent $1$ position in `collinearThreeConfig b`. -/
@[simp, grind =]
lemma collinearThreeConfig_one (b : ℝ) : collinearThreeConfig b 1 = planarVec 0 0 := rfl

/-- Agent $2$ position in `collinearThreeConfig b`. -/
@[simp, grind =]
lemma collinearThreeConfig_two (b : ℝ) : collinearThreeConfig b 2 = planarVec b 0 := rfl

/-- Distance $r_{01} = b$ in `collinearThreeConfig b` for $b \ge 0$. -/
@[simp, grind =]
theorem pairDist_collinearThreeConfig_01 {b : ℝ} (hb : 0 ≤ b) :
    pairDist (collinearThreeConfig b) 0 1 = b := by
  rw [pairDist_def, collinearThreeConfig_zero, collinearThreeConfig_one, planarVec_sub,
    norm_planarVec, show (-b - 0) ^ 2 + (0 - 0) ^ 2 = b ^ 2 by ring, Real.sqrt_sq hb]

/-- Distance $r_{10} = b$ in `collinearThreeConfig b` for $b \ge 0$. -/
@[simp, grind =]
theorem pairDist_collinearThreeConfig_10 {b : ℝ} (hb : 0 ≤ b) :
    pairDist (collinearThreeConfig b) 1 0 = b := by
  rw [pairDist_comm, pairDist_collinearThreeConfig_01 hb]

/-- Distance $r_{12} = b$ in `collinearThreeConfig b` for $b \ge 0$. -/
@[simp, grind =]
theorem pairDist_collinearThreeConfig_12 {b : ℝ} (hb : 0 ≤ b) :
    pairDist (collinearThreeConfig b) 1 2 = b := by
  rw [pairDist_def, collinearThreeConfig_one, collinearThreeConfig_two, planarVec_sub,
    norm_planarVec, show (0 - b) ^ 2 + (0 - 0) ^ 2 = b ^ 2 by ring, Real.sqrt_sq hb]

/-- Distance $r_{21} = b$ in `collinearThreeConfig b` for $b \ge 0$. -/
@[simp, grind =]
theorem pairDist_collinearThreeConfig_21 {b : ℝ} (hb : 0 ≤ b) :
    pairDist (collinearThreeConfig b) 2 1 = b := by
  rw [pairDist_comm, pairDist_collinearThreeConfig_12 hb]

/-- Outer distance $r_{02} = 2b$ in `collinearThreeConfig b` for $b \ge 0$. -/
@[simp, grind =]
theorem pairDist_collinearThreeConfig_02 {b : ℝ} (hb : 0 ≤ b) :
    pairDist (collinearThreeConfig b) 0 2 = 2 * b := by
  rw [pairDist_def, collinearThreeConfig_zero, collinearThreeConfig_two, planarVec_sub,
    norm_planarVec, show (-b - b) ^ 2 + (0 - 0) ^ 2 = (2 * b) ^ 2 by ring,
    Real.sqrt_sq (by linarith)]

/-- Outer distance $r_{20} = 2b$ in `collinearThreeConfig b` for $b \ge 0$. -/
@[simp, grind =]
theorem pairDist_collinearThreeConfig_20 {b : ℝ} (hb : 0 ≤ b) :
    pairDist (collinearThreeConfig b) 2 0 = 2 * b := by
  rw [pairDist_comm, pairDist_collinearThreeConfig_02 hb]

/-- For $b > 0$, `collinearThreeConfig b` is collision-free. -/
theorem isCollisionFreeConfig_collinearThreeConfig {b : ℝ} (hb : 0 < b) :
    IsCollisionFreeConfig (collinearThreeConfig b) := fun i j hij ↦ by
  rw [← pairDist_pos_iff]
  have h01 : 0 < pairDist (collinearThreeConfig b) 0 1 := by simp [hb.le, hb]
  have h02 : 0 < pairDist (collinearThreeConfig b) 0 2 := by simp [hb.le, hb]
  have h12 : 0 < pairDist (collinearThreeConfig b) 1 2 := by simp [hb.le, hb]
  fin_cases i <;> fin_cases j <;>
    first | contradiction | exact h01 | exact h02 | exact h12 |
      (rw [pairDist_comm]; first | exact h01 | exact h02 | exact h12)

/-- Unit direction vector $\mathbf{r}_{01}$ in `collinearThreeConfig b` for $b > 0$. -/
lemma unitDir_collinearThreeConfig_01 {b : ℝ} (hb : 0 < b) :
    unitDir (collinearThreeConfig b) 0 1 = planarVec (-1) 0 := by
  rw [unitDir_def, ← pairDist_def, pairDist_collinearThreeConfig_01 hb.le,
    collinearThreeConfig_zero, collinearThreeConfig_one, planarVec_sub, planarVec_smul]
  congr 1 <;> · field_simp [hb.ne']; ring

/-- Unit direction vector $\mathbf{r}_{02}$ in `collinearThreeConfig b` for $b > 0$. -/
lemma unitDir_collinearThreeConfig_02 {b : ℝ} (hb : 0 < b) :
    unitDir (collinearThreeConfig b) 0 2 = planarVec (-1) 0 := by
  have h2b : 2 * b ≠ 0 := by linarith
  rw [unitDir_def, ← pairDist_def, pairDist_collinearThreeConfig_02 hb.le,
    collinearThreeConfig_zero, collinearThreeConfig_two, planarVec_sub, planarVec_smul]
  congr 1 <;> · field_simp [hb.ne', h2b]; ring

/-- Unit direction vector $\mathbf{r}_{10}$ in `collinearThreeConfig b` for $b > 0$. -/
lemma unitDir_collinearThreeConfig_10 {b : ℝ} (hb : 0 < b) :
    unitDir (collinearThreeConfig b) 1 0 = planarVec 1 0 := by
  rw [unitDir_swap, unitDir_collinearThreeConfig_01 hb, planarVec_neg, neg_neg, neg_zero]

/-- Unit direction vector $\mathbf{r}_{12}$ in `collinearThreeConfig b` for $b > 0$. -/
lemma unitDir_collinearThreeConfig_12 {b : ℝ} (hb : 0 < b) :
    unitDir (collinearThreeConfig b) 1 2 = planarVec (-1) 0 := by
  rw [unitDir_def, ← pairDist_def, pairDist_collinearThreeConfig_12 hb.le,
    collinearThreeConfig_one, collinearThreeConfig_two, planarVec_sub, planarVec_smul]
  congr 1 <;> · field_simp [hb.ne']; ring

/-- Unit direction vector $\mathbf{r}_{20}$ in `collinearThreeConfig b` for $b > 0$. -/
lemma unitDir_collinearThreeConfig_20 {b : ℝ} (hb : 0 < b) :
    unitDir (collinearThreeConfig b) 2 0 = planarVec 1 0 := by
  rw [unitDir_swap, unitDir_collinearThreeConfig_02 hb, planarVec_neg, neg_neg, neg_zero]

/-- Unit direction vector $\mathbf{r}_{21}$ in `collinearThreeConfig b` for $b > 0$. -/
lemma unitDir_collinearThreeConfig_21 {b : ℝ} (hb : 0 < b) :
    unitDir (collinearThreeConfig b) 2 1 = planarVec 1 0 := by
  rw [unitDir_swap, unitDir_collinearThreeConfig_12 hb, planarVec_neg, neg_neg, neg_zero]

/-- In `collinearThreeConfig b` ($b > 0$) with uniform contact distance $\sigma$, the net potential
gradient on the middle agent ($i = 1$) vanishes identically by reflection symmetry. -/
theorem potentialGrad_collinearThreeConfig_one (a σ : ℝ) {b : ℝ} (hb : 0 < b) :
    potentialGrad a (fun _ _ ↦ σ) (collinearThreeConfig b) 1 = 0 := by
  rw [potentialGrad_three_one, pairDist_collinearThreeConfig_10 hb.le,
    pairDist_collinearThreeConfig_12 hb.le, unitDir_collinearThreeConfig_10 hb,
    unitDir_collinearThreeConfig_12 hb, planarVec_smul, planarVec_smul, planarVec_add,
    planarVec_eq_zero_iff]
  constructor <;> ring

/-- Partial gradient on the left outer agent ($i = 0$) in `collinearThreeConfig b` ($b > 0$):
$\nabla_{\mathbf{x}_0} U = (-(\phi'(\sigma, b) + \phi'(\sigma, 2b)),\, 0)$. -/
theorem potentialGrad_collinearThreeConfig_zero (a σ : ℝ) {b : ℝ} (hb : 0 < b) :
    potentialGrad a (fun _ _ ↦ σ) (collinearThreeConfig b) 0 =
      planarVec (-(ljPairDeriv a σ b + ljPairDeriv a σ (2 * b))) 0 := by
  rw [potentialGrad_three_zero, pairDist_collinearThreeConfig_01 hb.le,
    pairDist_collinearThreeConfig_02 hb.le, unitDir_collinearThreeConfig_01 hb,
    unitDir_collinearThreeConfig_02 hb, planarVec_smul, planarVec_smul, planarVec_add]
  congr 1 <;> ring

/-- Partial gradient on the right outer agent ($i = 2$) in `collinearThreeConfig b` ($b > 0$):
$\nabla_{\mathbf{x}_2} U = (\phi'(\sigma, b) + \phi'(\sigma, 2b),\, 0)$. -/
theorem potentialGrad_collinearThreeConfig_two (a σ : ℝ) {b : ℝ} (hb : 0 < b) :
    potentialGrad a (fun _ _ ↦ σ) (collinearThreeConfig b) 2 =
      planarVec (ljPairDeriv a σ b + ljPairDeriv a σ (2 * b)) 0 := by
  rw [potentialGrad_three_two, pairDist_collinearThreeConfig_20 hb.le,
    pairDist_collinearThreeConfig_21 hb.le, unitDir_collinearThreeConfig_20 hb,
    unitDir_collinearThreeConfig_21 hb, planarVec_smul, planarVec_smul, planarVec_add]
  congr 1 <;> ring

/-- Exact analytical equilibrium spacing
$b^\star(\sigma) = (2731 / 1376)^{1/6}\sigma \approx 1.1210\,\sigma$ for the three-agent collinear
formation, where $2(1 + 2^{-13}) / (1 + 2^{-7}) = 8193 / 4128 = 2731 / 1376$. -/
def collinearEquilibriumSpacing (σ : ℝ) : ℝ := (2731 / 1376 : ℝ) ^ ((1 : ℝ) / 6) * σ

/-- Definitional equality for `collinearEquilibriumSpacing`. -/
lemma collinearEquilibriumSpacing_def (σ : ℝ) :
    collinearEquilibriumSpacing σ = (2731 / 1376 : ℝ) ^ ((1 : ℝ) / 6) * σ := rfl

/-- Strict positivity of `collinearEquilibriumSpacing σ` for $\sigma > 0$. -/
lemma collinearEquilibriumSpacing_pos {σ : ℝ} (hσ : 0 < σ) :
    0 < collinearEquilibriumSpacing σ :=
  mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hσ

/-- Sixth power identity $(b^\star(\sigma))^6 = \frac{2731}{1376}\sigma^6$. -/
@[simp, grind =]
lemma collinearEquilibriumSpacing_pow_six (σ : ℝ) :
    (collinearEquilibriumSpacing σ) ^ 6 = 2731 / 1376 * σ ^ 6 := by
  rw [collinearEquilibriumSpacing, mul_pow,
    ← Real.rpow_natCast ((2731 / 1376 : ℝ) ^ ((1 : ℝ) / 6)) 6,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2731 / 1376)]
  norm_num

/-- Tight decimal bracket $1.1210\,\sigma < b^\star(\sigma) < 1.1211\,\sigma$ for the analytical
collinear equilibrium spacing $b^\star(\sigma) = (2731 / 1376)^{1/6}\sigma$ when $\sigma > 0$. -/
theorem collinearEquilibriumSpacing_bounds {σ : ℝ} (hσ : 0 < σ) :
    (1121 / 1000 : ℝ) * σ < collinearEquilibriumSpacing σ ∧
      collinearEquilibriumSpacing σ < (11211 / 10000 : ℝ) * σ := by
  have hσ6 : 0 < σ ^ 6 := pow_pos hσ 6
  have hb_pos : 0 < collinearEquilibriumSpacing σ := collinearEquilibriumSpacing_pos hσ
  constructor
  · rw [← pow_lt_pow_iff_left₀ (by positivity) hb_pos.le (by norm_num : 6 ≠ 0),
      mul_pow, collinearEquilibriumSpacing_pow_six]
    nlinarith
  · rw [← pow_lt_pow_iff_left₀ hb_pos.le (by positivity) (by norm_num : 6 ≠ 0),
      mul_pow, collinearEquilibriumSpacing_pow_six]
    nlinarith

/-- Factored algebraic identity for the collinear outer-agent force balance
$\phi'(\sigma, b) + \phi'(\sigma, 2b)$. -/
theorem ljPairDeriv_add_two_mul_eq (a σ : ℝ) {b : ℝ} (hb : b ≠ 0) :
    ljPairDeriv a σ b + ljPairDeriv a σ (2 * b) =
      24 * a * (129 / 128) * (σ ^ 6 / b ^ 13) * (b ^ 6 - 2731 / 1376 * σ ^ 6) := by
  have h2b : 2 * b ≠ 0 := mul_ne_zero two_ne_zero hb
  simp only [ljPairDeriv_def]
  field_simp [pow_ne_zero 13 hb, pow_ne_zero 7 hb, pow_ne_zero 13 h2b, pow_ne_zero 7 h2b]
  ring

/-- For $a > 0$, $\sigma > 0$, and $b > 0$, the outer-agent radial derivatives
$\phi'(\sigma, b) + \phi'(\sigma, 2b)$ sum to zero if and only if
$b = b^\star(\sigma) = (2731 / 1376)^{1/6}\sigma$. -/
theorem ljPairDeriv_add_two_mul_eq_zero_iff {a σ b : ℝ} (ha : 0 < a) (hσ : 0 < σ) (hb : 0 < b) :
    ljPairDeriv a σ b + ljPairDeriv a σ (2 * b) = 0 ↔ b = collinearEquilibriumSpacing σ := by
  rw [ljPairDeriv_add_two_mul_eq a σ hb.ne']
  have hcoef : 24 * a * (129 / 128) * (σ ^ 6 / b ^ 13) ≠ 0 := by positivity
  rw [mul_eq_zero, or_iff_right hcoef, sub_eq_zero, ← collinearEquilibriumSpacing_pow_six,
    pow_left_inj₀ hb.le (collinearEquilibriumSpacing_pos hσ).le (by norm_num)]

/-- Collinear three-agent equilibrium characterization: for $a > 0$, $\sigma > 0$, and spacing
$b > 0$, the collinear configuration $(\mathbf{x}_{\mathrm{col}}(b), 0)$ belongs to the equilibrium
set $\Omega_e$ if and only if $b = (2731 / 1376)^{1/6}\sigma$. -/
theorem mem_equilibriumSet_collinearThreeConfig_iff {a σ b : ℝ}
    (ha : 0 < a) (hσ : 0 < σ) (hb : 0 < b) :
    (collinearThreeConfig b, (0 : Config 3 2)) ∈ equilibriumSet a (fun _ _ ↦ σ) ↔
      b = collinearEquilibriumSpacing σ := by
  rw [mem_equilibriumSet_iff]
  constructor
  · rintro ⟨_, _, hgrad⟩
    have hg2 : potentialGrad a (fun _ _ ↦ σ) (collinearThreeConfig b) 2 = 0 := congr_fun hgrad 2
    rw [potentialGrad_collinearThreeConfig_two a σ hb, planarVec_eq_zero_iff] at hg2
    exact (ljPairDeriv_add_two_mul_eq_zero_iff ha hσ hb).mp hg2.1
  · intro hb_eq
    refine ⟨isCollisionFreeConfig_collinearThreeConfig hb, rfl, ?_⟩
    have hd0 := (ljPairDeriv_add_two_mul_eq_zero_iff ha hσ hb).mpr hb_eq
    ext i : 1
    fin_cases i
    · change potentialGrad a (fun _ _ ↦ σ) (collinearThreeConfig b) 0 = 0
      rw [potentialGrad_collinearThreeConfig_zero a σ hb, hd0, neg_zero, planarVec_zero]
    · exact potentialGrad_collinearThreeConfig_one a σ hb
    · change potentialGrad a (fun _ _ ↦ σ) (collinearThreeConfig b) 2 = 0
      rw [potentialGrad_collinearThreeConfig_two a σ hb, hd0, planarVec_zero]

/-- At the analytical collinear equilibrium spacing $b^\star(\sigma) = (2731 / 1376)^{1/6}\sigma$,
$(\mathbf{x}_{\mathrm{col}}(b^\star(\sigma)), 0)$ is a collision-free equilibrium state. -/
theorem collinearThreeConfig_mem_equilibriumSet {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) :
    (collinearThreeConfig (collinearEquilibriumSpacing σ), (0 : Config 3 2)) ∈
      equilibriumSet a (fun _ _ ↦ σ) :=
  (mem_equilibriumSet_collinearThreeConfig_iff ha hσ (collinearEquilibriumSpacing_pos hσ)).mpr rfl

/-- For $a > 0$ and $\sigma > 0$, the printed 4-digit decimal configuration
$\mathbf{x}_{\mathrm{col}}(1.1213\,\sigma)$ in Section II (`ACC2026_arxiv2.tex`, line 359) is not
an equilibrium state in $\Omega_e$, since the exact collinear equilibrium spacing satisfies
$b^\star(\sigma) < 1.1211\,\sigma < 1.1213\,\sigma$ (consistent with Section IV-B, line 616, where
$r_{12} = r_{23} = 0.5605$ and $r_{13} = 1.1210$ at $\sigma = 0.50$). -/
theorem collinearThreeConfig_11213_ne_equilibrium {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) :
    (collinearThreeConfig ((11213 / 10000 : ℝ) * σ), (0 : Config 3 2)) ∉
      equilibriumSet a (fun _ _ ↦ σ) := by
  have hb : (0 : ℝ) < (11213 / 10000 : ℝ) * σ := by positivity
  rw [mem_equilibriumSet_collinearThreeConfig_iff ha hσ hb]
  have hhi := (collinearEquilibriumSpacing_bounds hσ).2
  have hlt : (11211 / 10000 : ℝ) * σ < (11213 / 10000 : ℝ) * σ :=
    mul_lt_mul_of_pos_right (by norm_num) hσ
  linarith

/-- For $a > 0$ and $\sigma > 0$, the outer-agent potential gradient
$\nabla_{\mathbf{x}_2} U(\mathbf{x}_{\mathrm{col}}(1.1213\,\sigma))$ does not vanish. -/
theorem potentialGrad_collinearThreeConfig_11213_ne_zero {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) :
    potentialGrad a (fun _ _ ↦ σ) (collinearThreeConfig ((11213 / 10000 : ℝ) * σ)) 2 ≠ 0 := by
  have hb : (0 : ℝ) < (11213 / 10000 : ℝ) * σ := by positivity
  rw [potentialGrad_collinearThreeConfig_two a σ hb, ne_eq, planarVec_eq_zero_iff, not_and]
  intro hsum _
  rw [ljPairDeriv_add_two_mul_eq_zero_iff ha hσ hb] at hsum
  have hhi := (collinearEquilibriumSpacing_bounds hσ).2
  have hlt : (11211 / 10000 : ℝ) * σ < (11213 / 10000 : ℝ) * σ :=
    mul_lt_mul_of_pos_right (by norm_num) hσ
  linarith

/-- Exact rational closed form for the total potential energy of the three-agent collinear
equilibrium: $U(\mathbf{x}_{\mathrm{col}}(b^\star(\sigma))) = -\frac{5547}{2731} a \approx
-2.0311\,a$. -/
theorem totalPotential_collinearThreeConfig_equilibrium (a : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    totalPotential a (fun _ _ ↦ σ)
      (collinearThreeConfig (collinearEquilibriumSpacing σ)) = -(5547 / 2731 : ℝ) * a := by
  set b := collinearEquilibriumSpacing σ
  have hb_pos : 0 < b := collinearEquilibriumSpacing_pos hσ
  have ht : (σ / b) ^ 6 = 1376 / 2731 := by
    rw [div_pow, collinearEquilibriumSpacing_pow_six]; field_simp [pow_ne_zero 6 hσ.ne']
  have ht2 : (σ / (2 * b)) ^ 6 = 1376 / 2731 / 64 := by
    rw [show σ / (2 * b) = (σ / b) / 2 by ring, div_pow, ht]; norm_num
  have h12 : (σ / b) ^ 12 = ((σ / b) ^ 6) ^ 2 := by ring
  have h12' : (σ / (2 * b)) ^ 12 = ((σ / (2 * b)) ^ 6) ^ 2 := by ring
  rw [totalPotential_three_eq, pairDist_collinearThreeConfig_01 hb_pos.le,
    pairDist_collinearThreeConfig_02 hb_pos.le, pairDist_collinearThreeConfig_12 hb_pos.le,
    ljPairPotential_def, ljPairPotential_def, h12, h12', ht, ht2]
  ring

/-- The collinear nearest-neighbor equilibrium spacing $b^\star(\sigma) = (2731/1376)^{1/6}\sigma$
is strictly smaller than the two-agent zero-force distance $\sigma_{0} = 2^{1/6}\sigma$ (since
$2731 / 1376 < 2$, so the nearest neighbors experience net short-range repulsion balancing the
long-range attraction of the outer pair). -/
theorem collinearEquilibriumSpacing_lt_ljEquilibriumDist {σ : ℝ} (hσ : 0 < σ) :
    collinearEquilibriumSpacing σ < ljEquilibriumDist σ := by
  rw [← pow_lt_pow_iff_left₀ (collinearEquilibriumSpacing_pos hσ).le
    (ljEquilibriumDist_pos hσ).le (by norm_num : 6 ≠ 0),
    collinearEquilibriumSpacing_pow_six, ljEquilibriumDist_pow_six]
  nlinarith [pow_pos hσ 6]

/-- The collinear outer-pair equilibrium distance $2 b^\star(\sigma)$ is strictly greater than the
two-agent zero-force distance $\sigma_0 = 2^{1/6}\sigma$. -/
theorem ljEquilibriumDist_lt_two_mul_collinearEquilibriumSpacing {σ : ℝ} (hσ : 0 < σ) :
    ljEquilibriumDist σ < 2 * collinearEquilibriumSpacing σ := by
  have h2b_pos : 0 < 2 * collinearEquilibriumSpacing σ :=
    mul_pos zero_lt_two (collinearEquilibriumSpacing_pos hσ)
  rw [← pow_lt_pow_iff_left₀ (ljEquilibriumDist_pos hσ).le h2b_pos.le (by norm_num : 6 ≠ 0),
    ljEquilibriumDist_pow_six, mul_pow, collinearEquilibriumSpacing_pow_six]
  nlinarith [pow_pos hσ 6]

/-- In the three-agent collinear equilibrium configuration
$\mathbf{x}_{\mathrm{col}}(b^\star(\sigma))$, the adjacent distances satisfy
$r_{01} = r_{12} = b^\star(\sigma) < 2^{1/6}\sigma$ and the outer distance satisfies
$2^{1/6}\sigma < 2b^\star(\sigma) = r_{02}$, showing that an $N = 3$ equilibrium need not be
equilateral and need not place every pair at the two-agent zero-force distance $2^{1/6}\sigma$. -/
theorem collinearThreeConfig_equilibrium_pairDist_bounds {σ : ℝ} (hσ : 0 < σ) :
    pairDist (collinearThreeConfig (collinearEquilibriumSpacing σ)) 0 1 < ljEquilibriumDist σ ∧
      pairDist (collinearThreeConfig (collinearEquilibriumSpacing σ)) 1 2 < ljEquilibriumDist σ ∧
      ljEquilibriumDist σ <
        pairDist (collinearThreeConfig (collinearEquilibriumSpacing σ)) 0 2 := by
  have hb : 0 ≤ collinearEquilibriumSpacing σ := (collinearEquilibriumSpacing_pos hσ).le
  rw [pairDist_collinearThreeConfig_01 hb, pairDist_collinearThreeConfig_12 hb,
    pairDist_collinearThreeConfig_02 hb]
  exact ⟨collinearEquilibriumSpacing_lt_ljEquilibriumDist hσ,
    collinearEquilibriumSpacing_lt_ljEquilibriumDist hσ,
    ljEquilibriumDist_lt_two_mul_collinearEquilibriumSpacing hσ⟩

/-- In the three-agent collinear equilibrium configuration, no pair of distinct agents sits at the
two-agent equilibrium distance $\sigma_{0,ij} = 2^{1/6}\sigma$. -/
theorem pairDist_collinearThreeConfig_equilibrium_ne_ljEquilibriumDist {σ : ℝ} (hσ : 0 < σ)
    {i j : Fin 3} (hij : i ≠ j) :
    pairDist (collinearThreeConfig (collinearEquilibriumSpacing σ)) i j ≠
      ljEquilibriumDist σ := by
  have hb : 0 ≤ collinearEquilibriumSpacing σ := (collinearEquilibriumSpacing_pos hσ).le
  have hlt1 := (collinearEquilibriumSpacing_lt_ljEquilibriumDist hσ).ne
  have hlt2 := (ljEquilibriumDist_lt_two_mul_collinearEquilibriumSpacing hσ).ne'
  have h01 : pairDist (collinearThreeConfig (collinearEquilibriumSpacing σ)) 0 1 ≠
      ljEquilibriumDist σ := by rw [pairDist_collinearThreeConfig_01 hb]; exact hlt1
  have h02 : pairDist (collinearThreeConfig (collinearEquilibriumSpacing σ)) 0 2 ≠
      ljEquilibriumDist σ := by rw [pairDist_collinearThreeConfig_02 hb]; exact hlt2
  have h12 : pairDist (collinearThreeConfig (collinearEquilibriumSpacing σ)) 1 2 ≠
      ljEquilibriumDist σ := by rw [pairDist_collinearThreeConfig_12 hb]; exact hlt1
  fin_cases i <;> fin_cases j <;>
    first | contradiction | exact h01 | exact h02 | exact h12 |
      (rw [pairDist_comm]; first | exact h01 | exact h02 | exact h12)

/-- The equilateral triangle equilibrium achieves a strictly lower total potential energy ($-3a$)
than the collinear equilibrium. -/
theorem totalPotential_equilateral_lt_collinear {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) :
    totalPotential a (fun _ _ ↦ σ) (equilateralTriangleConfig (ljEquilibriumDist σ)) <
      totalPotential a (fun _ _ ↦ σ)
        (collinearThreeConfig (collinearEquilibriumSpacing σ)) := by
  rw [totalPotential_equilateralTriangleConfig_equilibrium a hσ,
    totalPotential_collinearThreeConfig_equilibrium a hσ]
  linarith

end ThreeAgentFormations

end Papers.arxiv_2605_01161
