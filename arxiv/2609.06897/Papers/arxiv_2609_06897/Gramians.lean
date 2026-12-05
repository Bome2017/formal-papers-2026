module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Prasad Vilas Chanekar, Bala Kameshwar Poolla, and Jorge Cortés, "Gramian-Informed Framework for
Edge Flow Network Analysis Against Nodal Attacks", arXiv:2609.06897,
https://arxiv.org/abs/2609.06897. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.ODE.Observability
public import PaperLib.Optimization.Control.Controllability.Gramian
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2609_06897.Defs

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Finite- and Infinite-Horizon Nodal Controllability Gramians and Lyapunov Equations

This module formalizes the finite- and infinite-horizon discrete- and continuous-time nodal
controllability Gramians, infinite-horizon convergence $\mathcal{P}_T^k \to \mathcal{W}^k$ under
Schur and Hurwitz stability, and the discrete- and continuous-time Lyapunov equations from
Section III-A of Prasad Vilas Chanekar, Bala Kameshwar Poolla, and Jorge Cortés,
"Gramian-Informed Framework for Edge Flow Network Analysis Against Nodal Attacks"
(`arXiv:2609.06897`).

## Main declarations

- Finite-horizon nodal controllability Gramians:
  `Papers.arxiv_2609_06897.discGramian`, `Papers.arxiv_2609_06897.discGramian_eq_sum`,
  `Papers.arxiv_2609_06897.discGramian_apply`, `Papers.arxiv_2609_06897.isSymm_discGramian`,
  `Papers.arxiv_2609_06897.contGramian`, `Papers.arxiv_2609_06897.contGramian_apply`,
  `Papers.arxiv_2609_06897.isSymm_contGramian`,
  `Papers.arxiv_2609_06897.contGramian_eq_weightedControllabilityGramian`.
- Infinite-horizon nodal Gramians, convergence, and Lyapunov equations:
  `Papers.arxiv_2609_06897.discInfGramian`,
  `Papers.arxiv_2609_06897.discInfGramian_eq_steinSeries`,
  `Papers.arxiv_2609_06897.tendsto_discGramian_atTop`,
  `Papers.arxiv_2609_06897.discInfGramian_apply`,
  `Papers.arxiv_2609_06897.lyapunov_discInfGramian`,
  `Papers.arxiv_2609_06897.contInfGramian`,
  `Papers.arxiv_2609_06897.tendsto_exp_smul_of_isHurwitzStable`,
  `Papers.arxiv_2609_06897.integrableOn_exp_entry_mul_of_isHurwitzStable`,
  `Papers.arxiv_2609_06897.integrableOn_contInfGramian_integrand_of_isHurwitzStable`,
  `Papers.arxiv_2609_06897.contInfGramian_apply`,
  `Papers.arxiv_2609_06897.tendsto_contGramian_atTop`,
  `Papers.arxiv_2609_06897.lyapunov_contInfGramian`.

## Source correspondence

Compiled source `main.tex` (`arXiv:2609.06897`):
- Section III-A finite-horizon Gramian definitions: `discGramian`, `discGramian_eq_sum`,
  `contGramian`, `contGramian_eq_weightedControllabilityGramian`.
- `\label{eq-Lyapunov}`, `\label{eq-Lyapunov-discrete}`:
  `contInfGramian`, `tendsto_contGramian_atTop`, `lyapunov_contInfGramian`,
  `discInfGramian`, `tendsto_discGramian_atTop`, `lyapunov_discInfGramian`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_06897

open Filter MeasureTheory
open scoped Matrix Topology Matrix.Norms.L2Operator

/-! ### Finite-horizon discrete- and continuous-time nodal controllability Gramians -/

section FiniteHorizonGramians

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Finite-horizon discrete-time nodal controllability Gramian
$\mathcal{P}_\theta^k = \sum_{p=0}^{\theta - 1} A^p \overline{e}_k \overline{e}_k^\top
(A^p)^\top$ for input node $k$ over horizon $\theta$. -/
def discGramian (A : Matrix n n ℝ) (k : n) (θ : ℕ) : Matrix n n ℝ :=
  Matrix.controllabilityGramian A (nodalInputMatrix k) θ

/-- Definitional unfolding of `discGramian`. -/
theorem discGramian_def (A : Matrix n n ℝ) (k : n) (θ : ℕ) :
    discGramian A k θ = Matrix.controllabilityGramian A (nodalInputMatrix k) θ := by rfl

/-- Expanded sum formula
$\mathcal{P}_\theta^k = \sum_{p=0}^{\theta - 1} A^p (\overline{e}_k \overline{e}_k^\top)
(A^p)^\top$. -/
theorem discGramian_eq_sum (A : Matrix n n ℝ) (k : n) (θ : ℕ) :
    discGramian A k θ =
      ∑ p ∈ Finset.range θ,
        (A ^ p) * Matrix.vecMulVec (Pi.single k (1 : ℝ)) (Pi.single k 1) * (A ^ p)ᵀ := by
  rw [discGramian_def, Matrix.controllabilityGramian_eq_sum_mul_transpose_pow]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Matrix.mul_assoc (A ^ p) (nodalInputMatrix k) (nodalInputMatrix k)ᵀ,
    nodalInputMatrix_mul_transpose, Matrix.transpose_pow]

@[simp, grind =]
lemma discGramian_zero (A : Matrix n n ℝ) (k : n) : discGramian A k 0 = 0 := by
  simp [discGramian]

/-- One-step recursion for `discGramian`. -/
theorem discGramian_succ (A : Matrix n n ℝ) (k : n) (θ : ℕ) :
    discGramian A k (θ + 1) =
      discGramian A k θ +
        (A ^ θ) * Matrix.vecMulVec (Pi.single k (1 : ℝ)) (Pi.single k 1) * (A ^ θ)ᵀ := by
  rw [discGramian_eq_sum, discGramian_eq_sum, Finset.sum_range_succ]

/-- Entrywise formula for `discGramian`:
$(\mathcal{P}_\theta^k)_{ij} = \sum_{p=0}^{\theta - 1} (A^p)_{ik} (A^p)_{jk}$. -/
theorem discGramian_apply (A : Matrix n n ℝ) (k : n) (θ : ℕ) (i j : n) :
    discGramian A k θ i j = ∑ p ∈ Finset.range θ, (A ^ p) i k * (A ^ p) j k := by
  rw [discGramian_eq_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.single_apply, -Matrix.transpose_pow]

@[simp]
lemma transpose_discGramian (A : Matrix n n ℝ) (k : n) (θ : ℕ) :
    (discGramian A k θ)ᵀ = discGramian A k θ :=
  Matrix.transpose_controllabilityGramian A (nodalInputMatrix k) θ

/-- Symmetry of the discrete-time nodal controllability Gramian. -/
theorem isSymm_discGramian (A : Matrix n n ℝ) (k : n) (θ : ℕ) :
    (discGramian A k θ).IsSymm :=
  Matrix.isSymm_controllabilityGramian A (nodalInputMatrix k) θ

private lemma continuous_exp_smul_gramian (A : Matrix n n ℝ) :
    Continuous fun t : ℝ ↦ NormedSpace.exp (t • A) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_exp_smul_const A t).continuousAt

/-- Finite-horizon continuous-time nodal controllability Gramian
$\mathcal{P}_\theta^k = \int_0^\theta e^{tA} \overline{e}_k \overline{e}_k^\top e^{tA^\top}\,dt$
for input node $k$ over horizon $\theta$. -/
noncomputable def contGramian (A : Matrix n n ℝ) (k : n) (θ : ℝ) : Matrix n n ℝ :=
  ∫ t in (0 : ℝ)..θ,
    NormedSpace.exp (t • A) * Matrix.vecMulVec (Pi.single k (1 : ℝ)) (Pi.single k 1) *
      NormedSpace.exp (t • Aᵀ)

/-- Definitional unfolding of `contGramian`. -/
theorem contGramian_def (A : Matrix n n ℝ) (k : n) (θ : ℝ) :
    contGramian A k θ =
      ∫ t in (0 : ℝ)..θ,
        NormedSpace.exp (t • A) * Matrix.vecMulVec (Pi.single k (1 : ℝ)) (Pi.single k 1) *
          NormedSpace.exp (t • Aᵀ) := by rfl

@[simp, grind =]
lemma contGramian_zero (A : Matrix n n ℝ) (k : n) : contGramian A k 0 = 0 := by
  simp [contGramian]

private lemma continuous_contGramian_integrand (A : Matrix n n ℝ) (k : n) :
    Continuous fun t : ℝ ↦
      NormedSpace.exp (t • A) * Matrix.vecMulVec (Pi.single k (1 : ℝ)) (Pi.single k 1) *
        NormedSpace.exp (t • Aᵀ) :=
  ((continuous_exp_smul_gramian A).mul continuous_const).mul (continuous_exp_smul_gramian Aᵀ)

private lemma entry_exp_mul_vecMulVec_mul_exp_transpose (A : Matrix n n ℝ) (k i j : n) (t : ℝ) :
    (NormedSpace.exp (t • A) * Matrix.vecMulVec (Pi.single k (1 : ℝ)) (Pi.single k 1) *
        NormedSpace.exp (t • Aᵀ)) i j =
      NormedSpace.exp (t • A) i k * NormedSpace.exp (t • A) j k := by
  have hexpT : NormedSpace.exp (t • Aᵀ) = (NormedSpace.exp (t • A))ᵀ := by
    rw [← Matrix.transpose_smul, Matrix.exp_transpose]
  rw [hexpT]
  simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.single_apply]

private def matrixEntryEvalCLM (i j : n) : Matrix n n ℝ →L[ℝ] ℝ where
  toFun M := M i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_apply j).comp (continuous_apply i)

/-- Entrywise integral formula for `contGramian`:
$(\mathcal{P}_\theta^k)_{ij} = \int_0^\theta (e^{tA})_{ik} (e^{tA})_{jk}\,\mathrm{d}t$. -/
theorem contGramian_apply (A : Matrix n n ℝ) (k : n) (θ : ℝ) (i j : n) :
    contGramian A k θ i j =
      ∫ t in (0 : ℝ)..θ, NormedSpace.exp (t • A) i k * NormedSpace.exp (t • A) j k := by
  have hint : IntervalIntegrable
      (fun t : ℝ ↦
        NormedSpace.exp (t • A) * Matrix.vecMulVec (Pi.single k (1 : ℝ)) (Pi.single k 1) *
          NormedSpace.exp (t • Aᵀ)) volume 0 θ :=
    (continuous_contGramian_integrand A k).intervalIntegrable 0 θ
  change matrixEntryEvalCLM i j (contGramian A k θ) = _
  rw [contGramian_def, ← (matrixEntryEvalCLM i j).intervalIntegral_comp_comm hint]
  exact intervalIntegral.integral_congr fun t _ ↦
    entry_exp_mul_vecMulVec_mul_exp_transpose A k i j t

@[simp]
lemma transpose_contGramian (A : Matrix n n ℝ) (k : n) (θ : ℝ) :
    (contGramian A k θ)ᵀ = contGramian A k θ := by
  ext i j
  rw [Matrix.transpose_apply, contGramian_apply, contGramian_apply]
  exact intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _

/-- Symmetry of the continuous-time nodal controllability Gramian. -/
theorem isSymm_contGramian (A : Matrix n n ℝ) (k : n) (θ : ℝ) :
    (contGramian A k θ).IsSymm :=
  transpose_contGramian A k θ

/-- Identification of `contGramian A k θ` with the canonical weighted controllability Gramian
`Matrix.weightedControllabilityGramian (-A) (nodalInputMatrix k) (fun _ ↦ 1) 0 θ`. -/
theorem contGramian_eq_weightedControllabilityGramian (A : Matrix n n ℝ) (k : n) (θ : ℝ) :
    contGramian A k θ =
      Matrix.weightedControllabilityGramian (-A) (nodalInputMatrix k) (fun _ ↦ 1) 0 θ := by
  rw [contGramian_def, Matrix.weightedControllabilityGramian_def]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [one_smul, smul_neg, neg_smul, neg_neg, Matrix.transpose_neg, smul_neg, neg_smul, neg_neg,
    Matrix.mul_assoc (NormedSpace.exp (t • A)) (nodalInputMatrix k) (nodalInputMatrix k)ᵀ,
    nodalInputMatrix_mul_transpose]

end FiniteHorizonGramians

/-! ### Infinite-horizon nodal Gramians, convergence, and Lyapunov equations -/

section InfiniteHorizonGramians

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Infinite-horizon discrete-time nodal controllability Gramian
$\mathcal{W}^k = \sum_{p=0}^\infty A^p \overline{e}_k \overline{e}_k^\top (A^p)^\top$. -/
noncomputable def discInfGramian (A : Matrix n n ℝ) (k : n) : Matrix n n ℝ :=
  ∑' p : ℕ, (A ^ p) * Matrix.vecMulVec (Pi.single k (1 : ℝ)) (Pi.single k 1) * (A ^ p)ᵀ

/-- Definitional unfolding of `discInfGramian`. -/
theorem discInfGramian_def (A : Matrix n n ℝ) (k : n) :
    discInfGramian A k =
      ∑' p : ℕ,
        (A ^ p) * Matrix.vecMulVec (Pi.single k (1 : ℝ)) (Pi.single k 1) * (A ^ p)ᵀ := by rfl

/-- Identification of `discInfGramian A k` with `Matrix.steinSeries Aᵀ (e_k e_kᵀ)`. -/
theorem discInfGramian_eq_steinSeries (A : Matrix n n ℝ) (k : n) :
    discInfGramian A k =
      Matrix.steinSeries Aᵀ (Matrix.vecMulVec (Pi.single k (1 : ℝ)) (Pi.single k 1)) := by
  rw [discInfGramian_def, Matrix.steinSeries_def]
  congr 1; funext p
  rw [Matrix.transpose_transpose, Matrix.transpose_pow]

/-- Infinite-horizon convergence $\mathcal{P}_T^k \to \mathcal{W}^k$ as $T \to \infty$ for a
Schur-stable discrete-time system matrix $A$. -/
theorem tendsto_discGramian_atTop {A : Matrix n n ℝ} (hA : A.IsSchurStable) (k : n) :
    Tendsto (discGramian A k) atTop (𝓝 (discInfGramian A k)) := by
  have hsum := hA.transpose.hasSum_steinSeries
    (Matrix.vecMulVec (Pi.single k (1 : ℝ)) (Pi.single k 1))
  rw [← discInfGramian_eq_steinSeries] at hsum
  refine hsum.tendsto_sum_nat.congr fun T ↦ ?_
  rw [discGramian_eq_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Matrix.transpose_transpose, Matrix.transpose_pow]

/-- Entrywise formula for `discInfGramian` under Schur stability:
$(\mathcal{W}^k)_{ij} = \sum_{p=0}^\infty (A^p)_{ik} (A^p)_{jk}$. -/
theorem discInfGramian_apply {A : Matrix n n ℝ} (hA : A.IsSchurStable) (k i j : n) :
    discInfGramian A k i j = ∑' p : ℕ, (A ^ p) i k * (A ^ p) j k := by
  have hmat := hA.transpose.summable_steinSeries
    (Matrix.vecMulVec (Pi.single k (1 : ℝ)) (Pi.single k 1))
  have hcomm : matrixEntryEvalCLM i j (discInfGramian A k) =
      ∑' p : ℕ, matrixEntryEvalCLM i j ((Aᵀᵀ ^ p) *
        Matrix.vecMulVec (Pi.single k (1 : ℝ)) (Pi.single k 1) * (Aᵀ ^ p)) := by
    rw [discInfGramian_eq_steinSeries, Matrix.steinSeries_def]
    exact (matrixEntryEvalCLM i j).map_tsum hmat
  change matrixEntryEvalCLM i j (discInfGramian A k) = _
  rw [hcomm]
  congr 1; funext p
  change ((Aᵀᵀ ^ p) * Matrix.vecMulVec (Pi.single k (1 : ℝ)) (Pi.single k 1) * (Aᵀ ^ p)) i j = _
  rw [Matrix.transpose_transpose, ← Matrix.transpose_pow]
  simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.single_apply, -Matrix.transpose_pow]

/-- Discrete-time Lyapunov equation for a Schur-stable system matrix $A$:
$A \mathcal{W}^k A^\top - \mathcal{W}^k = -\overline{e}_k \overline{e}_k^\top$. -/
theorem lyapunov_discInfGramian {A : Matrix n n ℝ} (hA : A.IsSchurStable) (k : n) :
    A * discInfGramian A k * Aᵀ - discInfGramian A k =
      -Matrix.vecMulVec (Pi.single k (1 : ℝ)) (Pi.single k 1) := by
  have hstein :=
    hA.transpose.steinLinearMap_steinSeries
      (Matrix.vecMulVec (Pi.single k (1 : ℝ)) (Pi.single k 1))
  rw [Matrix.steinLinearMap_apply, Matrix.transpose_transpose,
    ← discInfGramian_eq_steinSeries] at hstein
  rw [← hstein, neg_sub]

/-- Infinite-horizon continuous-time nodal controllability Gramian
$\mathcal{W}^k = \int_0^\infty e^{tA} \overline{e}_k \overline{e}_k^\top e^{tA^\top}\,dt$. -/
noncomputable def contInfGramian (A : Matrix n n ℝ) (k : n) : Matrix n n ℝ :=
  ∫ t in Set.Ioi (0 : ℝ),
    NormedSpace.exp (t • A) * Matrix.vecMulVec (Pi.single k (1 : ℝ)) (Pi.single k 1) *
      NormedSpace.exp (t • Aᵀ)

/-- Definitional unfolding of `contInfGramian`. -/
theorem contInfGramian_def (A : Matrix n n ℝ) (k : n) :
    contInfGramian A k =
      ∫ t in Set.Ioi (0 : ℝ),
        NormedSpace.exp (t • A) * Matrix.vecMulVec (Pi.single k (1 : ℝ)) (Pi.single k 1) *
          NormedSpace.exp (t • Aᵀ) := by rfl

/-- For a Hurwitz-stable matrix $A$, the matrix exponential $e^{tA}$ decays to $0$ as
$t \to +\infty$. -/
theorem tendsto_exp_smul_of_isHurwitzStable {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) :
    Tendsto (fun t : ℝ ↦ NormedSpace.exp (t • A)) atTop (𝓝 0) := by
  change Tendsto (fun t : ℝ ↦ fun i j : n ↦ NormedSpace.exp (t • A) i j) atTop (𝓝 0)
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  have he : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • A) *ᵥ Pi.single j 1)
      (A *ᵥ (NormedSpace.exp (s • A) *ᵥ Pi.single j 1)) s := fun s ↦ by
    simpa only [Matrix.mulVec_mulVec] using Matrix.hasDerivAt_exp_smul_mulVec A (Pi.single j 1) s
  have h0 := (tendsto_pi_nhds.mp (hA.tendsto_atTop_zero he)) i
  exact h0.congr fun t ↦ by simp

/-- For a Hurwitz-stable matrix $A$, every entry product $(e^{tA})_{ik} (e^{tA})_{jk}$ is
integrable on $(0, \infty)$. -/
theorem integrableOn_exp_entry_mul_of_isHurwitzStable {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (k i j : n) :
    IntegrableOn (fun t : ℝ ↦ NormedSpace.exp (t • A) i k * NormedSpace.exp (t • A) j k)
      (Set.Ioi 0) := by
  obtain ⟨K, α, hK, hα, hdecay⟩ := hA.exists_exp_decay
  have he : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • A) *ᵥ Pi.single k 1)
      (A *ᵥ (NormedSpace.exp (s • A) *ᵥ Pi.single k 1)) s := fun s ↦ by
    simpa only [Matrix.mulVec_mulVec] using Matrix.hasDerivAt_exp_smul_mulVec A (Pi.single k 1) s
  have hnorm0 : ‖(NormedSpace.exp ((0 : ℝ) • A) *ᵥ Pi.single k 1 : n → ℝ)‖ ≤ 1 := by
    simp only [zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro r
    by_cases hr : r = k <;> simp [hr]
  have hentry_bd : ∀ (r : n) {t : ℝ}, 0 ≤ t →
      ‖NormedSpace.exp (t • A) r k‖ ≤ K * Real.exp (-α * t) := by
    intro r t ht
    have h1 : ‖(NormedSpace.exp (t • A) *ᵥ Pi.single k 1) r‖ ≤
        ‖NormedSpace.exp (t • A) *ᵥ Pi.single k 1‖ := norm_le_pi_norm _ r
    have h2 := hdecay t ht _ he
    have h3 : K * Real.exp (-α * t) *
        ‖(NormedSpace.exp ((0 : ℝ) • A) *ᵥ Pi.single k 1 : n → ℝ)‖ ≤
        K * Real.exp (-α * t) * 1 :=
      mul_le_mul_of_nonneg_left hnorm0 (by positivity)
    rw [mul_one] at h3
    simpa [Matrix.mulVec_single_one] using h1.trans (h2.trans h3)
  have hdom : IntegrableOn (fun t : ℝ ↦ K ^ 2 * Real.exp (-(2 * α) * t)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul (K ^ 2)
  have hcont : Continuous (fun t : ℝ ↦
      NormedSpace.exp (t • A) i k * NormedSpace.exp (t • A) j k) :=
    (((continuous_apply k).comp ((continuous_apply i).comp (continuous_exp_smul_gramian A))).mul
      ((continuous_apply k).comp ((continuous_apply j).comp (continuous_exp_smul_gramian A))))
  refine hdom.mono' hcont.aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul]
  calc
    ‖NormedSpace.exp (t • A) i k‖ * ‖NormedSpace.exp (t • A) j k‖
        ≤ (K * Real.exp (-α * t)) * (K * Real.exp (-α * t)) :=
          mul_le_mul (hentry_bd i (le_of_lt ht)) (hentry_bd j (le_of_lt ht))
            (norm_nonneg _) (by positivity)
    _ = K ^ 2 * (Real.exp (-α * t) * Real.exp (-α * t)) := by ring
    _ = K ^ 2 * Real.exp (-(2 * α) * t) := by
          rw [← Real.exp_add]; congr 2; ring

/-- For a Hurwitz-stable matrix $A$, the matrix-valued integrand of `contInfGramian A k` is
Bochner-integrable on $(0, \infty)$. -/
theorem integrableOn_contInfGramian_integrand_of_isHurwitzStable {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (k : n) :
    IntegrableOn
      (fun t : ℝ ↦
        NormedSpace.exp (t • A) * Matrix.vecMulVec (Pi.single k (1 : ℝ)) (Pi.single k 1) *
          NormedSpace.exp (t • Aᵀ))
      (Set.Ioi 0) := by
  set F : ℝ → Matrix n n ℝ := fun t ↦
    NormedSpace.exp (t • A) * Matrix.vecMulVec (Pi.single k (1 : ℝ)) (Pi.single k 1) *
      NormedSpace.exp (t • Aᵀ)
  have hdecomp : F = fun t ↦
      ∑ i : n, ∑ j : n, (NormedSpace.exp (t • A) i k * NormedSpace.exp (t • A) j k) •
        Matrix.single i j (1 : ℝ) := by
    funext t
    conv_lhs => rw [Matrix.matrix_eq_sum_single (F t)]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← entry_exp_mul_vecMulVec_mul_exp_transpose A k i j t]
    ext p q
    simp [F, Matrix.single]
  rw [hdecomp]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦
      (integrableOn_exp_entry_mul_of_isHurwitzStable hA k i j).smul_const _

/-- Entrywise formula for `contInfGramian` under Hurwitz stability:
$(\mathcal{W}^k)_{ij} = \int_0^\infty (e^{tA})_{ik} (e^{tA})_{jk}\,\mathrm{d}t$. -/
theorem contInfGramian_apply {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (k i j : n) :
    contInfGramian A k i j =
      ∫ t in Set.Ioi (0 : ℝ), NormedSpace.exp (t • A) i k * NormedSpace.exp (t • A) j k := by
  have hint := integrableOn_contInfGramian_integrand_of_isHurwitzStable hA k
  change matrixEntryEvalCLM i j (contInfGramian A k) = _
  rw [contInfGramian_def, ← (matrixEntryEvalCLM i j).integral_comp_comm hint]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦
    entry_exp_mul_vecMulVec_mul_exp_transpose A k i j t

/-- Infinite-horizon convergence $\mathcal{P}_T^k \to \mathcal{W}^k$ as $T \to +\infty$ for a
Hurwitz-stable continuous-time system matrix $A$. -/
theorem tendsto_contGramian_atTop {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (k : n) :
    Tendsto (contGramian A k) atTop (𝓝 (contInfGramian A k)) :=
  intervalIntegral_tendsto_integral_Ioi 0
    (integrableOn_contInfGramian_integrand_of_isHurwitzStable hA k) tendsto_id

private lemma hasDerivAt_exp_vecMulVec_exp_transpose (A : Matrix n n ℝ) (k : n) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦
        NormedSpace.exp (s • A) * Matrix.vecMulVec (Pi.single k (1 : ℝ)) (Pi.single k 1) *
          NormedSpace.exp (s • Aᵀ))
      (A * (NormedSpace.exp (t • A) * Matrix.vecMulVec (Pi.single k (1 : ℝ)) (Pi.single k 1) *
            NormedSpace.exp (t • Aᵀ)) +
        (NormedSpace.exp (t • A) * Matrix.vecMulVec (Pi.single k (1 : ℝ)) (Pi.single k 1) *
            NormedSpace.exp (t • Aᵀ)) * Aᵀ) t := by
  set Q : Matrix n n ℝ := Matrix.vecMulVec (Pi.single k (1 : ℝ)) (Pi.single k 1)
  have h1 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) * Q)
      ((A * NormedSpace.exp (t • A)) * Q) t :=
    (hasDerivAt_exp_smul_const' A t).mul_const Q
  have h2 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • Aᵀ))
      (NormedSpace.exp (t • Aᵀ) * Aᵀ) t :=
    hasDerivAt_exp_smul_const Aᵀ t
  refine (h1.mul h2).congr_deriv ?_
  simp only [Matrix.mul_assoc]

/-- Continuous-time Lyapunov equation for a Hurwitz-stable system matrix $A$:
$A \mathcal{W}^k + \mathcal{W}^k A^\top = -\overline{e}_k \overline{e}_k^\top$. -/
theorem lyapunov_contInfGramian {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (k : n) :
    A * contInfGramian A k + contInfGramian A k * Aᵀ =
      -Matrix.vecMulVec (Pi.single k (1 : ℝ)) (Pi.single k 1) := by
  have htend := tendsto_exp_smul_of_isHurwitzStable hA
  have hint := integrableOn_contInfGramian_integrand_of_isHurwitzStable hA k
  set Q : Matrix n n ℝ := Matrix.vecMulVec (Pi.single k (1 : ℝ)) (Pi.single k 1)
  set f : ℝ → Matrix n n ℝ := fun t ↦ NormedSpace.exp (t • A) * Q * NormedSpace.exp (t • Aᵀ)
  set f' : ℝ → Matrix n n ℝ := fun t ↦ A * f t + f t * Aᵀ
  let mulLeftCLM : Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
    (LinearMap.mulLeft ℝ A).toContinuousLinearMap
  let mulRightCLM : Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
    (LinearMap.mulRight ℝ Aᵀ).toContinuousLinearMap
  have hAf_int : IntegrableOn (fun t ↦ A * f t) (Set.Ioi 0) := mulLeftCLM.integrable_comp hint
  have hfAt_int : IntegrableOn (fun t ↦ f t * Aᵀ) (Set.Ioi 0) := mulRightCLM.integrable_comp hint
  have hf'_int : IntegrableOn f' (Set.Ioi 0) := hAf_int.add hfAt_int
  have htendT : Tendsto (fun t : ℝ ↦ NormedSpace.exp (t • Aᵀ)) atTop (𝓝 0) := by
    have hcont : Continuous (fun M : Matrix n n ℝ ↦ Mᵀ) :=
      (Matrix.transposeLinearEquiv n n ℝ ℝ).toLinearMap.continuous_of_finiteDimensional
    have h := (hcont.tendsto 0).comp htend
    rw [Matrix.transpose_zero] at h
    exact h.congr fun t ↦ by simp only [Function.comp_apply, ← Matrix.exp_transpose,
      Matrix.transpose_smul]
  have hf_tend : Tendsto f atTop (𝓝 0) := by
    simpa [f] using (htend.mul_const Q).mul htendT
  have hftc : ∫ t in Set.Ioi (0 : ℝ), f' t = 0 - f 0 :=
    MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun t _ ↦ hasDerivAt_exp_vecMulVec_exp_transpose A k t) hf'_int hf_tend
  have hf0 : f 0 = Q := by simp [f]
  have hleft : ∫ t in Set.Ioi (0 : ℝ), A * f t = A * ∫ t in Set.Ioi (0 : ℝ), f t :=
    mulLeftCLM.integral_comp_comm hint
  have hright : ∫ t in Set.Ioi (0 : ℝ), f t * Aᵀ = (∫ t in Set.Ioi (0 : ℝ), f t) * Aᵀ :=
    mulRightCLM.integral_comp_comm hint
  rw [contInfGramian_def]
  calc
    A * (∫ t in Set.Ioi (0 : ℝ), f t) + (∫ t in Set.Ioi (0 : ℝ), f t) * Aᵀ
        = (∫ t in Set.Ioi (0 : ℝ), A * f t) + ∫ t in Set.Ioi (0 : ℝ), f t * Aᵀ := by
          rw [hleft, hright]
    _ = ∫ t in Set.Ioi (0 : ℝ), f' t := (MeasureTheory.integral_add hAf_int hfAt_int).symm
    _ = -Q := by rw [hftc, hf0, zero_sub]

end InfiniteHorizonGramians

end Papers.arxiv_2609_06897
