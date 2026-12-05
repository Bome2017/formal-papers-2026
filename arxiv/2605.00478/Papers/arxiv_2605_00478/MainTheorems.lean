module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahiro Kaminaga, "Strong-disorder
   expansion of the root-averaged density of states for the Anderson model on the Bethe
   lattice", arXiv:2605.00478 (v1), https://arxiv.org/abs/2605.00478v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Papers.arxiv_2605_00478.BetheWalks
public import Papers.arxiv_2605_00478.DensityOfStatesMeasure
public import Papers.arxiv_2605_00478.Model
public import Papers.arxiv_2605_00478.RandomWalkExpansion
public import Papers.arxiv_2605_00478.SingleSiteContinuation

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.MeasureTheory.Measure.ResolventTransform.Inversion

/-!
# Main Resolvent and Density of States Strong-Disorder Expansions

This module formalizes Sections 5 and 6 (`\label{thm:main-resolvent}` and `\label{thm:main-dos}`)
of Masahiro Kaminaga, *Strong-disorder expansion of the root-averaged density of states for the
Anderson model on the Bethe lattice* (`arXiv:2605.00478v1`), proving all results under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2605_00478.continuedWalkCoeff`: holomorphic continuation $M_n(\zeta)$ of the
  $n$-th random-walk coefficient to $\Omega_\delta(I)$, together with
  `differentiableOn_continuedWalkCoeff`, `continuedWalkCoeff_eq_of_im_pos`,
  `continuedWalkCoeff_of_odd`, `continuedWalkCoeff_zero`, `continuedWalkCoeff_two`, and the
  growth bound `norm_continuedWalkCoeff_le`.
* `Papers.arxiv_2605_00478.continuedAvgDiagResolvent` and
  `Papers.arxiv_2605_00478.resolventRemainder`: holomorphic continuation $F_\lambda(\zeta)$ of
  $\zeta \mapsto m_\lambda(\lambda\zeta)$ to $\Omega_\delta(I)$ via uniform convergence of the
  scaled random-walk series (`tendstoUniformlyOn_continuedAvgDiagResolvent`,
  `differentiableOn_continuedAvgDiagResolvent`, `continuedAvgDiagResolvent_eq_of_im_pos`) and
  uniform remainder bound `norm_resolventRemainder_le`.
* `Papers.arxiv_2605_00478.exists_holomorphic_continuation_avgDiagResolvent` and
  `Papers.arxiv_2605_00478.exists_holomorphic_continuation_avgDiagResolvent_unscaled`:
  Theorem 2.1 in both scaled ($\zeta \in \Omega_\delta(I)$) and
  original ($z / \lambda \in \Omega_\delta(I)$) variables.
* `Papers.arxiv_2605_00478.dosDensity`, `Papers.arxiv_2605_00478.dosExpansionCoeff`,
  `Papers.arxiv_2605_00478.dosRemainder`: density of states $n_\lambda(E)$, expansion
  coefficients $a_n(\xi) = \pi^{-1}\mathrm{Im}\,M_n(\xi)$, and remainder $r_{N,\lambda}(\xi)$.
* `Papers.arxiv_2605_00478.dosMeasure_restrict_eq_withDensity`,
  `Papers.arxiv_2605_00478.absCont_dosMeasure_restrict`,
  `Papers.arxiv_2605_00478.analyticOn_dosDensity`,
  `Papers.arxiv_2605_00478.exists_strongDisorder_dos_expansion`, and
  `exists_strongDisorder_dos_expansion_even`: Theorem 2.2 and Remark 2.4 establishing absolute
  continuity, real-analyticity,
  and the finite-order strong-disorder expansion of the root-averaged density of states on
  $\lambda I$.

## Source correspondence

* `BetheLatticeDSarXiv.tex` (`arXiv:2605.00478v1`):
  * Lemma `\label{lem:Mn-bound}` (lines 915–965): `norm_continuedWalkCoeff_le`.
  * Theorem `\label{thm:main-resolvent}` (lines 308–373, 969–1074):
    `continuedWalkCoeff`, `continuedAvgDiagResolvent`, `resolventRemainder`,
    `exists_holomorphic_continuation_avgDiagResolvent`,
    `exists_holomorphic_continuation_avgDiagResolvent_unscaled`.
  * Theorem `\label{thm:main-dos}` (lines 388–429, 1112–1186): `dosDensity`,
    `dosExpansionCoeff`, `dosRemainder`, `dosMeasure_restrict_eq_withDensity`,
    `absCont_dosMeasure_restrict`, `analyticOn_dosDensity`,
    `exists_strongDisorder_dos_expansion`.
  * Remark 2.4 (lines 475–482): `exists_strongDisorder_dos_expansion_even`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_00478

open scoped InnerProductSpace ENNReal Topology Interval
open MeasureTheory Set Filter

/-! ### Holomorphic continuation and growth bound for `M_n(ζ)` (`lem:Mn-bound`) -/

section ContinuedWalkCoefficients

/-- The $n$-th random-walk coefficient function $M_n(\zeta)$ evaluated using the analytically
continued single-site Stieltjes transforms on $\Omega_\delta(I)$
(`\eqref{eq:Mn-formula-statement}`). -/
noncomputable def continuedWalkCoeff (q : ℕ) (μ : Measure ℝ) (a b δ₀ : ℝ) (ρ : ℂ → ℂ)
    (n : ℕ) (ζ : ℂ) : ℂ :=
  walkCoeff q n (continuedSingleSiteTransform μ a b δ₀ ρ) ζ

/-- Definitional unfolding of `continuedWalkCoeff`. -/
theorem continuedWalkCoeff_def (q : ℕ) (μ : Measure ℝ) (a b δ₀ : ℝ) (ρ : ℂ → ℂ)
    (n : ℕ) (ζ : ℂ) :
    continuedWalkCoeff q μ a b δ₀ ρ n ζ =
      (-1 : ℂ) ^ n * ∑ γ : ClosedWalk q n,
        ∏ x ∈ visitedVertices γ, continuedSingleSiteTransform μ a b δ₀ ρ (occupationNum γ x) ζ :=
  rfl

/-- On the upper half-plane $\mathrm{Im}\,\zeta > 0$, `continuedWalkCoeff` agrees with
`walkCoeff q n (singleSiteTransform μ)`. -/
theorem continuedWalkCoeff_eq_of_im_pos {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a b δ₀ : ℝ} {ρ : ℂ → ℂ} (hρ : HasLocalAnalyticDensity μ a b δ₀ ρ)
    (q n : ℕ) {ζ : ℂ} (hζ : 0 < ζ.im) :
    continuedWalkCoeff q μ a b δ₀ ρ n ζ = walkCoeff q n (singleSiteTransform μ) ζ := by
  simp only [continuedWalkCoeff_def, walkCoeff_def]
  congr 2
  ext γ
  refine Finset.prod_congr rfl fun x _ ↦
    continuedSingleSiteTransform_eq_of_im_pos hρ (occupationNum γ x) hζ

private lemma differentiableOn_finset_prod_complex {ι : Type*}
    (s : Finset ι) {f : ι → ℂ → ℂ} {U : Set ℂ}
    (hf : ∀ i ∈ s, DifferentiableOn ℂ (f i) U) :
    DifferentiableOn ℂ (fun ζ ↦ ∏ i ∈ s, f i ζ) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiableOn_const]
  | insert a s ha ih =>
      have h1 : DifferentiableOn ℂ (f a) U := hf a (Finset.mem_insert_self a s)
      have h2 : DifferentiableOn ℂ (fun ζ ↦ ∏ i ∈ s, f i ζ) U :=
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have heq : (fun ζ ↦ ∏ i ∈ insert a s, f i ζ) = fun ζ ↦ f a ζ * ∏ i ∈ s, f i ζ := by
        ext ζ; exact Finset.prod_insert ha
      rw [heq]
      exact h1.mul h2

private lemma differentiableOn_finset_sum_complex {ι : Type*}
    (s : Finset ι) {f : ι → ℂ → ℂ} {U : Set ℂ}
    (hf : ∀ i ∈ s, DifferentiableOn ℂ (f i) U) :
    DifferentiableOn ℂ (fun ζ ↦ ∑ i ∈ s, f i ζ) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiableOn_const]
  | insert a s ha ih =>
      have h1 : DifferentiableOn ℂ (f a) U := hf a (Finset.mem_insert_self a s)
      have h2 : DifferentiableOn ℂ (fun ζ ↦ ∑ i ∈ s, f i ζ) U :=
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have heq : (fun ζ ↦ ∑ i ∈ insert a s, f i ζ) = fun ζ ↦ f a ζ + ∑ i ∈ s, f i ζ := by
        ext ζ; exact Finset.sum_insert ha
      rw [heq]
      exact h1.add h2

/-- For every $\delta < \delta_0$ and $n \in \mathbb{N}$, `continuedWalkCoeff` is holomorphic on
$\Omega_\delta(I)$. -/
theorem differentiableOn_continuedWalkCoeff {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a b δ₀ δ : ℝ} {ρ : ℂ → ℂ} (hρ : HasLocalAnalyticDensity μ a b δ₀ ρ)
    (hδlt : δ < δ₀) (q n : ℕ) :
    DifferentiableOn ℂ (continuedWalkCoeff q μ a b δ₀ ρ n) (complexNbhd a b δ) := by
  have heq : continuedWalkCoeff q μ a b δ₀ ρ n = fun ζ ↦
      (-1 : ℂ) ^ n * ∑ γ : ClosedWalk q n,
        ∏ x ∈ visitedVertices γ, continuedSingleSiteTransform μ a b δ₀ ρ (occupationNum γ x) ζ :=
    rfl
  rw [heq]
  refine (differentiableOn_const _).mul
    (differentiableOn_finset_sum_complex Finset.univ fun γ _ ↦ ?_)
  exact differentiableOn_finset_prod_complex (visitedVertices γ) fun x _ ↦
    differentiableOn_continuedSingleSiteTransform hρ hδlt (occupationNum γ x)

/-- All odd coefficients $M_n$ vanish identically (`lem:odd-vanish`). -/
theorem continuedWalkCoeff_of_odd (q : ℕ) (μ : Measure ℝ) (a b δ₀ : ℝ) (ρ : ℂ → ℂ)
    {n : ℕ} (hn : Odd n) (ζ : ℂ) :
    continuedWalkCoeff q μ a b δ₀ ρ n ζ = 0 :=
  walkCoeff_of_odd q n _ ζ hn

/-- Explicit formula $M_0(\zeta) = s_1(\zeta)$ for the zeroth coefficient. -/
theorem continuedWalkCoeff_zero (q : ℕ) (μ : Measure ℝ) (a b δ₀ : ℝ) (ρ : ℂ → ℂ) (ζ : ℂ) :
    continuedWalkCoeff q μ a b δ₀ ρ 0 ζ = continuedSingleSiteTransform μ a b δ₀ ρ 1 ζ :=
  walkCoeff_zero q _ ζ

/-- Explicit formula $M_2(\zeta) = (q + 1) s_2(\zeta) s_1(\zeta)$ for the second coefficient. -/
theorem continuedWalkCoeff_two (q : ℕ) (μ : Measure ℝ) (a b δ₀ : ℝ) (ρ : ℂ → ℂ) (ζ : ℂ) :
    continuedWalkCoeff q μ a b δ₀ ρ 2 ζ =
      (q + 1 : ℂ) * continuedSingleSiteTransform μ a b δ₀ ρ 2 ζ *
        continuedSingleSiteTransform μ a b δ₀ ρ 1 ζ :=
  walkCoeff_two q _ ζ

/-- Growth bound on the continued coefficients $M_n(\zeta)$: if
$\|s_k(\zeta)\| \le C_\delta (\delta_0 - \delta)^{-k}$ on $\Omega_\delta(I)$ for all $k \ge 1$
and $K_\delta = \max\{1, C_\delta\}(\delta_0 - \delta)^{-1}$, then
$$\|M_n(\zeta)\| \le |\Gamma_n(0, 0)| K_\delta^{n + 1} \le (q + 1)^n K_\delta^{n + 1}.$$ -/
theorem norm_continuedWalkCoeff_le {μ : Measure ℝ} {a b δ₀ δ C_δ : ℝ} {ρ : ℂ → ℂ}
    (hδlt : δ < δ₀) (hC : ∀ k : ℕ, 1 ≤ k → ∀ ζ ∈ complexNbhd a b δ,
      ‖continuedSingleSiteTransform μ a b δ₀ ρ k ζ‖ ≤ C_δ * (δ₀ - δ)⁻¹ ^ k)
    (q n : ℕ) {ζ : ℂ} (hζ : ζ ∈ complexNbhd a b δ) :
    ‖continuedWalkCoeff q μ a b δ₀ ρ n ζ‖ ≤
        (Fintype.card (ClosedWalk q n) : ℝ) *
          (max 1 C_δ * (δ₀ - δ)⁻¹) ^ (n + 1) ∧
      (Fintype.card (ClosedWalk q n) : ℝ) *
          (max 1 C_δ * (δ₀ - δ)⁻¹) ^ (n + 1) ≤
        (q + 1 : ℝ) ^ n * (max 1 C_δ * (δ₀ - δ)⁻¹) ^ (n + 1) := by
  set M_c : ℝ := max 1 C_δ
  set r_δ : ℝ := (δ₀ - δ)⁻¹
  have hsub : 0 < δ₀ - δ := sub_pos.mpr hδlt
  have hr_nonneg : 0 ≤ r_δ := inv_nonneg.mpr hsub.le
  have hM1 : 1 ≤ M_c := le_max_left 1 C_δ
  have hM0 : 0 ≤ M_c := zero_le_one.trans hM1
  have hK0 : 0 ≤ M_c * r_δ := mul_nonneg hM0 hr_nonneg
  have hwalk : ∀ γ : ClosedWalk q n,
      ‖∏ x ∈ visitedVertices γ, continuedSingleSiteTransform μ a b δ₀ ρ (occupationNum γ x) ζ‖ ≤
        (M_c * r_δ) ^ (n + 1) := by
    intro γ
    calc
      ‖∏ x ∈ visitedVertices γ,
            continuedSingleSiteTransform μ a b δ₀ ρ (occupationNum γ x) ζ‖
          = ∏ x ∈ visitedVertices γ,
              ‖continuedSingleSiteTransform μ a b δ₀ ρ (occupationNum γ x) ζ‖ :=
            norm_prod _ _
      _ ≤ ∏ x ∈ visitedVertices γ, (M_c * r_δ ^ occupationNum γ x) := by
            classical
            have hterm : ∀ x ∈ visitedVertices γ,
                ‖continuedSingleSiteTransform μ a b δ₀ ρ (occupationNum γ x) ζ‖ ≤
                  M_c * r_δ ^ occupationNum γ x := by
              intro x hx
              have hpos : 1 ≤ occupationNum γ x :=
                (occupationNum_pos_iff_mem_visitedVertices γ x).mpr hx
              exact (hC (occupationNum γ x) hpos ζ hζ).trans
                (mul_le_mul_of_nonneg_right (le_max_right 1 C_δ) (pow_nonneg hr_nonneg _))
            generalize visitedVertices γ = S at hterm ⊢
            induction S using Finset.induction_on with
            | empty => simp
            | insert x s hx ih =>
                rw [Finset.prod_insert hx, Finset.prod_insert hx]
                exact mul_le_mul (hterm x (Finset.mem_insert_self x s))
                  (ih fun y hy ↦ hterm y (Finset.mem_insert_of_mem hy))
                  (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
                  (mul_nonneg hM0 (pow_nonneg hr_nonneg _))
      _ = (∏ _x ∈ visitedVertices γ, M_c) *
            (∏ x ∈ visitedVertices γ, r_δ ^ occupationNum γ x) :=
            Finset.prod_mul_distrib
      _ = M_c ^ (visitedVertices γ).card * r_δ ^ (∑ x ∈ visitedVertices γ, occupationNum γ x) := by
            rw [Finset.prod_const, Finset.prod_pow_eq_pow_sum]
      _ = M_c ^ (visitedVertices γ).card * r_δ ^ (n + 1) := by
            rw [sum_occupationNum γ]
      _ ≤ M_c ^ (n + 1) * r_δ ^ (n + 1) := by
            have hcard_le : (visitedVertices γ).card ≤ n + 1 := by
              calc
                (visitedVertices γ).card
                    = ∑ _x ∈ visitedVertices γ, 1 := by simp
                _ ≤ ∑ x ∈ visitedVertices γ, occupationNum γ x :=
                    Finset.sum_le_sum fun x hx ↦
                      (occupationNum_pos_iff_mem_visitedVertices γ x).mpr hx
                _ = n + 1 := sum_occupationNum γ
            exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM1 hcard_le)
              (pow_nonneg hr_nonneg _)
      _ = (M_c * r_δ) ^ (n + 1) := (mul_pow M_c r_δ (n + 1)).symm
  have h1 : ‖continuedWalkCoeff q μ a b δ₀ ρ n ζ‖ ≤
      (Fintype.card (ClosedWalk q n) : ℝ) * (M_c * r_δ) ^ (n + 1) := by
    rw [continuedWalkCoeff_def, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    calc
      ‖∑ γ : ClosedWalk q n,
            ∏ x ∈ visitedVertices γ,
              continuedSingleSiteTransform μ a b δ₀ ρ (occupationNum γ x) ζ‖
          ≤ ∑ γ : ClosedWalk q n,
              ‖∏ x ∈ visitedVertices γ,
                continuedSingleSiteTransform μ a b δ₀ ρ (occupationNum γ x) ζ‖ :=
            norm_sum_le _ _
      _ ≤ ∑ _γ : ClosedWalk q n, (M_c * r_δ) ^ (n + 1) :=
            Finset.sum_le_sum fun γ _ ↦ hwalk γ
      _ = (Fintype.card (ClosedWalk q n) : ℝ) * (M_c * r_δ) ^ (n + 1) := by
            simp [Finset.sum_const, nsmul_eq_mul]
  refine ⟨h1, ?_⟩
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast card_closedWalk_le q n) (pow_nonneg hK0 (n + 1))

end ContinuedWalkCoefficients

/-! ### Holomorphic continuation of the scaled averaged diagonal resolvent (`thm:main-resolvent`) -/

section ContinuedResolvent

/-- The holomorphic continuation $F_\lambda(\zeta) = \sum_{n=0}^\infty \lambda^{-n-1} M_n(\zeta)$
of $\zeta \mapsto m_\lambda(\lambda\zeta)$ to $\Omega_\delta(I)$ (`\eqref{eq:F-lambda-def}`). -/
noncomputable def continuedAvgDiagResolvent (q : ℕ) (μ : Measure ℝ) (a b δ₀ : ℝ) (ρ : ℂ → ℂ)
    (lam : ℝ) (ζ : ℂ) : ℂ :=
  ∑' n : ℕ, ((lam : ℂ)⁻¹) ^ (n + 1) * continuedWalkCoeff q μ a b δ₀ ρ n ζ

/-- Definitional unfolding of `continuedAvgDiagResolvent`. -/
theorem continuedAvgDiagResolvent_def (q : ℕ) (μ : Measure ℝ) (a b δ₀ : ℝ) (ρ : ℂ → ℂ)
    (lam : ℝ) (ζ : ℂ) :
    continuedAvgDiagResolvent q μ a b δ₀ ρ lam ζ =
      ∑' n : ℕ, ((lam : ℂ)⁻¹) ^ (n + 1) * continuedWalkCoeff q μ a b δ₀ ρ n ζ :=
  rfl

/-- The $N$-th remainder $\widetilde{R}_{N,\lambda}(\zeta) = F_\lambda(\zeta) -
\sum_{n=0}^N \lambda^{-n-1} M_n(\zeta)$ in the scaled variable $\zeta$
(`\eqref{eq:main-resolvent-expansion-zeta}`, `\eqref{eq:Rtilde-def}`). -/
noncomputable def resolventRemainder (q : ℕ) (μ : Measure ℝ) (a b δ₀ : ℝ) (ρ : ℂ → ℂ)
    (N : ℕ) (lam : ℝ) (ζ : ℂ) : ℂ :=
  continuedAvgDiagResolvent q μ a b δ₀ ρ lam ζ -
    ∑ n ∈ Finset.range (N + 1), ((lam : ℂ)⁻¹) ^ (n + 1) * continuedWalkCoeff q μ a b δ₀ ρ n ζ

/-- Definitional unfolding of `resolventRemainder`. -/
theorem resolventRemainder_def (q : ℕ) (μ : Measure ℝ) (a b δ₀ : ℝ) (ρ : ℂ → ℂ)
    (N : ℕ) (lam : ℝ) (ζ : ℂ) :
    resolventRemainder q μ a b δ₀ ρ N lam ζ =
      continuedAvgDiagResolvent q μ a b δ₀ ρ lam ζ -
        ∑ n ∈ Finset.range (N + 1),
          ((lam : ℂ)⁻¹) ^ (n + 1) * continuedWalkCoeff q μ a b δ₀ ρ n ζ :=
  rfl

/-- Exact finite-order decomposition $F_\lambda(\zeta) = \sum_{n=0}^N \lambda^{-n-1} M_n(\zeta) +
\widetilde{R}_{N,\lambda}(\zeta)$. -/
theorem continuedAvgDiagResolvent_eq_sum_add_remainder (q : ℕ) (μ : Measure ℝ) (a b δ₀ : ℝ)
    (ρ : ℂ → ℂ) (N : ℕ) (lam : ℝ) (ζ : ℂ) :
    continuedAvgDiagResolvent q μ a b δ₀ ρ lam ζ =
      (∑ n ∈ Finset.range (N + 1),
        ((lam : ℂ)⁻¹) ^ (n + 1) * continuedWalkCoeff q μ a b δ₀ ρ n ζ) +
      resolventRemainder q μ a b δ₀ ρ N lam ζ := by
  rw [resolventRemainder_def, add_sub_cancel]

private lemma norm_series_term_le {μ : Measure ℝ} {a b δ₀ δ C_δ : ℝ} {ρ : ℂ → ℂ}
    (hδlt : δ < δ₀) (hC : ∀ k : ℕ, 1 ≤ k → ∀ ζ ∈ complexNbhd a b δ,
      ‖continuedSingleSiteTransform μ a b δ₀ ρ k ζ‖ ≤ C_δ * (δ₀ - δ)⁻¹ ^ k)
    (q : ℕ) {lam : ℝ} (hlam : 0 < lam) (n : ℕ) {ζ : ℂ} (hζ : ζ ∈ complexNbhd a b δ) :
    ‖((lam : ℂ)⁻¹) ^ (n + 1) * continuedWalkCoeff q μ a b δ₀ ρ n ζ‖ ≤
      (max 1 C_δ * (δ₀ - δ)⁻¹ / lam) *
        ((q + 1 : ℝ) * (max 1 C_δ * (δ₀ - δ)⁻¹) / lam) ^ n := by
  set K_δ : ℝ := max 1 C_δ * (δ₀ - δ)⁻¹
  set Q_δ : ℝ := (q + 1 : ℝ) * K_δ
  have hK0 : 0 ≤ K_δ := mul_nonneg (zero_le_one.trans (le_max_left 1 C_δ))
    (inv_nonneg.mpr (sub_pos.mpr hδlt).le)
  have hMn := (norm_continuedWalkCoeff_le hδlt hC q n hζ).1.trans
    (norm_continuedWalkCoeff_le hδlt hC q n hζ).2
  have hnorm_lam : ‖((lam : ℂ)⁻¹) ^ (n + 1)‖ = lam⁻¹ ^ (n + 1) := by
    rw [norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam]
  rw [norm_mul, hnorm_lam]
  calc
    lam⁻¹ ^ (n + 1) * ‖continuedWalkCoeff q μ a b δ₀ ρ n ζ‖
        ≤ lam⁻¹ ^ (n + 1) * ((q + 1 : ℝ) ^ n * K_δ ^ (n + 1)) :=
          mul_le_mul_of_nonneg_left hMn (pow_nonneg (inv_nonneg.mpr hlam.le) _)
    _ = (K_δ / lam) * (Q_δ / lam) ^ n := by
          simp only [Q_δ, div_eq_mul_inv, pow_succ, mul_pow]
          ring

/-- Uniform convergence of the strong-disorder series $\sum_{n=0}^\infty \lambda^{-n-1} M_n(\zeta)$
on $\Omega_\delta(I)$ for $\lambda \ge 2 Q_\delta$ (`\eqref{eq:uniform-series-bound}`). -/
theorem tendstoUniformlyOn_continuedAvgDiagResolvent {μ : Measure ℝ} {a b δ₀ δ C_δ : ℝ}
    {ρ : ℂ → ℂ} (hδlt : δ < δ₀)
    (hC : ∀ k : ℕ, 1 ≤ k → ∀ ζ ∈ complexNbhd a b δ,
      ‖continuedSingleSiteTransform μ a b δ₀ ρ k ζ‖ ≤ C_δ * (δ₀ - δ)⁻¹ ^ k)
    (q : ℕ) {lam : ℝ}
    (hlam : 2 * ((q + 1 : ℝ) * (max 1 C_δ * (δ₀ - δ)⁻¹)) < lam) :
    TendstoUniformlyOn
      (fun N : ℕ ↦ fun ζ : ℂ ↦ ∑ n ∈ Finset.range N,
        ((lam : ℂ)⁻¹) ^ (n + 1) * continuedWalkCoeff q μ a b δ₀ ρ n ζ)
      (continuedAvgDiagResolvent q μ a b δ₀ ρ lam) atTop (complexNbhd a b δ) := by
  set K_δ : ℝ := max 1 C_δ * (δ₀ - δ)⁻¹
  set Q_δ : ℝ := (q + 1 : ℝ) * K_δ
  have hK0 : 0 ≤ K_δ := mul_nonneg (zero_le_one.trans (le_max_left 1 C_δ))
    (inv_nonneg.mpr (sub_pos.mpr hδlt).le)
  have hQ0 : 0 ≤ Q_δ := mul_nonneg (by positivity) hK0
  have hlam_pos : 0 < lam := by linarith
  have hratio_nonneg : 0 ≤ Q_δ / lam := div_nonneg hQ0 hlam_pos.le
  have hratio_lt : Q_δ / lam < 1 := by
    rw [div_lt_one hlam_pos]
    linarith
  have hsum_majorant : Summable (fun n : ℕ ↦ (K_δ / lam) * (Q_δ / lam) ^ n) :=
    (summable_geometric_of_lt_one hratio_nonneg hratio_lt).mul_left (K_δ / lam)
  exact tendstoUniformlyOn_tsum_nat hsum_majorant fun n ζ hζ ↦
    norm_series_term_le hδlt hC q hlam_pos n hζ

/-- Holomorphicity of $F_\lambda(\zeta)$ on $\Omega_\delta(I)$ (`\eqref{eq:F-lambda-def}`). -/
theorem differentiableOn_continuedAvgDiagResolvent {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a b δ₀ δ C_δ : ℝ} {ρ : ℂ → ℂ} (hρ : HasLocalAnalyticDensity μ a b δ₀ ρ)
    (hδlt : δ < δ₀)
    (hC : ∀ k : ℕ, 1 ≤ k → ∀ ζ ∈ complexNbhd a b δ,
      ‖continuedSingleSiteTransform μ a b δ₀ ρ k ζ‖ ≤ C_δ * (δ₀ - δ)⁻¹ ^ k)
    (q : ℕ) {lam : ℝ}
    (hlam : 2 * ((q + 1 : ℝ) * (max 1 C_δ * (δ₀ - δ)⁻¹)) < lam) :
    DifferentiableOn ℂ (continuedAvgDiagResolvent q μ a b δ₀ ρ lam) (complexNbhd a b δ) := by
  refine (tendstoUniformlyOn_continuedAvgDiagResolvent hδlt hC q hlam).differentiableOn
    (Filter.Eventually.of_forall fun N ↦ ?_) (isOpen_complexNbhd a b δ)
  refine differentiableOn_finset_sum_complex (Finset.range N) fun n _ ↦ ?_
  exact (differentiableOn_const _).mul (differentiableOn_continuedWalkCoeff hρ hδlt q n)

/-- Identity-theorem identification: for $\lambda > \max\{2 Q_\delta, 2(q+1)/\delta\}$,
$F_\lambda(\zeta) = m_\lambda(\lambda\zeta)$ for every $\zeta \in \Omega_\delta(I) \cap
\mathbb{C}_+$. -/
theorem continuedAvgDiagResolvent_eq_of_im_pos {q : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ω : BetheVertex q → Ω → ℝ} {μ : Measure ℝ}
    {hω_bdd : ∃ B : ℝ, ∀ x ω₀, |ω x ω₀| ≤ B} (hω : IsBetheIIDPotential q P ω μ hω_bdd)
    {a b δ₀ δ C_δ : ℝ} {ρ : ℂ → ℂ} (hρ : HasLocalAnalyticDensity μ a b δ₀ ρ)
    (hδ : 0 < δ) (hδlt : δ < δ₀)
    (hC : ∀ k : ℕ, 1 ≤ k → ∀ ζ ∈ complexNbhd a b δ,
      ‖continuedSingleSiteTransform μ a b δ₀ ρ k ζ‖ ≤ C_δ * (δ₀ - δ)⁻¹ ^ k)
    {lam : ℝ} (hlamQ : 2 * ((q + 1 : ℝ) * (max 1 C_δ * (δ₀ - δ)⁻¹)) < lam)
    (hlamδ : 2 * (q + 1 : ℝ) / δ < lam)
    {ζ : ℂ} (hζ_nbhd : ζ ∈ complexNbhd a b δ) (hζ_im : 0 < ζ.im) :
    continuedAvgDiagResolvent q μ a b δ₀ ρ lam ζ =
      avgDiagResolvent q P ω hω_bdd lam ((lam : ℂ) * ζ) := by
  have := hω.isProbabilityMeasure_law
  have hlam_pos : 0 < lam := by
    have : 0 < 2 * (q + 1 : ℝ) / δ := by positivity
    linarith
  let Upos : Set ℂ := complexNbhd a b δ ∩ {w : ℂ | 0 < w.im}
  have hUpos_open : IsOpen Upos :=
    (isOpen_complexNbhd a b δ).inter (isOpen_lt continuous_const Complex.continuous_im)
  have hUpos_conn : IsConnected Upos :=
    isConnected_complexNbhd_inter_upperHalfPlane hρ.hab hδ
  have hF_holo : DifferentiableOn ℂ (continuedAvgDiagResolvent q μ a b δ₀ ρ lam) Upos :=
    (differentiableOn_continuedAvgDiagResolvent hρ hδlt hC q hlamQ).mono inter_subset_left
  have hm_holo : DifferentiableOn ℂ
      (fun w : ℂ ↦ avgDiagResolvent q P ω hω_bdd lam ((lam : ℂ) * w)) Upos := by
    intro w hw
    have hw_im : 0 < ((lam : ℂ) * w).im := by
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      exact mul_pos hlam_pos hw.2
    have hdiff_m : DifferentiableAt ℂ (avgDiagResolvent q P ω hω_bdd lam) ((lam : ℂ) * w) :=
      (differentiableOn_avgDiagResolvent q P ω hω.measurable_coord hω_bdd lam).differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hw_im)
    have hdiff_mul : DifferentiableAt ℂ (fun u : ℂ ↦ (lam : ℂ) * u) w := by fun_prop
    exact (hdiff_m.comp w hdiff_mul).differentiableWithinAt
  have hratio_lt : (q + 1 : ℝ) / lam < δ / 2 := by
    rw [div_lt_div_iff₀ hlam_pos zero_lt_two]
    have h1 : 2 * (q + 1 : ℝ) < lam * δ := (div_lt_iff₀ hδ).mp hlamδ
    linarith
  let x₀ : ℝ := (a + b) / 2
  let y₀ : ℝ := ((q + 1 : ℝ) / lam + δ) / 2
  let ζ₀ : ℂ := (x₀ : ℂ) + (y₀ : ℂ) * Complex.I
  have hx₀ : x₀ ∈ Ioo a b := ⟨by dsimp [x₀]; linarith [hρ.hab], by dsimp [x₀]; linarith [hρ.hab]⟩
  have hy₀_gt : (q + 1 : ℝ) / lam < y₀ := by
    have : (q + 1 : ℝ) / lam < δ := by linarith
    dsimp [y₀]; linarith
  have hy₀_lt : y₀ < δ := by
    have : (q + 1 : ℝ) / lam < δ := by linarith
    dsimp [y₀]; linarith
  have hy₀_pos : 0 < y₀ := lt_of_le_of_lt (by positivity) hy₀_gt
  have hζ₀_nbhd : ζ₀ ∈ complexNbhd a b δ := by
    rw [mem_complexNbhd_iff hρ.hab]
    refine ⟨x₀, hx₀, ?_⟩
    have hsub : ζ₀ - (x₀ : ℂ) = ((y₀ : ℂ) * Complex.I) := by simp [ζ₀]
    rw [dist_eq_norm, hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy₀_pos,
      Complex.norm_I, mul_one]
    exact hy₀_lt
  have hζ₀_im : 0 < ζ₀.im := by simp [ζ₀, hy₀_pos]
  have hζ₀_mem : ζ₀ ∈ Upos := ⟨hζ₀_nbhd, hζ₀_im⟩
  let V : Set ℂ := {w : ℂ | (q + 1 : ℝ) / lam < w.im}
  have hV_open : IsOpen V := isOpen_lt continuous_const Complex.continuous_im
  have hV_mem : V ∈ 𝓝 ζ₀ := by
    refine hV_open.mem_nhds ?_
    change (q + 1 : ℝ) / lam < ζ₀.im
    simpa [ζ₀] using hy₀_gt
  have hev_eq : continuedAvgDiagResolvent q μ a b δ₀ ρ lam =ᶠ[𝓝 ζ₀]
      fun w : ℂ ↦ avgDiagResolvent q P ω hω_bdd lam ((lam : ℂ) * w) := by
    filter_upwards [hV_mem] with w hw
    have hw_gt : (q + 1 : ℝ) / lam < w.im := hw
    have hw_pos : 0 < w.im := lt_of_le_of_lt (by positivity) hw_gt
    rw [avgDiagResolvent_eq_tsum_walkCoeff hω hlam_pos hw_gt,
      continuedAvgDiagResolvent_def]
    refine tsum_congr fun n ↦ ?_
    rw [continuedWalkCoeff_eq_of_im_pos hρ q n hw_pos, ← inv_pow]
  exact (hF_holo.analyticOnNhd hUpos_open).eqOn_of_preconnected_of_eventuallyEq
    (hm_holo.analyticOnNhd hUpos_open) hUpos_conn.isPreconnected hζ₀_mem hev_eq
    ⟨hζ_nbhd, hζ_im⟩

/-- Uniform remainder bound on $\Omega_\delta(I)$ (`\eqref{eq:Rtilde-bound}`):
$$\|\widetilde{R}_{N,\lambda}(\zeta)\| \le 2 K_\delta Q_\delta^{N + 1} \lambda^{-N - 2}.$$ -/
theorem norm_resolventRemainder_le {μ : Measure ℝ} {a b δ₀ δ C_δ : ℝ} {ρ : ℂ → ℂ}
    (hδlt : δ < δ₀)
    (hC : ∀ k : ℕ, 1 ≤ k → ∀ ζ ∈ complexNbhd a b δ,
      ‖continuedSingleSiteTransform μ a b δ₀ ρ k ζ‖ ≤ C_δ * (δ₀ - δ)⁻¹ ^ k)
    (q N : ℕ) {lam : ℝ}
    (hlam : 2 * ((q + 1 : ℝ) * (max 1 C_δ * (δ₀ - δ)⁻¹)) < lam)
    {ζ : ℂ} (hζ : ζ ∈ complexNbhd a b δ) :
    ‖resolventRemainder q μ a b δ₀ ρ N lam ζ‖ ≤
      (2 * (max 1 C_δ * (δ₀ - δ)⁻¹) *
        ((q + 1 : ℝ) * (max 1 C_δ * (δ₀ - δ)⁻¹)) ^ (N + 1)) * lam⁻¹ ^ (N + 2) := by
  set K_δ : ℝ := max 1 C_δ * (δ₀ - δ)⁻¹
  set Q_δ : ℝ := (q + 1 : ℝ) * K_δ
  have hK0 : 0 ≤ K_δ := mul_nonneg (zero_le_one.trans (le_max_left 1 C_δ))
    (inv_nonneg.mpr (sub_pos.mpr hδlt).le)
  have hQ0 : 0 ≤ Q_δ := mul_nonneg (by positivity) hK0
  have hlam_pos : 0 < lam := by linarith
  have hratio_nonneg : 0 ≤ Q_δ / lam := div_nonneg hQ0 hlam_pos.le
  have hratio_half : Q_δ / lam ≤ (1 / 2 : ℝ) := by
    rw [div_le_iff₀ hlam_pos]
    linarith
  have hratio_lt : Q_δ / lam < 1 := lt_of_le_of_lt hratio_half (by norm_num)
  have hsum_maj : Summable (fun n : ℕ ↦ (K_δ / lam) * (Q_δ / lam) ^ n) :=
    (summable_geometric_of_lt_one hratio_nonneg hratio_lt).mul_left (K_δ / lam)
  have hsum_series : Summable (fun n : ℕ ↦
      ((lam : ℂ)⁻¹) ^ (n + 1) * continuedWalkCoeff q μ a b δ₀ ρ n ζ) :=
    Summable.of_norm_bounded hsum_maj fun n ↦ norm_series_term_le hδlt hC q hlam_pos n hζ
  have hrem_tsum : resolventRemainder q μ a b δ₀ ρ N lam ζ =
      ∑' k : ℕ, ((lam : ℂ)⁻¹) ^ (k + (N + 1) + 1) *
        continuedWalkCoeff q μ a b δ₀ ρ (k + (N + 1)) ζ := by
    rw [resolventRemainder_def, continuedAvgDiagResolvent_def,
      ← hsum_series.sum_add_tsum_nat_add (N + 1), add_sub_cancel_left]
  have htail_maj : Summable (fun k : ℕ ↦ (K_δ / lam) * (Q_δ / lam) ^ (k + (N + 1))) :=
    (summable_nat_add_iff (N + 1)).mpr hsum_maj
  rw [hrem_tsum]
  calc
    ‖∑' k : ℕ, ((lam : ℂ)⁻¹) ^ (k + (N + 1) + 1) *
          continuedWalkCoeff q μ a b δ₀ ρ (k + (N + 1)) ζ‖
        ≤ ∑' k : ℕ, ‖((lam : ℂ)⁻¹) ^ (k + (N + 1) + 1) *
            continuedWalkCoeff q μ a b δ₀ ρ (k + (N + 1)) ζ‖ :=
          norm_tsum_le_tsum_norm ((summable_nat_add_iff (N + 1)).mpr hsum_series.norm)
    _ ≤ ∑' k : ℕ, (K_δ / lam) * (Q_δ / lam) ^ (k + (N + 1)) :=
          Summable.tsum_le_tsum (fun k ↦ norm_series_term_le hδlt hC q hlam_pos (k + (N + 1)) hζ)
            ((summable_nat_add_iff (N + 1)).mpr hsum_series.norm) htail_maj
    _ = ((K_δ / lam) * (Q_δ / lam) ^ (N + 1)) * ∑' k : ℕ, (Q_δ / lam) ^ k := by
          have hrew : (fun k : ℕ ↦ (K_δ / lam) * (Q_δ / lam) ^ (k + (N + 1))) =
              fun k : ℕ ↦ ((K_δ / lam) * (Q_δ / lam) ^ (N + 1)) * (Q_δ / lam) ^ k := by
            ext k; rw [pow_add]; ring
          rw [hrew, tsum_mul_left]
    _ = ((K_δ / lam) * (Q_δ / lam) ^ (N + 1)) * (1 - Q_δ / lam)⁻¹ := by
          rw [tsum_geometric_of_lt_one hratio_nonneg hratio_lt]
    _ ≤ ((K_δ / lam) * (Q_δ / lam) ^ (N + 1)) * 2 := by
          have hinv2 : (1 - Q_δ / lam)⁻¹ ≤ 2 := by
            rw [inv_le_comm₀ (by linarith) zero_lt_two]
            linarith
          exact mul_le_mul_of_nonneg_left hinv2 (by positivity)
    _ = (2 * K_δ * Q_δ ^ (N + 1)) * lam⁻¹ ^ (N + 2) := by
          have hpow : lam⁻¹ ^ (N + 2) = lam⁻¹ * lam⁻¹ ^ (N + 1) := by ring
          rw [hpow, div_eq_mul_inv, div_eq_mul_inv, mul_pow]
          ring

/-- **Main Resolvent Theorem (`\label{thm:main-resolvent}`, scaled variable $\zeta$)**:
under the local analyticity assumption on $\rho$, for any $0 < \delta < \delta_0$ there exist
$\lambda_0 > 0$ and functions $M_n$ ($n \ge 0$) holomorphic on $\Omega_\delta(I)$ such that for
every $\lambda \ge \lambda_0$, $\zeta \mapsto m_\lambda(\lambda\zeta)$ extends holomorphically
from $\mathbb{C}_+$ to $\Omega_\delta(I)$, the series $\sum_{n=0}^\infty \lambda^{-n-1} M_n(\zeta)$
converges uniformly on $\Omega_\delta(I)$ to this continuation, and for every $N \ge 0$ there is
$C_{N,\delta} > 0$ with uniform remainder bound
$\|\widetilde{R}_{N,\lambda}(\zeta)\| \le C_{N,\delta} \lambda^{-N-2}$. -/
theorem exists_holomorphic_continuation_avgDiagResolvent
    {q : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ω : BetheVertex q → Ω → ℝ} {μ : Measure ℝ} {hω_bdd : ∃ B : ℝ, ∀ x ω₀, |ω x ω₀| ≤ B}
    (hω : IsBetheIIDPotential q P ω μ hω_bdd)
    {a b δ₀ δ : ℝ} {ρ : ℂ → ℂ} (hρ : HasLocalAnalyticDensity μ a b δ₀ ρ)
    (hδ : 0 < δ) (hδlt : δ < δ₀) :
    ∃ (lam₀ : ℝ) (M : ℕ → ℂ → ℂ) (F : ℝ → ℂ → ℂ),
      0 < lam₀ ∧
      (∀ n, DifferentiableOn ℂ (M n) (complexNbhd a b δ)) ∧
      (∀ n ζ, M n ζ = (-1 : ℂ) ^ n * ∑ γ : ClosedWalk q n,
        ∏ x ∈ visitedVertices γ, continuedSingleSiteTransform μ a b δ₀ ρ (occupationNum γ x) ζ) ∧
      (∀ n, Odd n → ∀ ζ, M n ζ = 0) ∧
      (∀ ζ, M 0 ζ = continuedSingleSiteTransform μ a b δ₀ ρ 1 ζ) ∧
      (∀ lam ≥ lam₀, DifferentiableOn ℂ (F lam) (complexNbhd a b δ)) ∧
      (∀ lam ≥ lam₀, ∀ ζ ∈ complexNbhd a b δ, 0 < ζ.im →
        F lam ζ = avgDiagResolvent q P ω hω_bdd lam ((lam : ℂ) * ζ)) ∧
      (∀ lam ≥ lam₀, TendstoUniformlyOn
        (fun N : ℕ ↦ fun ζ : ℂ ↦ ∑ n ∈ Finset.range N, ((lam : ℂ)⁻¹) ^ (n + 1) * M n ζ)
        (F lam) atTop (complexNbhd a b δ)) ∧
      (∀ N : ℕ, ∃ C_Nδ : ℝ, 0 < C_Nδ ∧ ∀ lam ≥ lam₀, ∀ ζ ∈ complexNbhd a b δ,
        ‖F lam ζ - ∑ n ∈ Finset.range (N + 1), ((lam : ℂ)⁻¹) ^ (n + 1) * M n ζ‖ ≤
          C_Nδ * lam⁻¹ ^ (N + 2)) := by
  have := hω.isProbabilityMeasure_law
  obtain ⟨C_δ, hC_pos, hC⟩ := exists_bound_continuedSingleSiteTransform hρ hδlt
  set K_δ : ℝ := max 1 C_δ * (δ₀ - δ)⁻¹
  set Q_δ : ℝ := (q + 1 : ℝ) * K_δ
  set lam₀ : ℝ := max (2 * Q_δ + 1) (2 * (q + 1 : ℝ) / δ + 1)
  have hK_pos : 0 < K_δ := mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 C_δ))
    (inv_pos.mpr (sub_pos.mpr hδlt))
  have hQ_pos : 0 < Q_δ := mul_pos (by positivity) hK_pos
  have hlam₀_pos : 0 < lam₀ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hlam₀_Q : ∀ lam ≥ lam₀, 2 * Q_δ < lam := fun lam hlam ↦ by
    have : 2 * Q_δ + 1 ≤ lam := (le_max_left _ _).trans hlam
    linarith
  have hlam₀_δ : ∀ lam ≥ lam₀, 2 * (q + 1 : ℝ) / δ < lam := fun lam hlam ↦ by
    have : 2 * (q + 1 : ℝ) / δ + 1 ≤ lam := (le_max_right _ _).trans hlam
    linarith
  refine ⟨lam₀, continuedWalkCoeff q μ a b δ₀ ρ, continuedAvgDiagResolvent q μ a b δ₀ ρ,
    hlam₀_pos,
    fun n ↦ differentiableOn_continuedWalkCoeff hρ hδlt q n,
    fun n ζ ↦ continuedWalkCoeff_def q μ a b δ₀ ρ n ζ,
    fun n hn ζ ↦ continuedWalkCoeff_of_odd q μ a b δ₀ ρ hn ζ,
    fun ζ ↦ continuedWalkCoeff_zero q μ a b δ₀ ρ ζ,
    fun lam hlam ↦ differentiableOn_continuedAvgDiagResolvent hρ hδlt hC q (hlam₀_Q lam hlam),
    fun lam hlam ζ hζ hζim ↦
      continuedAvgDiagResolvent_eq_of_im_pos hω hρ hδ hδlt hC (hlam₀_Q lam hlam)
        (hlam₀_δ lam hlam) hζ hζim,
    fun lam hlam ↦ tendstoUniformlyOn_continuedAvgDiagResolvent hδlt hC q (hlam₀_Q lam hlam),
    fun N ↦ ⟨2 * K_δ * Q_δ ^ (N + 1), by positivity, fun lam hlam ζ hζ ↦
      norm_resolventRemainder_le hδlt hC q N (hlam₀_Q lam hlam) hζ⟩⟩

/-- Unscaled form of Theorem 2.1 (`\eqref{eq:main-resolvent-expansion}` and
`\eqref{eq:main-resolvent-remainder}`): for $z / \lambda \in \Omega_\delta(I)$ and
$\lambda \ge \lambda_0$,
$$F_\lambda(z / \lambda) = \sum_{n=0}^N \lambda^{-n-1} M_n(z / \lambda) + R_{N,\lambda}(z)$$
with $\|R_{N,\lambda}(z)\| \le C_{N,\delta} \lambda^{-N-2}$. -/
theorem exists_holomorphic_continuation_avgDiagResolvent_unscaled
    {q : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ω : BetheVertex q → Ω → ℝ} {μ : Measure ℝ} {hω_bdd : ∃ B : ℝ, ∀ x ω₀, |ω x ω₀| ≤ B}
    (hω : IsBetheIIDPotential q P ω μ hω_bdd)
    {a b δ₀ δ : ℝ} {ρ : ℂ → ℂ} (hρ : HasLocalAnalyticDensity μ a b δ₀ ρ)
    (hδ : 0 < δ) (hδlt : δ < δ₀) (N : ℕ) :
    ∃ (lam₀ C_Nδ : ℝ) (M : ℕ → ℂ → ℂ) (F : ℝ → ℂ → ℂ) (R : ℝ → ℂ → ℂ),
      0 < lam₀ ∧ 0 < C_Nδ ∧
      ∀ lam ≥ lam₀, ∀ z : ℂ, z / (lam : ℂ) ∈ complexNbhd a b δ →
        F lam (z / (lam : ℂ)) =
          (∑ n ∈ Finset.range (N + 1), ((lam : ℂ)⁻¹) ^ (n + 1) * M n (z / (lam : ℂ))) +
            R lam z ∧
        ‖R lam z‖ ≤ C_Nδ * lam⁻¹ ^ (N + 2) := by
  obtain ⟨lam₀, M, F, hlam₀, _, _, _, _, _, _, _, hrem⟩ :=
    exists_holomorphic_continuation_avgDiagResolvent hω hρ hδ hδlt
  obtain ⟨C_Nδ, hC_Nδ, hbound⟩ := hrem N
  refine ⟨lam₀, C_Nδ, M, F, fun lam z ↦ F lam (z / (lam : ℂ)) -
    ∑ n ∈ Finset.range (N + 1), ((lam : ℂ)⁻¹) ^ (n + 1) * M n (z / (lam : ℂ)),
    hlam₀, hC_Nδ, fun lam hlam z hz ↦ ⟨by ring, hbound lam hlam (z / (lam : ℂ)) hz⟩⟩

end ContinuedResolvent

/-! ### Stieltjes inversion, real-analyticity, and density of states expansion (`thm:main-dos`) -/

section DensityOfStatesExpansion

/-- The root-averaged density of states
$n_\lambda(E) = \pi^{-1} \mathrm{Im}\, F_\lambda(E / \lambda)$ on the scaled energy window
$\lambda I$ (`\eqref{eq:density-boundary}`). -/
noncomputable def dosDensity (q : ℕ) (μ : Measure ℝ) (a b δ₀ : ℝ) (ρ : ℂ → ℂ)
    (lam E : ℝ) : ℝ :=
  Real.pi⁻¹ * (continuedAvgDiagResolvent q μ a b δ₀ ρ lam ((E : ℂ) / (lam : ℂ))).im

/-- Definitional unfolding of `dosDensity`. -/
theorem dosDensity_def (q : ℕ) (μ : Measure ℝ) (a b δ₀ : ℝ) (ρ : ℂ → ℂ) (lam E : ℝ) :
    dosDensity q μ a b δ₀ ρ lam E =
      Real.pi⁻¹ * (continuedAvgDiagResolvent q μ a b δ₀ ρ lam ((E : ℂ) / (lam : ℂ))).im :=
  rfl

/-- The $n$-th expansion coefficient $a_n(\xi) = \pi^{-1} \mathrm{Im}\, M_n(\xi)$ for the
density of states (`\eqref{eq:an-def}`). -/
noncomputable def dosExpansionCoeff (q : ℕ) (μ : Measure ℝ) (a b δ₀ : ℝ) (ρ : ℂ → ℂ)
    (n : ℕ) (ξ : ℝ) : ℝ :=
  Real.pi⁻¹ * (continuedWalkCoeff q μ a b δ₀ ρ n (ξ : ℂ)).im

/-- Definitional unfolding of `dosExpansionCoeff`. -/
theorem dosExpansionCoeff_def (q : ℕ) (μ : Measure ℝ) (a b δ₀ : ℝ) (ρ : ℂ → ℂ)
    (n : ℕ) (ξ : ℝ) :
    dosExpansionCoeff q μ a b δ₀ ρ n ξ =
      Real.pi⁻¹ * (continuedWalkCoeff q μ a b δ₀ ρ n (ξ : ℂ)).im :=
  rfl

/-- The $N$-th remainder
$r_{N,\lambda}(\xi) = \pi^{-1} \mathrm{Im}\, \widetilde{R}_{N,\lambda}(\xi)$ in the density of
states expansion (`\eqref{eq:main-dos-expansion}`). -/
noncomputable def dosRemainder (q : ℕ) (μ : Measure ℝ) (a b δ₀ : ℝ) (ρ : ℂ → ℂ)
    (N : ℕ) (lam ξ : ℝ) : ℝ :=
  Real.pi⁻¹ * (resolventRemainder q μ a b δ₀ ρ N lam (ξ : ℂ)).im

/-- Definitional unfolding of `dosRemainder`. -/
theorem dosRemainder_def (q : ℕ) (μ : Measure ℝ) (a b δ₀ : ℝ) (ρ : ℂ → ℂ)
    (N : ℕ) (lam ξ : ℝ) :
    dosRemainder q μ a b δ₀ ρ N lam ξ =
      Real.pi⁻¹ * (resolventRemainder q μ a b δ₀ ρ N lam (ξ : ℂ)).im :=
  rfl

/-- Every odd coefficient $a_n(\xi)$ of the density of states vanishes identically. -/
theorem dosExpansionCoeff_of_odd (q : ℕ) (μ : Measure ℝ) (a b δ₀ : ℝ) (ρ : ℂ → ℂ)
    {n : ℕ} (hn : Odd n) (ξ : ℝ) :
    dosExpansionCoeff q μ a b δ₀ ρ n ξ = 0 := by
  rw [dosExpansionCoeff_def, continuedWalkCoeff_of_odd q μ a b δ₀ ρ hn (ξ : ℂ), Complex.zero_im,
    mul_zero]

/-- Exact finite-order expansion of $n_\lambda(\lambda\xi)$ for $\xi \in \mathbb{R}$ and
$\lambda \ne 0$ (`\eqref{eq:main-dos-expansion}`). -/
theorem dosDensity_mul_eq_sum_add_remainder (q : ℕ) (μ : Measure ℝ) (a b δ₀ : ℝ) (ρ : ℂ → ℂ)
    (N : ℕ) {lam : ℝ} (hlam : lam ≠ 0) (ξ : ℝ) :
    dosDensity q μ a b δ₀ ρ lam (lam * ξ) =
      (∑ n ∈ Finset.range (N + 1), lam⁻¹ ^ (n + 1) * dosExpansionCoeff q μ a b δ₀ ρ n ξ) +
        dosRemainder q μ a b δ₀ ρ N lam ξ := by
  have hdiv : (((lam * ξ : ℝ) : ℂ) / (lam : ℂ)) = (ξ : ℂ) := by
    push_cast
    exact mul_div_cancel_left₀ (ξ : ℂ) (Complex.ofReal_ne_zero.mpr hlam)
  rw [dosDensity_def, hdiv,
    continuedAvgDiagResolvent_eq_sum_add_remainder q μ a b δ₀ ρ N lam (ξ : ℂ),
    Complex.add_im, mul_add, Complex.im_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hpow : (((lam : ℂ)⁻¹) ^ (n + 1)) = ((lam⁻¹ ^ (n + 1) : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow, Complex.ofReal_inv]
  rw [hpow, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    dosExpansionCoeff_def]
  ring

/-- Uniform bound $|r_{N,\lambda}(\xi)| \le \pi^{-1} C_{N,\delta} \lambda^{-N-2}$ for $\xi \in I$
(`\eqref{eq:rn-bound}`). -/
theorem abs_dosRemainder_le {μ : Measure ℝ} {a b δ₀ δ C_δ : ℝ} {ρ : ℂ → ℂ}
    (hab : a < b) (hδ : 0 < δ) (hδlt : δ < δ₀)
    (hC : ∀ k : ℕ, 1 ≤ k → ∀ ζ ∈ complexNbhd a b δ,
      ‖continuedSingleSiteTransform μ a b δ₀ ρ k ζ‖ ≤ C_δ * (δ₀ - δ)⁻¹ ^ k)
    (q N : ℕ) {lam : ℝ}
    (hlam : 2 * ((q + 1 : ℝ) * (max 1 C_δ * (δ₀ - δ)⁻¹)) < lam)
    {ξ : ℝ} (hξ : ξ ∈ Ioo a b) :
    |dosRemainder q μ a b δ₀ ρ N lam ξ| ≤
      Real.pi⁻¹ * (2 * (max 1 C_δ * (δ₀ - δ)⁻¹) *
        ((q + 1 : ℝ) * (max 1 C_δ * (δ₀ - δ)⁻¹)) ^ (N + 1)) * lam⁻¹ ^ (N + 2) := by
  have hξ_nbhd : (ξ : ℂ) ∈ complexNbhd a b δ :=
    mem_complexNbhd_of_mem_Isharp hab hδ ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
  rw [dosRemainder_def, abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos)]
  calc
    Real.pi⁻¹ * |(resolventRemainder q μ a b δ₀ ρ N lam (ξ : ℂ)).im|
        ≤ Real.pi⁻¹ * ‖resolventRemainder q μ a b δ₀ ρ N lam (ξ : ℂ)‖ :=
          mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (inv_nonneg.mpr Real.pi_pos.le)
    _ ≤ Real.pi⁻¹ * ((2 * (max 1 C_δ * (δ₀ - δ)⁻¹) *
            ((q + 1 : ℝ) * (max 1 C_δ * (δ₀ - δ)⁻¹)) ^ (N + 1)) * lam⁻¹ ^ (N + 2)) :=
          mul_le_mul_of_nonneg_left (norm_resolventRemainder_le hδlt hC q N hlam hξ_nbhd)
            (inv_nonneg.mpr Real.pi_pos.le)
    _ = Real.pi⁻¹ * (2 * (max 1 C_δ * (δ₀ - δ)⁻¹) *
          ((q + 1 : ℝ) * (max 1 C_δ * (δ₀ - δ)⁻¹)) ^ (N + 1)) * lam⁻¹ ^ (N + 2) := by
          ring

/-- Real analyticity of $n_\lambda(E)$ on $\lambda I = (\lambda a, \lambda b)$. -/
theorem analyticOnNhd_dosDensity {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a b δ₀ δ C_δ : ℝ} {ρ : ℂ → ℂ} (hρ : HasLocalAnalyticDensity μ a b δ₀ ρ)
    (hδ : 0 < δ) (hδlt : δ < δ₀)
    (hC : ∀ k : ℕ, 1 ≤ k → ∀ ζ ∈ complexNbhd a b δ,
      ‖continuedSingleSiteTransform μ a b δ₀ ρ k ζ‖ ≤ C_δ * (δ₀ - δ)⁻¹ ^ k)
    (q : ℕ) {lam : ℝ}
    (hlam : 2 * ((q + 1 : ℝ) * (max 1 C_δ * (δ₀ - δ)⁻¹)) < lam) :
    AnalyticOnNhd ℝ (dosDensity q μ a b δ₀ ρ lam) (Ioo (lam * a) (lam * b)) := by
  have hlam_pos : 0 < lam := by
    have : 0 ≤ 2 * ((q + 1 : ℝ) * (max 1 C_δ * (δ₀ - δ)⁻¹)) := by
      have : 0 ≤ max 1 C_δ * (δ₀ - δ)⁻¹ :=
        mul_nonneg (zero_le_one.trans (le_max_left 1 C_δ)) (inv_nonneg.mpr (sub_pos.mpr hδlt).le)
      positivity
    linarith
  have hF_an : AnalyticOnNhd ℂ (continuedAvgDiagResolvent q μ a b δ₀ ρ lam) (complexNbhd a b δ) :=
    (differentiableOn_continuedAvgDiagResolvent hρ hδlt hC q hlam).analyticOnNhd
      (isOpen_complexNbhd a b δ)
  intro E hE
  have hE_div : E / lam ∈ Ioo a b :=
    ⟨(lt_div_iff₀' hlam_pos).mpr hE.1, (div_lt_iff₀' hlam_pos).mpr hE.2⟩
  have hE_nbhd : ((E : ℂ) / (lam : ℂ)) ∈ complexNbhd a b δ := by
    have heq : ((E : ℂ) / (lam : ℂ)) = (((E / lam : ℝ) : ℂ)) := by push_cast; rfl
    rw [heq]
    exact mem_complexNbhd_of_mem_Isharp hρ.hab hδ
      ⟨by linarith [hE_div.1], by linarith [hE_div.2]⟩
  have h1 : AnalyticAt ℝ (continuedAvgDiagResolvent q μ a b δ₀ ρ lam) ((E : ℂ) / (lam : ℂ)) :=
    (hF_an ((E : ℂ) / (lam : ℂ)) hE_nbhd).restrictScalars
  have h2 : AnalyticAt ℝ (fun t : ℝ ↦ (t : ℂ) / (lam : ℂ)) E := by
    have hmap : (fun t : ℝ ↦ (t : ℂ) / (lam : ℂ)) =
        fun t : ℝ ↦ ((lam⁻¹ : ℝ) • Complex.ofRealCLM) t := by
      ext t
      simp [div_eq_inv_mul, Complex.real_smul]
    rw [hmap]
    exact (((lam⁻¹ : ℝ) • Complex.ofRealCLM).analyticAt E)
  have h3 : AnalyticAt ℝ
      (fun t : ℝ ↦
        Real.pi⁻¹ * (continuedAvgDiagResolvent q μ a b δ₀ ρ lam ((t : ℂ) / (lam : ℂ))).im)
      E := by
    have hmap : (fun t : ℝ ↦ Real.pi⁻¹ *
          (continuedAvgDiagResolvent q μ a b δ₀ ρ lam ((t : ℂ) / (lam : ℂ))).im) =
        fun t : ℝ ↦ ((Real.pi⁻¹ : ℝ) • Complex.imCLM)
          (continuedAvgDiagResolvent q μ a b δ₀ ρ lam ((t : ℂ) / (lam : ℂ))) := by
      ext t; simp
    rw [hmap]
    have hpi : AnalyticAt ℝ (fun w : ℂ ↦ ((Real.pi⁻¹ : ℝ) • Complex.imCLM) w)
        (continuedAvgDiagResolvent q μ a b δ₀ ρ lam ((E : ℂ) / (lam : ℂ))) :=
      ((Real.pi⁻¹ : ℝ) • Complex.imCLM).analyticAt _
    have hcomp : AnalyticAt ℝ
        (continuedAvgDiagResolvent q μ a b δ₀ ρ lam ∘ fun t : ℝ ↦ (t : ℂ) / (lam : ℂ)) E :=
      AnalyticAt.comp (f := fun t : ℝ ↦ (t : ℂ) / (lam : ℂ)) h1 h2
    exact AnalyticAt.comp
      (f := continuedAvgDiagResolvent q μ a b δ₀ ρ lam ∘ fun t : ℝ ↦ (t : ℂ) / (lam : ℂ))
      hpi hcomp
  exact h3

/-- Real analyticity (`AnalyticOn ℝ`) of $n_\lambda(E)$ on $\lambda I = (\lambda a, \lambda b)$. -/
theorem analyticOn_dosDensity {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a b δ₀ δ C_δ : ℝ} {ρ : ℂ → ℂ} (hρ : HasLocalAnalyticDensity μ a b δ₀ ρ)
    (hδ : 0 < δ) (hδlt : δ < δ₀)
    (hC : ∀ k : ℕ, 1 ≤ k → ∀ ζ ∈ complexNbhd a b δ,
      ‖continuedSingleSiteTransform μ a b δ₀ ρ k ζ‖ ≤ C_δ * (δ₀ - δ)⁻¹ ^ k)
    (q : ℕ) {lam : ℝ}
    (hlam : 2 * ((q + 1 : ℝ) * (max 1 C_δ * (δ₀ - δ)⁻¹)) < lam) :
    AnalyticOn ℝ (dosDensity q μ a b δ₀ ρ lam) (Ioo (lam * a) (lam * b)) :=
  (analyticOnNhd_dosDensity hρ hδ hδlt hC q hlam).analyticOn

private lemma tendsto_intervalIntegral_dosDensity_of_holomorphic
    {ν : Measure ℝ} {F : ℂ → ℂ} {a b δ lam : ℝ}
    (hab : a < b) (hδ : 0 < δ) (hlam : 0 < lam)
    (hF_holo : DifferentiableOn ℂ F (complexNbhd a b δ))
    (hF_eq : ∀ ζ ∈ complexNbhd a b δ, 0 < ζ.im →
      F ζ = MeasureTheory.resolventTransform ν ((lam : ℂ) * ζ))
    {u v : ℝ} (hu : lam * a < u) (hv : v < lam * b) (huv : u ≤ v) :
    Tendsto (fun η : ℝ ↦ Real.pi⁻¹ *
        ∫ x in u..v, (MeasureTheory.resolventTransform ν ((x : ℂ) + (η : ℂ) * Complex.I)).im)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x in u..v, Real.pi⁻¹ * (F ((x : ℂ) / (lam : ℂ))).im)) := by
  let K : Set ℂ := ((fun p : ℝ × ℝ ↦ ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) / (lam : ℂ)) ''
    (Icc u v ×ˢ Icc (0 : ℝ) (lam * δ / 2)))
  have hK_compact : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hK_sub : K ⊆ complexNbhd a b δ := by
    rintro _ ⟨⟨x, η⟩, ⟨hx, hη⟩, rfl⟩
    dsimp only at hx hη
    rw [mem_complexNbhd_iff hab]
    have hx_div : x / lam ∈ Ioo a b :=
      ⟨(lt_div_iff₀' hlam).mpr (lt_of_lt_of_le hu hx.1),
       (div_lt_iff₀' hlam).mpr (lt_of_le_of_lt hx.2 hv)⟩
    refine ⟨x / lam, hx_div, ?_⟩
    have hdiff : ((x : ℂ) + (η : ℂ) * Complex.I) / (lam : ℂ) - ((x / lam : ℝ) : ℂ) =
        ((η / lam : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [dist_eq_norm, hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hη.1 hlam.le), Complex.norm_I, mul_one,
      div_lt_iff₀' hlam]
    have hld_pos : 0 < lam * δ := mul_pos hlam hδ
    linarith [hη.2]
  obtain ⟨M, hM⟩ := hK_compact.exists_bound_of_continuousOn
    (hF_holo.continuousOn.mono hK_sub)
  have hIoo_mem : Ioo (0 : ℝ) (lam * δ / 2) ∈ 𝓝[>] (0 : ℝ) :=
    Ioo_mem_nhdsGT (by positivity)
  have hlim_int : Tendsto
      (fun η : ℝ ↦ ∫ x in u..v, (F (((x : ℂ) + (η : ℂ) * Complex.I) / (lam : ℂ))).im)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x in u..v, (F ((x : ℂ) / (lam : ℂ))).im)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ max M 0) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [hIoo_mem] with η hη
      have hcont : ContinuousOn
          (fun x : ℝ ↦ (F (((x : ℂ) + (η : ℂ) * Complex.I) / (lam : ℂ))).im) (uIoc u v) := by
        refine Complex.continuous_im.comp_continuousOn
          ((hF_holo.continuousOn.mono hK_sub).comp (by fun_prop) fun x hx ↦ ?_)
        rw [uIoc_of_le huv] at hx
        exact ⟨(x, η), ⟨Ioc_subset_Icc_self hx, Ioo_subset_Icc_self hη⟩, rfl⟩
      exact hcont.aestronglyMeasurable measurableSet_uIoc
    · filter_upwards [hIoo_mem] with η hη
      filter_upwards with x hx
      rw [uIoc_of_le huv] at hx
      have hmemK : ((x : ℂ) + (η : ℂ) * Complex.I) / (lam : ℂ) ∈ K :=
        ⟨(x, η), ⟨Ioc_subset_Icc_self hx, Ioo_subset_Icc_self hη⟩, rfl⟩
      rw [Real.norm_eq_abs]
      exact ((Complex.abs_im_le_norm _).trans (hM _ hmemK)).trans (le_max_left M 0)
    · filter_upwards with x hx
      rw [uIoc_of_le huv] at hx
      have hx_memK : (x : ℂ) / (lam : ℂ) ∈ K := by
        refine ⟨(x, 0), ⟨Ioc_subset_Icc_self hx, left_mem_Icc.mpr (by positivity)⟩, ?_⟩
        simp
      have hcontAt : ContinuousAt F ((x : ℂ) / (lam : ℂ)) :=
        (hF_holo.continuousOn.continuousAt ((isOpen_complexNbhd a b δ).mem_nhds (hK_sub hx_memK)))
      have hpath : Tendsto (fun η : ℝ ↦ ((x : ℂ) + (η : ℂ) * Complex.I) / (lam : ℂ))
          (𝓝[>] (0 : ℝ)) (𝓝 ((x : ℂ) / (lam : ℂ))) := by
        have hc : Continuous (fun η : ℝ ↦ ((x : ℂ) + (η : ℂ) * Complex.I) / (lam : ℂ)) := by
          fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      exact (Complex.continuous_im.continuousAt.tendsto.comp hcontAt.tendsto).comp hpath
  have hev_congr :
      (fun η : ℝ ↦ Real.pi⁻¹ *
        ∫ x in u..v, (MeasureTheory.resolventTransform ν ((x : ℂ) + (η : ℂ) * Complex.I)).im)
      =ᶠ[𝓝[>] (0 : ℝ)]
      (fun η : ℝ ↦ Real.pi⁻¹ *
        ∫ x in u..v, (F (((x : ℂ) + (η : ℂ) * Complex.I) / (lam : ℂ))).im) := by
    filter_upwards [hIoo_mem] with η hη
    congr 1
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le huv] at hx
    have hmemK : ((x : ℂ) + (η : ℂ) * Complex.I) / (lam : ℂ) ∈ K :=
      ⟨(x, η), ⟨hx, Ioo_subset_Icc_self hη⟩, rfl⟩
    have him : 0 < (((x : ℂ) + (η : ℂ) * Complex.I) / (lam : ℂ)).im := by
      have heq : (((x : ℂ) + (η : ℂ) * Complex.I) / (lam : ℂ)) =
          (((x / lam : ℝ) : ℂ) + ((η / lam : ℝ) : ℂ) * Complex.I) := by
        push_cast
        field_simp [Complex.ofReal_ne_zero.mpr hlam.ne']
      rw [heq]
      simpa using div_pos hη.1 hlam
    have hmul_eq : (lam : ℂ) * (((x : ℂ) + (η : ℂ) * Complex.I) / (lam : ℂ)) =
        (x : ℂ) + (η : ℂ) * Complex.I :=
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hlam.ne')
    have hval : MeasureTheory.resolventTransform ν ((x : ℂ) + (η : ℂ) * Complex.I) =
        F (((x : ℂ) + (η : ℂ) * Complex.I) / (lam : ℂ)) := by
      calc
        MeasureTheory.resolventTransform ν ((x : ℂ) + (η : ℂ) * Complex.I)
            = MeasureTheory.resolventTransform ν
                ((lam : ℂ) * (((x : ℂ) + (η : ℂ) * Complex.I) / (lam : ℂ))) := by
              rw [hmul_eq]
        _ = F (((x : ℂ) + (η : ℂ) * Complex.I) / (lam : ℂ)) :=
              (hF_eq _ (hK_sub hmemK) him).symm
    rw [hval]
  have hlim_rhs : Tendsto
      (fun η : ℝ ↦ Real.pi⁻¹ *
        ∫ x in u..v, (F (((x : ℂ) + (η : ℂ) * Complex.I) / (lam : ℂ))).im)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x in u..v, Real.pi⁻¹ * (F ((x : ℂ) / (lam : ℂ))).im)) := by
    simpa [intervalIntegral.integral_const_mul] using tendsto_const_nhds.mul hlim_int
  exact hlim_rhs.congr' hev_congr.symm

private lemma real_singleton_eq_zero_and_Ioc_eq_of_holomorphic
    {ν : Measure ℝ} [IsFiniteMeasure ν] {F : ℂ → ℂ} {a b δ lam : ℝ}
    (hab : a < b) (hδ : 0 < δ) (hlam : 0 < lam)
    (hF_holo : DifferentiableOn ℂ F (complexNbhd a b δ))
    (hF_eq : ∀ ζ ∈ complexNbhd a b δ, 0 < ζ.im →
      F ζ = MeasureTheory.resolventTransform ν ((lam : ℂ) * ζ)) :
    (∀ x ∈ Ioo (lam * a) (lam * b), ν.real {x} = 0) ∧
    (∀ x ∈ Ioo (lam * a) (lam * b), 0 ≤ Real.pi⁻¹ * (F ((x : ℂ) / (lam : ℂ))).im) ∧
    (∀ u v : ℝ, lam * a < u → u ≤ v → v < lam * b →
      ν.real (Ioc u v) = ∫ x in u..v, Real.pi⁻¹ * (F ((x : ℂ) / (lam : ℂ))).im) := by
  let g : ℝ → ℝ := fun x ↦ Real.pi⁻¹ * (F ((x : ℂ) / (lam : ℂ))).im
  have hg_cont : ContinuousOn g (Ioo (lam * a) (lam * b)) := by
    refine continuousOn_const.mul (Complex.continuous_im.comp_continuousOn
      (hF_holo.continuousOn.comp (by fun_prop) fun x hx ↦ ?_))
    have hx_div : x / lam ∈ Ioo a b :=
      ⟨(lt_div_iff₀' hlam).mpr hx.1, (div_lt_iff₀' hlam).mpr hx.2⟩
    have heq : ((x : ℂ) / (lam : ℂ)) = (((x / lam : ℝ) : ℂ)) := by push_cast; rfl
    rw [heq]
    exact mem_complexNbhd_of_mem_Isharp hab hδ ⟨by linarith [hx_div.1], by linarith [hx_div.2]⟩
  have hinterval_eq : ∀ {u v : ℝ}, lam * a < u → u < v → v < lam * b →
      ν.real (Ioo u v) + (ν.real {u} + ν.real {v}) / 2 = ∫ x in u..v, g x := by
    intro u v hu huv hv
    exact tendsto_nhds_unique
      (MeasureTheory.tendsto_intervalIntegral_im_resolventTransform (μ := ν) huv)
      (tendsto_intervalIntegral_dosDensity_of_holomorphic hab hδ hlam hF_holo hF_eq hu hv huv.le)
  have hsing : ∀ x ∈ Ioo (lam * a) (lam * b), ν.real {x} = 0 := by
    intro x hx
    let ε₀ : ℝ := min (x - lam * a) (lam * b - x) / 2
    have hε₀ : 0 < ε₀ := by
      have : 0 < min (x - lam * a) (lam * b - x) := lt_min (by linarith [hx.1]) (by linarith [hx.2])
      positivity
    have hsub_Icc : Icc (x - ε₀) (x + ε₀) ⊆ Ioo (lam * a) (lam * b) := by
      intro t ht
      have h1 : ε₀ ≤ (x - lam * a) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
      have h2 : ε₀ ≤ (lam * b - x) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg_cont.mono hsub_Icc)
    have hle_const : ∀ ε ∈ Ioo (0 : ℝ) ε₀, ν.real {x} ≤ max M 0 * (2 * ε) := by
      intro ε hε
      have hu : lam * a < x - ε := (hsub_Icc ⟨by linarith [hε.2], by linarith [hε.1, hε.2]⟩).1
      have hv : x + ε < lam * b := (hsub_Icc ⟨by linarith [hε.1, hε.2], by linarith [hε.2]⟩).2
      have hsub_sing : ({x} : Set ℝ) ⊆ Ioo (x - ε) (x + ε) := by
        simp [Set.singleton_subset_iff, hε.1]
      have hmono : ν.real {x} ≤ ν.real (Ioo (x - ε) (x + ε)) :=
        measureReal_mono hsub_sing
      have hnonneg_tail : 0 ≤ (ν.real {x - ε} + ν.real {x + ε}) / 2 := by positivity
      have hint_le : ∫ t in (x - ε)..(x + ε), g t ≤ max M 0 * (2 * ε) := by
        calc
          ∫ t in (x - ε)..(x + ε), g t
              ≤ ‖∫ t in (x - ε)..(x + ε), g t‖ := Real.le_norm_self _
          _ ≤ max M 0 * |(x + ε) - (x - ε)| := by
                refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
                rw [uIoc_of_le (by linarith [hε.1])] at ht
                have ht_mem : t ∈ Icc (x - ε₀) (x + ε₀) :=
                  ⟨by linarith [ht.1, hε.2], by linarith [ht.2, hε.2]⟩
                exact (hM t ht_mem).trans (le_max_left M 0)
          _ = max M 0 * (2 * ε) := by
                rw [abs_of_pos (by linarith [hε.1])]
                ring
      have heq := hinterval_eq hu (by linarith [hε.1]) hv
      linarith
    have hlim_zero : Tendsto (fun ε : ℝ ↦ max M 0 * (2 * ε)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous (fun ε : ℝ ↦ max M 0 * (2 * ε)) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hle0 : ν.real {x} ≤ 0 := by
      refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim_zero ?_
      filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
      exact hle_const ε hε
    exact le_antisymm hle0 measureReal_nonneg
  have hnonneg : ∀ x ∈ Ioo (lam * a) (lam * b), 0 ≤ g x := by
    intro x hx
    by_contra hlt
    push Not at hlt
    have hg_at : ContinuousAt g x :=
      hg_cont.continuousAt ((isOpen_Ioo (a := lam * a) (b := lam * b)).mem_nhds hx)
    have hev_neg : ∀ᶠ t in 𝓝 x, g t < g x / 2 :=
      hg_at.eventually (gt_mem_nhds (by linarith))
    obtain ⟨δ₁, hδ₁_pos, hball⟩ := Metric.eventually_nhds_iff.mp hev_neg
    let ε₀ : ℝ := min (min (x - lam * a) (lam * b - x)) δ₁ / 2
    have hε₀_pos : 0 < ε₀ := by
      have : 0 < min (min (x - lam * a) (lam * b - x)) δ₁ :=
        lt_min (lt_min (by linarith [hx.1]) (by linarith [hx.2])) hδ₁_pos
      positivity
    have hε₀_lt1 : ε₀ < x - lam * a := by
      have h1 : ε₀ ≤ (x - lam * a) / 2 :=
        div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) zero_le_two
      linarith [hx.1]
    have hε₀_lt2 : ε₀ < lam * b - x := by
      have h1 : ε₀ ≤ (lam * b - x) / 2 :=
        div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) zero_le_two
      linarith [hx.2]
    have hε₀_lt3 : ε₀ < δ₁ := by
      have h1 : ε₀ ≤ δ₁ / 2 := div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
      linarith
    have heq := hinterval_eq (by linarith) (by linarith : x - ε₀ < x + ε₀) (by linarith)
    have hs1 : ν.real {x - ε₀} = 0 := hsing _ ⟨by linarith, by linarith⟩
    have hs2 : ν.real {x + ε₀} = 0 := hsing _ ⟨by linarith, by linarith⟩
    have hint_neg : ∫ t in (x - ε₀)..(x + ε₀), g t ≤ (g x / 2) * ((x + ε₀) - (x - ε₀)) := by
      have hg_sub : ContinuousOn g (uIcc (x - ε₀) (x + ε₀)) := by
        rw [Set.uIcc_of_le (by linarith)]
        exact hg_cont.mono fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hg_int : IntervalIntegrable g volume (x - ε₀) (x + ε₀) := hg_sub.intervalIntegrable
      calc
        ∫ t in (x - ε₀)..(x + ε₀), g t
            ≤ ∫ _t in (x - ε₀)..(x + ε₀), (g x / 2) :=
              intervalIntegral.integral_mono_on (by linarith) hg_int
                intervalIntegrable_const fun t ht ↦ le_of_lt (hball (by
                  rw [Real.dist_eq, abs_lt]
                  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩))
        _ = (g x / 2) * ((x + ε₀) - (x - ε₀)) := by
              rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    have hmeas_nonneg : 0 ≤ ν.real (Ioo (x - ε₀) (x + ε₀)) := measureReal_nonneg
    have hneg_rhs : (g x / 2) * ((x + ε₀) - (x - ε₀)) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) (by linarith)
    linarith
  refine ⟨hsing, hnonneg, fun u v hu huv hv ↦ ?_⟩
  rcases eq_or_lt_of_le huv with rfl | hlt
  · simp
  · have hIoc : Ioc u v = Ioo u v ∪ {v} := (Ioo_union_right hlt).symm
    have hdisj : Disjoint (Ioo u v) {v} := Set.disjoint_singleton_right.mpr (by simp)
    have h1 : ν.real (Ioc u v) = ν.real (Ioo u v) + ν.real {v} := by
      rw [hIoc, measureReal_union (μ := ν) hdisj (measurableSet_singleton v)]
    have hsu : ν.real {u} = 0 := hsing u ⟨hu, hlt.trans hv⟩
    have hsv : ν.real {v} = 0 := hsing v ⟨hu.trans hlt, hv⟩
    have heq := hinterval_eq hu hlt hv
    linarith

private lemma measure_restrict_Ioo_eq_withDensity_of_holomorphic
    {ν : Measure ℝ} [IsFiniteMeasure ν] {F : ℂ → ℂ} {a b δ lam : ℝ}
    (hab : a < b) (hδ : 0 < δ) (hlam : 0 < lam)
    (hF_holo : DifferentiableOn ℂ F (complexNbhd a b δ))
    (hF_eq : ∀ ζ ∈ complexNbhd a b δ, 0 < ζ.im →
      F ζ = MeasureTheory.resolventTransform ν ((lam : ℂ) * ζ)) :
    ν.restrict (Ioo (lam * a) (lam * b)) =
      (volume.restrict (Ioo (lam * a) (lam * b))).withDensity
        (fun x : ℝ ↦ ENNReal.ofReal (Real.pi⁻¹ * (F ((x : ℂ) / (lam : ℂ))).im)) := by
  let S : Set ℝ := Ioo (lam * a) (lam * b)
  let g : ℝ → ℝ := fun x ↦ Real.pi⁻¹ * (F ((x : ℂ) / (lam : ℂ))).im
  obtain ⟨_, hg_nonneg, hIoc_eq⟩ :=
    real_singleton_eq_zero_and_Ioc_eq_of_holomorphic hab hδ hlam hF_holo hF_eq
  have hg_cont : ContinuousOn g S := by
    refine continuousOn_const.mul (Complex.continuous_im.comp_continuousOn
      (hF_holo.continuousOn.comp (by fun_prop) fun x hx ↦ ?_))
    have hx_div : x / lam ∈ Ioo a b :=
      ⟨(lt_div_iff₀' hlam).mpr hx.1, (div_lt_iff₀' hlam).mpr hx.2⟩
    have heq : ((x : ℂ) / (lam : ℂ)) = (((x / lam : ℝ) : ℂ)) := by push_cast; rfl
    rw [heq]
    exact mem_complexNbhd_of_mem_Isharp hab hδ ⟨by linarith [hx_div.1], by linarith [hx_div.2]⟩
  have hsub_eq : ∀ {u₀ v₀ : ℝ}, lam * a < u₀ → u₀ < v₀ → v₀ < lam * b →
      ν.restrict (Ioc u₀ v₀) =
        ((volume.restrict S).withDensity (fun x ↦ ENNReal.ofReal (g x))).restrict (Ioc u₀ v₀) := by
    intro u₀ v₀ hu₀ huv₀ hv₀
    have hIoc_sub : Ioc u₀ v₀ ⊆ S := fun x hx ↦ ⟨hu₀.trans hx.1, lt_of_le_of_lt hx.2 hv₀⟩
    have hg_cont_Icc : ContinuousOn g (Icc u₀ v₀) :=
      hg_cont.mono fun x hx ↦ ⟨lt_of_lt_of_le hu₀ hx.1, lt_of_le_of_lt hx.2 hv₀⟩
    have hg_int_Ioc : IntegrableOn g (Ioc u₀ v₀) volume :=
      (hg_cont_Icc.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hg_meas : AEMeasurable (fun x ↦ ENNReal.ofReal (g x)) (volume.restrict (Ioc u₀ v₀)) :=
      ENNReal.measurable_ofReal.comp_aemeasurable hg_int_Ioc.aemeasurable
    have hwd_restrict :
        ((volume.restrict S).withDensity (fun x ↦ ENNReal.ofReal (g x))).restrict (Ioc u₀ v₀) =
          (volume.restrict (Ioc u₀ v₀)).withDensity (fun x ↦ ENNReal.ofReal (g x)) := by
      rw [restrict_withDensity measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
        Set.inter_eq_left.mpr hIoc_sub]
    rw [hwd_restrict]
    let μ₁ : Measure ℝ := ν.restrict (Ioc u₀ v₀)
    let μ₂ : Measure ℝ := (volume.restrict (Ioc u₀ v₀)).withDensity (fun x ↦ ENNReal.ofReal (g x))
    have hset_eq : ∀ {c d : ℝ}, u₀ ≤ c → c ≤ d → d ≤ v₀ → μ₁ (Ioc c d) = μ₂ (Ioc c d) := by
      intro c d hc hcd hd
      rcases eq_or_lt_of_le hcd with rfl | hlt
      · simp
      · have hsub1 : Ioc c d ⊆ Ioc u₀ v₀ := Ioc_subset_Ioc hc hd
        have h1 : μ₁ (Ioc c d) = ENNReal.ofReal (ν.real (Ioc c d)) := by
          simp only [μ₁, Measure.restrict_apply measurableSet_Ioc, Set.inter_eq_left.mpr hsub1]
          exact (ENNReal.ofReal_toReal (measure_ne_top ν _)).symm
        have hg_int_cd : IntegrableOn g (Ioc c d) volume := hg_int_Ioc.mono_set hsub1
        have h2 : μ₂ (Ioc c d) = ENNReal.ofReal (∫ x in c..d, g x) := by
          simp only [μ₂, withDensity_apply _ measurableSet_Ioc,
            Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hsub1]
          rw [← ofReal_integral_eq_lintegral_ofReal hg_int_cd
            ((ae_restrict_iff' measurableSet_Ioc).mpr
              (Filter.Eventually.of_forall fun x hx ↦ hg_nonneg x (hIoc_sub (hsub1 hx)))),
            intervalIntegral.integral_of_le hlt.le]
        rw [h1, h2, hIoc_eq c d (lt_of_lt_of_le hu₀ hc) hlt.le (lt_of_le_of_lt hd hv₀)]
    have huniv : μ₁ Set.univ = μ₂ Set.univ := by
      have hu : μ₁ Set.univ = μ₁ (Ioc u₀ v₀) := by simp [μ₁]
      have hv : μ₂ Set.univ = μ₂ (Ioc u₀ v₀) := by
        simp [μ₂, withDensity_apply _ measurableSet_Ioc]
      rw [hu, hv]
      exact hset_eq le_rfl huv₀.le le_rfl
    refine MeasureTheory.Measure.ext_of_Ioc_finite μ₁ μ₂ huniv fun c d hcd ↦ ?_
    have hinter : Ioc c d ∩ Ioc u₀ v₀ = Ioc (max c u₀) (min d v₀) := Ioc_inter_Ioc
    have h1 : μ₁ (Ioc c d) = μ₁ (Ioc (max c u₀) (min d v₀)) := by
      simp only [μ₁, Measure.restrict_apply measurableSet_Ioc, hinter,
        Set.inter_eq_left.mpr (Ioc_subset_Ioc (le_max_right _ _) (min_le_right _ _))]
    have h2 : μ₂ (Ioc c d) = μ₂ (Ioc (max c u₀) (min d v₀)) := by
      simp only [μ₂, withDensity_apply _ measurableSet_Ioc,
        Measure.restrict_restrict measurableSet_Ioc, hinter,
        Set.inter_eq_left.mpr (Ioc_subset_Ioc (le_max_right _ _) (min_le_right _ _))]
    rw [h1, h2]
    rcases le_or_gt (min d v₀) (max c u₀) with hle | hlt
    · simp [Ioc_eq_empty_of_le hle]
    · exact hset_eq (le_max_right _ _) hlt.le (min_le_right _ _)
  let d : ℝ := lam * (b - a)
  have hd_pos : 0 < d := mul_pos hlam (sub_pos.mpr hab)
  let A : ℕ → Set ℝ := fun n ↦ Ioc (lam * a + d / ((n : ℝ) + 3)) (lam * b - d / ((n : ℝ) + 3))
  have hA_mono : Monotone A := by
    intro m n hmn
    have hle : d / ((n : ℝ) + 3) ≤ d / ((m : ℝ) + 3) :=
      div_le_div_of_nonneg_left hd_pos.le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hmn 3)
    exact Ioc_subset_Ioc (by linarith) (by linarith)
  have hA_union : (⋃ n : ℕ, A n) = S := by
    ext x
    simp only [mem_iUnion, A, mem_Ioc, S, mem_Ioo]
    refine ⟨?_, ?_⟩
    · rintro ⟨n, h1, h2⟩
      have hpos : 0 < d / ((n : ℝ) + 3) := by positivity
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hx1, hx2⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (d / min (x - lam * a) (lam * b - x))
      have hm_pos : 0 < min (x - lam * a) (lam * b - x) := lt_min (by linarith) (by linarith)
      have hlt_m : d / ((n : ℝ) + 3) < min (x - lam * a) (lam * b - x) := by
        rw [div_lt_iff₀ (by positivity)]
        have h1 : d < (n : ℝ) * min (x - lam * a) (lam * b - x) := (div_lt_iff₀ hm_pos).mp hn
        nlinarith
      refine ⟨n, ?_, ?_⟩
      · have : d / ((n : ℝ) + 3) < x - lam * a := lt_of_lt_of_le hlt_m (min_le_left _ _)
        linarith
      · have : d / ((n : ℝ) + 3) < lam * b - x := lt_of_lt_of_le hlt_m (min_le_right _ _)
        linarith
  ext B hB
  let μR := (volume.restrict S).withDensity (fun x ↦ ENNReal.ofReal (g x))
  have hB1 : ν.restrict S B = ⨆ n : ℕ, ν.restrict (A n) B := by
    rw [← hA_union, Measure.restrict_apply hB, Set.inter_comm B _, iUnion_inter,
      (hA_mono.inter (fun _ _ _ ↦ Set.Subset.rfl)).measure_iUnion]
    refine iSup_congr fun n ↦ ?_
    rw [Measure.restrict_apply hB, Set.inter_comm (A n) B]
  have hB2 : μR B = ⨆ n : ℕ, μR.restrict (A n) B := by
    have hS_meas : MeasurableSet S := measurableSet_Ioo
    have h1 : μR B = μR (S ∩ B) := by
      dsimp [μR]
      rw [Set.inter_comm S B, withDensity_apply _ hB, withDensity_apply _ (hB.inter hS_meas),
        Measure.restrict_restrict hB, Measure.restrict_restrict (hB.inter hS_meas),
        Set.inter_assoc, Set.inter_self]
    rw [h1, ← hA_union, iUnion_inter,
      (hA_mono.inter (fun _ _ _ ↦ Set.Subset.rfl)).measure_iUnion]
    refine iSup_congr fun n ↦ ?_
    rw [Measure.restrict_apply hB, Set.inter_comm (A n) B]
  rw [hB1, hB2]
  refine iSup_congr fun n ↦ ?_
  have hn3 : (3 : ℝ) ≤ (n : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hstep : d / ((n : ℝ) + 3) ≤ d / 3 :=
    div_le_div_of_nonneg_left hd_pos.le zero_lt_three hn3
  have hu₀ : lam * a < lam * a + d / ((n : ℝ) + 3) := by
    linarith [show 0 < d / ((n : ℝ) + 3) by positivity]
  have hv₀ : lam * b - d / ((n : ℝ) + 3) < lam * b := by
    linarith [show 0 < d / ((n : ℝ) + 3) by positivity]
  have huv₀ : lam * a + d / ((n : ℝ) + 3) < lam * b - d / ((n : ℝ) + 3) := by
    dsimp [d] at hstep
    linarith
  rw [hsub_eq hu₀ huv₀ hv₀]

/-- Explicit Radon–Nikodym representation of the root-averaged density of states measure $N_\lambda$
restricted to $\lambda I = (\lambda a, \lambda b)$ (`\eqref{eq:density-boundary}`):
$$N_\lambda|_{\lambda I} = n_\lambda(E)\,dE.$$ -/
theorem dosMeasure_restrict_eq_withDensity
    {q : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ω : BetheVertex q → Ω → ℝ} {μ : Measure ℝ} {hω_bdd : ∃ B : ℝ, ∀ x ω₀, |ω x ω₀| ≤ B}
    (hω : IsBetheIIDPotential q P ω μ hω_bdd)
    {a b δ₀ δ C_δ : ℝ} {ρ : ℂ → ℂ} (hρ : HasLocalAnalyticDensity μ a b δ₀ ρ)
    (hδ : 0 < δ) (hδlt : δ < δ₀)
    (hC : ∀ k : ℕ, 1 ≤ k → ∀ ζ ∈ complexNbhd a b δ,
      ‖continuedSingleSiteTransform μ a b δ₀ ρ k ζ‖ ≤ C_δ * (δ₀ - δ)⁻¹ ^ k)
    {lam : ℝ} (hlamQ : 2 * ((q + 1 : ℝ) * (max 1 C_δ * (δ₀ - δ)⁻¹)) < lam)
    (hlamδ : 2 * (q + 1 : ℝ) / δ < lam) :
    (dosMeasure q P ω hω_bdd lam).restrict (Ioo (lam * a) (lam * b)) =
      (volume.restrict (Ioo (lam * a) (lam * b))).withDensity
        (fun E : ℝ ↦ ENNReal.ofReal (dosDensity q μ a b δ₀ ρ lam E)) := by
  have := hω.isProbabilityMeasure_law
  have hprob := isProbabilityMeasure_dosMeasure q P ω hω.measurable_coord hω_bdd lam
  have hlam_pos : 0 < lam := by
    have : 0 < 2 * (q + 1 : ℝ) / δ := by positivity
    linarith
  refine measure_restrict_Ioo_eq_withDensity_of_holomorphic hρ.hab hδ hlam_pos
    (differentiableOn_continuedAvgDiagResolvent hρ hδlt hC q hlamQ) fun ζ hζ hζim ↦ ?_
  rw [continuedAvgDiagResolvent_eq_of_im_pos hω hρ hδ hδlt hC hlamQ hlamδ hζ hζim]
  have hmul_im : 0 < ((lam : ℂ) * ζ).im := by
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact mul_pos hlam_pos hζim
  exact (resolventTransform_dosMeasure_eq q P ω hω.measurable_coord hω_bdd lam hmul_im).symm

/-- Absolute continuity of $N_\lambda|_{\lambda I}$ with respect to Lebesgue measure on
$\lambda I = (\lambda a, \lambda b)$. -/
theorem absCont_dosMeasure_restrict
    {q : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ω : BetheVertex q → Ω → ℝ} {μ : Measure ℝ} {hω_bdd : ∃ B : ℝ, ∀ x ω₀, |ω x ω₀| ≤ B}
    (hω : IsBetheIIDPotential q P ω μ hω_bdd)
    {a b δ₀ δ C_δ : ℝ} {ρ : ℂ → ℂ} (hρ : HasLocalAnalyticDensity μ a b δ₀ ρ)
    (hδ : 0 < δ) (hδlt : δ < δ₀)
    (hC : ∀ k : ℕ, 1 ≤ k → ∀ ζ ∈ complexNbhd a b δ,
      ‖continuedSingleSiteTransform μ a b δ₀ ρ k ζ‖ ≤ C_δ * (δ₀ - δ)⁻¹ ^ k)
    {lam : ℝ} (hlamQ : 2 * ((q + 1 : ℝ) * (max 1 C_δ * (δ₀ - δ)⁻¹)) < lam)
    (hlamδ : 2 * (q + 1 : ℝ) / δ < lam) :
    (dosMeasure q P ω hω_bdd lam).restrict (Ioo (lam * a) (lam * b)) ≪
      volume.restrict (Ioo (lam * a) (lam * b)) := by
  rw [dosMeasure_restrict_eq_withDensity hω hρ hδ hδlt hC hlamQ hlamδ]
  exact withDensity_absolutelyContinuous _ _

/-- Leading coefficient identity $a_0(\xi) = \rho(\xi)$ for every $\xi \in I = (a, b)$
(`\eqref{eq:a0-rho}`). -/
theorem dosExpansionCoeff_zero_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a b δ₀ : ℝ} {ρ : ℂ → ℂ} (hρ : HasLocalAnalyticDensity μ a b δ₀ ρ)
    (q : ℕ) {ξ : ℝ} (hξ : ξ ∈ Ioo a b) :
    dosExpansionCoeff q μ a b δ₀ ρ 0 ξ = (ρ (ξ : ℂ)).re := by
  have hδ : 0 < δ₀ / 2 := half_pos hρ.hδ₀
  have hδlt : δ₀ / 2 < δ₀ := half_lt_self hρ.hδ₀
  have hμ_wd1 : μ.restrict (Ioo (1 * a) (1 * b)) =
      (volume.restrict (Ioo (1 * a) (1 * b))).withDensity
        (fun x : ℝ ↦ ENNReal.ofReal
          (Real.pi⁻¹ * (continuedSingleSiteTransform μ a b δ₀ ρ 1 ((x : ℂ) / (1 : ℂ))).im)) := by
    refine measure_restrict_Ioo_eq_withDensity_of_holomorphic (ν := μ) hρ.hab hδ zero_lt_one
      (differentiableOn_continuedSingleSiteTransform hρ hδlt 1) fun ζ _ hζim ↦ ?_
    simp only [Complex.ofReal_one, one_mul]
    rw [continuedSingleSiteTransform_eq_of_im_pos hρ 1 hζim,
      singleSiteTransform_one_eq_resolventTransform]
  simp only [one_mul, div_one] at hμ_wd1
  have hsub_Ioo : Ioo a b ⊆ Ioo (a - δ₀) (b + δ₀) := fun x hx ↦
    ⟨by linarith [hx.1, hρ.hδ₀], by linarith [hx.2, hρ.hδ₀]⟩
  have hμ_wd2 : μ.restrict (Ioo a b) =
      (volume.restrict (Ioo a b)).withDensity (fun x : ℝ ↦ ENNReal.ofReal (ρ (x : ℂ)).re) := by
    rw [← Measure.restrict_restrict_of_subset hsub_Ioo, hρ.density_eq,
      restrict_withDensity measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub_Ioo]
  let g₁ : ℝ → ℝ := fun x ↦ Real.pi⁻¹ * (continuedSingleSiteTransform μ a b δ₀ ρ 1 (x : ℂ)).im
  let g₂ : ℝ → ℝ := fun x ↦ (ρ (x : ℂ)).re
  have hg₁_cont : ContinuousOn g₁ (Ioo a b) := by
    refine continuousOn_const.mul (Complex.continuous_im.comp_continuousOn
      ((differentiableOn_continuedSingleSiteTransform hρ hδlt 1).continuousOn.comp
        Complex.continuous_ofReal.continuousOn fun x hx ↦ ?_))
    exact mem_complexNbhd_of_mem_Isharp hρ.hab hδ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hg₂_cont : ContinuousOn g₂ (Ioo a b) :=
    Complex.continuous_re.comp_continuousOn
      ((hρ.holo.continuousOn.comp Complex.continuous_ofReal.continuousOn fun x hx ↦
        mem_complexNbhd_of_mem_Isharp hρ.hab hρ.hδ₀ (hsub_Ioo hx)).mono (Subset.rfl))
  have hg₁_nonneg : ∀ x ∈ Ioo a b, 0 ≤ g₁ x := by
    have := (real_singleton_eq_zero_and_Ioc_eq_of_holomorphic (ν := μ) hρ.hab hδ zero_lt_one
      (differentiableOn_continuedSingleSiteTransform hρ hδlt 1) fun ζ _ hζim ↦ by
        simp only [Complex.ofReal_one, one_mul]
        rw [continuedSingleSiteTransform_eq_of_im_pos hρ 1 hζim,
          singleSiteTransform_one_eq_resolventTransform]).2.1
    simpa [g₁] using this
  have hg₂_nonneg : ∀ x ∈ Ioo a b, 0 ≤ g₂ x := fun x hx ↦ hρ.nonneg_on_Isharp x (hsub_Ioo hx)
  let ε₀ : ℝ := min (ξ - a) (b - ξ) / 2
  have hε₀ : 0 < ε₀ := by
    have : 0 < min (ξ - a) (b - ξ) := lt_min (by linarith [hξ.1]) (by linarith [hξ.2])
    positivity
  have hsub_ε : ∀ ε ∈ Ioo (0 : ℝ) ε₀, Icc (ξ - ε) (ξ + ε) ⊆ Ioo a b := by
    intro ε hε t ht
    have h1 : ε₀ ≤ (ξ - a) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
    have h2 : ε₀ ≤ (b - ξ) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
    exact ⟨by linarith [ht.1, hε.2], by linarith [ht.2, hε.2]⟩
  have hint_eq : ∀ ε ∈ Ioo (0 : ℝ) ε₀,
      ∫ x in (ξ - ε)..(ξ + ε), g₁ x = ∫ x in (ξ - ε)..(ξ + ε), g₂ x := by
    intro ε hε
    have hsub := hsub_ε ε hε
    have hint1 : IntegrableOn g₁ (Ioc (ξ - ε) (ξ + ε)) volume :=
      ((hg₁_cont.mono hsub).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hint2 : IntegrableOn g₂ (Ioc (ξ - ε) (ξ + ε)) volume :=
      ((hg₂_cont.mono hsub).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hm1 : μ.restrict (Ioo a b) (Ioc (ξ - ε) (ξ + ε)) =
        ENNReal.ofReal (∫ x in (ξ - ε)..(ξ + ε), g₁ x) := by
      rw [hμ_wd1, withDensity_apply _ measurableSet_Ioc,
        Measure.restrict_restrict_of_subset (Ioc_subset_Icc_self.trans hsub),
        ← ofReal_integral_eq_lintegral_ofReal hint1
          ((ae_restrict_iff' measurableSet_Ioc).mpr
            (Filter.Eventually.of_forall fun x hx ↦
              hg₁_nonneg x (hsub (Ioc_subset_Icc_self hx)))),
        intervalIntegral.integral_of_le (by linarith [hε.1])]
    have hm2 : μ.restrict (Ioo a b) (Ioc (ξ - ε) (ξ + ε)) =
        ENNReal.ofReal (∫ x in (ξ - ε)..(ξ + ε), g₂ x) := by
      rw [hμ_wd2, withDensity_apply _ measurableSet_Ioc,
        Measure.restrict_restrict_of_subset (Ioc_subset_Icc_self.trans hsub),
        ← ofReal_integral_eq_lintegral_ofReal hint2
          ((ae_restrict_iff' measurableSet_Ioc).mpr
            (Filter.Eventually.of_forall fun x hx ↦
              hg₂_nonneg x (hsub (Ioc_subset_Icc_self hx)))),
        intervalIntegral.integral_of_le (by linarith [hε.1])]
    have hnonneg_i1 : 0 ≤ ∫ x in (ξ - ε)..(ξ + ε), g₁ x :=
      intervalIntegral.integral_nonneg (by linarith [hε.1]) fun x hx ↦ hg₁_nonneg x (hsub hx)
    have hnonneg_i2 : 0 ≤ ∫ x in (ξ - ε)..(ξ + ε), g₂ x :=
      intervalIntegral.integral_nonneg (by linarith [hε.1]) fun x hx ↦ hg₂_nonneg x (hsub hx)
    exact (ENNReal.ofReal_eq_ofReal_iff hnonneg_i1 hnonneg_i2).mp (hm1.symm.trans hm2)
  have havg_tendsto : ∀ {g : ℝ → ℝ}, ContinuousOn g (Ioo a b) →
      Tendsto (fun ε : ℝ ↦ (2 * ε)⁻¹ * ∫ x in (ξ - ε)..(ξ + ε), g x) (𝓝[>] (0 : ℝ)) (𝓝 (g ξ)) := by
    intro g hg_on
    have hg : ContinuousAt g ξ := hg_on.continuousAt (isOpen_Ioo.mem_nhds hξ)
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro η hη
    obtain ⟨δ₁, hδ₁_pos, hball⟩ := Metric.continuousAt_iff.mp hg (η / 2) (half_pos hη)
    refine ⟨min δ₁ ε₀, lt_min hδ₁_pos hε₀, fun ε hε_pos hε_lt ↦ ?_⟩
    have hε0 : 0 < ε := hε_pos
    have hε_dist : ε < min δ₁ ε₀ := by simpa [Real.dist_eq, abs_of_pos hε0] using hε_lt
    have hε_lt_δ₁ : ε < δ₁ := lt_of_lt_of_le hε_dist (min_le_left _ _)
    have hε_lt_ε₀ : ε < ε₀ := lt_of_lt_of_le hε_dist (min_le_right _ _)
    have h2ε : 0 < 2 * ε := by positivity
    have hconst : g ξ = (2 * ε)⁻¹ * ∫ _x in (ξ - ε)..(ξ + ε), g ξ := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      have hlen : (ξ + ε) - (ξ - ε) = 2 * ε := by ring
      rw [hlen, inv_mul_cancel_left₀ h2ε.ne']
    rw [Real.dist_eq, hconst, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr h2ε),
      ← intervalIntegral.integral_sub]
    · have hint_le : |∫ x in (ξ - ε)..(ξ + ε), (g x - g ξ)| ≤
          (η / 2) * |(ξ + ε) - (ξ - ε)| := by
        rw [← Real.norm_eq_abs]
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
        rw [uIoc_of_le (by linarith)] at hx
        have hdist : dist x ξ < δ₁ := by
          rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
        exact le_of_lt (by simpa [Real.dist_eq] using hball hdist)
      have hlen : |(ξ + ε) - (ξ - ε)| = 2 * ε := by
        rw [abs_of_pos (by linarith)]
        ring
      rw [hlen] at hint_le
      calc
        (2 * ε)⁻¹ * |∫ x in (ξ - ε)..(ξ + ε), (g x - g ξ)|
            ≤ (2 * ε)⁻¹ * ((η / 2) * (2 * ε)) :=
              mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr h2ε.le)
        _ = η / 2 := by
              rw [mul_comm (η / 2) (2 * ε), inv_mul_cancel_left₀ h2ε.ne']
        _ < η := half_lt_self hη
    · refine (hg_on.mono ?_).intervalIntegrable
      rw [Set.uIcc_of_le (by linarith)]
      exact hsub_ε ε ⟨hε0, hε_lt_ε₀⟩
    · exact intervalIntegrable_const
  have hev_avg :
      (fun ε : ℝ ↦ (2 * ε)⁻¹ * ∫ x in (ξ - ε)..(ξ + ε), g₁ x) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun ε : ℝ ↦ (2 * ε)⁻¹ * ∫ x in (ξ - ε)..(ξ + ε), g₂ x) := by
    filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
    rw [hint_eq ε hε]
  rw [dosExpansionCoeff_def, continuedWalkCoeff_zero]
  exact tendsto_nhds_unique ((havg_tendsto hg₁_cont).congr' hev_avg) (havg_tendsto hg₂_cont)

/-- **Main Density of States Theorem**:
under the local analyticity assumption on $\rho$, fix $0 < \delta < \delta_0$ and $N \ge 0$, and
let $\lambda_0 > 0$ and $C_{N,\delta} > 0$ be as in Theorem 2.1. Then for every $\lambda \ge
\lambda_0$, the root-averaged density of states measure $N_\lambda$ is absolutely continuous on
$\lambda I = (\lambda a, \lambda b)$ with real-analytic density $n_\lambda(E) = \pi^{-1}
\mathrm{Im}\,m_\lambda(E)$, and for every $\xi \in I = (a, b)$,
$$n_\lambda(\lambda\xi) = \sum_{n=0}^N \lambda^{-n-1} a_n(\xi) + r_{N,\lambda}(\xi),$$
where $a_n(\xi) = \pi^{-1}\mathrm{Im}\,M_n(\xi)$, $|r_{N,\lambda}(\xi)| \le \pi^{-1} C_{N,\delta}
\lambda^{-N-2}$, $a_0(\xi) = \rho(\xi)$, and $a_n \equiv 0$ for every odd $n$. -/
theorem exists_strongDisorder_dos_expansion
    {q : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ω : BetheVertex q → Ω → ℝ} {μ : Measure ℝ} {hω_bdd : ∃ B : ℝ, ∀ x ω₀, |ω x ω₀| ≤ B}
    (hω : IsBetheIIDPotential q P ω μ hω_bdd)
    {a b δ₀ δ : ℝ} {ρ : ℂ → ℂ} (hρ : HasLocalAnalyticDensity μ a b δ₀ ρ)
    (hδ : 0 < δ) (hδlt : δ < δ₀) (N : ℕ) :
    ∃ (lam₀ C_Nδ : ℝ) (a_coeff : ℕ → ℝ → ℝ) (n_dos : ℝ → ℝ → ℝ) (r_rem : ℝ → ℝ → ℝ),
      0 < lam₀ ∧ 0 < C_Nδ ∧
      (∀ lam ≥ lam₀,
        (dosMeasure q P ω hω_bdd lam).restrict (Ioo (lam * a) (lam * b)) =
          (volume.restrict (Ioo (lam * a) (lam * b))).withDensity
            (fun E ↦ ENNReal.ofReal (n_dos lam E))) ∧
      (∀ lam ≥ lam₀,
        (dosMeasure q P ω hω_bdd lam).restrict (Ioo (lam * a) (lam * b)) ≪
          volume.restrict (Ioo (lam * a) (lam * b))) ∧
      (∀ lam ≥ lam₀, AnalyticOn ℝ (n_dos lam) (Ioo (lam * a) (lam * b))) ∧
      (∀ lam ≥ lam₀, ∀ ξ ∈ Ioo a b,
        n_dos lam (lam * ξ) =
          (∑ n ∈ Finset.range (N + 1), lam⁻¹ ^ (n + 1) * a_coeff n ξ) + r_rem lam ξ ∧
        |r_rem lam ξ| ≤ Real.pi⁻¹ * C_Nδ * lam⁻¹ ^ (N + 2)) ∧
      (∀ ξ ∈ Ioo a b, a_coeff 0 ξ = (ρ (ξ : ℂ)).re) ∧
      (∀ n, Odd n → ∀ ξ, a_coeff n ξ = 0) := by
  have := hω.isProbabilityMeasure_law
  obtain ⟨C_δ, hC_pos, hC⟩ := exists_bound_continuedSingleSiteTransform hρ hδlt
  set K_δ : ℝ := max 1 C_δ * (δ₀ - δ)⁻¹
  set Q_δ : ℝ := (q + 1 : ℝ) * K_δ
  set lam₀ : ℝ := max (2 * Q_δ + 1) (2 * (q + 1 : ℝ) / δ + 1)
  have hK_pos : 0 < K_δ := mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 C_δ))
    (inv_pos.mpr (sub_pos.mpr hδlt))
  have hQ_pos : 0 < Q_δ := mul_pos (by positivity) hK_pos
  have hlam₀_pos : 0 < lam₀ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hlam₀_Q : ∀ lam ≥ lam₀, 2 * Q_δ < lam := fun lam hlam ↦ by
    have : 2 * Q_δ + 1 ≤ lam := (le_max_left _ _).trans hlam
    linarith
  have hlam₀_δ : ∀ lam ≥ lam₀, 2 * (q + 1 : ℝ) / δ < lam := fun lam hlam ↦ by
    have : 2 * (q + 1 : ℝ) / δ + 1 ≤ lam := (le_max_right _ _).trans hlam
    linarith
  refine ⟨lam₀, 2 * K_δ * Q_δ ^ (N + 1),
    dosExpansionCoeff q μ a b δ₀ ρ,
    dosDensity q μ a b δ₀ ρ,
    dosRemainder q μ a b δ₀ ρ N,
    hlam₀_pos, by positivity,
    fun lam hlam ↦ dosMeasure_restrict_eq_withDensity hω hρ hδ hδlt hC
      (hlam₀_Q lam hlam) (hlam₀_δ lam hlam),
    fun lam hlam ↦ absCont_dosMeasure_restrict hω hρ hδ hδlt hC
      (hlam₀_Q lam hlam) (hlam₀_δ lam hlam),
    fun lam hlam ↦ analyticOn_dosDensity hρ hδ hδlt hC q (hlam₀_Q lam hlam),
    fun lam hlam ξ hξ ↦ ?_,
    fun ξ hξ ↦ dosExpansionCoeff_zero_eq hρ q hξ,
    fun n hn ξ ↦ dosExpansionCoeff_of_odd q μ a b δ₀ ρ hn ξ⟩
  have hlam_ne : lam ≠ 0 := (lt_of_lt_of_le hlam₀_pos hlam).ne'
  exact ⟨dosDensity_mul_eq_sum_add_remainder q μ a b δ₀ ρ N hlam_ne ξ,
    abs_dosRemainder_le hρ.hab hδ hδlt hC q N (hlam₀_Q lam hlam) hξ⟩

private lemma sum_range_two_mul_succ_of_odd_zero (f : ℕ → ℝ) (hf : ∀ n, Odd n → f n = 0)
    (m : ℕ) :
    ∑ n ∈ Finset.range (2 * m + 1 + 1), f n = ∑ j ∈ Finset.range (m + 1), f (2 * j) := by
  induction m with
  | zero =>
      simp [Finset.sum_range_succ, hf 1 (by decide)]
  | succ m ih =>
      calc
        ∑ n ∈ Finset.range (2 * (m + 1) + 1 + 1), f n
            = ∑ n ∈ Finset.range ((2 * m + 1 + 1) + 2), f n := by
              congr 1
        _ = (∑ n ∈ Finset.range (2 * m + 1 + 1), f n) + f (2 * m + 1 + 1) +
              f (2 * m + 1 + 2) := by
              rw [Finset.sum_range_succ, Finset.sum_range_succ]
        _ = (∑ j ∈ Finset.range (m + 1), f (2 * j)) + f (2 * (m + 1)) + 0 := by
              rw [ih, hf (2 * m + 1 + 2) ⟨m + 1, by omega⟩]
              congr 2
        _ = ∑ j ∈ Finset.range (m + 1 + 1), f (2 * j) := by
              rw [add_zero, Finset.sum_range_succ (n := m + 1)]

/-- Even-truncation corollary (Remark 2.4): because all odd coefficients vanish, truncating the
density of states expansion at $a_{2m}$ ($N = 2m + 1$) yields an $O(\lambda^{-2m-3})$
remainder bound. -/
theorem exists_strongDisorder_dos_expansion_even
    {q : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ω : BetheVertex q → Ω → ℝ} {μ : Measure ℝ} {hω_bdd : ∃ B : ℝ, ∀ x ω₀, |ω x ω₀| ≤ B}
    (hω : IsBetheIIDPotential q P ω μ hω_bdd)
    {a b δ₀ δ : ℝ} {ρ : ℂ → ℂ} (hρ : HasLocalAnalyticDensity μ a b δ₀ ρ)
    (hδ : 0 < δ) (hδlt : δ < δ₀) (m : ℕ) :
    ∃ (lam₀ C_mδ : ℝ) (a_coeff : ℕ → ℝ → ℝ) (n_dos : ℝ → ℝ → ℝ) (r_rem : ℝ → ℝ → ℝ),
      0 < lam₀ ∧ 0 < C_mδ ∧
      (∀ lam ≥ lam₀, ∀ ξ ∈ Ioo a b,
        n_dos lam (lam * ξ) =
          (∑ j ∈ Finset.range (m + 1), lam⁻¹ ^ (2 * j + 1) * a_coeff (2 * j) ξ) + r_rem lam ξ ∧
        |r_rem lam ξ| ≤ Real.pi⁻¹ * C_mδ * lam⁻¹ ^ (2 * m + 3)) := by
  obtain ⟨lam₀, C_Nδ, a_coeff, n_dos, r_rem, hlam₀, hC_Nδ, _, _, _, hexp, _, hodd⟩ :=
    exists_strongDisorder_dos_expansion hω hρ hδ hδlt (2 * m + 1)
  refine ⟨lam₀, C_Nδ, a_coeff, n_dos, r_rem, hlam₀, hC_Nδ, fun lam hlam ξ hξ ↦ ?_⟩
  obtain ⟨heq, hbound⟩ := hexp lam hlam ξ hξ
  have hsum_even := sum_range_two_mul_succ_of_odd_zero
    (fun n ↦ lam⁻¹ ^ (n + 1) * a_coeff n ξ)
    (fun n hn ↦ by rw [hodd n hn ξ, mul_zero]) m
  have hbound' : |r_rem lam ξ| ≤ Real.pi⁻¹ * C_Nδ * lam⁻¹ ^ (2 * m + 3) := by
    have hpow : 2 * m + 1 + 2 = 2 * m + 3 := by omega
    rwa [hpow] at hbound
  rw [hsum_even] at heq
  exact ⟨heq, hbound'⟩

end DensityOfStatesExpansion

end Papers.arxiv_2605_00478
