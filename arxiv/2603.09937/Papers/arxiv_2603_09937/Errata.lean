module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Hay, Nir Sharon, "Anchor-Based Function
   Extrapolation with Proven Bounds and Projection Guarantees", arXiv:2603.09937 (v1),
   https://arxiv.org/abs/2603.09937v1. Original paper copyright (c) 2026 Guy Hay, Nir Sharon,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Papers.arxiv_2603_09937.ProbabilisticBounds

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Verified Counterexamples to Two Statement Discrepancies in `arXiv:2603.09937v1`

Provides genuine, standing-assumption-compliant counterexamples on real Lebesgue $L^2$ function
spaces (`X = ℝ`, `μ = volume`) documenting the two statement discrepancies in `arXiv:2603.09937v1`
whose repaired forms are proved in `ExtrapolationBounds.lean` and `ProbabilisticBounds.lean`:

1. **Display `\eqref{eq:prob_bound_root_sphere}` in `\label{prop:prob_spec_bound}` (Section 3.5,
   lines 900--925)**: the compiled display writes
   $\mathbb{P}(E_\Xi(f, g) \le \sqrt{\kappa_{\mathrm{spec}}^\rho}\,E_\Omega(f, g)) \ge \rho$,
   combining squared errors $E_\Xi, E_\Omega$ with the square-rooted quantile factor
   $\sqrt{\kappa_{\mathrm{spec}}^\rho}$. On $\Omega = [-1, 1]$ and $\Xi = [-5, -1] \cup [1, 5]$
   with the classical $L^2([-1, 1])$-orthonormal Legendre polynomial basis
   $\tilde{\phi}_0(x) = 1 / \sqrt{2}$, $\tilde{\phi}_1(x) = \sqrt{3 / 2}\,x$ ($d = 2$), the
   $\Xi$-Gram matrix is $\mathrm{diag}(4, 124)$ (strictly positive definite on both $\Omega$ and
   $\Xi$). Under the Section 3.5 unit-norm isotropic error model at confidence level
   $\rho = 3 / 4 \in (0, 1)$, the literal event
   $\{s \in S^1 : E_\Xi(f, g(s)) \le \sqrt{\kappa_{\mathrm{spec}}^{3/4}}\,E_\Omega(f, g(s))\}$ has
   spherical probability at most $1 / 2 < 3 / 4 = \rho$.
2. **Boundary equality $\hat{M}_\Xi = 1 / d$ in condition `\eqref{eqn:cond_new_kappa}` of
   `\label{theorem:inner_kappa_calculation}` (Section 3.3, lines 612--622)**: condition `(6)`
   (`\eqref{eqn:cond_new_kappa}`) writes
   the weak inequality $\hat{M}_\Xi \le 1 / d$, whereas the proof step dividing by
   $1 - d \hat{M}_\Xi$ (line 662) requires the strict inequality $\hat{M}_\Xi < 1 / d$. On disjoint
   compact intervals $\Omega = [0, 1]$ and $\Xi = [2, 3]$ ($A = \Omega \cup \Xi$, $d = 2$), we
   construct a one-parameter family of smooth ($C^\infty(\mathbb{R})$) bases `erratumInnerBasis ε`
   ($\varepsilon \in (0, 1)$) that are orthonormal on $A = \Omega \cup \Xi$, induce strictly
   positive-definite inner-product norms on both $\Omega$ and $\Xi$, and satisfy
   $\hat{M}_\Xi = 1 / 2 = 1 / d \le 1 / d$, yet achieve arbitrarily large root-error ratios
   $\mathcal{E}_\Xi(f, g) / \mathcal{E}_\Omega(f, g) = \sqrt{(1 - \varepsilon) / \varepsilon}$ as
   $\varepsilon \downarrow 0$ (and at $\varepsilon = 0$, `erratumInnerBasisZero` achieves
   $\mathcal{E}_\Omega(f, g) = 0$ while $\mathcal{E}_\Xi(f, g) = 1 > 0$).

## Main declarations

* `Papers.arxiv_2603_09937.erratumProbBasis`,
  `Papers.arxiv_2603_09937.isDomainOrthonormal_erratumProbBasis`,
  `Papers.arxiv_2603_09937.gramMatrix_erratumProbBasis`,
  `Papers.arxiv_2603_09937.erratum_prob_spec_bound_counterexample`: Legendre polynomial
  counterexample to the literal squared-vs-root hybrid display in `\label{prop:prob_spec_bound}`.
* `Papers.arxiv_2603_09937.erratumInnerBasis`,
  `Papers.arxiv_2603_09937.contDiff_erratumInnerBasis`,
  `Papers.arxiv_2603_09937.isDomainOrthonormal_erratumInnerBasis`,
  `Papers.arxiv_2603_09937.maxDomainNormSq_erratumInnerBasis`,
  `Papers.arxiv_2603_09937.domainNorm_posDef_erratumInnerBasis`,
  `Papers.arxiv_2603_09937.erratum_inner_kappa_unbounded_at_boundary`,
  `Papers.arxiv_2603_09937.erratumInnerBasisZero`,
  `Papers.arxiv_2603_09937.erratum_inner_kappa_zero_denom_counterexample`: smooth counterexamples
  at the boundary $\hat{M}_\Xi = 1 / d$ of `\label{theorem:inner_kappa_calculation}`.

## Source correspondence

* `arXiv_main.tex`:
  - `\label{prop:prob_spec_bound}`, `\label{eq:prob_bound_root_sphere}` (lines 900--925):
    `Papers.arxiv_2603_09937.erratum_prob_spec_bound_counterexample`.
  - `\label{theorem:inner_kappa_calculation}`, `\label{eqn:cond_new_kappa}` (lines 612--622):
    `Papers.arxiv_2603_09937.erratum_inner_kappa_unbounded_at_boundary`,
    `Papers.arxiv_2603_09937.erratum_inner_kappa_zero_denom_counterexample`.

## Formalization Notes

See `README.md#formalization-notes` for full mathematical context and cross-references to the
repaired theorems in `ExtrapolationBounds.lean` and `ProbabilisticBounds.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_09937

open MeasureTheory Metric ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

/-! ### 1. Interval Integration Helpers on Compact Subsets of `ℝ` -/

section IntervalHelpers

private lemma memLp_two_of_continuous_isCompact {K : Set ℝ} (hK : IsCompact K) {u : ℝ → ℝ}
    (hu : Continuous u) :
    MemLp u 2 (volume.restrict K) := by
  have hfin : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hu.continuousOn
  exact MemLp.of_bound hu.aestronglyMeasurable M
    ((ae_restrict_mem hK.measurableSet).mono fun x hx ↦ hM x hx)

private lemma setIntegral_Icc_quadratic {a b : ℝ} (hab : a ≤ b) (c₀ c₁ c₂ : ℝ) :
    (∫ x in Icc a b, (c₀ + c₁ * x + c₂ * x ^ 2)) =
      c₀ * (b - a) + c₁ * ((b ^ 2 - a ^ 2) / 2) + c₂ * ((b ^ 3 - a ^ 3) / 3) := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have hi₀ : IntervalIntegrable (fun _ : ℝ ↦ c₀) volume a b := intervalIntegrable_const
  have hi₁ : IntervalIntegrable (fun x : ℝ ↦ c₁ * x) volume a b :=
    (Continuous.intervalIntegrable (by fun_prop) a b)
  have hi₂ : IntervalIntegrable (fun x : ℝ ↦ c₂ * x ^ 2) volume a b :=
    (Continuous.intervalIntegrable (by fun_prop) a b)
  have hsplit1 : (∫ x in a..b, (c₀ + c₁ * x + c₂ * x ^ 2)) =
      (∫ x in a..b, (c₀ + c₁ * x)) + ∫ x in a..b, c₂ * x ^ 2 :=
    intervalIntegral.integral_add (hi₀.add hi₁) hi₂
  have hsplit2 : (∫ x in a..b, (c₀ + c₁ * x)) =
      (∫ _ in a..b, c₀) + ∫ x in a..b, c₁ * x :=
    intervalIntegral.integral_add hi₀ hi₁
  rw [hsplit1, hsplit2, intervalIntegral.integral_const, smul_eq_mul, mul_comm (b - a) c₀,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_id, integral_pow]
  norm_num

end IntervalHelpers

/-! ### 2. Counterexample to Display `(10)` in Proposition `prop:prob_spec_bound` -/

section ProbSpecCounterexample

/-- Sample domain $\Omega = [-1, 1]$ for the Legendre probabilistic counterexample. -/
def erratumProbOmega : Set ℝ := Icc (-1) 1

/-- Definitional expansion of `Papers.arxiv_2603_09937.erratumProbOmega`. -/
theorem erratumProbOmega_def : erratumProbOmega = Icc (-1) 1 := by rfl

/-- Extrapolation domain $\Xi = [-5, -1] \cup [1, 5]$ for the Legendre probabilistic
counterexample. -/
def erratumProbXi : Set ℝ := Icc (-5) (-1) ∪ Icc 1 5

/-- Definitional expansion of `Papers.arxiv_2603_09937.erratumProbXi`. -/
theorem erratumProbXi_def : erratumProbXi = Icc (-5) (-1) ∪ Icc 1 5 := by rfl

/-- Classical $L^2([-1, 1])$-orthonormal degree-$\le 1$ Legendre polynomial basis
$\tilde{\phi}_0(x) = 1 / \sqrt{2}$, $\tilde{\phi}_1(x) = \sqrt{3 / 2}\,x$. -/
def erratumProbBasis (k : Fin 2) (x : ℝ) : ℝ :=
  if k = 0 then 1 / Real.sqrt 2 else Real.sqrt (3 / 2) * x

/-- Definitional expansion of `Papers.arxiv_2603_09937.erratumProbBasis`. -/
theorem erratumProbBasis_def (k : Fin 2) (x : ℝ) :
    erratumProbBasis k x = if k = 0 then 1 / Real.sqrt 2 else Real.sqrt (3 / 2) * x := by rfl

@[simp, grind =]
theorem erratumProbBasis_zero (x : ℝ) : erratumProbBasis 0 x = 1 / Real.sqrt 2 := by rfl

@[simp, grind =]
theorem erratumProbBasis_one (x : ℝ) : erratumProbBasis 1 x = Real.sqrt (3 / 2) * x := by rfl

/-- Every function in `erratumProbBasis` is infinitely smooth (`ContDiff ℝ (⊤ : ℕ∞)`). -/
theorem contDiff_erratumProbBasis (k : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) (erratumProbBasis k) := by
  fin_cases k
  · exact contDiff_const
  · exact contDiff_const.mul contDiff_id

/-- Continuity of `erratumProbBasis k`. -/
@[fun_prop]
theorem continuous_erratumProbBasis (k : Fin 2) : Continuous (erratumProbBasis k) :=
  (contDiff_erratumProbBasis k).continuous

/-- Square-integrability of `erratumProbBasis` on both `erratumProbOmega` and `erratumProbXi`. -/
theorem memLp_erratumProbBasis :
    (∀ k, MemLp (erratumProbBasis k) 2 (volume.restrict erratumProbOmega)) ∧
      (∀ k, MemLp (erratumProbBasis k) 2 (volume.restrict erratumProbXi)) :=
  ⟨fun k ↦ memLp_two_of_continuous_isCompact isCompact_Icc (continuous_erratumProbBasis k),
    fun k ↦ memLp_two_of_continuous_isCompact (isCompact_Icc.union isCompact_Icc)
      (continuous_erratumProbBasis k)⟩

/-- `erratumProbBasis` is orthonormal on $\Omega = [-1, 1]$. -/
theorem isDomainOrthonormal_erratumProbBasis :
    IsDomainOrthonormal volume erratumProbOmega erratumProbBasis := by
  refine (isDomainOrthonormal_iff volume erratumProbOmega).mpr
    ⟨fun i ↦ ?_, (isDomainOrthogonal_iff volume erratumProbOmega).mpr fun i j hij ↦ ?_⟩
  · fin_cases i
    · simp only [Fin.zero_eta]
      rw [domainInner_def, erratumProbOmega_def]
      have hfun : (fun x : ℝ ↦ erratumProbBasis 0 x * erratumProbBasis 0 x) =
          fun x ↦ (1 / 2 : ℝ) + 0 * x + 0 * x ^ 2 := by
        ext x
        simp only [erratumProbBasis_zero]
        rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
        ring
      rw [hfun, setIntegral_Icc_quadratic (by norm_num)]
      norm_num
    · simp only [Fin.mk_one]
      rw [domainInner_def, erratumProbOmega_def]
      have hfun : (fun x : ℝ ↦ erratumProbBasis 1 x * erratumProbBasis 1 x) =
          fun x ↦ (0 : ℝ) + 0 * x + (3 / 2) * x ^ 2 := by
        ext x
        simp only [erratumProbBasis_one]
        calc Real.sqrt (3 / 2) * x * (Real.sqrt (3 / 2) * x)
            = (Real.sqrt (3 / 2) * Real.sqrt (3 / 2)) * x ^ 2 := by ring
          _ = (0 : ℝ) + 0 * x + (3 / 2) * x ^ 2 := by
              rw [Real.mul_self_sqrt (by norm_num)]
              ring
      rw [hfun, setIntegral_Icc_quadratic (by norm_num)]
      norm_num
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simp only [Fin.zero_eta, Fin.mk_one]
      rw [domainInner_def, erratumProbOmega_def]
      have hfun : (fun x : ℝ ↦ erratumProbBasis 0 x * erratumProbBasis 1 x) =
          fun x ↦ (0 : ℝ) + (1 / Real.sqrt 2 * Real.sqrt (3 / 2)) * x + 0 * x ^ 2 := by
        ext x
        simp only [erratumProbBasis_zero, erratumProbBasis_one]
        ring
      rw [hfun, setIntegral_Icc_quadratic (by norm_num)]
      ring
    · simp only [Fin.zero_eta, Fin.mk_one]
      rw [domainInner_def, erratumProbOmega_def]
      have hfun : (fun x : ℝ ↦ erratumProbBasis 1 x * erratumProbBasis 0 x) =
          fun x ↦ (0 : ℝ) + (1 / Real.sqrt 2 * Real.sqrt (3 / 2)) * x + 0 * x ^ 2 := by
        ext x
        simp only [erratumProbBasis_zero, erratumProbBasis_one]
        ring
      rw [hfun, setIntegral_Icc_quadratic (by norm_num)]
      ring
    · exact absurd rfl hij

/-- The $\Xi$-Gram matrix of `erratumProbBasis` on $\Xi = [-5, -1] \cup [1, 5]$ equals
`Matrix.diagonal ![4, 124]`. -/
theorem gramMatrix_erratumProbBasis :
    gramMatrix volume erratumProbXi erratumProbBasis = Matrix.diagonal ![(4 : ℝ), 124] := by
  have hdisj : Disjoint (Icc (-5 : ℝ) (-1)) (Icc 1 5) :=
    Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by linarith [hx₁.2, hx₂.1]
  have hunion_int (u : ℝ → ℝ) (hu : Continuous u) :
      (∫ x in erratumProbXi, u x) =
        (∫ x in Icc (-5 : ℝ) (-1), u x) + ∫ x in Icc (1 : ℝ) 5, u x := by
    rw [erratumProbXi_def]
    exact setIntegral_union hdisj measurableSet_Icc
      (hu.continuousOn.integrableOn_compact isCompact_Icc)
      (hu.continuousOn.integrableOn_compact isCompact_Icc)
  ext i j
  rw [gramMatrix_apply]
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Matrix.diagonal_apply_eq, Matrix.cons_val_zero]
    rw [domainInner_def, hunion_int _ (by fun_prop)]
    have hfun : (fun x : ℝ ↦ erratumProbBasis 0 x * erratumProbBasis 0 x) =
        fun x ↦ (1 / 2 : ℝ) + 0 * x + 0 * x ^ 2 := by
      ext x
      simp only [erratumProbBasis_zero]
      rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
      ring
    rw [hfun, setIntegral_Icc_quadratic (by norm_num), setIntegral_Icc_quadratic (by norm_num)]
    norm_num
  · simp only [Fin.zero_eta, Fin.mk_one]
    rw [Matrix.diagonal_apply_ne _ Fin.zero_ne_one, domainInner_def, hunion_int _ (by fun_prop)]
    have hfun : (fun x : ℝ ↦ erratumProbBasis 0 x * erratumProbBasis 1 x) =
        fun x ↦ (0 : ℝ) + (1 / Real.sqrt 2 * Real.sqrt (3 / 2)) * x + 0 * x ^ 2 := by
      ext x
      simp only [erratumProbBasis_zero, erratumProbBasis_one]
      ring
    rw [hfun, setIntegral_Icc_quadratic (by norm_num), setIntegral_Icc_quadratic (by norm_num)]
    ring
  · simp only [Fin.zero_eta, Fin.mk_one]
    rw [Matrix.diagonal_apply_ne _ Fin.zero_ne_one.symm, domainInner_def,
      hunion_int _ (by fun_prop)]
    have hfun : (fun x : ℝ ↦ erratumProbBasis 1 x * erratumProbBasis 0 x) =
        fun x ↦ (0 : ℝ) + (1 / Real.sqrt 2 * Real.sqrt (3 / 2)) * x + 0 * x ^ 2 := by
      ext x
      simp only [erratumProbBasis_zero, erratumProbBasis_one]
      ring
    rw [hfun, setIntegral_Icc_quadratic (by norm_num), setIntegral_Icc_quadratic (by norm_num)]
    ring
  · simp only [Fin.mk_one, Matrix.diagonal_apply_eq, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [domainInner_def, hunion_int _ (by fun_prop)]
    have hfun : (fun x : ℝ ↦ erratumProbBasis 1 x * erratumProbBasis 1 x) =
        fun x ↦ (0 : ℝ) + 0 * x + (3 / 2) * x ^ 2 := by
      ext x
      simp only [erratumProbBasis_one]
      calc Real.sqrt (3 / 2) * x * (Real.sqrt (3 / 2) * x)
          = (Real.sqrt (3 / 2) * Real.sqrt (3 / 2)) * x ^ 2 := by ring
        _ = (0 : ℝ) + 0 * x + (3 / 2) * x ^ 2 := by
            rw [Real.mul_self_sqrt (by norm_num)]
            ring
    rw [hfun, setIntegral_Icc_quadratic (by norm_num), setIntegral_Icc_quadratic (by norm_num)]
    norm_num

/-- Strict positive definiteness of $\|\cdot\|_\Xi$ on
`Submodule.span ℝ (Set.range erratumProbBasis)`. -/
theorem domainNorm_posDef_erratumProbBasis :
    ∀ u ∈ Submodule.span ℝ (Set.range erratumProbBasis),
      domainNorm volume erratumProbXi u = 0 → u = 0 := by
  intro u hu hnorm
  have hsq : domainSqNorm volume erratumProbXi u = 0 := by
    rw [← sq_domainNorm, hnorm, zero_pow two_ne_zero]
  have hspan : u ∈ Submodule.span ℝ {erratumProbBasis 0, erratumProbBasis 1} := by
    have hrng : Set.range erratumProbBasis = {erratumProbBasis 0, erratumProbBasis 1} := by
      ext f
      simp [Fin.exists_fin_two, eq_comm]
    rwa [hrng] at hu
  rw [Submodule.mem_span_pair] at hspan
  obtain ⟨c₀, c₁, rfl⟩ := hspan
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![c₀, c₁]
  have hsum : c₀ • erratumProbBasis 0 + c₁ • erratumProbBasis 1 =
      ∑ k : Fin 2, c k • erratumProbBasis k := by
    rw [Fin.sum_univ_two]
    rfl
  rw [hsum, domainSqNorm_sum_smul_eq_inner_gramMatrix volume erratumProbXi
    memLp_erratumProbBasis.2 c, gramMatrix_erratumProbBasis] at hsq
  have hquad : ⟪c, (Matrix.diagonal ![(4 : ℝ), 124]).toEuclideanLin c⟫_ℝ =
      4 * c₀ ^ 2 + 124 * c₁ ^ 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simp [c, dotProduct, Fin.sum_univ_two, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec_diagonal]
    ring
  rw [hquad] at hsq
  have hc₀ : c₀ = 0 := by nlinarith [sq_nonneg c₀, sq_nonneg c₁]
  have hc₁ : c₁ = 0 := by nlinarith [sq_nonneg c₀, sq_nonneg c₁]
  simp [hc₀, hc₁]

/-- Counterexample to the hybrid squared-error / square-rooted-quantile inequality: on
$\Omega = [-1, 1]$ and $\Xi = [-5, -1] \cup [1, 5]$ with the orthonormal Legendre basis
`erratumProbBasis`, target $f = 0$, unit-norm isotropic predictor
$g(s) = -\sum_k s_k \tilde{\phi}_k$, and confidence level $\rho = 3 / 4 \in (0, 1)$, the event
$E_\Xi(f, g(s)) \le \sqrt{\kappa_{\mathrm{spec}}^{3/4}}\,E_\Omega(f, g(s))$ has spherical
probability strictly below $\rho = 3 / 4$ (at most $1 / 2$). -/
theorem erratum_prob_spec_bound_counterexample :
    let f : ℝ → ℝ := 0
    let g : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ → ℝ :=
      fun s ↦ -∑ k : Fin 2, ((s : EuclideanSpace ℝ (Fin 2)) k) • erratumProbBasis k
    let G := gramMatrix volume erratumProbXi erratumProbBasis
    let ρ : ℝ := 3 / 4
    IsDomainOrthonormal volume erratumProbOmega erratumProbBasis ∧
      (∀ u ∈ Submodule.span ℝ (Set.range erratumProbBasis),
        domainNorm volume erratumProbXi u = 0 → u = 0) ∧
      (∀ s, f ∈ Submodule.span ℝ (Set.range erratumProbBasis) ∧
        g s ∈ Submodule.span ℝ (Set.range erratumProbBasis) ∧
        f - g s = ∑ k : Fin 2, (1 * (s : EuclideanSpace ℝ (Fin 2)) k) • erratumProbBasis k) ∧
      ρ ∈ Ioo (0 : ℝ) 1 ∧
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))).real
        {s | domainSqError volume erratumProbXi f (g s) ≤
          Real.sqrt (probSpectralKappaQuantile G ρ) *
            domainSqError volume erratumProbOmega f (g s)} < ρ := by
  dsimp only
  set f : ℝ → ℝ := 0
  set g : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ → ℝ :=
    fun s ↦ -∑ k : Fin 2, ((s : EuclideanSpace ℝ (Fin 2)) k) • erratumProbBasis k
  set G := gramMatrix volume erratumProbXi erratumProbBasis
  set ρ : ℝ := 3 / 4
  set σ := uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))
  have hρ : ρ ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hiso : ∀ s : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      f - g s = ∑ k : Fin 2, (1 * (s : EuclideanSpace ℝ (Fin 2)) k) • erratumProbBasis k := by
    intro s
    simp [f, g]
  refine ⟨isDomainOrthonormal_erratumProbBasis, domainNorm_posDef_erratumProbBasis, ?_, hρ, ?_⟩
  · intro s
    refine ⟨Submodule.zero_mem _, Submodule.neg_mem _ (Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)), hiso s⟩
  have hG_opNorm : ‖G‖ ≤ 124 := by
    have hschur := Matrix.l2_opNorm_le_maxRowL1_of_isHermitian
      (isHermitian_gramMatrix volume erratumProbXi erratumProbBasis)
    refine hschur.trans ((Matrix.maxRowL1Norm_le_iff G).mpr ⟨by norm_num, fun i ↦ ?_⟩)
    dsimp [G]
    rw [Matrix.rowL1Norm_def, Fin.sum_univ_two, gramMatrix_erratumProbBasis]
    fin_cases i
    · simp; norm_num
    · simp
  have hQ_le : probSpectralKappaQuantile G ρ ≤ 124 :=
    (probSpectralKappaQuantile_mem_Icc
      (posSemidef_gramMatrix volume erratumProbXi memLp_erratumProbBasis.2) hρ).2.trans hG_opNorm
  have hsqrtQ_lt : Real.sqrt (probSpectralKappaQuantile G ρ) < 12 := by
    calc Real.sqrt (probSpectralKappaQuantile G ρ)
        ≤ Real.sqrt 124 := Real.sqrt_le_sqrt hQ_le
      _ < Real.sqrt 144 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 12 := by rw [show (144 : ℝ) = 12 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hΩ_one : ∀ s : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      domainSqError volume erratumProbOmega f (g s) = 1 := fun s ↦ by
    rw [domainSqError_eq_domainSqNorm_sub, hiso s,
      domainSqNorm_sum_smul_of_isDomainOrthonormal volume erratumProbOmega
        memLp_erratumProbBasis.1 isDomainOrthonormal_erratumProbBasis]
    have hn := norm_eq_of_mem_sphere s
    have hsq := EuclideanSpace.norm_sq_eq (s : EuclideanSpace ℝ (Fin 2))
    rw [hn, one_pow] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq.symm
  have hΞ_eq : ∀ s : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      domainSqError volume erratumProbXi f (g s) =
        4 + 120 * ((s : EuclideanSpace ℝ (Fin 2)) 1) ^ 2 := fun s ↦ by
    rw [domainSqError_eq_domainSqNorm_sub, hiso s]
    have hvec : (∑ k : Fin 2, (1 * (s : EuclideanSpace ℝ (Fin 2)) k) • erratumProbBasis k) =
        ∑ k : Fin 2, ((s : EuclideanSpace ℝ (Fin 2)) k) • erratumProbBasis k := by
      simp
    rw [hvec, domainSqNorm_sum_smul_eq_inner_gramMatrix volume erratumProbXi
      memLp_erratumProbBasis.2 (s : EuclideanSpace ℝ (Fin 2)), gramMatrix_erratumProbBasis]
    have hn := norm_eq_of_mem_sphere s
    have hsq := EuclideanSpace.norm_sq_eq (s : EuclideanSpace ℝ (Fin 2))
    rw [hn, one_pow, Fin.sum_univ_two] at hsq
    simp only [Real.norm_eq_abs, sq_abs] at hsq
    have hquad : ⟪(s : EuclideanSpace ℝ (Fin 2)),
        (Matrix.diagonal ![(4 : ℝ), 124]).toEuclideanLin (s : EuclideanSpace ℝ (Fin 2))⟫_ℝ =
        4 * ((s : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 +
          124 * ((s : EuclideanSpace ℝ (Fin 2)) 1) ^ 2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      simp [dotProduct, Fin.sum_univ_two, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.mulVec_diagonal]
      ring
    rw [hquad]
    linarith
  let A : Set (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    {s | ((s : EuclideanSpace ℝ (Fin 2)) 1) ^ 2 < 1 / 2}
  let B : Set (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    {s | 1 / 2 < ((s : EuclideanSpace ℝ (Fin 2)) 1) ^ 2}
  have hsubA : {s | domainSqError volume erratumProbXi f (g s) ≤
      Real.sqrt (probSpectralKappaQuantile G ρ) *
        domainSqError volume erratumProbOmega f (g s)} ⊆ A := by
    intro s hs
    simp only [Set.mem_ofPred_eq, hΞ_eq s, hΩ_one s, mul_one] at hs
    simp only [A, Set.mem_ofPred_eq]
    linarith
  have hA_meas : MeasurableSet A :=
    isOpen_lt (((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val).pow 2)
      continuous_const |>.measurableSet
  have hB_meas : MeasurableSet B :=
    isOpen_lt continuous_const
      (((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val).pow 2) |>.measurableSet
  let T : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 2) 1)
  let Ts : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    Subtype.map T fun x hx ↦ by simpa using hx
  have hTs_meas : Measurable Ts := T.continuous.measurable.subtype_map _
  have hpreB : Ts ⁻¹' B = A := by
    ext s
    simp only [Set.mem_preimage, B, A, Set.mem_ofPred_eq, Ts, Subtype.map_coe]
    have hT1 : T (s : EuclideanSpace ℝ (Fin 2)) 1 = (s : EuclideanSpace ℝ (Fin 2)) 0 := by
      simp [T]
    rw [hT1]
    have hn := norm_eq_of_mem_sphere s
    have hsq := EuclideanSpace.norm_sq_eq (s : EuclideanSpace ℝ (Fin 2))
    rw [hn, one_pow, Fin.sum_univ_two] at hsq
    simp only [Real.norm_eq_abs, sq_abs] at hsq
    constructor <;> intro h <;> linarith
  have hAB_eq : σ.real B = σ.real A := by
    have hmap : σ.map Ts = σ := T.map_uniformSphereMeasure
    calc σ.real B = (σ.map Ts).real B := by rw [hmap]
      _ = σ.real (Ts ⁻¹' B) := map_measureReal_apply hTs_meas hB_meas
      _ = σ.real A := by rw [hpreB]
  have hdisjAB : Disjoint A B :=
    Set.disjoint_left.mpr fun s hsA hsB ↦ by
      simp only [A, B, Set.mem_ofPred_eq] at hsA hsB
      linarith
  have hsum_le : σ.real A + σ.real B ≤ 1 := by
    rw [← measureReal_union hdisjAB hB_meas]
    exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  have hA_le : σ.real A ≤ 1 / 2 := by linarith
  calc σ.real {s | domainSqError volume erratumProbXi f (g s) ≤
        Real.sqrt (probSpectralKappaQuantile G ρ) *
          domainSqError volume erratumProbOmega f (g s)}
      ≤ σ.real A := measureReal_mono hsubA
    _ ≤ 1 / 2 := hA_le
    _ < ρ := by norm_num [ρ]

end ProbSpecCounterexample

/-! ### 3. Smooth Boundary Counterexamples to $\hat{M}_\Xi = 1 / d$ -/

section InnerKappaCounterexample

/-- Sample domain $\Omega = [0, 1]$ for the inner-domain boundary counterexample. -/
def erratumInnerOmega : Set ℝ := Icc 0 1

/-- Definitional expansion of `Papers.arxiv_2603_09937.erratumInnerOmega`. -/
theorem erratumInnerOmega_def : erratumInnerOmega = Icc 0 1 := by rfl

/-- Extrapolation domain $\Xi = [2, 3]$ for the inner-domain boundary counterexample. -/
def erratumInnerXi : Set ℝ := Icc 2 3

/-- Definitional expansion of `Papers.arxiv_2603_09937.erratumInnerXi`. -/
theorem erratumInnerXi_def : erratumInnerXi = Icc 2 3 := by rfl

/-- Smooth step-interpolated constant mode equal to $\sqrt{\varepsilon}$ on $[0, 1]$ and
$\sqrt{1 - \varepsilon}$ on $[2, 3]$. -/
def smoothMode0 (ε x : ℝ) : ℝ :=
  (1 - Real.smoothTransition (x - 1)) * Real.sqrt ε +
    Real.smoothTransition (x - 1) * Real.sqrt (1 - ε)

/-- Definitional expansion of `Papers.arxiv_2603_09937.smoothMode0`. -/
theorem smoothMode0_def (ε x : ℝ) :
    smoothMode0 ε x =
      (1 - Real.smoothTransition (x - 1)) * Real.sqrt ε +
        Real.smoothTransition (x - 1) * Real.sqrt (1 - ε) := by rfl

/-- Smooth mean-zero linear carrier equal to $\sqrt{3}(2x - 1)$ on $[0, 1]$ and
$\sqrt{3}(2x - 5)$ on $[2, 3]$. -/
def smoothLinearWave (x : ℝ) : ℝ :=
  Real.sqrt 3 * ((1 - Real.smoothTransition (x - 1)) * (2 * x - 1) +
    Real.smoothTransition (x - 1) * (2 * x - 5))

/-- Definitional expansion of `Papers.arxiv_2603_09937.smoothLinearWave`. -/
theorem smoothLinearWave_def (x : ℝ) :
    smoothLinearWave x =
      Real.sqrt 3 * ((1 - Real.smoothTransition (x - 1)) * (2 * x - 1) +
        Real.smoothTransition (x - 1) * (2 * x - 5)) := by rfl

/-- Smooth mean-zero second mode orthogonal to `smoothMode0` on both $[0, 1]$ and $[2, 3]$. -/
def smoothMode1 (ε x : ℝ) : ℝ :=
  ((1 - Real.smoothTransition (x - 1)) * Real.sqrt (1 - ε) +
    Real.smoothTransition (x - 1) * Real.sqrt ε) * smoothLinearWave x

/-- Definitional expansion of `Papers.arxiv_2603_09937.smoothMode1`. -/
theorem smoothMode1_def (ε x : ℝ) :
    smoothMode1 ε x =
      ((1 - Real.smoothTransition (x - 1)) * Real.sqrt (1 - ε) +
        Real.smoothTransition (x - 1) * Real.sqrt ε) * smoothLinearWave x := by rfl

/-- Smooth ($C^\infty(\mathbb{R})$) two-element basis on $\Omega = [0, 1]$ and $\Xi = [2, 3]$
parameterized by $\varepsilon \in [0, 1]$, obtained by a $45^\circ$ orthogonal rotation of two
decoupled smooth modes. -/
def erratumInnerBasis (ε : ℝ) (k : Fin 2) (x : ℝ) : ℝ :=
  if k = 0 then (smoothMode0 ε x + smoothMode1 ε x) / Real.sqrt 2
  else (smoothMode0 ε x - smoothMode1 ε x) / Real.sqrt 2

/-- Definitional expansion of `Papers.arxiv_2603_09937.erratumInnerBasis`. -/
theorem erratumInnerBasis_def (ε : ℝ) (k : Fin 2) (x : ℝ) :
    erratumInnerBasis ε k x =
      if k = 0 then (smoothMode0 ε x + smoothMode1 ε x) / Real.sqrt 2
      else (smoothMode0 ε x - smoothMode1 ε x) / Real.sqrt 2 := by rfl

@[simp, grind =]
theorem erratumInnerBasis_zero (ε x : ℝ) :
    erratumInnerBasis ε 0 x = (smoothMode0 ε x + smoothMode1 ε x) / Real.sqrt 2 := by rfl

@[simp, grind =]
theorem erratumInnerBasis_one (ε x : ℝ) :
    erratumInnerBasis ε 1 x = (smoothMode0 ε x - smoothMode1 ε x) / Real.sqrt 2 := by rfl

/-- Boundary-zero specialization `erratumInnerBasisZero = erratumInnerBasis 0`. -/
def erratumInnerBasisZero : Fin 2 → ℝ → ℝ := erratumInnerBasis 0

/-- Definitional expansion of `Papers.arxiv_2603_09937.erratumInnerBasisZero`. -/
theorem erratumInnerBasisZero_def : erratumInnerBasisZero = erratumInnerBasis 0 := by rfl

/-- Every function in `erratumInnerBasis ε` is infinitely smooth (`ContDiff ℝ (⊤ : ℕ∞)` on `ℝ`). -/
theorem contDiff_erratumInnerBasis (ε : ℝ) (k : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (erratumInnerBasis ε k) := by
  have hχ : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ Real.smoothTransition (x - 1)) :=
    (@Real.smoothTransition.contDiff ⊤).comp (contDiff_id.sub contDiff_const)
  have hm0 : ContDiff ℝ (⊤ : ℕ∞) (smoothMode0 ε) :=
    ((contDiff_const.sub hχ).mul contDiff_const).add (hχ.mul contDiff_const)
  have hwave : ContDiff ℝ (⊤ : ℕ∞) smoothLinearWave :=
    contDiff_const.mul (((contDiff_const.sub hχ).mul
      ((contDiff_const.mul contDiff_id).sub contDiff_const)).add
      (hχ.mul ((contDiff_const.mul contDiff_id).sub contDiff_const)))
  have hm1 : ContDiff ℝ (⊤ : ℕ∞) (smoothMode1 ε) :=
    (((contDiff_const.sub hχ).mul contDiff_const).add (hχ.mul contDiff_const)).mul hwave
  fin_cases k
  · dsimp only
    change ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ (smoothMode0 ε x + smoothMode1 ε x) / Real.sqrt 2)
    exact (hm0.add hm1).div_const _
  · dsimp only
    change ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ (smoothMode0 ε x - smoothMode1 ε x) / Real.sqrt 2)
    exact (hm0.sub hm1).div_const _

/-- Square-integrability of `erratumInnerBasis ε` on $A = \Omega \cup \Xi$. -/
theorem memLp_erratumInnerBasis (ε : ℝ) (k : Fin 2) :
    MemLp (erratumInnerBasis ε k) 2 (volume.restrict (erratumInnerOmega ∪ erratumInnerXi)) :=
  memLp_two_of_continuous_isCompact (isCompact_Icc.union isCompact_Icc)
    (contDiff_erratumInnerBasis ε k).continuous

private lemma smoothMode_on_omega {ε x : ℝ} (hx : x ∈ erratumInnerOmega) :
    smoothMode0 ε x = Real.sqrt ε ∧
      smoothMode1 ε x = Real.sqrt (1 - ε) * Real.sqrt 3 * (2 * x - 1) := by
  have hx1 : x - 1 ≤ 0 := by linarith [hx.2]
  have h0 : Real.smoothTransition (x - 1) = 0 := Real.smoothTransition.zero_of_nonpos hx1
  simp only [smoothMode0_def, smoothMode1_def, smoothLinearWave_def, h0]
  exact ⟨by ring, by ring⟩

private lemma smoothMode_on_xi {ε x : ℝ} (hx : x ∈ erratumInnerXi) :
    smoothMode0 ε x = Real.sqrt (1 - ε) ∧
      smoothMode1 ε x = Real.sqrt ε * Real.sqrt 3 * (2 * x - 5) := by
  have hx1 : 1 ≤ x - 1 := by linarith [hx.1]
  have h1 : Real.smoothTransition (x - 1) = 1 := Real.smoothTransition.one_of_one_le hx1
  simp only [smoothMode0_def, smoothMode1_def, smoothLinearWave_def, h1]
  exact ⟨by ring, by ring⟩

private lemma domainInner_erratumInnerBasis_omega {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (i j : Fin 2) :
    domainInner volume erratumInnerOmega (erratumInnerBasis ε i) (erratumInnerBasis ε j) =
      if i = j then 1 / 2 else (2 * ε - 1) / 2 := by
  have h1m : 0 ≤ 1 - ε := sub_nonneg.mpr hε1
  have hoff : domainInner volume erratumInnerOmega
      (erratumInnerBasis ε 0) (erratumInnerBasis ε 1) = (2 * ε - 1) / 2 := by
    rw [domainInner_def]
    have hcongr : EqOn (fun x ↦ erratumInnerBasis ε 0 x * erratumInnerBasis ε 1 x)
        (fun x ↦ ((ε - 3 * (1 - ε)) / 2) + (6 * (1 - ε)) * x + (-6 * (1 - ε)) * x ^ 2)
        erratumInnerOmega := by
      intro x hx
      dsimp only
      obtain ⟨hm0, hm1⟩ := smoothMode_on_omega (ε := ε) hx
      rw [erratumInnerBasis_zero, erratumInnerBasis_one, hm0, hm1]
      calc ((Real.sqrt ε + Real.sqrt (1 - ε) * Real.sqrt 3 * (2 * x - 1)) / Real.sqrt 2) *
              ((Real.sqrt ε - Real.sqrt (1 - ε) * Real.sqrt 3 * (2 * x - 1)) / Real.sqrt 2)
          = (Real.sqrt ε ^ 2 -
              Real.sqrt (1 - ε) ^ 2 * Real.sqrt 3 ^ 2 * (2 * x - 1) ^ 2) /
              Real.sqrt 2 ^ 2 := by ring
        _ = _ := by
            rw [Real.sq_sqrt hε0, Real.sq_sqrt h1m, Real.sq_sqrt (by norm_num),
              Real.sq_sqrt (by norm_num)]
            ring
    rw [erratumInnerOmega_def] at hcongr ⊢
    rw [setIntegral_congr_fun measurableSet_Icc hcongr, setIntegral_Icc_quadratic zero_le_one]
    ring
  fin_cases i <;> fin_cases j
  · change domainInner volume erratumInnerOmega (erratumInnerBasis ε 0)
      (erratumInnerBasis ε 0) = 1 / 2
    rw [domainInner_def]
    have hcongr : EqOn (fun x ↦ erratumInnerBasis ε 0 x * erratumInnerBasis ε 0 x)
        (fun x ↦ ((ε + 3 * (1 - ε) - 2 * Real.sqrt ε * Real.sqrt (1 - ε) * Real.sqrt 3) / 2) +
          ((4 * Real.sqrt ε * Real.sqrt (1 - ε) * Real.sqrt 3 - 12 * (1 - ε)) / 2) * x +
          (6 * (1 - ε)) * x ^ 2) erratumInnerOmega := by
      intro x hx
      dsimp only
      obtain ⟨hm0, hm1⟩ := smoothMode_on_omega (ε := ε) hx
      rw [erratumInnerBasis_zero, hm0, hm1]
      calc ((Real.sqrt ε + Real.sqrt (1 - ε) * Real.sqrt 3 * (2 * x - 1)) / Real.sqrt 2) *
              ((Real.sqrt ε + Real.sqrt (1 - ε) * Real.sqrt 3 * (2 * x - 1)) / Real.sqrt 2)
          = (Real.sqrt ε ^ 2 +
              2 * Real.sqrt ε * Real.sqrt (1 - ε) * Real.sqrt 3 * (2 * x - 1) +
              Real.sqrt (1 - ε) ^ 2 * Real.sqrt 3 ^ 2 * (2 * x - 1) ^ 2) /
              Real.sqrt 2 ^ 2 := by ring
        _ = _ := by
            rw [Real.sq_sqrt hε0, Real.sq_sqrt h1m, Real.sq_sqrt (by norm_num),
              Real.sq_sqrt (by norm_num)]
            ring
    rw [erratumInnerOmega_def] at hcongr ⊢
    rw [setIntegral_congr_fun measurableSet_Icc hcongr, setIntegral_Icc_quadratic zero_le_one]
    ring
  · exact hoff
  · change domainInner volume erratumInnerOmega (erratumInnerBasis ε 1)
      (erratumInnerBasis ε 0) = (2 * ε - 1) / 2
    rwa [domainInner_comm]
  · change domainInner volume erratumInnerOmega (erratumInnerBasis ε 1)
      (erratumInnerBasis ε 1) = 1 / 2
    rw [domainInner_def]
    have hcongr : EqOn (fun x ↦ erratumInnerBasis ε 1 x * erratumInnerBasis ε 1 x)
        (fun x ↦ ((ε + 3 * (1 - ε) + 2 * Real.sqrt ε * Real.sqrt (1 - ε) * Real.sqrt 3) / 2) +
          ((-4 * Real.sqrt ε * Real.sqrt (1 - ε) * Real.sqrt 3 - 12 * (1 - ε)) / 2) * x +
          (6 * (1 - ε)) * x ^ 2) erratumInnerOmega := by
      intro x hx
      dsimp only
      obtain ⟨hm0, hm1⟩ := smoothMode_on_omega (ε := ε) hx
      rw [erratumInnerBasis_one, hm0, hm1]
      calc ((Real.sqrt ε - Real.sqrt (1 - ε) * Real.sqrt 3 * (2 * x - 1)) / Real.sqrt 2) *
              ((Real.sqrt ε - Real.sqrt (1 - ε) * Real.sqrt 3 * (2 * x - 1)) / Real.sqrt 2)
          = (Real.sqrt ε ^ 2 -
              2 * Real.sqrt ε * Real.sqrt (1 - ε) * Real.sqrt 3 * (2 * x - 1) +
              Real.sqrt (1 - ε) ^ 2 * Real.sqrt 3 ^ 2 * (2 * x - 1) ^ 2) /
              Real.sqrt 2 ^ 2 := by ring
        _ = _ := by
            rw [Real.sq_sqrt hε0, Real.sq_sqrt h1m, Real.sq_sqrt (by norm_num),
              Real.sq_sqrt (by norm_num)]
            ring
    rw [erratumInnerOmega_def] at hcongr ⊢
    rw [setIntegral_congr_fun measurableSet_Icc hcongr, setIntegral_Icc_quadratic zero_le_one]
    ring

private lemma domainInner_erratumInnerBasis_xi {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (i j : Fin 2) :
    domainInner volume erratumInnerXi (erratumInnerBasis ε i) (erratumInnerBasis ε j) =
      if i = j then 1 / 2 else (1 - 2 * ε) / 2 := by
  have h1m : 0 ≤ 1 - ε := sub_nonneg.mpr hε1
  have hoff : domainInner volume erratumInnerXi
      (erratumInnerBasis ε 0) (erratumInnerBasis ε 1) = (1 - 2 * ε) / 2 := by
    rw [domainInner_def]
    have hcongr : EqOn (fun x ↦ erratumInnerBasis ε 0 x * erratumInnerBasis ε 1 x)
        (fun x ↦ (((1 - ε) - 75 * ε) / 2) + (30 * ε) * x + (-6 * ε) * x ^ 2)
        erratumInnerXi := by
      intro x hx
      dsimp only
      obtain ⟨hm0, hm1⟩ := smoothMode_on_xi (ε := ε) hx
      rw [erratumInnerBasis_zero, erratumInnerBasis_one, hm0, hm1]
      calc ((Real.sqrt (1 - ε) + Real.sqrt ε * Real.sqrt 3 * (2 * x - 5)) / Real.sqrt 2) *
              ((Real.sqrt (1 - ε) - Real.sqrt ε * Real.sqrt 3 * (2 * x - 5)) / Real.sqrt 2)
          = (Real.sqrt (1 - ε) ^ 2 -
              Real.sqrt ε ^ 2 * Real.sqrt 3 ^ 2 * (2 * x - 5) ^ 2) /
              Real.sqrt 2 ^ 2 := by ring
        _ = _ := by
            rw [Real.sq_sqrt hε0, Real.sq_sqrt h1m, Real.sq_sqrt (by norm_num),
              Real.sq_sqrt (by norm_num)]
            ring
    rw [erratumInnerXi_def] at hcongr ⊢
    rw [setIntegral_congr_fun measurableSet_Icc hcongr, setIntegral_Icc_quadratic (by norm_num)]
    ring
  fin_cases i <;> fin_cases j
  · change domainInner volume erratumInnerXi (erratumInnerBasis ε 0)
      (erratumInnerBasis ε 0) = 1 / 2
    rw [domainInner_def]
    have hcongr : EqOn (fun x ↦ erratumInnerBasis ε 0 x * erratumInnerBasis ε 0 x)
        (fun x ↦
          (((1 - ε) + 75 * ε - 10 * Real.sqrt (1 - ε) * Real.sqrt ε * Real.sqrt 3) / 2) +
          ((4 * Real.sqrt (1 - ε) * Real.sqrt ε * Real.sqrt 3 - 60 * ε) / 2) * x +
          (6 * ε) * x ^ 2) erratumInnerXi := by
      intro x hx
      dsimp only
      obtain ⟨hm0, hm1⟩ := smoothMode_on_xi (ε := ε) hx
      rw [erratumInnerBasis_zero, hm0, hm1]
      calc ((Real.sqrt (1 - ε) + Real.sqrt ε * Real.sqrt 3 * (2 * x - 5)) / Real.sqrt 2) *
              ((Real.sqrt (1 - ε) + Real.sqrt ε * Real.sqrt 3 * (2 * x - 5)) / Real.sqrt 2)
          = (Real.sqrt (1 - ε) ^ 2 +
              2 * Real.sqrt (1 - ε) * Real.sqrt ε * Real.sqrt 3 * (2 * x - 5) +
              Real.sqrt ε ^ 2 * Real.sqrt 3 ^ 2 * (2 * x - 5) ^ 2) /
              Real.sqrt 2 ^ 2 := by ring
        _ = _ := by
            rw [Real.sq_sqrt hε0, Real.sq_sqrt h1m, Real.sq_sqrt (by norm_num),
              Real.sq_sqrt (by norm_num)]
            ring
    rw [erratumInnerXi_def] at hcongr ⊢
    rw [setIntegral_congr_fun measurableSet_Icc hcongr, setIntegral_Icc_quadratic (by norm_num)]
    ring
  · exact hoff
  · change domainInner volume erratumInnerXi (erratumInnerBasis ε 1)
      (erratumInnerBasis ε 0) = (1 - 2 * ε) / 2
    rwa [domainInner_comm]
  · change domainInner volume erratumInnerXi (erratumInnerBasis ε 1)
      (erratumInnerBasis ε 1) = 1 / 2
    rw [domainInner_def]
    have hcongr : EqOn (fun x ↦ erratumInnerBasis ε 1 x * erratumInnerBasis ε 1 x)
        (fun x ↦
          (((1 - ε) + 75 * ε + 10 * Real.sqrt (1 - ε) * Real.sqrt ε * Real.sqrt 3) / 2) +
          ((-4 * Real.sqrt (1 - ε) * Real.sqrt ε * Real.sqrt 3 - 60 * ε) / 2) * x +
          (6 * ε) * x ^ 2) erratumInnerXi := by
      intro x hx
      dsimp only
      obtain ⟨hm0, hm1⟩ := smoothMode_on_xi (ε := ε) hx
      rw [erratumInnerBasis_one, hm0, hm1]
      calc ((Real.sqrt (1 - ε) - Real.sqrt ε * Real.sqrt 3 * (2 * x - 5)) / Real.sqrt 2) *
              ((Real.sqrt (1 - ε) - Real.sqrt ε * Real.sqrt 3 * (2 * x - 5)) / Real.sqrt 2)
          = (Real.sqrt (1 - ε) ^ 2 -
              2 * Real.sqrt (1 - ε) * Real.sqrt ε * Real.sqrt 3 * (2 * x - 5) +
              Real.sqrt ε ^ 2 * Real.sqrt 3 ^ 2 * (2 * x - 5) ^ 2) /
              Real.sqrt 2 ^ 2 := by ring
        _ = _ := by
            rw [Real.sq_sqrt hε0, Real.sq_sqrt h1m, Real.sq_sqrt (by norm_num),
              Real.sq_sqrt (by norm_num)]
            ring
    rw [erratumInnerXi_def] at hcongr ⊢
    rw [setIntegral_congr_fun measurableSet_Icc hcongr, setIntegral_Icc_quadratic (by norm_num)]
    ring

/-- For every $\varepsilon \in [0, 1]$, `erratumInnerBasis ε` is orthonormal on
$A = \Omega \cup \Xi = [0, 1] \cup [2, 3]$. -/
theorem isDomainOrthonormal_erratumInnerBasis {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    IsDomainOrthonormal volume (erratumInnerOmega ∪ erratumInnerXi) (erratumInnerBasis ε) := by
  have hdisj : Disjoint erratumInnerOmega erratumInnerXi :=
    Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by linarith [hx₁.2, hx₂.1]
  have hunion_inner (i j : Fin 2) :
      domainInner volume (erratumInnerOmega ∪ erratumInnerXi)
          (erratumInnerBasis ε i) (erratumInnerBasis ε j) =
        domainInner volume erratumInnerOmega (erratumInnerBasis ε i) (erratumInnerBasis ε j) +
          domainInner volume erratumInnerXi (erratumInnerBasis ε i) (erratumInnerBasis ε j) := by
    rw [domainInner_def, domainInner_def, domainInner_def]
    have hcont : Continuous (fun x ↦ erratumInnerBasis ε i x * erratumInnerBasis ε j x) :=
      (contDiff_erratumInnerBasis ε i).continuous.mul (contDiff_erratumInnerBasis ε j).continuous
    exact setIntegral_union hdisj measurableSet_Icc
      (hcont.continuousOn.integrableOn_compact isCompact_Icc)
      (hcont.continuousOn.integrableOn_compact isCompact_Icc)
  refine (isDomainOrthonormal_iff volume (erratumInnerOmega ∪ erratumInnerXi)).mpr
    ⟨fun i ↦ ?_,
      (isDomainOrthogonal_iff volume (erratumInnerOmega ∪ erratumInnerXi)).mpr fun i j hij ↦ ?_⟩
  · rw [hunion_inner i i, domainInner_erratumInnerBasis_omega hε0 hε1 i i,
      domainInner_erratumInnerBasis_xi hε0 hε1 i i]
    simp only [↓reduceIte]
    norm_num
  · rw [hunion_inner i j, domainInner_erratumInnerBasis_omega hε0 hε1 i j,
      domainInner_erratumInnerBasis_xi hε0 hε1 i j, ite_eq_right hij, ite_eq_right hij]
    ring

/-- For every $\varepsilon \in [0, 1]$, `maxDomainNormSq volume erratumInnerXi (erratumInnerBasis ε)
= 1 / 2` (attaining the boundary $\hat{M}_\Xi = 1 / d$ for $d = 2$). -/
theorem maxDomainNormSq_erratumInnerBasis {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    maxDomainNormSq volume erratumInnerXi (erratumInnerBasis ε) = 1 / 2 := by
  have hsq : ∀ k : Fin 2, domainSqNorm volume erratumInnerXi (erratumInnerBasis ε k) = 1 / 2 := by
    intro k
    rw [domainSqNorm_eq_domainInner_self, domainInner_erratumInnerBasis_xi hε0 hε1 k k]
    simp only [↓reduceIte]
  apply le_antisymm
  · rw [maxDomainNormSq_def, Finset.sup'_le_iff]
    intro k _
    rw [hsq k]
  · simpa [hsq 0] using
      domainSqNorm_le_maxDomainNormSq volume erratumInnerXi (erratumInnerBasis ε) 0

/-- For every interior parameter $\varepsilon \in (0, 1)$, both `domainNorm volume Ω` and
`domainNorm volume Ξ` are strictly positive definite on `span (range (erratumInnerBasis ε))`. -/
theorem domainNorm_posDef_erratumInnerBasis {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (∀ u ∈ Submodule.span ℝ (Set.range (erratumInnerBasis ε)),
        domainNorm volume erratumInnerOmega u = 0 → u = 0) ∧
      (∀ u ∈ Submodule.span ℝ (Set.range (erratumInnerBasis ε)),
        domainNorm volume erratumInnerXi u = 0 → u = 0) := by
  have hspan_pair (u : ℝ → ℝ) (hu : u ∈ Submodule.span ℝ (Set.range (erratumInnerBasis ε))) :
      ∃ c₀ c₁ : ℝ, c₀ • erratumInnerBasis ε 0 + c₁ • erratumInnerBasis ε 1 = u := by
    have hrng : Set.range (erratumInnerBasis ε) =
        {erratumInnerBasis ε 0, erratumInnerBasis ε 1} := by
      ext f
      simp [Fin.exists_fin_two, eq_comm]
    rw [hrng, Submodule.mem_span_pair] at hu
    exact hu
  have hmemΩ : ∀ k, MemLp (erratumInnerBasis ε k) 2 (volume.restrict erratumInnerOmega) :=
    fun k ↦ (memLp_erratumInnerBasis ε k).mono_measure
      (Measure.restrict_mono subset_union_left le_rfl)
  have hmemΞ : ∀ k, MemLp (erratumInnerBasis ε k) 2 (volume.restrict erratumInnerXi) :=
    fun k ↦ (memLp_erratumInnerBasis ε k).mono_measure
      (Measure.restrict_mono subset_union_right le_rfl)
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  constructor
  · intro u hu hnorm
    obtain ⟨c₀, c₁, rfl⟩ := hspan_pair u hu
    have hsq : domainSqNorm volume erratumInnerOmega
        (c₀ • erratumInnerBasis ε 0 + c₁ • erratumInnerBasis ε 1) = 0 := by
      rw [← sq_domainNorm, hnorm, zero_pow two_ne_zero]
    let c : Fin 2 → ℝ := ![c₀, c₁]
    have hsum : c₀ • erratumInnerBasis ε 0 + c₁ • erratumInnerBasis ε 1 =
        ∑ k : Fin 2, c k • erratumInnerBasis ε k := by
      rw [Fin.sum_univ_two]
      rfl
    rw [hsum, domainSqNorm_sum_smul volume erratumInnerOmega hmemΩ c,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at hsq
    simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one,
      domainInner_erratumInnerBasis_omega hε0.le hε1.le, ↓reduceIte, h01, h10] at hsq
    have hpos_form : ε * ((c₀ + c₁) / Real.sqrt 2) ^ 2 +
        (1 - ε) * ((c₀ - c₁) / Real.sqrt 2) ^ 2 = 0 := by
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      calc ε * ((c₀ + c₁) / Real.sqrt 2) ^ 2 + (1 - ε) * ((c₀ - c₁) / Real.sqrt 2) ^ 2
          = (ε * (c₀ + c₁) ^ 2 + (1 - ε) * (c₀ - c₁) ^ 2) / Real.sqrt 2 ^ 2 := by ring
        _ = (ε * (c₀ + c₁) ^ 2 + (1 - ε) * (c₀ - c₁) ^ 2) / 2 := by rw [h2]
        _ = _ := by linarith
    have h1m_pos : 0 < 1 - ε := sub_pos.mpr hε1
    have hsum0 : (c₀ + c₁) / Real.sqrt 2 = 0 := by
      have hsq0 : ((c₀ + c₁) / Real.sqrt 2) ^ 2 = 0 := by
        nlinarith [sq_nonneg ((c₀ + c₁) / Real.sqrt 2), sq_nonneg ((c₀ - c₁) / Real.sqrt 2)]
      exact sq_eq_zero_iff.mp hsq0
    have hdiff0 : (c₀ - c₁) / Real.sqrt 2 = 0 := by
      have hsq0 : ((c₀ - c₁) / Real.sqrt 2) ^ 2 = 0 := by
        nlinarith [sq_nonneg ((c₀ + c₁) / Real.sqrt 2), sq_nonneg ((c₀ - c₁) / Real.sqrt 2)]
      exact sq_eq_zero_iff.mp hsq0
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    have hc_plus : c₀ + c₁ = 0 := (div_eq_zero_iff.mp hsum0).resolve_right hs2
    have hc_minus : c₀ - c₁ = 0 := (div_eq_zero_iff.mp hdiff0).resolve_right hs2
    have hc₀ : c₀ = 0 := by linarith
    have hc₁ : c₁ = 0 := by linarith
    simp [hc₀, hc₁]
  · intro u hu hnorm
    obtain ⟨c₀, c₁, rfl⟩ := hspan_pair u hu
    have hsq : domainSqNorm volume erratumInnerXi
        (c₀ • erratumInnerBasis ε 0 + c₁ • erratumInnerBasis ε 1) = 0 := by
      rw [← sq_domainNorm, hnorm, zero_pow two_ne_zero]
    let c : Fin 2 → ℝ := ![c₀, c₁]
    have hsum : c₀ • erratumInnerBasis ε 0 + c₁ • erratumInnerBasis ε 1 =
        ∑ k : Fin 2, c k • erratumInnerBasis ε k := by
      rw [Fin.sum_univ_two]
      rfl
    rw [hsum, domainSqNorm_sum_smul volume erratumInnerXi hmemΞ c,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at hsq
    simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one,
      domainInner_erratumInnerBasis_xi hε0.le hε1.le, ↓reduceIte, h01, h10] at hsq
    have hpos_form : (1 - ε) * ((c₀ + c₁) / Real.sqrt 2) ^ 2 +
        ε * ((c₀ - c₁) / Real.sqrt 2) ^ 2 = 0 := by
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      calc (1 - ε) * ((c₀ + c₁) / Real.sqrt 2) ^ 2 + ε * ((c₀ - c₁) / Real.sqrt 2) ^ 2
          = ((1 - ε) * (c₀ + c₁) ^ 2 + ε * (c₀ - c₁) ^ 2) / Real.sqrt 2 ^ 2 := by ring
        _ = ((1 - ε) * (c₀ + c₁) ^ 2 + ε * (c₀ - c₁) ^ 2) / 2 := by rw [h2]
        _ = _ := by linarith
    have h1m_pos : 0 < 1 - ε := sub_pos.mpr hε1
    have hsum0 : (c₀ + c₁) / Real.sqrt 2 = 0 := by
      have hsq0 : ((c₀ + c₁) / Real.sqrt 2) ^ 2 = 0 := by
        nlinarith [sq_nonneg ((c₀ + c₁) / Real.sqrt 2), sq_nonneg ((c₀ - c₁) / Real.sqrt 2)]
      exact sq_eq_zero_iff.mp hsq0
    have hdiff0 : (c₀ - c₁) / Real.sqrt 2 = 0 := by
      have hsq0 : ((c₀ - c₁) / Real.sqrt 2) ^ 2 = 0 := by
        nlinarith [sq_nonneg ((c₀ + c₁) / Real.sqrt 2), sq_nonneg ((c₀ - c₁) / Real.sqrt 2)]
      exact sq_eq_zero_iff.mp hsq0
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    have hc_plus : c₀ + c₁ = 0 := (div_eq_zero_iff.mp hsum0).resolve_right hs2
    have hc_minus : c₀ - c₁ = 0 := (div_eq_zero_iff.mp hdiff0).resolve_right hs2
    have hc₀ : c₀ = 0 := by linarith
    have hc₁ : c₁ = 0 := by linarith
    simp [hc₀, hc₁]

/-- Positive-definite smooth boundary counterexample to weak inequality $\hat{M}_\Xi \le 1 / d$ in
the inner-domain bound: for every proposed finite bound $C \in \mathbb{R}$, there exists
$\varepsilon \in (0, 1)$ such that the $C^\infty(\mathbb{R})$ basis `erratumInnerBasis ε` on
disjoint compact intervals $\Omega = [0, 1]$ and $\Xi = [2, 3]$ ($d = 2$) is orthonormal on
$A = \Omega \cup \Xi$, induces strictly positive-definite norms on both $\Omega$ and $\Xi$, and
satisfies $\hat{M}_\Xi = 1 / 2 \le 1 / 2$, yet admits $f, g \in \mathrm{span}(\hat{\phi})$ with
$0 < \mathcal{E}_\Omega(f, g)$ and $C \cdot \mathcal{E}_\Omega(f, g) < \mathcal{E}_\Xi(f, g)$. -/
theorem erratum_inner_kappa_unbounded_at_boundary (C : ℝ) :
    ∃ ε ∈ Ioo (0 : ℝ) 1,
      let φ := erratumInnerBasis ε
      (∀ k, ContDiff ℝ (⊤ : ℕ∞) (φ k)) ∧
      IsDomainOrthonormal volume (erratumInnerOmega ∪ erratumInnerXi) φ ∧
      maxDomainNormSq volume erratumInnerXi φ ≤ 1 / (2 : ℝ) ∧
      (∀ u ∈ Submodule.span ℝ (Set.range φ),
        domainNorm volume erratumInnerOmega u = 0 → u = 0) ∧
      (∀ u ∈ Submodule.span ℝ (Set.range φ),
        domainNorm volume erratumInnerXi u = 0 → u = 0) ∧
      ∃ f ∈ Submodule.span ℝ (Set.range φ), ∃ g ∈ Submodule.span ℝ (Set.range φ),
        0 < domainRootError volume erratumInnerOmega f g ∧
        C * domainRootError volume erratumInnerOmega f g <
          domainRootError volume erratumInnerXi f g := by
  set M : ℝ := max C 0
  have hM_nn : 0 ≤ M := le_max_right C 0
  set ε : ℝ := 1 / (M ^ 2 + 2)
  have hden_pos : 0 < M ^ 2 + 2 := by positivity
  have hε0 : 0 < ε := div_pos one_pos hden_pos
  have hε1 : ε < 1 := (div_lt_one hden_pos).mpr (by nlinarith)
  refine ⟨ε, ⟨hε0, hε1⟩, ?_⟩
  dsimp only
  set φ := erratumInnerBasis ε
  obtain ⟨hpdΩ, hpdΞ⟩ := domainNorm_posDef_erratumInnerBasis hε0 hε1
  refine ⟨contDiff_erratumInnerBasis ε,
    isDomainOrthonormal_erratumInnerBasis hε0.le hε1.le,
    (maxDomainNormSq_erratumInnerBasis hε0.le hε1.le).le, hpdΩ, hpdΞ, ?_⟩
  let r : ℝ := 1 / Real.sqrt 2
  let f : ℝ → ℝ := r • φ 0 + r • φ 1
  have hf_mem : f ∈ Submodule.span ℝ (Set.range φ) :=
    Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  have hf_eq : f = smoothMode0 ε := by
    ext x
    simp only [f, r, φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, erratumInnerBasis_zero,
      erratumInnerBasis_one]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc 1 / Real.sqrt 2 * ((smoothMode0 ε x + smoothMode1 ε x) / Real.sqrt 2) +
            1 / Real.sqrt 2 * ((smoothMode0 ε x - smoothMode1 ε x) / Real.sqrt 2)
        = 2 * smoothMode0 ε x / (Real.sqrt 2 * Real.sqrt 2) := by ring
      _ = smoothMode0 ε x := by rw [h2]; ring
  have hΩ_err : domainRootError volume erratumInnerOmega f 0 = Real.sqrt ε := by
    have hsq : domainSqError volume erratumInnerOmega f 0 = ε := by
      rw [domainSqError_def, hf_eq]
      have hcongr : EqOn (fun x ↦ (smoothMode0 ε x - (0 : ℝ → ℝ) x) ^ 2)
          (fun x ↦ ε + 0 * x + 0 * x ^ 2) erratumInnerOmega := by
        intro x hx
        dsimp only
        rw [(smoothMode_on_omega hx).1]
        simp [Real.sq_sqrt hε0.le]
      rw [erratumInnerOmega_def] at hcongr ⊢
      rw [setIntegral_congr_fun measurableSet_Icc hcongr, setIntegral_Icc_quadratic zero_le_one]
      ring
    rw [← sqrt_domainSqError, hsq]
  have hΞ_err : domainRootError volume erratumInnerXi f 0 = Real.sqrt (1 - ε) := by
    have hsq : domainSqError volume erratumInnerXi f 0 = 1 - ε := by
      rw [domainSqError_def, hf_eq]
      have hcongr : EqOn (fun x ↦ (smoothMode0 ε x - (0 : ℝ → ℝ) x) ^ 2)
          (fun x ↦ (1 - ε) + 0 * x + 0 * x ^ 2) erratumInnerXi := by
        intro x hx
        dsimp only
        rw [(smoothMode_on_xi hx).1]
        simp [Real.sq_sqrt (sub_pos.mpr hε1).le]
      rw [erratumInnerXi_def] at hcongr ⊢
      rw [setIntegral_congr_fun measurableSet_Icc hcongr, setIntegral_Icc_quadratic (by norm_num)]
      ring
    rw [← sqrt_domainSqError, hsq]
  refine ⟨f, hf_mem, 0, Submodule.zero_mem _, by rw [hΩ_err]; exact Real.sqrt_pos.mpr hε0, ?_⟩
  rw [hΩ_err, hΞ_err]
  have hCM : C * Real.sqrt ε ≤ M * Real.sqrt ε :=
    mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.sqrt_nonneg _)
  refine hCM.trans_lt ?_
  have hsq_lt : (M * Real.sqrt ε) ^ 2 < Real.sqrt (1 - ε) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hε0.le, Real.sq_sqrt (sub_pos.mpr hε1).le]
    dsimp [ε]
    field_simp [hden_pos.ne']
    linarith
  exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) hsq_lt

/-- Single-basis smooth counterexample at $\varepsilon = 0$ (`erratumInnerBasisZero`): on
$\Omega = [0, 1]$ and $\Xi = [2, 3]$ ($d = 2$), `erratumInnerBasisZero` is $C^\infty(\mathbb{R})$,
orthonormal on $A = \Omega \cup \Xi$, and satisfies $\hat{M}_\Xi = 1 / 2 \le 1 / 2$, yet admits
$f, g \in \mathrm{span}(\hat{\phi})$ with $\mathcal{E}_\Omega(f, g) = 0$ and
$\mathcal{E}_\Xi(f, g) = 1 > 0$, refuting $\exists C : \mathbb{R},\;
\mathcal{E}_\Xi(f, g) \le C \cdot \mathcal{E}_\Omega(f, g)$. -/
theorem erratum_inner_kappa_zero_denom_counterexample :
    (∀ k, ContDiff ℝ (⊤ : ℕ∞) (erratumInnerBasisZero k)) ∧
      IsDomainOrthonormal volume (erratumInnerOmega ∪ erratumInnerXi) erratumInnerBasisZero ∧
      maxDomainNormSq volume erratumInnerXi erratumInnerBasisZero ≤ 1 / (2 : ℝ) ∧
      ∃ f ∈ Submodule.span ℝ (Set.range erratumInnerBasisZero),
        ∃ g ∈ Submodule.span ℝ (Set.range erratumInnerBasisZero),
          domainRootError volume erratumInnerOmega f g = 0 ∧
          domainRootError volume erratumInnerXi f g = 1 ∧
          ¬ ∃ C : ℝ,
            domainRootError volume erratumInnerXi f g ≤
              C * domainRootError volume erratumInnerOmega f g := by
  refine ⟨contDiff_erratumInnerBasis 0,
    isDomainOrthonormal_erratumInnerBasis le_rfl zero_le_one,
    (maxDomainNormSq_erratumInnerBasis le_rfl zero_le_one).le, ?_⟩
  let r : ℝ := 1 / Real.sqrt 2
  let f : ℝ → ℝ := r • erratumInnerBasisZero 0 + r • erratumInnerBasisZero 1
  have hf_mem : f ∈ Submodule.span ℝ (Set.range erratumInnerBasisZero) :=
    Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  have hf_eq : f = smoothMode0 0 := by
    ext x
    simp only [f, r, erratumInnerBasisZero_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      erratumInnerBasis_zero, erratumInnerBasis_one]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc 1 / Real.sqrt 2 * ((smoothMode0 0 x + smoothMode1 0 x) / Real.sqrt 2) +
            1 / Real.sqrt 2 * ((smoothMode0 0 x - smoothMode1 0 x) / Real.sqrt 2)
        = 2 * smoothMode0 0 x / (Real.sqrt 2 * Real.sqrt 2) := by ring
      _ = smoothMode0 0 x := by rw [h2]; ring
  have hΩ_err : domainRootError volume erratumInnerOmega f 0 = 0 := by
    have hsq : domainSqError volume erratumInnerOmega f 0 = 0 := by
      rw [domainSqError_def, hf_eq]
      have hcongr : EqOn (fun x ↦ (smoothMode0 0 x - (0 : ℝ → ℝ) x) ^ 2)
          (fun _ ↦ 0) erratumInnerOmega := by
        intro x hx
        dsimp only
        rw [(smoothMode_on_omega hx).1]
        simp
      rw [erratumInnerOmega_def] at hcongr ⊢
      rw [setIntegral_congr_fun measurableSet_Icc hcongr, integral_zero]
    rw [← sqrt_domainSqError, hsq, Real.sqrt_zero]
  have hΞ_err : domainRootError volume erratumInnerXi f 0 = 1 := by
    have hsq : domainSqError volume erratumInnerXi f 0 = 1 := by
      rw [domainSqError_def, hf_eq]
      have hcongr : EqOn (fun x ↦ (smoothMode0 0 x - (0 : ℝ → ℝ) x) ^ 2)
          (fun x ↦ (1 : ℝ) + 0 * x + 0 * x ^ 2) erratumInnerXi := by
        intro x hx
        dsimp only
        rw [(smoothMode_on_xi hx).1]
        simp
      rw [erratumInnerXi_def] at hcongr ⊢
      rw [setIntegral_congr_fun measurableSet_Icc hcongr, setIntegral_Icc_quadratic (by norm_num)]
      ring
    rw [← sqrt_domainSqError, hsq, Real.sqrt_one]
  refine ⟨f, hf_mem, 0, Submodule.zero_mem _, hΩ_err, hΞ_err, ?_⟩
  rintro ⟨C, hC⟩
  rw [hΩ_err, hΞ_err, mul_zero] at hC
  linarith

end InnerKappaCounterexample

end Papers.arxiv_2603_09937
