module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Othmane Aboussaad, Adam Miraoui, Boumediene Hamzi, Houman Owhadi, "Adaptive Kernel Selection for
Kernelized Diffusion Maps", arXiv:2604.18402 (v1), https://arxiv.org/abs/2604.18402v1, published in
Physica A: Statistical Mechanics and its Applications 700 (2026) 131853,
https://doi.org/10.1016/j.physa.2026.131853. Original paper copyright (c) 2026 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2604_18402.NystromKDM

/-!
# Cross-Validation Consistency and Rayleigh-Quotient Equivalence for KDM

Formalization of Sections 4.6 and 4.7 of Othmane Aboussaad, Adam Miraoui, Boumediene Hamzi, and
Houman Owhadi, *Adaptive Kernel Selection for Kernelized Diffusion Maps* (`arXiv:2604.18402v1`),
under standard Lean axioms:

1. **Population Risk, Empirical CV Score, and Selector**: the population top-$r$ eigenvalue risk
   $R(k,\sigma) = -\sum_{j=1}^r \mu_j^\infty(k,\sigma)$, the $F$-fold empirical CV score
   $\widehat{R}_N(k,\sigma) = -\frac{1}{F}\sum_{f=1}^F \sum_{j=1}^r
   \widehat{\mu}_j^{(f)}(k,\sigma)$, the minimizer predicate `IsCVMinimizer`, and canonical
   finite-dictionary selector `cvSelector`.
2. **Consistency of Finite-Dictionary CV Selection**: deterministic error propagation
   $|\widehat{R}_N(c) - R(c)| \le r t$, per-candidate risk concentration
   $\mathbb{P}(|\widehat{R}_N(c) - R(c)| > r t) \le 2 r F \exp(-c N_f t^2)$, margin recovery under
   uniform approximation $< \Delta / 2$, the exact finite-sample union bound
   $2 M r F \exp(-c N_f \Delta^2 / (4 r^2))$ for arbitrary $F \ge 1$, the single-fold ($F = 1$)
   specialization $2 M r \exp(-c N_f \Delta^2 / (4 r^2))$, the deflated finite-sample bound
   $2 M r \exp(-c' N_f \Delta^2 / (4 r^2))$ for $c' \in (0, c)$ and large $N_f$, and convergence
   in probability to the population optimum as $N_f \to \infty$.
3. **Rayleigh-Quotient Cross-Validation and Equivalence**: scalar, RKHS operator, and Nyström
   matrix generalized Rayleigh quotients (`rayleighQuotient`, `rkhsRayleighQuotient`,
   `nystromRayleighQuotient`), exact equivalence with generalized eigenvalues on empirical RKHS
   operators and Nyström matrix pencils, the held-out Rayleigh CV score
   $\widehat{R}_N^{\mathrm{ray}}$, perturbation bounds for Rayleigh quotients and operator
   quadratic forms, exponential consistency and convergence in probability of held-out Rayleigh CV
   under Rayleigh-quotient or test-fold operator and training-fold eigenfunction concentration,
   and consistency of the spectral-gap ratio CV variant.

## Main declarations

- **Population risk, empirical CV score, and selector**: `popRisk`, `popRisk_def`,
  `popRisk_eq_eigLoss`, `popRisk_zero`, `empCVScore`, `empCVScore_def`,
  `empCVScore_eq_avg_eigLoss`, `empCVScore_one`, `empCVScore_zero_modes`, `IsCVMinimizer`,
  `isCVMinimizer_def`, `isCVMinimizer_iff`, `cvSelector`, `cvSelector_def`,
  `cvSelector_isCVMinimizer`, `eq_of_isCVMinimizer_of_strict_min`, `cvSelector_eq_of_strict_min`.
- **Deterministic error and margin selection**: `abs_empCVScore_sub_popRisk_le`,
  `eq_of_isCVMinimizer_of_score_margin`, `eq_of_isCVMinimizer_of_margin`.
- **Consistency of finite-dictionary CV selection**: `prob_abs_empCVScore_sub_popRisk_gt_le`,
  `cv_consistency_union_bound`, `cv_consistency_single_fold`, `cv_consistency_deflated_bound`,
  `cv_consistency_asymptotic`, `cvSelector_consistency_union_bound`.
- **Rayleigh-quotient CV and equivalence**: `rayleighQuotient`, `rayleighQuotient_def`,
  `rkhsRayleighQuotient`, `rkhsRayleighQuotient_def`, `empGenEigenpair_eq_rkhsRayleighQuotient`,
  `nystromRayleighQuotient`, `nystromRayleighQuotient_def`, `nystromRayleighQuotient_eq_eigval`,
  `mixPencilEigenpair_eq_nystromRayleighQuotient`,
  `rkhsRayleighQuotient_landmarkElem_eq_nystromRayleighQuotient`, `heldOutRayleighCVScore`,
  `heldOutRayleighCVScore_def`, `heldOutRayleighCVScore_one`, `rkhsHeldOutRayleighCVScore`,
  `rkhsHeldOutRayleighCVScore_def`, `nystromHeldOutRayleighCVScore`,
  `nystromHeldOutRayleighCVScore_def`,
  `nystromHeldOutRayleighCVScore_eq_empCVScore_of_eigenpair`,
  `abs_heldOutRayleighCVScore_sub_popRisk_le`, `rayleigh_quotient_sub_le`,
  `abs_inner_op_sub_le`, `rayleighEffectiveRate`, `rayleighEffectiveRate_pos`,
  `quadFormEffectiveRate`, `quadFormEffectiveRate_pos`, `rkhsRayleighEffectiveRate`,
  `rkhsRayleighEffectiveRate_pos`, `rayleigh_cv_consistency_of_rayleigh_conc`,
  `rayleigh_cv_consistency_single_fold`, `rayleigh_cv_consistency_of_operator_conc`,
  `rkhs_rayleigh_cv_consistency_of_operator_conc`, `rkhs_rayleigh_cv_consistency_asymptotic`.
- **Spectral-gap ratio CV and non-vacuity witnesses**: `popGapRisk`, `popGapRisk_def`,
  `empGapCVScore`, `empGapCVScore_def`, `gap_cv_consistency`, `cv_selection_fin_two_witness`,
  `nystrom_rayleigh_fin_two_witness`.

## Source correspondence

Corresponds to `main_19042026.tex` (`arXiv:2604.18402v1`):
- Subsection `\label{subsec:consistency}`
  (`\eqref{eq:pop-risk}`--`\eqref{eq:cv-consistency-bound}`): `popRisk`, `empCVScore`,
  `IsCVMinimizer`, `cvSelector`,
  `abs_empCVScore_sub_popRisk_le`, `prob_abs_empCVScore_sub_popRisk_gt_le`,
  `eq_of_isCVMinimizer_of_margin`, `cv_consistency_union_bound`, `cv_consistency_single_fold`,
  `cv_consistency_deflated_bound`, `cv_consistency_asymptotic`.
- Remark `\label{rem:gap-cv-preferred}`: `popGapRisk`, `empGapCVScore`, `gap_cv_consistency`.
- Subsection `\label{subsec:rayleigh-cv}` (`\eqref{eq:rayleigh-def}`--`\eqref{eq:rayleigh-cv}`):
  `rayleighQuotient`, `rkhsRayleighQuotient`,
  `empGenEigenpair_eq_rkhsRayleighQuotient`, `nystromRayleighQuotient`,
  `nystromRayleighQuotient_eq_eigval`, `mixPencilEigenpair_eq_nystromRayleighQuotient`,
  `heldOutRayleighCVScore`, `rkhsHeldOutRayleighCVScore`, `nystromHeldOutRayleighCVScore`,
  `rayleigh_quotient_sub_le`, `abs_inner_op_sub_le`,
  `rayleigh_cv_consistency_of_rayleigh_conc`, `rayleigh_cv_consistency_of_operator_conc`,
  `rkhs_rayleigh_cv_consistency_of_operator_conc`, `rkhs_rayleigh_cv_consistency_asymptotic`.

## Formalization Notes

Two statement discrepancies in Sections 4.6 and 4.7 are documented and resolved faithfully:
1. In `\label{thm:cv-consistency}` (`main_19042026.tex`, line 828), the union bound over $r$
   eigenvalues and $F$ folds writes $2 r F \exp(-c N_f t^2) \le 2 r \exp(-c N_f t^2)$ invoking
   $F \ge 1$, whereas $F \ge 1$ yields the reverse inequality when $F \ge 2$. Here
   `prob_abs_empCVScore_sub_popRisk_gt_le` and `cv_consistency_union_bound` prove the exact
   finite-sample bounds $2 r F \exp(-c N_f t^2)$ and
   $2 M r F \exp(-c N_f \Delta^2 / (4 r^2))$ for all $F \ge 1$, `cv_consistency_single_fold`
   recovers the $F$-free bound `\eqref{eq:cv-consistency-bound}` when $F = 1$, and
   `cv_consistency_deflated_bound` / `cv_consistency_asymptotic` prove that for any
   $c' \in (0, c)$ and $N_f \ge 4 r^2 \ln F / ((c - c') \Delta^2)$ the error probability is at
   most $2 M r \exp(-c' N_f \Delta^2 / (4 r^2))$ and converges to $0$ as $N_f \to \infty$.
2. In `\label{prop:rayleigh-eigval-equiv}` (`main_19042026.tex`, lines 877--887), the proposition
   is stated under the assumptions of `\label{thm:cv-consistency}` (which only assume
   concentration of the in-fold eigenvalues $\widehat{\mu}_j^{(f)}(k, \sigma)$), whereas its
   proof relies on concentration of the held-out test-fold Rayleigh quotients around
   $\mu_j^\infty(k, \sigma)$ via training-fold eigenfunction and test-fold operator convergence.
   Here `rayleigh_cv_consistency_of_rayleigh_conc` states held-out Rayleigh CV consistency
   directly under test-fold Rayleigh quotient concentration, while
   `rayleigh_cv_consistency_of_operator_conc`,
   `rkhs_rayleigh_cv_consistency_of_operator_conc`, and
   `rkhs_rayleigh_cv_consistency_asymptotic` derive it from test-fold operator and training-fold
   eigenfunction concentration bounds via `rayleigh_quotient_sub_le` and `abs_inner_op_sub_le`.
-/

@[expose] public section
noncomputable section
open scoped InnerProductSpace Matrix
namespace KernelizedDiffusionMaps

/-! ### 1. Population Risk, Empirical Cross-Validation Score, and Selector -/

section CVScoreAndSelector

/-- Population cross-validation risk $R(c) = -\sum_{j=1}^r \mu_j^\infty(c)$ for a candidate
kernel $c$, given its top-$r$ population KDM eigenvalues $\mu_1^\infty(c), \dots, \mu_r^\infty(c)$.
-/
def popRisk {M : Type*} (r : ℕ) (μInf : M → Fin r → ℝ) (cand : M) : ℝ :=
  - ∑ j : Fin r, μInf cand j

/-- Unfolding formula for `popRisk`. -/
theorem popRisk_def {M : Type*} (r : ℕ) (μInf : M → Fin r → ℝ) (cand : M) :
    popRisk r μInf cand = - ∑ j : Fin r, μInf cand j := rfl

/-- `popRisk` coincides with the spectral outer-loop objective `eigLoss` evaluated on the
population eigenvalues. -/
theorem popRisk_eq_eigLoss {M : Type*} (r : ℕ) (μInf : M → Fin r → ℝ) (cand : M) :
    popRisk r μInf cand = eigLoss (μInf cand) := rfl

/-- `popRisk` vanishes when `r = 0`. -/
@[simp]
theorem popRisk_zero {M : Type*} (μInf : M → Fin 0 → ℝ) (cand : M) :
    popRisk 0 μInf cand = 0 := by simp [popRisk]

/-- Empirical $F$-fold cross-validation risk
$\widehat{R}_N(c) = -\frac{1}{F} \sum_{f=1}^F \sum_{j=1}^r \widehat{\mu}_j^{(f)}(c)$
for a candidate kernel $c$ across $F$ held-out folds. -/
def empCVScore {Ω M : Type*} (F r : ℕ)
    (μHat : Fin F → M → Fin r → Ω → ℝ) (cand : M) (ω : Ω) : ℝ :=
  - ((F : ℝ)⁻¹ * ∑ f : Fin F, ∑ j : Fin r, μHat f cand j ω)

/-- Unfolding formula for `empCVScore`. -/
theorem empCVScore_def {Ω M : Type*} (F r : ℕ)
    (μHat : Fin F → M → Fin r → Ω → ℝ) (cand : M) (ω : Ω) :
    empCVScore F r μHat cand ω =
      - ((F : ℝ)⁻¹ * ∑ f : Fin F, ∑ j : Fin r, μHat f cand j ω) := rfl

/-- `empCVScore` is the fold-average of the per-fold spectral losses `eigLoss`. -/
theorem empCVScore_eq_avg_eigLoss {Ω M : Type*} (F r : ℕ)
    (μHat : Fin F → M → Fin r → Ω → ℝ) (cand : M) (ω : Ω) :
    empCVScore F r μHat cand ω =
      (F : ℝ)⁻¹ * ∑ f : Fin F, eigLoss (fun j ↦ μHat f cand j ω) := by
  simp only [empCVScore_def, eigLoss_def, Finset.sum_neg_distrib, mul_neg]

/-- For a single fold (`F = 1`), `empCVScore` reduces to the negative sum of the top-$r$
eigenvalue estimates. -/
@[simp]
theorem empCVScore_one {Ω M : Type*} (r : ℕ)
    (μHat : Fin 1 → M → Fin r → Ω → ℝ) (cand : M) (ω : Ω) :
    empCVScore 1 r μHat cand ω = - ∑ j : Fin r, μHat 0 cand j ω := by simp [empCVScore]

/-- `empCVScore` vanishes when `r = 0`. -/
@[simp]
theorem empCVScore_zero_modes {Ω M : Type*} (F : ℕ)
    (μHat : Fin F → M → Fin 0 → Ω → ℝ) (cand : M) (ω : Ω) :
    empCVScore F 0 μHat cand ω = 0 := by simp [empCVScore]

/-- `IsCVMinimizer score cStar` asserts that `cStar` achieves the global minimum of `score`
over all candidates in `M`. -/
def IsCVMinimizer {M : Type*} (score : M → ℝ) (cStar : M) : Prop :=
  ∀ c : M, score cStar ≤ score c

/-- Unfolding formula for `IsCVMinimizer`. -/
theorem isCVMinimizer_def {M : Type*} (score : M → ℝ) (cStar : M) :
    IsCVMinimizer score cStar = (∀ c : M, score cStar ≤ score c) := rfl

/-- Characterization of `IsCVMinimizer`. -/
@[simp, grind =]
theorem isCVMinimizer_iff {M : Type*} {score : M → ℝ} {cStar : M} :
    IsCVMinimizer score cStar ↔ ∀ c : M, score cStar ≤ score c := Iff.rfl

/-- Canonical cross-validation minimizer
$\widehat{c} \in \mathrm{argmin}_{c \in M} \mathrm{score}(c)$ over a finite nonempty candidate
dictionary `M`. -/
def cvSelector {M : Type*} [Fintype M] [Nonempty M] (score : M → ℝ) : M :=
  (Finset.exists_min_image Finset.univ score Finset.univ_nonempty).choose

/-- Unfolding formula for `cvSelector`. -/
theorem cvSelector_def {M : Type*} [Fintype M] [Nonempty M] (score : M → ℝ) :
    cvSelector score =
      (Finset.exists_min_image Finset.univ score Finset.univ_nonempty).choose := rfl

/-- `cvSelector score` is always a global minimizer of `score` over `M`. -/
theorem cvSelector_isCVMinimizer {M : Type*} [Fintype M] [Nonempty M] (score : M → ℝ) :
    IsCVMinimizer score (cvSelector score) := fun c ↦
  (Finset.exists_min_image Finset.univ score Finset.univ_nonempty).choose_spec.2
    c (Finset.mem_univ c)

/-- Any global minimizer of `score` coincides with a strict global minimizer `cStar`. -/
theorem eq_of_isCVMinimizer_of_strict_min {M : Type*} {score : M → ℝ} {cStar cHat : M}
    (hStrict : ∀ c : M, c ≠ cStar → score cStar < score c)
    (hMin : IsCVMinimizer score cHat) : cHat = cStar := by
  by_contra hne; exact not_lt_of_ge (hMin cStar) (hStrict cHat hne)

/-- `cvSelector score` equals `cStar` whenever `cStar` is the strict global minimizer of
`score`. -/
theorem cvSelector_eq_of_strict_min {M : Type*} [Fintype M] [Nonempty M]
    {score : M → ℝ} {cStar : M}
    (hStrict : ∀ c : M, c ≠ cStar → score cStar < score c) :
    cvSelector score = cStar :=
  eq_of_isCVMinimizer_of_strict_min hStrict (cvSelector_isCVMinimizer score)

end CVScoreAndSelector

/-! ### 2. Deterministic Error Propagation and Margin Selection -/

section DeterministicSelection

private lemma abs_neg_avg_sum_sub_neg_sum_le {F r : ℕ} (hF : 0 < F)
    (a : Fin F → Fin r → ℝ) (b : Fin r → ℝ) {t : ℝ}
    (h : ∀ (f : Fin F) (j : Fin r), |a f j - b j| ≤ t) :
    |(- ((F : ℝ)⁻¹ * ∑ f : Fin F, ∑ j : Fin r, a f j)) - (- ∑ j : Fin r, b j)| ≤
      (r : ℝ) * t := by
  have hF_pos : (0 : ℝ) < F := Nat.cast_pos.mpr hF
  have hF_ne : (F : ℝ) ≠ 0 := hF_pos.ne'
  have hrewrite :
      (- ((F : ℝ)⁻¹ * ∑ f : Fin F, ∑ j : Fin r, a f j)) - (- ∑ j : Fin r, b j) =
        - ((F : ℝ)⁻¹ * ∑ f : Fin F, ∑ j : Fin r, (a f j - b j)) := by
    have hb : ∑ j : Fin r, b j = (F : ℝ)⁻¹ * ∑ _f : Fin F, ∑ j : Fin r, b j := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        inv_mul_cancel_left₀ hF_ne]
    have hsub_eq :
        (F : ℝ)⁻¹ * ∑ f : Fin F, ∑ j : Fin r, a f j -
          (F : ℝ)⁻¹ * ∑ _f : Fin F, ∑ j : Fin r, b j =
        (F : ℝ)⁻¹ * ∑ f : Fin F, ∑ j : Fin r, (a f j - b j) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      simp only [Finset.sum_sub_distrib]
    linarith
  rw [hrewrite, abs_neg, abs_mul, abs_of_nonneg (inv_nonneg.mpr hF_pos.le)]
  calc (F : ℝ)⁻¹ * |∑ f : Fin F, ∑ j : Fin r, (a f j - b j)|
      ≤ (F : ℝ)⁻¹ * ∑ f : Fin F, |∑ j : Fin r, (a f j - b j)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hF_pos.le)
    _ ≤ (F : ℝ)⁻¹ * ∑ f : Fin F, ∑ j : Fin r, |a f j - b j| :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun f _ ↦ Finset.abs_sum_le_sum_abs _ _)
          (inv_nonneg.mpr hF_pos.le)
    _ ≤ (F : ℝ)⁻¹ * ∑ _f : Fin F, ∑ _j : Fin r, t :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun f _ ↦ Finset.sum_le_sum fun j _ ↦ h f j)
          (inv_nonneg.mpr hF_pos.le)
    _ = (r : ℝ) * t := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hF_ne]

/-- If every fold-wise eigenvalue estimate $\widehat{\mu}_j^{(f)}(c, \omega)$ is within `t`
of $\mu_j^\infty(c)$ and `0 < F`, then the empirical CV risk $\widehat{R}_N(c, \omega)$ is
within `r * t` of the population risk $R(c)$. -/
theorem abs_empCVScore_sub_popRisk_le {Ω M : Type*} {F r : ℕ} (hF : 0 < F)
    (μHat : Fin F → M → Fin r → Ω → ℝ) (μInf : M → Fin r → ℝ)
    (c : M) (ω : Ω) {t : ℝ}
    (hErr : ∀ (f : Fin F) (j : Fin r), |μHat f c j ω - μInf c j| ≤ t) :
    |empCVScore F r μHat c ω - popRisk r μInf c| ≤ (r : ℝ) * t :=
  abs_neg_avg_sum_sub_neg_sum_le hF (fun f j ↦ μHat f c j ω) (μInf c) hErr

/-- If `popScore` has strict separation margin `Δ` at `cStar` and `empScore` approximates
`popScore` within strictly less than `Δ / 2` uniformly over `M`, then any global minimizer
`cHat` of `empScore` must equal `cStar`. -/
theorem eq_of_isCVMinimizer_of_score_margin {M : Type*} {popScore empScore : M → ℝ}
    {cStar cHat : M} {Δ : ℝ}
    (hMargin : ∀ c : M, c ≠ cStar → Δ ≤ popScore c - popScore cStar)
    (hApprox : ∀ c : M, |empScore c - popScore c| < Δ / 2)
    (hMin : IsCVMinimizer empScore cHat) :
    cHat = cStar := by
  refine eq_of_isCVMinimizer_of_strict_min (fun c hc ↦ ?_) hMin
  have hStar := (abs_lt.mp (hApprox cStar)).2
  have hCand := (abs_lt.mp (hApprox c)).1
  have hGap := hMargin c hc
  linarith

/-- If `popRisk r μInf` has strict margin `Δ` at `cStar` and `empCVScore F r μHat · ω`
approximates `popRisk r μInf` within strictly less than `Δ / 2` for every candidate `c : M`,
then any empirical CV minimizer `cHat` at `ω` equals `cStar`. -/
theorem eq_of_isCVMinimizer_of_margin {Ω M : Type*} {F r : ℕ}
    {μHat : Fin F → M → Fin r → Ω → ℝ} {μInf : M → Fin r → ℝ}
    {cStar cHat : M} {Δ : ℝ} (ω : Ω)
    (hMargin : ∀ c : M, c ≠ cStar → Δ ≤ popRisk r μInf c - popRisk r μInf cStar)
    (hApprox : ∀ c : M, |empCVScore F r μHat c ω - popRisk r μInf c| < Δ / 2)
    (hMin : IsCVMinimizer (fun c ↦ empCVScore F r μHat c ω) cHat) :
    cHat = cStar :=
  eq_of_isCVMinimizer_of_score_margin hMargin hApprox hMin

end DeterministicSelection

/-! ### 3. Consistency of Finite-Dictionary Cross-Validation Selection -/

section CVConsistency

private lemma sum_ennreal_ofReal_const {ι : Type*} [Fintype ι] {x : ℝ} (hx : 0 ≤ x) :
    (∑ _i : ι, ENNReal.ofReal x) = ENNReal.ofReal ((Fintype.card ι : ℝ) * x) := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ hx)]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Per-candidate union bound over $F$ folds and $r$ modes:
$\mathbb{P}(|\widehat{R}_N(c) - R(c)| > r t) \le 2 r F \exp(-c_{\mathrm{const}} N_f t^2)$. -/
theorem prob_abs_empCVScore_sub_popRisk_gt_le
    {Ω M : Type*} [MeasurableSpace Ω] (ℙ : MeasureTheory.Measure Ω)
    {F r N_f : ℕ} (hF : 0 < F)
    {μHat : Fin F → M → Fin r → Ω → ℝ} {μInf : M → Fin r → ℝ}
    {c_const t : ℝ} (c : M)
    (hConc : ∀ (f : Fin F) (j : Fin r),
      ℙ {ω | t < |μHat f c j ω - μInf c j|} ≤
        ENNReal.ofReal (2 * Real.exp (-c_const * (N_f : ℝ) * t ^ 2))) :
    ℙ {ω | (r : ℝ) * t < |empCVScore F r μHat c ω - popRisk r μInf c|} ≤
      ENNReal.ofReal (2 * (r : ℝ) * (F : ℝ) *
        Real.exp (- c_const * (N_f : ℝ) * t ^ 2)) := by
  have hsub : {ω | (r : ℝ) * t < |empCVScore F r μHat c ω - popRisk r μInf c|} ⊆
      ⋃ f : Fin F, ⋃ j : Fin r, {ω | t < |μHat f c j ω - μInf c j|} := by
    intro ω hgt; simp only [Set.mem_ofPred_eq] at hgt
    by_contra hnot; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hnot
    exact not_lt_of_ge (abs_empCVScore_sub_popRisk_le hF μHat μInf c ω hnot) hgt
  have h0 : 0 ≤ 2 * Real.exp (- c_const * (N_f : ℝ) * t ^ 2) := by positivity
  have hsum :
      (∑ _f : Fin F, ∑ _j : Fin r, ENNReal.ofReal (2 * Real.exp (- c_const * (N_f : ℝ) * t ^ 2))) =
        ENNReal.ofReal (2 * (r : ℝ) * (F : ℝ) * Real.exp (- c_const * (N_f : ℝ) * t ^ 2)) := by
    simp_rw [sum_ennreal_ofReal_const h0]
    rw [sum_ennreal_ofReal_const (by positivity)]
    congr 1
    simp only [Fintype.card_fin]
    ring
  calc ℙ {ω | (r : ℝ) * t < |empCVScore F r μHat c ω - popRisk r μInf c|}
      ≤ ℙ (⋃ f : Fin F, ⋃ j : Fin r, {ω | t < |μHat f c j ω - μInf c j|}) :=
        MeasureTheory.measure_mono hsub
    _ ≤ ∑ f : Fin F, ℙ (⋃ j : Fin r, {ω | t < |μHat f c j ω - μInf c j|}) :=
        MeasureTheory.measure_iUnion_fintype_le ℙ _
    _ ≤ ∑ f : Fin F, ∑ j : Fin r, ℙ {ω | t < |μHat f c j ω - μInf c j|} :=
        Finset.sum_le_sum fun f _ ↦ MeasureTheory.measure_iUnion_fintype_le ℙ _
    _ ≤ ∑ _f : Fin F, ∑ _j : Fin r,
          ENNReal.ofReal (2 * Real.exp (- c_const * (N_f : ℝ) * t ^ 2)) :=
        Finset.sum_le_sum fun f _ ↦ Finset.sum_le_sum fun j _ ↦ hConc f j
    _ = ENNReal.ofReal (2 * (r : ℝ) * (F : ℝ) * Real.exp (- c_const * (N_f : ℝ) * t ^ 2)) := hsum

private lemma prob_selection_ne_le_of_entry_conc
    {Ω M : Type*} [MeasurableSpace Ω] (ℙ : MeasureTheory.Measure Ω)
    [Fintype M] {F r : ℕ} (hF : 0 < F) (hr : 0 < r)
    {est : Fin F → M → Fin r → Ω → ℝ} {target : M → Fin r → ℝ}
    {cStar : M} {cHat : Ω → M} {Δ : ℝ} (K rate : ℝ)
    (hΔ : 0 < Δ) (hK : 0 ≤ K) (hrate : 0 < rate)
    (hMargin : ∀ c : M, c ≠ cStar →
      Δ ≤ (- ∑ j : Fin r, target c j) - (- ∑ j : Fin r, target cStar j))
    (hConc : ∀ (f : Fin F) (c : M) (j : Fin r) (t : ℝ), 0 ≤ t →
      ℙ {ω | t < |est f c j ω - target c j|} ≤
        ENNReal.ofReal (K * Real.exp (- rate * t ^ 2)))
    (hSel : ∀ ω, IsCVMinimizer
      (fun c ↦ - ((F : ℝ)⁻¹ * ∑ f : Fin F, ∑ j : Fin r, est f c j ω)) (cHat ω)) :
    ℙ {ω | cHat ω ≠ cStar} ≤
      ENNReal.ofReal (K * (Fintype.card M : ℝ) * (r : ℝ) * (F : ℝ) *
        Real.exp (- rate * Δ ^ 2 / (4 * (r : ℝ) ^ 2))) := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hbound_t : ∀ t' : ℝ, 0 < t' → t' < Δ / (2 * (r : ℝ)) →
      ℙ {ω | cHat ω ≠ cStar} ≤
        ENNReal.ofReal (K * (Fintype.card M : ℝ) * (r : ℝ) * (F : ℝ) *
          Real.exp (- rate * t' ^ 2)) := by
    intro t' ht'_pos ht'_lt
    have hrt' : (r : ℝ) * t' < Δ / 2 := by
      have hmul : (r : ℝ) * t' < (r : ℝ) * (Δ / (2 * (r : ℝ))) :=
        mul_lt_mul_of_pos_left ht'_lt hr_pos
      have heq : (r : ℝ) * (Δ / (2 * (r : ℝ))) = Δ / 2 := by field_simp [hr_pos.ne']
      exact hmul.trans_eq heq
    have hsub : {ω | cHat ω ≠ cStar} ⊆
        ⋃ f : Fin F, ⋃ c : M, ⋃ j : Fin r, {ω | t' < |est f c j ω - target c j|} := by
      intro ω hne
      simp only [Set.mem_ofPred_eq] at hne
      by_contra hnot
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hnot
      have hApprox : ∀ c : M,
          |(- ((F : ℝ)⁻¹ * ∑ f : Fin F, ∑ j : Fin r, est f c j ω)) -
            (- ∑ j : Fin r, target c j)| < Δ / 2 := fun c ↦
        (abs_neg_avg_sum_sub_neg_sum_le hF (fun f j ↦ est f c j ω) (target c)
          (fun f j ↦ hnot f c j)).trans_lt hrt'
      exact hne (eq_of_isCVMinimizer_of_score_margin hMargin hApprox (hSel ω))
    have h0 : 0 ≤ K * Real.exp (- rate * t' ^ 2) := mul_nonneg hK (Real.exp_nonneg _)
    have h1 : 0 ≤ (r : ℝ) * (K * Real.exp (- rate * t' ^ 2)) := by positivity
    have hsum :
        (∑ _f : Fin F, ∑ _c : M, ∑ _j : Fin r, ENNReal.ofReal (K * Real.exp (- rate * t' ^ 2))) =
          ENNReal.ofReal (K * (Fintype.card M : ℝ) * (r : ℝ) * (F : ℝ) *
            Real.exp (- rate * t' ^ 2)) := by
      simp_rw [sum_ennreal_ofReal_const h0, Fintype.card_fin]
      simp_rw [sum_ennreal_ofReal_const h1]
      rw [sum_ennreal_ofReal_const (by positivity)]
      congr 1
      simp only [Fintype.card_fin]
      ring
    calc ℙ {ω | cHat ω ≠ cStar}
        ≤ ℙ (⋃ f : Fin F, ⋃ c : M, ⋃ j : Fin r, {ω | t' < |est f c j ω - target c j|}) :=
          MeasureTheory.measure_mono hsub
      _ ≤ ∑ f : Fin F, ℙ (⋃ c : M, ⋃ j : Fin r, {ω | t' < |est f c j ω - target c j|}) :=
          MeasureTheory.measure_iUnion_fintype_le ℙ _
      _ ≤ ∑ f : Fin F, ∑ c : M, ℙ (⋃ j : Fin r, {ω | t' < |est f c j ω - target c j|}) :=
          Finset.sum_le_sum fun f _ ↦ MeasureTheory.measure_iUnion_fintype_le ℙ _
      _ ≤ ∑ f : Fin F, ∑ c : M, ∑ j : Fin r, ℙ {ω | t' < |est f c j ω - target c j|} :=
          Finset.sum_le_sum fun f _ ↦ Finset.sum_le_sum fun c _ ↦
            MeasureTheory.measure_iUnion_fintype_le ℙ _
      _ ≤ ∑ _f : Fin F, ∑ _c : M, ∑ _j : Fin r,
            ENNReal.ofReal (K * Real.exp (- rate * t' ^ 2)) :=
          Finset.sum_le_sum fun f _ ↦ Finset.sum_le_sum fun c _ ↦
            Finset.sum_le_sum fun j _ ↦ hConc f c j t' ht'_pos.le
      _ = ENNReal.ofReal (K * (Fintype.card M : ℝ) * (r : ℝ) * (F : ℝ) *
            Real.exp (- rate * t' ^ 2)) := hsum
  set t₀ : ℝ := Δ / (2 * (r : ℝ))
  have ht₀_pos : 0 < t₀ := by positivity
  let seq : ℕ → ℝ := fun n ↦ t₀ * (1 - (rate * (n : ℝ) + 2)⁻¹)
  have hseq_tendsto : Filter.Tendsto seq Filter.atTop (nhds t₀) := by
    have hinv : Filter.Tendsto (fun n : ℕ ↦ (rate * (n : ℝ) + 2)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop.const_mul_atTop hrate).atTop_add tendsto_const_nhds)
    simpa [seq] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).const_mul t₀
  let g : ℝ → ENNReal := fun t ↦
    ENNReal.ofReal (K * (Fintype.card M : ℝ) * (r : ℝ) * (F : ℝ) * Real.exp (- rate * t ^ 2))
  have hg_cont : Continuous g := ENNReal.continuous_ofReal.comp (by fun_prop)
  have hlim : ℙ {ω | cHat ω ≠ cStar} ≤ g t₀ := by
    refine ge_of_tendsto' (hg_cont.continuousAt.tendsto.comp hseq_tendsto) fun n ↦ ?_
    have hden_ge : 2 ≤ rate * (n : ℝ) + 2 := by
      linarith [mul_nonneg hrate.le (Nat.cast_nonneg n)]
    have hinv_pos : 0 < (rate * (n : ℝ) + 2)⁻¹ := by positivity
    have hinv_le : (rate * (n : ℝ) + 2)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) hden_ge
    have hn_pos : 0 < seq n := mul_pos ht₀_pos (by linarith)
    have hn_lt : seq n < t₀ := mul_lt_of_lt_one_right ht₀_pos (by linarith)
    exact hbound_t (seq n) hn_pos hn_lt
  have hexp_eq : - rate * t₀ ^ 2 = - rate * Δ ^ 2 / (4 * (r : ℝ) ^ 2) := by
    dsimp [t₀]; ring
  dsimp [g] at hlim
  rwa [hexp_eq] at hlim

private lemma deflated_union_bound_le {M : Type*} [Fintype M] {F r N_f : ℕ}
    (hF : 0 < F) (hr : 0 < r) {K c_const c' Δ : ℝ}
    (hK : 0 < K)
    (hNf_large : 4 * (r : ℝ) ^ 2 * Real.log (K * (F : ℝ) / 2) ≤
      (c_const - c') * Δ ^ 2 * (N_f : ℝ)) :
    ENNReal.ofReal (K * (Fintype.card M : ℝ) * (r : ℝ) * (F : ℝ) *
      Real.exp (- c_const * (N_f : ℝ) * Δ ^ 2 / (4 * (r : ℝ) ^ 2))) ≤
    ENNReal.ofReal (2 * (Fintype.card M : ℝ) * (r : ℝ) *
      Real.exp (- c' * (N_f : ℝ) * Δ ^ 2 / (4 * (r : ℝ) ^ 2))) := by
  have hF_pos : (0 : ℝ) < F := Nat.cast_pos.mpr hF
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hKF2_pos : 0 < K * (F : ℝ) / 2 := by positivity
  have h1 :
      K * (Fintype.card M : ℝ) * (r : ℝ) * (F : ℝ) *
        Real.exp (- c_const * (N_f : ℝ) * Δ ^ 2 / (4 * (r : ℝ) ^ 2)) =
      2 * (Fintype.card M : ℝ) * (r : ℝ) *
        Real.exp (Real.log (K * (F : ℝ) / 2) +
          (- c_const * (N_f : ℝ) * Δ ^ 2 / (4 * (r : ℝ) ^ 2))) := by
    rw [Real.exp_add, Real.exp_log hKF2_pos]
    ring
  have hexp_le :
      Real.log (K * (F : ℝ) / 2) + (- c_const * (N_f : ℝ) * Δ ^ 2 / (4 * (r : ℝ) ^ 2)) ≤
        - c' * (N_f : ℝ) * Δ ^ 2 / (4 * (r : ℝ) ^ 2) := by
    have h4r2 : 0 < 4 * (r : ℝ) ^ 2 := by positivity
    rw [← sub_nonneg]
    have hrewrite :
        (- c' * (N_f : ℝ) * Δ ^ 2 / (4 * (r : ℝ) ^ 2)) -
          (Real.log (K * (F : ℝ) / 2) + (- c_const * (N_f : ℝ) * Δ ^ 2 / (4 * (r : ℝ) ^ 2))) =
        ((c_const - c') * Δ ^ 2 * (N_f : ℝ) - 4 * (r : ℝ) ^ 2 * Real.log (K * (F : ℝ) / 2)) /
          (4 * (r : ℝ) ^ 2) := by
      field_simp [h4r2.ne']; ring
    rw [hrewrite]
    exact div_nonneg (sub_nonneg.mpr hNf_large) h4r2.le
  refine ENNReal.ofReal_le_ofReal ?_
  rw [h1]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)

private lemma tendsto_prob_ne_zero_of_exp_bound
    {Ω M : Type*} [MeasurableSpace Ω] (ℙ : MeasureTheory.Measure Ω)
    {cStar : M} {cHatSeq : ℕ → Ω → M} (A α : ℝ)
    (hA : 0 ≤ A) (hα : 0 < α)
    (hBound : ∀ N_f : ℕ, 0 < N_f →
      ℙ {ω | cHatSeq N_f ω ≠ cStar} ≤ ENNReal.ofReal (A * Real.exp (- α * (N_f : ℝ)))) :
    Filter.Tendsto (fun N_f ↦ ℙ {ω | cHatSeq N_f ω ≠ cStar}) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun N_f ↦ (ℙ {ω | cHatSeq N_f ω ≠ cStar}).toReal)
        Filter.atTop (nhds 0) := by
  have hexp_real : Filter.Tendsto (fun N_f : ℕ ↦ A * Real.exp (- α * (N_f : ℝ)))
      Filter.atTop (nhds 0) := by
    have h2 : Filter.Tendsto (fun N_f : ℕ ↦ - α * (N_f : ℝ)) Filter.atTop Filter.atBot := by
      rw [Filter.tendsto_atBot]
      intro b
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (-b / α)
      refine (Filter.eventually_ge_atTop N₀).mono fun n hn ↦ ?_
      have hn' : -b / α < (n : ℝ) := hN₀.trans_le (Nat.cast_le.mpr hn)
      have hmul : -b < (n : ℝ) * α := (div_lt_iff₀ hα).mp hn'
      linarith
    simpa using (Real.tendsto_exp_atBot.comp h2).const_mul A
  have hexp_enn : Filter.Tendsto (fun N_f : ℕ ↦ ENNReal.ofReal (A * Real.exp (- α * (N_f : ℝ))))
      Filter.atTop (nhds 0) := by
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp hexp_real
  have hev : ∀ᶠ N_f : ℕ in Filter.atTop,
      ℙ {ω | cHatSeq N_f ω ≠ cStar} ≤ ENNReal.ofReal (A * Real.exp (- α * (N_f : ℝ))) :=
    (Filter.eventually_ge_atTop 1).mono fun N_f hN ↦ hBound N_f (by omega)
  have h_enn : Filter.Tendsto (fun N_f ↦ ℙ {ω | cHatSeq N_f ω ≠ cStar}) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_enn
      (Filter.Eventually.of_forall fun _ ↦ bot_le) hev
  have hev_real : ∀ᶠ N_f : ℕ in Filter.atTop,
      (ℙ {ω | cHatSeq N_f ω ≠ cStar}).toReal ≤ A * Real.exp (- α * (N_f : ℝ)) := by
    refine hev.mono fun N_f hN ↦ ?_
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hN
    rwa [ENNReal.toReal_ofReal (mul_nonneg hA (Real.exp_nonneg _))] at hle
  have h_real : Filter.Tendsto (fun N_f ↦ (ℙ {ω | cHatSeq N_f ω ≠ cStar}).toReal)
      Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_real
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) hev_real
  exact ⟨h_enn, h_real⟩

/-- **Finite-sample union bound for cross-validation kernel selection**: over a finite candidate
dictionary `M`, if the population risk $R$ has strict separation margin $\Delta > 0$ at $c^\star$
and every fold-wise eigenvalue estimate $\widehat{\mu}_j^{(f)}(c)$ satisfies the sub-Gaussian
concentration bound $\mathbb{P}(|\widehat{\mu}_j^{(f)}(c) - \mu_j^\infty(c)| > t) \le
2 \exp(-c_{\mathrm{const}} N_f t^2)$, then for any $F \ge 1$ and any empirical CV minimizer
$\widehat{c}$,
$$\mathbb{P}(\widehat{c} \ne c^\star) \le
2 M r F \exp(-c_{\mathrm{const}} N_f \Delta^2 / (4 r^2)).$$ -/
theorem cv_consistency_union_bound
    {Ω M : Type*} [MeasurableSpace Ω] (ℙ : MeasureTheory.Measure Ω)
    [Fintype M]
    {F r N_f : ℕ} (hF : 0 < F) (hr : 0 < r) (hNf : 0 < N_f)
    {μHat : Fin F → M → Fin r → Ω → ℝ} {μInf : M → Fin r → ℝ}
    {cStar : M} {cHat : Ω → M} {c_const Δ : ℝ}
    (hc : 0 < c_const) (hΔ : 0 < Δ)
    (hMargin : ∀ c : M, c ≠ cStar → Δ ≤ popRisk r μInf c - popRisk r μInf cStar)
    (hConc : ∀ (f : Fin F) (c : M) (j : Fin r) (t : ℝ), 0 ≤ t →
      ℙ {ω | t < |μHat f c j ω - μInf c j|} ≤
        ENNReal.ofReal (2 * Real.exp (- c_const * (N_f : ℝ) * t ^ 2)))
    (hSel : ∀ ω, IsCVMinimizer (fun c ↦ empCVScore F r μHat c ω) (cHat ω)) :
    ℙ {ω | cHat ω ≠ cStar} ≤
      ENNReal.ofReal (2 * (Fintype.card M : ℝ) * (r : ℝ) * (F : ℝ) *
        Real.exp (- c_const * (N_f : ℝ) * Δ ^ 2 / (4 * (r : ℝ) ^ 2))) := by
  have h := prob_selection_ne_le_of_entry_conc ℙ hF hr 2 (c_const * (N_f : ℝ))
    hΔ (by norm_num) (mul_pos hc (Nat.cast_pos.mpr hNf)) hMargin
    (fun f c j t ht ↦ by
      have hc0 := hConc f c j t ht
      rwa [neg_mul] at hc0) hSel
  refine h.trans_eq ?_
  congr 3
  ring

/-- **Single-fold specialization (`F = 1`)**: when $F = 1$, `cv_consistency_union_bound`
recovers the exact $F$-free bound
$$\mathbb{P}(\widehat{c} \ne c^\star) \le 2 M r \exp(-c_{\mathrm{const}} N_f \Delta^2 / (4 r^2)).$$
-/
theorem cv_consistency_single_fold
    {Ω M : Type*} [MeasurableSpace Ω] (ℙ : MeasureTheory.Measure Ω)
    [Fintype M]
    {r N_f : ℕ} (hr : 0 < r) (hNf : 0 < N_f)
    {μHat : Fin 1 → M → Fin r → Ω → ℝ} {μInf : M → Fin r → ℝ}
    {cStar : M} {cHat : Ω → M} {c_const Δ : ℝ}
    (hc : 0 < c_const) (hΔ : 0 < Δ)
    (hMargin : ∀ c : M, c ≠ cStar → Δ ≤ popRisk r μInf c - popRisk r μInf cStar)
    (hConc : ∀ (f : Fin 1) (c : M) (j : Fin r) (t : ℝ), 0 ≤ t →
      ℙ {ω | t < |μHat f c j ω - μInf c j|} ≤
        ENNReal.ofReal (2 * Real.exp (- c_const * (N_f : ℝ) * t ^ 2)))
    (hSel : ∀ ω, IsCVMinimizer (fun c ↦ empCVScore 1 r μHat c ω) (cHat ω)) :
    ℙ {ω | cHat ω ≠ cStar} ≤
      ENNReal.ofReal (2 * (Fintype.card M : ℝ) * (r : ℝ) *
        Real.exp (- c_const * (N_f : ℝ) * Δ ^ 2 / (4 * (r : ℝ) ^ 2))) := by
  simpa using cv_consistency_union_bound ℙ Nat.one_pos hr hNf hc hΔ hMargin hConc hSel

/-- **Deflated exponent bound for arbitrary $F \ge 1$**: for any $c' \in (0, c_{\mathrm{const}})$,
once $4 r^2 \ln F \le (c_{\mathrm{const}} - c') \Delta^2 N_f$, the $F$-fold CV selection error
probability is bounded by $2 M r \exp(-c' N_f \Delta^2 / (4 r^2))$. -/
theorem cv_consistency_deflated_bound
    {Ω M : Type*} [MeasurableSpace Ω] (ℙ : MeasureTheory.Measure Ω)
    [Fintype M]
    {F r N_f : ℕ} (hF : 0 < F) (hr : 0 < r) (hNf : 0 < N_f)
    {μHat : Fin F → M → Fin r → Ω → ℝ} {μInf : M → Fin r → ℝ}
    {cStar : M} {cHat : Ω → M} {c_const c' Δ : ℝ}
    (hc' : 0 < c') (hc'_lt : c' < c_const) (hΔ : 0 < Δ)
    (hNf_large : 4 * (r : ℝ) ^ 2 * Real.log (F : ℝ) ≤ (c_const - c') * Δ ^ 2 * (N_f : ℝ))
    (hMargin : ∀ c : M, c ≠ cStar → Δ ≤ popRisk r μInf c - popRisk r μInf cStar)
    (hConc : ∀ (f : Fin F) (c : M) (j : Fin r) (t : ℝ), 0 ≤ t →
      ℙ {ω | t < |μHat f c j ω - μInf c j|} ≤
        ENNReal.ofReal (2 * Real.exp (- c_const * (N_f : ℝ) * t ^ 2)))
    (hSel : ∀ ω, IsCVMinimizer (fun c ↦ empCVScore F r μHat c ω) (cHat ω)) :
    ℙ {ω | cHat ω ≠ cStar} ≤
      ENNReal.ofReal (2 * (Fintype.card M : ℝ) * (r : ℝ) *
        Real.exp (- c' * (N_f : ℝ) * Δ ^ 2 / (4 * (r : ℝ) ^ 2))) := by
  have hc_pos : 0 < c_const := hc'.trans hc'_lt
  have hlog : Real.log (2 * (F : ℝ) / 2) = Real.log (F : ℝ) := by congr 1; ring
  refine (cv_consistency_union_bound ℙ hF hr hNf hc_pos hΔ hMargin hConc hSel).trans ?_
  refine deflated_union_bound_le hF hr two_pos ?_
  rwa [hlog]

/-- **Asymptotic consistency of cross-validation kernel selection**: along any sequence of
fold sample sizes $N_f \to \infty$, for every $c' \in (0, c_{\mathrm{const}})$ the deflated
bound $2 M r \exp(-c' N_f \Delta^2 / (4 r^2))$ holds for all sufficiently large $N_f$, and
$\mathbb{P}(\widehat{c}_{N_f} \ne c^\star) \to 0$ as $N_f \to \infty$. -/
theorem cv_consistency_asymptotic
    {Ω M : Type*} [MeasurableSpace Ω] (ℙ : MeasureTheory.Measure Ω)
    [Fintype M]
    {F r : ℕ} (hF : 0 < F) (hr : 0 < r)
    (μHatSeq : ℕ → Fin F → M → Fin r → Ω → ℝ) (μInf : M → Fin r → ℝ)
    {cStar : M} (cHatSeq : ℕ → Ω → M) {c_const Δ : ℝ}
    (hc : 0 < c_const) (hΔ : 0 < Δ)
    (hMargin : ∀ c : M, c ≠ cStar → Δ ≤ popRisk r μInf c - popRisk r μInf cStar)
    (hConc : ∀ N_f : ℕ, 0 < N_f → ∀ (f : Fin F) (c : M) (j : Fin r) (t : ℝ), 0 ≤ t →
      ℙ {ω | t < |μHatSeq N_f f c j ω - μInf c j|} ≤
        ENNReal.ofReal (2 * Real.exp (- c_const * (N_f : ℝ) * t ^ 2)))
    (hSel : ∀ N_f : ℕ, ∀ ω, IsCVMinimizer (fun c ↦ empCVScore F r (μHatSeq N_f) c ω)
      (cHatSeq N_f ω)) :
    (∀ c' : ℝ, 0 < c' → c' < c_const →
      ∀ N_f : ℕ, 0 < N_f →
        4 * (r : ℝ) ^ 2 * Real.log (F : ℝ) ≤ (c_const - c') * Δ ^ 2 * (N_f : ℝ) →
        ℙ {ω | cHatSeq N_f ω ≠ cStar} ≤
          ENNReal.ofReal (2 * (Fintype.card M : ℝ) * (r : ℝ) *
            Real.exp (- c' * (N_f : ℝ) * Δ ^ 2 / (4 * (r : ℝ) ^ 2)))) ∧
      Filter.Tendsto (fun N_f ↦ (ℙ {ω | cHatSeq N_f ω ≠ cStar}).toReal)
        Filter.atTop (nhds 0) := by
  refine ⟨fun c' hc' hc'_lt N_f hNf hNf_large ↦
    cv_consistency_deflated_bound ℙ hF hr hNf hc' hc'_lt hΔ hNf_large hMargin (hConc N_f hNf)
      (hSel N_f), ?_⟩
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hα : 0 < c_const * Δ ^ 2 / (4 * (r : ℝ) ^ 2) := by positivity
  refine (tendsto_prob_ne_zero_of_exp_bound ℙ
    (2 * (Fintype.card M : ℝ) * (r : ℝ) * (F : ℝ))
    (c_const * Δ ^ 2 / (4 * (r : ℝ) ^ 2)) (by positivity) hα fun N_f hNf ↦ ?_).2
  have heq :
      - c_const * (N_f : ℝ) * Δ ^ 2 / (4 * (r : ℝ) ^ 2) =
        - (c_const * Δ ^ 2 / (4 * (r : ℝ) ^ 2)) * (N_f : ℝ) := by ring
  rw [← heq]
  exact cv_consistency_union_bound ℙ hF hr hNf hc hΔ hMargin (hConc N_f hNf) (hSel N_f)

/-- Finite-sample union bound specialized to the canonical selector `cvSelector`. -/
theorem cvSelector_consistency_union_bound
    {Ω M : Type*} [MeasurableSpace Ω] (ℙ : MeasureTheory.Measure Ω)
    [Fintype M] [Nonempty M]
    {F r N_f : ℕ} (hF : 0 < F) (hr : 0 < r) (hNf : 0 < N_f)
    {μHat : Fin F → M → Fin r → Ω → ℝ} {μInf : M → Fin r → ℝ}
    {cStar : M} {c_const Δ : ℝ}
    (hc : 0 < c_const) (hΔ : 0 < Δ)
    (hMargin : ∀ c : M, c ≠ cStar → Δ ≤ popRisk r μInf c - popRisk r μInf cStar)
    (hConc : ∀ (f : Fin F) (c : M) (j : Fin r) (t : ℝ), 0 ≤ t →
      ℙ {ω | t < |μHat f c j ω - μInf c j|} ≤
        ENNReal.ofReal (2 * Real.exp (- c_const * (N_f : ℝ) * t ^ 2))) :
    ℙ {ω | cvSelector (fun c ↦ empCVScore F r μHat c ω) ≠ cStar} ≤
      ENNReal.ofReal (2 * (Fintype.card M : ℝ) * (r : ℝ) * (F : ℝ) *
        Real.exp (- c_const * (N_f : ℝ) * Δ ^ 2 / (4 * (r : ℝ) ^ 2))) :=
  cv_consistency_union_bound ℙ hF hr hNf hc hΔ hMargin hConc
    (fun ω ↦ cvSelector_isCVMinimizer (fun c ↦ empCVScore F r μHat c ω))

end CVConsistency

/-! ### 4. Rayleigh-Quotient Cross-Validation and Equivalence -/

section RayleighCV

/-- Generalized Rayleigh quotient $R(\mathrm{num}, \mathrm{den}) = \mathrm{num} / \mathrm{den}$. -/
def rayleighQuotient (num den : ℝ) : ℝ := num / den

/-- Unfolding formula for `rayleighQuotient`. -/
theorem rayleighQuotient_def (num den : ℝ) : rayleighQuotient num den = num / den := rfl

/-- `rayleighQuotient` vanishes when the numerator is `0`. -/
@[simp]
theorem rayleighQuotient_zero_num (den : ℝ) :
    rayleighQuotient 0 den = 0 := by simp [rayleighQuotient]

/-- `rayleighQuotient` reduces to the numerator when the denominator is `1`. -/
@[simp]
theorem rayleighQuotient_one_den (num : ℝ) :
    rayleighQuotient num 1 = num := by simp [rayleighQuotient]

/-- Generalized RKHS Rayleigh quotient
$R(\psi; \Sigma, L_\lambda) = \langle \psi, \Sigma \psi \rangle_{\mathcal{H}} /
\langle \psi, L_\lambda \psi \rangle_{\mathcal{H}}$
for bounded linear operators $\Sigma, L_\lambda : \mathcal{H} \to \mathcal{H}$. -/
def rkhsRayleighQuotient {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (sigmaOp LregOp : H →L[ℝ] H) (ψ : H) : ℝ :=
  rayleighQuotient ⟪ψ, sigmaOp ψ⟫_ℝ ⟪ψ, LregOp ψ⟫_ℝ

/-- Unfolding formula for `rkhsRayleighQuotient`. -/
theorem rkhsRayleighQuotient_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (sigmaOp LregOp : H →L[ℝ] H) (ψ : H) :
    rkhsRayleighQuotient sigmaOp LregOp ψ = ⟪ψ, sigmaOp ψ⟫_ℝ / ⟪ψ, LregOp ψ⟫_ℝ := rfl

/-- **RKHS Rayleigh quotient identity (`\eqref{eq:rayleigh-def}`)**: any empirical KDM
generalized eigenpair $(\widehat{\mu}, \psi)$ with regularization $\lambda > 0$ satisfies
$\widehat{\mu} = R(\psi; \widehat{\Sigma}, \widehat{\mathcal{L}}_\lambda)$. -/
theorem empGenEigenpair_eq_rkhsRayleighQuotient {X H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    {N d : ℕ} {x : Fin N → X} {dK : Fin N → Fin d → H} {lam μ : ℝ} {ψ : H}
    (h : empGenEigenpair H x dK lam μ ψ) (hlam : 0 < lam) :
    μ = rkhsRayleighQuotient (empCovOp H x) (empRegDirichletOp dK lam) ψ :=
  (h.eq_rayleigh_div hlam).1

/-- Nyström matrix generalized Rayleigh quotient
$R(a; \widehat{\Sigma}^{(p)}, \widehat{L}_\lambda^{(p)}) =
(a^\top \widehat{\Sigma}^{(p)} a) / (a^\top \widehat{L}_\lambda^{(p)} a)$
for landmark coefficient vector $a \in \mathbb{R}^p$. -/
def nystromRayleighQuotient {p : ℕ} (sigmaMat LregMat : Matrix (Fin p) (Fin p) ℝ)
    (a : Fin p → ℝ) : ℝ :=
  rayleighQuotient (a ⬝ᵥ (sigmaMat *ᵥ a)) (a ⬝ᵥ (LregMat *ᵥ a))

/-- Unfolding formula for `nystromRayleighQuotient`. -/
theorem nystromRayleighQuotient_def {p : ℕ} (sigmaMat LregMat : Matrix (Fin p) (Fin p) ℝ)
    (a : Fin p → ℝ) :
    nystromRayleighQuotient sigmaMat LregMat a =
      (a ⬝ᵥ (sigmaMat *ᵥ a)) / (a ⬝ᵥ (LregMat *ᵥ a)) := rfl

/-- Any generalized matrix pencil eigenpair $(\mu, a)$ with positive-definite metric matrix
`LregMat` satisfies $\mu = R(a; \Sigma_{\mathrm{mat}}, L_{\mathrm{reg}})$. -/
theorem nystromRayleighQuotient_eq_eigval {p : ℕ}
    {sigmaMat LregMat : Matrix (Fin p) (Fin p) ℝ} {μ : ℝ} {a : Fin p → ℝ}
    (heig : Matrix.IsPencilEigenpair sigmaMat LregMat μ a) (hpd : LregMat.PosDef) :
    μ = nystromRayleighQuotient sigmaMat LregMat a :=
  heig.eq_rayleigh_div_of_posDef hpd

/-- Every generalized eigenpair $(\mu, a)$ of the mixture Nyström pencil
$(\widehat{\Sigma}_\beta^{(p)}, \widehat{L}_{\beta,\lambda}^{(p)})$ satisfies
$\mu = R(a; \widehat{\Sigma}_\beta^{(p)}, \widehat{L}_{\beta,\lambda}^{(p)})$. -/
theorem mixPencilEigenpair_eq_nystromRayleighQuotient {X : Type*} {L N d p : ℕ}
    (k : Fin L → X → X → ℝ) (x : Fin N → X) (z : Fin p → X)
    (dk : Fin L → Fin N → Fin d → Fin p → ℝ)
    {lam γ : ℝ} (hlam : 0 < lam) (hγ : 0 < γ)
    (hW_symm : ∀ ℓ, (nystromW (k ℓ) z)ᵀ = nystromW (k ℓ) z)
    (hW : ∀ β ∈ simplex L, ∀ v : Fin p → ℝ, γ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (mixW k z β *ᵥ v))
    {β : Fin L → ℝ} (hβ : β ∈ simplex L) {μ : ℝ} {a : Fin p → ℝ}
    (heig : Matrix.IsPencilEigenpair (mixSigma N k x z β) (mixLReg N k z dk lam β) μ a) :
    μ = nystromRayleighQuotient (mixSigma N k x z β) (mixLReg N k z dk lam β) a :=
  (mixPencilEigenpair_eq_rayleigh_div k x z dk hlam hγ hW_symm hW hβ heig).1

/-- For any landmark expansion $\psi = \sum_{m=1}^p a_m K_{z_m}$, the RKHS Rayleigh quotient
coincides with the Nyström matrix Rayleigh quotient. -/
theorem rkhsRayleighQuotient_landmarkElem_eq_nystromRayleighQuotient {X H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    {N d p : ℕ} (x : Fin N → X) (z : Fin p → X)
    (dK : Fin N → Fin d → H) (dk : Fin N → Fin d → Fin p → ℝ)
    (hdk : ∀ i j m, ⟪dK i j, RKHS.kerFun H (z m) 1⟫_ℝ = dk i j m)
    (lam : ℝ) (a : Fin p → ℝ) :
    rkhsRayleighQuotient (empCovOp H x) (empRegDirichletOp dK lam) (landmarkElem H z a) =
      nystromRayleighQuotient
        (nystromSigma N (nystromC (fun u v ↦ RKHS.kernel H u v 1) x z))
        (nystromLReg N (nystromJ dk) (nystromW (fun u v ↦ RKHS.kernel H u v 1) z) lam) a := by
  rw [rkhsRayleighQuotient_def, nystromRayleighQuotient_def,
    inner_landmarkElem_empCovOp x z a,
    inner_landmarkElem_empRegDirichletOp z dK dk hdk lam a]

/-- Held-out Rayleigh cross-validation score
$\widehat{R}_N^{\mathrm{ray}}(c) = -\frac{1}{F} \sum_{f=1}^F \sum_{j=1}^r
R(\mathrm{num}^{(f,\mathrm{test})}_j(c), \mathrm{den}^{(f,\mathrm{test})}_j(c))$
from test-fold Rayleigh numerators and denominators. -/
def heldOutRayleighCVScore {Ω M : Type*} (F r : ℕ)
    (numTest denTest : Fin F → M → Fin r → Ω → ℝ) (cand : M) (ω : Ω) : ℝ :=
  - ((F : ℝ)⁻¹ * ∑ f : Fin F, ∑ j : Fin r,
    rayleighQuotient (numTest f cand j ω) (denTest f cand j ω))

/-- Unfolding formula for `heldOutRayleighCVScore`. -/
theorem heldOutRayleighCVScore_def {Ω M : Type*} (F r : ℕ)
    (numTest denTest : Fin F → M → Fin r → Ω → ℝ) (cand : M) (ω : Ω) :
    heldOutRayleighCVScore F r numTest denTest cand ω =
      - ((F : ℝ)⁻¹ * ∑ f : Fin F, ∑ j : Fin r,
        rayleighQuotient (numTest f cand j ω) (denTest f cand j ω)) := rfl

/-- Single-fold (`F = 1`) simplification of `heldOutRayleighCVScore`. -/
@[simp]
theorem heldOutRayleighCVScore_one {Ω M : Type*} (r : ℕ)
    (numTest denTest : Fin 1 → M → Fin r → Ω → ℝ) (cand : M) (ω : Ω) :
    heldOutRayleighCVScore 1 r numTest denTest cand ω =
      - ∑ j : Fin r, rayleighQuotient (numTest 0 cand j ω) (denTest 0 cand j ω) := by
  simp [heldOutRayleighCVScore]

/-- RKHS operator form of the held-out Rayleigh cross-validation score `\eqref{eq:rayleigh-cv}`:
evaluates training-fold RKHS eigenfunctions $\widehat{\phi}_j^{(f,\mathrm{train})}$ inside
test-fold operators $(\widehat{\Sigma}^{(f,\mathrm{test})},
\widehat{\mathcal{L}}_\lambda^{(f,\mathrm{test})})$. -/
def rkhsHeldOutRayleighCVScore {Ω M H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (F r : ℕ)
    (sigmaTest LregTest : Fin F → M → Ω → (H →L[ℝ] H))
    (φTrain : Fin F → M → Fin r → Ω → H) (cand : M) (ω : Ω) : ℝ :=
  heldOutRayleighCVScore F r
    (fun f c j ω' ↦ ⟪φTrain f c j ω', sigmaTest f c ω' (φTrain f c j ω')⟫_ℝ)
    (fun f c j ω' ↦ ⟪φTrain f c j ω', LregTest f c ω' (φTrain f c j ω')⟫_ℝ)
    cand ω

/-- Unfolding formula for `rkhsHeldOutRayleighCVScore`. -/
theorem rkhsHeldOutRayleighCVScore_def {Ω M H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (F r : ℕ)
    (sigmaTest LregTest : Fin F → M → Ω → (H →L[ℝ] H))
    (φTrain : Fin F → M → Fin r → Ω → H) (cand : M) (ω : Ω) :
    rkhsHeldOutRayleighCVScore F r sigmaTest LregTest φTrain cand ω =
      - ((F : ℝ)⁻¹ * ∑ f : Fin F, ∑ j : Fin r,
        rkhsRayleighQuotient (sigmaTest f cand ω) (LregTest f cand ω) (φTrain f cand j ω)) := rfl

/-- Nyström matrix form of the held-out Rayleigh cross-validation score `\eqref{eq:rayleigh-cv}`:
evaluates training-fold coefficient vectors $a_j^{(f,\mathrm{train})} \in \mathbb{R}^p$ inside
test-fold Nyström matrices $(\widehat{\Sigma}^{(f,\mathrm{test})},
\widehat{L}_\lambda^{(f,\mathrm{test})})$. -/
def nystromHeldOutRayleighCVScore {Ω M : Type*} (F r p : ℕ)
    (sigmaTest LregTest : Fin F → M → Ω → Matrix (Fin p) (Fin p) ℝ)
    (aTrain : Fin F → M → Fin r → Ω → (Fin p → ℝ)) (cand : M) (ω : Ω) : ℝ :=
  heldOutRayleighCVScore F r
    (fun f c j ω' ↦ aTrain f c j ω' ⬝ᵥ (sigmaTest f c ω' *ᵥ aTrain f c j ω'))
    (fun f c j ω' ↦ aTrain f c j ω' ⬝ᵥ (LregTest f c ω' *ᵥ aTrain f c j ω'))
    cand ω

/-- Unfolding formula for `nystromHeldOutRayleighCVScore`. -/
theorem nystromHeldOutRayleighCVScore_def {Ω M : Type*} (F r p : ℕ)
    (sigmaTest LregTest : Fin F → M → Ω → Matrix (Fin p) (Fin p) ℝ)
    (aTrain : Fin F → M → Fin r → Ω → (Fin p → ℝ)) (cand : M) (ω : Ω) :
    nystromHeldOutRayleighCVScore F r p sigmaTest LregTest aTrain cand ω =
      - ((F : ℝ)⁻¹ * ∑ f : Fin F, ∑ j : Fin r,
        nystromRayleighQuotient (sigmaTest f cand ω) (LregTest f cand ω) (aTrain f cand j ω)) := rfl

/-- When the vectors $a_j^{(f)}$ are generalized eigenvectors of
$(\widehat{\Sigma}^{(f)}, \widehat{L}_\lambda^{(f)})$ with eigenvalues $\widehat{\mu}_j^{(f)}$
and positive-definite $\widehat{L}_\lambda^{(f)}$, the Rayleigh CV score coincides identically
with `empCVScore`. -/
theorem nystromHeldOutRayleighCVScore_eq_empCVScore_of_eigenpair
    {Ω M : Type*} (F r p : ℕ)
    (sigmaMat LregMat : Fin F → M → Ω → Matrix (Fin p) (Fin p) ℝ)
    (aVec : Fin F → M → Fin r → Ω → (Fin p → ℝ))
    (μHat : Fin F → M → Fin r → Ω → ℝ) (cand : M) (ω : Ω)
    (hpd : ∀ f : Fin F, (LregMat f cand ω).PosDef)
    (heig : ∀ (f : Fin F) (j : Fin r),
      Matrix.IsPencilEigenpair (sigmaMat f cand ω) (LregMat f cand ω)
        (μHat f cand j ω) (aVec f cand j ω)) :
    nystromHeldOutRayleighCVScore F r p sigmaMat LregMat aVec cand ω =
      empCVScore F r μHat cand ω := by
  rw [nystromHeldOutRayleighCVScore_def, empCVScore_def]
  congr 2
  refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  exact (nystromRayleighQuotient_eq_eigval (heig f j) (hpd f)).symm

/-- Deterministic error bound between `heldOutRayleighCVScore` and `popRisk`. -/
theorem abs_heldOutRayleighCVScore_sub_popRisk_le {Ω M : Type*} {F r : ℕ} (hF : 0 < F)
    (numTest denTest : Fin F → M → Fin r → Ω → ℝ) (μInf : M → Fin r → ℝ)
    (c : M) (ω : Ω) {t : ℝ}
    (hErr : ∀ (f : Fin F) (j : Fin r),
      |rayleighQuotient (numTest f c j ω) (denTest f c j ω) - μInf c j| ≤ t) :
    |heldOutRayleighCVScore F r numTest denTest c ω - popRisk r μInf c| ≤ (r : ℝ) * t :=
  abs_neg_avg_sum_sub_neg_sum_le hF
    (fun f j ↦ rayleighQuotient (numTest f c j ω) (denTest f c j ω)) (μInf c) hErr

/-- **Continuity / perturbation bound for generalized Rayleigh quotients**: if both
denominators are bounded below by $\delta_L > 0$, $|\mathrm{num}_1| \le B_{\mathrm{num}}$,
$|\mathrm{num}_1 - \mathrm{num}_2| \le \varepsilon_{\mathrm{num}}$, and
$|\mathrm{den}_1 - \mathrm{den}_2| \le \varepsilon_{\mathrm{den}}$, then
$$|\mathrm{num}_1 / \mathrm{den}_1 - \mathrm{num}_2 / \mathrm{den}_2| \le
\varepsilon_{\mathrm{num}} / \delta_L + B_{\mathrm{num}} \varepsilon_{\mathrm{den}} / \delta_L^2.$$
-/
theorem rayleigh_quotient_sub_le
    {num₁ den₁ num₂ den₂ δ_L B_num ε_num ε_den : ℝ}
    (hδ : 0 < δ_L) (hden₁ : δ_L ≤ den₁) (hden₂ : δ_L ≤ den₂)
    (hB : |num₁| ≤ B_num) (hnum : |num₁ - num₂| ≤ ε_num) (hden : |den₁ - den₂| ≤ ε_den) :
    |num₁ / den₁ - num₂ / den₂| ≤ ε_num / δ_L + B_num * ε_den / δ_L ^ 2 := by
  have hd₁_pos : 0 < den₁ := hδ.trans_le hden₁
  have hd₂_pos : 0 < den₂ := hδ.trans_le hden₂
  have hεnum : 0 ≤ ε_num := (abs_nonneg _).trans hnum
  have hεden : 0 ≤ ε_den := (abs_nonneg _).trans hden
  have hsplit : num₁ / den₁ - num₂ / den₂ =
      (num₁ - num₂) / den₂ + num₁ * (den₂ - den₁) / (den₁ * den₂) := by
    field_simp [hd₁_pos.ne', hd₂_pos.ne']
    ring
  have hterm1 : |(num₁ - num₂) / den₂| ≤ ε_num / δ_L := by
    rw [abs_div, abs_of_pos hd₂_pos]
    exact div_le_div₀ hεnum hnum hδ hden₂
  have hterm2 : |num₁ * (den₂ - den₁) / (den₁ * den₂)| ≤ B_num * ε_den / δ_L ^ 2 := by
    have hprod_ge : δ_L ^ 2 ≤ den₁ * den₂ := by
      rw [sq]
      exact mul_le_mul hden₁ hden₂ hδ.le hd₁_pos.le
    have hnum_prod : |num₁| * |den₂ - den₁| ≤ B_num * ε_den := by
      rw [abs_sub_comm den₂ den₁]
      exact mul_le_mul hB hden (abs_nonneg _) ((abs_nonneg num₁).trans hB)
    rw [abs_div, abs_mul, abs_of_pos (mul_pos hd₁_pos hd₂_pos)]
    exact div_le_div₀ (mul_nonneg ((abs_nonneg num₁).trans hB) hεden)
      hnum_prod (sq_pos_of_pos hδ) hprod_ge
  rw [hsplit]
  exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)

/-- **Perturbation bound for bounded operator quadratic forms**: for any bounded linear
operators $A, A_0 : \mathcal{H} \to \mathcal{H}$ and vectors $u, u_0 \in \mathcal{H}$,
$$|\langle u, A u \rangle_{\mathcal{H}} - \langle u_0, A_0 u_0 \rangle_{\mathcal{H}}| \le
\|A - A_0\| \|u\|^2 + \|A_0\| (\|u\| + \|u_0\|) \|u - u_0\|.$$ -/
theorem abs_inner_op_sub_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A A₀ : H →L[ℝ] H) (u u₀ : H) :
    |⟪u, A u⟫_ℝ - ⟪u₀, A₀ u₀⟫_ℝ| ≤
      ‖A - A₀‖ * ‖u‖ ^ 2 + ‖A₀‖ * (‖u‖ + ‖u₀‖) * ‖u - u₀‖ := by
  have hsplit : ⟪u, A u⟫_ℝ - ⟪u₀, A₀ u₀⟫_ℝ =
      ⟪u, (A - A₀) u⟫_ℝ + ⟪u - u₀, A₀ u⟫_ℝ + ⟪u₀, A₀ (u - u₀)⟫_ℝ := by
    simp only [sub_apply, inner_sub_right, inner_sub_left, map_sub]
    ring
  have h1 : |⟪u, (A - A₀) u⟫_ℝ| ≤ ‖A - A₀‖ * ‖u‖ ^ 2 := by
    calc |⟪u, (A - A₀) u⟫_ℝ|
        ≤ ‖u‖ * ‖(A - A₀) u‖ := abs_real_inner_le_norm u ((A - A₀) u)
      _ ≤ ‖u‖ * (‖A - A₀‖ * ‖u‖) :=
          mul_le_mul_of_nonneg_left ((A - A₀).le_opNorm u) (norm_nonneg u)
      _ = ‖A - A₀‖ * ‖u‖ ^ 2 := by ring
  have h2 : |⟪u - u₀, A₀ u⟫_ℝ| ≤ ‖A₀‖ * ‖u‖ * ‖u - u₀‖ := by
    calc |⟪u - u₀, A₀ u⟫_ℝ|
        ≤ ‖u - u₀‖ * ‖A₀ u‖ := abs_real_inner_le_norm (u - u₀) (A₀ u)
      _ ≤ ‖u - u₀‖ * (‖A₀‖ * ‖u‖) :=
          mul_le_mul_of_nonneg_left (A₀.le_opNorm u) (norm_nonneg (u - u₀))
      _ = ‖A₀‖ * ‖u‖ * ‖u - u₀‖ := by ring
  have h3 : |⟪u₀, A₀ (u - u₀)⟫_ℝ| ≤ ‖A₀‖ * ‖u₀‖ * ‖u - u₀‖ := by
    calc |⟪u₀, A₀ (u - u₀)⟫_ℝ|
        ≤ ‖u₀‖ * ‖A₀ (u - u₀)‖ := abs_real_inner_le_norm u₀ (A₀ (u - u₀))
      _ ≤ ‖u₀‖ * (‖A₀‖ * ‖u - u₀‖) :=
          mul_le_mul_of_nonneg_left (A₀.le_opNorm (u - u₀)) (norm_nonneg u₀)
      _ = ‖A₀‖ * ‖u₀‖ * ‖u - u₀‖ := by ring
  rw [hsplit]
  calc |⟪u, (A - A₀) u⟫_ℝ + ⟪u - u₀, A₀ u⟫_ℝ + ⟪u₀, A₀ (u - u₀)⟫_ℝ|
      ≤ |⟪u, (A - A₀) u⟫_ℝ + ⟪u - u₀, A₀ u⟫_ℝ| + |⟪u₀, A₀ (u - u₀)⟫_ℝ| := abs_add_le _ _
    _ ≤ (|⟪u, (A - A₀) u⟫_ℝ| + |⟪u - u₀, A₀ u⟫_ℝ|) + |⟪u₀, A₀ (u - u₀)⟫_ℝ| :=
        add_le_add (abs_add_le _ _) le_rfl
    _ ≤ (‖A - A₀‖ * ‖u‖ ^ 2 + ‖A₀‖ * ‖u‖ * ‖u - u₀‖) + ‖A₀‖ * ‖u₀‖ * ‖u - u₀‖ :=
        add_le_add (add_le_add h1 h2) h3
    _ = ‖A - A₀‖ * ‖u‖ ^ 2 + ‖A₀‖ * (‖u‖ + ‖u₀‖) * ‖u - u₀‖ := by ring

/-- Effective sub-Gaussian rate constant for a Rayleigh quotient formed from numerator and
denominator estimators with rates `c_num, c_den`, denominator lower bound `δ_L`, and
numerator bound `B_num`. -/
def rayleighEffectiveRate (δ_L B_num c_num c_den : ℝ) : ℝ :=
  min (c_num * (δ_L / 2) ^ 2) (c_den * (δ_L ^ 2 / (2 * (B_num + 1))) ^ 2)

/-- Unfolding formula for `rayleighEffectiveRate`. -/
theorem rayleighEffectiveRate_def (δ_L B_num c_num c_den : ℝ) :
    rayleighEffectiveRate δ_L B_num c_num c_den =
      min (c_num * (δ_L / 2) ^ 2) (c_den * (δ_L ^ 2 / (2 * (B_num + 1))) ^ 2) := rfl

/-- Positivity of `rayleighEffectiveRate`. -/
theorem rayleighEffectiveRate_pos {δ_L B_num c_num c_den : ℝ}
    (hδ : 0 < δ_L) (hB : 0 ≤ B_num) (hcnum : 0 < c_num) (hcden : 0 < c_den) :
    0 < rayleighEffectiveRate δ_L B_num c_num c_den :=
  lt_min (by positivity) (by positivity)

/-- Effective sub-Gaussian rate constant for an RKHS quadratic form $\langle \phi, A \phi \rangle$
under operator concentration rate `c_op` and vector concentration rate `c_eig`. -/
def quadFormEffectiveRate (R_φ B_op c_op c_eig : ℝ) : ℝ :=
  min (c_op * ((2 * R_φ ^ 2)⁻¹) ^ 2) (c_eig * ((4 * B_op * R_φ)⁻¹) ^ 2)

/-- Unfolding formula for `quadFormEffectiveRate`. -/
theorem quadFormEffectiveRate_def (R_φ B_op c_op c_eig : ℝ) :
    quadFormEffectiveRate R_φ B_op c_op c_eig =
      min (c_op * ((2 * R_φ ^ 2)⁻¹) ^ 2) (c_eig * ((4 * B_op * R_φ)⁻¹) ^ 2) := rfl

/-- Positivity of `quadFormEffectiveRate`. -/
theorem quadFormEffectiveRate_pos {R_φ B_op c_op c_eig : ℝ}
    (hR : 0 < R_φ) (hB : 0 < B_op) (hcop : 0 < c_op) (hceig : 0 < c_eig) :
    0 < quadFormEffectiveRate R_φ B_op c_op c_eig :=
  lt_min (by positivity) (by positivity)

/-- Effective sub-Gaussian rate constant for the held-out RKHS Rayleigh quotient
$R(\widehat{\phi}; \widehat{\Sigma}, \widehat{\mathcal{L}}_\lambda)$ under test-fold operator
rate `c_op` and training-fold eigenfunction rate `c_eig`. -/
def rkhsRayleighEffectiveRate (δ_L R_φ B_op c_op c_eig : ℝ) : ℝ :=
  rayleighEffectiveRate δ_L (B_op * R_φ ^ 2)
    (quadFormEffectiveRate R_φ B_op c_op c_eig) (quadFormEffectiveRate R_φ B_op c_op c_eig)

/-- Unfolding formula for `rkhsRayleighEffectiveRate`. -/
theorem rkhsRayleighEffectiveRate_def (δ_L R_φ B_op c_op c_eig : ℝ) :
    rkhsRayleighEffectiveRate δ_L R_φ B_op c_op c_eig =
      rayleighEffectiveRate δ_L (B_op * R_φ ^ 2)
        (quadFormEffectiveRate R_φ B_op c_op c_eig)
        (quadFormEffectiveRate R_φ B_op c_op c_eig) := rfl

/-- Positivity of `rkhsRayleighEffectiveRate`. -/
theorem rkhsRayleighEffectiveRate_pos {δ_L R_φ B_op c_op c_eig : ℝ}
    (hδ : 0 < δ_L) (hR : 0 < R_φ) (hB : 0 < B_op) (hcop : 0 < c_op) (hceig : 0 < c_eig) :
    0 < rkhsRayleighEffectiveRate δ_L R_φ B_op c_op c_eig :=
  rayleighEffectiveRate_pos hδ (by positivity)
    (quadFormEffectiveRate_pos hR hB hcop hceig) (quadFormEffectiveRate_pos hR hB hcop hceig)

private lemma conc_of_imp_le_or {Ω : Type*} [MeasurableSpace Ω] (ℙ : MeasureTheory.Measure Ω)
    {E E₁ E₂ : Ω → ℝ} (K₁ K₂ r₁ r₂ α₁ α₂ : ℝ)
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hImp : ∀ (ω : Ω) (t : ℝ), 0 ≤ t → E₁ ω ≤ α₁ * t → E₂ ω ≤ α₂ * t → E ω ≤ t)
    (hConc₁ : ∀ t : ℝ, 0 ≤ t →
      ℙ {ω | t < E₁ ω} ≤ ENNReal.ofReal (K₁ * Real.exp (- r₁ * t ^ 2)))
    (hConc₂ : ∀ t : ℝ, 0 ≤ t →
      ℙ {ω | t < E₂ ω} ≤ ENNReal.ofReal (K₂ * Real.exp (- r₂ * t ^ 2))) :
    ∀ t : ℝ, 0 ≤ t →
      ℙ {ω | t < E ω} ≤
        ENNReal.ofReal ((K₁ + K₂) * Real.exp (- min (r₁ * α₁ ^ 2) (r₂ * α₂ ^ 2) * t ^ 2)) := by
  intro t ht
  have hsub : {ω | t < E ω} ⊆ {ω | α₁ * t < E₁ ω} ∪ {ω | α₂ * t < E₂ ω} := by
    intro ω hE
    simp only [Set.mem_ofPred_eq] at hE
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot
    exact not_lt_of_ge (hImp ω t ht hnot.1 hnot.2) hE
  set r_min : ℝ := min (r₁ * α₁ ^ 2) (r₂ * α₂ ^ 2)
  have hexp₁ : Real.exp (- r₁ * (α₁ * t) ^ 2) ≤ Real.exp (- r_min * t ^ 2) := by
    refine Real.exp_le_exp.mpr ?_
    linarith [mul_le_mul_of_nonneg_right (min_le_left (r₁ * α₁ ^ 2) (r₂ * α₂ ^ 2)) (sq_nonneg t),
      show - r₁ * (α₁ * t) ^ 2 = - ((r₁ * α₁ ^ 2) * t ^ 2) by ring]
  have hexp₂ : Real.exp (- r₂ * (α₂ * t) ^ 2) ≤ Real.exp (- r_min * t ^ 2) := by
    refine Real.exp_le_exp.mpr ?_
    linarith [mul_le_mul_of_nonneg_right (min_le_right (r₁ * α₁ ^ 2) (r₂ * α₂ ^ 2)) (sq_nonneg t),
      show - r₂ * (α₂ * t) ^ 2 = - ((r₂ * α₂ ^ 2) * t ^ 2) by ring]
  have hreal :
      K₁ * Real.exp (- r₁ * (α₁ * t) ^ 2) + K₂ * Real.exp (- r₂ * (α₂ * t) ^ 2) ≤
        (K₁ + K₂) * Real.exp (- r_min * t ^ 2) := by
    calc K₁ * Real.exp (- r₁ * (α₁ * t) ^ 2) + K₂ * Real.exp (- r₂ * (α₂ * t) ^ 2)
        ≤ K₁ * Real.exp (- r_min * t ^ 2) + K₂ * Real.exp (- r_min * t ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hexp₁ hK₁) (mul_le_mul_of_nonneg_left hexp₂ hK₂)
      _ = (K₁ + K₂) * Real.exp (- r_min * t ^ 2) := by ring
  calc ℙ {ω | t < E ω}
      ≤ ℙ ({ω | α₁ * t < E₁ ω} ∪ {ω | α₂ * t < E₂ ω}) := MeasureTheory.measure_mono hsub
    _ ≤ ℙ {ω | α₁ * t < E₁ ω} + ℙ {ω | α₂ * t < E₂ ω} := MeasureTheory.measure_union_le _ _
    _ ≤ ENNReal.ofReal (K₁ * Real.exp (- r₁ * (α₁ * t) ^ 2)) +
          ENNReal.ofReal (K₂ * Real.exp (- r₂ * (α₂ * t) ^ 2)) :=
        add_le_add (hConc₁ (α₁ * t) (mul_nonneg hα₁.le ht))
          (hConc₂ (α₂ * t) (mul_nonneg hα₂.le ht))
    _ = ENNReal.ofReal (K₁ * Real.exp (- r₁ * (α₁ * t) ^ 2) +
          K₂ * Real.exp (- r₂ * (α₂ * t) ^ 2)) :=
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ ≤ ENNReal.ofReal ((K₁ + K₂) * Real.exp (- r_min * t ^ 2)) :=
        ENNReal.ofReal_le_ofReal hreal

private lemma rayleigh_quotient_conc_of_num_den_conc
    {Ω : Type*} [MeasurableSpace Ω] (ℙ : MeasureTheory.Measure Ω)
    {numTest denTest : Ω → ℝ} {numPop denPop μInf δ_L B_num c_num c_den : ℝ}
    (K : ℝ) {N_f : ℕ}
    (hNf : 0 < N_f) (hδ : 0 < δ_L) (hK : 0 ≤ K)
    (hμ : μInf = rayleighQuotient numPop denPop)
    (hB : |numPop| ≤ B_num) (hdenPop : δ_L ≤ denPop) (hdenTest : ∀ ω, δ_L ≤ denTest ω)
    (hConcNum : ∀ t : ℝ, 0 ≤ t →
      ℙ {ω | t < |numTest ω - numPop|} ≤
        ENNReal.ofReal (K * Real.exp (- c_num * (N_f : ℝ) * t ^ 2)))
    (hConcDen : ∀ t : ℝ, 0 ≤ t →
      ℙ {ω | t < |denTest ω - denPop|} ≤
        ENNReal.ofReal (K * Real.exp (- c_den * (N_f : ℝ) * t ^ 2))) :
    ∀ t : ℝ, 0 ≤ t →
      ℙ {ω | t < |rayleighQuotient (numTest ω) (denTest ω) - μInf|} ≤
        ENNReal.ofReal ((2 * K) * Real.exp (- rayleighEffectiveRate δ_L B_num c_num c_den *
          (N_f : ℝ) * t ^ 2)) := by
  have hB_nonneg : 0 ≤ B_num := (abs_nonneg numPop).trans hB
  have hB1_pos : 0 < B_num + 1 := by linarith
  have hNf_pos : (0 : ℝ) < N_f := Nat.cast_pos.mpr hNf
  set α₁ : ℝ := δ_L / 2
  set α₂ : ℝ := δ_L ^ 2 / (2 * (B_num + 1))
  have hα₁ : 0 < α₁ := by positivity
  have hα₂ : 0 < α₂ := by positivity
  have hImp : ∀ (ω : Ω) (t : ℝ), 0 ≤ t →
      |numTest ω - numPop| ≤ α₁ * t → |denTest ω - denPop| ≤ α₂ * t →
      |rayleighQuotient (numTest ω) (denTest ω) - μInf| ≤ t := by
    intro ω t ht h₁ h₂
    rw [hμ, rayleighQuotient_def, rayleighQuotient_def, abs_sub_comm]
    have hq := rayleigh_quotient_sub_le hδ hdenPop (hdenTest ω) hB
      ((abs_sub_comm numPop (numTest ω)).trans_le h₁)
      ((abs_sub_comm denPop (denTest ω)).trans_le h₂)
    have h1 : α₁ * t / δ_L = t / 2 := by dsimp [α₁]; field_simp [hδ.ne']
    have h2 : B_num * (α₂ * t) / δ_L ^ 2 = (B_num / (2 * (B_num + 1))) * t := by
      dsimp [α₂]; field_simp [hδ.ne', hB1_pos.ne']
    have hfrac : B_num / (2 * (B_num + 1)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have h2_le : (B_num / (2 * (B_num + 1))) * t ≤ t / 2 := by
      linarith [mul_le_mul_of_nonneg_right hfrac ht]
    linarith
  have hcomb := conc_of_imp_le_or ℙ K K (c_num * (N_f : ℝ)) (c_den * (N_f : ℝ)) α₁ α₂
    hK hK hα₁ hα₂ hImp
    (fun s hs ↦ by have h := hConcNum s hs; rwa [neg_mul] at h)
    (fun s hs ↦ by have h := hConcDen s hs; rwa [neg_mul] at h)
  intro t ht
  have hrate_eq :
      - min (c_num * (N_f : ℝ) * α₁ ^ 2) (c_den * (N_f : ℝ) * α₂ ^ 2) * t ^ 2 =
        - rayleighEffectiveRate δ_L B_num c_num c_den * (N_f : ℝ) * t ^ 2 := by
    rw [rayleighEffectiveRate_def]
    have hmin :
        min (c_num * (N_f : ℝ) * α₁ ^ 2) (c_den * (N_f : ℝ) * α₂ ^ 2) =
          min (c_num * α₁ ^ 2) (c_den * α₂ ^ 2) * (N_f : ℝ) := by
      rw [min_mul_of_nonneg _ _ hNf_pos.le]; ring_nf
    rw [hmin]; ring
  have h2K : K + K = 2 * K := by ring
  have h := hcomb t ht
  rwa [hrate_eq, h2K] at h

/-- **Consistency of held-out Rayleigh cross-validation**:
if the population risk $R$ has strict separation margin $\Delta > 0$ at $c^\star$ and the
held-out test-fold Rayleigh quotients concentrate around $\mu_j^\infty(c)$ at rate
$c_{\mathrm{ray}} N_f$, then any minimizer $\widehat{c}_{\mathrm{ray}}$ of
$\widehat{R}_N^{\mathrm{ray}}$ satisfies
$$\mathbb{P}(\widehat{c}_{\mathrm{ray}} \ne c^\star) \le
2 M r F \exp\!\left(-\frac{c_{\mathrm{ray}} N_f \Delta^2}{4 r^2}\right).$$ -/
theorem rayleigh_cv_consistency_of_rayleigh_conc
    {Ω M : Type*} [MeasurableSpace Ω] (ℙ : MeasureTheory.Measure Ω)
    [Fintype M]
    {F r N_f : ℕ} (hF : 0 < F) (hr : 0 < r) (hNf : 0 < N_f)
    {numTest denTest : Fin F → M → Fin r → Ω → ℝ} {μInf : M → Fin r → ℝ}
    {cStar : M} {cHat : Ω → M} {c_ray Δ : ℝ}
    (hc : 0 < c_ray) (hΔ : 0 < Δ)
    (hMargin : ∀ c : M, c ≠ cStar → Δ ≤ popRisk r μInf c - popRisk r μInf cStar)
    (hConc : ∀ (f : Fin F) (c : M) (j : Fin r) (t : ℝ), 0 ≤ t →
      ℙ {ω | t < |rayleighQuotient (numTest f c j ω) (denTest f c j ω) - μInf c j|} ≤
        ENNReal.ofReal (2 * Real.exp (- c_ray * (N_f : ℝ) * t ^ 2)))
    (hSel : ∀ ω, IsCVMinimizer (fun c ↦ heldOutRayleighCVScore F r numTest denTest c ω)
      (cHat ω)) :
    ℙ {ω | cHat ω ≠ cStar} ≤
      ENNReal.ofReal (2 * (Fintype.card M : ℝ) * (r : ℝ) * (F : ℝ) *
        Real.exp (- c_ray * (N_f : ℝ) * Δ ^ 2 / (4 * (r : ℝ) ^ 2))) :=
  cv_consistency_union_bound ℙ hF hr hNf hc hΔ hMargin hConc hSel

/-- Single-fold (`F = 1`) specialization of `rayleigh_cv_consistency_of_rayleigh_conc`,
matching `\eqref{eq:cv-consistency-bound}` verbatim. -/
theorem rayleigh_cv_consistency_single_fold
    {Ω M : Type*} [MeasurableSpace Ω] (ℙ : MeasureTheory.Measure Ω)
    [Fintype M]
    {r N_f : ℕ} (hr : 0 < r) (hNf : 0 < N_f)
    {numTest denTest : Fin 1 → M → Fin r → Ω → ℝ} {μInf : M → Fin r → ℝ}
    {cStar : M} {cHat : Ω → M} {c_ray Δ : ℝ}
    (hc : 0 < c_ray) (hΔ : 0 < Δ)
    (hMargin : ∀ c : M, c ≠ cStar → Δ ≤ popRisk r μInf c - popRisk r μInf cStar)
    (hConc : ∀ (f : Fin 1) (c : M) (j : Fin r) (t : ℝ), 0 ≤ t →
      ℙ {ω | t < |rayleighQuotient (numTest f c j ω) (denTest f c j ω) - μInf c j|} ≤
        ENNReal.ofReal (2 * Real.exp (- c_ray * (N_f : ℝ) * t ^ 2)))
    (hSel : ∀ ω, IsCVMinimizer (fun c ↦ heldOutRayleighCVScore 1 r numTest denTest c ω)
      (cHat ω)) :
    ℙ {ω | cHat ω ≠ cStar} ≤
      ENNReal.ofReal (2 * (Fintype.card M : ℝ) * (r : ℝ) *
        Real.exp (- c_ray * (N_f : ℝ) * Δ ^ 2 / (4 * (r : ℝ) ^ 2))) := by
  simpa using rayleigh_cv_consistency_of_rayleigh_conc ℙ Nat.one_pos hr hNf hc hΔ hMargin hConc hSel

/-- **Held-out Rayleigh CV consistency from numerator and denominator concentration**:
if $\mu_j^\infty(c) = \mathrm{numPop}_{c,j} / \mathrm{denPop}_{c,j}$ with
$|\mathrm{numPop}_{c,j}| \le B_{\mathrm{num}}$ and $\mathrm{denPop}_{c,j},
\mathrm{denTest}_{f,c,j}(\omega) \ge \delta_L > 0$, and the test-fold numerators and denominators
concentrate around their population counterparts at rates $c_{\mathrm{num}} N_f$ and
$c_{\mathrm{den}} N_f$, then the held-out Rayleigh CV selector satisfies the exponential bound
$$\mathbb{P}(\widehat{c}_{\mathrm{ray}} \ne c^\star) \le
4 M r F \exp(-c_{\mathrm{eff}} N_f \Delta^2 / (4 r^2))$$
with $c_{\mathrm{eff}} =
\mathrm{rayleighEffectiveRate}(\delta_L, B_{\mathrm{num}}, c_{\mathrm{num}}, c_{\mathrm{den}}) > 0$.
-/
theorem rayleigh_cv_consistency_of_operator_conc
    {Ω M : Type*} [MeasurableSpace Ω] (ℙ : MeasureTheory.Measure Ω)
    [Fintype M]
    {F r N_f : ℕ} (hF : 0 < F) (hr : 0 < r) (hNf : 0 < N_f)
    {numTest denTest : Fin F → M → Fin r → Ω → ℝ}
    {numPop denPop μInf : M → Fin r → ℝ}
    {cStar : M} {cHat : Ω → M} {Δ δ_L B_num c_num c_den : ℝ}
    (hΔ : 0 < Δ) (hδ : 0 < δ_L) (hcnum : 0 < c_num) (hcden : 0 < c_den)
    (hμInf : ∀ c j, μInf c j = rayleighQuotient (numPop c j) (denPop c j))
    (hMargin : ∀ c : M, c ≠ cStar → Δ ≤ popRisk r μInf c - popRisk r μInf cStar)
    (hB : ∀ c j, |numPop c j| ≤ B_num)
    (hdenPop : ∀ c j, δ_L ≤ denPop c j)
    (hdenTest : ∀ f c j ω, δ_L ≤ denTest f c j ω)
    (hConcNum : ∀ (f : Fin F) (c : M) (j : Fin r) (t : ℝ), 0 ≤ t →
      ℙ {ω | t < |numTest f c j ω - numPop c j|} ≤
        ENNReal.ofReal (2 * Real.exp (- c_num * (N_f : ℝ) * t ^ 2)))
    (hConcDen : ∀ (f : Fin F) (c : M) (j : Fin r) (t : ℝ), 0 ≤ t →
      ℙ {ω | t < |denTest f c j ω - denPop c j|} ≤
        ENNReal.ofReal (2 * Real.exp (- c_den * (N_f : ℝ) * t ^ 2)))
    (hSel : ∀ ω, IsCVMinimizer (fun c ↦ heldOutRayleighCVScore F r numTest denTest c ω)
      (cHat ω)) :
    ℙ {ω | cHat ω ≠ cStar} ≤
      ENNReal.ofReal (4 * (Fintype.card M : ℝ) * (r : ℝ) * (F : ℝ) *
        Real.exp (- rayleighEffectiveRate δ_L B_num c_num c_den *
          (N_f : ℝ) * Δ ^ 2 / (4 * (r : ℝ) ^ 2))) := by
  have hB_nonneg : 0 ≤ B_num := (abs_nonneg _).trans (hB cStar ⟨0, hr⟩)
  have hrate_pos : 0 < rayleighEffectiveRate δ_L B_num c_num c_den :=
    rayleighEffectiveRate_pos hδ hB_nonneg hcnum hcden
  have h := prob_selection_ne_le_of_entry_conc ℙ hF hr 4
    (rayleighEffectiveRate δ_L B_num c_num c_den * (N_f : ℝ))
    hΔ (by norm_num) (mul_pos hrate_pos (Nat.cast_pos.mpr hNf)) hMargin
    (fun f c j t ht ↦ by
      have hconc := rayleigh_quotient_conc_of_num_den_conc ℙ 2 hNf hδ (by norm_num) (hμInf c j)
        (hB c j) (hdenPop c j) (hdenTest f c j) (hConcNum f c j) (hConcDen f c j) t ht
      have h4 : (2 : ℝ) * 2 = 4 := by norm_num
      rwa [h4, neg_mul] at hconc) hSel
  refine h.trans_eq ?_
  congr 3
  ring

private lemma quadForm_conc_of_op_and_vec_conc
    {Ω H : Type*} [MeasurableSpace Ω] (ℙ : MeasureTheory.Measure Ω)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ATest : Ω → (H →L[ℝ] H)} {APop : H →L[ℝ] H}
    {φTrain : Ω → H} {φPop : H}
    {R_φ B_op c_op c_eig : ℝ} {N_f : ℕ}
    (hNf : 0 < N_f) (hR : 0 < R_φ) (hB : 0 < B_op)
    (hNormPop : ‖φPop‖ ≤ R_φ) (hOpPop : ‖APop‖ ≤ B_op)
    (hNormTrain : ∀ ω, ‖φTrain ω‖ ≤ R_φ)
    (hConcA : ∀ t : ℝ, 0 ≤ t →
      ℙ {ω | t < ‖ATest ω - APop‖} ≤ ENNReal.ofReal (2 * Real.exp (- c_op * (N_f : ℝ) * t ^ 2)))
    (hConcφ : ∀ t : ℝ, 0 ≤ t →
      ℙ {ω | t < ‖φTrain ω - φPop‖} ≤ ENNReal.ofReal (2 * Real.exp (- c_eig * (N_f : ℝ) * t ^ 2))) :
    ∀ t : ℝ, 0 ≤ t →
      ℙ {ω | t < |⟪φTrain ω, ATest ω (φTrain ω)⟫_ℝ - ⟪φPop, APop φPop⟫_ℝ|} ≤
        ENNReal.ofReal (4 * Real.exp (- quadFormEffectiveRate R_φ B_op c_op c_eig *
          (N_f : ℝ) * t ^ 2)) := by
  have hNf_pos : (0 : ℝ) < N_f := Nat.cast_pos.mpr hNf
  set α₁ : ℝ := (2 * R_φ ^ 2)⁻¹
  set α₂ : ℝ := (4 * B_op * R_φ)⁻¹
  have hα₁ : 0 < α₁ := by positivity
  have hα₂ : 0 < α₂ := by positivity
  have hImp : ∀ (ω : Ω) (t : ℝ), 0 ≤ t →
      ‖ATest ω - APop‖ ≤ α₁ * t → ‖φTrain ω - φPop‖ ≤ α₂ * t →
      |⟪φTrain ω, ATest ω (φTrain ω)⟫_ℝ - ⟪φPop, APop φPop⟫_ℝ| ≤ t := by
    intro ω t ht hA hφ
    have hpert := abs_inner_op_sub_le (ATest ω) APop (φTrain ω) φPop
    have hsq : ‖φTrain ω‖ ^ 2 ≤ R_φ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hNormTrain ω) 2
    have hsum_norm : ‖φTrain ω‖ + ‖φPop‖ ≤ 2 * R_φ := by linarith [hNormTrain ω]
    have ht1 : ‖ATest ω - APop‖ * ‖φTrain ω‖ ^ 2 ≤ (α₁ * t) * R_φ ^ 2 :=
      mul_le_mul hA hsq (sq_nonneg _) (mul_nonneg hα₁.le ht)
    have ht2 : ‖APop‖ * (‖φTrain ω‖ + ‖φPop‖) * ‖φTrain ω - φPop‖ ≤
        (B_op * (2 * R_φ)) * (α₂ * t) := by
      refine mul_le_mul (mul_le_mul hOpPop hsum_norm (by positivity) hB.le)
        hφ (norm_nonneg _) (by positivity)
    have h1_eq : (α₁ * t) * R_φ ^ 2 = t / 2 := by dsimp [α₁]; field_simp [hR.ne']
    have h2_eq : (B_op * (2 * R_φ)) * (α₂ * t) = t / 2 := by
      dsimp [α₂]; field_simp [hB.ne', hR.ne']; ring
    linarith
  have hcomb := conc_of_imp_le_or ℙ 2 2 (c_op * (N_f : ℝ)) (c_eig * (N_f : ℝ)) α₁ α₂
    (by norm_num) (by norm_num) hα₁ hα₂ hImp
    (fun s hs ↦ by
      have h := hConcA s hs
      rwa [neg_mul] at h)
    (fun s hs ↦ by
      have h := hConcφ s hs
      rwa [neg_mul] at h)
  intro t ht
  have hrate_eq :
      - min (c_op * (N_f : ℝ) * α₁ ^ 2) (c_eig * (N_f : ℝ) * α₂ ^ 2) * t ^ 2 =
        - quadFormEffectiveRate R_φ B_op c_op c_eig * (N_f : ℝ) * t ^ 2 := by
    rw [quadFormEffectiveRate_def]
    have hmin :
        min (c_op * (N_f : ℝ) * α₁ ^ 2) (c_eig * (N_f : ℝ) * α₂ ^ 2) =
          min (c_op * α₁ ^ 2) (c_eig * α₂ ^ 2) * (N_f : ℝ) := by
      rw [min_mul_of_nonneg _ _ hNf_pos.le]
      ring_nf
    rw [hmin]
    ring
  have h4 : (2 : ℝ) + 2 = 4 := by norm_num
  have h := hcomb t ht
  rwa [hrate_eq, h4] at h

/-- **RKHS held-out Rayleigh CV consistency from test-fold operator and training-fold
eigenfunction concentration**:
if the test-fold RKHS operators $\widehat{\Sigma}^{(f,\mathrm{test})},
\widehat{\mathcal{L}}_\lambda^{(f,\mathrm{test})}$ concentrate around their population
counterparts at rate $c_{\mathrm{op}} N_f$ and the training-fold eigenfunctions
$\widehat{\phi}_j^{(f,\mathrm{train})}$ concentrate around $\phi_j^\infty$ at rate
$c_{\mathrm{eig}} N_f$, then any minimizer $\widehat{c}_{\mathrm{ray}}$ of
`rkhsHeldOutRayleighCVScore` satisfies
$$\mathbb{P}(\widehat{c}_{\mathrm{ray}} \ne c^\star) \le
8 M r F \exp(-c_{\mathrm{eff}} N_f \Delta^2 / (4 r^2))$$
with $c_{\mathrm{eff}} = \mathrm{rkhsRayleighEffectiveRate}(\delta_L, R_\phi, B_{\mathrm{op}},
c_{\mathrm{op}}, c_{\mathrm{eig}}) > 0$. -/
theorem rkhs_rayleigh_cv_consistency_of_operator_conc
    {Ω M H : Type*} [MeasurableSpace Ω] (ℙ : MeasureTheory.Measure Ω)
    [Fintype M]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {F r N_f : ℕ} (hF : 0 < F) (hr : 0 < r) (hNf : 0 < N_f)
    {sigmaPop LregPop : M → (H →L[ℝ] H)} {φPop : M → Fin r → H}
    {sigmaTest LregTest : Fin F → M → Ω → (H →L[ℝ] H)}
    {φTrain : Fin F → M → Fin r → Ω → H}
    {μInf : M → Fin r → ℝ}
    {cStar : M} {cHat : Ω → M} {Δ δ_L R_φ B_op c_op c_eig : ℝ}
    (hΔ : 0 < Δ) (hδ : 0 < δ_L) (hR : 0 < R_φ) (hB : 0 < B_op)
    (hcop : 0 < c_op) (hceig : 0 < c_eig)
    (hμInf : ∀ c j, μInf c j = rkhsRayleighQuotient (sigmaPop c) (LregPop c) (φPop c j))
    (hMargin : ∀ c : M, c ≠ cStar → Δ ≤ popRisk r μInf c - popRisk r μInf cStar)
    (hNormPop : ∀ c j, ‖φPop c j‖ ≤ R_φ)
    (hOpPop : ∀ c, ‖sigmaPop c‖ ≤ B_op ∧ ‖LregPop c‖ ≤ B_op)
    (hDenPop : ∀ c j, δ_L ≤ ⟪φPop c j, LregPop c (φPop c j)⟫_ℝ)
    (hNormTrain : ∀ f c j ω, ‖φTrain f c j ω‖ ≤ R_φ)
    (hDenTest : ∀ f c j ω, δ_L ≤ ⟪φTrain f c j ω, LregTest f c ω (φTrain f c j ω)⟫_ℝ)
    (hConcSigma : ∀ (f : Fin F) (c : M) (t : ℝ), 0 ≤ t →
      ℙ {ω | t < ‖sigmaTest f c ω - sigmaPop c‖} ≤
        ENNReal.ofReal (2 * Real.exp (- c_op * (N_f : ℝ) * t ^ 2)))
    (hConcL : ∀ (f : Fin F) (c : M) (t : ℝ), 0 ≤ t →
      ℙ {ω | t < ‖LregTest f c ω - LregPop c‖} ≤
        ENNReal.ofReal (2 * Real.exp (- c_op * (N_f : ℝ) * t ^ 2)))
    (hConcφ : ∀ (f : Fin F) (c : M) (j : Fin r) (t : ℝ), 0 ≤ t →
      ℙ {ω | t < ‖φTrain f c j ω - φPop c j‖} ≤
        ENNReal.ofReal (2 * Real.exp (- c_eig * (N_f : ℝ) * t ^ 2)))
    (hSel : ∀ ω, IsCVMinimizer
      (fun c ↦ rkhsHeldOutRayleighCVScore F r sigmaTest LregTest φTrain c ω) (cHat ω)) :
    ℙ {ω | cHat ω ≠ cStar} ≤
      ENNReal.ofReal (8 * (Fintype.card M : ℝ) * (r : ℝ) * (F : ℝ) *
        Real.exp (- rkhsRayleighEffectiveRate δ_L R_φ B_op c_op c_eig *
          (N_f : ℝ) * Δ ^ 2 / (4 * (r : ℝ) ^ 2))) := by
  have hrate_pos : 0 < rkhsRayleighEffectiveRate δ_L R_φ B_op c_op c_eig :=
    rkhsRayleighEffectiveRate_pos hδ hR hB hcop hceig
  have h := prob_selection_ne_le_of_entry_conc ℙ hF hr 8
    (rkhsRayleighEffectiveRate δ_L R_φ B_op c_op c_eig * (N_f : ℝ))
    hΔ (by norm_num) (mul_pos hrate_pos (Nat.cast_pos.mpr hNf)) hMargin
    (fun f c j t ht ↦ by
      have hnumPop_bound : |⟪φPop c j, sigmaPop c (φPop c j)⟫_ℝ| ≤ B_op * R_φ ^ 2 := by
        calc |⟪φPop c j, sigmaPop c (φPop c j)⟫_ℝ|
            ≤ ‖φPop c j‖ * ‖sigmaPop c (φPop c j)‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖φPop c j‖ * (‖sigmaPop c‖ * ‖φPop c j‖) :=
              mul_le_mul_of_nonneg_left ((sigmaPop c).le_opNorm _) (norm_nonneg _)
          _ = ‖sigmaPop c‖ * ‖φPop c j‖ ^ 2 := by ring
          _ ≤ B_op * R_φ ^ 2 :=
              mul_le_mul (hOpPop c).1 (pow_le_pow_left₀ (norm_nonneg _) (hNormPop c j) 2)
                (sq_nonneg _) hB.le
      have hconcNum := quadForm_conc_of_op_and_vec_conc ℙ hNf hR hB
        (hNormPop c j) (hOpPop c).1 (hNormTrain f c j) (hConcSigma f c) (hConcφ f c j)
      have hconcDen := quadForm_conc_of_op_and_vec_conc ℙ hNf hR hB
        (hNormPop c j) (hOpPop c).2 (hNormTrain f c j) (hConcL f c) (hConcφ f c j)
      have hconc := rayleigh_quotient_conc_of_num_den_conc ℙ 4 hNf hδ (by norm_num) (hμInf c j)
        hnumPop_bound (hDenPop c j) (hDenTest f c j) hconcNum hconcDen t ht
      have h8 : (2 : ℝ) * 4 = 8 := by norm_num
      rw [rkhsRayleighEffectiveRate_def]
      rwa [h8, neg_mul] at hconc) hSel
  refine h.trans_eq ?_
  congr 3
  ring

/-- **Asymptotic consistency of RKHS held-out Rayleigh CV**:
under the operator and eigenfunction concentration hypotheses as $N_f \to \infty$, the held-out
Rayleigh CV selector converges in probability to the population optimum $c^\star$. -/
theorem rkhs_rayleigh_cv_consistency_asymptotic
    {Ω M H : Type*} [MeasurableSpace Ω] (ℙ : MeasureTheory.Measure Ω)
    [Finite M]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {F r : ℕ} (hF : 0 < F) (hr : 0 < r)
    (sigmaPop LregPop : M → (H →L[ℝ] H)) (φPop : M → Fin r → H)
    (sigmaTestSeq LregTestSeq : ℕ → Fin F → M → Ω → (H →L[ℝ] H))
    (φTrainSeq : ℕ → Fin F → M → Fin r → Ω → H)
    (μInf : M → Fin r → ℝ) {cStar : M} (cHatSeq : ℕ → Ω → M)
    {Δ δ_L R_φ B_op c_op c_eig : ℝ}
    (hΔ : 0 < Δ) (hδ : 0 < δ_L) (hR : 0 < R_φ) (hB : 0 < B_op)
    (hcop : 0 < c_op) (hceig : 0 < c_eig)
    (hμInf : ∀ c j, μInf c j = rkhsRayleighQuotient (sigmaPop c) (LregPop c) (φPop c j))
    (hMargin : ∀ c : M, c ≠ cStar → Δ ≤ popRisk r μInf c - popRisk r μInf cStar)
    (hNormPop : ∀ c j, ‖φPop c j‖ ≤ R_φ)
    (hOpPop : ∀ c, ‖sigmaPop c‖ ≤ B_op ∧ ‖LregPop c‖ ≤ B_op)
    (hDenPop : ∀ c j, δ_L ≤ ⟪φPop c j, LregPop c (φPop c j)⟫_ℝ)
    (hNormTrain : ∀ N_f f c j ω, ‖φTrainSeq N_f f c j ω‖ ≤ R_φ)
    (hDenTest : ∀ N_f f c j ω,
      δ_L ≤ ⟪φTrainSeq N_f f c j ω, LregTestSeq N_f f c ω (φTrainSeq N_f f c j ω)⟫_ℝ)
    (hConcSigma : ∀ N_f : ℕ, 0 < N_f → ∀ (f : Fin F) (c : M) (t : ℝ), 0 ≤ t →
      ℙ {ω | t < ‖sigmaTestSeq N_f f c ω - sigmaPop c‖} ≤
        ENNReal.ofReal (2 * Real.exp (- c_op * (N_f : ℝ) * t ^ 2)))
    (hConcL : ∀ N_f : ℕ, 0 < N_f → ∀ (f : Fin F) (c : M) (t : ℝ), 0 ≤ t →
      ℙ {ω | t < ‖LregTestSeq N_f f c ω - LregPop c‖} ≤
        ENNReal.ofReal (2 * Real.exp (- c_op * (N_f : ℝ) * t ^ 2)))
    (hConcφ : ∀ N_f : ℕ, 0 < N_f → ∀ (f : Fin F) (c : M) (j : Fin r) (t : ℝ), 0 ≤ t →
      ℙ {ω | t < ‖φTrainSeq N_f f c j ω - φPop c j‖} ≤
        ENNReal.ofReal (2 * Real.exp (- c_eig * (N_f : ℝ) * t ^ 2)))
    (hSel : ∀ N_f : ℕ, ∀ ω, IsCVMinimizer
      (fun c ↦ rkhsHeldOutRayleighCVScore F r (sigmaTestSeq N_f) (LregTestSeq N_f)
        (φTrainSeq N_f) c ω) (cHatSeq N_f ω)) :
    Filter.Tendsto (fun N_f ↦ (ℙ {ω | cHatSeq N_f ω ≠ cStar}).toReal)
      Filter.atTop (nhds 0) := by
  let _ := Fintype.ofFinite M
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hrate_pos : 0 < rkhsRayleighEffectiveRate δ_L R_φ B_op c_op c_eig :=
    rkhsRayleighEffectiveRate_pos hδ hR hB hcop hceig
  set eff : ℝ := rkhsRayleighEffectiveRate δ_L R_φ B_op c_op c_eig
  have hα : 0 < eff * Δ ^ 2 / (4 * (r : ℝ) ^ 2) := by positivity
  refine (tendsto_prob_ne_zero_of_exp_bound ℙ
    (8 * (Fintype.card M : ℝ) * (r : ℝ) * (F : ℝ))
    (eff * Δ ^ 2 / (4 * (r : ℝ) ^ 2)) (by positivity) hα fun N_f hNf ↦ ?_).2
  have heq :
      - eff * (N_f : ℝ) * Δ ^ 2 / (4 * (r : ℝ) ^ 2) =
        - (eff * Δ ^ 2 / (4 * (r : ℝ) ^ 2)) * (N_f : ℝ) := by ring
  rw [← heq]
  exact rkhs_rayleigh_cv_consistency_of_operator_conc ℙ hF hr hNf hΔ hδ hR hB hcop hceig
    hμInf hMargin hNormPop hOpPop hDenPop (hNormTrain N_f) (hDenTest N_f)
    (hConcSigma N_f hNf) (hConcL N_f hNf) (hConcφ N_f hNf) (hSel N_f)

end RayleighCV

/-! ### 5. Spectral-Gap Ratio Cross-Validation Variant -/

section GapCV

/-- Population negative spectral-gap ratio risk
$R^{\mathrm{gap}}(c) = -\mu_r^\infty(c) / \mu_{r+1}^\infty(c)$ for candidate $c$. -/
def popGapRisk {M : Type*} (μInf_r μInf_r1 : M → ℝ) (cand : M) : ℝ :=
  - rayleighQuotient (μInf_r cand) (μInf_r1 cand)

/-- Unfolding formula for `popGapRisk`. -/
theorem popGapRisk_def {M : Type*} (μInf_r μInf_r1 : M → ℝ) (cand : M) :
    popGapRisk μInf_r μInf_r1 cand = - (μInf_r cand / μInf_r1 cand) := rfl

/-- Empirical negative spectral-gap ratio score
$\widehat{R}^{\mathrm{gap}}(c) = -\widehat{\mu}_r(c) / \widehat{\mu}_{r+1}(c)$
for candidate $c$. -/
def empGapCVScore {Ω M : Type*} (μHat_r μHat_r1 : M → Ω → ℝ) (cand : M) (ω : Ω) : ℝ :=
  - rayleighQuotient (μHat_r cand ω) (μHat_r1 cand ω)

/-- Unfolding formula for `empGapCVScore`. -/
theorem empGapCVScore_def {Ω M : Type*} (μHat_r μHat_r1 : M → Ω → ℝ) (cand : M) (ω : Ω) :
    empGapCVScore μHat_r μHat_r1 cand ω = - (μHat_r cand ω / μHat_r1 cand ω) := rfl

/-- **Consistency of the spectral-gap ratio CV selector**:
if the population gap-ratio risk has strict margin $\Delta > 0$ at $c^\star$, the $(r+1)$-th
eigenvalues are bounded below by $\delta > 0$, $|\mu_r^\infty(c)| \le B$, and
$\widehat{\mu}_r(c), \widehat{\mu}_{r+1}(c)$ concentrate around their population values at rate
$c_{\mathrm{const}} N_f$, then any minimizer $\widehat{c}_{\mathrm{gap}}$ of
`empGapCVScore` satisfies
$$\mathbb{P}(\widehat{c}_{\mathrm{gap}} \ne c^\star) \le
4 M \exp(-c_{\mathrm{eff}} N_f \Delta^2 / 4)$$
with $c_{\mathrm{eff}} =
\mathrm{rayleighEffectiveRate}(\delta, B, c_{\mathrm{const}}, c_{\mathrm{const}}) > 0$. -/
theorem gap_cv_consistency
    {Ω M : Type*} [MeasurableSpace Ω] (ℙ : MeasureTheory.Measure Ω)
    [Fintype M]
    {N_f : ℕ} (hNf : 0 < N_f)
    {μHat_r μHat_r1 : M → Ω → ℝ} {μInf_r μInf_r1 : M → ℝ}
    {cStar : M} {cHat : Ω → M} {Δ δ B c_const : ℝ}
    (hΔ : 0 < Δ) (hδ : 0 < δ) (hc : 0 < c_const)
    (hMargin : ∀ c : M, c ≠ cStar →
      Δ ≤ popGapRisk μInf_r μInf_r1 c - popGapRisk μInf_r μInf_r1 cStar)
    (hB : ∀ c : M, |μInf_r c| ≤ B)
    (hdenPop : ∀ c : M, δ ≤ μInf_r1 c)
    (hdenHat : ∀ c ω, δ ≤ μHat_r1 c ω)
    (hConc_r : ∀ (c : M) (t : ℝ), 0 ≤ t →
      ℙ {ω | t < |μHat_r c ω - μInf_r c|} ≤
        ENNReal.ofReal (2 * Real.exp (- c_const * (N_f : ℝ) * t ^ 2)))
    (hConc_r1 : ∀ (c : M) (t : ℝ), 0 ≤ t →
      ℙ {ω | t < |μHat_r1 c ω - μInf_r1 c|} ≤
        ENNReal.ofReal (2 * Real.exp (- c_const * (N_f : ℝ) * t ^ 2)))
    (hSel : ∀ ω, IsCVMinimizer (fun c ↦ empGapCVScore μHat_r μHat_r1 c ω) (cHat ω)) :
    ℙ {ω | cHat ω ≠ cStar} ≤
      ENNReal.ofReal (4 * (Fintype.card M : ℝ) *
        Real.exp (- rayleighEffectiveRate δ B c_const c_const * (N_f : ℝ) * Δ ^ 2 / 4)) := by
  let numT : Fin 1 → M → Fin 1 → Ω → ℝ := fun _ c _ ω ↦ μHat_r c ω
  let denT : Fin 1 → M → Fin 1 → Ω → ℝ := fun _ c _ ω ↦ μHat_r1 c ω
  let μI : M → Fin 1 → ℝ := fun c _ ↦ rayleighQuotient (μInf_r c) (μInf_r1 c)
  have hpop : ∀ c : M, popRisk 1 μI c = popGapRisk μInf_r μInf_r1 c := fun c ↦ by
    dsimp [popRisk, popGapRisk, μI]; simp
  have hemp : ∀ (c : M) (ω : Ω),
      heldOutRayleighCVScore 1 1 numT denT c ω = empGapCVScore μHat_r μHat_r1 c ω := fun c ω ↦ by
    dsimp [heldOutRayleighCVScore, empGapCVScore, numT, denT]; simp
  simpa using rayleigh_cv_consistency_of_operator_conc ℙ (cHat := cHat)
    Nat.one_pos Nat.one_pos hNf hΔ hδ hc hc (fun _ _ ↦ rfl)
    (fun c hc_ne ↦ by rw [hpop c, hpop cStar]; exact hMargin c hc_ne)
    (fun c _ ↦ hB c) (fun c _ ↦ hdenPop c) (fun _ c _ ω ↦ hdenHat c ω)
    (fun _ c _ t ht ↦ hConc_r c t ht) (fun _ c _ t ht ↦ hConc_r1 c t ht)
    (fun ω c ↦ by dsimp only; rw [hemp, hemp]; exact hSel ω c)

end GapCV

/-! ### 6. Non-Vacuity and Concrete Instantiation Witnesses -/

section Witnesses

/-- Concrete two-candidate kernel dictionary witness verifying strict population margin
$\Delta = 3/4 > 0$, canonical minimizer selection `cvSelector`, and deterministic recovery. -/
theorem cv_selection_fin_two_witness :
    let μInf : Fin 2 → Fin 2 → ℝ := fun c ↦ if c = 0 then ![1, 2⁻¹] else ![2⁻¹, 4⁻¹]
    popRisk 2 μInf 0 = -(3 / 2) ∧
      popRisk 2 μInf 1 = -(3 / 4) ∧
      (∀ c : Fin 2, c ≠ 0 → 3 / 4 ≤ popRisk 2 μInf c - popRisk 2 μInf 0) ∧
      cvSelector (popRisk 2 μInf) = 0 := by
  intro μInf
  have h0 : popRisk 2 μInf 0 = -(3 / 2) := by
    simp only [popRisk_def, μInf, ↓reduceIte, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]; norm_num
  have h1 : popRisk 2 μInf 1 = -(3 / 4) := by
    simp only [popRisk_def, μInf, one_ne_zero, ↓reduceIte, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]; norm_num
  have hmargin : ∀ c : Fin 2, c ≠ 0 → 3 / 4 ≤ popRisk 2 μInf c - popRisk 2 μInf 0 := by
    intro c hc; fin_cases c
    · exact absurd rfl hc
    · dsimp at hc ⊢; rw [h0, h1]; norm_num
  have hsel : cvSelector (popRisk 2 μInf) = 0 := by
    refine cvSelector_eq_of_strict_min fun c hc ↦ ?_; linarith [hmargin c hc]
  exact ⟨h0, h1, hmargin, hsel⟩

/-- Concrete `Fin 2` Rayleigh quotient and perturbation witness verifying exact evaluation and
continuity error control. -/
theorem nystrom_rayleigh_fin_two_witness :
    nystromRayleighQuotient (1 : Matrix (Fin 2) (Fin 2) ℝ)
      ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (![1, 0] : Fin 2 → ℝ) = (2 : ℝ)⁻¹ ∧
      |rayleighQuotient 1 2 - rayleighQuotient (11 / 10) (21 / 10)| ≤
        (1 / 10) / 2 + 1 * (1 / 10) / 2 ^ 2 := by
  refine ⟨?_, ?_⟩
  · simp only [nystromRayleighQuotient_def, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct,
      Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; norm_num
  · simpa only [rayleighQuotient_def] using
      rayleigh_quotient_sub_le (num₁ := 1) (den₁ := 2) (num₂ := 11 / 10) (den₂ := 21 / 10)
        (δ_L := 2) (B_num := 1) (ε_num := 1 / 10) (ε_den := 1 / 10)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Witnesses

end KernelizedDiffusionMaps
