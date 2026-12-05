

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angelika Silbernagel, Christian H. Weiß,
   "The Integer-valued Moving-Average Random Field", arXiv:2604.13779,
   https://arxiv.org/abs/2604.13779, DOI: https://doi.org/10.1007/s11009-026-10321-7. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_13779.BivariatePoisson
public import Papers.arxiv_2604_13779.RandomField
public import Papers.arxiv_2604_13779.ThinningModels

import TauCeti.Probability.Distributions.Poisson.Sum

/-!
# Special Cases of Integer-Valued Moving-Average Random Fields

This module formalizes the special marginal families and cross-thinning dependence models of
stationary $\mathrm{INMA}(q_1, q_2)$ count random fields on $\mathbb{Z} \times \mathbb{Z}$
(`arXiv:2604.13779v3`, Section 4 and Appendix A.3):

1. **Compound Poisson and Poisson marginals**: $\mathrm{CP}(r, \nu)$ innovations yield
   $\mathrm{CP}((q_1 + 1)(q_2 + 1) r, \mu_{\mathrm{jump}})$ observations, and
   $\mathrm{Poi}(\mu_\varepsilon)$ innovations yield $\mathrm{Poi}(\mu_\varepsilon \beta_\bullet)$
   observations with mean and variance $\mu_\varepsilon \beta_\bullet$.
2. **Spatial autocorrelation and Poisson INMA dependence**: closed-form spatial autocorrelation
   $\rho(k, l) \in [0, 1]$, symmetric bivariate Poisson lag laws, affine conditional mean and
   variance given $X_{s-k, t-l} = x$, and symmetric Skellam–Bessel jump and strict-order formulas.
3. **Independence thinning model and zero-lag counterexample**: factored single-trial and
   thinning-vector generating functions, sharp nonzero-lag $(k, l) \neq (0, 0)$ single-trial,
   autocovariance, and autocorrelation formulas, and an explicit order-$(1, 1)$ Poisson
   counterexample showing that the $(k, l) \neq (0, 0)$ hypothesis is sharp.
4. **Multinomial spread thinning model and intended-domain witnesses**: vanishing cross-lag
   coincidences for $(k, l) \neq (0, 0)$, product-Poisson thinning vectors, full-lattice i.i.d.
   $\mathrm{Poi}(\mu_\varepsilon \beta_\bullet)$ observation law under Poisson innovations, and
   explicit non-degenerate order-$(1, 1)$ joint satisfiability witnesses.

## Main declarations

* **Marginals**:
  `Papers.arxiv_2604_13779.IsINMARandomField.exists_hasLaw_inmaField_compoundPoissonMeasure`,
  `Papers.arxiv_2604_13779.IsINMARandomField.hasLaw_inmaField_poissonMeasure`,
  `Papers.arxiv_2604_13779.IsINMARandomField.pgf_inmaField_of_poissonMeasure`,
  `Papers.arxiv_2604_13779.IsINMARandomField.integral_inmaField_of_poissonMeasure`,
  `Papers.arxiv_2604_13779.IsINMARandomField.variance_inmaField_of_poissonMeasure`.
* **Poisson spatial dependence**: `Papers.arxiv_2604_13779.inmaAutocorr`,
  `Papers.arxiv_2604_13779.poissonInmaCovRate`, `Papers.arxiv_2604_13779.poissonInmaExcessRate`,
  `Papers.arxiv_2604_13779.IsINMARandomField.inmaAutocorr_of_poissonMeasure`,
  `Papers.arxiv_2604_13779.IsINMARandomField.bivariatePGF_inmaField_eq_exp_inmaAutocorr`,
  `Papers.arxiv_2604_13779.IsINMARandomField.hasLaw_pair_inmaField_bivariatePoissonMeasure`,
  `Papers.arxiv_2604_13779.IsINMARandomField.integral_cond_inmaField_of_poissonMeasure`,
  `Papers.arxiv_2604_13779.IsINMARandomField.variance_cond_inmaField_of_poissonMeasure`,
  `Papers.arxiv_2604_13779.IsINMARandomField.measureReal_eq_add_inmaField_of_poissonMeasure`,
  `Papers.arxiv_2604_13779.IsINMARandomField.measureReal_eq_sub_inmaField_of_poissonMeasure`,
  `Papers.arxiv_2604_13779.IsINMARandomField.measureReal_lt_inmaField_of_poissonMeasure`.
* **Independence and spread models**: `Papers.arxiv_2604_13779.isINMARandomField_indepThinMeasure`,
  `Papers.arxiv_2604_13779.IsINMARandomField.covariance_inmaField_of_isIndepThinningModel`,
  `Papers.arxiv_2604_13779.IsINMARandomField.inmaAutocorr_poisson_of_isIndepThinningModel`,
  `Papers.arxiv_2604_13779.indepCounterexampleMeasure`,
  `Papers.arxiv_2604_13779.isINMARandomField_spreadThinMeasure`,
  `Papers.arxiv_2604_13779.IsINMARandomField.hasLaw_inmaThinVec_poisson_spreadThinMeasure`,
  `Papers.arxiv_2604_13779.IsINMARandomField.hasLaw_inmaField_infinitePi_poisson_spreadThinMeasure`,
  `Papers.arxiv_2604_13779.IsINMARandomField.iIndepFun_inmaField_poisson_spreadThinMeasure`,
  `Papers.arxiv_2604_13779.indepModel_intendedDomain_witness`,
  `Papers.arxiv_2604_13779.spreadModel_intendedDomain_witness`.

## Source correspondence

* Section 4, compound Poisson invariance (lines 316–317) and Example 4.1
  (`\label{example: inma poisson}`, `\label{eq: pgf poisson}`):
  `Papers.arxiv_2604_13779.IsINMARandomField.exists_hasLaw_inmaField_compoundPoissonMeasure`,
  `Papers.arxiv_2604_13779.IsINMARandomField.pgf_innov_of_poissonMeasure`,
  `Papers.arxiv_2604_13779.IsINMARandomField.hasLaw_inmaField_poissonMeasure`,
  `Papers.arxiv_2604_13779.IsINMARandomField.pgf_inmaField_of_poissonMeasure`,
  `Papers.arxiv_2604_13779.IsINMARandomField.integral_inmaField_of_poissonMeasure`,
  `Papers.arxiv_2604_13779.IsINMARandomField.variance_inmaField_of_poissonMeasure`.
* Section 4, Corollary 4.2 (`\label{corollary: poisson inma dependence}`, `\label{PoiINMA_acf}`)
  and Appendix A.3 (`\label{app: Proof of Corollary corollary: poisson inma dependence}`):
  `Papers.arxiv_2604_13779.inmaAutocorr`, `Papers.arxiv_2604_13779.poissonInmaCovRate`,
  `Papers.arxiv_2604_13779.poissonInmaExcessRate`,
  `Papers.arxiv_2604_13779.IsINMARandomField.covariance_inmaField_of_poissonMeasure`,
  `Papers.arxiv_2604_13779.IsINMARandomField.inmaAutocorr_of_poissonMeasure`,
  `Papers.arxiv_2604_13779.IsINMARandomField.bivariatePGF_inmaField_eq_exp_covRate`,
  `Papers.arxiv_2604_13779.IsINMARandomField.bivariatePGF_inmaField_eq_exp_inmaAutocorr`,
  `Papers.arxiv_2604_13779.IsINMARandomField.hasLaw_pair_inmaField_bivariatePoissonMeasure`,
  `Papers.arxiv_2604_13779.IsINMARandomField.hasLaw_cond_inmaField_of_poissonMeasure`,
  `Papers.arxiv_2604_13779.IsINMARandomField.integral_cond_inmaField_of_poissonMeasure`,
  `Papers.arxiv_2604_13779.IsINMARandomField.variance_cond_inmaField_of_poissonMeasure`,
  `Papers.arxiv_2604_13779.IsINMARandomField.hasLaw_sub_inmaField_skellamMeasure`,
  `Papers.arxiv_2604_13779.IsINMARandomField.measureReal_eq_add_inmaField_of_poissonMeasure`,
  `Papers.arxiv_2604_13779.IsINMARandomField.measureReal_eq_sub_inmaField_of_poissonMeasure`,
  `Papers.arxiv_2604_13779.IsINMARandomField.measureReal_lt_eq_gt_inmaField_of_poissonMeasure`,
  `Papers.arxiv_2604_13779.IsINMARandomField.measureReal_lt_inmaField_of_poissonMeasure`.
* Section 4, Example 4.3 (`\label{example: inma independence}`,
  `\label{equation: pgf Z independence}`):
  `Papers.arxiv_2604_13779.isINMARandomField_indepThinMeasure`,
  `Papers.arxiv_2604_13779.IsINMARandomField.jointPGF_trial_of_isIndepThinningModel`,
  `Papers.arxiv_2604_13779.IsINMARandomField.jointPGF_inmaThinVec_of_isIndepThinningModel`,
  `Papers.arxiv_2604_13779.IsINMARandomField.jointPGF_inmaThinVec_poisson_of_isIndepThinningModel`,
  `IsINMARandomField.measureReal_inmaTrialAt_both_one_of_isIndepThinningModel`,
  `Papers.arxiv_2604_13779.IsINMARandomField.covariance_inmaField_of_isIndepThinningModel`,
  `Papers.arxiv_2604_13779.IsINMARandomField.inmaAutocorr_poisson_of_isIndepThinningModel`.
* Section 4, Example 4.4 (`\label{example: inma spread model}`,
  `\label{equation: pgf Z spread}`, `\label{equation: pgf Y spread}`):
  `Papers.arxiv_2604_13779.isINMARandomField_spreadThinMeasure`,
  `Papers.arxiv_2604_13779.IsINMARandomField.measureReal_inmaTrialAt_both_one_spreadThinMeasure`,
  `Papers.arxiv_2604_13779.IsINMARandomField.covariance_inmaField_spreadThinMeasure`,
  `Papers.arxiv_2604_13779.IsINMARandomField.jointPGF_trial_spreadThinMeasure`,
  `Papers.arxiv_2604_13779.IsINMARandomField.jointPGF_inmaThinVec_spreadThinMeasure`,
  `Papers.arxiv_2604_13779.IsINMARandomField.jointPGF_inmaThinVec_poisson_spreadThinMeasure`,
  `Papers.arxiv_2604_13779.IsINMARandomField.jointPGF_inmaThinVec_poisson_spreadThinMeasure_prod`,
  `Papers.arxiv_2604_13779.IsINMARandomField.hasLaw_inmaThinVec_poisson_spreadThinMeasure`,
  `Papers.arxiv_2604_13779.IsINMARandomField.iIndepFun_inmaThinVec_coord_poisson_spreadThinMeasure`,
  `Papers.arxiv_2604_13779.IsINMARandomField.covariance_inmaField_poisson_spreadThinMeasure`,
  `Papers.arxiv_2604_13779.IsINMARandomField.inmaAutocorr_poisson_spreadThinMeasure`,
  `Papers.arxiv_2604_13779.IsINMARandomField.hasLaw_inmaField_infinitePi_poisson_spreadThinMeasure`,
  `Papers.arxiv_2604_13779.IsINMARandomField.iIndepFun_inmaField_poisson_spreadThinMeasure`,
  `Papers.arxiv_2604_13779.IsINMARandomField.indepFun_lag_inmaField_poisson_spreadThinMeasure`.

-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory unitInterval

namespace Papers.arxiv_2604_13779

/-! ### Compound Poisson and Poisson marginal distributions -/

section MarginalSpecialCases

private lemma iIndepFun_exists_hasLaw_finset_sum_compoundPoissonMeasure
    {Ω κ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : κ → Ω → ℕ} {r : ℝ≥0} (hIndep : iIndepFun T P) (s : Finset κ)
    (hLaw : ∀ k ∈ s, ∃ μ_k : Measure ℕ, IsProbabilityMeasure μ_k ∧
      HasLaw (T k) (TauCeti.Probability.compoundPoissonMeasure r μ_k) P) :
    ∃ μ_s : Measure ℕ, IsProbabilityMeasure μ_s ∧
      HasLaw (∑ k ∈ s, T k)
        (TauCeti.Probability.compoundPoissonMeasure ((s.card : ℕ) * r) μ_s) P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Measure.dirac 0, inferInstance, ?_⟩
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul,
      TauCeti.Probability.compoundPoissonMeasure_zero, Finset.sum_empty]
    exact ⟨measurable_const.aemeasurable, Measure.map_const P 0 |>.trans (by simp)⟩
  | insert a s ha ih =>
    obtain ⟨μ_s, _, hLaw_s⟩ := ih fun k hk ↦ hLaw k (Finset.mem_insert_of_mem hk)
    obtain ⟨μ_a, _, hLaw_a⟩ := hLaw a (Finset.mem_insert_self a s)
    let S' : Finset κ := insert a s
    have hMeas_sub : ∀ x : S', AEMeasurable (T x) P := fun x ↦
      (hLaw x.1 x.2).choose_spec.2.aemeasurable
    let sSub : Finset S' := s.attach.map
      ⟨fun x ↦ ⟨x.1, Finset.mem_insert_of_mem x.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
    have ha_notMem : (⟨a, Finset.mem_insert_self a s⟩ : S') ∉ sSub := by
      simp only [sSub, Finset.mem_map, Finset.mem_attach, true_and, not_exists]
      rintro ⟨x, hx⟩ hxa; exact ha ((Subtype.mk.inj hxa.symm) ▸ hx)
    have hIndep_sa : IndepFun (∑ x ∈ sSub, T x.1) (T a) P :=
      (hIndep.precomp (g := ((↑) : S' → κ)) Subtype.val_injective).indepFun_finsetSum_of_notMem₀
        hMeas_sub ha_notMem
    have hSum_eq : (∑ x ∈ sSub, T x.1) = ∑ k ∈ s, T k := by
      simp only [sSub, Finset.sum_map]; exact Finset.sum_attach s T
    rw [hSum_eq] at hIndep_sa
    obtain ⟨μ_tot, hProb_tot, hLaw_tot⟩ :=
      IndepFun.exists_hasLaw_add_compoundPoissonMeasure hIndep_sa hLaw_s hLaw_a
    have hfun : ∑ k ∈ insert a s, T k = (∑ k ∈ s, T k) + T a := by
      rw [Finset.sum_insert ha, add_comm]
    have hrate : (((insert a s).card : ℕ) : ℝ≥0) * r = ((s.card : ℕ) : ℝ≥0) * r + r := by
      rw [Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one, add_one_mul]
    exact ⟨μ_tot, hProb_tot, hfun ▸ hrate ▸ hLaw_tot⟩

variable {Ω : Type*} [MeasurableSpace Ω] {q₁ q₂ : ℕ} {P : Measure Ω}
  {β : Fin (q₁ + 1) × Fin (q₂ + 1) → unitInterval} {μ_ε : ℝ≥0}
  {ζ : Measure (Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ)}
  {ε : ℤ × ℤ → Ω → ℕ} {Z : ℤ × ℤ → ℕ → Ω → Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ}

/-- Compound Poisson marginal invariance: if innovations follow $\mathrm{CP}(r, \nu)$, then
`inmaField ε Z p` follows a compound Poisson law with rate $(q_1 + 1)(q_2 + 1) r$. -/
theorem IsINMARandomField.exists_hasLaw_inmaField_compoundPoissonMeasure
    {r : ℝ≥0} {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (h : IsINMARandomField P β (TauCeti.Probability.compoundPoissonMeasure r ν) ζ ε Z)
    (p : ℤ × ℤ) :
    ∃ μ_jump : Measure ℕ, IsProbabilityMeasure μ_jump ∧
      HasLaw (inmaField ε Z p)
        (TauCeti.Probability.compoundPoissonMeasure
          (((q₁ + 1) * (q₂ + 1) : ℕ) * r) μ_jump) P := by
  have := h.isProbabilityMeasure
  let T : Fin (q₁ + 1) × Fin (q₂ + 1) → Ω → ℕ := fun ij ω ↦
    thinSum (ε (p.1 - (ij.1 : ℤ), p.2 - (ij.2 : ℤ)))
      (fun m ω' ↦ Z (p.1 - (ij.1 : ℤ), p.2 - (ij.2 : ℤ)) m ω' ij) ω
  obtain ⟨μ_jump, hProb, hLaw⟩ :=
    iIndepFun_exists_hasLaw_finset_sum_compoundPoissonMeasure (h.iIndepFun_thinCoord p)
      Finset.univ fun ij _ ↦ ⟨ν.bind fun n ↦ Bin(n, β ij),
        isProbabilityMeasure_bind Measurable.of_discrete.aemeasurable
          (Filter.Eventually.of_forall fun _ ↦ inferInstance),
        (h.isBinomialThinning_coord _ ij).hasLaw_thinSum_compoundPoissonMeasure
          (h.hasLaw_innov _)⟩
  have hcard : (Finset.univ : Finset (Fin (q₁ + 1) × Fin (q₂ + 1))).card =
      (q₁ + 1) * (q₂ + 1) := by simp
  have hfun : ∑ ij ∈ (Finset.univ : Finset (Fin (q₁ + 1) × Fin (q₂ + 1))), T ij =
      inmaField ε Z p := by ext ω; rw [Finset.sum_apply, inmaField_eq_sum_prod]
  rw [hcard, hfun] at hLaw
  exact ⟨μ_jump, hProb, hLaw⟩

/-- Under `poissonMeasure μ_ε` innovations, `pgf (ε p) P u = exp (μ_ε * (u - 1))` for all `u`. -/
theorem IsINMARandomField.pgf_innov_of_poissonMeasure
    (h : IsINMARandomField P β (poissonMeasure μ_ε) ζ ε Z) (p : ℤ × ℤ) (u : ℝ) :
    TauCeti.Probability.pgf (ε p) P u = Real.exp ((μ_ε : ℝ) * (u - 1)) := by
  rw [TauCeti.Probability.HasLaw.pgf_eq (h.hasLaw_innov p), TauCeti.Probability.pgf_poissonMeasure]

/-- Each observation `inmaField ε Z p` of a Poisson $\mathrm{INMA}(q_1, q_2)$ field has marginal law
`poissonMeasure (μ_ε * inmaBetaSumNNReal β)`. -/
theorem IsINMARandomField.hasLaw_inmaField_poissonMeasure
    (h : IsINMARandomField P β (poissonMeasure μ_ε) ζ ε Z) (p : ℤ × ℤ) :
    HasLaw (inmaField ε Z p) (poissonMeasure (μ_ε * inmaBetaSumNNReal β)) P := by
  have := h.isProbabilityMeasure
  have hm := h.aemeasurable_inmaField p
  have := P.isFiniteMeasure_map (inmaField ε Z p)
  refine ⟨hm, TauCeti.Probability.measure_eq_of_pgf_eqOn fun u hu ↦ ?_⟩
  rw [TauCeti.Probability.pgf_map hm, h.pgf_inmaField p (abs_le.mpr ⟨hu.1.le, hu.2.le⟩),
    TauCeti.Probability.pgf_poissonMeasure, NNReal.coe_mul, coe_inmaBetaSumNNReal, inmaBetaSum_def]
  simp_rw [TauCeti.Probability.pgf_poissonMeasure, add_sub_cancel_left, ← Real.exp_sum]
  congr 1; simp only [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- All-`u` marginal probability-generating function of a Poisson $\mathrm{INMA}(q_1, q_2)$ field:
$\mathrm{pgf}_X(u) = \exp(\mu_\varepsilon \beta_\bullet (u - 1))$. -/
theorem IsINMARandomField.pgf_inmaField_of_poissonMeasure
    (h : IsINMARandomField P β (poissonMeasure μ_ε) ζ ε Z) (p : ℤ × ℤ) (u : ℝ) :
    TauCeti.Probability.pgf (inmaField ε Z p) P u =
      Real.exp ((μ_ε : ℝ) * inmaBetaSum β * (u - 1)) := by
  rw [TauCeti.Probability.HasLaw.pgf_eq (h.hasLaw_inmaField_poissonMeasure p),
    TauCeti.Probability.pgf_poissonMeasure, NNReal.coe_mul, coe_inmaBetaSumNNReal]

/-- Marginal expectation $\mathbb{E}[X_p] = \mu_\varepsilon \beta_\bullet$ of a Poisson
$\mathrm{INMA}(q_1, q_2)$ field. -/
theorem IsINMARandomField.integral_inmaField_of_poissonMeasure
    (h : IsINMARandomField P β (poissonMeasure μ_ε) ζ ε Z) (p : ℤ × ℤ) :
    ∫ ω, (inmaField ε Z p ω : ℝ) ∂P = (μ_ε : ℝ) * inmaBetaSum β := by
  have hcast : HasLaw (fun ω ↦ (inmaField ε Z p ω : ℝ)) Po(ℝ, μ_ε * inmaBetaSumNNReal β) P :=
    (⟨Measurable.of_discrete.aemeasurable, rfl⟩ :
      HasLaw (Nat.cast : ℕ → ℝ) Po(ℝ, _) (poissonMeasure _)).fun_comp
      (h.hasLaw_inmaField_poissonMeasure p)
  rw [TauCeti.Probability.integral_of_hasLaw_map_cast_poissonMeasure hcast,
    NNReal.coe_mul, coe_inmaBetaSumNNReal]

/-- Marginal variance $\mathrm{Var}(X_p) = \mu_\varepsilon \beta_\bullet$ of a Poisson
$\mathrm{INMA}(q_1, q_2)$ field. -/
theorem IsINMARandomField.variance_inmaField_of_poissonMeasure
    (h : IsINMARandomField P β (poissonMeasure μ_ε) ζ ε Z) (p : ℤ × ℤ) :
    Var[fun ω ↦ (inmaField ε Z p ω : ℝ); P] = (μ_ε : ℝ) * inmaBetaSum β := by
  have hcast : HasLaw (fun ω ↦ (inmaField ε Z p ω : ℝ)) Po(ℝ, μ_ε * inmaBetaSumNNReal β) P :=
    (⟨Measurable.of_discrete.aemeasurable, rfl⟩ :
      HasLaw (Nat.cast : ℕ → ℝ) Po(ℝ, _) (poissonMeasure _)).fun_comp
      (h.hasLaw_inmaField_poissonMeasure p)
  rw [TauCeti.Probability.variance_of_hasLaw_map_cast_poissonMeasure hcast,
    NNReal.coe_mul, coe_inmaBetaSumNNReal]

end MarginalSpecialCases

/-! ### Spatial autocorrelation and Poisson INMA dependence -/

section AutocorrDefs

variable {Ω : Type*} [MeasurableSpace Ω] {q₁ q₂ : ℕ}

/-- Spatial autocorrelation $\rho_p(k, l) = \mathrm{Cov}(X_p, X_{(p_1 - k, p_2 - l)}) /
\mathrm{Var}(X_p)$ of an $\mathrm{INMA}(q_1, q_2)$ field at site `p` and lag `(k, l) ∈ ℤ × ℤ`.
When $\mathrm{Var}(X_p) = 0$, division totalization evaluates to `0`; quantitative autocorrelation
identities assume positive marginal variance. -/
def inmaAutocorr (ε : ℤ × ℤ → Ω → ℕ) (Z : ℤ × ℤ → ℕ → Ω → Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ)
    (P : Measure Ω) (p : ℤ × ℤ) (k l : ℤ) : ℝ :=
  cov[fun ω ↦ (inmaField ε Z p ω : ℝ), fun ω ↦ (inmaField ε Z (p.1 - k, p.2 - l) ω : ℝ); P] /
    Var[fun ω ↦ (inmaField ε Z p ω : ℝ); P]

/-- Defining covariance-to-variance ratio formula for `inmaAutocorr`. -/
theorem inmaAutocorr_def (ε : ℤ × ℤ → Ω → ℕ)
    (Z : ℤ × ℤ → ℕ → Ω → Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ)
    (P : Measure Ω) (p : ℤ × ℤ) (k l : ℤ) :
    inmaAutocorr ε Z P p k l =
      cov[fun ω ↦ (inmaField ε Z p ω : ℝ), fun ω ↦ (inmaField ε Z (p.1 - k, p.2 - l) ω : ℝ); P] /
        Var[fun ω ↦ (inmaField ε Z p ω : ℝ); P] := (rfl)

/-- Common-shock Poisson rate $r_0(k, l) = \mu_\varepsilon \sum_{i=k}^{q_1} \sum_{j=l}^{q_2}
\mathbb{P}(Z_{p;1}^{(i,j)} = 1 \wedge Z_{p;1}^{(i-k,j-l)} = 1)$ for a lag pair. -/
def poissonInmaCovRate (Z : ℤ × ℤ → ℕ → Ω → Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ)
    (P : Measure Ω) (μ_ε : ℝ≥0) (p : ℤ × ℤ) (k l : ℤ) : ℝ≥0 :=
  μ_ε * ∑ i ∈ Finset.Icc k (q₁ : ℤ), ∑ j ∈ Finset.Icc l (q₂ : ℤ),
    ⟨P.real {ω | inmaTrialAt Z p 1 i j ω = 1 ∧
      inmaTrialAt Z p 1 (i - k) (j - l) ω = 1}, measureReal_nonneg⟩

/-- Unfolded definition of `poissonInmaCovRate`. -/
theorem poissonInmaCovRate_def (Z : ℤ × ℤ → ℕ → Ω → Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ)
    (P : Measure Ω) (μ_ε : ℝ≥0) (p : ℤ × ℤ) (k l : ℤ) :
    poissonInmaCovRate Z P μ_ε p k l =
      μ_ε * ∑ i ∈ Finset.Icc k (q₁ : ℤ), ∑ j ∈ Finset.Icc l (q₂ : ℤ),
        ⟨P.real {ω | inmaTrialAt Z p 1 i j ω = 1 ∧
          inmaTrialAt Z p 1 (i - k) (j - l) ω = 1}, measureReal_nonneg⟩ := (rfl)

@[simp]
theorem coe_poissonInmaCovRate (Z : ℤ × ℤ → ℕ → Ω → Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ)
    (P : Measure Ω) (μ_ε : ℝ≥0) (p : ℤ × ℤ) (k l : ℤ) :
    ((poissonInmaCovRate Z P μ_ε p k l : ℝ≥0) : ℝ) =
      (μ_ε : ℝ) * ∑ i ∈ Finset.Icc k (q₁ : ℤ), ∑ j ∈ Finset.Icc l (q₂ : ℤ),
        P.real {ω | inmaTrialAt Z p 1 i j ω = 1 ∧ inmaTrialAt Z p 1 (i - k) (j - l) ω = 1} := by
  rw [poissonInmaCovRate_def, NNReal.coe_mul, NNReal.coe_sum]
  exact congrArg ((μ_ε : ℝ) * ·) (Finset.sum_congr rfl fun _ _ ↦ NNReal.coe_sum _ _)

/-- Excess Poisson rate $r_{\mathrm{ex}}(k, l) = \mu_\varepsilon \beta_\bullet - r_0(k, l)$ for a
bivariate lag pair of a Poisson $\mathrm{INMA}(q_1, q_2)$ field (`r_0 ≤ μ_ε * β_•`). -/
def poissonInmaExcessRate (β : Fin (q₁ + 1) × Fin (q₂ + 1) → unitInterval)
    (Z : ℤ × ℤ → ℕ → Ω → Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ)
    (P : Measure Ω) (μ_ε : ℝ≥0) (p : ℤ × ℤ) (k l : ℤ) : ℝ≥0 :=
  μ_ε * inmaBetaSumNNReal β - poissonInmaCovRate Z P μ_ε p k l

/-- Unfolded definition of `poissonInmaExcessRate`. -/
theorem poissonInmaExcessRate_def (β : Fin (q₁ + 1) × Fin (q₂ + 1) → unitInterval)
    (Z : ℤ × ℤ → ℕ → Ω → Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ)
    (P : Measure Ω) (μ_ε : ℝ≥0) (p : ℤ × ℤ) (k l : ℤ) :
    poissonInmaExcessRate β Z P μ_ε p k l =
      μ_ε * inmaBetaSumNNReal β - poissonInmaCovRate Z P μ_ε p k l := (rfl)

end AutocorrDefs

section PoissonDependence

private lemma memLp_two_natCast_poissonMeasure (r : ℝ≥0) :
    MemLp (fun n : ℕ ↦ (n : ℝ)) 2 (poissonMeasure r) :=
  (⟨Measurable.of_discrete.aemeasurable, rfl⟩ :
    HasLaw (Nat.cast : ℕ → ℝ) Po(ℝ, r) (poissonMeasure r)).memLp
    (TauCeti.Probability.memLp_id_map_cast_poissonMeasure r 2)

private lemma sum_Icc_zero_natCast_eq_fin {M : Type*} [AddCommMonoid M] (q : ℕ) (f : ℤ → M) :
    ∑ i ∈ Finset.Icc (0 : ℤ) (q : ℤ), f i = ∑ i : Fin (q + 1), f (i : ℤ) :=
  (Finset.sum_bij (fun (i : Fin (q + 1)) _ ↦ (i : ℤ))
    (fun _ _ ↦ by simp only [Finset.mem_Icc]; omega) (fun _ _ _ _ h ↦ by ext; omega)
    (fun i hi ↦ by
      rw [Finset.mem_Icc] at hi; exact ⟨⟨i.toNat, by omega⟩, Finset.mem_univ _, by simp; omega⟩)
    fun _ _ ↦ rfl).symm

private lemma sum_box_inmaBetaAt {q₁ q₂ : ℕ}
    (β : Fin (q₁ + 1) × Fin (q₂ + 1) → unitInterval) {B : Finset (ℤ × ℤ)}
    (hB : Finset.Icc (0 : ℤ) (q₁ : ℤ) ×ˢ Finset.Icc (0 : ℤ) (q₂ : ℤ) ⊆ B) :
    ∑ ij ∈ B, (inmaBetaAt β ij.1 ij.2 : ℝ) = inmaBetaSum β := by
  rw [← Finset.sum_subset hB]
  · rw [Finset.sum_product, sum_Icc_zero_natCast_eq_fin, inmaBetaSum_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_Icc_zero_natCast_eq_fin]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [inmaBetaAt_coe]
  · intro ⟨i, j⟩ _ hnot
    simp only [Finset.mem_product, Finset.mem_Icc] at hnot
    rw [inmaBetaAt_of_not_mem β (by omega), Set.Icc.coe_zero]

private lemma sum_Icc_inmaBetaAt_le {q₁ q₂ : ℕ}
    (β : Fin (q₁ + 1) × Fin (q₂ + 1) → unitInterval) (k l : ℤ) :
    ∑ i ∈ Finset.Icc k (q₁ : ℤ), ∑ j ∈ Finset.Icc l (q₂ : ℤ), (inmaBetaAt β i j : ℝ) ≤
      inmaBetaSum β := by
  let B : Finset (ℤ × ℤ) := Finset.Icc (min 0 k) (q₁ : ℤ) ×ˢ Finset.Icc (min 0 l) (q₂ : ℤ)
  have hle : ∑ ij ∈ Finset.Icc k (q₁ : ℤ) ×ˢ Finset.Icc l (q₂ : ℤ),
        (inmaBetaAt β ij.1 ij.2 : ℝ) ≤ ∑ ij ∈ B, (inmaBetaAt β ij.1 ij.2 : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun ⟨i, j⟩ hij ↦ by simp only [B, Finset.mem_product, Finset.mem_Icc] at hij ⊢; omega)
      fun ij _ _ ↦ (inmaBetaAt β ij.1 ij.2).2.1
  have heq := sum_box_inmaBetaAt β (B := B) fun ⟨i, j⟩ hij ↦ by
    simp only [B, Finset.mem_product, Finset.mem_Icc] at hij ⊢; omega
  simpa only [Finset.sum_product, heq] using hle

private def poissonLagBox (q₁ q₂ : ℕ) (k l : ℤ) : Finset (ℤ × ℤ) :=
  Finset.Icc (min 0 k) (max (q₁ : ℤ) ((q₁ : ℤ) + k)) ×ˢ
    Finset.Icc (min 0 l) (max (q₂ : ℤ) ((q₂ : ℤ) + l))

private lemma ite_five_add_eq (P₁ P₂ P₃ P₄ P₅ : Prop)
    [Decidable P₁] [Decidable P₂] [Decidable P₃] [Decidable P₄] [Decidable P₅] (x : ℝ)
    (h : (P₁ ∧ ¬ P₂ ∧ ¬ P₃ ∧ ¬ P₄ ∧ ¬ P₅) ∨ (¬ P₁ ∧ P₂ ∧ ¬ P₃ ∧ ¬ P₄ ∧ ¬ P₅) ∨
         (¬ P₁ ∧ ¬ P₂ ∧ P₃ ∧ ¬ P₄ ∧ ¬ P₅) ∨ (¬ P₁ ∧ ¬ P₂ ∧ ¬ P₃ ∧ P₄ ∧ ¬ P₅) ∨
         (¬ P₁ ∧ ¬ P₂ ∧ ¬ P₃ ∧ ¬ P₄ ∧ P₅)) :
    (if P₁ then x else 0) + (if P₂ then x else 0) + (if P₃ then x else 0) +
      (if P₄ then x else 0) + (if P₅ then x else 0) = x := by
  rcases h with ⟨h₁, h₂, h₃, h₄, h₅⟩ | ⟨h₁, h₂, h₃, h₄, h₅⟩ |
    ⟨h₁, h₂, h₃, h₄, h₅⟩ | ⟨h₁, h₂, h₃, h₄, h₅⟩ | ⟨h₁, h₂, h₃, h₄, h₅⟩ <;>
    simp only [h₁, h₂, h₃, h₄, h₅, ↓reduceIte, zero_add, add_zero]

private lemma sum_five_regions_eq (q₁ q₂ : ℕ) (k l : ℤ) (g : ℤ × ℤ → ℝ)
    (hg_out : ∀ i j : ℤ, ¬ (0 ≤ i ∧ i ≤ (q₁ : ℤ) ∧ 0 ≤ j ∧ j ≤ (q₂ : ℤ)) →
      ¬ (k ≤ i ∧ i ≤ (q₁ : ℤ) + k ∧ l ≤ j ∧ j ≤ (q₂ : ℤ) + l) → g (i, j) = 0) :
    (∑ i ∈ Finset.Icc (0 : ℤ) (k - 1), ∑ j ∈ Finset.Icc (0 : ℤ) (q₂ : ℤ), g (i, j)) +
    (∑ i ∈ Finset.Icc k (q₁ : ℤ), ∑ j ∈ Finset.Icc (0 : ℤ) (l - 1), g (i, j)) +
    (∑ i ∈ Finset.Icc ((q₁ : ℤ) + 1) ((q₁ : ℤ) + k),
       ∑ j ∈ Finset.Icc l ((q₂ : ℤ) + l), g (i, j)) +
    (∑ i ∈ Finset.Icc k (q₁ : ℤ),
       ∑ j ∈ Finset.Icc ((q₂ : ℤ) + 1) ((q₂ : ℤ) + l), g (i, j)) +
    (∑ i ∈ Finset.Icc k (q₁ : ℤ), ∑ j ∈ Finset.Icc l (q₂ : ℤ), g (i, j)) =
      ∑ ij ∈ poissonLagBox q₁ q₂ k l, g ij := by
  let B := poissonLagBox q₁ q₂ k l
  let A₁ := Finset.Icc (0 : ℤ) (k - 1) ×ˢ Finset.Icc (0 : ℤ) (q₂ : ℤ)
  let A₂ := Finset.Icc k (q₁ : ℤ) ×ˢ Finset.Icc (0 : ℤ) (l - 1)
  let A₃ := Finset.Icc ((q₁ : ℤ) + 1) ((q₁ : ℤ) + k) ×ˢ Finset.Icc l ((q₂ : ℤ) + l)
  let A₄ := Finset.Icc k (q₁ : ℤ) ×ˢ Finset.Icc ((q₂ : ℤ) + 1) ((q₂ : ℤ) + l)
  let A₅ := Finset.Icc k (q₁ : ℤ) ×ˢ Finset.Icc l (q₂ : ℤ)
  have hexp {A : Finset (ℤ × ℤ)} (hAB : A ⊆ B) :
      ∑ ij ∈ A, g ij = ∑ ij ∈ B, if ij ∈ A then g ij else 0 := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hAB]
  simp_rw [← Finset.sum_product']
  change (∑ ij ∈ A₁, g ij) + (∑ ij ∈ A₂, g ij) + (∑ ij ∈ A₃, g ij) +
    (∑ ij ∈ A₄, g ij) + (∑ ij ∈ A₅, g ij) = ∑ ij ∈ B, g ij
  rw [hexp fun ⟨i, j⟩ h ↦ by
        simp only [A₁, B, poissonLagBox, Finset.mem_product, Finset.mem_Icc] at h ⊢; omega,
      hexp fun ⟨i, j⟩ h ↦ by
        simp only [A₂, B, poissonLagBox, Finset.mem_product, Finset.mem_Icc] at h ⊢; omega,
      hexp fun ⟨i, j⟩ h ↦ by
        simp only [A₃, B, poissonLagBox, Finset.mem_product, Finset.mem_Icc] at h ⊢; omega,
      hexp fun ⟨i, j⟩ h ↦ by
        simp only [A₄, B, poissonLagBox, Finset.mem_product, Finset.mem_Icc] at h ⊢; omega,
      hexp fun ⟨i, j⟩ h ↦ by
        simp only [A₅, B, poissonLagBox, Finset.mem_product, Finset.mem_Icc] at h ⊢; omega]
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ⟨i, j⟩ _ ↦ ?_
  by_cases hR : (0 ≤ i ∧ i ≤ (q₁ : ℤ) ∧ 0 ≤ j ∧ j ≤ (q₂ : ℤ)) ∨
      (k ≤ i ∧ i ≤ (q₁ : ℤ) + k ∧ l ≤ j ∧ j ≤ (q₂ : ℤ) + l)
  · exact ite_five_add_eq _ _ _ _ _ _
      (by simp only [A₁, A₂, A₃, A₄, A₅, Finset.mem_product, Finset.mem_Icc]; omega)
  · rw [hg_out i j (fun h ↦ hR (Or.inl h)) (fun h ↦ hR (Or.inr h))]; simp only [ite_self, add_zero]

variable {Ω : Type*} [MeasurableSpace Ω] {q₁ q₂ : ℕ} {P : Measure Ω}
  {β : Fin (q₁ + 1) × Fin (q₂ + 1) → unitInterval} {ρ : Measure ℕ} {μ_ε : ℝ≥0}
  {ζ : Measure (Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ)}
  {ε : ℤ × ℤ → Ω → ℕ} {Z : ℤ × ℤ → ℕ → Ω → Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ}

/-- Spatial stationarity of `inmaAutocorr` across lattice sites `p, q ∈ ℤ × ℤ`. -/
theorem IsINMARandomField.inmaAutocorr_congr (h : IsINMARandomField P β ρ ζ ε Z)
    (p q : ℤ × ℤ) (k l : ℤ) :
    inmaAutocorr ε Z P p k l = inmaAutocorr ε Z P q k l := by
  have hid_pair := h.identDistrib_lag_inmaField p q (k, l)
  let ν := P.map fun ω ↦ (inmaField ε Z q ω, inmaField ε Z (q.1 - k, q.2 - l) ω)
  have hLp : HasLaw (fun ω ↦ (inmaField ε Z p ω, inmaField ε Z (p.1 - k, p.2 - l) ω)) ν P :=
    ⟨hid_pair.aemeasurable_fst, hid_pair.map_eq⟩
  have hLq : HasLaw (fun ω ↦ (inmaField ε Z q ω, inmaField ε Z (q.1 - k, q.2 - l) ω)) ν P :=
    ⟨hid_pair.aemeasurable_snd, rfl⟩
  have hcov : cov[fun ω ↦ (inmaField ε Z p ω : ℝ),
        fun ω ↦ (inmaField ε Z (p.1 - k, p.2 - l) ω : ℝ); P] =
      cov[fun ω ↦ (inmaField ε Z q ω : ℝ),
        fun ω ↦ (inmaField ε Z (q.1 - k, q.2 - l) ω : ℝ); P] :=
    (hLp.covariance_fun_comp (f := fun ab : ℕ × ℕ ↦ (ab.1 : ℝ)) (g := fun ab : ℕ × ℕ ↦ (ab.2 : ℝ))
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable).trans
      (hLq.covariance_fun_comp Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aemeasurable).symm
  have hvar : Var[fun ω ↦ (inmaField ε Z p ω : ℝ); P] = Var[fun ω ↦ (inmaField ε Z q ω : ℝ); P] :=
    ((h.identDistrib_inmaField p q).comp
      (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ)))).variance_eq
  rw [inmaAutocorr_def, inmaAutocorr_def, hcov, hvar]

/-- Spatial stationarity of `poissonInmaCovRate` across lattice sites `p, q ∈ ℤ × ℤ`. -/
theorem IsINMARandomField.poissonInmaCovRate_congr (h : IsINMARandomField P β ρ ζ ε Z)
    (μ_ε : ℝ≥0) (p q : ℤ × ℤ) (k l : ℤ) :
    poissonInmaCovRate Z P μ_ε p k l = poissonInmaCovRate Z P μ_ε q k l := by
  apply NNReal.eq; rw [coe_poissonInmaCovRate, coe_poissonInmaCovRate]
  refine congrArg ((μ_ε : ℝ) * ·) (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
  exact h.measureReal_inmaTrialAt_eq_one_and_congr p q i j (i - k) (j - l)

/-- Spatial stationarity of `poissonInmaExcessRate` across lattice sites `p, q ∈ ℤ × ℤ`. -/
theorem IsINMARandomField.poissonInmaExcessRate_congr (h : IsINMARandomField P β ρ ζ ε Z)
    (μ_ε : ℝ≥0) (p q : ℤ × ℤ) (k l : ℤ) :
    poissonInmaExcessRate β Z P μ_ε p k l = poissonInmaExcessRate β Z P μ_ε q k l := by
  rw [poissonInmaExcessRate_def, poissonInmaExcessRate_def, h.poissonInmaCovRate_congr μ_ε p q k l]

private lemma sum_measureReal_both_one_le_inmaBetaSum (h : IsINMARandomField P β ρ ζ ε Z)
    (p : ℤ × ℤ) (k l : ℤ) :
    ∑ i ∈ Finset.Icc k (q₁ : ℤ), ∑ j ∈ Finset.Icc l (q₂ : ℤ),
      P.real {ω | inmaTrialAt Z p 1 i j ω = 1 ∧
        inmaTrialAt Z p 1 (i - k) (j - l) ω = 1} ≤ inmaBetaSum β := by
  have := h.isProbabilityMeasure
  refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_).trans
    (sum_Icc_inmaBetaAt_le β k l)
  rw [← h.measureReal_inmaTrialAt_eq_one p i j]; exact measureReal_mono fun _ hω ↦ hω.1

private lemma sum_measureReal_both_one_site_congr (h : IsINMARandomField P β ρ ζ ε Z)
    (s t k l : ℤ) :
    (∑ i ∈ Finset.Icc k (q₁ : ℤ), ∑ j ∈ Finset.Icc l (q₂ : ℤ),
      P.real {ω | inmaTrialAt Z (s - i, t - j) 1 i j ω = 1 ∧
        inmaTrialAt Z (s - i, t - j) 1 (i - k) (j - l) ω = 1}) =
    ∑ i ∈ Finset.Icc k (q₁ : ℤ), ∑ j ∈ Finset.Icc l (q₂ : ℤ),
      P.real {ω | inmaTrialAt Z (s, t) 1 i j ω = 1 ∧
        inmaTrialAt Z (s, t) 1 (i - k) (j - l) ω = 1} :=
  Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    h.measureReal_inmaTrialAt_eq_one_and_congr (s - i, t - j) (s, t) i j (i - k) (j - l)

/-- Under `IsINMARandomField`, `poissonInmaCovRate` never exceeds `μ_ε * inmaBetaSumNNReal β`. -/
theorem IsINMARandomField.poissonInmaCovRate_le (h : IsINMARandomField P β ρ ζ ε Z)
    (μ_ε : ℝ≥0) (p : ℤ × ℤ) (k l : ℤ) :
    poissonInmaCovRate Z P μ_ε p k l ≤ μ_ε * inmaBetaSumNNReal β := by
  rw [← NNReal.coe_le_coe, coe_poissonInmaCovRate, NNReal.coe_mul, coe_inmaBetaSumNNReal]
  exact mul_le_mul_of_nonneg_left (sum_measureReal_both_one_le_inmaBetaSum h p k l) μ_ε.2

/-- Rate decomposition `poissonInmaExcessRate + poissonInmaCovRate = μ_ε * inmaBetaSumNNReal β`. -/
theorem IsINMARandomField.poissonInmaExcessRate_add_covRate (h : IsINMARandomField P β ρ ζ ε Z)
    (μ_ε : ℝ≥0) (p : ℤ × ℤ) (k l : ℤ) :
    poissonInmaExcessRate β Z P μ_ε p k l + poissonInmaCovRate Z P μ_ε p k l =
      μ_ε * inmaBetaSumNNReal β := by
  rw [poissonInmaExcessRate_def]; exact tsub_add_cancel_of_le (h.poissonInmaCovRate_le μ_ε p k l)

private lemma coe_excess_add_cov (h : IsINMARandomField P β ρ ζ ε Z)
    (μ_ε : ℝ≥0) (p : ℤ × ℤ) (k l : ℤ) :
    (poissonInmaExcessRate β Z P μ_ε p k l : ℝ) + (poissonInmaCovRate Z P μ_ε p k l : ℝ) =
      (μ_ε : ℝ) * inmaBetaSum β := by
  simpa only [NNReal.coe_add, NNReal.coe_mul, coe_inmaBetaSumNNReal] using
    congrArg NNReal.toReal (h.poissonInmaExcessRate_add_covRate μ_ε p k l)

/-- Spatial autocovariance of a Poisson $\mathrm{INMA}(q_1, q_2)$ field at arbitrary `μ_ε : ℝ≥0`. -/
theorem IsINMARandomField.covariance_inmaField_of_poissonMeasure
    (h : IsINMARandomField P β (poissonMeasure μ_ε) ζ ε Z) (s t k l : ℤ) :
    cov[fun ω ↦ (inmaField ε Z (s, t) ω : ℝ), fun ω ↦ (inmaField ε Z (s - k, t - l) ω : ℝ); P] =
      (μ_ε : ℝ) * ∑ i ∈ Finset.Icc k (q₁ : ℤ), ∑ j ∈ Finset.Icc l (q₂ : ℤ),
        P.real {ω | inmaTrialAt Z (s - i, t - j) 1 i j ω = 1 ∧
          inmaTrialAt Z (s - i, t - j) 1 (i - k) (j - l) ω = 1} := by
  rw [h.covariance_inmaField (memLp_two_natCast_poissonMeasure μ_ε) s t k l,
    TauCeti.Probability.variance_natCast_poissonMeasure,
    TauCeti.Probability.integral_natCast_poissonMeasure, sub_self, zero_mul, zero_add]

/-- Closed-form spatial autocorrelation of a Poisson $\mathrm{INMA}(q_1, q_2)$ field (`0 < μ_ε`,
`0 < inmaBetaSum β`). -/
theorem IsINMARandomField.inmaAutocorr_of_poissonMeasure
    (h : IsINMARandomField P β (poissonMeasure μ_ε) ζ ε Z)
    (hμ : 0 < μ_ε) (hβ : 0 < inmaBetaSum β) (s t k l : ℤ) :
    inmaAutocorr ε Z P (s, t) k l =
      (1 / inmaBetaSum β) * ∑ i ∈ Finset.Icc k (q₁ : ℤ), ∑ j ∈ Finset.Icc l (q₂ : ℤ),
        P.real {ω | inmaTrialAt Z (s - i, t - j) 1 i j ω = 1 ∧
          inmaTrialAt Z (s - i, t - j) 1 (i - k) (j - l) ω = 1} := by
  have hμ' : (μ_ε : ℝ) ≠ 0 := by exact_mod_cast hμ.ne'
  have hβ' : inmaBetaSum β ≠ 0 := hβ.ne'
  rw [inmaAutocorr_def, h.covariance_inmaField_of_poissonMeasure s t k l,
    h.variance_inmaField_of_poissonMeasure (s, t)]
  field_simp [hμ', hβ']

/-- Nonnegativity `0 ≤ inmaAutocorr ε Z P (s, t) k l` for a non-degenerate Poisson INMA field. -/
theorem IsINMARandomField.inmaAutocorr_nonneg_of_poissonMeasure
    (h : IsINMARandomField P β (poissonMeasure μ_ε) ζ ε Z)
    (hμ : 0 < μ_ε) (hβ : 0 < inmaBetaSum β) (s t k l : ℤ) :
    0 ≤ inmaAutocorr ε Z P (s, t) k l := by
  rw [h.inmaAutocorr_of_poissonMeasure hμ hβ s t k l]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)

/-- Upper bound `inmaAutocorr ε Z P (s, t) k l ≤ 1` for a non-degenerate Poisson INMA field. -/
theorem IsINMARandomField.inmaAutocorr_le_one_of_poissonMeasure
    (h : IsINMARandomField P β (poissonMeasure μ_ε) ζ ε Z)
    (hμ : 0 < μ_ε) (hβ : 0 < inmaBetaSum β) (s t k l : ℤ) :
    inmaAutocorr ε Z P (s, t) k l ≤ 1 := by
  rw [h.inmaAutocorr_of_poissonMeasure hμ hβ s t k l, sum_measureReal_both_one_site_congr h s t k l]
  exact (mul_le_mul_of_nonneg_left (sum_measureReal_both_one_le_inmaBetaSum h (s, t) k l)
    (by positivity)).trans_eq (one_div_mul_cancel hβ.ne')

/-- Unit zero-lag autocorrelation `inmaAutocorr ε Z P (s, t) 0 0 = 1` for a non-degenerate Poisson
INMA field. -/
theorem IsINMARandomField.inmaAutocorr_zero_zero_of_poissonMeasure
    (h : IsINMARandomField P β (poissonMeasure μ_ε) ζ ε Z)
    (hμ : 0 < μ_ε) (hβ : 0 < inmaBetaSum β) (s t : ℤ) :
    inmaAutocorr ε Z P (s, t) 0 0 = 1 := by
  have hμ' : 0 < (μ_ε : ℝ) := by exact_mod_cast hμ
  have hcov : cov[fun ω ↦ (inmaField ε Z (s, t) ω : ℝ), fun ω ↦ (inmaField ε Z (s, t) ω : ℝ); P] =
      Var[fun ω ↦ (inmaField ε Z (s, t) ω : ℝ); P] :=
    covariance_self (Measurable.of_discrete.comp_aemeasurable (h.aemeasurable_inmaField (s, t)))
  rw [inmaAutocorr_def]; simp only [sub_zero]
  rw [hcov, h.variance_inmaField_of_poissonMeasure (s, t)]; exact div_self (mul_pos hμ' hβ).ne'

/-- Under `0 < μ_ε` and `0 < inmaBetaSum β`, `poissonInmaCovRate` equals
`(μ_ε : ℝ) * inmaBetaSum β * inmaAutocorr ε Z P (s, t) k l`. -/
theorem IsINMARandomField.coe_poissonInmaCovRate_eq_mul_inmaAutocorr
    (h : IsINMARandomField P β (poissonMeasure μ_ε) ζ ε Z)
    (hμ : 0 < μ_ε) (hβ : 0 < inmaBetaSum β) (s t k l : ℤ) :
    ((poissonInmaCovRate Z P μ_ε (s, t) k l : ℝ≥0) : ℝ) =
      (μ_ε : ℝ) * inmaBetaSum β * inmaAutocorr ε Z P (s, t) k l := by
  rw [coe_poissonInmaCovRate, h.inmaAutocorr_of_poissonMeasure hμ hβ s t k l,
    sum_measureReal_both_one_site_congr h s t k l]
  have hβ' : inmaBetaSum β ≠ 0 := hβ.ne'
  field_simp [hβ']

/-- Under `0 < μ_ε` and `0 < inmaBetaSum β`, `poissonInmaExcessRate` equals
`(μ_ε : ℝ) * inmaBetaSum β * (1 - inmaAutocorr ε Z P (s, t) k l)`. -/
theorem IsINMARandomField.coe_poissonInmaExcessRate_eq_mul_sub_inmaAutocorr
    (h : IsINMARandomField P β (poissonMeasure μ_ε) ζ ε Z)
    (hμ : 0 < μ_ε) (hβ : 0 < inmaBetaSum β) (s t k l : ℤ) :
    ((poissonInmaExcessRate β Z P μ_ε (s, t) k l : ℝ≥0) : ℝ) =
      (μ_ε : ℝ) * inmaBetaSum β * (1 - inmaAutocorr ε Z P (s, t) k l) := by
  have hadd := coe_excess_add_cov h μ_ε (s, t) k l
  rw [h.coe_poissonInmaCovRate_eq_mul_inmaAutocorr hμ hβ s t k l] at hadd; linarith

/-- Unconditional bivariate probability-generating function of a Poisson $\mathrm{INMA}(q_1, q_2)$
field at arbitrary `μ_ε : ℝ≥0`, lag `(k, l) ∈ ℤ × ℤ`, and `u₁, u₂ : ℝ`. -/
theorem IsINMARandomField.bivariatePGF_inmaField_eq_exp_covRate
    (h : IsINMARandomField P β (poissonMeasure μ_ε) ζ ε Z) (s t k l : ℤ) (u₁ u₂ : ℝ) :
    ∫ ω, u₁ ^ inmaField ε Z (s, t) ω * u₂ ^ inmaField ε Z (s - k, t - l) ω ∂P =
      Real.exp (((μ_ε : ℝ) * inmaBetaSum β) * (u₁ + u₂ - 2)) *
        Real.exp ((poissonInmaCovRate Z P μ_ε (s, t) k l : ℝ) * (u₁ - 1) * (u₂ - 1)) := by
  rw [h.bivariatePGF_inmaField_of_poissonMeasure s t k l u₁ u₂]
  simp_rw [TauCeti.Probability.pgf_poissonMeasure, add_sub_cancel_left, ← Real.exp_sum,
    ← Real.exp_add]
  let g : ℤ × ℤ → ℝ := fun ij ↦
    (μ_ε : ℝ) * ((inmaBetaAt β ij.1 ij.2 : ℝ) * (u₁ - 1) +
      (inmaBetaAt β (ij.1 - k) (ij.2 - l) : ℝ) * (u₂ - 1) +
      P.real {ω | inmaTrialAt Z (s, t) 1 ij.1 ij.2 ω = 1 ∧
        inmaTrialAt Z (s, t) 1 (ij.1 - k) (ij.2 - l) ω = 1} * (u₁ - 1) * (u₂ - 1))
  have hzero_r (i j : ℤ) (hn : ¬ (0 ≤ i - k ∧ i - k ≤ (q₁ : ℤ) ∧ 0 ≤ j - l ∧ j - l ≤ (q₂ : ℤ))) :
      (μ_ε : ℝ) * ((inmaBetaAt β i j : ℝ) * (u₁ - 1)) = g (i, j) := by
    have he : {ω | inmaTrialAt Z (s, t) 1 i j ω = 1 ∧
        inmaTrialAt Z (s, t) 1 (i - k) (j - l) ω = 1} = ∅ := by
      ext ω; simp [inmaTrialAt_of_not_mem Z (s, t) 1 hn ω]
    simp [g, inmaBetaAt_of_not_mem β hn, he]
  have hzero_l (i j : ℤ) (hn : ¬ (0 ≤ i ∧ i ≤ (q₁ : ℤ) ∧ 0 ≤ j ∧ j ≤ (q₂ : ℤ))) :
      (μ_ε : ℝ) * ((inmaBetaAt β (i - k) (j - l) : ℝ) * (u₂ - 1)) = g (i, j) := by
    have he : {ω | inmaTrialAt Z (s, t) 1 i j ω = 1 ∧
        inmaTrialAt Z (s, t) 1 (i - k) (j - l) ω = 1} = ∅ := by
      ext ω; simp [inmaTrialAt_of_not_mem Z (s, t) 1 hn ω]
    simp [g, inmaBetaAt_of_not_mem β hn, he]
  have hs₁ := Finset.sum_congr (s₁ := Finset.Icc (0 : ℤ) (k - 1)) rfl fun i hi ↦
    Finset.sum_congr (s₁ := Finset.Icc (0 : ℤ) (q₂ : ℤ)) rfl fun j _ ↦
      hzero_r i j (by have := Finset.mem_Icc.mp hi; omega)
  have hs₂ := Finset.sum_congr (s₁ := Finset.Icc k (q₁ : ℤ)) rfl fun i _ ↦
    Finset.sum_congr (s₁ := Finset.Icc (0 : ℤ) (l - 1)) rfl fun j hj ↦
      hzero_r i j (by have := Finset.mem_Icc.mp hj; omega)
  have hs₃ := Finset.sum_congr (s₁ := Finset.Icc ((q₁ : ℤ) + 1) ((q₁ : ℤ) + k)) rfl fun i hi ↦
    Finset.sum_congr (s₁ := Finset.Icc l ((q₂ : ℤ) + l)) rfl fun j _ ↦
      hzero_l i j (by have := Finset.mem_Icc.mp hi; omega)
  have hs₄ := Finset.sum_congr (s₁ := Finset.Icc k (q₁ : ℤ)) rfl fun i _ ↦
    Finset.sum_congr (s₁ := Finset.Icc ((q₂ : ℤ) + 1) ((q₂ : ℤ) + l)) rfl fun j hj ↦
      hzero_l i j (by have := Finset.mem_Icc.mp hj; omega)
  have hs₅ : ∑ i ∈ Finset.Icc k (q₁ : ℤ), ∑ j ∈ Finset.Icc l (q₂ : ℤ),
      (μ_ε : ℝ) * (1 + (inmaBetaAt β i j : ℝ) * (u₁ - 1) +
        (inmaBetaAt β (i - k) (j - l) : ℝ) * (u₂ - 1) +
        P.real {ω | inmaTrialAt Z (s, t) 1 i j ω = 1 ∧
          inmaTrialAt Z (s, t) 1 (i - k) (j - l) ω = 1} * (u₁ - 1) * (u₂ - 1) - 1) =
      ∑ i ∈ Finset.Icc k (q₁ : ℤ), ∑ j ∈ Finset.Icc l (q₂ : ℤ), g (i, j) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by dsimp [g]; ring
  rw [hs₁, hs₂, hs₃, hs₄, hs₅, sum_five_regions_eq q₁ q₂ k l g fun i j h₁ h₂ ↦ by
    have h₂' : ¬ (0 ≤ i - k ∧ i - k ≤ (q₁ : ℤ) ∧ 0 ≤ j - l ∧ j - l ≤ (q₂ : ℤ)) := by omega
    have he : {ω | inmaTrialAt Z (s, t) 1 i j ω = 1 ∧
        inmaTrialAt Z (s, t) 1 (i - k) (j - l) ω = 1} = ∅ := by
      ext ω; simp [inmaTrialAt_of_not_mem Z (s, t) 1 h₁ ω]
    simp [g, inmaBetaAt_of_not_mem β h₁, inmaBetaAt_of_not_mem β h₂', he]]
  congr 1; let B := poissonLagBox q₁ q₂ k l
  have hsum₁ : ∑ ij ∈ B, (inmaBetaAt β ij.1 ij.2 : ℝ) = inmaBetaSum β :=
    sum_box_inmaBetaAt β fun ⟨i, j⟩ hij ↦ by
      simp only [B, poissonLagBox, Finset.mem_product, Finset.mem_Icc] at hij ⊢; omega
  have hsum₂ : ∑ ij ∈ B, (inmaBetaAt β (ij.1 - k) (ij.2 - l) : ℝ) = inmaBetaSum β := by
    rw [← Finset.sum_subset (s₁ := Finset.Icc k ((q₁ : ℤ) + k) ×ˢ Finset.Icc l ((q₂ : ℤ) + l))
      (fun ⟨i, j⟩ hij ↦ by
        simp only [B, poissonLagBox, Finset.mem_product, Finset.mem_Icc] at hij ⊢; omega)]
    · rw [← sum_box_inmaBetaAt β Finset.Subset.rfl]
      exact Finset.sum_bij (fun (ij : ℤ × ℤ) _ ↦ (ij.1 - k, ij.2 - l))
        (fun ⟨i, j⟩ hij ↦ by simp only [Finset.mem_product, Finset.mem_Icc] at hij ⊢; omega)
        (fun _ _ _ _ h ↦ by simp only [Prod.mk.injEq] at h; ext <;> omega)
        (fun ⟨i, j⟩ hij ↦ ⟨(i + k, j + l),
          by simp only [Finset.mem_product, Finset.mem_Icc] at hij ⊢; omega,
          by ext <;> dsimp <;> omega⟩) fun _ _ ↦ rfl
    · intro ⟨i, j⟩ _ hnot; simp only [Finset.mem_product, Finset.mem_Icc] at hnot
      rw [inmaBetaAt_of_not_mem β (by omega), Set.Icc.coe_zero]
  have hsum₃ : ∑ ij ∈ B, P.real {ω | inmaTrialAt Z (s, t) 1 ij.1 ij.2 ω = 1 ∧
        inmaTrialAt Z (s, t) 1 (ij.1 - k) (ij.2 - l) ω = 1} =
      ∑ i ∈ Finset.Icc k (q₁ : ℤ), ∑ j ∈ Finset.Icc l (q₂ : ℤ),
        P.real {ω | inmaTrialAt Z (s, t) 1 i j ω = 1 ∧
          inmaTrialAt Z (s, t) 1 (i - k) (j - l) ω = 1} := by
    rw [← Finset.sum_product', ← Finset.sum_subset
      (s₁ := Finset.Icc k (q₁ : ℤ) ×ˢ Finset.Icc l (q₂ : ℤ))
      (fun ⟨i, j⟩ hij ↦ by
        simp only [B, poissonLagBox, Finset.mem_product, Finset.mem_Icc] at hij ⊢; omega)]
    intro ⟨i, j⟩ _ hnot; simp only [Finset.mem_product, Finset.mem_Icc] at hnot
    by_cases h₁ : 0 ≤ i ∧ i ≤ (q₁ : ℤ) ∧ 0 ≤ j ∧ j ≤ (q₂ : ℤ)
    · have h₂ : ¬ (0 ≤ i - k ∧ i - k ≤ (q₁ : ℤ) ∧ 0 ≤ j - l ∧ j - l ≤ (q₂ : ℤ)) := by omega
      have he : {ω | inmaTrialAt Z (s, t) 1 i j ω = 1 ∧
          inmaTrialAt Z (s, t) 1 (i - k) (j - l) ω = 1} = ∅ := by
        ext ω; simp [inmaTrialAt_of_not_mem Z (s, t) 1 h₂ ω]
      simp [he]
    · have he : {ω | inmaTrialAt Z (s, t) 1 i j ω = 1 ∧
          inmaTrialAt Z (s, t) 1 (i - k) (j - l) ω = 1} = ∅ := by
        ext ω; simp [inmaTrialAt_of_not_mem Z (s, t) 1 h₁ ω]
      simp [he]
  have hexp : ∑ ij ∈ B, g ij =
      (μ_ε : ℝ) * ((∑ ij ∈ B, (inmaBetaAt β ij.1 ij.2 : ℝ)) * (u₁ - 1) +
        (∑ ij ∈ B, (inmaBetaAt β (ij.1 - k) (ij.2 - l) : ℝ)) * (u₂ - 1) +
        (∑ ij ∈ B, P.real {ω | inmaTrialAt Z (s, t) 1 ij.1 ij.2 ω = 1 ∧
          inmaTrialAt Z (s, t) 1 (ij.1 - k) (ij.2 - l) ω = 1}) * (u₁ - 1) * (u₂ - 1)) := by
    simp only [g, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [hexp, hsum₁, hsum₂, hsum₃, coe_poissonInmaCovRate]; ring

/-- Autocorrelation parameterization of the bivariate probability-generating function of a
non-degenerate Poisson $\mathrm{INMA}(q_1, q_2)$ field at all `u₁, u₂ : ℝ` and `s, t, k, l : ℤ`. -/
theorem IsINMARandomField.bivariatePGF_inmaField_eq_exp_inmaAutocorr
    (h : IsINMARandomField P β (poissonMeasure μ_ε) ζ ε Z)
    (hμ : 0 < μ_ε) (hβ : 0 < inmaBetaSum β) (s t k l : ℤ) (u₁ u₂ : ℝ) :
    ∫ ω, u₁ ^ inmaField ε Z (s, t) ω * u₂ ^ inmaField ε Z (s - k, t - l) ω ∂P =
      Real.exp (((μ_ε : ℝ) * inmaBetaSum β) * (u₁ + u₂ - 2)) *
        Real.exp (((μ_ε : ℝ) * inmaBetaSum β) * inmaAutocorr ε Z P (s, t) k l *
          (u₁ - 1) * (u₂ - 1)) := by
  rw [h.bivariatePGF_inmaField_eq_exp_covRate s t k l u₁ u₂,
    h.coe_poissonInmaCovRate_eq_mul_inmaAutocorr hμ hβ s t k l]

/-- Joint bivariate Poisson distribution of `(inmaField ε Z (s, t), inmaField ε Z (s - k, t - l))`
for any stationary Poisson $\mathrm{INMA}(q_1, q_2)$ random field. -/
theorem IsINMARandomField.hasLaw_pair_inmaField_bivariatePoissonMeasure
    (h : IsINMARandomField P β (poissonMeasure μ_ε) ζ ε Z) (s t k l : ℤ) :
    HasLaw (fun ω ↦ (inmaField ε Z (s, t) ω, inmaField ε Z (s - k, t - l) ω))
      (bivariatePoissonMeasure (poissonInmaExcessRate β Z P μ_ε (s, t) k l)
        (poissonInmaExcessRate β Z P μ_ε (s, t) k l)
        (poissonInmaCovRate Z P μ_ε (s, t) k l)) P := by
  have := h.isProbabilityMeasure
  refine hasLaw_bivariatePoissonMeasure_of_pgf_factored
    (h.aemeasurable_inmaField (s, t)) (h.aemeasurable_inmaField (s - k, t - l)) fun u₁ _ u₂ _ ↦ ?_
  rw [h.bivariatePGF_inmaField_eq_exp_covRate s t k l u₁ u₂, ← Real.exp_add]
  congr 1; rw [← coe_excess_add_cov h μ_ε (s, t) k l]; ring

private lemma pos_excess_add_cov (h : IsINMARandomField P β (poissonMeasure μ_ε) ζ ε Z)
    (hμ : 0 < μ_ε) (hβ : 0 < inmaBetaSum β) (s t k l : ℤ) :
    0 < poissonInmaExcessRate β Z P μ_ε (s, t) k l + poissonInmaCovRate Z P μ_ε (s, t) k l := by
  rw [h.poissonInmaExcessRate_add_covRate μ_ε (s, t) k l, ← NNReal.coe_lt_coe,
    NNReal.coe_zero, NNReal.coe_mul, coe_inmaBetaSumNNReal]
  exact mul_pos (by exact_mod_cast hμ) hβ

private lemma div_covRate_eq_inmaAutocorr (h : IsINMARandomField P β (poissonMeasure μ_ε) ζ ε Z)
    (hμ : 0 < μ_ε) (hβ : 0 < inmaBetaSum β) (s t k l : ℤ) :
    (poissonInmaCovRate Z P μ_ε (s, t) k l : ℝ) /
      ((poissonInmaExcessRate β Z P μ_ε (s, t) k l : ℝ) +
        (poissonInmaCovRate Z P μ_ε (s, t) k l : ℝ)) = inmaAutocorr ε Z P (s, t) k l := by
  have hpos : (μ_ε : ℝ) * inmaBetaSum β ≠ 0 := (mul_pos (by exact_mod_cast hμ) hβ).ne'
  rw [coe_excess_add_cov h μ_ε (s, t) k l,
    h.coe_poissonInmaCovRate_eq_mul_inmaAutocorr hμ hβ s t k l, mul_div_cancel_left₀ _ hpos]

/-- Positive conditioning probability `P (inmaField ε Z (s - k, t - l) ⁻¹' {x}) ≠ 0` in a
non-degenerate Poisson $\mathrm{INMA}(q_1, q_2)$ random field. -/
theorem IsINMARandomField.preimage_inmaField_ne_zero_of_poissonMeasure
    (h : IsINMARandomField P β (poissonMeasure μ_ε) ζ ε Z)
    (hμ : 0 < μ_ε) (hβ : 0 < inmaBetaSum β) (s t k l : ℤ) (x : ℕ) :
    P (inmaField ε Z (s - k, t - l) ⁻¹' {x}) ≠ 0 :=
  HasLaw.preimage_snd_ne_zero_bivariatePoissonMeasure
    (h.hasLaw_pair_inmaField_bivariatePoissonMeasure s t k l)
    (pos_excess_add_cov h hμ hβ s t k l) x

/-- Conditional Poisson–binomial convolution law of `inmaField ε Z (s, t)` given
`inmaField ε Z (s - k, t - l) = x` in a non-degenerate Poisson $\mathrm{INMA}(q_1, q_2)$ field. -/
theorem IsINMARandomField.hasLaw_cond_inmaField_of_poissonMeasure
    (h : IsINMARandomField P β (poissonMeasure μ_ε) ζ ε Z)
    (hμ : 0 < μ_ε) (hβ : 0 < inmaBetaSum β) (s t k l : ℤ) (x : ℕ) :
    HasLaw (inmaField ε Z (s, t))
      (poissonMeasure (poissonInmaExcessRate β Z P μ_ε (s, t) k l) ∗
        Bin(x, bivPoissonCondParam (poissonInmaExcessRate β Z P μ_ε (s, t) k l)
          (poissonInmaCovRate Z P μ_ε (s, t) k l)))
      P[|inmaField ε Z (s - k, t - l) ← x] :=
  HasLaw.cond_snd_bivariatePoissonMeasure
    (h.hasLaw_pair_inmaField_bivariatePoissonMeasure s t k l)
    (pos_excess_add_cov h hμ hβ s t k l) x

/-- Conditional expectation $\mathbb{E}[X_{s,t} \mid X_{s-k, t-l} = x] =
\mu_X (1 - \rho(k, l)) + \rho(k, l) x$ for a non-degenerate Poisson INMA field. -/
theorem IsINMARandomField.integral_cond_inmaField_of_poissonMeasure
    (h : IsINMARandomField P β (poissonMeasure μ_ε) ζ ε Z)
    (hμ : 0 < μ_ε) (hβ : 0 < inmaBetaSum β) (s t k l : ℤ) (x : ℕ) :
    ∫ ω, (inmaField ε Z (s, t) ω : ℝ) ∂P[|inmaField ε Z (s - k, t - l) ← x] =
      ((μ_ε : ℝ) * inmaBetaSum β) * (1 - inmaAutocorr ε Z P (s, t) k l) +
        inmaAutocorr ε Z P (s, t) k l * (x : ℝ) := by
  have hp := h.hasLaw_pair_inmaField_bivariatePoissonMeasure s t k l
  rw [HasLaw.integral_cond_snd_bivariatePoissonMeasure_self hp
      (pos_excess_add_cov h hμ hβ s t k l) x,
    div_covRate_eq_inmaAutocorr h hμ hβ s t k l, coe_excess_add_cov h μ_ε (s, t) k l]

/-- Conditional variance $\mathrm{Var}(X_{s,t} \mid X_{s-k, t-l} = x) =
(1 - \rho(k, l))(\mu_X + \rho(k, l) x)$ for a non-degenerate Poisson INMA field. -/
theorem IsINMARandomField.variance_cond_inmaField_of_poissonMeasure
    (h : IsINMARandomField P β (poissonMeasure μ_ε) ζ ε Z)
    (hμ : 0 < μ_ε) (hβ : 0 < inmaBetaSum β) (s t k l : ℤ) (x : ℕ) :
    Var[fun ω ↦ (inmaField ε Z (s, t) ω : ℝ); P[|inmaField ε Z (s - k, t - l) ← x]] =
      (1 - inmaAutocorr ε Z P (s, t) k l) *
        (((μ_ε : ℝ) * inmaBetaSum β) + inmaAutocorr ε Z P (s, t) k l * (x : ℝ)) := by
  have hp := h.hasLaw_pair_inmaField_bivariatePoissonMeasure s t k l
  rw [HasLaw.variance_cond_snd_bivariatePoissonMeasure_self hp
      (pos_excess_add_cov h hμ hβ s t k l) x,
    div_covRate_eq_inmaAutocorr h hμ hβ s t k l, coe_excess_add_cov h μ_ε (s, t) k l]

/-- Symmetric Skellam law of the signed spatial jump `X_{s,t} - X_{s-k, t-l}` in any stationary
Poisson $\mathrm{INMA}(q_1, q_2)$ random field. -/
theorem IsINMARandomField.hasLaw_sub_inmaField_skellamMeasure
    (h : IsINMARandomField P β (poissonMeasure μ_ε) ζ ε Z) (s t k l : ℤ) :
    HasLaw (fun ω ↦ (inmaField ε Z (s, t) ω : ℤ) - (inmaField ε Z (s - k, t - l) ω : ℤ))
      (TauCeti.Probability.skellamMeasure (poissonInmaExcessRate β Z P μ_ε (s, t) k l)
        (poissonInmaExcessRate β Z P μ_ε (s, t) k l)) P :=
  HasLaw.sub_bivariatePoissonMeasure (h.hasLaw_pair_inmaField_bivariatePoissonMeasure s t k l)

/-- Upward spatial jump probability $\mathbb{P}(X_{s,t} = X_{s-k, t-l} + j)$ in terms of $I_j$
for a non-degenerate Poisson $\mathrm{INMA}(q_1, q_2)$ field. -/
theorem IsINMARandomField.measureReal_eq_add_inmaField_of_poissonMeasure
    (h : IsINMARandomField P β (poissonMeasure μ_ε) ζ ε Z)
    (hμ : 0 < μ_ε) (hβ : 0 < inmaBetaSum β) (s t k l : ℤ) (j : ℕ) :
    P.real {ω | (inmaField ε Z (s, t) ω : ℤ) =
        (inmaField ε Z (s - k, t - l) ω : ℤ) + (j : ℤ)} =
      Real.exp (-2 * (μ_ε : ℝ) * inmaBetaSum β * (1 - inmaAutocorr ε Z P (s, t) k l)) *
        Real.besselI (j : ℝ)
          (2 * (μ_ε : ℝ) * inmaBetaSum β * (1 - inmaAutocorr ε Z P (s, t) k l)) := by
  have hp := h.hasLaw_pair_inmaField_bivariatePoissonMeasure s t k l
  have hev : {ω | (inmaField ε Z (s, t) ω : ℤ) =
        (inmaField ε Z (s - k, t - l) ω : ℤ) + (j : ℤ)} =
      {ω | (inmaField ε Z (s, t) ω : ℤ) - (inmaField ε Z (s - k, t - l) ω : ℤ) = (j : ℤ)} := by
    ext ω; simp only [Set.mem_ofPred_eq]; omega
  rw [hev, HasLaw.measureReal_sub_eq_bivariatePoissonMeasure_self hp, Int.natAbs_natCast,
    h.coe_poissonInmaExcessRate_eq_mul_sub_inmaAutocorr hμ hβ s t k l]; ring_nf

/-- Downward spatial jump probability $\mathbb{P}(X_{s,t} = X_{s-k, t-l} - j)$ in terms of $I_j$
for a non-degenerate Poisson $\mathrm{INMA}(q_1, q_2)$ field. -/
theorem IsINMARandomField.measureReal_eq_sub_inmaField_of_poissonMeasure
    (h : IsINMARandomField P β (poissonMeasure μ_ε) ζ ε Z)
    (hμ : 0 < μ_ε) (hβ : 0 < inmaBetaSum β) (s t k l : ℤ) (j : ℕ) :
    P.real {ω | (inmaField ε Z (s, t) ω : ℤ) =
        (inmaField ε Z (s - k, t - l) ω : ℤ) - (j : ℤ)} =
      Real.exp (-2 * (μ_ε : ℝ) * inmaBetaSum β * (1 - inmaAutocorr ε Z P (s, t) k l)) *
        Real.besselI (j : ℝ)
          (2 * (μ_ε : ℝ) * inmaBetaSum β * (1 - inmaAutocorr ε Z P (s, t) k l)) := by
  have hp := h.hasLaw_pair_inmaField_bivariatePoissonMeasure s t k l
  have hev : {ω | (inmaField ε Z (s, t) ω : ℤ) =
        (inmaField ε Z (s - k, t - l) ω : ℤ) - (j : ℤ)} =
      {ω | (inmaField ε Z (s, t) ω : ℤ) - (inmaField ε Z (s - k, t - l) ω : ℤ) = -(j : ℤ)} := by
    ext ω; simp only [Set.mem_ofPred_eq]; omega
  rw [hev, HasLaw.measureReal_sub_eq_bivariatePoissonMeasure_self hp, Int.natAbs_neg,
    Int.natAbs_natCast, h.coe_poissonInmaExcessRate_eq_mul_sub_inmaAutocorr hμ hβ s t k l]; ring_nf

/-- Symmetry $\mathbb{P}(X_{s,t} < X_{s-k, t-l}) = \mathbb{P}(X_{s-k, t-l} < X_{s,t})$ for any
stationary Poisson $\mathrm{INMA}(q_1, q_2)$ random field. -/
theorem IsINMARandomField.measureReal_lt_eq_gt_inmaField_of_poissonMeasure
    (h : IsINMARandomField P β (poissonMeasure μ_ε) ζ ε Z) (s t k l : ℤ) :
    P.real {ω | inmaField ε Z (s, t) ω < inmaField ε Z (s - k, t - l) ω} =
      P.real {ω | inmaField ε Z (s - k, t - l) ω < inmaField ε Z (s, t) ω} := by
  have hp := h.hasLaw_pair_inmaField_bivariatePoissonMeasure s t k l
  rw [HasLaw.measureReal_lt_bivariatePoissonMeasure_self hp,
    HasLaw.measureReal_gt_bivariatePoissonMeasure_self hp]

/-- Strict-inequality tail probability $\mathbb{P}(X_{s,t} < X_{s-k, t-l})$ in terms of $I_0$ for
a non-degenerate Poisson $\mathrm{INMA}(q_1, q_2)$ random field. -/
theorem IsINMARandomField.measureReal_lt_inmaField_of_poissonMeasure
    (h : IsINMARandomField P β (poissonMeasure μ_ε) ζ ε Z)
    (hμ : 0 < μ_ε) (hβ : 0 < inmaBetaSum β) (s t k l : ℤ) :
    P.real {ω | inmaField ε Z (s, t) ω < inmaField ε Z (s - k, t - l) ω} =
      (1 - Real.exp (-2 * (μ_ε : ℝ) * inmaBetaSum β * (1 - inmaAutocorr ε Z P (s, t) k l)) *
        Real.besselI 0 (2 * (μ_ε : ℝ) * inmaBetaSum β * (1 - inmaAutocorr ε Z P (s, t) k l))) /
        2 := by
  have hp := h.hasLaw_pair_inmaField_bivariatePoissonMeasure s t k l
  rw [HasLaw.measureReal_lt_bivariatePoissonMeasure_self hp,
    h.coe_poissonInmaExcessRate_eq_mul_sub_inmaAutocorr hμ hβ s t k l]; ring_nf

end PoissonDependence

/-! ### Shared nonzero-lag single-trial reduction -/

private lemma measureReal_inmaTrialAt_both_one_of_ne_aux
    {Ω : Type*} [MeasurableSpace Ω] {q₁ q₂ : ℕ} {P : Measure Ω}
    {β : Fin (q₁ + 1) × Fin (q₂ + 1) → unitInterval} {ρ : Measure ℕ}
    {ζ : Measure (Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ)}
    {ε : ℤ × ℤ → Ω → ℕ} {Z : ℤ × ℤ → ℕ → Ω → Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ}
    (h : IsINMARandomField P β ρ ζ ε Z) (G : ℤ → ℤ → ℤ → ℤ → ℝ)
    (hIn : ∀ ij₁ ij₂ : Fin (q₁ + 1) × Fin (q₂ + 1), ij₁ ≠ ij₂ →
      ζ.real {z | z ij₁ = 1 ∧ z ij₂ = 1} = G (ij₁.1 : ℤ) (ij₁.2 : ℤ) (ij₂.1 : ℤ) (ij₂.2 : ℤ))
    (hOut₁ : ∀ i₁ j₁ i₂ j₂ : ℤ, ¬ (0 ≤ i₁ ∧ i₁ ≤ (q₁ : ℤ) ∧ 0 ≤ j₁ ∧ j₁ ≤ (q₂ : ℤ)) →
      G i₁ j₁ i₂ j₂ = 0)
    (hOut₂ : ∀ i₁ j₁ i₂ j₂ : ℤ, ¬ (0 ≤ i₂ ∧ i₂ ≤ (q₁ : ℤ) ∧ 0 ≤ j₂ ∧ j₂ ≤ (q₂ : ℤ)) →
      G i₁ j₁ i₂ j₂ = 0)
    (p : ℤ × ℤ) (i j : ℤ) {k l : ℤ} (hkl : (k, l) ≠ (0, 0)) :
    P.real {ω | inmaTrialAt Z p 1 i j ω = 1 ∧ inmaTrialAt Z p 1 (i - k) (j - l) ω = 1} =
      G i j (i - k) (j - l) := by
  by_cases h₁ : 0 ≤ i ∧ i ≤ (q₁ : ℤ) ∧ 0 ≤ j ∧ j ≤ (q₂ : ℤ)
  · by_cases h₂ : 0 ≤ i - k ∧ i - k ≤ (q₁ : ℤ) ∧ 0 ≤ j - l ∧ j - l ≤ (q₂ : ℤ)
    · let ij₁ : Fin (q₁ + 1) × Fin (q₂ + 1) := (⟨i.toNat, by omega⟩, ⟨j.toNat, by omega⟩)
      let ij₂ : Fin (q₁ + 1) × Fin (q₂ + 1) :=
        (⟨(i - k).toNat, by omega⟩, ⟨(j - l).toNat, by omega⟩)
      have hi₁ : (ij₁.1 : ℤ) = i := by dsimp [ij₁]; omega
      have hj₁ : (ij₁.2 : ℤ) = j := by dsimp [ij₁]; omega
      have hi₂ : (ij₂.1 : ℤ) = i - k := by dsimp [ij₂]; omega
      have hj₂ : (ij₂.2 : ℤ) = j - l := by dsimp [ij₂]; omega
      have hne : ij₁ ≠ ij₂ := fun heq ↦ hkl <| by
        have h1 : (ij₁.1 : ℤ) = (ij₂.1 : ℤ) := by rw [heq]
        have h2 : (ij₁.2 : ℤ) = (ij₂.2 : ℤ) := by rw [heq]
        rw [hi₁, hi₂] at h1; rw [hj₁, hj₂] at h2; ext <;> dsimp <;> omega
      have hcoe := h.measureReal_inmaTrialAt_coe_eq p ij₁ ij₂
      rw [hIn ij₁ ij₂ hne, hi₁, hj₁, hi₂, hj₂] at hcoe; exact hcoe
    · have he : {ω | inmaTrialAt Z p 1 i j ω = 1 ∧
          inmaTrialAt Z p 1 (i - k) (j - l) ω = 1} = ∅ := by
        ext ω; simp [inmaTrialAt_of_not_mem Z p 1 h₂ ω]
      simp [he, hOut₂ i j (i - k) (j - l) h₂]
  · have he : {ω | inmaTrialAt Z p 1 i j ω = 1 ∧
        inmaTrialAt Z p 1 (i - k) (j - l) ω = 1} = ∅ := by
      ext ω; simp [inmaTrialAt_of_not_mem Z p 1 h₁ ω]
    simp [he, hOut₁ i j (i - k) (j - l) h₁]

/-! ### Independence thinning model and zero-lag counterexample -/

section IndependenceModel

/-- Canonical infinite-product realization of a stationary $\mathrm{INMA}(q_1, q_2)$ random field
under the independence cross-thinning model `indepThinMeasure β`. -/
theorem isINMARandomField_indepThinMeasure {q₁ q₂ : ℕ}
    (β : Fin (q₁ + 1) × Fin (q₂ + 1) → unitInterval) (ρ : Measure ℕ) [IsProbabilityMeasure ρ] :
    IsINMARandomField (inmaSampleMeasure ρ (indepThinMeasure β))
      β ρ (indepThinMeasure β) inmaSampleInnov inmaSampleTrials :=
  isINMARandomField_inmaSampleMeasure β ρ (indepThinMeasure β) (map_eval_indepThinMeasure β)

section AbstractIndepModel

variable {Ω : Type*} [MeasurableSpace Ω] {q₁ q₂ : ℕ} {P : Measure Ω}
  {β : Fin (q₁ + 1) × Fin (q₂ + 1) → unitInterval} {ρ : Measure ℕ} {μ_ε : ℝ≥0}
  {ζ : Measure (Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ)}
  {ε : ℤ × ℤ → Ω → ℕ} {Z : ℤ × ℤ → ℕ → Ω → Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ}

/-- Factored multivariate probability-generating function of `Z p 1` under
`IsIndepThinningModel`. -/
theorem IsINMARandomField.jointPGF_trial_of_isIndepThinningModel
    (h : IsINMARandomField P β ρ ζ ε Z) (hIndep : IsIndepThinningModel ζ β)
    (p : ℤ × ℤ) (u : Fin (q₁ + 1) × Fin (q₂ + 1) → ℝ) :
    jointPGF (Z p 1) P u =
      ∏ i : Fin (q₁ + 1), ∏ j : Fin (q₂ + 1), (1 - (β (i, j) : ℝ) + (β (i, j) : ℝ) * u (i, j)) := by
  rw [HasLaw.jointPGF_eq (h.hasLaw_trials p 1 le_rfl), hIndep.eq_indepThinMeasure,
    jointPGF_indepThinMeasure_prod_fin]

/-- Multivariate probability-generating function of `inmaThinVec ε Z p` on
`[-1, 1]^{(q₁ + 1) × (q₂ + 1)}` under `IsIndepThinningModel ζ β`. -/
theorem IsINMARandomField.jointPGF_inmaThinVec_of_isIndepThinningModel
    (h : IsINMARandomField P β ρ ζ ε Z) (hIndep : IsIndepThinningModel ζ β)
    (p : ℤ × ℤ) {u : Fin (q₁ + 1) × Fin (q₂ + 1) → ℝ} (hu : ∀ ij, |u ij| ≤ 1) :
    jointPGF (inmaThinVec ε Z p) P u =
      TauCeti.Probability.pgf id ρ
        (∏ i : Fin (q₁ + 1), ∏ j : Fin (q₂ + 1),
          (1 - (β (i, j) : ℝ) + (β (i, j) : ℝ) * u (i, j))) := by
  rw [h.jointPGF_inmaThinVec p hu, hIndep.eq_indepThinMeasure, jointPGF_indepThinMeasure_prod_fin]

/-- All-`u` multivariate probability-generating function of `inmaThinVec ε Z p` for Poisson
innovations `poissonMeasure μ_ε` under `IsIndepThinningModel ζ β`. -/
theorem IsINMARandomField.jointPGF_inmaThinVec_poisson_of_isIndepThinningModel
    (h : IsINMARandomField P β (poissonMeasure μ_ε) ζ ε Z) (hIndep : IsIndepThinningModel ζ β)
    (p : ℤ × ℤ) (u : Fin (q₁ + 1) × Fin (q₂ + 1) → ℝ) :
    jointPGF (inmaThinVec ε Z p) P u =
      Real.exp ((μ_ε : ℝ) *
        ((∏ i : Fin (q₁ + 1), ∏ j : Fin (q₂ + 1),
          (1 - (β (i, j) : ℝ) + (β (i, j) : ℝ) * u (i, j))) - 1)) := by
  rw [h.jointPGF_inmaThinVec_of_poissonMeasure p u, hIndep.eq_indepThinMeasure,
    jointPGF_indepThinMeasure_prod_fin]

/-- Sharp nonzero-lag single-trial factorization under `IsIndepThinningModel ζ β`
(`(k, l) ≠ (0, 0)`). -/
theorem IsINMARandomField.measureReal_inmaTrialAt_both_one_of_isIndepThinningModel
    (h : IsINMARandomField P β ρ ζ ε Z) (hIndep : IsIndepThinningModel ζ β)
    (p : ℤ × ℤ) (i j : ℤ) {k l : ℤ} (hkl : (k, l) ≠ (0, 0)) :
    P.real {ω | inmaTrialAt Z p 1 i j ω = 1 ∧ inmaTrialAt Z p 1 (i - k) (j - l) ω = 1} =
      (inmaBetaAt β i j : ℝ) * (inmaBetaAt β (i - k) (j - l) : ℝ) :=
  measureReal_inmaTrialAt_both_one_of_ne_aux h
    (fun i₁ j₁ i₂ j₂ ↦ (inmaBetaAt β i₁ j₁ : ℝ) * (inmaBetaAt β i₂ j₂ : ℝ))
    (fun _ _ hne ↦ by rw [hIndep.measureReal_both_one_of_ne hne, inmaBetaAt_coe, inmaBetaAt_coe])
    (fun _ _ _ _ h₁ ↦ by simp [inmaBetaAt_of_not_mem β h₁])
    (fun _ _ _ _ h₂ ↦ by simp [inmaBetaAt_of_not_mem β h₂]) p i j hkl

/-- Sharp nonzero-lag spatial autocovariance under `IsIndepThinningModel ζ β`
(`(k, l) ≠ (0, 0)`). -/
theorem IsINMARandomField.covariance_inmaField_of_isIndepThinningModel
    (h : IsINMARandomField P β ρ ζ ε Z) (hIndep : IsIndepThinningModel ζ β)
    (hMem : MemLp (fun n : ℕ ↦ (n : ℝ)) 2 ρ) (s t : ℤ) {k l : ℤ} (hkl : (k, l) ≠ (0, 0)) :
    cov[fun ω ↦ (inmaField ε Z (s, t) ω : ℝ), fun ω ↦ (inmaField ε Z (s - k, t - l) ω : ℝ); P] =
      Var[fun n : ℕ ↦ (n : ℝ); ρ] *
        ∑ i ∈ Finset.Icc k (q₁ : ℤ), ∑ j ∈ Finset.Icc l (q₂ : ℤ),
          (inmaBetaAt β i j : ℝ) * (inmaBetaAt β (i - k) (j - l) : ℝ) := by
  rw [h.covariance_inmaField hMem s t k l]
  simp_rw [h.measureReal_inmaTrialAt_both_one_of_isIndepThinningModel hIndep _ _ _ hkl]; ring

/-- Sharp nonzero-lag spatial autocorrelation for a non-degenerate Poisson $\mathrm{INMA}(q_1, q_2)$
field under `IsIndepThinningModel ζ β` (`(k, l) ≠ (0, 0)`). -/
theorem IsINMARandomField.inmaAutocorr_poisson_of_isIndepThinningModel
    (h : IsINMARandomField P β (poissonMeasure μ_ε) ζ ε Z) (hIndep : IsIndepThinningModel ζ β)
    (hμ : 0 < μ_ε) (hβ : 0 < inmaBetaSum β) (s t : ℤ) {k l : ℤ} (hkl : (k, l) ≠ (0, 0)) :
    inmaAutocorr ε Z P (s, t) k l =
      (∑ i ∈ Finset.Icc k (q₁ : ℤ), ∑ j ∈ Finset.Icc l (q₂ : ℤ),
        (inmaBetaAt β i j : ℝ) * (inmaBetaAt β (i - k) (j - l) : ℝ)) / inmaBetaSum β := by
  rw [h.inmaAutocorr_of_poissonMeasure hμ hβ s t k l]
  simp_rw [h.measureReal_inmaTrialAt_both_one_of_isIndepThinningModel hIndep _ _ _ hkl]; ring

end AbstractIndepModel

/-! #### Zero-lag counterexample on a genuine order-$(1, 1)$ Poisson independence-model field -/

/-- Constant interior thinning parameter $\beta_{i,j} = 1 / 2 \in (0, 1)$ on `Fin 2 × Fin 2`. -/
def indepCounterexampleBeta : Fin 2 × Fin 2 → unitInterval :=
  fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩

/-- Unfolded definition of `indepCounterexampleBeta`. -/
theorem indepCounterexampleBeta_def :
    indepCounterexampleBeta = fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩ := (rfl)

@[simp, grind =]
theorem coe_indepCounterexampleBeta (ij : Fin 2 × Fin 2) :
    (indepCounterexampleBeta ij : ℝ) = 1 / 2 := (rfl)

/-- Canonical $\mathrm{INMA}(1, 1)$ sample measure with $\mathrm{Poi}(1)$ innovations and
independent $\mathrm{Ber}(1 / 2)$ thinning trials. -/
def indepCounterexampleMeasure : Measure ((ℤ × ℤ) → ℕ × (ℕ → Fin 2 × Fin 2 → ℕ)) :=
  inmaSampleMeasure (poissonMeasure 1) (indepThinMeasure indepCounterexampleBeta)

/-- Unfolded definition of `indepCounterexampleMeasure`. -/
theorem indepCounterexampleMeasure_def :
    indepCounterexampleMeasure =
      inmaSampleMeasure (poissonMeasure 1) (indepThinMeasure indepCounterexampleBeta) := (rfl)

/-- `indepCounterexampleMeasure` is a stationary $\mathrm{INMA}(1, 1)$ random field. -/
theorem isINMARandomField_indepCounterexampleMeasure :
    IsINMARandomField indepCounterexampleMeasure indepCounterexampleBeta (poissonMeasure 1)
      (indepThinMeasure indepCounterexampleBeta) inmaSampleInnov inmaSampleTrials := by
  rw [indepCounterexampleMeasure_def]
  exact isINMARandomField_indepThinMeasure indepCounterexampleBeta (poissonMeasure 1)

/-- Total thinning weight `inmaBetaSum indepCounterexampleBeta = 2`. -/
@[simp]
theorem inmaBetaSum_indepCounterexampleBeta : inmaBetaSum indepCounterexampleBeta = 2 := by
  rw [inmaBetaSum_def, Fin.sum_univ_two]; simp; norm_num

/-- Joint verification of all standing and local hypotheses on `indepCounterexampleMeasure`. -/
theorem indepCounterexample_assumptions :
    IsINMARandomField indepCounterexampleMeasure indepCounterexampleBeta (poissonMeasure 1)
      (indepThinMeasure indepCounterexampleBeta) inmaSampleInnov inmaSampleTrials ∧
    IsIndepThinningModel (indepThinMeasure indepCounterexampleBeta) indepCounterexampleBeta ∧
    (1 : ℕ) + 1 ≥ 1 ∧ (0 : ℝ≥0) < 1 ∧ 0 < inmaBetaSum indepCounterexampleBeta ∧
    ∀ ij : Fin 2 × Fin 2,
      0 < (indepCounterexampleBeta ij : ℝ) ∧ (indepCounterexampleBeta ij : ℝ) < 1 :=
  ⟨isINMARandomField_indepCounterexampleMeasure,
    isIndepThinningModel_indepThinMeasure indepCounterexampleBeta,
    by omega, zero_lt_one, by simp, fun _ ↦ by simp; norm_num⟩

private lemma sum_Icc_zero_one_indepCounterexampleBeta_sq :
    ∑ i ∈ Finset.Icc (0 : ℤ) 1, ∑ j ∈ Finset.Icc (0 : ℤ) 1,
      (inmaBetaAt indepCounterexampleBeta i j : ℝ) *
        (inmaBetaAt indepCounterexampleBeta (i - 0) (j - 0) : ℝ) = 1 := by
  have hIcc : Finset.Icc (0 : ℤ) 1 = {0, 1} := rfl
  simp only [sub_zero, hIcc, Finset.sum_pair (by decide : (0 : ℤ) ≠ 1)]
  have h00 := inmaBetaAt_coe indepCounterexampleBeta 0 0
  have h01 := inmaBetaAt_coe indepCounterexampleBeta 0 1
  have h10 := inmaBetaAt_coe indepCounterexampleBeta 1 0
  have h11 := inmaBetaAt_coe indepCounterexampleBeta 1 1
  dsimp at h00 h01 h10 h11; rw [h00, h01, h10, h11]; simp; norm_num

/-- At `(k, l) = (0, 0)`, the single-trial coincidence probability on `indepCounterexampleMeasure`
equals `1 / 2 ≠ 1 / 4`, refuting the unguarded $\beta_{0,0}\beta_{0-0, 0-0}$ formula. -/
theorem indepCounterexample_trial_both_one_zero_zero_ne :
    indepCounterexampleMeasure.real
        {ω | inmaTrialAt inmaSampleTrials (0, 0) 1 0 0 ω = 1 ∧
          inmaTrialAt inmaSampleTrials (0, 0) 1 (0 - 0) (0 - 0) ω = 1} ≠
      (inmaBetaAt indepCounterexampleBeta 0 0 : ℝ) *
        (inmaBetaAt indepCounterexampleBeta (0 - 0) (0 - 0) : ℝ) := by
  have heq := isINMARandomField_indepCounterexampleMeasure.measureReal_inmaTrialAt_coe_eq
    (0, 0) (0, 0) (0, 0)
  have hb := inmaBetaAt_coe indepCounterexampleBeta 0 0
  dsimp at heq hb
  simp only [sub_zero, heq, hb, indepThinMeasure_real_both_one_self, coe_indepCounterexampleBeta]
  norm_num

/-- At `(k, l) = (0, 0)`, the autocovariance on `indepCounterexampleMeasure` equals `2 ≠ 1`,
refuting the unguarded $\sigma_\varepsilon^2 \sum_{i,j} \beta_{i,j}\beta_{i-0, j-0}$ formula. -/
theorem indepCounterexample_covariance_zero_zero_ne :
    cov[fun ω ↦ (inmaField inmaSampleInnov inmaSampleTrials (0, 0) ω : ℝ),
        fun ω ↦ (inmaField inmaSampleInnov inmaSampleTrials (0 - 0, 0 - 0) ω : ℝ);
        indepCounterexampleMeasure] ≠
      Var[fun n : ℕ ↦ (n : ℝ); poissonMeasure 1] *
        ∑ i ∈ Finset.Icc (0 : ℤ) 1, ∑ j ∈ Finset.Icc (0 : ℤ) 1,
          (inmaBetaAt indepCounterexampleBeta i j : ℝ) *
            (inmaBetaAt indepCounterexampleBeta (i - 0) (j - 0) : ℝ) := by
  have hfield := isINMARandomField_indepCounterexampleMeasure
  have hcov : cov[fun ω ↦ (inmaField inmaSampleInnov inmaSampleTrials (0, 0) ω : ℝ),
        fun ω ↦ (inmaField inmaSampleInnov inmaSampleTrials (0, 0) ω : ℝ);
        indepCounterexampleMeasure] =
      Var[fun ω ↦ (inmaField inmaSampleInnov inmaSampleTrials (0, 0) ω : ℝ);
        indepCounterexampleMeasure] :=
    covariance_self
      (Measurable.of_discrete.comp_aemeasurable (hfield.aemeasurable_inmaField (0, 0)))
  rw [sum_Icc_zero_one_indepCounterexampleBeta_sq,
    TauCeti.Probability.variance_natCast_poissonMeasure]
  simp only [sub_zero, NNReal.coe_one, one_mul]
  rw [hcov, hfield.variance_inmaField_of_poissonMeasure (0, 0), inmaBetaSum_indepCounterexampleBeta]
  norm_num

/-- At `(k, l) = (0, 0)`, `inmaAutocorr` on `indepCounterexampleMeasure` equals `1 ≠ 1 / 2`,
refuting the unguarded $\big(\sum_{i,j} \beta_{i,j}\beta_{i-0, j-0}\big) / \beta_\bullet$ ratio. -/
theorem indepCounterexample_inmaAutocorr_zero_zero_ne :
    inmaAutocorr inmaSampleInnov inmaSampleTrials indepCounterexampleMeasure (0, 0) 0 0 ≠
      (∑ i ∈ Finset.Icc (0 : ℤ) 1, ∑ j ∈ Finset.Icc (0 : ℤ) 1,
        (inmaBetaAt indepCounterexampleBeta i j : ℝ) *
          (inmaBetaAt indepCounterexampleBeta (i - 0) (j - 0) : ℝ)) /
        inmaBetaSum indepCounterexampleBeta := by
  have hfield := isINMARandomField_indepCounterexampleMeasure
  rw [hfield.inmaAutocorr_zero_zero_of_poissonMeasure zero_lt_one (by simp) 0 0,
    sum_Icc_zero_one_indepCounterexampleBeta_sq, inmaBetaSum_indepCounterexampleBeta]; norm_num

end IndependenceModel

/-! ### Multinomial spread thinning model and full-lattice Poisson independence -/

section SpreadModel

/-- Bridge identifying the flat product sum `∑ ij, (β ij : ℝ)` with `inmaBetaSum β`. -/
theorem sum_coe_beta_eq_inmaBetaSum {q₁ q₂ : ℕ}
    (β : Fin (q₁ + 1) × Fin (q₂ + 1) → unitInterval) :
    ∑ ij : Fin (q₁ + 1) × Fin (q₂ + 1), (β ij : ℝ) = inmaBetaSum β := by
  rw [Fintype.sum_prod_type, inmaBetaSum_def]

/-- Canonical infinite-product realization of a stationary $\mathrm{INMA}(q_1, q_2)$ random field
under the multinomial spread thinning model `spreadThinMeasure β hβ`. -/
theorem isINMARandomField_spreadThinMeasure {q₁ q₂ : ℕ}
    (β : Fin (q₁ + 1) × Fin (q₂ + 1) → unitInterval)
    (hβ : ∑ ij : Fin (q₁ + 1) × Fin (q₂ + 1), (β ij : ℝ) ≤ 1)
    (ρ : Measure ℕ) [IsProbabilityMeasure ρ] :
    IsINMARandomField (inmaSampleMeasure ρ (spreadThinMeasure β hβ))
      β ρ (spreadThinMeasure β hβ) inmaSampleInnov inmaSampleTrials :=
  isINMARandomField_inmaSampleMeasure β ρ (spreadThinMeasure β hβ)
    (map_eval_spreadThinMeasure β hβ)

section AbstractSpreadModel

variable {Ω : Type*} [MeasurableSpace Ω] {q₁ q₂ : ℕ} {P : Measure Ω}
  {β : Fin (q₁ + 1) × Fin (q₂ + 1) → unitInterval}
  {hβ : ∑ ij : Fin (q₁ + 1) × Fin (q₂ + 1), (β ij : ℝ) ≤ 1} {ρ : Measure ℕ} {μ_ε : ℝ≥0}
  {ε : ℤ × ℤ → Ω → ℕ} {Z : ℤ × ℤ → ℕ → Ω → Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ}

/-- Under `spreadThinMeasure β hβ`, distinct lag cells `(k, l) ≠ (0, 0)` have zero single-trial
coincidence probability. -/
theorem IsINMARandomField.measureReal_inmaTrialAt_both_one_spreadThinMeasure
    (h : IsINMARandomField P β ρ (spreadThinMeasure β hβ) ε Z)
    (p : ℤ × ℤ) (i j : ℤ) {k l : ℤ} (hkl : (k, l) ≠ (0, 0)) :
    P.real {ω | inmaTrialAt Z p 1 i j ω = 1 ∧ inmaTrialAt Z p 1 (i - k) (j - l) ω = 1} = 0 :=
  measureReal_inmaTrialAt_both_one_of_ne_aux h (fun _ _ _ _ ↦ 0)
    (fun _ _ hne ↦ spreadThinMeasure_real_both_one_of_ne hne)
    (fun _ _ _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl) p i j hkl

/-- Nonzero-lag spatial autocovariance for the multinomial spread $\mathrm{INMA}(q_1, q_2)$ model
(`(k, l) ≠ (0, 0)`). -/
theorem IsINMARandomField.covariance_inmaField_spreadThinMeasure
    (h : IsINMARandomField P β ρ (spreadThinMeasure β hβ) ε Z)
    (hMem : MemLp (fun n : ℕ ↦ (n : ℝ)) 2 ρ) (s t : ℤ) {k l : ℤ} (hkl : (k, l) ≠ (0, 0)) :
    cov[fun ω ↦ (inmaField ε Z (s, t) ω : ℝ), fun ω ↦ (inmaField ε Z (s - k, t - l) ω : ℝ); P] =
      (Var[fun n : ℕ ↦ (n : ℝ); ρ] - ∫ n : ℕ, (n : ℝ) ∂ρ) *
        ∑ i ∈ Finset.Icc k (q₁ : ℤ), ∑ j ∈ Finset.Icc l (q₂ : ℤ),
          (inmaBetaAt β i j : ℝ) * (inmaBetaAt β (i - k) (j - l) : ℝ) := by
  rw [h.covariance_inmaField hMem s t k l]
  simp_rw [h.measureReal_inmaTrialAt_both_one_spreadThinMeasure _ _ _ hkl]; simp

/-- Multivariate probability-generating function of `Z p 1` under `spreadThinMeasure β hβ`. -/
theorem IsINMARandomField.jointPGF_trial_spreadThinMeasure
    (h : IsINMARandomField P β ρ (spreadThinMeasure β hβ) ε Z)
    (p : ℤ × ℤ) (u : Fin (q₁ + 1) × Fin (q₂ + 1) → ℝ) :
    jointPGF (Z p 1) P u =
      1 - inmaBetaSum β + ∑ i : Fin (q₁ + 1), ∑ j : Fin (q₂ + 1), (β (i, j) : ℝ) * u (i, j) := by
  rw [HasLaw.jointPGF_eq (h.hasLaw_trials p 1 le_rfl), jointPGF_spreadThinMeasure_prod_fin,
    inmaBetaSum_def]

/-- Multivariate probability-generating function of `inmaThinVec ε Z p` on
`[-1, 1]^{(q₁ + 1) × (q₂ + 1)}` under `spreadThinMeasure β hβ`. -/
theorem IsINMARandomField.jointPGF_inmaThinVec_spreadThinMeasure
    (h : IsINMARandomField P β ρ (spreadThinMeasure β hβ) ε Z)
    (p : ℤ × ℤ) {u : Fin (q₁ + 1) × Fin (q₂ + 1) → ℝ} (hu : ∀ ij, |u ij| ≤ 1) :
    jointPGF (inmaThinVec ε Z p) P u =
      TauCeti.Probability.pgf id ρ
        (1 - inmaBetaSum β +
          ∑ i : Fin (q₁ + 1), ∑ j : Fin (q₂ + 1), (β (i, j) : ℝ) * u (i, j)) := by
  rw [h.jointPGF_inmaThinVec p hu, jointPGF_spreadThinMeasure_prod_fin, inmaBetaSum_def]

/-- Double-sum exponential form of `jointPGF (inmaThinVec ε Z p)` for a Poisson spread field. -/
theorem IsINMARandomField.jointPGF_inmaThinVec_poisson_spreadThinMeasure
    (h : IsINMARandomField P β (poissonMeasure μ_ε) (spreadThinMeasure β hβ) ε Z)
    (p : ℤ × ℤ) (u : Fin (q₁ + 1) × Fin (q₂ + 1) → ℝ) :
    jointPGF (inmaThinVec ε Z p) P u =
      Real.exp ((μ_ε : ℝ) *
        ∑ i : Fin (q₁ + 1), ∑ j : Fin (q₂ + 1), (β (i, j) : ℝ) * (u (i, j) - 1)) := by
  rw [inmaThinVec_def]
  exact (jointPGF_thinSum_spreadThinMeasure_prod_fin (h.hasLaw_innov p) (h.indep_trials p)
    (h.hasLaw_trials p) (h.indep_innov_trials p) u).1

/-- Double-product factored form of `jointPGF (inmaThinVec ε Z p)` for a Poisson spread field. -/
theorem IsINMARandomField.jointPGF_inmaThinVec_poisson_spreadThinMeasure_prod
    (h : IsINMARandomField P β (poissonMeasure μ_ε) (spreadThinMeasure β hβ) ε Z)
    (p : ℤ × ℤ) (u : Fin (q₁ + 1) × Fin (q₂ + 1) → ℝ) :
    jointPGF (inmaThinVec ε Z p) P u =
      ∏ i : Fin (q₁ + 1), ∏ j : Fin (q₂ + 1),
        Real.exp ((μ_ε : ℝ) * (β (i, j) : ℝ) * (u (i, j) - 1)) := by
  rw [inmaThinVec_def]
  exact (jointPGF_thinSum_spreadThinMeasure_prod_fin (h.hasLaw_innov p) (h.indep_trials p)
    (h.hasLaw_trials p) (h.indep_innov_trials p) u).2

/-- Product-Poisson joint law of `inmaThinVec ε Z p` in a Poisson spread $\mathrm{INMA}(q_1, q_2)$
random field. -/
theorem IsINMARandomField.hasLaw_inmaThinVec_poisson_spreadThinMeasure
    (h : IsINMARandomField P β (poissonMeasure μ_ε) (spreadThinMeasure β hβ) ε Z) (p : ℤ × ℤ) :
    HasLaw (inmaThinVec ε Z p)
      (Measure.pi fun ij : Fin (q₁ + 1) × Fin (q₂ + 1) ↦
        poissonMeasure (μ_ε * ⟨(β ij : ℝ), (β ij).2.1⟩)) P := by
  rw [inmaThinVec_def]
  exact iIndepFun.hasLaw_thinSum_spreadThinMeasure_pi_poissonMeasure (h.indep_trials p)
    (h.hasLaw_innov p) (h.hasLaw_trials p) (h.indep_innov_trials p)

/-- Mutual independence of the coordinates of `inmaThinVec ε Z p` in a Poisson spread field. -/
theorem IsINMARandomField.iIndepFun_inmaThinVec_coord_poisson_spreadThinMeasure
    (h : IsINMARandomField P β (poissonMeasure μ_ε) (spreadThinMeasure β hβ) ε Z) (p : ℤ × ℤ) :
    iIndepFun (fun ij ω ↦ inmaThinVec ε Z p ω ij) P := by
  simp_rw [inmaThinVec_apply]
  exact iIndepFun.iIndepFun_thinSum_spreadThinMeasure_poissonMeasure (h.indep_trials p)
    (h.hasLaw_innov p) (h.hasLaw_trials p) (h.indep_innov_trials p)

/-- Vanishing nonzero-lag spatial autocovariance in a Poisson spread INMA field
(`(k, l) ≠ (0, 0)`). -/
theorem IsINMARandomField.covariance_inmaField_poisson_spreadThinMeasure
    (h : IsINMARandomField P β (poissonMeasure μ_ε) (spreadThinMeasure β hβ) ε Z)
    (s t : ℤ) {k l : ℤ} (hkl : (k, l) ≠ (0, 0)) :
    cov[fun ω ↦ (inmaField ε Z (s, t) ω : ℝ), fun ω ↦ (inmaField ε Z (s - k, t - l) ω : ℝ); P] =
      0 := by
  rw [h.covariance_inmaField_spreadThinMeasure (memLp_two_natCast_poissonMeasure μ_ε) s t hkl,
    TauCeti.Probability.variance_natCast_poissonMeasure,
    TauCeti.Probability.integral_natCast_poissonMeasure, sub_self, zero_mul]

/-- Vanishing nonzero-lag spatial autocorrelation in a non-degenerate Poisson spread INMA field. -/
theorem IsINMARandomField.inmaAutocorr_poisson_spreadThinMeasure
    (h : IsINMARandomField P β (poissonMeasure μ_ε) (spreadThinMeasure β hβ) ε Z)
    (hμ : 0 < μ_ε) (hβ_pos : 0 < inmaBetaSum β) (s t : ℤ) {k l : ℤ} (hkl : (k, l) ≠ (0, 0)) :
    inmaAutocorr ε Z P (s, t) k l = 0 := by
  rw [h.inmaAutocorr_of_poissonMeasure hμ hβ_pos s t k l]
  simp_rw [h.measureReal_inmaTrialAt_both_one_spreadThinMeasure _ _ _ hkl]; simp

/-- Full-lattice joint i.i.d. Poisson law of `ω ↦ (p ↦ inmaField ε Z p ω)` under the Poisson
spread $\mathrm{INMA}(q_1, q_2)$ model. -/
theorem IsINMARandomField.hasLaw_inmaField_infinitePi_poisson_spreadThinMeasure
    (h : IsINMARandomField P β (poissonMeasure μ_ε) (spreadThinMeasure β hβ) ε Z) :
    HasLaw (fun ω (p : ℤ × ℤ) ↦ inmaField ε Z p ω)
      (Measure.infinitePi fun _ : ℤ × ℤ ↦ poissonMeasure (μ_ε * inmaBetaSumNNReal β)) P := by
  let κ := Fin (q₁ + 1) × Fin (q₂ + 1)
  let r : κ → ℝ≥0 := fun ij ↦ μ_ε * ⟨(β ij : ℝ), (β ij).2.1⟩
  let π : Measure (κ → ℕ) := Measure.pi fun ij : κ ↦ poissonMeasure (r ij)
  have hπ_eq : π = Measure.infinitePi fun ij : κ ↦ poissonMeasure (r ij) :=
    (Measure.infinitePi_eq_pi (μ := fun ij : κ ↦ poissonMeasure (r ij))).symm
  have hY : HasLaw (fun ω (p : ℤ × ℤ) ↦ inmaThinVec ε Z p ω)
      (Measure.infinitePi fun _ : ℤ × ℤ ↦
        Measure.infinitePi fun ij : κ ↦ poissonMeasure (r ij)) P :=
    hπ_eq ▸ h.iIndepFun_inmaThinVec.hasLaw_infinitePi
      h.hasLaw_inmaThinVec_poisson_spreadThinMeasure
      (aemeasurable_pi_iff.mpr fun p ↦
        (h.hasLaw_inmaThinVec_poisson_spreadThinMeasure p).aemeasurable)
  have h₁ := HasLaw.comp ⟨(MeasurableEquiv.curry (ℤ × ℤ) κ ℕ).symm.measurable.aemeasurable,
    Measure.infinitePi_map_curry_symm (fun (_ : ℤ × ℤ) (ij : κ) ↦ poissonMeasure (r ij))⟩ hY
  let sh : (ℤ × ℤ) × κ → (ℤ × ℤ) × κ :=
    fun q ↦ ((q.1.1 - (q.2.1 : ℤ), q.1.2 - (q.2.2 : ℤ)), q.2)
  have hsh_inj : Function.Injective sh := by
    rintro ⟨⟨s₁, t₁⟩, ij₁⟩ ⟨⟨s₂, t₂⟩, ij₂⟩ hq
    simp only [sh, Prod.mk.injEq] at hq; rcases hq with ⟨⟨_, _⟩, rfl⟩; ext <;> dsimp <;> omega
  have h₂ := HasLaw.comp ⟨(measurable_pi_iff.mpr fun q ↦ measurable_pi_apply (sh q)).aemeasurable,
    Measure.map_infinitePi_infinitePi_of_inj
      (P := fun q : (ℤ × ℤ) × κ ↦ poissonMeasure (r q.2)) hsh_inj⟩ h₁
  have h₃ := HasLaw.comp ⟨(MeasurableEquiv.curry (ℤ × ℤ) κ ℕ).measurable.aemeasurable,
    Measure.infinitePi_map_curry (fun (_ : ℤ × ℤ) (ij : κ) ↦ poissonMeasure (r ij))⟩ h₂
  let sumCoord : (κ → ℕ) → ℕ := fun v ↦ ∑ ij : κ, v ij
  have hm_sum : Measurable sumCoord :=
    Finset.measurable_sum Finset.univ fun ij _ ↦ measurable_pi_apply ij
  have hrate : ∑ ij : κ, r ij = μ_ε * inmaBetaSumNNReal β := by
    dsimp [r, κ]; rw [Fintype.sum_prod_type, inmaBetaSumNNReal_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
  have hmap_sum :
      (Measure.infinitePi fun _ : ℤ × ℤ ↦ Measure.infinitePi fun ij : κ ↦ poissonMeasure (r ij)).map
        (fun z p ↦ sumCoord (z p)) =
      Measure.infinitePi fun _ : ℤ × ℤ ↦ poissonMeasure (μ_ε * inmaBetaSumNNReal β) := by
    rw [Measure.infinitePi_map_pi _ fun _ ↦ hm_sum]
    simp_rw [← hπ_eq]; dsimp only [π, sumCoord]
    simp_rw [TauCeti.Probability.map_sum_pi_poissonMeasure, hrate]
  have hm_proj : Measurable (fun (z : (ℤ × ℤ) → κ → ℕ) (p : ℤ × ℤ) ↦ sumCoord (z p)) :=
    measurable_pi_iff.mpr fun p ↦ hm_sum.comp (measurable_pi_apply p)
  have h₄ := HasLaw.comp ⟨hm_proj.aemeasurable, hmap_sum⟩ h₃
  have hfun : ((fun z (p : ℤ × ℤ) ↦ sumCoord (z p)) ∘ ⇑(MeasurableEquiv.curry (ℤ × ℤ) κ ℕ) ∘
      (fun f q ↦ f (sh q)) ∘ ⇑(MeasurableEquiv.curry (ℤ × ℤ) κ ℕ).symm ∘
        fun ω (p : ℤ × ℤ) ↦ inmaThinVec ε Z p ω) =
      fun ω (p : ℤ × ℤ) ↦ inmaField ε Z p ω := by
    ext ω p
    simp only [sumCoord, sh, Function.comp_apply, MeasurableEquiv.curry_apply,
      MeasurableEquiv.curry_symm_apply, Function.uncurry_apply_pair]
    rw [Fintype.sum_prod_type, inmaField_apply]
  rwa [hfun] at h₄

/-- Mutual independence of `inmaField ε Z` across all lattice sites `p ∈ ℤ × ℤ` under the Poisson
spread $\mathrm{INMA}(q_1, q_2)$ model. -/
theorem IsINMARandomField.iIndepFun_inmaField_poisson_spreadThinMeasure
    (h : IsINMARandomField P β (poissonMeasure μ_ε) (spreadThinMeasure β hβ) ε Z) :
    iIndepFun (inmaField ε Z) P := by
  have := h.isProbabilityMeasure
  exact (iIndepFun_iff_hasLaw_Pi_infinitePi h.hasLaw_inmaField_poissonMeasure
    (aemeasurable_pi_iff.mpr h.aemeasurable_inmaField)).mpr
    h.hasLaw_inmaField_infinitePi_poisson_spreadThinMeasure

/-- Pairwise spatial independence between `inmaField ε Z (s, t)` and
`inmaField ε Z (s - k, t - l)` at every nonzero lag `(k, l) ≠ (0, 0)` in a Poisson spread field. -/
theorem IsINMARandomField.indepFun_lag_inmaField_poisson_spreadThinMeasure
    (h : IsINMARandomField P β (poissonMeasure μ_ε) (spreadThinMeasure β hβ) ε Z)
    (s t : ℤ) {k l : ℤ} (hkl : (k, l) ≠ (0, 0)) :
    IndepFun (inmaField ε Z (s, t)) (inmaField ε Z (s - k, t - l)) P :=
  h.iIndepFun_inmaField_poisson_spreadThinMeasure.indepFun fun heq ↦ hkl <| by
    simp only [Prod.mk.injEq] at heq; ext <;> dsimp <;> omega

end AbstractSpreadModel

end SpreadModel

/-! ### Non-degenerate intended-domain joint satisfiability witnesses -/

section IntendedDomainWitnesses

/-- Strict interior thinning parameter $\beta_{i,j} = 1 / 5 \in (0, 1)$ on `Fin 2 × Fin 2` whose
coordinates sum to $4 / 5 \le 1$. -/
def witnessBeta : Fin 2 × Fin 2 → unitInterval := fun _ ↦ ⟨1 / 5, by norm_num, by norm_num⟩

/-- Unfolded definition of `witnessBeta`. -/
theorem witnessBeta_def : witnessBeta = fun _ ↦ ⟨1 / 5, by norm_num, by norm_num⟩ := (rfl)

@[simp, grind =]
theorem coe_witnessBeta (ij : Fin 2 × Fin 2) : (witnessBeta ij : ℝ) = 1 / 5 := (rfl)

/-- Total thinning weight `inmaBetaSum witnessBeta = 4 / 5`. -/
@[simp]
theorem inmaBetaSum_witnessBeta : inmaBetaSum witnessBeta = 4 / 5 := by
  rw [inmaBetaSum_def, Fin.sum_univ_two]; simp; norm_num

/-- Coordinate sum bound `∑ ij, (witnessBeta ij : ℝ) ≤ 1`. -/
theorem sum_witnessBeta_le_one : ∑ ij : Fin 2 × Fin 2, (witnessBeta ij : ℝ) ≤ 1 := by
  rw [sum_coe_beta_eq_inmaBetaSum, inmaBetaSum_witnessBeta]; norm_num

/-- Canonical order-$(1, 1)$ Poisson independence-model field measure ($\mu_\varepsilon = 1$,
$\beta_{i,j} = 1 / 5$). -/
def indepWitnessMeasure : Measure ((ℤ × ℤ) → ℕ × (ℕ → Fin 2 × Fin 2 → ℕ)) :=
  inmaSampleMeasure (poissonMeasure 1) (indepThinMeasure witnessBeta)

/-- Unfolded definition of `indepWitnessMeasure`. -/
theorem indepWitnessMeasure_def :
    indepWitnessMeasure = inmaSampleMeasure (poissonMeasure 1) (indepThinMeasure witnessBeta) :=
  (rfl)

/-- Canonical order-$(1, 1)$ Poisson spread-model field measure ($\mu_\varepsilon = 1$,
$\beta_{i,j} = 1 / 5$). -/
def spreadWitnessMeasure : Measure ((ℤ × ℤ) → ℕ × (ℕ → Fin 2 × Fin 2 → ℕ)) :=
  inmaSampleMeasure (poissonMeasure 1) (spreadThinMeasure witnessBeta sum_witnessBeta_le_one)

/-- Unfolded definition of `spreadWitnessMeasure`. -/
theorem spreadWitnessMeasure_def :
    spreadWitnessMeasure =
      inmaSampleMeasure (poissonMeasure 1) (spreadThinMeasure witnessBeta sum_witnessBeta_le_one) :=
  (rfl)

/-- Non-degenerate intended-domain satisfiability witness for the order-$(1, 1)$ Poisson
independence model, with nontrivial first-lag autocorrelation $\rho(1, 0) = 1 / 10 \in (0, 1)$. -/
theorem indepModel_intendedDomain_witness :
    IsINMARandomField indepWitnessMeasure witnessBeta (poissonMeasure 1)
      (indepThinMeasure witnessBeta) inmaSampleInnov inmaSampleTrials ∧
    IsIndepThinningModel (indepThinMeasure witnessBeta) witnessBeta ∧
    Integrable (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure 1) ∧
    MemLp (fun n : ℕ ↦ (n : ℝ)) 2 (poissonMeasure 1) ∧
    (1 : ℕ) + 1 ≥ 1 ∧ (0 : ℝ≥0) < 1 ∧
    inmaBetaSum witnessBeta = 4 / 5 ∧ 0 < inmaBetaSum witnessBeta ∧
    (∀ ij : Fin 2 × Fin 2, 0 < (witnessBeta ij : ℝ) ∧ (witnessBeta ij : ℝ) < 1) ∧
    inmaAutocorr inmaSampleInnov inmaSampleTrials indepWitnessMeasure (0, 0) 1 0 = 1 / 10 := by
  have hfield : IsINMARandomField indepWitnessMeasure witnessBeta (poissonMeasure 1)
      (indepThinMeasure witnessBeta) inmaSampleInnov inmaSampleTrials := by
    rw [indepWitnessMeasure_def]; exact isINMARandomField_indepThinMeasure witnessBeta _
  have hMem := memLp_two_natCast_poissonMeasure 1
  refine ⟨hfield, isIndepThinningModel_indepThinMeasure witnessBeta,
    hMem.integrable one_le_two, hMem, by omega, zero_lt_one, inmaBetaSum_witnessBeta,
    by simp, fun _ ↦ by simp; norm_num, ?_⟩
  rw [hfield.inmaAutocorr_poisson_of_isIndepThinningModel
      (isIndepThinningModel_indepThinMeasure witnessBeta) zero_lt_one (by simp) 0 0 (by decide),
    inmaBetaSum_witnessBeta]
  simp only [Nat.cast_one]
  have hIcc₁ : Finset.Icc (1 : ℤ) 1 = {1} := rfl
  have hIcc₂ : Finset.Icc (0 : ℤ) 1 = {0, 1} := rfl
  rw [hIcc₁, hIcc₂, Finset.sum_singleton, Finset.sum_pair (by decide : (0 : ℤ) ≠ 1)]
  have h10 := inmaBetaAt_coe witnessBeta 1 0
  have h00 := inmaBetaAt_coe witnessBeta 0 0
  have h11 := inmaBetaAt_coe witnessBeta 1 1
  have h01 := inmaBetaAt_coe witnessBeta 0 1
  dsimp at h10 h00 h11 h01; simp only [sub_self, sub_zero, h10, h00, h11, h01, coe_witnessBeta]
  norm_num

/-- Non-degenerate intended-domain satisfiability witness for the order-$(1, 1)$ Poisson
multinomial spread model, with full-lattice mutual independence and common $\mathrm{Poi}(4 / 5)$
marginal laws. -/
theorem spreadModel_intendedDomain_witness :
    IsINMARandomField spreadWitnessMeasure witnessBeta (poissonMeasure 1)
      (spreadThinMeasure witnessBeta sum_witnessBeta_le_one) inmaSampleInnov inmaSampleTrials ∧
    Integrable (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure 1) ∧
    MemLp (fun n : ℕ ↦ (n : ℝ)) 2 (poissonMeasure 1) ∧
    (1 : ℕ) + 1 ≥ 1 ∧ (0 : ℝ≥0) < 1 ∧
    ∑ ij : Fin 2 × Fin 2, (witnessBeta ij : ℝ) = 4 / 5 ∧
    ∑ ij : Fin 2 × Fin 2, (witnessBeta ij : ℝ) ≤ 1 ∧ 0 < inmaBetaSum witnessBeta ∧
    (∀ ij : Fin 2 × Fin 2, 0 < (witnessBeta ij : ℝ) ∧ (witnessBeta ij : ℝ) < 1) ∧
    iIndepFun (inmaField inmaSampleInnov inmaSampleTrials) spreadWitnessMeasure ∧
    ∀ p : ℤ × ℤ,
      HasLaw (inmaField inmaSampleInnov inmaSampleTrials p)
        (poissonMeasure (inmaBetaSumNNReal witnessBeta)) spreadWitnessMeasure := by
  have hfield : IsINMARandomField spreadWitnessMeasure witnessBeta (poissonMeasure 1)
      (spreadThinMeasure witnessBeta sum_witnessBeta_le_one) inmaSampleInnov inmaSampleTrials := by
    rw [spreadWitnessMeasure_def]
    exact isINMARandomField_spreadThinMeasure witnessBeta sum_witnessBeta_le_one (poissonMeasure 1)
  have hMem := memLp_two_natCast_poissonMeasure 1
  refine ⟨hfield, hMem.integrable one_le_two, hMem, by omega, zero_lt_one, ?_,
    sum_witnessBeta_le_one, by simp, fun _ ↦ by simp; norm_num,
    hfield.iIndepFun_inmaField_poisson_spreadThinMeasure, fun p ↦ ?_⟩
  · rw [sum_coe_beta_eq_inmaBetaSum, inmaBetaSum_witnessBeta]
  · simpa only [one_mul] using hfield.hasLaw_inmaField_poissonMeasure p

end IntendedDomainWitnesses

end Papers.arxiv_2604_13779
