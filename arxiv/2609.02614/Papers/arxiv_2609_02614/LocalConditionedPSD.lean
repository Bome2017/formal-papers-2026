module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mickaël D. Chekroun, Valerio Lucarini,
   "Ruelle--Pollicott Theory for Metastable Systems: A Unified Framework for Tipping
   Transitions", arXiv:2609.02614 (v1), https://arxiv.org/abs/2609.02614. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_02614.FrequencyCorrelation
public import Papers.arxiv_2609_02614.MetastableDoob
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Local Critical RP Block, Conditioned Residue Ladders, and Lorentzian PSD

Formalizes the conditioned local RP block, response and correlation residue ladders, and Lorentzian
power spectral density reduction of Section 5.2 (Eqs. 88--94) of Chekroun and Lucarini
(`arXiv:2609.02614v1`):

1. `localCriticalNilp_eq` (Eq. 89): `N_{loc} f = (K^Q - λ_{loc} I) Π_{loc} f`.
2. `localConditionedGap_eq_neg_re_resonance` (Eqs. 88, 90): `Δ_{loc} = -Re(λ_{loc}) > 0`.
3. `localResponseResidue`, `localResponse_rp_expansion` (Eqs. 91--92): local linear-response RP
   expansion isolating the critical block `j₀` on `L²(doobInvariantMeasure ν h)`.
4. `localAutocorr`, `localCorrResidue`, `localConditionedAutocorr_rp_expansion`,
   `localConditionedPSD`, `localConditionedPSD_lorentzian_of_singleBlock`, and
   `localConditionedPSD_lorentzian_of_singleBlock_gap` (Eqs. 93--94).

All statements and proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2609_02614

section LocalCriticalBlockAndLorentzianPSD

variable {E : Type*} [MeasurableSpace E]

/-- **Local critical RP block nilpotent equation (Eq. 89, `\label{eq:local_critical_RP_block}`)**:
for block `j₀` of `Wloc` on `L²(μ_Q)`, `N_{loc} f = (K^Q - λ_{loc} I) Π_{loc} f`. -/
theorem localCriticalNilp_eq {ν : Measure E} {h : E → ℝ≥0∞}
    [IsProbabilityMeasure (doobInvariantMeasure ν h)]
    (Wloc : RPWindow E (doobInvariantMeasure ν h)) (j₀ : Fin Wloc.numBlocks)
    (f : Lp ℂ 2 (doobInvariantMeasure ν h))
    (hmem : Wloc.proj j₀ f ∈ Wloc.generator.domain := by
      rw [Wloc.proj_def]
      exact LinearPMap.pointRieszProjection_mem_domain
        (Wloc.isFinitePole_generator j₀).isIsolated f) :
    Wloc.nilp j₀ f =
      Wloc.generator ⟨Wloc.proj j₀ f, hmem⟩ - Wloc.resonance j₀ • Wloc.proj j₀ f := by
  have hiso := (Wloc.isFinitePole_generator j₀).isIsolated
  have happ := Wloc.generator.apply_pointRieszProjection_eq_smul_add_nilpotent hiso f
  have hproj : Wloc.proj j₀ f = Wloc.generator.pointRieszProjection (Wloc.resonance j₀) f :=
    congrArg (fun T : Lp ℂ 2 _ →L[ℂ] Lp ℂ 2 _ ↦ T f) (Wloc.proj_def j₀)
  have hnilp : Wloc.nilp j₀ f = Wloc.generator.pointRieszNilpotent (Wloc.resonance j₀) f :=
    congrArg (fun T : Lp ℂ 2 _ →L[ℂ] Lp ℂ 2 _ ↦ T f) (Wloc.nilp_def j₀)
  have hsub : (⟨Wloc.proj j₀ f, hmem⟩ : Wloc.generator.domain) =
      ⟨Wloc.generator.pointRieszProjection (Wloc.resonance j₀) f,
        LinearPMap.pointRieszProjection_mem_domain hiso f⟩ := Subtype.ext hproj
  rw [hsub, happ, ← hproj, ← hnilp]
  abel

/-- **Local conditioned spectral gap equals `-Re(λ_{loc})` (Eqs. 88, 90)**:
when `Wloc.resonance j₀ = lam1 - lam0`, `localConditionedGap lam0 lam1 = -(Wloc.resonance j₀).re`
and is strictly positive (`0 < -(Wloc.resonance j₀).re`). -/
theorem localConditionedGap_eq_neg_re_resonance {ν : Measure E} {h : E → ℝ≥0∞}
    [IsProbabilityMeasure (doobInvariantMeasure ν h)]
    (Wloc : RPWindow E (doobInvariantMeasure ν h)) (j₀ : Fin Wloc.numBlocks) {lam0 lam1 : ℂ}
    (hres : Wloc.resonance j₀ = lam1 - lam0) :
    localConditionedGap lam0 lam1 = -(Wloc.resonance j₀).re ∧ 0 < -(Wloc.resonance j₀).re := by
  rw [localConditionedGap_def, hres]
  exact ⟨rfl, by rw [← hres]; linarith [Wloc.resonance_re_lt_zero j₀]⟩

/-- **Local response residue ladder (Eqs. 91--92, `\label{eq:local_response_residue_ladder}`)**:
`ℛ_{loc,k}^f = μ^Q(B_{loc} (N_{loc})^k Π_{loc} f_c)`. -/
def localResponseResidue {μQ : Measure E} [IsProbabilityMeasure μQ] (Wloc : RPWindow E μQ)
    (B : Lp ℂ 2 μQ →ₗ.[ℂ] Lp ℂ 2 μQ) (f : Lp ℂ 2 μQ) (j : Fin Wloc.numBlocks) (k : ℕ)
    (hm : (Wloc.nilp j ^ k * Wloc.proj j) (centeredObs μQ f) ∈ B.domain) : ℂ :=
  rpResponseResidue Wloc B f j k hm

theorem localResponseResidue_def {μQ : Measure E} [IsProbabilityMeasure μQ] (Wloc : RPWindow E μQ)
    (B : Lp ℂ 2 μQ →ₗ.[ℂ] Lp ℂ 2 μQ) (f : Lp ℂ 2 μQ) (j : Fin Wloc.numBlocks) (k : ℕ)
    (hm : (Wloc.nilp j ^ k * Wloc.proj j) (centeredObs μQ f) ∈ B.domain) :
    localResponseResidue Wloc B f j k hm = rpResponseResidue Wloc B f j k hm := by
  rw [localResponseResidue]

/-- **Local linear-response RP expansion isolating the local critical block `j₀` (Eqs. 91--92)**:
`d/dε μ_ε^Q(f)|_{ε=0} = ∑_{k < m_{j₀}} ℛ_{loc,k}^f / (-λ_{j₀})^{k+1} + ∑_{j ≠ j₀} ...
- ℒ_B(ℛ_N^{(0)} f^c)`. -/
theorem localResponse_rp_expansion {ν : Measure E} {h : E → ℝ≥0∞}
    [IsProbabilityMeasure (doobInvariantMeasure ν h)]
    {Wloc : RPWindow E (doobInvariantMeasure ν h)}
    (P : PerturbedInvariantCurve Wloc) (hdom : Wloc.generator.domain ≤ P.pertOp.domain)
    (f : Lp ℂ 2 (doobInvariantMeasure ν h)) (huf : Wloc.poissonCorrector f ∈ P.core)
    (j₀ : Fin Wloc.numBlocks) :
    let μQ := doobInvariantMeasure ν h
    HasDerivAt (fun ε : ℝ ↦ ∫ x, (f : E → ℂ) x ∂(P.measure ε))
      ((∑ k ∈ Finset.range (Wloc.order j₀),
          ((1 : ℂ) / (-Wloc.resonance j₀) ^ (k + 1)) *
            localResponseResidue Wloc P.pertOp f j₀ k
              (hdom (Wloc.nilp_pow_mul_proj_mem_domain (centeredObs μQ f) j₀ k))) +
        (∑ j ∈ Finset.univ.erase j₀, ∑ k ∈ Finset.range (Wloc.order j),
          ((1 : ℂ) / (-Wloc.resonance j) ^ (k + 1)) *
            localResponseResidue Wloc P.pertOp f j k
              (hdom (Wloc.nilp_pow_mul_proj_mem_domain (centeredObs μQ f) j k))) -
        perturbationFunctional μQ P.pertOp
          (Wloc.poissonRemainder (centeredObs μQ f))
          (hdom (Wloc.poissonRemainder_centeredObs_mem_domain f))) 0 := by
  intro μQ
  have hd := (P.hasDerivAt_integral f).congr_deriv
    ((P.hasDerivAt_integral f).deriv.symm.trans (P.deriv_integral_eq_rp_sensitivity hdom huf))
  have hsum : (∑ j : Fin Wloc.numBlocks, ∑ k ∈ Finset.range (Wloc.order j),
      ((1 : ℂ) / (-Wloc.resonance j) ^ (k + 1)) * rpResponseResidue Wloc P.pertOp f j k
        (hdom (Wloc.nilp_pow_mul_proj_mem_domain (centeredObs μQ f) j k))) =
      (∑ k ∈ Finset.range (Wloc.order j₀),
        ((1 : ℂ) / (-Wloc.resonance j₀) ^ (k + 1)) *
          localResponseResidue Wloc P.pertOp f j₀ k
            (hdom (Wloc.nilp_pow_mul_proj_mem_domain (centeredObs μQ f) j₀ k))) +
      (∑ j ∈ Finset.univ.erase j₀, ∑ k ∈ Finset.range (Wloc.order j),
        ((1 : ℂ) / (-Wloc.resonance j) ^ (k + 1)) *
          localResponseResidue Wloc P.pertOp f j k
            (hdom (Wloc.nilp_pow_mul_proj_mem_domain (centeredObs μQ f) j k))) := by
    simp only [localResponseResidue_def]
    exact (Finset.add_sum_erase Finset.univ (fun j ↦ ∑ k ∈ Finset.range (Wloc.order j),
      ((1 : ℂ) / (-Wloc.resonance j) ^ (k + 1)) * rpResponseResidue Wloc P.pertOp f j k
        (hdom (Wloc.nilp_pow_mul_proj_mem_domain (centeredObs μQ f) j k)))
      (Finset.mem_univ j₀)).symm
  rwa [hsum] at hd

/-- **Local conditioned autocorrelation (`\label{eq:local_conditioned_correlation}`)** on `μ^Q`. -/
def localAutocorr {μQ : Measure E} [IsProbabilityMeasure μQ] (Wloc : RPWindow E μQ)
    (f : Lp ℂ 2 μQ) (t : ℝ) : ℂ :=
  autocorrRP Wloc f t

theorem localAutocorr_def {μQ : Measure E} [IsProbabilityMeasure μQ] (Wloc : RPWindow E μQ)
    (f : Lp ℂ 2 μQ) (t : ℝ) :
    localAutocorr Wloc f t = autocorrRP Wloc f t := by
  rw [localAutocorr]

/-- **Local correlation residue ladder (`\label{eq:local_correlation_residue_defined}`)**:
`𝒜_{loc,k}^f = μ^Q(f^c (N_{loc})^k Π_{loc} f^c)`. -/
def localCorrResidue {μQ : Measure E} [IsProbabilityMeasure μQ] (Wloc : RPWindow E μQ)
    (f : Lp ℂ 2 μQ) (j : Fin Wloc.numBlocks) (k : ℕ) : ℂ :=
  corrResidue Wloc f j k

theorem localCorrResidue_def {μQ : Measure E} [IsProbabilityMeasure μQ] (Wloc : RPWindow E μQ)
    (f : Lp ℂ 2 μQ) (j : Fin Wloc.numBlocks) (k : ℕ) :
    localCorrResidue Wloc f j k = corrResidue Wloc f j k := by
  rw [localCorrResidue]

/-- **Local conditioned autocorrelation RP expansion (Eq. 93)**:
isolates the local critical block `j₀` plus remaining blocks and `Wloc.remainderOp`. -/
theorem localConditionedAutocorr_rp_expansion {ν : Measure E} {h : E → ℝ≥0∞}
    [IsProbabilityMeasure (doobInvariantMeasure ν h)]
    (Wloc : RPWindow E (doobInvariantMeasure ν h)) (f : Lp ℂ 2 (doobInvariantMeasure ν h))
    (j₀ : Fin Wloc.numBlocks) (t : ℝ) :
    localAutocorr Wloc f t =
      (Complex.exp (Wloc.resonance j₀ * (t : ℂ)) * ∑ k ∈ Finset.range (Wloc.order j₀),
        ((t : ℂ) ^ k / (Nat.factorial k : ℂ)) * localCorrResidue Wloc f j₀ k) +
      (∑ j ∈ Finset.univ.erase j₀, Complex.exp (Wloc.resonance j * (t : ℂ)) *
        ∑ k ∈ Finset.range (Wloc.order j),
          ((t : ℂ) ^ k / (Nat.factorial k : ℂ)) * localCorrResidue Wloc f j k) +
      pairL2 (doobInvariantMeasure ν h) (centeredObs (doobInvariantMeasure ν h) f)
        (Wloc.remainderOp t (centeredObs (doobInvariantMeasure ν h) f)) := by
  rw [localAutocorr_def, autocorrRP_rp_expansion]
  simp only [localCorrResidue_def]
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ Complex.exp (Wloc.resonance j * (t : ℂ)) *
    ∑ k ∈ Finset.range (Wloc.order j),
      ((t : ℂ) ^ k / (Nat.factorial k : ℂ)) * corrResidue Wloc f j k) (Finset.mem_univ j₀)]

/-- **Local conditioned power spectral density (Eq. 93, `\label{eq:local_conditioned_PSD}`)**:
`S_{loc}^{f}(ω) = ∫_{-∞}^{∞} e^{-iω t} C_{loc}^f(|t|) dt`. -/
def localConditionedPSD {μQ : Measure E} [IsProbabilityMeasure μQ] (Wloc : RPWindow E μQ)
    (f : Lp ℂ 2 μQ) (ω : ℝ) : ℂ :=
  ∫ t : ℝ, Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) * localAutocorr Wloc f |t|

theorem localConditionedPSD_def {μQ : Measure E} [IsProbabilityMeasure μQ] (Wloc : RPWindow E μQ)
    (f : Lp ℂ 2 μQ) (ω : ℝ) :
    localConditionedPSD Wloc f ω =
      ∫ t : ℝ, Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) * localAutocorr Wloc f |t| := by
  rw [localConditionedPSD]

private lemma continuous_sum_range_lp {μQ : Measure E} (m : ℕ) (g : ℕ → ℝ → Lp ℂ 2 μQ)
    (hg : ∀ k, Continuous (g k)) : Continuous (fun t : ℝ ↦ ∑ k ∈ Finset.range m, g k t) := by
  induction m with
  | zero => simpa using continuous_const
  | succ m ih =>
    simp_rw [Finset.sum_range_succ]
    exact ih.add (hg m)

private lemma continuous_sum_fin_lp {μQ : Measure E} (n : ℕ) (g : Fin n → ℝ → Lp ℂ 2 μQ)
    (hg : ∀ j, Continuous (g j)) : Continuous (fun t : ℝ ↦ ∑ j : Fin n, g j t) := by
  induction n with
  | zero => simpa using continuous_const
  | succ m ih =>
    simp_rw [Fin.sum_univ_succ]
    exact (hg 0).add (ih (fun j ↦ g j.succ) fun j ↦ hg j.succ)

private lemma integrable_psd_remainder {μQ : Measure E} [IsProbabilityMeasure μQ]
    (Wloc : RPWindow E μQ) (f : Lp ℂ 2 μQ) (ω : ℝ) :
    Integrable (fun t : ℝ ↦ Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) *
      pairL2 μQ (centeredObs μQ f) (Wloc.remainderOp |t| (centeredObs μQ f))) := by
  have hint0 : Integrable (fun t : ℝ ↦
      Complex.exp ((-ω : ℝ) * (t : ℂ) * Complex.I) * (Real.exp (-(Wloc.remRate * |t|)) : ℂ)) :=
    TauCeti.integrable_exp_mul_I_mul_exp_neg_mul_abs Wloc.remRate_pos (-ω)
  have hint_norm : Integrable (fun t : ℝ ↦
      (Wloc.remConst * ‖centeredObs μQ f‖ ^ 2) * Real.exp (-Wloc.remRate * |t|)) := by
    refine ((hint0.norm).const_mul (Wloc.remConst * ‖centeredObs μQ f‖ ^ 2)).congr
      (ae_of_all _ fun t ↦ ?_)
    dsimp only
    rw [norm_mul, Complex.norm_exp,
      show ((-ω : ℝ) * (t : ℂ) * Complex.I).re = 0 by simp [Complex.mul_re],
      Real.exp_zero, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, neg_mul]
  have hae : AEStronglyMeasurable (fun t : ℝ ↦ Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) *
      pairL2 μQ (centeredObs μQ f) (Wloc.remainderOp |t| (centeredObs μQ f))) volume := by
    have hcont_rem : Continuous (fun t : ℝ ↦
        pairL2 μQ (centeredObs μQ f) (Wloc.remainderOp |t| (centeredObs μQ f))) := by
      have hsub : Continuous (fun t : ℝ ↦ Wloc.op |t|.toNNReal (centeredObs μQ f) -
          centeringProj μQ (centeredObs μQ f) -
          ∑ j : Fin Wloc.numBlocks, rpBlockExp Wloc.generator (Wloc.resonance j) (Wloc.order j)
            ((|t| : ℝ) : ℂ) (centeredObs μQ f)) := by
        have hop : Continuous (fun t : ℝ ↦ Wloc.op |t|.toNNReal (centeredObs μQ f)) := by
          have hs := (Wloc.semigroup.continuous_realOperator_apply (centeredObs μQ f)).comp
            continuous_abs
          refine hs.congr fun t ↦ ?_
          dsimp only [Function.comp_apply]
          rw [RPWindow.op_def,
            TauCeti.Semigroups.StronglyContinuousSemigroup.complexLinearOperator_apply,
            TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def]
        have hblk : Continuous (fun t : ℝ ↦ ∑ j : Fin Wloc.numBlocks,
            rpBlockExp Wloc.generator (Wloc.resonance j) (Wloc.order j) ((|t| : ℝ) : ℂ)
              (centeredObs μQ f)) :=
          continuous_sum_fin_lp Wloc.numBlocks (fun j t ↦ rpBlockExp Wloc.generator
              (Wloc.resonance j) (Wloc.order j) ((|t| : ℝ) : ℂ) (centeredObs μQ f)) fun j ↦ by
            simp only [rpBlockExp_def, _root_.smul_apply, _root_.sum_apply]
            exact (Complex.continuous_exp.comp
              (continuous_const.mul (Complex.continuous_ofReal.comp continuous_abs))).smul
              (continuous_sum_range_lp (Wloc.order j) (fun k t ↦
                ((((|t| : ℝ) : ℂ) ^ k / (Nat.factorial k : ℂ)) •
                  (Wloc.generator.pointRieszNilpotent (Wloc.resonance j) ^ k *
                    Wloc.generator.pointRieszProjection (Wloc.resonance j)))
                  (centeredObs μQ f)) fun k ↦ by
                simp only [_root_.smul_apply]
                exact (((Complex.continuous_ofReal.comp continuous_abs).pow k).div_const _).smul
                  continuous_const)
        exact ((hop.sub continuous_const).sub hblk)
      have hcon : (fun t : ℝ ↦ pairL2 μQ (centeredObs μQ f)
          (Wloc.remainderOp |t| (centeredObs μQ f))) = fun t ↦
          pairL2BL μQ (centeredObs μQ f) (Wloc.op |t|.toNNReal (centeredObs μQ f) -
            centeringProj μQ (centeredObs μQ f) - ∑ j : Fin Wloc.numBlocks,
            rpBlockExp Wloc.generator (Wloc.resonance j) (Wloc.order j) ((|t| : ℝ) : ℂ)
              (centeredObs μQ f)) := funext fun t ↦ by
        rw [pairL2BL_apply, Wloc.remainderOp_def, Real.toNNReal_of_nonneg (abs_nonneg t),
          _root_.sub_apply, _root_.sub_apply, _root_.sum_apply]
      rw [hcon]
      exact (pairL2BL μQ (centeredObs μQ f)).continuous.comp hsub
    exact ((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).mul hcont_rem).aestronglyMeasurable
  refine hint_norm.mono' hae (ae_of_all _ fun t ↦ ?_)
  rw [norm_mul, Complex.norm_exp,
    show (-Complex.I * (ω : ℂ) * (t : ℂ)).re = 0 by simp [Complex.mul_re],
    Real.exp_zero, one_mul]
  exact norm_autocorrRP_rem_le Wloc f (abs_nonneg t)

/-- **Local conditioned Lorentzian PSD reduction (Eqs. 93--94,
`\label{eq:local_conditioned_PSD_lorentzian}`)**:
for a single real semisimple local critical block `j₀` (`Wloc.numBlocks = 1`, `Wloc.order j₀ = 1`,
`Im λ_{j₀} = 0`) with gap `Δ = -Re λ_{j₀} > 0`, `S_{loc}^f(ω)` equals the Lorentzian peak
`𝒜_{loc,0}^f * 2Δ / (Δ² + ω²)` plus an explicitly bounded remainder integral of norm
`≤ 2 M_N ‖f^c‖² / ε_N`. -/
theorem localConditionedPSD_lorentzian_of_singleBlock {ν : Measure E} {h : E → ℝ≥0∞}
    [IsProbabilityMeasure (doobInvariantMeasure ν h)]
    (Wloc : RPWindow E (doobInvariantMeasure ν h))
    (hone : Wloc.numBlocks = 1) (j₀ : Fin Wloc.numBlocks)
    (hord : Wloc.order j₀ = 1) (him : (Wloc.resonance j₀).im = 0)
    (f : Lp ℂ 2 (doobInvariantMeasure ν h)) (ω : ℝ) :
    let μQ := doobInvariantMeasure ν h
    let Δ := -(Wloc.resonance j₀).re
    let remPSD := ∫ t : ℝ, Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) *
      pairL2 μQ (centeredObs μQ f) (Wloc.remainderOp |t| (centeredObs μQ f))
    0 < Δ ∧
    localConditionedPSD Wloc f ω =
      localCorrResidue Wloc f j₀ 0 * (((2 * Δ) / (Δ ^ 2 + ω ^ 2) : ℝ) : ℂ) + remPSD ∧
    ‖remPSD‖ ≤ (2 * Wloc.remConst * ‖centeredObs μQ f‖ ^ 2) / Wloc.remRate := by
  intro μQ Δ remPSD
  have hΔ : 0 < Δ := by dsimp [Δ]; linarith [Wloc.resonance_re_lt_zero j₀]
  refine ⟨hΔ, ?_, ?_⟩
  · have herase : (Finset.univ.erase j₀ : Finset (Fin Wloc.numBlocks)) = ∅ := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.notMem_empty, iff_false,
        not_not]
      exact Fin.ext (by have hj := j.isLt; have hj0 := j₀.isLt; omega)
    have hexp_split : (fun t : ℝ ↦ Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) *
        localAutocorr Wloc f |t|) = fun t : ℝ ↦
        Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) *
          (localCorrResidue Wloc f j₀ 0 * (Real.exp (-Δ * |t|) : ℂ)) +
        Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) *
          pairL2 μQ (centeredObs μQ f) (Wloc.remainderOp |t| (centeredObs μQ f)) := by
      ext t
      rw [localConditionedAutocorr_rp_expansion Wloc f j₀ |t|, herase, Finset.sum_empty,
        add_zero, hord, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, one_mul]
      have hres_re : Wloc.resonance j₀ = ((-Δ : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [Δ, him]
      rw [hres_re, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
      ring
    have hint1 : Integrable (fun t : ℝ ↦ Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) *
        (localCorrResidue Wloc f j₀ 0 * (Real.exp (-Δ * |t|) : ℂ))) := by
      have hint0 := (TauCeti.integrable_exp_mul_I_mul_exp_neg_mul_abs hΔ (-ω)).const_mul
        (localCorrResidue Wloc f j₀ 0)
      refine hint0.congr (ae_of_all _ fun t ↦ ?_)
      dsimp only [Δ]
      rw [neg_mul, Complex.ofReal_neg]
      ring
    have hint2 := integrable_psd_remainder Wloc f ω
    rw [localConditionedPSD_def, hexp_split, MeasureTheory.integral_add hint1 hint2,
      lorentzian_fourier_eq_complex hΔ ω (localCorrResidue Wloc f j₀ 0)]
  · have hnorm_le : ‖remPSD‖ ≤ ∫ t : ℝ,
        (Wloc.remConst * ‖centeredObs μQ f‖ ^ 2) * Real.exp (-Wloc.remRate * |t|) := by
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
      refine MeasureTheory.integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (by
        have hi := (TauCeti.integrable_exp_mul_I_mul_exp_neg_mul_abs Wloc.remRate_pos 0).norm
        exact (hi.const_mul (Wloc.remConst * ‖centeredObs μQ f‖ ^ 2)).congr (ae_of_all _ fun t ↦ by
          dsimp only; rw [norm_mul, Complex.norm_exp,
            show ((0 : ℝ) * (t : ℂ) * Complex.I).re = 0 by simp, Real.exp_zero, one_mul,
            Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, neg_mul])) ?_
      refine ae_of_all _ fun t ↦ ?_
      dsimp only
      rw [norm_mul, Complex.norm_exp,
        show (-Complex.I * (ω : ℂ) * (t : ℂ)).re = 0 by simp [Complex.mul_re],
        Real.exp_zero, one_mul]
      exact norm_autocorrRP_rem_le Wloc f (abs_nonneg t)
    calc ‖remPSD‖
        ≤ ∫ t : ℝ, (Wloc.remConst * ‖centeredObs μQ f‖ ^ 2) * Real.exp (-Wloc.remRate * |t|) :=
          hnorm_le
      _ = (Wloc.remConst * ‖centeredObs μQ f‖ ^ 2) * ∫ t : ℝ, Real.exp (-Wloc.remRate * |t|) :=
          integral_const_mul _ _
      _ = (Wloc.remConst * ‖centeredObs μQ f‖ ^ 2) * (2 / Wloc.remRate) := by
          rw [integral_exp_neg_mul_abs Wloc.remRate_pos]
      _ = (2 * Wloc.remConst * ‖centeredObs μQ f‖ ^ 2) / Wloc.remRate := by ring

/-- Specialization of `localConditionedPSD_lorentzian_of_singleBlock` expressing `Δ` directly as
`localConditionedGap lam0 lam1` (`Wloc.resonance j₀ = lam1 - lam0`). -/
theorem localConditionedPSD_lorentzian_of_singleBlock_gap {ν : Measure E} {h : E → ℝ≥0∞}
    [IsProbabilityMeasure (doobInvariantMeasure ν h)]
    (Wloc : RPWindow E (doobInvariantMeasure ν h))
    (hone : Wloc.numBlocks = 1) (j₀ : Fin Wloc.numBlocks)
    (hord : Wloc.order j₀ = 1) {lam0 lam1 : ℂ}
    (hres : Wloc.resonance j₀ = lam1 - lam0) (him : (lam1 - lam0).im = 0)
    (f : Lp ℂ 2 (doobInvariantMeasure ν h)) (ω : ℝ) :
    let μQ := doobInvariantMeasure ν h
    let Δ := localConditionedGap lam0 lam1
    let remPSD := ∫ t : ℝ, Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) *
      pairL2 μQ (centeredObs μQ f) (Wloc.remainderOp |t| (centeredObs μQ f))
    0 < Δ ∧
    localConditionedPSD Wloc f ω =
      localCorrResidue Wloc f j₀ 0 * (((2 * Δ) / (Δ ^ 2 + ω ^ 2) : ℝ) : ℂ) + remPSD ∧
    ‖remPSD‖ ≤ (2 * Wloc.remConst * ‖centeredObs μQ f‖ ^ 2) / Wloc.remRate := by
  have hmain := localConditionedPSD_lorentzian_of_singleBlock Wloc hone j₀ hord (hres ▸ him) f ω
  rwa [← (localConditionedGap_eq_neg_re_resonance Wloc j₀ hres).1] at hmain

end LocalCriticalBlockAndLorentzianPSD

end Papers.arxiv_2609_02614

end
