module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Romain Azaïs, Benoît Henry, Henri Péchoux,
"Mean squared error reduction of (plug-in) look-ahead estimators for Markov chains",
arXiv:2610.04069 (v1), https://arxiv.org/abs/2610.04069. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv-2610.04069/README.md.
-/

public import Papers.arxiv_2610_04069.BirthDeath.ThresholdAndLimits

/-!
# Birth-and-Death Process: Asymptotic MSE Comparison (Proposition 4.5)

Formalizes Proposition 4.5 (`prop:birth-death-comparison`, `sec-application-birth-death.tex`,
L129–151; `appendix3.tex`, L558–619) for the one-step plug-in look-ahead estimator in the lazy
birth-and-death model on `Fin (L + 1)` in `arXiv:2610.04069v1`:

* **Universal arbitrary-split characterization (`asymptoticMSE_bdPlugIn_eq`)**: exact
  characterization of `asymptoticMSE` of `plugInLookAheadEst` for every split `m : ℕ → ℕ`
  (`m n → ∞`, `0 < m n < n`), yielding both the finite-`(L, ε)` lower bound
  `ENNReal.ofReal ((√V₁ + √G)²) ≤ bdPlugInAMSE L θ ε m` (`bdPlugInAMSE_ge_optimal`), existence of
  the iterated `lim_{L → ∞} lim_{ε → 0⁺}` limit (`tendsto_bdPlugInAMSE_iterated`), and the
  proportional-split formula (`bdPlugInAMSE_eq_of_equiv`).
* **Proposition 4.5 (`prop_4_5_birth_death_comparison`)** and joint non-vacuity witness
  (`prop_4_5_nonvacuous_witness`).
-/

public section

noncomputable section

open Asymptotics Filter Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2610_04069

/-! ### 1. Universal Arbitrary-Split Asymptotic MSE and Double Limits -/

section ArbitrarySplitAMSE

/-- Euclidean-space parameter estimator wrapper `ω ↦ single 0 (bdThetaHat L X r ω)`. -/
def bdThetaHatVec (L : ℕ) {Ω : Type*} (X : ℕ → Ω → Fin (L + 1)) (r : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 (bdThetaHat L X r ω)

theorem bdThetaHatVec_def (L : ℕ) {Ω : Type*} (X : ℕ → Ω → Fin (L + 1)) (r : ℕ) (ω : Ω) :
    bdThetaHatVec L X r ω = EuclideanSpace.single 0 (bdThetaHat L X r ω) := by rfl

/-- Deterministic `ℝ≥0∞`-valued asymptotic MSE of `plugInLookAheadEst` for any split `m`
(`m n → ∞`, `∀ᶠ n, 0 < m n ∧ m n < n`) on the birth-and-death chain `(L, θ, ε)`. -/
def bdPlugInAMSE (L : ℕ) (θ ε : ℝ) (m : ℕ → ℕ) : ℝ≥0∞ :=
  @ite ℝ≥0∞
    (∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n in atTop, δ ≤ (m n : ℝ) / (n : ℝ) ∧ (m n : ℝ) / (n : ℝ) ≤ 1 - δ)
    (Classical.propDecidable _)
    (ENNReal.ofReal (Filter.limsup (fun n : ℕ ↦
      bdTotalVar1 L θ ε / (1 - (m n : ℝ) / (n : ℝ)) +
        bdGradCovTrace L θ ε / ((m n : ℝ) / (n : ℝ))) atTop))
    ⊤

theorem bdPlugInAMSE_def (L : ℕ) (θ ε : ℝ) (m : ℕ → ℕ) :
    bdPlugInAMSE L θ ε m =
      @ite ℝ≥0∞
        (∃ δ : ℝ, 0 < δ ∧
          ∀ᶠ n in atTop, δ ≤ (m n : ℝ) / (n : ℝ) ∧ (m n : ℝ) / (n : ℝ) ≤ 1 - δ)
        (Classical.propDecidable _)
        (ENNReal.ofReal (Filter.limsup (fun n : ℕ ↦
          bdTotalVar1 L θ ε / (1 - (m n : ℝ) / (n : ℝ)) +
            bdGradCovTrace L θ ε / ((m n : ℝ) / (n : ℝ))) atTop))
        ⊤ := by rfl

private lemma isMarkovScheme_bdParamFamily_of_bdKernel {L : ℕ} {θ ε : ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {X : ℕ → Ω → Fin (L + 1)} {Q : Measure Ω}
    [IsMarkovKernel (bdKernel L θ ε)]
    (hX : IsMarkovScheme X (bdPi L θ) (bdKernel L θ ε) Q)
    [IsMarkovKernel (bdParamFamily L ε (EuclideanSpace.single 0 θ))] :
    IsMarkovScheme X (bdPi L θ) (bdParamFamily L ε (EuclideanSpace.single 0 θ)) Q := by
  have heq : bdParamFamily L ε (EuclideanSpace.single 0 θ) = bdKernel L θ ε := by
    rw [bdParamFamily_def, show (EuclideanSpace.single (0 : Fin 1) θ) 0 = θ by simp]
  suffices ∀ (P₀ : Kernel (Fin (L + 1)) (Fin (L + 1))) [IsMarkovKernel P₀],
      P₀ = bdKernel L θ ε → IsMarkovScheme X (bdPi L θ) P₀ Q from
    this (bdParamFamily L ε (EuclideanSpace.single 0 θ)) heq
  rintro P₀ _ rfl
  exact hX

private lemma bdKernel_plugIn_standing_hyps {L : ℕ} (hL : 4 ≤ L) {θ ε : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < 1 / 2) (hε0 : 0 < ε) (hε1 : ε < 1) {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → Fin (L + 1)} {Q : Measure Ω} [IsMarkovKernel (bdKernel L θ ε)]
    (hX : IsMarkovScheme X (bdPi L θ) (bdKernel L θ ε) Q) :
    have : IsProbabilityMeasure (bdPi L θ) := isProbabilityMeasure_bdPi (by omega) hθ0.le hθ1
    have : IsMarkovKernel (bdParamFamily L ε (EuclideanSpace.single 0 θ)) := by
      rw [bdParamFamily_def, show (EuclideanSpace.single (0 : Fin 1) θ) 0 = θ by simp]
      infer_instance
    IsUniformlyErgodic (bdParamFamily L ε (EuclideanSpace.single 0 θ)) (bdPi L θ) ∧
      (bdParamFamily L ε (EuclideanSpace.single 0 θ)).Invariant (bdPi L θ) ∧
      ConditionA (bdParamFamily L ε) bdParamSet (EuclideanSpace.single 0 θ) 1 ∧
      ConditionB (bdParamFamily L ε) (bdPi L θ) bdParamSet (EuclideanSpace.single 0 θ) 1 ∧
      (∀ ϑ ∈ bdParamSet, IsMarkovKernel (bdParamFamily L ε ϑ)) ∧
      (bdParamCov L θ ε).PosSemidef ∧
      gradCovTrace (bdParamFamily L ε) (bdPi L θ) 1 (EuclideanSpace.single 0 θ)
        (bdParamCov L θ ε) ≠ 0 ∧
      0 < ∑' x : Fin (L + 1), asymptoticVarPt (bdParamFamily L ε (EuclideanSpace.single 0 θ))
        (bdPi L θ) 1 x ∧
      0 < ∑' x : Fin (L + 1), asymptoticVarPt (bdParamFamily L ε (EuclideanSpace.single 0 θ))
        (bdPi L θ) 0 x ∧
      (∀ i j : Fin 1, (fun r : ℕ ↦ paramErrCovMatrix (fun ω ↦
        bdThetaHatVec L X r ω - EuclideanSpace.single 0 θ) Q i j -
        (r : ℝ)⁻¹ * bdParamCov L θ ε i j) =o[atTop] fun r : ℕ ↦ (r : ℝ)⁻¹) ∧
      ((fun r : ℕ ↦ ∫ ω, ‖bdThetaHatVec L X r ω - EuclideanSpace.single 0 θ‖ ^ 3 ∂Q) =O[atTop]
        fun r : ℕ ↦ (r : ℝ) ^ (-(3 / 2 : ℝ))) ∧
      (∀ r : ℕ, ∀ ω : Ω, bdThetaHatVec L X r ω ∈ bdParamSet) ∧
      (∀ r : ℕ, Measurable[MeasurableSpace.comap (fun ω (i : Fin r) ↦ X (i.1 + 1) ω)
        inferInstance] (bdThetaHatVec L X r)) ∧
      (∀ r : ℕ, MemLp (fun ω ↦ bdThetaHatVec L X r ω - EuclideanSpace.single 0 θ) 3 Q) := by
  have : IsProbabilityMeasure (bdPi L θ) := isProbabilityMeasure_bdPi (by omega : 2 ≤ L) hθ0.le hθ1
  have hpi_eq := bdPiGeneral_eq_bdPi (by omega : 2 ≤ L) hθ0.le (by linarith) hθ1.ne
  have hfam0 : bdParamFamily L ε (EuclideanSpace.single 0 θ) = bdKernel L θ ε := by
    rw [bdParamFamily_def, show (EuclideanSpace.single (0 : Fin 1) θ) 0 = θ by simp]
  have hue : IsUniformlyErgodic (bdKernel L θ ε) (bdPi L θ) := by
    rw [← hpi_eq]; exact isUniformlyErgodic_bdKernel (by omega) hθ0 (by linarith) hε0 hε1
  have hinv : (bdKernel L θ ε).Invariant (bdPi L θ) := by
    rw [← hpi_eq]
    exact invariant_bdKernel_bdPiGeneral (by omega) hθ0.le (by linarith) hε0.le hε1.le
  have hMarkov : ∀ ϑ ∈ bdParamSet, IsMarkovKernel (bdParamFamily L ε ϑ) := fun ϑ hϑ ↦ by
    rw [mem_bdParamSet_iff] at hϑ
    rw [bdParamFamily_def]; exact isMarkovKernel_bdKernel hϑ.1 hϑ.2 hε0.le hε1.le
  have hpsd : (bdParamCov L θ ε).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x ↦ ?_⟩
    · ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp [bdParamCov_def]
    · simp only [bdParamCov_def, dotProduct, Matrix.mulVec, Matrix.of_apply, Fin.sum_univ_one,
        star_trivial]
      have hvar_nn : 0 ≤ bdParamVar L θ ε := by
        rw [bdParamVar_def]; exact bdParamAsympVar_nonneg (L := L) (by omega) hθ0 hθ1 hε1
      have : (x 0 * (bdParamVar L θ ε * x 0)) = bdParamVar L θ ε * x 0 ^ 2 := by ring
      rw [this]; exact mul_nonneg hvar_nn (sq_nonneg _)
  have hG : gradCovTrace (bdParamFamily L ε) (bdPi L θ) 1 (EuclideanSpace.single 0 θ)
      (bdParamCov L θ ε) ≠ 0 := by
    rw [← bdGradCovTrace_def]
    exact (bdGradCovTrace_pos hL hθ0 hθ1 hε0.le hε1).ne'
  have hV1 : 0 < ∑' x : Fin (L + 1), asymptoticVarPt (bdKernel L θ ε) (bdPi L θ) 1 x := by
    rw [tsum_fintype, ← bdTotalVar1_def]; exact bdTotalVar1_pos (by omega) hθ0 hθ1 hε0 hε1
  have hV0 : 0 < ∑' x : Fin (L + 1), asymptoticVarPt (bdKernel L θ ε) (bdPi L θ) 0 x := by
    rw [tsum_fintype, ← bdTotalVar0_def]; exact bdTotalVar0_pos (by omega) hθ0 hθ1 hε0 hε1
  refine ⟨?_, ?_, conditionA_bdKernel (by omega) hθ0 hθ1 hε0.le hε1.le,
    conditionB_bdKernel (by omega) hθ0 hθ1 hε0.le hε1.le, hMarkov, hpsd, hG, ?_, ?_, ?_, ?_,
    fun r ω ↦ ?_, fun r ↦ ?_, fun r ↦ ?_⟩
  · rwa [hfam0]
  · rwa [hfam0]
  · rwa [hfam0]
  · rwa [hfam0]
  · simpa only [bdThetaHatVec_def, bdParamCov_def, bdParamVar_def] using
      bdThetaHat_cov_sub_isLittleO (by omega) hθ0 hθ1 hε0 hε1 hX
  · simpa only [bdThetaHatVec_def] using bdThetaHat_L3_isBigO (by omega) hθ0 hθ1 hε0 hε1 hX
  · rw [mem_bdParamSet_iff, bdThetaHatVec_def, show (EuclideanSpace.single (0 : Fin 1)
      (bdThetaHat L X r ω)) 0 = bdThetaHat L X r ω by simp]
    exact ⟨bdThetaHat_nonneg L X r ω, bdThetaHat_le_one L X r ω⟩
  · rw [show bdThetaHatVec L X r = (fun ω ↦ EuclideanSpace.single 0 (bdThetaHat L X r ω)) from
      funext fun _ ↦ rfl]
    exact measurable_comap_bdThetaHat L X r
  · simpa only [bdThetaHatVec_def] using memLp_bdThetaHat_sub (by omega) hθ0.le hθ1 hX r

private lemma exists_forall_bounds_of_eventually {u : ℕ → ℝ} {a b : ℝ}
    (h : ∀ᶠ n in atTop, a ≤ u n ∧ u n ≤ b) :
    ∃ A B : ℝ, ∀ n : ℕ, A ≤ u n ∧ u n ≤ B := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  refine ⟨min a ((Finset.range (N + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ u),
    max b ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ u), fun n ↦ ?_⟩
  by_cases hn : N ≤ n
  · exact ⟨(min_le_left _ _).trans (hN n hn).1, (hN n hn).2.trans (le_max_left _ _)⟩
  · have hmem : n ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
    exact ⟨(min_le_right _ _).trans (Finset.inf'_le u hmem),
      (Finset.le_sup' u hmem).trans (le_max_right _ _)⟩

private lemma isBoundedUnder_le_of_forall {u : ℕ → ℝ} {A B : ℝ}
    (h : ∀ n : ℕ, A ≤ u n ∧ u n ≤ B) :
    atTop.IsBoundedUnder (· ≤ ·) u ∧ atTop.IsCoboundedUnder (· ≤ ·) u :=
  ⟨⟨B, Filter.eventually_map.mpr (Eventually.of_forall fun n : ℕ ↦ (h n).2)⟩,
    Filter.isCoboundedUnder_le_of_eventually_le atTop (Eventually.of_forall fun n : ℕ ↦ (h n).1)⟩

private lemma abs_limsup_sub_le {u v : ℕ → ℝ} {C : ℝ} (hC : ∀ᶠ n in atTop, |u n - v n| ≤ C)
    (hu_top : atTop.IsBoundedUnder (· ≤ ·) u) (hu_bot : atTop.IsCoboundedUnder (· ≤ ·) u)
    (hv_top : atTop.IsBoundedUnder (· ≤ ·) v) (hv_bot : atTop.IsCoboundedUnder (· ≤ ·) v) :
    |Filter.limsup u atTop - Filter.limsup v atTop| ≤ C := by
  have h1 : Filter.limsup u atTop ≤ Filter.limsup v atTop + C := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hv_ev := Filter.eventually_lt_of_limsup_lt (lt_add_of_pos_right _ hε) hv_top
    have hu_ev : ∀ᶠ n in atTop, u n ≤ Filter.limsup v atTop + C + ε := by
      filter_upwards [hC, hv_ev] with n hn hvn
      linarith [(abs_le.mp hn).2]
    exact Filter.limsup_le_of_le hu_bot hu_ev
  have h2 : Filter.limsup v atTop ≤ Filter.limsup u atTop + C := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hu_ev := Filter.eventually_lt_of_limsup_lt (lt_add_of_pos_right _ hε) hu_top
    have hv_ev : ∀ᶠ n in atTop, v n ≤ Filter.limsup u atTop + C + ε := by
      filter_upwards [hC, hu_ev] with n hn hun
      linarith [(abs_le.mp hn).1]
    exact Filter.limsup_le_of_le hv_bot hv_ev
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma limsup_congr_sub_zero {u v : ℕ → ℝ}
    (hdiff : Tendsto (fun n ↦ u n - v n) atTop (𝓝 0))
    (hu_top : atTop.IsBoundedUnder (· ≤ ·) u) (hu_bot : atTop.IsCoboundedUnder (· ≤ ·) u)
    (hv_top : atTop.IsBoundedUnder (· ≤ ·) v) (hv_bot : atTop.IsCoboundedUnder (· ≤ ·) v) :
    Filter.limsup u atTop = Filter.limsup v atTop := by
  have hzero : |Filter.limsup u atTop - Filter.limsup v atTop| ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hdiff ε hε
    have hev : ∀ᶠ n in atTop, |u n - v n| ≤ ε :=
      eventually_atTop.mpr ⟨N, fun n hn ↦ by simpa [Real.dist_eq] using (hN n hn).le⟩
    simpa only [zero_add] using abs_limsup_sub_le hev hu_top hu_bot hv_top hv_bot
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hzero)

private lemma limsup_ennreal_ofReal_eq {u : ℕ → ℝ} (hu0 : ∀ᶠ n in atTop, 0 ≤ u n)
    (hu_top : atTop.IsBoundedUnder (· ≤ ·) u) (hu_bot : atTop.IsCoboundedUnder (· ≤ ·) u) :
    Filter.limsup (fun n ↦ ENNReal.ofReal (u n)) atTop =
      ENNReal.ofReal (Filter.limsup u atTop) := by
  set L : ℝ := Filter.limsup u atTop
  have hL0 : 0 ≤ L := Filter.le_limsup_of_frequently_le hu0.frequently hu_top
  refine le_antisymm ?_ ?_
  · have hlim : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (L + ((k : ℝ) + 1)⁻¹)) atTop
        (𝓝 (ENNReal.ofReal L)) := by
      have harg : Tendsto (fun k : ℕ ↦ L + ((k : ℝ) + 1)⁻¹) atTop (𝓝 (L + 0)) :=
        tendsto_const_nhds.add ((tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).congr fun k ↦ by
            simp [Nat.cast_add])
      rw [add_zero] at harg
      exact (ENNReal.continuous_ofReal.tendsto L).comp harg
    refine ge_of_tendsto hlim (.of_forall fun k ↦ ?_)
    have hk_pos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
    have hev := Filter.eventually_lt_of_limsup_lt (lt_add_of_pos_right L hk_pos) hu_top
    exact Filter.limsup_le_of_le
      (Filter.isCoboundedUnder_le_of_eventually_le atTop (Eventually.of_forall fun _ ↦ bot_le))
      (hev.mono fun n hn ↦ ENNReal.ofReal_le_ofReal hn.le)
  · rcases eq_or_lt_of_le hL0 with hL | hL
    · simp [← hL]
    · have hlim : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (L - L / ((k : ℝ) + 2))) atTop
          (𝓝 (ENNReal.ofReal L)) := by
        have hdiv : Tendsto (fun k : ℕ ↦ L / ((k : ℝ) + 2)) atTop (𝓝 0) := by
          simpa only [mul_zero, Function.comp_apply, Nat.cast_add, Nat.cast_ofNat,
            ← div_eq_mul_inv] using
            ((tendsto_inv_atTop_zero.comp
              (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))).const_mul L)
        have harg : Tendsto (fun k : ℕ ↦ L - L / ((k : ℝ) + 2)) atTop (𝓝 (L - 0)) :=
          tendsto_const_nhds.sub hdiv
        rw [sub_zero] at harg
        exact (ENNReal.continuous_ofReal.tendsto L).comp harg
      refine le_of_tendsto hlim (.of_forall fun k ↦ ?_)
      have hk_lt : L - L / ((k : ℝ) + 2) < L := by
        have : 0 < L / ((k : ℝ) + 2) := div_pos hL (by positivity)
        linarith
      have hfreq := Filter.frequently_lt_of_lt_limsup hu_bot hk_lt
      exact Filter.le_limsup_of_frequently_le (hfreq.mono fun n hn ↦ ENNReal.ofReal_le_ofReal hn.le)
        ⟨⊤, .of_forall fun _ ↦ le_top⟩

private lemma tendsto_sub_split_atTop {m : ℕ → ℕ} {δ : ℝ} (hδ0 : 0 < δ)
    (hδ_ev : ∀ᶠ n in atTop, δ ≤ (m n : ℝ) / (n : ℝ) ∧ (m n : ℝ) / (n : ℝ) ≤ 1 - δ) :
    Tendsto (fun n ↦ n - m n) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro B
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hδ_ev.and (eventually_ge_atTop
    (Nat.ceil (B / δ) + 1)))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hα, hn_ge⟩ := hN n hn
  have hnp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hmn' : (m n : ℝ) ≤ (1 - δ) * (n : ℝ) := (div_le_iff₀ hnp).mp hα.2
  have hmn_nat : m n ≤ n := by exact_mod_cast (by nlinarith : (m n : ℝ) ≤ (n : ℝ))
  have hsub_le : δ * (n : ℝ) ≤ ((n - m n : ℕ) : ℝ) := by rw [Nat.cast_sub hmn_nat]; linarith
  have hB : (B : ℝ) ≤ δ * (n : ℝ) := by
    have hc : B / δ ≤ (n : ℝ) := (Nat.le_ceil _).trans
      (by exact_mod_cast (by omega : Nat.ceil (B / δ) ≤ n))
    exact (div_le_iff₀' hδ0).mp hc
  exact_mod_cast hB.trans hsub_le

private lemma bdPlugIn_orac_diff_zero {L : ℕ} (hL : 4 ≤ L) {θ ε : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < 1 / 2) (hε0 : 0 < ε) (hε1 : ε < 1) {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → Fin (L + 1)} {Q : Measure Ω} [IsMarkovKernel (bdKernel L θ ε)]
    (hX : IsMarkovScheme X (bdPi L θ) (bdKernel L θ ε) Q) {m : ℕ → ℕ}
    (hmn : ∀ᶠ n in atTop, m n < n) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ_ev : ∀ᶠ n in atTop, δ ≤ (m n : ℝ) / (n : ℝ) ∧ (m n : ℝ) / (n : ℝ) ≤ 1 - δ) :
    Tendsto (fun n : ℕ ↦
      (n : ℝ) * totalMSE (tailOracleLookAheadEst (bdParamFamily L ε)
        (EuclideanSpace.single 0 θ) X m 1 n) (bdPi L θ) Q -
        bdTotalVar1 L θ ε / (1 - (m n : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
  have : IsProbabilityMeasure (bdPi L θ) := isProbabilityMeasure_bdPi (by omega) hθ0.le hθ1
  have : IsProbabilityMeasure Q := hX.isProbabilityMeasure
  have : IsMarkovKernel (bdParamFamily L ε (EuclideanSpace.single 0 θ)) := by
    rw [bdParamFamily_def, show (EuclideanSpace.single (0 : Fin 1) θ) 0 = θ by simp]
    infer_instance
  have hX_fam := isMarkovScheme_bdParamFamily_of_bdKernel hX
  have hfam0 : bdParamFamily L ε (EuclideanSpace.single 0 θ) = bdKernel L θ ε := by
    rw [bdParamFamily_def, show (EuclideanSpace.single (0 : Fin 1) θ) 0 = θ by simp]
  have hpi_eq := bdPiGeneral_eq_bdPi (by omega : 2 ≤ L) hθ0.le (by linarith) hθ1.ne
  have hue_k : IsUniformlyErgodic (bdKernel L θ ε) (bdPi L θ) := by
    rw [← hpi_eq]; exact isUniformlyErgodic_bdKernel (by omega) hθ0 (by linarith) hε0 hε1
  have hinv_k : (bdKernel L θ ε).Invariant (bdPi L θ) := by
    rw [← hpi_eq]
    exact invariant_bdKernel_bdPiGeneral (by omega) hθ0.le (by linarith) hε0.le hε1.le
  have hinv : (bdParamFamily L ε (EuclideanSpace.single 0 θ)).Invariant (bdPi L θ) := by
    rwa [hfam0]
  have hvar_sub : Tendsto (fun n : ℕ ↦
      ((n - m n : ℕ) : ℝ) * totalVariance (lookAheadEst (bdKernel L θ ε) X 1 (n - m n)) Q -
        bdTotalVar1 L θ ε) atTop (𝓝 0) := by
    have ht := ((tendsto_mul_totalVariance_of_isMarkovScheme hue_k hinv_k hX 1).comp
      (tendsto_sub_split_atTop hδ0 hδ_ev)).sub_const (bdTotalVar1 L θ ε)
    rw [tsum_fintype, ← bdTotalVar1_def, sub_self] at ht
    exact ht.congr fun _ ↦ rfl
  refine squeeze_zero_norm' (a := fun n : ℕ ↦
      δ⁻¹ * |((n - m n : ℕ) : ℝ) * totalVariance (lookAheadEst (bdKernel L θ ε) X 1
        (n - m n)) Q - bdTotalVar1 L θ ε|) ?_
    (by simpa only [abs_zero, mul_zero] using hvar_sub.abs.const_mul δ⁻¹)
  filter_upwards [hmn, hδ_ev, eventually_ge_atTop 1] with n hmn' hα hn1
  have hnp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hN : 0 < n - m n := by omega
  have h1α : δ ≤ 1 - (m n : ℝ) / (n : ℝ) := by linarith [hα.2]
  have h1α_pos : 0 < 1 - (m n : ℝ) / (n : ℝ) := lt_of_lt_of_le hδ0 h1α
  have hmse_eq : totalMSE (tailOracleLookAheadEst (bdParamFamily L ε)
      (EuclideanSpace.single 0 θ) X m 1 n) (bdPi L θ) Q =
      totalVariance (lookAheadEst (bdKernel L θ ε) X 1 (n - m n)) Q := by
    rw [totalMSE_tailOracleLookAheadEst_eq_lookAheadEst hinv hX_fam, hfam0,
      totalMSE_def, totalVariance_def]
    refine tsum_congr fun x ↦ ?_
    have hmem_l2 : MemLp (lookAheadEst (bdKernel L θ ε) X 1 (n - m n) x) 2 Q := by
      have hs : MemLp (fun ω ↦ ∑ i ∈ Finset.Icc 1 (n - m n),
          lookAheadContrib (bdKernel L θ ε) 1 x (X i ω)) 2 Q := by
        rw [show (fun ω ↦ ∑ i ∈ Finset.Icc 1 (n - m n),
            lookAheadContrib (bdKernel L θ ε) 1 x (X i ω)) =
            ∑ i ∈ Finset.Icc 1 (n - m n), fun ω ↦
              lookAheadContrib (bdKernel L θ ε) 1 x (X i ω) by ext; simp]
        exact memLp_finsetSum' _ fun i hi ↦ MemLp.of_bound
          ((measurable_lookAheadContrib _ 1 x).comp_aemeasurable
            (hX.hasLaw_stationary hinv_k
              (Finset.mem_Icc.mp hi).1).aemeasurable).aestronglyMeasurable
          1 (.of_forall fun _ ↦ by
            simpa [Real.norm_eq_abs] using abs_lookAheadContrib_le_one _ _ _ _)
      exact (hs.const_mul (((n - m n : ℕ) : ℝ)⁻¹)).ae_eq
        (.of_forall fun _ ↦ by simp [lookAheadEst_def])
    rw [pointwiseMSE_eq_sq_bias_add_variance ((bdPi L θ).real {x}) hmem_l2, pointwiseBias_def,
      integral_lookAheadEst_eq_of_isMarkovScheme hinv_k hX 1 hN x, sub_self, sq, mul_zero, zero_add]
  have hfac : (n : ℝ) * totalVariance (lookAheadEst (bdKernel L θ ε) X 1 (n - m n)) Q -
      bdTotalVar1 L θ ε / (1 - (m n : ℝ) / (n : ℝ)) = (1 - (m n : ℝ) / (n : ℝ))⁻¹ *
      (((n - m n : ℕ) : ℝ) * totalVariance (lookAheadEst (bdKernel L θ ε) X 1 (n - m n)) Q -
        bdTotalVar1 L θ ε) := by
    have hcast : ((n - m n : ℕ) : ℝ) = (1 - (m n : ℝ) / (n : ℝ)) * (n : ℝ) := by
      rw [Nat.cast_sub hmn'.le]; field_simp [hnp.ne']
    have hsub_ne : (n : ℝ) - (m n : ℝ) ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast hmn'.ne')
    rw [hcast]; field_simp [h1α_pos.ne', hnp.ne', hsub_ne]
  rw [hmse_eq, hfac, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr h1α_pos)]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ0 h1α) (abs_nonneg _)

private lemma bdPlugIn_trace_diff_zero {L : ℕ} (hL : 4 ≤ L) {θ ε : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < 1 / 2) (hε0 : 0 < ε) (hε1 : ε < 1) {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → Fin (L + 1)} {Q : Measure Ω} [IsMarkovKernel (bdKernel L θ ε)]
    (hX : IsMarkovScheme X (bdPi L θ) (bdKernel L θ ε) Q) {m : ℕ → ℕ}
    (hm_top : Tendsto m atTop atTop) (hm_pos : ∀ᶠ n in atTop, 0 < m n) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ_ev : ∀ᶠ n in atTop, δ ≤ (m n : ℝ) / (n : ℝ) ∧ (m n : ℝ) / (n : ℝ) ≤ 1 - δ) :
    Tendsto (fun n : ℕ ↦
      (n : ℝ) * ((kernelPiGradMatrix (bdParamFamily L ε) (bdPi L θ) 1
        (EuclideanSpace.single 0 θ))ᵀ *
          paramErrCovMatrix (fun ω ↦ bdThetaHatVec L X (m n) ω -
            EuclideanSpace.single 0 θ) Q *
          kernelPiGradMatrix (bdParamFamily L ε) (bdPi L θ) 1
            (EuclideanSpace.single 0 θ)).trace -
        bdGradCovTrace L θ ε / ((m n : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
  have hcov : ∀ i j : Fin 1, (fun r : ℕ ↦ paramErrCovMatrix (fun ω ↦
      bdThetaHatVec L X r ω - EuclideanSpace.single 0 θ) Q i j -
      (r : ℝ)⁻¹ * bdParamCov L θ ε i j) =o[atTop] fun r : ℕ ↦ (r : ℝ)⁻¹ := by
    simpa only [bdThetaHatVec_def, bdParamCov_def, bdParamVar_def] using
      bdThetaHat_cov_sub_isLittleO (by omega) hθ0 hθ1 hε0 hε1 hX
  have htr_o := trace_quad_sub_isLittleO
    (kernelPiGradMatrix (bdParamFamily L ε) (bdPi L θ) 1 (EuclideanSpace.single 0 θ)) hcov
  have htr_lim : Tendsto (fun r : ℕ ↦ (r : ℝ) *
      ((kernelPiGradMatrix (bdParamFamily L ε) (bdPi L θ) 1
        (EuclideanSpace.single 0 θ))ᵀ *
        paramErrCovMatrix (fun ω ↦ bdThetaHatVec L X r ω -
          EuclideanSpace.single 0 θ) Q *
        kernelPiGradMatrix (bdParamFamily L ε) (bdPi L θ) 1
          (EuclideanSpace.single 0 θ)).trace -
      bdGradCovTrace L θ ε) atTop (𝓝 0) := by
    have hdiv := htr_o.tendsto_div_nhds_zero
    refine hdiv.congr' (eventually_ge_atTop 1 |>.mono fun r hr ↦ ?_)
    have hrp : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    rw [bdGradCovTrace_def, gradCovTrace_eq_trace_of_fintype]
    field_simp [hrp.ne']
  refine squeeze_zero_norm' (a := fun n : ℕ ↦ δ⁻¹ * |(m n : ℝ) *
      ((kernelPiGradMatrix (bdParamFamily L ε) (bdPi L θ) 1
        (EuclideanSpace.single 0 θ))ᵀ *
        paramErrCovMatrix (fun ω ↦ bdThetaHatVec L X (m n) ω -
          EuclideanSpace.single 0 θ) Q *
        kernelPiGradMatrix (bdParamFamily L ε) (bdPi L θ) 1
          (EuclideanSpace.single 0 θ)).trace -
      bdGradCovTrace L θ ε|) ?_
    (by simpa only [Function.comp_apply, abs_zero, mul_zero] using
      (htr_lim.comp hm_top).abs.const_mul δ⁻¹)
  filter_upwards [hm_pos, hδ_ev, eventually_ge_atTop 1] with n hmp hα hn1
  have hnp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hα_pos : 0 < (m n : ℝ) / (n : ℝ) := div_pos (by exact_mod_cast hmp) hnp
  have hfac : (n : ℝ) * ((kernelPiGradMatrix (bdParamFamily L ε) (bdPi L θ) 1
      (EuclideanSpace.single 0 θ))ᵀ *
      paramErrCovMatrix (fun ω ↦ bdThetaHatVec L X (m n) ω -
        EuclideanSpace.single 0 θ) Q *
      kernelPiGradMatrix (bdParamFamily L ε) (bdPi L θ) 1
        (EuclideanSpace.single 0 θ)).trace -
      bdGradCovTrace L θ ε / ((m n : ℝ) / (n : ℝ)) = ((m n : ℝ) / (n : ℝ))⁻¹ * ((m n : ℝ) *
      ((kernelPiGradMatrix (bdParamFamily L ε) (bdPi L θ) 1
        (EuclideanSpace.single 0 θ))ᵀ *
        paramErrCovMatrix (fun ω ↦ bdThetaHatVec L X (m n) ω -
          EuclideanSpace.single 0 θ) Q *
        kernelPiGradMatrix (bdParamFamily L ε) (bdPi L θ) 1
          (EuclideanSpace.single 0 θ)).trace -
      bdGradCovTrace L θ ε) := by
    field_simp [(by exact_mod_cast hmp : (0 : ℝ) < m n).ne', hnp.ne']
  rw [hfac, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hα_pos)]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ0 hα.1) (abs_nonneg _)

private lemma bdPlugIn_rem_zero {L : ℕ} (hL : 4 ≤ L) {θ ε : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2)
    (hε0 : 0 < ε) (hε1 : ε < 1) {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → Fin (L + 1)}
    {Q : Measure Ω} [IsMarkovKernel (bdKernel L θ ε)]
    (hX : IsMarkovScheme X (bdPi L θ) (bdKernel L θ ε) Q) {m : ℕ → ℕ}
    (hm_top : Tendsto m atTop atTop) (hm_pos : ∀ᶠ n in atTop, 0 < m n)
    (hmn : ∀ᶠ n in atTop, m n < n) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ_ev : ∀ᶠ n in atTop, δ ≤ (m n : ℝ) / (n : ℝ) ∧ (m n : ℝ) / (n : ℝ) ≤ 1 - δ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) *
      (totalMSE (plugInLookAheadEst (bdParamFamily L ε) X (bdThetaHatVec L X) m 1 n) (bdPi L θ) Q -
        totalMSE (tailOracleLookAheadEst (bdParamFamily L ε)
          (EuclideanSpace.single 0 θ) X m 1 n) (bdPi L θ) Q -
        ((kernelPiGradMatrix (bdParamFamily L ε) (bdPi L θ) 1
          (EuclideanSpace.single 0 θ))ᵀ *
          paramErrCovMatrix (fun ω ↦ bdThetaHatVec L X (m n) ω -
            EuclideanSpace.single 0 θ) Q *
          kernelPiGradMatrix (bdParamFamily L ε) (bdPi L θ) 1
            (EuclideanSpace.single 0 θ)).trace)) atTop (𝓝 0) := by
  have : IsProbabilityMeasure (bdPi L θ) := isProbabilityMeasure_bdPi (by omega) hθ0.le hθ1
  have : IsProbabilityMeasure Q := hX.isProbabilityMeasure
  obtain ⟨hue, hinv, hA, hB, hMarkov, _, _, _, _, hcov, hL3_O, hTheta, hhat_meas, hL3⟩ :=
    bdKernel_plugIn_standing_hyps hL hθ0 hθ1 hε0 hε1 hX
  have : IsMarkovKernel (bdParamFamily L ε (EuclideanSpace.single 0 θ)) := by
    rw [bdParamFamily_def, show (EuclideanSpace.single (0 : Fin 1) θ) 0 = θ by simp]
    infer_instance
  have hX_fam := isMarkovScheme_bdParamFamily_of_bdKernel hX
  let E3 : ℕ → ℝ := fun r ↦ ∫ ω, ‖bdThetaHatVec L X r ω - EuclideanSpace.single 0 θ‖ ^ 3 ∂Q
  let E2 : ℕ → ℝ := fun r ↦ ∫ ω, ‖bdThetaHatVec L X r ω - EuclideanSpace.single 0 θ‖ ^ 2 ∂Q
  have hE2_O : E2 =O[atTop] fun r : ℕ ↦ (r : ℝ)⁻¹ := by
    have htr : (fun r : ℕ ↦ (paramErrCovMatrix (fun ω ↦
        bdThetaHatVec L X r ω - EuclideanSpace.single 0 θ) Q).trace) =O[atTop]
        fun r : ℕ ↦ (r : ℝ)⁻¹ := by
      simpa only [Matrix.trace, Matrix.diag_apply, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, sub_add_cancel] using
        (hcov 0 0).isBigO.add
          (((Asymptotics.isBigO_refl (fun r : ℕ ↦ (r : ℝ)⁻¹) atTop).const_mul_left
            (bdParamCov L θ ε 0 0)).congr_left fun r ↦ mul_comm _ _)
    exact htr.congr_left fun r ↦
      (integral_norm_sq_eq_trace_paramErrCovMatrix ((hL3 r).mono_exponent (by norm_num))).symm
  obtain ⟨C3, hC3_ev⟩ := Asymptotics.isBigO_iff.mp (hL3_O.comp_tendsto hm_top)
  obtain ⟨C2, hC2_ev⟩ := Asymptotics.isBigO_iff.mp (hE2_O.comp_tendsto hm_top)
  obtain ⟨C_ex, hC_ex_ev⟩ := Asymptotics.isBigO_iff.mp
    (thm_3_1_mse_expansion_finite 1 hue hinv hA hB hMarkov hX_fam hm_pos hmn
      (.of_forall fun n ↦ hTheta (m n)) (.of_forall fun n ↦ hhat_meas (m n))
      (.of_forall fun n ↦ hL3 (m n)))
  have hm12 : Tendsto (fun n : ℕ ↦ (m n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      tendsto_natCast_atTop_atTop).comp hm_top
  have hm1 : Tendsto (fun n : ℕ ↦ (m n : ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp hm_top
  have h1_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * E3 (m n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun n : ℕ ↦ max C3 0 * δ⁻¹ * (m n : ℝ) ^ (-(1 / 2 : ℝ))) ?_
      (by simpa only [mul_zero] using hm12.const_mul (max C3 0 * δ⁻¹))
    filter_upwards [hC3_ev, hm_pos, hδ_ev, eventually_ge_atTop 1] with n hC3 hmp hα hn1
    have hmp' : (0 : ℝ) < (m n : ℝ) := by exact_mod_cast hmp
    have hnp' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hnn : 0 ≤ E3 (m n) := integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 3
    dsimp only [Function.comp_apply] at hC3
    rw [Real.norm_eq_abs, abs_of_nonneg hnn, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hmp' _)] at hC3
    have hnm : (n : ℝ) * (m n : ℝ) ^ (-(3 / 2 : ℝ)) ≤ δ⁻¹ * (m n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have hpow : (m n : ℝ) ^ (-(3 / 2 : ℝ)) = (m n : ℝ)⁻¹ * (m n : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hmp']; norm_num
      rw [hpow, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hmp'.le _)
      simpa only [inv_div, ← div_eq_mul_inv] using inv_anti₀ hδ0 hα.1
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnp'.le, abs_of_nonneg hnn]
    calc (n : ℝ) * E3 (m n)
        ≤ (n : ℝ) * (max C3 0 * (m n : ℝ) ^ (-(3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (hC3.trans (mul_le_mul_of_nonneg_right
            (le_max_left C3 0) (Real.rpow_nonneg hmp'.le _))) hnp'.le
      _ = max C3 0 * ((n : ℝ) * (m n : ℝ) ^ (-(3 / 2 : ℝ))) := by ring
      _ ≤ max C3 0 * (δ⁻¹ * (m n : ℝ) ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hnm (le_max_right C3 0)
      _ = max C3 0 * δ⁻¹ * (m n : ℝ) ^ (-(1 / 2 : ℝ)) := by ring
  have h2_lim : Tendsto (fun n : ℕ ↦
      (n : ℝ) * (Real.sqrt (E2 (m n)) / ((n - m n : ℕ) : ℝ))) atTop (𝓝 0) := by
    refine squeeze_zero_norm'
      (a := fun n : ℕ ↦ Real.sqrt (max C2 0) * δ⁻¹ * (m n : ℝ) ^ (-(1 / 2 : ℝ)))
      ?_ (by simpa only [mul_zero] using hm12.const_mul (Real.sqrt (max C2 0) * δ⁻¹))
    filter_upwards [hC2_ev, hm_pos, hmn, hδ_ev, eventually_ge_atTop 1] with
      n hC2 hmp hmn' hα hn1
    have hmp' : (0 : ℝ) < (m n : ℝ) := by exact_mod_cast hmp
    have hnp' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hnn2 : 0 ≤ E2 (m n) := integral_nonneg fun _ ↦ sq_nonneg _
    dsimp only [Function.comp_apply] at hC2
    rw [Real.norm_eq_abs, abs_of_nonneg hnn2, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hmp')] at hC2
    have hsq_le : Real.sqrt (E2 (m n)) ≤ Real.sqrt (max C2 0) * (m n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      calc Real.sqrt (E2 (m n))
          ≤ Real.sqrt (max C2 0 * (m n : ℝ)⁻¹) :=
            Real.sqrt_le_sqrt (hC2.trans (mul_le_mul_of_nonneg_right (le_max_left C2 0)
              (inv_pos.mpr hmp').le))
        _ = Real.sqrt (max C2 0) * (m n : ℝ) ^ (-(1 / 2 : ℝ)) := by
            rw [Real.sqrt_mul (le_max_right C2 0), Real.sqrt_inv, Real.sqrt_eq_rpow (m n : ℝ),
              Real.rpow_neg hmp'.le]
    have h1α : δ ≤ 1 - (m n : ℝ) / (n : ℝ) := by linarith [hα.2]
    have hsub_le : (n : ℝ) / ((n - m n : ℕ) : ℝ) ≤ δ⁻¹ := by
      have hcast : ((n - m n : ℕ) : ℝ) = (1 - (m n : ℝ) / (n : ℝ)) * (n : ℝ) := by
        rw [Nat.cast_sub hmn'.le]; field_simp [hnp'.ne']
      rw [hcast, show (n : ℝ) / ((1 - (m n : ℝ) / (n : ℝ)) * (n : ℝ)) =
        (1 - (m n : ℝ) / (n : ℝ))⁻¹ by field_simp [hnp'.ne', (lt_of_lt_of_le hδ0 h1α).ne']]
      exact inv_anti₀ hδ0 h1α
    have hsub_pos : (0 : ℝ) < ((n - m n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - m n)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc (n : ℝ) * (Real.sqrt (E2 (m n)) / ((n - m n : ℕ) : ℝ))
        = Real.sqrt (E2 (m n)) * ((n : ℝ) / ((n - m n : ℕ) : ℝ)) := by ring
      _ ≤ (Real.sqrt (max C2 0) * (m n : ℝ) ^ (-(1 / 2 : ℝ))) * δ⁻¹ :=
          mul_le_mul hsq_le hsub_le (by positivity) (by positivity)
      _ = Real.sqrt (max C2 0) * δ⁻¹ * (m n : ℝ) ^ (-(1 / 2 : ℝ)) := by ring
  have h3_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (E2 (m n) / ((n - m n : ℕ) : ℝ))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun n : ℕ ↦ max C2 0 * δ⁻¹ * (m n : ℝ)⁻¹)
      ?_ (by simpa only [mul_zero] using hm1.const_mul (max C2 0 * δ⁻¹))
    filter_upwards [hC2_ev, hm_pos, hmn, hδ_ev, eventually_ge_atTop 1] with
      n hC2 hmp hmn' hα hn1
    have hmp' : (0 : ℝ) < (m n : ℝ) := by exact_mod_cast hmp
    have hnp' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hnn2 : 0 ≤ E2 (m n) := integral_nonneg fun _ ↦ sq_nonneg _
    dsimp only [Function.comp_apply] at hC2
    rw [Real.norm_eq_abs, abs_of_nonneg hnn2, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hmp')] at hC2
    have h1α : δ ≤ 1 - (m n : ℝ) / (n : ℝ) := by linarith [hα.2]
    have hsub_le : (n : ℝ) / ((n - m n : ℕ) : ℝ) ≤ δ⁻¹ := by
      have hcast : ((n - m n : ℕ) : ℝ) = (1 - (m n : ℝ) / (n : ℝ)) * (n : ℝ) := by
        rw [Nat.cast_sub hmn'.le]; field_simp [hnp'.ne']
      rw [hcast, show (n : ℝ) / ((1 - (m n : ℝ) / (n : ℝ)) * (n : ℝ)) =
        (1 - (m n : ℝ) / (n : ℝ))⁻¹ by field_simp [hnp'.ne', (lt_of_lt_of_le hδ0 h1α).ne']]
      exact inv_anti₀ hδ0 h1α
    have hsub_pos : (0 : ℝ) < ((n - m n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - m n)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc (n : ℝ) * (E2 (m n) / ((n - m n : ℕ) : ℝ))
        = E2 (m n) * ((n : ℝ) / ((n - m n : ℕ) : ℝ)) := by ring
      _ ≤ (max C2 0 * (m n : ℝ)⁻¹) * δ⁻¹ :=
          mul_le_mul (hC2.trans (mul_le_mul_of_nonneg_right (le_max_left C2 0)
            (inv_pos.mpr hmp').le)) hsub_le (by positivity) (by positivity)
      _ = max C2 0 * δ⁻¹ * (m n : ℝ)⁻¹ := by ring
  have htot_lim := ((h1_lim.add h2_lim).add h3_lim).const_mul (max C_ex 0)
  rw [zero_add, zero_add, mul_zero] at htot_lim
  refine squeeze_zero_norm'
    (a := fun n : ℕ ↦ max C_ex 0 * ((n : ℝ) * (E3 (m n) +
      Real.sqrt (E2 (m n)) / ((n - m n : ℕ) : ℝ) + E2 (m n) / ((n - m n : ℕ) : ℝ))))
    ?_ (htot_lim.congr fun n ↦ by ring)
  filter_upwards [hC_ex_ev] with n hC_ex
  have hnn3 : 0 ≤ E3 (m n) := integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 3
  have hnn2 : 0 ≤ E2 (m n) := integral_nonneg fun _ ↦ sq_nonneg _
  have hrnn : 0 ≤ E3 (m n) + Real.sqrt (E2 (m n)) / ((n - m n : ℕ) : ℝ) +
      E2 (m n) / ((n - m n : ℕ) : ℝ) := by positivity
  change ‖_‖ ≤ C_ex * ‖E3 (m n) + Real.sqrt (E2 (m n)) / ((n - m n : ℕ) : ℝ) +
    E2 (m n) / ((n - m n : ℕ) : ℝ)‖ at hC_ex
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hrnn] at hC_ex
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
  calc (n : ℝ) * |totalMSE (plugInLookAheadEst (bdParamFamily L ε) X (bdThetaHatVec L X) m 1 n)
        (bdPi L θ) Q - totalMSE (tailOracleLookAheadEst (bdParamFamily L ε)
        (EuclideanSpace.single 0 θ) X m 1 n) (bdPi L θ) Q - _|
      ≤ (n : ℝ) * (max C_ex 0 * _) :=
        mul_le_mul_of_nonneg_left (hC_ex.trans (mul_le_mul_of_nonneg_right
          (le_max_left C_ex 0) hrnn)) (Nat.cast_nonneg n)
    _ = max C_ex 0 * ((n : ℝ) * (E3 (m n) + Real.sqrt (E2 (m n)) / ((n - m n : ℕ) : ℝ) +
        E2 (m n) / ((n - m n : ℕ) : ℝ))) := by ring

private lemma asymptoticMSE_bdPlugIn_eq_bounded {L : ℕ} (hL : 4 ≤ L) {θ ε : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < 1 / 2) (hε0 : 0 < ε) (hε1 : ε < 1) {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → Fin (L + 1)} {Q : Measure Ω} [IsMarkovKernel (bdKernel L θ ε)]
    (hX : IsMarkovScheme X (bdPi L θ) (bdKernel L θ ε) Q) {m : ℕ → ℕ}
    (hm_top : Tendsto m atTop atTop) (hm_pos : ∀ᶠ n in atTop, 0 < m n)
    (hmn : ∀ᶠ n in atTop, m n < n) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ_ev : ∀ᶠ n in atTop, δ ≤ (m n : ℝ) / (n : ℝ) ∧ (m n : ℝ) / (n : ℝ) ≤ 1 - δ) :
    asymptoticMSE (plugInLookAheadEst (bdParamFamily L ε) X (bdThetaHatVec L X) m 1)
      (bdPi L θ) Q =
      ENNReal.ofReal (Filter.limsup (fun n : ℕ ↦
        bdTotalVar1 L θ ε / (1 - (m n : ℝ) / (n : ℝ)) +
          bdGradCovTrace L θ ε / ((m n : ℝ) / (n : ℝ))) atTop) := by
  let u : ℕ → ℝ := fun n ↦
    (n : ℝ) * totalMSE (plugInLookAheadEst (bdParamFamily L ε) X (bdThetaHatVec L X) m 1 n)
      (bdPi L θ) Q
  let v : ℕ → ℝ := fun n ↦
    bdTotalVar1 L θ ε / (1 - (m n : ℝ) / (n : ℝ)) +
      bdGradCovTrace L θ ε / ((m n : ℝ) / (n : ℝ))
  have hV1_pos : 0 < bdTotalVar1 L θ ε := bdTotalVar1_pos (by omega) hθ0 hθ1 hε0 hε1
  have hG_pos : 0 < bdGradCovTrace L θ ε := bdGradCovTrace_pos hL hθ0 hθ1 hε0.le hε1
  have hrem := bdPlugIn_rem_zero hL hθ0 hθ1 hε0 hε1 hX hm_top hm_pos hmn hδ0 hδ_ev
  have horac := bdPlugIn_orac_diff_zero hL hθ0 hθ1 hε0 hε1 hX hmn hδ0 hδ_ev
  have htr := bdPlugIn_trace_diff_zero hL hθ0 hθ1 hε0 hε1 hX hm_top hm_pos hδ0 hδ_ev
  have huv_diff : Tendsto (fun n ↦ u n - v n) atTop (𝓝 0) := by
    have hcomb := (hrem.add horac).add htr
    rw [zero_add, zero_add] at hcomb
    exact hcomb.congr fun n ↦ by dsimp only [u, v]; ring
  have hv_ev_bdd : ∀ᶠ n in atTop,
      0 ≤ v n ∧ v n ≤ (bdTotalVar1 L θ ε + bdGradCovTrace L θ ε) / δ := by
    filter_upwards [hδ_ev] with n hα
    have h1α : δ ≤ 1 - (m n : ℝ) / (n : ℝ) := by linarith [hα.2]
    have h1α_nn : 0 ≤ 1 - (m n : ℝ) / (n : ℝ) := le_trans hδ0.le h1α
    have hα_nn : 0 ≤ (m n : ℝ) / (n : ℝ) := le_trans hδ0.le hα.1
    refine ⟨add_nonneg (div_nonneg hV1_pos.le h1α_nn) (div_nonneg hG_pos.le hα_nn), ?_⟩
    dsimp only [v]
    calc bdTotalVar1 L θ ε / (1 - (m n : ℝ) / (n : ℝ)) +
          bdGradCovTrace L θ ε / ((m n : ℝ) / (n : ℝ))
        ≤ bdTotalVar1 L θ ε / δ + bdGradCovTrace L θ ε / δ :=
          add_le_add (div_le_div_of_nonneg_left hV1_pos.le hδ0 h1α)
            (div_le_div_of_nonneg_left hG_pos.le hδ0 hα.1)
      _ = (bdTotalVar1 L θ ε + bdGradCovTrace L θ ε) / δ := by ring
  obtain ⟨_, Bv, hv_all⟩ := exists_forall_bounds_of_eventually hv_ev_bdd
  obtain ⟨hv_top, hv_bot⟩ := isBoundedUnder_le_of_forall hv_all
  have hu_nn : ∀ᶠ n in atTop, 0 ≤ u n := .of_forall fun n ↦ by
    dsimp only [u]; rw [totalMSE_def]
    exact mul_nonneg (Nat.cast_nonneg n) (tsum_nonneg fun _ ↦ pointwiseMSE_nonneg _ _ _)
  have hu_ev_bdd : ∀ᶠ n in atTop, (-1 : ℝ) ≤ u n ∧ u n ≤ Bv + 1 := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp huv_diff 1 zero_lt_one
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have h1 := hN n hn
    rw [Real.dist_eq, sub_zero, abs_lt] at h1
    have hvn := hv_all n
    have hu0 : 0 ≤ u n := by
      dsimp only [u]; rw [totalMSE_def]
      exact mul_nonneg (Nat.cast_nonneg n) (tsum_nonneg fun _ ↦ pointwiseMSE_nonneg _ _ _)
    exact ⟨by linarith, by linarith [hvn.2]⟩
  obtain ⟨_, _, hu_all⟩ := exists_forall_bounds_of_eventually hu_ev_bdd
  obtain ⟨hu_top, hu_bot⟩ := isBoundedUnder_le_of_forall hu_all
  rw [asymptoticMSE_def, limsup_ennreal_ofReal_eq hu_nn hu_top hu_bot,
    limsup_congr_sub_zero huv_diff hu_top hu_bot hv_top hv_bot]

private lemma asymptoticMSE_bdPlugIn_eq_unbounded {L : ℕ} (hL : 4 ≤ L) {θ ε : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < 1 / 2) (hε0 : 0 < ε) (hε1 : ε < 1) {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → Fin (L + 1)} {Q : Measure Ω} [IsMarkovKernel (bdKernel L θ ε)]
    (hX : IsMarkovScheme X (bdPi L θ) (bdKernel L θ ε) Q) {m : ℕ → ℕ}
    (hm_top : Tendsto m atTop atTop) (hm_pos : ∀ᶠ n in atTop, 0 < m n)
    (hmn : ∀ᶠ n in atTop, m n < n) (hnot : ∀ δ : ℝ, 0 < δ →
      ∃ᶠ n in atTop, ¬ (δ ≤ (m n : ℝ) / (n : ℝ) ∧ (m n : ℝ) / (n : ℝ) ≤ 1 - δ)) :
    asymptoticMSE (plugInLookAheadEst (bdParamFamily L ε) X (bdThetaHatVec L X) m 1)
      (bdPi L θ) Q = ⊤ := by
  have : IsProbabilityMeasure (bdPi L θ) := isProbabilityMeasure_bdPi (by omega) hθ0.le hθ1
  have : IsProbabilityMeasure Q := hX.isProbabilityMeasure
  obtain ⟨hue, hinv, hA, hB, hMarkov, hpsd, hG_ne, hV1, _, hcov, hL3_O, hTheta, hhat_meas,
    hL3⟩ := bdKernel_plugIn_standing_hyps hL hθ0 hθ1 hε0 hε1 hX
  have : IsMarkovKernel (bdParamFamily L ε (EuclideanSpace.single 0 θ)) := by
    rw [bdParamFamily_def, show (EuclideanSpace.single (0 : Fin 1) θ) 0 = θ by simp]
    infer_instance
  have hX_fam := isMarkovScheme_bdParamFamily_of_bdKernel hX
  have hg_lim : Tendsto (fun r : ℕ ↦ (r : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hg_pos : ∀ᶠ r : ℕ in atTop, 0 < (r : ℝ)⁻¹ :=
    eventually_ge_atTop 1 |>.mono fun r hr ↦
      inv_pos.mpr (by exact_mod_cast (by omega : 0 < r))
  have hL3_o : (fun r : ℕ ↦ ∫ ω, ‖bdThetaHatVec L X r ω - EuclideanSpace.single 0 θ‖ ^ 3 ∂Q)
      =o[atTop] fun r : ℕ ↦ (r : ℝ)⁻¹ := by
    have hpow : (fun r : ℕ ↦ (r : ℝ) ^ (-(3 / 2 : ℝ))) =o[atTop] fun r : ℕ ↦ (r : ℝ)⁻¹ := by
      refine (Asymptotics.isLittleO_iff_tendsto' (eventually_ge_atTop 1 |>.mono fun r hr h0 ↦
        absurd h0 (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))))).mpr ?_
      refine ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        tendsto_natCast_atTop_atTop).congr' (eventually_ge_atTop 1 |>.mono fun r hr ↦ ?_)
      have hrp : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
      dsimp only [Function.comp_apply]
      rw [div_inv_eq_mul, ← Real.rpow_add_one hrp.ne']; norm_num
    exact hL3_O.trans_isLittleO hpow
  obtain ⟨c_or, hc_or_pos, hlb_both⟩ := mse_lower_bound_of_cov 1 hue hinv hA hB hMarkov hpsd
    hG_ne hV1 hX_fam hcov hg_lim (hm_top.eventually hg_pos) hL3_o hm_top hm_pos hmn
    (.of_forall fun n ↦ hTheta (m n)) (.of_forall fun n ↦ hhat_meas (m n)) (.of_forall hL3)
  set c_tr := gradCovTrace (bdParamFamily L ε) (bdPi L θ) 1 (EuclideanSpace.single 0 θ)
    (bdParamCov L θ ε)
  have hc_tr_pos : 0 < c_tr := by
    dsimp only [c_tr]; rw [← bdGradCovTrace_def]; exact bdGradCovTrace_pos hL hθ0 hθ1 hε0.le hε1
  set c : ℝ := min (c_or / 2) (c_tr / 4)
  have hc_pos : 0 < c := lt_min (half_pos hc_or_pos) (by positivity)
  rw [asymptoticMSE_def]
  have h_forall_le : ∀ B : ℕ, (B : ℝ≥0∞) ≤ Filter.limsup (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) *
      totalMSE (plugInLookAheadEst (bdParamFamily L ε) X (bdThetaHatVec L X) m 1 n)
        (bdPi L θ) Q)) atTop := fun B ↦ by
    let B' : ℝ := max (B : ℝ) 1
    have hB' : 0 < B' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let δ : ℝ := min (1 / 2) (c / B')
    have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hc_pos hB')
    have hfreq_raw := hnot δ hδ_pos
    have hev_all : ∀ᶠ n in atTop, 0 < m n ∧ m n < n ∧ 1 ≤ n ∧
        (c_or / 2) * ((n : ℝ) / ((n - m n : ℕ) : ℝ)) +
          (c_tr / 4) * ((n : ℝ) * ((m n : ℝ)⁻¹)) ≤
          (n : ℝ) * totalMSE (plugInLookAheadEst (bdParamFamily L ε) X (bdThetaHatVec L X) m 1 n)
            (bdPi L θ) Q :=
      hm_pos.and (hmn.and ((eventually_ge_atTop 1).and hlb_both))
    have hfreq_good : ∃ᶠ n : ℕ in atTop, (B : ℝ≥0∞) ≤ ENNReal.ofReal ((n : ℝ) *
        totalMSE (plugInLookAheadEst (bdParamFamily L ε) X (bdThetaHatVec L X) m 1 n)
          (bdPi L θ) Q) := by
      refine (hfreq_raw.and_eventually hev_all).mono fun n ⟨hneg, hmp, hmn', hn1, hlb⟩ ↦ ?_
      have hnp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hmp' : (0 : ℝ) < (m n : ℝ) := by exact_mod_cast hmp
      have hα_pos : 0 < (m n : ℝ) / (n : ℝ) := div_pos hmp' hnp
      have hα_lt1 : (m n : ℝ) / (n : ℝ) < 1 := (div_lt_one hnp).mpr (by exact_mod_cast hmn')
      have hsub_pos : (0 : ℝ) < ((n - m n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - m n)
      have h_or_ge : 0 ≤ (c_or / 2) * ((n : ℝ) / ((n - m n : ℕ) : ℝ)) := by positivity
      have h_tr_ge : 0 ≤ (c_tr / 4) * ((n : ℝ) * ((m n : ℝ)⁻¹)) :=
        mul_nonneg (div_nonneg hc_tr_pos.le (by norm_num)) (by positivity)
      have hδ_inv : B' / c ≤ δ⁻¹ := by
        rw [← one_div, le_div_iff₀ hδ_pos, div_mul_eq_mul_div, div_le_iff₀ hc_pos, one_mul]
        exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hB'.le).trans_eq
          (mul_div_cancel₀ _ hB'.ne')
      have hle_B : (B : ℝ) ≤ (n : ℝ) * totalMSE
          (plugInLookAheadEst (bdParamFamily L ε) X (bdThetaHatVec L X) m 1 n) (bdPi L θ) Q := by
        rw [not_and_or, not_le, not_le] at hneg
        rcases hneg with hlt0 | hlt1
        · have hinv_ge : B' / c ≤ (n : ℝ) * (m n : ℝ)⁻¹ := by
            have h2 : δ⁻¹ ≤ ((m n : ℝ) / (n : ℝ))⁻¹ := inv_anti₀ hα_pos hlt0.le
            rw [inv_div, div_eq_mul_inv] at h2
            exact hδ_inv.trans h2
          have hterm : B' ≤ (c_tr / 4) * ((n : ℝ) * (m n : ℝ)⁻¹) := by
            calc B' = c * (B' / c) := by field_simp [hc_pos.ne']
              _ ≤ (c_tr / 4) * ((n : ℝ) * (m n : ℝ)⁻¹) :=
                  mul_le_mul (min_le_right _ _) hinv_ge
                    (div_nonneg hB'.le hc_pos.le) (by positivity)
          exact (le_max_left (B : ℝ) 1).trans (by linarith)
        · have h1α_pos : 0 < 1 - (m n : ℝ) / (n : ℝ) := sub_pos.mpr hα_lt1
          have h1α_lt : 1 - (m n : ℝ) / (n : ℝ) < δ := by linarith
          have hinv_ge : B' / c ≤ (n : ℝ) / ((n - m n : ℕ) : ℝ) := by
            have h2 : δ⁻¹ ≤ (1 - (m n : ℝ) / (n : ℝ))⁻¹ := inv_anti₀ h1α_pos h1α_lt.le
            have hcast : (n : ℝ) / ((n - m n : ℕ) : ℝ) = (1 - (m n : ℝ) / (n : ℝ))⁻¹ := by
              rw [Nat.cast_sub hmn'.le]; field_simp [hnp.ne']
            rw [hcast]; exact hδ_inv.trans h2
          have hterm : B' ≤ (c_or / 2) * ((n : ℝ) / ((n - m n : ℕ) : ℝ)) := by
            calc B' = c * (B' / c) := by field_simp [hc_pos.ne']
              _ ≤ (c_or / 2) * ((n : ℝ) / ((n - m n : ℕ) : ℝ)) :=
                  mul_le_mul (min_le_left _ _) hinv_ge (div_nonneg hB'.le hc_pos.le) (by positivity)
          exact (le_max_left (B : ℝ) 1).trans (by linarith)
      calc (B : ℝ≥0∞) = ENNReal.ofReal (B : ℝ) := (ENNReal.ofReal_natCast B).symm
        _ ≤ ENNReal.ofReal ((n : ℝ) * totalMSE _ (bdPi L θ) Q) := ENNReal.ofReal_le_ofReal hle_B
    exact Filter.le_limsup_of_frequently_le hfreq_good ⟨⊤, .of_forall fun _ ↦ le_top⟩
  by_contra hne
  set S := Filter.limsup (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) *
    totalMSE (plugInLookAheadEst (bdParamFamily L ε) X (bdThetaHatVec L X) m 1 n)
      (bdPi L θ) Q)) atTop
  obtain ⟨B, hB⟩ := exists_nat_gt S.toReal
  have hlt : S < (B : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_toReal hne, ← ENNReal.ofReal_natCast B]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg hB)).mpr hB
  exact not_le.mpr hlt (h_forall_le B)

/-- Universal arbitrary-split asymptotic MSE identity for `bdPlugInAMSE` (`L ≥ 4`, `0 < θ < 1/2`,
`0 < ε < 1`) across every split `m : ℕ → ℕ` with `m n → ∞` and eventually `0 < m n < n`. -/
theorem asymptoticMSE_bdPlugIn_eq {L : ℕ} (hL : 4 ≤ L) {θ ε : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2)
    (hε0 : 0 < ε) (hε1 : ε < 1) {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → Fin (L + 1)}
    {Q : Measure Ω} [IsMarkovKernel (bdKernel L θ ε)]
    (hX : IsMarkovScheme X (bdPi L θ) (bdKernel L θ ε) Q) {m : ℕ → ℕ}
    (hm_top : Tendsto m atTop atTop) (hm_pos : ∀ᶠ n in atTop, 0 < m n)
    (hmn : ∀ᶠ n in atTop, m n < n) :
    asymptoticMSE (plugInLookAheadEst (bdParamFamily L ε) X (bdThetaHatVec L X) m 1)
      (bdPi L θ) Q = bdPlugInAMSE L θ ε m := by
  classical
  rw [bdPlugInAMSE_def]
  by_cases hδ : ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n in atTop, δ ≤ (m n : ℝ) / (n : ℝ) ∧ (m n : ℝ) / (n : ℝ) ≤ 1 - δ
  · rw [@ite_eq_left_of_eq_true _ _ (Classical.propDecidable _) _ _ (eq_true hδ)]
    obtain ⟨δ, hδ0, hδ_ev⟩ := hδ
    exact asymptoticMSE_bdPlugIn_eq_bounded hL hθ0 hθ1 hε0 hε1 hX hm_top hm_pos hmn hδ0 hδ_ev
  · rw [@ite_eq_right_of_eq_false _ _ (Classical.propDecidable _) _ _ (eq_false hδ)]
    have hnot : ∀ δ : ℝ, 0 < δ →
        ∃ᶠ n in atTop, ¬ (δ ≤ (m n : ℝ) / (n : ℝ) ∧ (m n : ℝ) / (n : ℝ) ≤ 1 - δ) :=
      fun δ hδ0 ↦ Filter.not_eventually.mp fun hev ↦ hδ ⟨δ, hδ0, hev⟩
    exact asymptoticMSE_bdPlugIn_eq_unbounded hL hθ0 hθ1 hε0 hε1 hX hm_top hm_pos hmn hnot

/-- Finite-`(L, ε)` lower bound `ENNReal.ofReal ((√V₁ + √G)²) ≤ bdPlugInAMSE L θ ε m`. -/
theorem bdPlugInAMSE_ge_optimal {L : ℕ} (hL : 4 ≤ L) {θ ε : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2)
    (hε0 : 0 < ε) (hε1 : ε < 1) (m : ℕ → ℕ) :
    ENNReal.ofReal ((Real.sqrt (bdTotalVar1 L θ ε) + Real.sqrt (bdGradCovTrace L θ ε)) ^ 2) ≤
      bdPlugInAMSE L θ ε m := by
  classical
  rw [bdPlugInAMSE_def]
  by_cases hδ : ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n in atTop, δ ≤ (m n : ℝ) / (n : ℝ) ∧ (m n : ℝ) / (n : ℝ) ≤ 1 - δ
  · rw [@ite_eq_left_of_eq_true _ _ (Classical.propDecidable _) _ _ (eq_true hδ)]
    obtain ⟨δ, hδ0, hδ_ev⟩ := hδ
    have hV1_pos : 0 < bdTotalVar1 L θ ε := bdTotalVar1_pos (by omega) hθ0 hθ1 hε0 hε1
    have hG_pos : 0 < bdGradCovTrace L θ ε := bdGradCovTrace_pos hL hθ0 hθ1 hε0.le hε1
    refine ENNReal.ofReal_le_ofReal ?_
    let f : ℕ → ℝ := fun n ↦
      bdTotalVar1 L θ ε / (1 - (m n : ℝ) / (n : ℝ)) +
        bdGradCovTrace L θ ε / ((m n : ℝ) / (n : ℝ))
    have hfreq : ∃ᶠ n in atTop,
        (Real.sqrt (bdTotalVar1 L θ ε) + Real.sqrt (bdGradCovTrace L θ ε)) ^ 2 ≤ f n := by
      refine hδ_ev.frequently.mono fun n hα ↦ ?_
      have hα_mem : (m n : ℝ) / (n : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_of_lt_of_le hδ0 hα.1, lt_of_le_of_lt hα.2 (by linarith)⟩
      exact (optimalSplitFraction_unique_min hV1_pos hG_pos hα_mem).1
    have hfb : atTop.IsBoundedUnder (· ≤ ·) f := by
      have hbdd : ∀ᶠ n in atTop, 0 ≤ f n ∧
          f n ≤ (bdTotalVar1 L θ ε + bdGradCovTrace L θ ε) / δ := by
        filter_upwards [hδ_ev] with n hα
        have h1α : δ ≤ 1 - (m n : ℝ) / (n : ℝ) := by linarith [hα.2]
        have h1α_nn : 0 ≤ 1 - (m n : ℝ) / (n : ℝ) := le_trans hδ0.le h1α
        have hα_nn : 0 ≤ (m n : ℝ) / (n : ℝ) := le_trans hδ0.le hα.1
        refine ⟨add_nonneg (div_nonneg hV1_pos.le h1α_nn) (div_nonneg hG_pos.le hα_nn), ?_⟩
        dsimp only [f]
        calc bdTotalVar1 L θ ε / (1 - (m n : ℝ) / (n : ℝ)) +
              bdGradCovTrace L θ ε / ((m n : ℝ) / (n : ℝ))
            ≤ bdTotalVar1 L θ ε / δ + bdGradCovTrace L θ ε / δ :=
              add_le_add (div_le_div_of_nonneg_left hV1_pos.le hδ0 h1α)
                (div_le_div_of_nonneg_left hG_pos.le hδ0 hα.1)
          _ = (bdTotalVar1 L θ ε + bdGradCovTrace L θ ε) / δ := by ring
      obtain ⟨_, _, hAB⟩ := exists_forall_bounds_of_eventually hbdd
      exact (isBoundedUnder_le_of_forall hAB).1
    exact Filter.le_limsup_of_frequently_le hfreq hfb
  · rw [@ite_eq_right_of_eq_false _ _ (Classical.propDecidable _) _ _ (eq_false hδ)]; exact le_top

/-- Existence and optimality lower bound for the iterated limit `lim_{L → ∞} lim_{ε → 0⁺}` of
`bdPlugInAMSE L θ ε m` for **every** split `m : ℕ → ℕ`. -/
theorem tendsto_bdPlugInAMSE_iterated {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2) (m : ℕ → ℕ) :
    ∃ (L_plug : ℕ → ℝ≥0∞) (M_plug : ℝ≥0∞),
      (∀ (L : ℕ), 4 ≤ L →
        Tendsto (fun ε : ℝ ↦ bdPlugInAMSE L θ ε m) (𝓝[>] 0) (𝓝 (L_plug L))) ∧
      Tendsto L_plug atTop (𝓝 M_plug) ∧
      ENNReal.ofReal ((Real.sqrt (bdRho θ ^ 2 * (1 + 3 * bdRho θ) /
          ((1 + bdRho θ) * (1 - bdRho θ))) +
        Real.sqrt (bdRho θ * (1 - bdRho θ) ^ 2 / (1 + bdRho θ))) ^ 2) ≤ M_plug := by
  classical
  by_cases hδ : ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n in atTop, δ ≤ (m n : ℝ) / (n : ℝ) ∧ (m n : ℝ) / (n : ℝ) ≤ 1 - δ
  · obtain ⟨δ, hδ0, hδ_ev⟩ := hδ
    let β : ℕ → ℝ := fun n ↦
      if δ ≤ (m n : ℝ) / (n : ℝ) ∧ (m n : ℝ) / (n : ℝ) ≤ 1 - δ then (m n : ℝ) / (n : ℝ) else 1 / 2
    have hδ_le_half : δ ≤ 1 / 2 := by
      obtain ⟨n, hn⟩ := hδ_ev.exists
      linarith
    have hβ_mem (n : ℕ) : δ ≤ β n ∧ β n ≤ 1 - δ := by
      dsimp only [β]
      split_ifs with h
      · exact h
      · exact ⟨hδ_le_half, by linarith⟩
    let Ψ : ℝ × ℝ → ℝ := fun p ↦
      Filter.limsup (fun n : ℕ ↦ p.1 / (1 - β n) + p.2 / β n) atTop
    have hΨ_all (p : ℝ × ℝ) :
        ∃ A B : ℝ, ∀ n : ℕ, A ≤ p.1 / (1 - β n) + p.2 / β n ∧
          p.1 / (1 - β n) + p.2 / β n ≤ B := by
      refine ⟨-(|p.1| / δ + |p.2| / δ), |p.1| / δ + |p.2| / δ, fun n ↦ ?_⟩
      have h1β : δ ≤ 1 - β n := by linarith [(hβ_mem n).2]
      have h1_abs : |p.1 / (1 - β n)| ≤ |p.1| / δ := by
        rw [abs_div, abs_of_pos (lt_of_lt_of_le hδ0 h1β)]
        exact div_le_div_of_nonneg_left (abs_nonneg _) hδ0 h1β
      have h2_abs : |p.2 / β n| ≤ |p.2| / δ := by
        rw [abs_div, abs_of_pos (lt_of_lt_of_le hδ0 (hβ_mem n).1)]
        exact div_le_div_of_nonneg_left (abs_nonneg _) hδ0 (hβ_mem n).1
      have htot : |p.1 / (1 - β n) + p.2 / β n| ≤ |p.1| / δ + |p.2| / δ :=
        (abs_add_le _ _).trans (add_le_add h1_abs h2_abs)
      exact abs_le.mp htot
    have hΨ_lip (p q : ℝ × ℝ) : |Ψ p - Ψ q| ≤ δ⁻¹ * (|p.1 - q.1| + |p.2 - q.2|) := by
      obtain ⟨_, _, hp_all⟩ := hΨ_all p
      obtain ⟨_, _, hq_all⟩ := hΨ_all q
      obtain ⟨hp_top, hp_bot⟩ := isBoundedUnder_le_of_forall hp_all
      obtain ⟨hq_top, hq_bot⟩ := isBoundedUnder_le_of_forall hq_all
      refine abs_limsup_sub_le (.of_forall fun n ↦ ?_) hp_top hp_bot hq_top hq_bot
      have h1β : δ ≤ 1 - β n := by linarith [(hβ_mem n).2]
      have h1_pos : 0 < 1 - β n := lt_of_lt_of_le hδ0 h1β
      have h2_pos : 0 < β n := lt_of_lt_of_le hδ0 (hβ_mem n).1
      have hdiff : (p.1 / (1 - β n) + p.2 / β n) - (q.1 / (1 - β n) + q.2 / β n) =
          (p.1 - q.1) / (1 - β n) + (p.2 - q.2) / β n := by ring
      rw [hdiff]
      calc |(p.1 - q.1) / (1 - β n) + (p.2 - q.2) / β n|
          ≤ |(p.1 - q.1) / (1 - β n)| + |(p.2 - q.2) / β n| := abs_add_le _ _
        _ = |p.1 - q.1| * (1 - β n)⁻¹ + |p.2 - q.2| * (β n)⁻¹ := by
            rw [abs_div, abs_div, abs_of_pos h1_pos, abs_of_pos h2_pos, div_eq_mul_inv,
              div_eq_mul_inv]
        _ ≤ |p.1 - q.1| * δ⁻¹ + |p.2 - q.2| * δ⁻¹ :=
            add_le_add (mul_le_mul_of_nonneg_left (inv_anti₀ hδ0 h1β) (abs_nonneg _))
              (mul_le_mul_of_nonneg_left (inv_anti₀ hδ0 (hβ_mem n).1) (abs_nonneg _))
        _ = δ⁻¹ * (|p.1 - q.1| + |p.2 - q.2|) := by ring
    have hΨ_cont : Continuous Ψ := by
      rw [Metric.continuous_iff]
      intro p η hη
      refine ⟨η * δ / 4, by positivity, fun q hq ↦ ?_⟩
      rw [Prod.dist_eq, max_lt_iff] at hq
      have hq1 : |q.1 - p.1| < η * δ / 4 := by simpa only [Real.dist_eq] using hq.1
      have hq2 : |q.2 - p.2| < η * δ / 4 := by simpa only [Real.dist_eq] using hq.2
      rw [Real.dist_eq]
      calc |Ψ q - Ψ p| ≤ δ⁻¹ * (|q.1 - p.1| + |q.2 - p.2|) := hΨ_lip q p
        _ < δ⁻¹ * (η * δ / 4 + η * δ / 4) :=
            mul_lt_mul_of_pos_left (add_lt_add hq1 hq2) (inv_pos.mpr hδ0)
        _ = η / 2 := by field_simp [hδ0.ne']; ring
        _ < η := half_lt_self hη
    have h_plug_eq (L : ℕ) (ε : ℝ) :
        bdPlugInAMSE L θ ε m = ENNReal.ofReal (Ψ (bdTotalVar1 L θ ε, bdGradCovTrace L θ ε)) := by
      rw [bdPlugInAMSE_def,
        @ite_eq_left_of_eq_true _ _ (Classical.propDecidable _) _ _ (eq_true ⟨δ, hδ0, hδ_ev⟩)]
      congr 1
      refine Filter.limsup_congr (hδ_ev.mono fun n hα ↦ ?_)
      dsimp only [β]
      rw [ite_eq_left hα]
    set V1_star := bdRho θ ^ 2 * (1 + 3 * bdRho θ) / ((1 + bdRho θ) * (1 - bdRho θ))
    set G_star := bdRho θ * (1 - bdRho θ) ^ 2 / (1 + bdRho θ)
    refine ⟨fun L ↦ ENNReal.ofReal (Ψ (bdTotalVar1Eps0 L θ, bdGradCovTraceEps0 L θ)),
      ENNReal.ofReal (Ψ (V1_star, G_star)), ?_, ?_, ?_⟩
    · intro L hL
      have hlim_pair : Tendsto (fun ε : ℝ ↦ (bdTotalVar1 L θ ε, bdGradCovTrace L θ ε))
          (𝓝[>] 0) (𝓝 (bdTotalVar1Eps0 L θ, bdGradCovTraceEps0 L θ)) :=
        (tendsto_bdTotalVar1_nhdsWithin (by omega) hθ0 hθ1).prodMk_nhds
          (tendsto_bdGradCovTrace_nhdsWithin hL hθ0 hθ1)
      exact ((ENNReal.continuous_ofReal.comp hΨ_cont).tendsto _ |>.comp hlim_pair).congr
        fun ε ↦ (h_plug_eq L ε).symm
    · have hlim_pair : Tendsto (fun L : ℕ ↦ (bdTotalVar1Eps0 L θ, bdGradCovTraceEps0 L θ))
          atTop (𝓝 (V1_star, G_star)) :=
        (tendsto_bdTotalVar1Eps0_atTop hθ0 hθ1).prodMk_nhds
          (tendsto_bdGradCovTraceEps0_atTop hθ0 hθ1)
      exact (ENNReal.continuous_ofReal.comp hΨ_cont).tendsto _ |>.comp hlim_pair
    · have hρ0 : 0 < bdRho θ := bdRho_pos hθ0 (by linarith)
      have hV1_pos : 0 < V1_star := div_pos (mul_pos (sq_pos_of_pos hρ0) (by linarith))
        (mul_pos (by linarith) (sub_pos.mpr (bdRho_lt_one hθ1)))
      have hG_pos : 0 < G_star :=
        div_pos (mul_pos hρ0 (sq_pos_of_pos (sub_pos.mpr (bdRho_lt_one hθ1)))) (by linarith)
      refine ENNReal.ofReal_le_ofReal ?_
      obtain ⟨_, _, hstar_all⟩ := hΨ_all (V1_star, G_star)
      exact Filter.le_limsup_of_frequently_le
        (.of_forall fun n ↦ (optimalSplitFraction_unique_min hV1_pos hG_pos
          ⟨lt_of_lt_of_le hδ0 (hβ_mem n).1, lt_of_le_of_lt (hβ_mem n).2 (by linarith)⟩).1)
        (isBoundedUnder_le_of_forall hstar_all).1
  · refine ⟨fun _ ↦ ⊤, ⊤, fun L _ ↦ ?_, tendsto_const_nhds, le_top⟩
    exact tendsto_const_nhds.congr fun ε ↦ by
      rw [bdPlugInAMSE_def, @ite_eq_right_of_eq_false _ _ (Classical.propDecidable _) _ _
        (eq_false hδ)]

/-- Proportional-split formula `bdPlugInAMSE L θ ε m = ENNReal.ofReal (V₁/(1 - α) + G/α)` when
`m ~ α * n` (`α ∈ (0, 1)`). -/
theorem bdPlugInAMSE_eq_of_equiv {L : ℕ} {θ ε α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {m : ℕ → ℕ}
    (hm_equiv : (fun n : ℕ ↦ (m n : ℝ)) ~[atTop] fun n : ℕ ↦ α * (n : ℝ)) :
    bdPlugInAMSE L θ ε m =
      ENNReal.ofReal (bdTotalVar1 L θ ε / (1 - α) + bdGradCovTrace L θ ε / α) := by
  classical
  have hα0 : 0 < α := hα.1
  have hm_div : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 α) := by
    have h1 := (Asymptotics.isEquivalent_iff_tendsto_one (eventually_ge_atTop 1 |>.mono fun n hn ↦
      mul_ne_zero hα0.ne' (Nat.cast_ne_zero.mpr (by omega)))).mp hm_equiv
    have h1' : Tendsto (fun n : ℕ ↦ α * ((m n : ℝ) / (α * (n : ℝ)))) atTop (𝓝 α) := by
      simpa only [mul_one, Pi.div_apply] using h1.const_mul α
    refine h1'.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
    field_simp [hα0.ne', (by exact_mod_cast hn : (0 : ℝ) < n).ne']
  set δ : ℝ := min (α / 2) ((1 - α) / 2)
  have hδ0 : 0 < δ := lt_min (half_pos hα.1) (half_pos (sub_pos.mpr hα.2))
  have hδ_ev : ∀ᶠ n in atTop, δ ≤ (m n : ℝ) / (n : ℝ) ∧ (m n : ℝ) / (n : ℝ) ≤ 1 - δ := by
    filter_upwards [(tendsto_order.mp hm_div).1 (α / 2) (by linarith),
      (tendsto_order.mp hm_div).2 ((1 + α) / 2) (by linarith [hα.2])] with n h1 h2
    exact ⟨(min_le_left _ _).trans h1.le,
      h2.le.trans (by linarith [min_le_right (α / 2) ((1 - α) / 2)])⟩
  have h1α_ne : 1 - α ≠ 0 := (sub_pos.mpr hα.2).ne'
  have hlim : Tendsto (fun n : ℕ ↦ bdTotalVar1 L θ ε / (1 - (m n : ℝ) / (n : ℝ)) +
      bdGradCovTrace L θ ε / ((m n : ℝ) / (n : ℝ))) atTop
      (𝓝 (bdTotalVar1 L θ ε / (1 - α) + bdGradCovTrace L θ ε / α)) :=
    ((tendsto_const_nhds.div (tendsto_const_nhds.sub hm_div) h1α_ne).add
      (tendsto_const_nhds.div hm_div hα0.ne'))
  rw [bdPlugInAMSE_def,
    @ite_eq_left_of_eq_true _ _ (Classical.propDecidable _) _ _ (eq_true ⟨δ, hδ0, hδ_ev⟩),
    hlim.limsup_eq]

end ArbitrarySplitAMSE

/-! ### 2. Proposition 4.5 and Joint Non-Vacuity Witness -/

section Proposition4_5

private lemma limRatio_mul_var0 {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2) :
    let V0 := bdRho θ * (1 + bdRho θ) / (1 - bdRho θ)
    let V1 := bdRho θ ^ 2 * (1 + 3 * bdRho θ) / ((1 + bdRho θ) * (1 - bdRho θ))
    let G := bdRho θ * (1 - bdRho θ) ^ 2 / (1 + bdRho θ)
    0 < V0 ∧
      (Real.sqrt V1 + Real.sqrt G) ^ 2 =
        (Real.sqrt (bdLimRatioLookAhead θ) + Real.sqrt (bdLimRatioParam θ)) ^ 2 * V0 := by
  intro V0 V1 G
  have hρ0 : 0 < bdRho θ := bdRho_pos hθ0 (by linarith)
  have hρ1 : bdRho θ < 1 := bdRho_lt_one hθ1
  have h1ρ : 1 - bdRho θ ≠ 0 := (sub_pos.mpr hρ1).ne'
  have h1ρp : 1 + bdRho θ ≠ 0 := by linarith
  have hV0_pos : 0 < V0 := div_pos (mul_pos hρ0 (by linarith)) (sub_pos.mpr hρ1)
  have hV1 : V1 = bdLimRatioLookAhead θ * V0 := by
    dsimp only [V1, V0]; rw [bdLimRatioLookAhead_def]; field_simp [h1ρ, h1ρp, hρ0.ne']
  have hG : G = bdLimRatioParam θ * V0 := by
    dsimp only [G, V0]; rw [bdLimRatioParam_def]; field_simp [h1ρ, h1ρp, hρ0.ne']
  refine ⟨hV0_pos, ?_⟩
  rw [hV1, hG, Real.sqrt_mul' _ hV0_pos.le, Real.sqrt_mul' _ hV0_pos.le, ← add_mul, mul_pow,
    Real.sq_sqrt hV0_pos.le]

/-- **Proposition 4.5 (`prop:birth-death-comparison`)**: there exists a critical threshold
`θ̄ ∈ (289/1000, 290/1000) ⊆ (0, 1/2)` such that for every stationary birth-and-death observation
family `(X L ε, Q L ε)` (`L ≥ 4`, `0 < ε < 1`):
1. `asymptoticMSE (lookAheadEst ... 0)` converges in the iterated limit `ε → 0⁺` then `L → ∞`
   to `M_emp = ENNReal.ofReal (ρ (1 + ρ) / (1 - ρ)) < ⊤`.
2. If `0 < θ < θ̄`, then for **every** sample split `m : ℕ → ℕ` (`m n → ∞`, `0 < m n < n`),
   the iterated limit `M_plug` of `asymptoticMSE (plugInLookAheadEst ... m 1)` exists and
   satisfies `M_emp < M_plug`.
3. If `θ̄ < θ < 1 / 2`, then for `α* = bdOptimalSplitFraction θ ∈ (0, 1)` (the iterated limit
   of the Corollary 3.3 optimal split fraction) and every proportional split `m ~ α* * n`, the
   iterated limit `M_plug` exists and satisfies `M_plug < M_emp`. -/
theorem prop_4_5_birth_death_comparison :
    ∃ thetaBar ∈ Set.Ioo (0 : ℝ) (1 / 2), (289 / 1000 < thetaBar ∧ thetaBar < 290 / 1000) ∧
      ∀ {θ : ℝ}, 0 < θ → θ < 1 / 2 → ∀ {Ω : ℕ → ℝ → Type*}
        [∀ L ε, MeasurableSpace (Ω L ε)]
        {X : ∀ L ε, ℕ → Ω L ε → Fin (L + 1)} {Q : ∀ L ε, Measure (Ω L ε)},
        (∀ (L : ℕ), 4 ≤ L → ∀ (ε : ℝ), 0 < ε → ε < 1 →
          ∀ [IsMarkovKernel (bdKernel L θ ε)],
            IsMarkovScheme (X L ε) (bdPi L θ) (bdKernel L θ ε) (Q L ε)) →
        let M_emp : ℝ≥0∞ := ENNReal.ofReal (bdRho θ * (1 + bdRho θ) / (1 - bdRho θ))
        (M_emp < ⊤ ∧
          (∀ (L : ℕ), 4 ≤ L →
            Tendsto (fun ε : ℝ ↦
              asymptoticMSE (lookAheadEst (bdKernel L θ ε) (X L ε) 0) (bdPi L θ) (Q L ε))
              (𝓝[>] 0) (𝓝 (ENNReal.ofReal (bdTotalVar0Eps0 L θ)))) ∧
          Tendsto (fun L : ℕ ↦ ENNReal.ofReal (bdTotalVar0Eps0 L θ)) atTop (𝓝 M_emp)) ∧
        (θ < thetaBar →
          ∀ m : ℕ → ℕ, Tendsto m atTop atTop → (∀ᶠ n in atTop, 0 < m n) →
            (∀ᶠ n in atTop, m n < n) →
            ∃ (L_plug : ℕ → ℝ≥0∞) (M_plug : ℝ≥0∞),
              (∀ (L : ℕ), 4 ≤ L →
                Tendsto (fun ε : ℝ ↦
                  asymptoticMSE
                    (plugInLookAheadEst (bdParamFamily L ε) (X L ε) (bdThetaHatVec L (X L ε)) m 1)
                    (bdPi L θ) (Q L ε))
                  (𝓝[>] 0) (𝓝 (L_plug L))) ∧
              Tendsto L_plug atTop (𝓝 M_plug) ∧
              M_emp < M_plug) ∧
        (thetaBar < θ →
          ∃ α_star ∈ Set.Ioo (0 : ℝ) 1,
            ((∀ (L : ℕ), 4 ≤ L →
              Tendsto (fun ε : ℝ ↦
                optimalSplitFraction
                  (ratioLookAhead (bdKernel L θ ε) (bdPi L θ) 1)
                  (ratioParam (bdParamFamily L ε) (bdPi L θ) 1
                    (EuclideanSpace.single 0 θ) (bdParamCov L θ ε)))
                (𝓝[>] 0)
                (𝓝 (optimalSplitFraction (bdTotalVar1Eps0 L θ) (bdGradCovTraceEps0 L θ)))) ∧
              Tendsto (fun L : ℕ ↦
                optimalSplitFraction (bdTotalVar1Eps0 L θ) (bdGradCovTraceEps0 L θ))
                atTop (𝓝 α_star)) ∧
            ∀ m : ℕ → ℕ, ((fun n : ℕ ↦ (m n : ℝ)) ~[atTop] fun n : ℕ ↦ α_star * (n : ℝ)) →
              ∃ (L_plug : ℕ → ℝ≥0∞) (M_plug : ℝ≥0∞),
                (∀ (L : ℕ), 4 ≤ L →
                  Tendsto (fun ε : ℝ ↦
                    asymptoticMSE
                      (plugInLookAheadEst (bdParamFamily L ε) (X L ε)
                        (bdThetaHatVec L (X L ε)) m 1)
                      (bdPi L θ) (Q L ε))
                    (𝓝[>] 0) (𝓝 (L_plug L))) ∧
                Tendsto L_plug atTop (𝓝 M_plug) ∧
                M_plug < M_emp) := by
  have hmem := bdThresholdTheta_mem_Ioo
  refine ⟨bdThresholdTheta, ⟨by linarith [hmem.1], by linarith [hmem.2]⟩, hmem, ?_⟩
  intro θ hθ0 hθ1 Ω _ X Q hX
  set M_emp : ℝ≥0∞ := ENNReal.ofReal (bdRho θ * (1 + bdRho θ) / (1 - bdRho θ))
  obtain ⟨hV0_pos, hsq_fac⟩ := limRatio_mul_var0 hθ0 hθ1
  refine ⟨⟨ENNReal.ofReal_lt_top, fun L hL ↦ ?_,
      (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_bdTotalVar0Eps0_atTop hθ0 hθ1)⟩,
    fun hlt m hm_top hm_pos hmn ↦ ?_, fun hgt ↦ ?_⟩
  · have hlim := (ENNReal.continuous_ofReal.tendsto _).comp
      (tendsto_bdTotalVar0_nhdsWithin (by omega : 2 ≤ L) hθ0 hθ1)
    refine hlim.congr' (eventually_mem_set.mpr (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)) |>.mono
      fun ε hε ↦ ?_)
    have : IsMarkovKernel (bdKernel L θ ε) :=
      isMarkovKernel_bdKernel hθ0.le (by linarith) hε.1.le hε.2.le
    have : IsProbabilityMeasure (bdPi L θ) := isProbabilityMeasure_bdPi (by omega) hθ0.le hθ1
    have hpi_eq := bdPiGeneral_eq_bdPi (by omega : 2 ≤ L) hθ0.le (by linarith) hθ1.ne
    have hue : IsUniformlyErgodic (bdKernel L θ ε) (bdPi L θ) := by
      rw [← hpi_eq]; exact isUniformlyErgodic_bdKernel (by omega) hθ0 (by linarith) hε.1 hε.2
    have hinv : (bdKernel L θ ε).Invariant (bdPi L θ) := by
      rw [← hpi_eq]
      exact invariant_bdKernel_bdPiGeneral (by omega) hθ0.le (by linarith) hε.1.le hε.2.le
    dsimp only [Function.comp_apply]
    rw [asymptoticMSE_lookAheadEst_eq_of_isMarkovScheme hue hinv (hX L hL ε hε.1 hε.2) 0,
      tsum_fintype, ← bdTotalVar0_def]
  · obtain ⟨L_plug, M_plug, hL_lim, hM_lim, hM_lb⟩ :=
      tendsto_bdPlugInAMSE_iterated hθ0 hθ1 m
    refine ⟨L_plug, M_plug, fun L hL ↦ (hL_lim L hL).congr' ?_, hM_lim, ?_⟩
    · refine eventually_mem_set.mpr (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)) |>.mono
        fun ε hε ↦ ?_
      have : IsMarkovKernel (bdKernel L θ ε) :=
        isMarkovKernel_bdKernel hθ0.le (by linarith) hε.1.le hε.2.le
      exact (asymptoticMSE_bdPlugIn_eq hL hθ0 hθ1 hε.1 hε.2
        (hX L hL ε hε.1 hε.2) hm_top hm_pos hmn).symm
    · have hsum_gt : 1 < Real.sqrt (bdLimRatioLookAhead θ) + Real.sqrt (bdLimRatioParam θ) :=
        (one_lt_sqrt_bdLimRatio_add_iff hθ0 hθ1).mpr (bdCubicPoly_bdRho_neg_of_lt hθ0 hlt)
      have hsq_gt :
          1 < (Real.sqrt (bdLimRatioLookAhead θ) + Real.sqrt (bdLimRatioParam θ)) ^ 2 := by
        nlinarith
      have hV0_lt : bdRho θ * (1 + bdRho θ) / (1 - bdRho θ) <
          (Real.sqrt (bdRho θ ^ 2 * (1 + 3 * bdRho θ) / ((1 + bdRho θ) * (1 - bdRho θ))) +
            Real.sqrt (bdRho θ * (1 - bdRho θ) ^ 2 / (1 + bdRho θ))) ^ 2 := by
        rw [hsq_fac]
        calc bdRho θ * (1 + bdRho θ) / (1 - bdRho θ)
            = 1 * (bdRho θ * (1 + bdRho θ) / (1 - bdRho θ)) := (one_mul _).symm
          _ < (Real.sqrt (bdLimRatioLookAhead θ) + Real.sqrt (bdLimRatioParam θ)) ^ 2 *
              (bdRho θ * (1 + bdRho θ) / (1 - bdRho θ)) :=
              mul_lt_mul_of_pos_right hsq_gt hV0_pos
      exact lt_of_lt_of_le (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hV0_pos.le |>.mpr hV0_lt) hM_lb
  · have hρ0 : 0 < bdRho θ := bdRho_pos hθ0 (by linarith)
    have hR1_pos : 0 < bdLimRatioLookAhead θ := by
      rw [bdLimRatioLookAhead_def]
      exact div_pos (mul_pos hρ0 (by linarith)) (by positivity)
    have hRθ_pos : 0 < bdLimRatioParam θ := by
      rw [bdLimRatioParam_def]
      exact div_pos (pow_pos (sub_pos.mpr (bdRho_lt_one hθ1)) 3) (by positivity)
    have hα_mem_star : bdOptimalSplitFraction θ ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [bdOptimalSplitFraction_def]; exact optimalSplitFraction_mem_Ioo hR1_pos hRθ_pos
    refine ⟨bdOptimalSplitFraction θ, hα_mem_star,
      tendsto_bdOptimalSplitFraction_iterated hθ0 hθ1, fun m hm_equiv ↦ ?_⟩
    set α_star := bdOptimalSplitFraction θ
    have hα_mem : α_star ∈ Set.Ioo (0 : ℝ) 1 := hα_mem_star
    have hα0 : 0 < α_star := hα_mem.1
    have h1α : 1 - α_star ≠ 0 := (sub_pos.mpr hα_mem.2).ne'
    have hm_div : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 α_star) := by
      have h1 := (Asymptotics.isEquivalent_iff_tendsto_one (eventually_ge_atTop 1 |>.mono fun n hn ↦
        mul_ne_zero hα0.ne' (Nat.cast_ne_zero.mpr (by omega)))).mp hm_equiv
      have h1' : Tendsto (fun n : ℕ ↦ α_star * ((m n : ℝ) / (α_star * (n : ℝ))))
          atTop (𝓝 α_star) := by
        simpa only [mul_one, Pi.div_apply] using h1.const_mul α_star
      refine h1'.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
      field_simp [hα0.ne', (by exact_mod_cast hn : (0 : ℝ) < n).ne']
    have hm_pos : ∀ᶠ n in atTop, 0 < m n :=
      ((tendsto_order.mp hm_div).1 (α_star / 2) (by linarith)).and (eventually_ge_atTop 1) |>.mono
        fun n ⟨h1, hn⟩ ↦ by
          have := (lt_div_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)).mp h1
          exact_mod_cast (by nlinarith : (0 : ℝ) < (m n : ℝ))
    have hmn : ∀ᶠ n in atTop, m n < n :=
      ((tendsto_order.mp hm_div).2 ((1 + α_star) / 2) (by linarith [hα_mem.2])).and
        (eventually_ge_atTop 1) |>.mono fun n ⟨h1, hn⟩ ↦ by
          have hnp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
          have := (div_lt_iff₀ hnp).mp h1
          have hα1 : α_star < 1 := hα_mem.2
          exact_mod_cast (by nlinarith : (m n : ℝ) < (n : ℝ))
    have hm_top : Tendsto m atTop atTop := by
      rw [tendsto_atTop_atTop]; intro B
      obtain ⟨N, hN⟩ := eventually_atTop.mp (((tendsto_order.mp hm_div).1 (α_star / 2)
        (by linarith)).and (eventually_ge_atTop (Nat.ceil (2 * (B : ℝ) / α_star) + 1)))
      refine ⟨N, fun n hn ↦ ?_⟩; obtain ⟨h1, h2⟩ := hN n hn
      have hge : 2 * (B : ℝ) ≤ α_star * (n : ℝ) := (div_le_iff₀ hα0).mp ((Nat.le_ceil _).trans
        (by exact_mod_cast (by omega : Nat.ceil (2 * (B : ℝ) / α_star) ≤ n)))
          |>.trans_eq (mul_comm _ _)
      have hlt' := (lt_div_iff₀ (by exact_mod_cast (by omega : 0 < n) : (0 : ℝ) < n)).mp h1
      exact_mod_cast (by linarith : (B : ℝ) ≤ (m n : ℝ))
    set V1_star := bdRho θ ^ 2 * (1 + 3 * bdRho θ) / ((1 + bdRho θ) * (1 - bdRho θ))
    set G_star := bdRho θ * (1 - bdRho θ) ^ 2 / (1 + bdRho θ)
    refine ⟨fun L ↦ ENNReal.ofReal (bdTotalVar1Eps0 L θ / (1 - α_star) +
        bdGradCovTraceEps0 L θ / α_star),
      ENNReal.ofReal (V1_star / (1 - α_star) + G_star / α_star), fun L hL ↦ ?_, ?_, ?_⟩
    · have hlim := (ENNReal.continuous_ofReal.tendsto _).comp
        (((tendsto_bdTotalVar1_nhdsWithin (L := L) (by omega) hθ0 hθ1).div_const
          (1 - α_star)).add ((tendsto_bdGradCovTrace_nhdsWithin hL hθ0 hθ1).div_const α_star))
      refine hlim.congr' (eventually_mem_set.mpr
        (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)) |>.mono fun ε hε ↦ ?_)
      have : IsMarkovKernel (bdKernel L θ ε) :=
        isMarkovKernel_bdKernel hθ0.le (by linarith) hε.1.le hε.2.le
      dsimp only [Function.comp_apply]
      rw [asymptoticMSE_bdPlugIn_eq hL hθ0 hθ1 hε.1 hε.2 (hX L hL ε hε.1 hε.2) hm_top hm_pos hmn,
        bdPlugInAMSE_eq_of_equiv hα_mem hm_equiv]
    · exact (ENNReal.continuous_ofReal.tendsto _).comp
        (((tendsto_bdTotalVar1Eps0_atTop hθ0 hθ1).div_const (1 - α_star)).add
          ((tendsto_bdGradCovTraceEps0_atTop hθ0 hθ1).div_const α_star))
    · have hV1_pos : 0 < V1_star := div_pos (mul_pos (sq_pos_of_pos hρ0) (by linarith))
        (mul_pos (by linarith) (sub_pos.mpr (bdRho_lt_one hθ1)))
      have hG_pos : 0 < G_star :=
        div_pos (mul_pos hρ0 (sq_pos_of_pos (sub_pos.mpr (bdRho_lt_one hθ1)))) (by linarith)
      have hopt_val : V1_star / (1 - α_star) + G_star / α_star =
          (Real.sqrt V1_star + Real.sqrt G_star) ^ 2 := by
        have hV0_ne : bdRho θ * (1 + bdRho θ) / (1 - bdRho θ) ≠ 0 := hV0_pos.ne'
        have hrat_eq : α_star = optimalSplitFraction V1_star G_star := by
          symm
          rw [← optimalSplitFraction_div_eq hV0_pos]
          dsimp only [α_star]
          rw [bdOptimalSplitFraction_def]
          congr 1
          · dsimp only [V1_star]; rw [bdLimRatioLookAhead_def]
            field_simp [(sub_pos.mpr (bdRho_lt_one hθ1)).ne', (by linarith : 1 + bdRho θ ≠ 0),
              hρ0.ne']
          · dsimp only [G_star]; rw [bdLimRatioParam_def]
            field_simp [(sub_pos.mpr (bdRho_lt_one hθ1)).ne', (by linarith : 1 + bdRho θ ≠ 0),
              hρ0.ne']
        rw [hrat_eq]; exact optimalSplitFraction_eval hV1_pos hG_pos
      have hsum_lt : Real.sqrt (bdLimRatioLookAhead θ) + Real.sqrt (bdLimRatioParam θ) < 1 :=
        (sqrt_bdLimRatio_add_lt_one_iff hθ0 hθ1).mpr (bdCubicPoly_bdRho_pos_of_gt hgt hθ1)
      have hs0 : 0 ≤ Real.sqrt (bdLimRatioLookAhead θ) + Real.sqrt (bdLimRatioParam θ) := by
        positivity
      have hsq_lt :
          (Real.sqrt (bdLimRatioLookAhead θ) + Real.sqrt (bdLimRatioParam θ)) ^ 2 < 1 := by
        nlinarith
      rw [hopt_val, hsq_fac]
      refine (ENNReal.ofReal_lt_ofReal_iff hV0_pos).mpr ?_
      calc (Real.sqrt (bdLimRatioLookAhead θ) + Real.sqrt (bdLimRatioParam θ)) ^ 2 *
            (bdRho θ * (1 + bdRho θ) / (1 - bdRho θ))
          < 1 * (bdRho θ * (1 + bdRho θ) / (1 - bdRho θ)) :=
            mul_lt_mul_of_pos_right hsq_lt hV0_pos
        _ = bdRho θ * (1 + bdRho θ) / (1 - bdRho θ) := one_mul _

private lemma floor_mul_isEquivalent {α : ℝ} (hα : 0 < α) :
    (fun n : ℕ ↦ ((Nat.floor (α * (n : ℝ)) : ℕ) : ℝ)) ~[atTop] fun n : ℕ ↦ α * (n : ℝ) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one (eventually_ge_atTop 1 |>.mono fun n hn ↦
    mul_ne_zero hα.ne' (Nat.cast_ne_zero.mpr (by omega)))]
  have hzero : Tendsto (fun n : ℕ ↦ ((Nat.floor (α * (n : ℝ)) : ℕ) : ℝ) / (α * (n : ℝ)) - 1)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun n : ℕ ↦ α⁻¹ * (n : ℝ)⁻¹) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hnp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hden : 0 < α * (n : ℝ) := mul_pos hα hnp
      have hfl := Nat.floor_le (mul_nonneg hα.le hnp.le)
      have hlt := Nat.lt_floor_add_one (α * (n : ℝ))
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · rw [le_sub_iff_add_le, le_div_iff₀ hden, add_mul, neg_mul,
          show α⁻¹ * (n : ℝ)⁻¹ * (α * (n : ℝ)) = 1 by field_simp [hα.ne', hnp.ne'], one_mul]
        linarith
      · rw [sub_le_iff_le_add, div_le_iff₀ hden]
        have hfl_r : ((Nat.floor (α * (n : ℝ)) : ℕ) : ℝ) ≤ α * (n : ℝ) := hfl
        have hnn : 0 ≤ α⁻¹ * (n : ℝ)⁻¹ := by positivity
        nlinarith [mul_nonneg hnn hden.le]
    · simpa only [Function.comp_apply, mul_zero] using
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul α⁻¹
  have h1 := hzero.add_const 1
  rw [zero_add] at h1
  exact h1.congr fun n ↦ by simp only [Pi.div_apply]; ring

/-- **Joint non-vacuity witness** for `prop_4_5_birth_death_comparison` across both threshold
regimes on the canonical coordinate process `Ω L _ = ℕ → Fin (L + 1)`,
`Q L ε = markovChainLaw (bdPi L θ) (bdKernel L θ ε)`, `X i ω = ω (i - 1)`:
`(θ₁ = 1 / 4 < θ̄, m₁ n = n / 2)` and `(θ̄ < θ₂ = 3 / 8 < 1 / 2, m₂ n = ⌊α*(3/8) · n⌋)`. -/
theorem prop_4_5_nonvacuous_witness :
    ∃ (thetaBar : ℝ) (θ₁ θ₂ : ℝ) (Ω : ℕ → ℝ → Type)
      (hm : ∀ L ε, MeasurableSpace (Ω L ε))
      (X₁ X₂ : ∀ L ε, ℕ → Ω L ε → Fin (L + 1)) (Q₁ Q₂ : ∀ L ε, Measure (Ω L ε))
      (m₁ m₂ : ℕ → ℕ),
      0 < θ₁ ∧ θ₁ < thetaBar ∧ thetaBar < θ₂ ∧ θ₂ < 1 / 2 ∧
      (∀ (L : ℕ), 4 ≤ L → ∀ (ε : ℝ), 0 < ε → ε < 1 →
        ∀ [IsMarkovKernel (bdKernel L θ₁ ε)],
          @IsMarkovScheme _ _ _ (hm L ε) (X₁ L ε) (bdPi L θ₁) (bdKernel L θ₁ ε) _ (Q₁ L ε)) ∧
      (∀ (L : ℕ), 4 ≤ L → ∀ (ε : ℝ), 0 < ε → ε < 1 →
        ∀ [IsMarkovKernel (bdKernel L θ₂ ε)],
          @IsMarkovScheme _ _ _ (hm L ε) (X₂ L ε) (bdPi L θ₂) (bdKernel L θ₂ ε) _ (Q₂ L ε)) ∧
      Tendsto m₁ atTop atTop ∧ (∀ᶠ n in atTop, 0 < m₁ n) ∧ (∀ᶠ n in atTop, m₁ n < n) ∧
      ((fun n : ℕ ↦ (m₂ n : ℝ)) ~[atTop] fun n : ℕ ↦ bdOptimalSplitFraction θ₂ * (n : ℝ)) := by
  classical
  have hmem := bdThresholdTheta_mem_Ioo
  let θ₁ : ℝ := 1 / 4
  let θ₂ : ℝ := 3 / 8
  let Ω : ℕ → ℝ → Type := fun L _ ↦ ℕ → Fin (L + 1)
  let hm : ∀ L ε, MeasurableSpace (Ω L ε) := fun _ _ ↦ inferInstance
  let X₁ : ∀ L ε, ℕ → Ω L ε → Fin (L + 1) := fun _ _ i ω ↦ ω (i - 1)
  let X₂ : ∀ L ε, ℕ → Ω L ε → Fin (L + 1) := fun _ _ i ω ↦ ω (i - 1)
  let Q₁ : ∀ L ε, Measure (Ω L ε) := fun L ε ↦
    if h : 0 ≤ ε ∧ ε ≤ 1 then
      have : IsMarkovKernel (bdKernel L θ₁ ε) :=
        isMarkovKernel_bdKernel (by norm_num : (0 : ℝ) ≤ θ₁) (by norm_num) h.1 h.2
      markovChainLaw (bdPi L θ₁) (bdKernel L θ₁ ε)
    else 0
  let Q₂ : ∀ L ε, Measure (Ω L ε) := fun L ε ↦
    if h : 0 ≤ ε ∧ ε ≤ 1 then
      have : IsMarkovKernel (bdKernel L θ₂ ε) :=
        isMarkovKernel_bdKernel (by norm_num : (0 : ℝ) ≤ θ₂) (by norm_num) h.1 h.2
      markovChainLaw (bdPi L θ₂) (bdKernel L θ₂ ε)
    else 0
  let m₁ : ℕ → ℕ := fun n ↦ n / 2
  let m₂ : ℕ → ℕ := fun n ↦ Nat.floor (bdOptimalSplitFraction θ₂ * (n : ℝ))
  have hθ₁0 : (0 : ℝ) < θ₁ := by norm_num [θ₁]
  have hθ₁_lt : θ₁ < bdThresholdTheta :=
    lt_trans (by norm_num [θ₁] : θ₁ < 289 / 1000) hmem.1
  have hθ₂_gt : bdThresholdTheta < θ₂ :=
    lt_trans hmem.2 (by norm_num [θ₂] : (290 / 1000 : ℝ) < θ₂)
  have hθ₂0 : (0 : ℝ) < θ₂ := by norm_num [θ₂]
  have hθ₂1 : θ₂ < 1 / 2 := by norm_num [θ₂]
  have hρ₂0 : 0 < bdRho θ₂ := bdRho_pos hθ₂0 (by norm_num [θ₂])
  have hR₁_pos : 0 < bdLimRatioLookAhead θ₂ := by
    rw [bdLimRatioLookAhead_def]; exact div_pos (mul_pos hρ₂0 (by linarith)) (by positivity)
  have hRθ_pos : 0 < bdLimRatioParam θ₂ := by
    rw [bdLimRatioParam_def]
    exact div_pos (pow_pos (sub_pos.mpr (bdRho_lt_one hθ₂1)) 3) (by positivity)
  have hα₂_pos : 0 < bdOptimalSplitFraction θ₂ := by
    rw [bdOptimalSplitFraction_def]; exact (optimalSplitFraction_mem_Ioo hR₁_pos hRθ_pos).1
  refine ⟨bdThresholdTheta, θ₁, θ₂, Ω, hm, X₁, X₂, Q₁, Q₂, m₁, m₂, hθ₁0, hθ₁_lt, hθ₂_gt,
    hθ₂1, fun L _ ε hε0 hε1 _ ↦ ?_, fun L _ ε hε0 hε1 _ ↦ ?_,
    tendsto_atTop_atTop.mpr fun B ↦ ⟨2 * B, fun n hn ↦ by dsimp only [m₁]; omega⟩,
    eventually_ge_atTop 2 |>.mono fun n hn ↦ by dsimp only [m₁]; omega,
    eventually_ge_atTop 2 |>.mono fun n hn ↦ by dsimp only [m₁]; omega,
    floor_mul_isEquivalent hα₂_pos⟩
  · dsimp only [Q₁, X₁]
    rw [dite_eq_left ⟨hε0.le, hε1.le⟩, isMarkovScheme_iff]
    refine ⟨(Measurable.of_eval fun j ↦ measurable_pi_apply j).aemeasurable, ?_⟩
    have hid : (fun (ω : ℕ → Fin (L + 1)) (j : ℕ) ↦ ω (j + 1 - 1)) = id := by
      ext ω j; simp
    rw [hid, Measure.map_id]
  · dsimp only [Q₂, X₂]
    rw [dite_eq_left ⟨hε0.le, hε1.le⟩, isMarkovScheme_iff]
    refine ⟨(Measurable.of_eval fun j ↦ measurable_pi_apply j).aemeasurable, ?_⟩
    have hid : (fun (ω : ℕ → Fin (L + 1)) (j : ℕ) ↦ ω (j + 1 - 1)) = id := by
      ext ω j; simp
    rw [hid, Measure.map_id]

end Proposition4_5

end Papers.arxiv_2610_04069

end
end
