module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Devran Kara, "Reinforcement Learning
   with Function Approximation for Non-Markov Processes", arXiv:2601.00151 (v1),
   https://arxiv.org/abs/2601.00151. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00151.StochasticApproxMatrix

import PaperLib.Statistics.TimeSeries.MixingCovariance
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Uniform $L^2$ Gordin Bounds from Strong $\alpha$-Mixing (Lemma 1)

Formalizes Lemma 1 of Section 2.1 of `arXiv:2601.00151v1`: summable square-root strong
$\alpha$-mixing coefficients together with $L^2$ Gordin bounds at time $0$ imply uniform $L^2$
Gordin bounds across all $t \in \mathbb{N}$ and `IsPoissonErgodic`, under standard Lean axioms.

## Source correspondence

- `linear_pomdp_arxiv.tex` (`arXiv:2601.00151v1`), Section 2.1
  (`\label{mixing_assmp}`, Lemma 1).

## Formalization notes

None in this module; see `Papers/arxiv-2601.00151/README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2601_00151

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Lemma 1: Uniform $L^2$ Gordin Series Bounds from Strong $\alpha$-Mixing -/

section Lemma1MixingToGordin

private lemma natPastSigma_le {Ω α : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace α]
    {Z : ℕ → Ω → α} (hZ : ∀ t, Measurable (Z t)) (j : ℕ) : natPastSigma Z j ≤ mΩ := by
  rw [natPastSigma_def]; exact iSup₂_le fun t _ ↦ (hZ t).comap_le

private lemma natFutureSigma_le {Ω α : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace α]
    {Z : ℕ → Ω → α} (hZ : ∀ t, Measurable (Z t)) (j : ℕ) : natFutureSigma Z j ≤ mΩ := by
  rw [natFutureSigma_def]; exact iSup₂_le fun t _ ↦ (hZ t).comap_le

private lemma measurable_natFutureSigma_self {Ω α : Type*} [MeasurableSpace α]
    (Z : ℕ → Ω → α) (j : ℕ) : Measurable[natFutureSigma Z j] (Z j) := by
  rw [natFutureSigma_def]
  exact (comap_measurable (Z j)).mono (le_iSup₂_of_le j le_rfl le_rfl) le_rfl

private lemma alphaMixing_le_natStrongMixingCoeff {Ω α : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → α}
    (hZ : ∀ t, Measurable (Z t)) (j k : ℕ) :
    alphaMixing (natPastSigma Z j) (natFutureSigma Z (j + k)) P ≤ natStrongMixingCoeff P Z k := by
  rw [natStrongMixingCoeff_def]
  refine le_ciSup (f := fun m : ℕ ↦
    alphaMixing (natPastSigma Z m) (natFutureSigma Z (m + k)) P) ⟨1 / 4, ?_⟩ j
  rintro _ ⟨m, rfl⟩; exact alphaMixing_le_quarter (natPastSigma_le hZ m)

private lemma natStrongMixingCoeff_nonneg {Ω α : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → α}
    (hZ : ∀ t, Measurable (Z t)) (k : ℕ) : 0 ≤ natStrongMixingCoeff P Z k :=
  (alphaMixing_nonneg _ _ P).trans (alphaMixing_le_natStrongMixingCoeff hZ 0 k)

private lemma ae_abs_condExp_le_of_bdd {Ω : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (hm : m ≤ mΩ) {f : Ω → ℝ} {M : ℝ}
    (hf : Integrable f P) (hb : ∀ ω, |f ω| ≤ M) : ∀ᵐ ω ∂P, |P[f | m] ω| ≤ M := by
  have h1 : (fun _ : Ω ↦ -M) ≤ᵐ[P] P[f | m] := by
    simpa only [condExp_const hm (-M)] using
      condExp_mono (m := m) (integrable_const (-M)) hf (ae_of_all _ fun ω ↦ (abs_le.mp (hb ω)).1)
  have h2 : P[f | m] ≤ᵐ[P] fun _ : Ω ↦ M := by
    simpa only [condExp_const hm M] using
      condExp_mono (m := m) hf (integrable_const M) (ae_of_all _ fun ω ↦ (abs_le.mp (hb ω)).2)
  filter_upwards [h1, h2] with ω hlo hhi using abs_le.mpr ⟨hlo, hhi⟩

private lemma ennreal_le_one_add_sq (y : ℝ≥0∞) : y ≤ 1 + y ^ 2 := by
  rcases le_or_gt y 1 with hy | hy
  · exact hy.trans le_self_add
  · exact (by rw [sq]; simpa using mul_le_mul_right hy.le y : y ≤ y ^ 2).trans le_add_self


private lemma bdd_l2_coordGordin_of_mixing
    {Ω α ι : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace α] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {π : Measure α} [IsProbabilityMeasure π] {Z : ℕ → Ω → α}
    (hℱ_past : ∀ t, ℱ t ≤ natPastSigma Z t) (hZ : ∀ t, Measurable (Z t))
    {f : ι → α → ℝ} (hf_meas : ∀ idx, Measurable (f idx))
    {M : ℝ} (hM : 0 ≤ M) (hf_bdd : ∀ idx z, |f idx z| ≤ M)
    (hsum_alpha : Summable fun k : ℕ ↦ √(natStrongMixingCoeff P Z k))
    (hL1_zero : ∫⁻ ω, (∑' m : ℕ, ENNReal.ofReal
      (√(∑ idx : ι, (P[fun ω' ↦ f idx (Z m ω') | ℱ 0] ω - ∫ z, f idx z ∂π) ^ 2))) ∂P < ⊤) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℕ,
      ∫⁻ ω, (∑' k : ℕ, ENNReal.ofReal
        (√(∑ idx : ι, (P[fun ω' ↦ f idx (Z (t + k) ω') | ℱ t] ω -
          ∫ z, f idx z ∂π) ^ 2))) ^ 2 ∂P ≤ ENNReal.ofReal (B ^ 2) := by
  classical
  let μf : ι → ℝ := fun idx ↦ ∫ z, f idx z ∂π
  have hμf_bdd : ∀ idx, |μf idx| ≤ M := fun idx ↦ by
    have hnorm : |μf idx| ≤ ∫ z, |f idx z| ∂π := by
      simpa [μf, Real.norm_eq_abs] using norm_integral_le_integral_norm (f idx)
    exact hnorm.trans ((integral_mono (Integrable.of_bound
      (continuous_abs.measurable.comp (hf_meas idx)).aestronglyMeasurable M
      (ae_of_all _ fun z ↦ by simpa [Real.norm_eq_abs] using hf_bdd idx z))
      (integrable_const M) (hf_bdd idx)).trans_eq (by simp))
  let g : ι → ℕ → Ω → ℝ := fun idx m ω ↦ f idx (Z m ω) - μf idx
  have hg_fut : ∀ idx m, StronglyMeasurable[natFutureSigma Z m] (g idx m) := fun idx m ↦
    ((hf_meas idx).comp (measurable_natFutureSigma_self Z m)).stronglyMeasurable.sub
      stronglyMeasurable_const
  have hg_meas : ∀ idx m, Measurable (g idx m) := fun idx m ↦
    ((hf_meas idx).comp (hZ m)).fun_sub measurable_const
  have hg_bdd : ∀ idx m ω, |g idx m ω| ≤ 2 * M := fun idx m ω ↦ by
    dsimp [g]; linarith [abs_sub (f idx (Z m ω)) (μf idx), hf_bdd idx (Z m ω), hμf_bdd idx]
  have hg_int : ∀ idx m, Integrable (g idx m) P := fun idx m ↦
    Integrable.of_bound (hg_meas idx m).aestronglyMeasurable (2 * M)
      (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hg_bdd idx m ω)
  let h : ι → ℕ → ℕ → Ω → ℝ := fun idx t k ω ↦ P[g idx (t + k) | ℱ t] ω
  have hh_L2 : ∀ idx t k, MemLp (h idx t k) 2 P := fun idx t k ↦
    MemLp.of_bound (stronglyMeasurable_condExp.mono (ℱ.le t)).aestronglyMeasurable (2 * M)
      (by simpa [Real.norm_eq_abs] using
        ae_abs_condExp_le_of_bdd (ℱ.le t) (hg_int idx (t + k)) (hg_bdd idx (t + k)))
  let e : ℕ → ℕ → Ω → ℝ := fun t k ω ↦
    √(∑ idx : ι, (P[fun ω' ↦ f idx (Z (t + k) ω') | ℱ t] ω - μf idx) ^ 2)
  have hh_ae : ∀ idx t k, h idx t k =ᵐ[P]
      fun ω ↦ P[fun ω' ↦ f idx (Z (t + k) ω') | ℱ t] ω - μf idx := fun idx t k ↦ by
    have hfZ_int : Integrable (fun ω' ↦ f idx (Z (t + k) ω')) P :=
      Integrable.of_bound ((hf_meas idx).comp (hZ (t + k))).aestronglyMeasurable M
        (ae_of_all _ fun ω' ↦ by simpa [Real.norm_eq_abs] using hf_bdd idx (Z (t + k) ω'))
    filter_upwards [condExp_sub hfZ_int (integrable_const (μf idx)) (ℱ t)] with ω hsub
    change P[(fun ω' ↦ f idx (Z (t + k) ω')) - fun _ ↦ μf idx | ℱ t] ω = _
    rw [hsub, Pi.sub_apply, condExp_const (ℱ.le t)]
  have he_ae : ∀ t k, (fun ω ↦ √(∑ idx : ι, (h idx t k ω) ^ 2)) =ᵐ[P] e t k := fun t k ↦ by
    filter_upwards [ae_all_iff.mpr fun idx ↦ hh_ae idx t k] with ω hω
    exact congrArg Real.sqrt (Finset.sum_congr rfl fun idx _ ↦ by rw [hω idx])
  have he_meas : ∀ t k, Measurable (e t k) := fun t k ↦
    Real.continuous_sqrt.measurable.comp (Finset.measurable_sum Finset.univ fun idx _ ↦
      ((stronglyMeasurable_condExp.mono (ℱ.le t)).measurable.fun_sub measurable_const).pow_const 2)
  have he_L2 : ∀ t k, MemLp (e t k) 2 P := fun t k ↦ by
    refine MemLp.of_bound (he_meas t k).aestronglyMeasurable
      (√(Fintype.card ι : ℝ) * (2 * M)) ?_
    filter_upwards [he_ae t k, ae_all_iff.mpr fun idx ↦
      ae_abs_condExp_le_of_bdd (ℱ.le t) (hg_int idx (t + k)) (hg_bdd idx (t + k))] with ω heω hbω
    rw [Real.norm_eq_abs, ← heω, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hsum : ∑ idx : ι, (h idx t k ω) ^ 2 ≤ (Fintype.card ι : ℝ) * (2 * M) ^ 2 := by
      refine (Finset.sum_le_sum (g := fun _ : ι ↦ (2 * M) ^ 2) fun idx _ ↦ ?_).trans_eq (by simp)
      rw [← sq_abs (h idx t k ω)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hbω idx) 2
    exact (Real.sqrt_le_sqrt hsum).trans_eq
      (by rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by positivity)])
  let meanNorm : ℕ → ℝ := fun m ↦ √(∑ idx : ι, (∫ ω, g idx m ω ∂P) ^ 2)
  have he_eLpNorm_le : ∀ t k, eLpNorm (e t k) 2 P ≤ ENNReal.ofReal
      (4 * √(Fintype.card ι : ℝ) * M * √(natStrongMixingCoeff P Z k) + meanNorm (t + k)) := by
    intro t k
    have hidx_int : ∀ idx, ∫ ω, (h idx t k ω) ^ 2 ∂P ≤
        16 * M ^ 2 * natStrongMixingCoeff P Z k + (∫ ω, g idx (t + k) ω ∂P) ^ 2 := fun idx ↦ by
      have hh_bdd := ae_abs_condExp_le_of_bdd (ℱ.le t) (hg_int idx (t + k)) (hg_bdd idx (t + k))
      have hg_L2 : MemLp (g idx (t + k)) 2 P :=
        MemLp.of_bound (hg_meas idx (t + k)).aestronglyMeasurable (2 * M)
          (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hg_bdd idx (t + k) ω)
      have hgh_int : Integrable (g idx (t + k) * h idx t k) P :=
        ((hh_L2 idx t k).integrable_mul hg_L2).congr (ae_of_all _ fun _ ↦ mul_comm _ _)
      have hpull := condExp_mul_of_stronglyMeasurable_right
        (stronglyMeasurable_condExp (m := ℱ t)) hgh_int (hg_int idx (t + k))
      have hsq_eq : ∫ ω, (h idx t k ω) ^ 2 ∂P = ∫ ω, g idx (t + k) ω * h idx t k ω ∂P :=
        (integral_congr_ae (ae_of_all _ fun ω ↦ by dsimp [h]; ring)).trans
          ((integral_congr_ae hpull.symm).trans (integral_condExp (ℱ.le t)))
      have hmean_eq : ∫ ω, h idx t k ω ∂P = ∫ ω, g idx (t + k) ω ∂P := integral_condExp (ℱ.le t)
      have hcov_id : ∫ ω, g idx (t + k) ω * h idx t k ω ∂P =
          cov[h idx t k, g idx (t + k); P] + (∫ ω, g idx (t + k) ω ∂P) ^ 2 := by
        rw [covariance_eq_sub (hh_L2 idx t k) hg_L2, hmean_eq]
        have hcomm : ∫ ω, (h idx t k * g idx (t + k)) ω ∂P =
            ∫ ω, g idx (t + k) ω * h idx t k ω ∂P :=
          integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)
        linarith
      have hcov_le : |cov[h idx t k, g idx (t + k); P]| ≤
          4 * alphaMixing (natPastSigma Z t) (natFutureSigma Z (t + k)) P * (2 * M) * (2 * M) :=
        abs_covariance_le_four_mul_alphaMixing (μ := P) (natPastSigma_le hZ t)
          (natFutureSigma_le hZ (t + k)) (stronglyMeasurable_condExp.mono (hℱ_past t))
          (hg_fut idx (t + k)) hh_bdd (ae_of_all _ (hg_bdd idx (t + k)))
      have hmix_le := alphaMixing_le_natStrongMixingCoeff (P := P) hZ t k
      have hM2 : 0 ≤ 16 * M ^ 2 := by positivity
      nlinarith [le_abs_self (cov[h idx t k, g idx (t + k); P])]
    let R : ℝ := 4 * √(Fintype.card ι : ℝ) * M * √(natStrongMixingCoeff P Z k) + meanNorm (t + k)
    have hR0 : 0 ≤ R := by dsimp [R, meanNorm]; positivity
    have he_sq_int : ∫ ω, (e t k ω) ^ 2 ∂P ≤ R ^ 2 := by
      have hae_sq : (fun ω ↦ (e t k ω) ^ 2) =ᵐ[P] fun ω ↦ ∑ idx : ι, (h idx t k ω) ^ 2 := by
        filter_upwards [he_ae t k] with ω hω
        rw [← hω, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      rw [integral_congr_ae hae_sq,
        integral_finsetSum Finset.univ fun idx _ ↦ (hh_L2 idx t k).integrable_sq]
      refine (Finset.sum_le_sum fun idx _ ↦ hidx_int idx).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Real.sq_sqrt (Finset.sum_nonneg fun idx _ ↦ sq_nonneg (∫ ω, g idx (t + k) ω ∂P))]
      have hcard := Real.sq_sqrt (Nat.cast_nonneg (Fintype.card ι))
      have hmix_sq := Real.sq_sqrt (natStrongMixingCoeff_nonneg (P := P) hZ k)
      have ha0 : 0 ≤ 4 * √(Fintype.card ι : ℝ) * M * √(natStrongMixingCoeff P Z k) := by positivity
      have hb0 : 0 ≤ meanNorm (t + k) := Real.sqrt_nonneg _
      have hsq_prod : (4 * √(Fintype.card ι : ℝ) * M * √(natStrongMixingCoeff P Z k)) ^ 2 =
          (Fintype.card ι : ℝ) * (16 * M ^ 2 * natStrongMixingCoeff P Z k) := by
        ring_nf; rw [hcard, hmix_sq]; ring
      dsimp [R, meanNorm] at *; nlinarith
    refine ennreal_le_of_sq_le_sq ?_
    rw [← lintegral_ofReal_sq_eq_eLpNorm_sq (he_L2 t k).aestronglyMeasurable
      (fun _ ↦ Real.sqrt_nonneg _)]
    have hpow : ∀ ω, (ENNReal.ofReal (e t k ω)) ^ 2 = ENNReal.ofReal ((e t k ω) ^ 2) :=
      fun ω ↦ (ENNReal.ofReal_pow (Real.sqrt_nonneg _) 2).symm
    simp_rw [hpow]
    rw [← ofReal_integral_eq_lintegral_ofReal (he_L2 t k).integrable_sq
      (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact (ENNReal.ofReal_le_ofReal he_sq_int).trans_eq (ENNReal.ofReal_pow hR0 2)
  have hmean_le_e0 : ∀ m : ℕ, meanNorm m ≤ ∫ ω, e 0 m ω ∂P := fun m ↦ by
    let H : Ω → EuclideanSpace ℝ ι := fun ω ↦
      ∑ idx : ι, h idx 0 m ω • EuclideanSpace.single idx (1 : ℝ)
    have hH_int : Integrable H P := integrable_finsetSum Finset.univ fun idx _ ↦
      (integrable_condExp (m := ℱ 0)).smul_const (EuclideanSpace.single idx (1 : ℝ))
    have hH_ofLp : ∀ ω idx, (H ω).ofLp idx = h idx 0 m ω := fun ω idx ↦ by simp [H, Pi.single_apply]
    have hH_norm : (fun ω ↦ ‖H ω‖) =ᵐ[P] e 0 m := by
      filter_upwards [he_ae 0 m] with ω hω
      rw [← hω, EuclideanSpace.norm_eq]; simp [hH_ofLp, Real.norm_eq_abs, sq_abs]
    have hcoord : ∀ idx, (∫ ω, H ω ∂P).ofLp idx = ∫ ω, g idx m ω ∂P := fun idx ↦ by
      have hc := (EuclideanSpace.proj idx).integral_comp_comm hH_int
      simp_rw [show ∀ ω, EuclideanSpace.proj idx (H ω) = h idx 0 m ω from fun ω ↦ hH_ofLp ω idx]
        at hc
      exact hc.symm.trans (by simpa only [h, Nat.zero_add] using integral_condExp (ℱ.le 0))
    rw [show meanNorm m = ‖∫ ω, H ω ∂P‖ by
      rw [EuclideanSpace.norm_eq]; exact congrArg Real.sqrt
        (Finset.sum_congr rfl fun idx _ ↦ by simp [hcoord idx, sq_abs]),
      ← integral_congr_ae hH_norm]
    exact norm_integral_le_integral_norm H
  let L0 : ℝ := (∫⁻ ω, (∑' m : ℕ, ENNReal.ofReal (e 0 m ω)) ∂P).toReal
  have hmean_sum_le : ∀ t N : ℕ, ∑ k ∈ Finset.range N, meanNorm (t + k) ≤ L0 := fun t N ↦ by
    let emb : ℕ ↪ ℕ := ⟨fun k ↦ t + k, fun _ _ h ↦ Nat.add_left_cancel h⟩
    have hsub : ∑ k ∈ Finset.range N, meanNorm (t + k) ≤
        ∑ m ∈ Finset.range (t + N), meanNorm m := by
      have hmap : ∑ k ∈ Finset.range N, meanNorm (t + k) =
          ∑ m ∈ (Finset.range N).map emb, meanNorm m :=
        (Finset.sum_map (Finset.range N) emb meanNorm).symm
      rw [hmap]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_) fun _ _ _ ↦ Real.sqrt_nonneg _
      rcases Finset.mem_map.mp hm with ⟨k, hk, rfl⟩
      exact Finset.mem_range.mpr (by change t + k < t + N; linarith [Finset.mem_range.mp hk])
    have hint_sum : ∑ m ∈ Finset.range (t + N), meanNorm m ≤
        ∫ ω, (∑ m ∈ Finset.range (t + N), e 0 m ω) ∂P := by
      rw [integral_finsetSum _ fun m _ ↦ (he_L2 0 m).integrable one_le_two]
      exact Finset.sum_le_sum fun m _ ↦ hmean_le_e0 m
    have henn : ENNReal.ofReal (∫ ω, (∑ m ∈ Finset.range (t + N), e 0 m ω) ∂P) ≤
        ENNReal.ofReal L0 := by
      rw [ofReal_integral_eq_lintegral_ofReal
        (integrable_finsetSum _ fun m _ ↦ (he_L2 0 m).integrable one_le_two)
        (ae_of_all _ fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _),
        ENNReal.ofReal_toReal (by simpa only [e, μf, Nat.zero_add] using hL1_zero.ne)]
      exact lintegral_mono fun ω ↦ by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.sqrt_nonneg _]; exact sum_le_tsum _
    exact hsub.trans (hint_sum.trans
      ((ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp henn))
  let B : ℝ := 4 * √(Fintype.card ι : ℝ) * M * (∑' k : ℕ, √(natStrongMixingCoeff P Z k)) + L0
  have hB0 : 0 ≤ B := add_nonneg (mul_nonneg (by positivity)
    (tsum_nonneg fun _ ↦ Real.sqrt_nonneg _)) ENNReal.toReal_nonneg
  refine ⟨B, hB0, fun t ↦ ?_⟩
  let S : ℕ → Ω → ℝ := fun N ω ↦ ∑ k ∈ Finset.range N, e t k ω
  have hS_tri : ∀ N : ℕ, eLpNorm (S N) 2 P ≤ ∑ k ∈ Finset.range N, eLpNorm (e t k) 2 P := fun N ↦ by
    induction N with
    | zero => rw [show S 0 = 0 by ext; simp [S], eLpNorm_zero, Finset.sum_range_zero]
    | succ m ih =>
      rw [show S (m + 1) = S m + e t m by ext; simp [S, Finset.sum_range_succ],
        Finset.sum_range_succ]
      exact (eLpNorm_add_le one_le_two).trans (add_le_add_left ih _)
  have hS_sq : ∀ N : ℕ, ∫⁻ ω, (ENNReal.ofReal (S N ω)) ^ 2 ∂P ≤ ENNReal.ofReal (B ^ 2) := fun N ↦ by
    have hSN_meas : AEStronglyMeasurable (S N) P := by
      rw [show S N = ∑ k ∈ Finset.range N, e t k by ext; simp [S]]
      exact Finset.aestronglyMeasurable_sum _ fun k _ ↦ (he_L2 t k).aestronglyMeasurable
    have hS_eLp : eLpNorm (S N) 2 P ≤ ENNReal.ofReal B := by
      refine (hS_tri N).trans ((Finset.sum_le_sum fun k _ ↦ he_eLpNorm_le t k).trans ?_)
      rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦
        add_nonneg (by positivity) (Real.sqrt_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have h1 := mul_le_mul_of_nonneg_left
        (hsum_alpha.sum_le_tsum (Finset.range N) fun _ _ ↦ Real.sqrt_nonneg _)
        (show 0 ≤ 4 * √(Fintype.card ι : ℝ) * M by positivity)
      linarith [hmean_sum_le t N]
    rw [lintegral_ofReal_sq_eq_eLpNorm_sq hSN_meas
      (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)]
    exact (pow_le_pow_left' hS_eLp 2).trans_eq (ENNReal.ofReal_pow hB0 2).symm
  have hS_mono : ∀ ω, Monotone (fun N : ℕ ↦ (ENNReal.ofReal (S N ω)) ^ 2) := fun ω m n hmn ↦
    pow_le_pow_left' (ENNReal.ofReal_le_ofReal (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono hmn) fun _ _ _ ↦ Real.sqrt_nonneg _)) 2
  have hsup_eq : ∀ ω, (⨆ N : ℕ, (ENNReal.ofReal (S N ω)) ^ 2) =
      (∑' k : ℕ, ENNReal.ofReal (e t k ω)) ^ 2 := fun ω ↦ by
    have htend : Tendsto (fun N : ℕ ↦ ENNReal.ofReal (S N ω)) atTop
        (𝓝 (∑' k : ℕ, ENNReal.ofReal (e t k ω))) :=
      (ENNReal.tendsto_nat_tsum _).congr fun N ↦
        (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.sqrt_nonneg _).symm
    have htend_sq : Tendsto (fun N ↦ (ENNReal.ofReal (S N ω)) ^ 2) atTop
        (𝓝 ((∑' k : ℕ, ENNReal.ofReal (e t k ω)) ^ 2)) := by
      rcases eq_or_ne (∑' k : ℕ, ENNReal.ofReal (e t k ω)) 0 with hc | hc
      · rw [hc] at htend ⊢; rw [zero_pow two_ne_zero, ENNReal.tendsto_nhds_zero]
        intro ε hε
        filter_upwards [(ENNReal.tendsto_nhds_zero.mp htend) (min ε 1) (lt_min hε one_pos)]
          with n hn
        rw [sq]
        exact (mul_le_mul' hn (hn.trans (min_le_right _ _))).trans
          (by rw [mul_one]; exact min_le_left _ _)
      · simpa only [sq] using ENNReal.Tendsto.mul htend (Or.inl hc) htend (Or.inl hc)
    exact tendsto_nhds_unique (tendsto_atTop_iSup (hS_mono ω)) htend_sq
  rw [← funext hsup_eq, lintegral_iSup' (fun N ↦
    ((Finset.measurable_sum (Finset.range N) fun k _ ↦ he_meas t k).ennreal_ofReal.pow_const
      2).aemeasurable) (ae_of_all _ hS_mono)]
  exact iSup_le hS_sq

/-- **Lemma 1**: Under the strong-mixing assumption `IsMixingAssmp` ($\|Y_0^A\|_2 < \infty$,
$\|Y_0^b\|_2 < \infty$, and $\sum_{k=0}^\infty \sqrt{\alpha(k)} < \infty$), natural filtration
adaptedness $\mathcal{F}_t \le \mathcal{F}_t^-$, and bounded measurable $A(z)$ and $b(z)$, both
Gordin series $Y_t^A$ and $Y_t^b$ are uniformly bounded in $L^2(P)$ over all $t \in \mathbb{N}$. -/
theorem bdd_l2_gordin_of_isMixingAssmp
    {Ω α : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace α] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {π : Measure α} [IsProbabilityMeasure π]
    {A_fn : α → Matrix (Fin d) (Fin d) ℝ} {b_fn : α → EuclideanSpace ℝ (Fin d)}
    {Z : ℕ → Ω → α}
    (hℱ_past : ∀ t : ℕ, ℱ t ≤ natPastSigma Z t) (hZ_meas : ∀ t : ℕ, Measurable (Z t))
    (hA_meas : ∀ i j : Fin d, Measurable fun z ↦ A_fn z i j)
    (hb_meas : ∀ i : Fin d, Measurable fun z ↦ (b_fn z).ofLp i)
    (hbdd : ∃ K : ℝ, 0 ≤ K ∧ (∀ z : α, spectralNorm (A_fn z) ≤ K) ∧ (∀ z : α, ‖b_fn z‖ ≤ K))
    (hMix : IsMixingAssmp P ℱ π A_fn b_fn Z) :
    (∃ B : ℝ, 0 ≤ B ∧
      ∀ t : ℕ, ∫⁻ ω, (ennrealGordinMatrixSum P ℱ π A_fn Z t ω) ^ 2 ∂P ≤ ENNReal.ofReal (B ^ 2)) ∧
    (∃ B : ℝ, 0 ≤ B ∧
      ∀ t : ℕ, ∫⁻ ω, (ennrealGordinVecSum P ℱ π b_fn Z t ω) ^ 2 ∂P ≤ ENNReal.ofReal (B ^ 2)) := by
  obtain ⟨K, hK0, hAK, hbK⟩ := hbdd
  constructor
  · have hF_eq : ∀ (t k : ℕ) (ω : Ω),
        frobeniusNorm (condExpMatrix P (ℱ t) (fun ω' ↦ A_fn (Z (t + k) ω')) ω -
          statMeanMatrix π A_fn) =
        √(∑ p : Fin d × Fin d, (P[fun ω' ↦ A_fn (Z (t + k) ω') p.1 p.2 | ℱ t] ω -
          ∫ z, A_fn z p.1 p.2 ∂π) ^ 2) := fun t k ω ↦ by
      rw [frobeniusNorm_def, Fintype.sum_prod_type]
      simp [condExpMatrix_apply, statMeanMatrix_apply]
    have hL1_A : ∫⁻ ω, (∑' m : ℕ, ENNReal.ofReal
        (√(∑ p : Fin d × Fin d, (P[fun ω' ↦ A_fn (Z m ω') p.1 p.2 | ℱ 0] ω -
          ∫ z, A_fn z p.1 p.2 ∂π) ^ 2))) ∂P < ⊤ := by
      have hle_pt : ∀ ω, (∑' m : ℕ, ENNReal.ofReal
          (√(∑ p : Fin d × Fin d, (P[fun ω' ↦ A_fn (Z m ω') p.1 p.2 | ℱ 0] ω -
            ∫ z, A_fn z p.1 p.2 ∂π) ^ 2))) ≤
          ENNReal.ofReal (√(d : ℝ)) * ennrealGordinMatrixSum P ℱ π A_fn Z 0 ω := fun ω ↦ by
        rw [ennrealGordinMatrixSum_def, ← ENNReal.tsum_mul_left]
        refine tsum_le_tsum fun m ↦ ?_
        have h0m := hF_eq 0 m ω
        simp only [Nat.zero_add] at h0m ⊢
        rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← h0m]
        exact ENNReal.ofReal_le_ofReal (frobeniusNorm_le_sqrt_mul_spectralNorm _)
      have hY0_L1 : ∫⁻ ω, ennrealGordinMatrixSum P ℱ π A_fn Z 0 ω ∂P < ⊤ :=
        (lintegral_mono fun _ ↦ ennreal_le_one_add_sq _).trans_lt (by
          rw [lintegral_add_left measurable_const]
          exact ENNReal.add_lt_top.mpr ⟨by simp, hMix.l2_zero_A⟩)
      refine (lintegral_mono hle_pt).trans_lt ?_
      rw [lintegral_const_mul _ ((measurable_ennrealGordinMatrixSum P ℱ π A_fn Z 0).mono
        (ℱ.le 0) le_rfl)]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hY0_L1
    obtain ⟨B, hB0, hB⟩ := bdd_l2_coordGordin_of_mixing hℱ_past hZ_meas
      (fun p : Fin d × Fin d ↦ hA_meas p.1 p.2) hK0
      (fun p z ↦ (abs_apply_le_spectralNorm (A_fn z) p.1 p.2).trans (hAK z))
      hMix.summable_sqrt_alpha hL1_A
    refine ⟨B, hB0, fun t ↦ (lintegral_mono fun ω ↦ pow_le_pow_left' ?_ 2).trans (hB t)⟩
    rw [ennrealGordinMatrixSum_def]
    exact tsum_le_tsum fun k ↦ ENNReal.ofReal_le_ofReal
      (hF_eq t k ω ▸ spectralNorm_le_frobeniusNorm _)
  · have hfb_bdd : ∀ (i : Fin d) (z : α), |(b_fn z).ofLp i| ≤ K := fun i z ↦ by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (b_fn z) i).trans (hbK z)
    have hb_int_π : Integrable b_fn π := Integrable.of_bound
      (stronglyMeasurable_euclidean_of_coord hb_meas).aestronglyMeasurable K (ae_of_all _ hbK)
    have hsum_ae : ∀ t : ℕ, ennrealGordinVecSum P ℱ π b_fn Z t =ᵐ[P]
        fun ω ↦ ∑' k : ℕ, ENNReal.ofReal
          (√(∑ i : Fin d, (P[fun ω' ↦ (b_fn (Z (t + k) ω')).ofLp i | ℱ t] ω -
            ∫ z, (b_fn z).ofLp i ∂π) ^ 2)) := fun t ↦ by
      have hcoord : ∀ k : ℕ, ∀ i : Fin d,
          (fun ω ↦ (P[fun ω' ↦ b_fn (Z (t + k) ω') | ℱ t] ω - statMeanVec π b_fn).ofLp i) =ᵐ[P]
            fun ω ↦ P[fun ω' ↦ (b_fn (Z (t + k) ω')).ofLp i | ℱ t] ω -
              ∫ z, (b_fn z).ofLp i ∂π := fun k i ↦ by
        let proj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i
        have hbZ_int : Integrable (fun ω' ↦ b_fn (Z (t + k) ω')) P := Integrable.of_bound
          (stronglyMeasurable_euclidean_of_coord fun j ↦
            (hb_meas j).comp (hZ_meas (t + k))).aestronglyMeasurable K
          (ae_of_all _ fun ω' ↦ hbK (Z (t + k) ω'))
        have hmean_i : (statMeanVec π b_fn).ofLp i = ∫ z, (b_fn z).ofLp i ∂π := by
          rw [statMeanVec_def]; exact (proj.integral_comp_comm hb_int_π).symm
        filter_upwards [proj.comp_condExp_comm hbZ_int (m := ℱ t)] with ω hω
        change proj (P[fun ω' ↦ b_fn (Z (t + k) ω') | ℱ t] ω) - (statMeanVec π b_fn).ofLp i = _
        rw [Function.comp_apply] at hω; rw [hω, hmean_i]; rfl
      filter_upwards [ae_all_iff.mpr fun k ↦ ae_all_iff.mpr (hcoord k)] with ω hω
      rw [ennrealGordinVecSum_def]
      congr 1 with k; congr 1; rw [EuclideanSpace.norm_eq]; congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, hω k i]
    have hL1_b : ∫⁻ ω, (∑' m : ℕ, ENNReal.ofReal
        (√(∑ i : Fin d, (P[fun ω' ↦ (b_fn (Z m ω')).ofLp i | ℱ 0] ω -
          ∫ z, (b_fn z).ofLp i ∂π) ^ 2))) ∂P < ⊤ := by
      rw [lintegral_congr_ae ((hsum_ae 0).symm.mono fun _ hω ↦ by simpa using hω)]
      exact (lintegral_mono fun _ ↦ ennreal_le_one_add_sq _).trans_lt (by
        rw [lintegral_add_left measurable_const]
        exact ENNReal.add_lt_top.mpr ⟨by simp, hMix.l2_zero_b⟩)
    obtain ⟨B, hB0, hB⟩ := bdd_l2_coordGordin_of_mixing hℱ_past hZ_meas hb_meas hK0 hfb_bdd
      hMix.summable_sqrt_alpha hL1_b
    exact ⟨B, hB0, fun t ↦ (lintegral_congr_ae ((hsum_ae t).mono fun _ hω ↦ by rw [hω])).trans_le
      (hB t)⟩

/-- Upgrade `IsMixingAssmp` together with Cesàro averaging and bounded measurability directly to
`IsPoissonErgodic`. -/
theorem isPoissonErgodic_of_isMixingAssmp
    {Ω α : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace α] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {π : Measure α} [IsProbabilityMeasure π]
    {A_fn : α → Matrix (Fin d) (Fin d) ℝ} {b_fn : α → EuclideanSpace ℝ (Fin d)}
    {Z : ℕ → Ω → α}
    (hℱ_past : ∀ t : ℕ, ℱ t ≤ natPastSigma Z t) (hZ_meas : ∀ t : ℕ, Measurable (Z t))
    (hcesaro : ∀ f : α → ℝ, Measurable f → (∃ M : ℝ, ∀ z, |f z| ≤ M) →
      ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, f (Z (t + 1) ω))
        atTop (𝓝 (∫ z, f z ∂π)))
    (hA_meas : ∀ i j : Fin d, Measurable fun z ↦ A_fn z i j)
    (hb_meas : ∀ i : Fin d, Measurable fun z ↦ (b_fn z).ofLp i)
    (hbdd : ∃ K : ℝ, 0 ≤ K ∧ (∀ z : α, spectralNorm (A_fn z) ≤ K) ∧ (∀ z : α, ‖b_fn z‖ ≤ K))
    (hMix : IsMixingAssmp P ℱ π A_fn b_fn Z) :
    IsPoissonErgodic P ℱ π A_fn b_fn Z := by
  obtain ⟨hbddA, hbddb⟩ :=
    bdd_l2_gordin_of_isMixingAssmp hℱ_past hZ_meas hA_meas hb_meas hbdd hMix
  exact ⟨hcesaro, hbddA, hbddb, hA_meas, hb_meas, hbdd⟩

end Lemma1MixingToGordin

end Papers.arxiv_2601_00151
