module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vicente Vergara, "Normal-Direction Energy
   and Fourier Restriction for Convex Planar Curves", arXiv:2609.20643,
   https://arxiv.org/abs/2609.20643. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_20643/README.md.
-/

public import Papers.arxiv_2609_20643.MonomialL4

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Multiscale Representation of the Normal-Direction Energy

This module formalizes Section 5.1 (`50_multiscale_frostman_RGM-EN.tex:1-271`) and the multiscale
part of Section 1 (`10_intro_RGM-EN.tex:170-225`) of `arXiv:2609.20643`:

- `normalCutoff_monomialNormal` and `monomialEnergy_asymp_intrinsicEnergy`: transfer of the
  terminal cutoff to $\Omega_k = \mathcal{N}_k([0, 1])$ and equivalence
  $\mathcal{E}_{R, k}(f) \asymp_k \mathcal{I}_R(\nu_f)$.
- `layercake_intrinsicEnergy` (Proposition `prop:layercake`): exact layer-cake identity
  $\mathcal{I}_R(\nu) = \int_0^\infty \widetilde{P}_R(r; \nu) \, r^{-2} \, dr$ in both `lintegral`
  and normalized real forms.
- `pairMass_le_tildePairMass_le` (Lemma `lem:P-tildeP`): $P_R(r/2; \nu) \le \widetilde{P}_R(r; \nu)
  \le P_R(r; \nu)$.
- `dyadicScaleMax`, `dyadic_energy_profile` (Equation `eq:dyadic-energy-profile`), and
  `multiscale_detection` (Corollary `cor:multiscale-detection`).

Maximal angular concentration, the quadratic correlation--concentration relation, the effective
number of scales $n_{\mathrm{eff}}$, and Corollaries `cor:one-scale-concentration` and
`cor:extension-concentration-monomial` are formalized in
`Papers.arxiv_2609_20643.MultiscaleConcentration`.

All results are proved under standard Lean axioms.

## Formalization Notes

None.
-/

public section

open scoped Real ENNReal NNReal Topology
open MeasureTheory Set Filter

namespace Papers.arxiv_2609_20643

/-! ### 1. Normal Arc Topology, Cutoff Transfer, and Intrinsic Energy Equivalence -/

/-- Globally continuous extension of `monomialNormal k` from `[0, 1]` to `ℝ`. -/
noncomputable def monomialNormalExt (k t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  normalVec (Real.arctan (k * (max 0 t) ^ (k - 1)))

lemma continuous_monomialNormalExt {k : ℝ} (hk : 3 ≤ k) :
    Continuous (monomialNormalExt k) := by
  have hfun : monomialNormalExt k =
      fun t ↦ (-Real.sin (Real.arctan (k * (max 0 t) ^ (k - 1)))) • planeVec 1 0 +
        Real.cos (Real.arctan (k * (max 0 t) ^ (k - 1))) • planeVec 0 1 := by
    ext t i; fin_cases i <;> simp [monomialNormalExt, normalVec_def, planeVec_def]
  rw [hfun]
  have hang : Continuous (fun t : ℝ ↦ Real.arctan (k * (max 0 t) ^ (k - 1))) :=
    Real.continuous_arctan.comp (continuous_const.mul
      ((continuous_const.max continuous_id).rpow_const fun _ ↦ Or.inr (by linarith)))
  exact ((Real.continuous_sin.comp hang).neg.smul continuous_const).add
    ((Real.continuous_cos.comp hang).smul continuous_const)

lemma monomialNormalExt_eq_of_nonneg {k t : ℝ} (ht : 0 ≤ t) :
    monomialNormalExt k t = monomialNormal k t := by
  rw [monomialNormalExt, max_eq_right ht, monomialNormal_eq_normalVec ht]

lemma continuousOn_monomialNormal {k : ℝ} (hk : 3 ≤ k) :
    ContinuousOn (monomialNormal k) (Set.Icc 0 1) :=
  (continuous_monomialNormalExt hk).continuousOn.congr fun _ ht ↦
    (monomialNormalExt_eq_of_nonneg ht.1).symm

lemma isCompact_normalArc {k : ℝ} (hk : 3 ≤ k) : IsCompact (normalArc k) := by
  rw [normalArc_def]
  exact isCompact_Icc.image_of_continuousOn (continuousOn_monomialNormal hk)

lemma isClosed_normalArc {k : ℝ} (hk : 3 ≤ k) : IsClosed (normalArc k) :=
  (isCompact_normalArc hk).isClosed

lemma measurableSet_normalArc {k : ℝ} (hk : 3 ≤ k) : MeasurableSet (normalArc k) :=
  (isClosed_normalArc hk).measurableSet

/-- Globally continuous coordinate retraction `ℝ² → [0, 1]` inverting `monomialNormal k` on
`normalArc k`. -/
noncomputable def normalArcParamExt (k : ℝ) (ω : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  min 1 ((max 0 (-ω 0 / (k * max ((1 + k ^ 2)⁻¹) (ω 1)))) ^ (1 / (k - 1)))

lemma continuous_normalArcParamExt {k : ℝ} (hk : 3 ≤ k) :
    Continuous (normalArcParamExt k) := by
  have hc0 : Continuous (fun ω : EuclideanSpace ℝ (Fin 2) ↦ ω 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have hc1 : Continuous (fun ω : EuclideanSpace ℝ (Fin 2) ↦ ω 1) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hden_pos : ∀ ω : EuclideanSpace ℝ (Fin 2),
      k * max ((1 + k ^ 2)⁻¹) (ω 1) ≠ 0 := fun ω ↦ by
    have h1 : 0 < (1 + k ^ 2)⁻¹ := by positivity
    have h2 : 0 < max ((1 + k ^ 2)⁻¹) (ω 1) := lt_of_lt_of_le h1 (le_max_left _ _)
    exact (mul_pos (by linarith) h2).ne'
  exact continuous_const.min
    ((continuous_const.max (hc0.neg.div
      (continuous_const.mul (continuous_const.max hc1)) hden_pos)).rpow_const
      fun _ ↦ Or.inr (div_nonneg zero_le_one (by linarith)))

lemma normalArcParamExt_mem_Icc (k : ℝ) (ω : EuclideanSpace ℝ (Fin 2)) :
    normalArcParamExt k ω ∈ Set.Icc 0 1 :=
  ⟨le_min zero_le_one (Real.rpow_nonneg (le_max_left _ _) _), min_le_left _ _⟩

lemma normalArcParamExt_monomialNormal {k t : ℝ} (hk : 3 ≤ k) (ht : t ∈ Set.Icc 0 1) :
    normalArcParamExt k (monomialNormal k t) = t := by
  have hsp_pos : 0 < monomialSpeed k t := lt_of_lt_of_le zero_lt_one (monomialSpeed_bounds hk ht).1
  have hsp_le : monomialSpeed k t ≤ 1 + k ^ 2 := by
    have hb := (monomialSpeed_bounds hk ht).2
    have h1 : Real.sqrt (1 + k ^ 2) ≤ 1 + k ^ 2 := by
      have hge1 : 1 ≤ 1 + k ^ 2 := by nlinarith
      nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 1 + k ^ 2), Real.sqrt_nonneg (1 + k ^ 2)]
    exact hb.trans h1
  have hw1 : (monomialNormal k t) 1 = (monomialSpeed k t)⁻¹ := by
    rw [monomialNormal_def, planeVec_one, one_div]
  have hw0 : -(monomialNormal k t) 0 = k * t ^ (k - 1) * (monomialSpeed k t)⁻¹ := by
    rw [monomialNormal_def, planeVec_zero, div_eq_mul_inv]; ring
  have hmax1 : max ((1 + k ^ 2)⁻¹) ((monomialNormal k t) 1) = (monomialSpeed k t)⁻¹ := by
    rw [hw1]
    exact max_eq_right (inv_anti₀ hsp_pos hsp_le)
  have hquot : -(monomialNormal k t) 0 / (k * max ((1 + k ^ 2)⁻¹) ((monomialNormal k t) 1)) =
      t ^ (k - 1) := by
    rw [hmax1, hw0]
    have hk_ne : k ≠ 0 := by linarith
    have hsp_ne : (monomialSpeed k t)⁻¹ ≠ 0 := inv_ne_zero hsp_pos.ne'
    field_simp
  unfold normalArcParamExt
  rw [hquot, max_eq_right (Real.rpow_nonneg ht.1 _), ← Real.rpow_mul ht.1,
    mul_one_div_cancel (by linarith : k - 1 ≠ 0), Real.rpow_one, min_eq_right ht.2]

/-- Equation `eq:rho-monomial-normal`: $\rho_R(\mathcal{N}_k(t)) = \tau_R(t)$ for $t \in [0, 1]$. -/
theorem normalCutoff_monomialNormal {k R t : ℝ} (hk : 1 < k) (ht : t ∈ Set.Icc 0 1) :
    normalCutoff k R (monomialNormal k t) = monomialTau k R t := by
  rw [normalCutoff_def, (injOn_monomialNormal hk).leftInvOn_invFunOn ht]

lemma normalCutoff_eq_tau_paramExt {k R : ℝ} (hk : 3 ≤ k)
    {ω : EuclideanSpace ℝ (Fin 2)} (hω : ω ∈ normalArc k) :
    normalCutoff k R ω = monomialTau k R (normalArcParamExt k ω) := by
  rw [normalArc_def] at hω
  rcases hω with ⟨t, ht, rfl⟩
  rw [normalCutoff_monomialNormal (by linarith) ht, normalArcParamExt_monomialNormal hk ht]

/-- Globally continuous extension of `normalCutoff k R` from `normalArc k` to `ℝ²`. -/
noncomputable def normalCutoffExt (k R : ℝ) (ω : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  monomialTau k R (normalArcParamExt k ω)

lemma continuous_normalCutoffExt {k R : ℝ} (hk : 3 ≤ k) (hR : 0 < R) :
    Continuous (normalCutoffExt k R) := by
  have hfun : normalCutoffExt k R = fun ω ↦
      R ^ (-(1 / 2 : ℝ)) * (normalArcParamExt k ω + R ^ (-(1 / k))) ^ ((k - 2) / 2) :=
    funext fun ω ↦ monomialTau_def k R (normalArcParamExt k ω)
  rw [hfun]
  refine continuous_const.mul (((continuous_normalArcParamExt hk).add continuous_const).rpow_const
    fun ω ↦ Or.inl ?_)
  exact (add_pos_of_nonneg_of_pos (normalArcParamExt_mem_Icc k ω).1
    (Real.rpow_pos_of_pos hR _)).ne'

lemma continuousOn_normalCutoff {k R : ℝ} (hk : 3 ≤ k) (hR : 0 < R) :
    ContinuousOn (normalCutoff k R) (normalArc k) :=
  (continuous_normalCutoffExt hk hR).continuousOn.congr fun _ hω ↦
    normalCutoff_eq_tau_paramExt hk hω

lemma sublevelArc_subset_normalArc (k R r : ℝ) :
    sublevelArc k R r ⊆ normalArc k := by
  rw [sublevelArc_def]; exact fun _ h ↦ h.1

lemma mem_sublevelArc_iff {k R r : ℝ} {ω : EuclideanSpace ℝ (Fin 2)} :
    ω ∈ sublevelArc k R r ↔ ω ∈ normalArc k ∧ normalCutoff k R ω ≤ r := by
  rw [sublevelArc_def]; rfl

lemma isClosed_sublevelArc {k R r : ℝ} (hk : 3 ≤ k) (hR : 0 < R) :
    IsClosed (sublevelArc k R r) := by
  have heq : sublevelArc k R r = normalArc k ∩ normalCutoffExt k R ⁻¹' Set.Iic r := by
    ext ω
    simp only [sublevelArc_def, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Iic]
    refine and_congr_right fun hω ↦ ?_
    rw [normalCutoffExt, normalCutoff_eq_tau_paramExt hk hω]
  rw [heq]
  exact (isClosed_normalArc hk).inter (isClosed_Iic.preimage (continuous_normalCutoffExt hk hR))

lemma measurableSet_sublevelArc {k R r : ℝ} (hk : 3 ≤ k) (hR : 0 < R) :
    MeasurableSet (sublevelArc k R r) :=
  (isClosed_sublevelArc hk hR).measurableSet

/-- Endpoint evaluation $\tau_R(0) = R^{-(k - 1)/k}$ for $k > 0$ and $R > 0$. -/
lemma monomialTau_zero_eq {k R : ℝ} (hk : 0 < k) (hR : 0 < R) :
    monomialTau k R 0 = R ^ (-((k - 1) / k)) := by
  rw [monomialTau_def, zero_add, ← Real.rpow_mul hR.le, ← Real.rpow_add hR]
  congr 1; field_simp; ring

/-- Range bounds for `normalCutoff k R` on `normalArc k` when `k ≥ 3` and `R ≥ 1`. -/
lemma normalCutoff_bounds {k R : ℝ} (hk : 3 ≤ k) (hR : 1 ≤ R)
    {ω : EuclideanSpace ℝ (Fin 2)} (hω : ω ∈ normalArc k) :
    R ^ (-((k - 1) / k)) ≤ normalCutoff k R ω ∧
      normalCutoff k R ω ≤ monomialTau k R 1 ∧
      monomialTau k R 1 ≤ (2 : ℝ) ^ ((k - 2) / 2) * R ^ (-(1 / 2 : ℝ)) := by
  have hRpos : 0 < R := by linarith
  rw [normalArc_def] at hω
  rcases hω with ⟨t, ht, rfl⟩
  rw [normalCutoff_monomialNormal (by linarith) ht, ← monomialTau_zero_eq (by linarith) hRpos]
  refine ⟨monomialTau_mono (by linarith) hRpos le_rfl ht.1,
    monomialTau_mono (by linarith) hRpos ht.1 ht.2, ?_⟩
  rw [monomialTau_def, mul_comm]
  have ha_le1 : R ^ (-(1 / k)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hR (neg_nonpos.mpr (by positivity))
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (by positivity) (by linarith) (by linarith))
    (Real.rpow_nonneg hRpos.le _)

lemma monomialPushforward_compl_normalArc {k : ℝ} (hk : 3 ≤ k) (f : ℝ → ℂ) :
    monomialPushforward k f (normalArc k)ᶜ = 0 := by
  set μ := (monomialSigma k).withDensity (fun t ↦ ENNReal.ofReal (‖f t‖ ^ 2))
  have hμ_supp : ∀ᵐ t ∂μ, t ∈ Set.Icc (0 : ℝ) 1 := by
    have h0 : monomialSigma k (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
      rw [monomialSigma_def, withDensity_apply _ measurableSet_Icc.compl,
        Measure.restrict_restrict measurableSet_Icc.compl, Set.compl_inter_self,
        Measure.restrict_empty, lintegral_zero_measure]
    exact (withDensity_absolutelyContinuous _ _) h0
  have hae_ext : monomialNormal k =ᵐ[μ] monomialNormalExt k := by
    filter_upwards [hμ_supp] with t ht
    exact (monomialNormalExt_eq_of_nonneg ht.1).symm
  rw [monomialPushforward_def, Measure.map_congr hae_ext,
    Measure.map_apply (continuous_monomialNormalExt hk).measurable
      (measurableSet_normalArc hk).compl]
  have hsub : monomialNormalExt k ⁻¹' (normalArc k)ᶜ ⊆ (Set.Icc (0 : ℝ) 1)ᶜ := by
    intro t ht hmem
    apply ht
    rw [monomialNormalExt_eq_of_nonneg hmem.1, normalArc_def]
    exact ⟨t, hmem, rfl⟩
  exact measure_mono_null hsub (ae_iff.mp hμ_supp)

lemma monomialPushforward_normalArc_eq {k : ℝ} (hk : 3 ≤ k) (f : ℝ → ℂ) :
    monomialPushforward k f (normalArc k) =
      ∫⁻ t, ENNReal.ofReal (‖f t‖ ^ 2) ∂monomialSigma k := by
  set μ := (monomialSigma k).withDensity (fun t ↦ ENNReal.ofReal (‖f t‖ ^ 2))
  have hμ_supp : ∀ᵐ t ∂μ, t ∈ Set.Icc (0 : ℝ) 1 := by
    have h0 : monomialSigma k (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
      rw [monomialSigma_def, withDensity_apply _ measurableSet_Icc.compl,
        Measure.restrict_restrict measurableSet_Icc.compl, Set.compl_inter_self,
        Measure.restrict_empty, lintegral_zero_measure]
    exact (withDensity_absolutelyContinuous _ _) h0
  have hae_ext : monomialNormal k =ᵐ[μ] monomialNormalExt k := by
    filter_upwards [hμ_supp] with t ht
    exact (monomialNormalExt_eq_of_nonneg ht.1).symm
  rw [monomialPushforward_def, Measure.map_congr hae_ext,
    Measure.map_apply (continuous_monomialNormalExt hk).measurable (measurableSet_normalArc hk)]
  have huniv : μ Set.univ = ∫⁻ t, ENNReal.ofReal (‖f t‖ ^ 2) ∂monomialSigma k := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [← huniv]
  refine le_antisymm (measure_mono (Set.subset_univ _)) ?_
  have h1 : Set.Icc (0 : ℝ) 1 ⊆ monomialNormalExt k ⁻¹' normalArc k := fun t ht ↦ by
    rw [mem_preimage, monomialNormalExt_eq_of_nonneg ht.1, normalArc_def]
    exact ⟨t, ht, rfl⟩
  have h0c : μ (Set.Icc 0 1)ᶜ = 0 := ae_iff.mp hμ_supp
  calc μ Set.univ ≤ μ (Set.Icc 0 1) + μ (Set.Icc 0 1)ᶜ := measure_univ_le_add_compl _
    _ = μ (Set.Icc 0 1) := by rw [h0c, add_zero]
    _ ≤ μ (monomialNormalExt k ⁻¹' normalArc k) := measure_mono h1

private lemma continuous_deltaExt_pair {k R : ℝ} (hk : 3 ≤ k) (hR : 0 < R) :
    Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      ‖p.1 - p.2‖ + max (normalCutoffExt k R p.1) (normalCutoffExt k R p.2)) :=
  (continuous_fst.sub continuous_snd).norm.add
    (((continuous_normalCutoffExt hk hR).comp continuous_fst).max
      ((continuous_normalCutoffExt hk hR).comp continuous_snd))

/-- Equivalence $\mathcal{E}_{R, k}(f) \asymp_k \mathcal{I}_R(\nu_f)$
(`50_multiscale_frostman_RGM-EN.tex:22-27`): for real $k \ge 3$, $R \ge 1$, and any
$\sigma$-measurable $f : \mathbb{R} \to \mathbb{C}$,
$\mathcal{I}_R(\nu_f) \le \mathcal{E}_{R, k}(f) \le 2^{(k - 2) / 2} \mathcal{I}_R(\nu_f)$. -/
theorem monomialEnergy_asymp_intrinsicEnergy {k R : ℝ} (hk : 3 ≤ k) (hR : 1 ≤ R)
    {f : ℝ → ℂ} (hf : AEStronglyMeasurable f (monomialSigma k)) :
    intrinsicEnergy k R (monomialPushforward k f) ≤ monomialEnergy k R f ∧
      monomialEnergy k R f ≤
        ENNReal.ofReal ((2 : ℝ) ^ ((k - 2) / 2)) *
          intrinsicEnergy k R (monomialPushforward k f) := by
  have hRpos : 0 < R := by linarith
  set ν := monomialPushforward k f
  set μ := (monomialSigma k).withDensity (fun t ↦ ENNReal.ofReal (‖f t‖ ^ 2))
  have hfm : AEMeasurable (fun t ↦ ENNReal.ofReal (‖f t‖ ^ 2)) (monomialSigma k) :=
    (hf.norm.pow 2).aemeasurable.ennreal_ofReal
  have hsig_supp : ∀ᵐ t ∂monomialSigma k, t ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_iff]
    change monomialSigma k (Set.Icc (0 : ℝ) 1)ᶜ = 0
    rw [monomialSigma_def, withDensity_apply _ measurableSet_Icc.compl,
      Measure.restrict_restrict measurableSet_Icc.compl, Set.compl_inter_self,
      Measure.restrict_empty, lintegral_zero_measure]
  have hμ_supp : ∀ᵐ t ∂μ, t ∈ Set.Icc (0 : ℝ) 1 :=
    (withDensity_absolutelyContinuous _ _) (ae_iff.mp hsig_supp)
  have hae_ext : monomialNormal k =ᵐ[μ] monomialNormalExt k := by
    filter_upwards [hμ_supp] with t ht
    exact (monomialNormalExt_eq_of_nonneg ht.1).symm
  have hν_eq : ν = Measure.map (monomialNormalExt k) μ := by
    dsimp [ν]; rw [monomialPushforward_def, Measure.map_congr hae_ext]
  have hrest_eq : ν.restrict (normalArc k) = ν :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (monomialPushforward_compl_normalArc hk f))
  let deltaExt : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun ω ω' ↦ ‖ω - ω'‖ + max (normalCutoffExt k R ω) (normalCutoffExt k R ω')
  have hdelta_cont : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      deltaExt p.1 p.2) :=
    continuous_deltaExt_pair hk hRpos
  have hI_eq : intrinsicEnergy k R ν =
      ∫⁻ u, ∫⁻ v,
        ENNReal.ofReal (‖f u‖ ^ 2 * ‖f v‖ ^ 2 /
          (‖monomialNormal k u - monomialNormal k v‖ +
            max (monomialTau k R u) (monomialTau k R v)))
        ∂monomialSigma k ∂monomialSigma k := by
    rw [intrinsicEnergy_def, hrest_eq]
    have hae_ν : ∀ᵐ ω ∂ν, ω ∈ normalArc k :=
      ae_iff.mpr (monomialPushforward_compl_normalArc hk f)
    have hcongr_ν : (∫⁻ ω, ∫⁻ ω', ENNReal.ofReal ((intrinsicDelta k R ω ω')⁻¹) ∂ν ∂ν) =
        ∫⁻ ω, ∫⁻ ω', ENNReal.ofReal ((deltaExt ω ω')⁻¹) ∂ν ∂ν := by
      refine lintegral_congr_ae ?_
      filter_upwards [hae_ν] with ω hω
      refine lintegral_congr_ae ?_
      filter_upwards [hae_ν] with ω' hω'
      rw [intrinsicDelta_def]
      dsimp [deltaExt, normalCutoffExt]
      rw [normalCutoff_eq_tau_paramExt hk hω, normalCutoff_eq_tau_paramExt hk hω']
    rw [hcongr_ν, hν_eq]
    have hm_ne : Measurable (monomialNormalExt k) := (continuous_monomialNormalExt hk).measurable
    have hm_inner : ∀ ω, Measurable (fun ω' ↦ ENNReal.ofReal ((deltaExt ω ω')⁻¹)) := fun ω ↦
      ((hdelta_cont.comp (continuous_const.prodMk continuous_id)).measurable.inv).ennreal_ofReal
    have : IsFiniteMeasure (monomialSigma k) := isFiniteMeasure_monomialSigma hk
    have : SFinite μ := inferInstance
    let G : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ≥0∞ := fun q ↦
      ENNReal.ofReal ((deltaExt q.1 (monomialNormalExt k q.2))⁻¹)
    have hG_meas : Measurable G :=
      ((hdelta_cont.comp (continuous_fst.prodMk
        ((continuous_monomialNormalExt hk).comp continuous_snd))).measurable.inv).ennreal_ofReal
    have hm_outer_ω : Measurable (fun ω ↦ ∫⁻ v, G (ω, v) ∂μ) := hG_meas.lintegral_prod_right'
    simp_rw [lintegral_map (hm_inner _) hm_ne]
    change (∫⁻ ω, (fun ω ↦ ∫⁻ v, G (ω, v) ∂μ) ω ∂Measure.map (monomialNormalExt k) μ) = _
    rw [lintegral_map hm_outer_ω hm_ne]
    refine (lintegral_withDensity_eq_lintegral_mul₀ hfm
      (hm_outer_ω.comp hm_ne).aemeasurable).trans ?_
    refine lintegral_congr_ae ?_
    filter_upwards [hsig_supp] with u hu
    simp only [Pi.mul_apply, Function.comp_def, G]
    have hinner_wd := lintegral_withDensity_eq_lintegral_mul₀ hfm
      ((hm_inner (monomialNormalExt k u)).comp hm_ne).aemeasurable
    dsimp only [Function.comp_def] at hinner_wd
    change ENNReal.ofReal (‖f u‖ ^ 2) *
        (∫⁻ v, ENNReal.ofReal ((deltaExt (monomialNormalExt k u) (monomialNormalExt k v))⁻¹)
          ∂(monomialSigma k).withDensity (fun t ↦ ENNReal.ofReal (‖f t‖ ^ 2))) = _
    rw [hinner_wd, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ?_
    filter_upwards [hsig_supp] with v hv
    simp only [Pi.mul_apply]
    rw [monomialNormalExt_eq_of_nonneg hu.1, monomialNormalExt_eq_of_nonneg hv.1]
    dsimp [deltaExt, normalCutoffExt]
    rw [normalArcParamExt_monomialNormal hk hu, normalArcParamExt_monomialNormal hk hv,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  rw [hI_eq, monomialEnergy_def]
  constructor
  · refine lintegral_mono_ae ?_
    filter_upwards [hsig_supp] with u hu
    refine lintegral_mono_ae ?_
    filter_upwards [hsig_supp] with v hv
    apply ENNReal.ofReal_le_ofReal
    have hmid := (monomialTau_midpoint_asymp hk hR hu hv).2
    have hd_pos : 0 < ‖monomialNormal k u - monomialNormal k v‖ +
        monomialTau k R ((u + v) / 2) :=
      add_pos_of_nonneg_of_pos (norm_nonneg _)
        (monomialTau_pos hRpos (by linarith [hu.1, hv.1]))
    exact div_le_div_of_nonneg_left (by positivity) hd_pos (by linarith)
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [hsig_supp] with u hu
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [hsig_supp] with v hv
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg two_pos.le _)]
    apply ENNReal.ofReal_le_ofReal
    set α := (2 : ℝ) ^ (-(k - 2) / 2)
    have hα_pos : 0 < α := Real.rpow_pos_of_pos two_pos _
    have hα_le1 : α ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    have hα_inv : α⁻¹ = (2 : ℝ) ^ ((k - 2) / 2) := by
      dsimp [α]
      rw [show -(k - 2) / 2 = -((k - 2) / 2) by ring, Real.rpow_neg two_pos.le, inv_inv]
    have hmid := (monomialTau_midpoint_asymp hk hR hu hv).1
    have hd_max_pos : 0 < ‖monomialNormal k u - monomialNormal k v‖ +
        max (monomialTau k R u) (monomialTau k R v) :=
      add_pos_of_nonneg_of_pos (norm_nonneg _)
        (lt_of_lt_of_le (monomialTau_pos hRpos hu.1) (le_max_left _ _))
    have hd_cmp : α * (‖monomialNormal k u - monomialNormal k v‖ +
          max (monomialTau k R u) (monomialTau k R v)) ≤
        ‖monomialNormal k u - monomialNormal k v‖ + monomialTau k R ((u + v) / 2) := by
      have : α * ‖monomialNormal k u - monomialNormal k v‖ ≤
          ‖monomialNormal k u - monomialNormal k v‖ :=
        mul_le_of_le_one_left (norm_nonneg _) hα_le1
      linarith
    rw [← hα_inv, show α⁻¹ * (‖f u‖ ^ 2 * ‖f v‖ ^ 2 /
          (‖monomialNormal k u - monomialNormal k v‖ +
            max (monomialTau k R u) (monomialTau k R v))) =
        ‖f u‖ ^ 2 * ‖f v‖ ^ 2 /
          (α * (‖monomialNormal k u - monomialNormal k v‖ +
            max (monomialTau k R u) (monomialTau k R v))) by field_simp]
    exact div_le_div_of_nonneg_left (by positivity) (mul_pos hα_pos hd_max_pos) hd_cmp

/-! ### 2. Exact Layer-Cake Identity (`prop:layercake`) and Pair-Mass Comparison (`lem:P-tildeP`) -/

private lemma setLIntegral_Ici_inv_sq {a : ℝ} (ha : 0 < a) :
    ∫⁻ r in Set.Ioi (0 : ℝ),
        Set.indicator (Set.Ici a) (fun r ↦ ENNReal.ofReal ((r ^ 2)⁻¹)) r =
      ENNReal.ofReal a⁻¹ := by
  have hset : Set.Ici a ∩ Set.Ioi (0 : ℝ) = Set.Ici a :=
    Set.inter_eq_left.mpr fun _ hr ↦ lt_of_lt_of_le ha hr
  rw [lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
    hset, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
  let fn : ℕ → ℝ → ℝ≥0∞ := fun N ↦
    Set.indicator (Set.Ioc a (a + (N : ℝ) + 1)) (fun r ↦ ENNReal.ofReal ((r ^ 2)⁻¹))
  have hfn_meas : ∀ N, Measurable (fn N) := fun N ↦
    (((measurable_id.pow_const 2).inv).ennreal_ofReal).indicator measurableSet_Ioc
  have hfn_mono : Monotone fn := fun M N hMN r ↦ by
    have hMN_r : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hMN
    exact Set.indicator_le_indicator_of_subset
      (Set.Ioc_subset_Ioc_right (by linarith)) (fun _ ↦ bot_le) r
  have hunion : ⋃ N : ℕ, Set.Ioc a (a + (N : ℝ) + 1) = Set.Ioi a := by
    ext r
    simp only [mem_iUnion, mem_Ioc, mem_Ioi]
    constructor
    · rintro ⟨_, hr, _⟩; exact hr
    · intro hr
      refine ⟨⌊r - a⌋₊, hr, ?_⟩
      linarith [Nat.lt_floor_add_one (r - a)]
  have hsup_eq : (fun r ↦ ⨆ N : ℕ, fn N r) =
      Set.indicator (Set.Ioi a) (fun r ↦ ENNReal.ofReal ((r ^ 2)⁻¹)) := by
    ext r
    rw [← hunion]
    by_cases hr : r ∈ ⋃ N : ℕ, Set.Ioc a (a + (N : ℝ) + 1)
    · rw [Set.indicator_of_mem hr]
      rcases mem_iUnion.mp hr with ⟨N₀, hN₀⟩
      apply le_antisymm
      · refine iSup_le fun N ↦ ?_
        by_cases hN : r ∈ Set.Ioc a (a + (N : ℝ) + 1) <;> simp [fn, hN]
      · exact le_trans (by simp [fn, hN₀]) (le_iSup (fun N ↦ fn N r) N₀)
    · simp only [Set.indicator_of_notMem hr]
      refine iSup_eq_bot.mpr fun N ↦ ?_
      have hnot : r ∉ Set.Ioc a (a + (N : ℝ) + 1) := fun h ↦ hr (mem_iUnion.mpr ⟨N, h⟩)
      simp [fn, hnot]
  rw [← lintegral_indicator measurableSet_Ioi, ← hsup_eq, lintegral_iSup hfn_meas hfn_mono]
  have hN_eval : ∀ N : ℕ, ∫⁻ r, fn N r = ENNReal.ofReal (a⁻¹ - (a + (N : ℝ) + 1)⁻¹) := by
    intro N
    set b := a + (N : ℝ) + 1
    have hab : a ≤ b := by dsimp [b]; linarith [Nat.cast_nonneg (α := ℝ) N]
    have hcont : ContinuousOn (fun r : ℝ ↦ (r ^ 2)⁻¹) (Set.Icc a b) :=
      (continuousOn_id.pow 2).inv₀ fun r hr ↦ pow_ne_zero 2 (lt_of_lt_of_le ha hr.1).ne'
    have hint_on : IntegrableOn (fun r : ℝ ↦ (r ^ 2)⁻¹) (Set.Ioc a b) volume :=
      hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hftc : ∫ r in a..b, (r ^ 2)⁻¹ = a⁻¹ - b⁻¹ := by
      have hd : ∀ r ∈ Set.uIcc a b, HasDerivAt (fun x : ℝ ↦ x⁻¹) (-(r ^ 2)⁻¹) r := by
        intro r hr
        rw [Set.uIcc_of_le hab] at hr
        exact hasDerivAt_inv (lt_of_lt_of_le ha hr.1).ne'
      have hint_iv : IntervalIntegrable (fun r : ℝ ↦ (r ^ 2)⁻¹) volume a b :=
        intervalIntegrable_iff_integrableOn_Ioc_of_le hab |>.mpr hint_on
      have hneg_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_iv.neg
      rw [intervalIntegral.integral_neg] at hneg_eq
      linarith
    dsimp [fn]
    rw [lintegral_indicator measurableSet_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal hint_on
        (ae_of_all _ fun _ ↦ inv_nonneg.mpr (sq_nonneg _)),
      ← intervalIntegral.integral_of_le hab, hftc]
  simp_rw [hN_eval]
  apply le_antisymm
  · exact iSup_le fun N ↦ ENNReal.ofReal_le_ofReal (sub_le_self _ (by positivity))
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt ((ε : ℝ)⁻¹)
    have hε_real : 0 < (ε : ℝ) := NNReal.coe_pos.mpr hε
    have hN_pos : 0 < a + (N : ℝ) + 1 := by positivity
    have hinv_le : (a + (N : ℝ) + 1)⁻¹ ≤ (ε : ℝ) := by
      have h1 : (ε : ℝ)⁻¹ < a + (N : ℝ) + 1 := by linarith
      exact (inv_le_comm₀ hN_pos hε_real).mpr h1.le
    calc ENNReal.ofReal a⁻¹
        ≤ ENNReal.ofReal ((a⁻¹ - (a + (N : ℝ) + 1)⁻¹) + (ε : ℝ)) :=
          ENNReal.ofReal_le_ofReal (by linarith)
      _ ≤ ENNReal.ofReal (a⁻¹ - (a + (N : ℝ) + 1)⁻¹) + ENNReal.ofReal (ε : ℝ) :=
          ENNReal.ofReal_add_le
      _ ≤ (⨆ M : ℕ, ENNReal.ofReal (a⁻¹ - (a + (M : ℝ) + 1)⁻¹)) + ε := by
          rw [ENNReal.ofReal_coe_nnreal]
          exact add_le_add (le_iSup
            (fun M : ℕ ↦ ENNReal.ofReal (a⁻¹ - (a + (M : ℝ) + 1)⁻¹)) N) le_rfl


/-- Proposition `prop:layercake` (`50_multiscale_frostman_RGM-EN.tex:44-63`, Exact layer-cake
identity): for real $k \ge 3$, $R > 0$, and any measure $\nu$ on $\mathbb{R}^2$ with
$\nu(\Omega_k) < \infty$:
1. $\mathcal{I}_R(\nu) = \int_0^\infty \widetilde{P}_R(r; \nu) \, \frac{dr}{r^2}$ in $[0, \infty]$;
2. if additionally $0 < \nu(\Omega_k)$, then $\mathcal{I}_R(\nu) < \infty$ and
   $\frac{\mathcal{I}_R(\nu)}{\nu(\Omega_k)^2} = \int_0^\infty
   \frac{\widetilde{P}_R(r; \nu)}{\nu(\Omega_k)^2 \, r} \, \frac{dr}{r}$. -/
theorem layercake_intrinsicEnergy {k R : ℝ} (hk : 3 ≤ k) (hR : 0 < R)
    {ν : Measure (EuclideanSpace ℝ (Fin 2))} (hfin : ν (normalArc k) ≠ ⊤) :
    intrinsicEnergy k R ν =
        (∫⁻ r in Set.Ioi (0 : ℝ), tildePairMass k R r ν * ENNReal.ofReal ((r ^ 2)⁻¹)) ∧
      (0 < ν (normalArc k) →
        intrinsicEnergy k R ν ≠ ⊤ ∧
          (intrinsicEnergy k R ν).toReal / (ν (normalArc k)).toReal ^ 2 =
            ∫ r in Set.Ioi (0 : ℝ),
              ((tildePairMass k R r ν).toReal / ((ν (normalArc k)).toReal ^ 2 * r)) / r) := by
  set μ := ν.restrict (normalArc k)
  have hμ_univ : μ Set.univ = ν (normalArc k) := Measure.restrict_apply_univ _
  have : IsFiniteMeasure μ := ⟨by rw [hμ_univ]; exact lt_top_iff_ne_top.mpr hfin⟩
  let deltaExt : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun ω ω' ↦ ‖ω - ω'‖ + max (normalCutoffExt k R ω) (normalCutoffExt k R ω')
  have hdelta_cont : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      deltaExt p.1 p.2) :=
    (continuous_fst.sub continuous_snd).norm.add
      (((continuous_normalCutoffExt hk hR).comp continuous_fst).max
        ((continuous_normalCutoffExt hk hR).comp continuous_snd))
  have hdelta_lo : ∀ ω ω', R ^ (-((k - 1) / k)) ≤ deltaExt ω ω' := fun ω ω' ↦ by
    have ht0 : 0 ≤ normalArcParamExt k ω := (normalArcParamExt_mem_Icc k ω).1
    have hτ : R ^ (-((k - 1) / k)) ≤ normalCutoffExt k R ω := by
      rw [normalCutoffExt, ← monomialTau_zero_eq (by linarith) hR]
      exact monomialTau_mono (by linarith) hR le_rfl ht0
    exact hτ.trans ((le_max_left _ _).trans (le_add_of_nonneg_left (norm_nonneg _)))
  have hdelta_pos : ∀ ω ω', 0 < deltaExt ω ω' := fun ω ω' ↦
    lt_of_lt_of_le (Real.rpow_pos_of_pos hR _) (hdelta_lo ω ω')
  have hμ_compl : μ (normalArc k)ᶜ = 0 := by
    rw [Measure.restrict_apply (measurableSet_normalArc hk).compl, Set.compl_inter_self,
      measure_empty]
  have hprod_compl : (μ.prod μ) (normalArc k ×ˢ normalArc k)ᶜ = 0 := by
    have hsub : (normalArc k ×ˢ normalArc k)ᶜ ⊆
        (normalArc k)ᶜ ×ˢ Set.univ ∪ Set.univ ×ˢ (normalArc k)ᶜ := by
      rintro ⟨x, y⟩ hxy
      rw [mem_compl_iff, mem_prod, not_and_or] at hxy
      rcases hxy with hx | hy
      · exact Or.inl ⟨hx, trivial⟩
      · exact Or.inr ⟨trivial, hy⟩
    refine measure_mono_null hsub ?_
    rw [← bot_eq_zero, eq_bot_iff, bot_eq_zero]
    calc (μ.prod μ) ((normalArc k)ᶜ ×ˢ Set.univ ∪ Set.univ ×ˢ (normalArc k)ᶜ)
        ≤ (μ.prod μ) ((normalArc k)ᶜ ×ˢ Set.univ) +
            (μ.prod μ) (Set.univ ×ˢ (normalArc k)ᶜ) := measure_union_le _ _
      _ = 0 := by simp [Measure.prod_prod, hμ_compl]
  have htilde_eq : ∀ r : ℝ,
      tildePairMass k R r ν = (μ.prod μ) {p | deltaExt p.1 p.2 ≤ r} := fun r ↦ by
    rw [tildePairMass_def]
    refine measure_congr (ae_eq_set.mpr ⟨?_, ?_⟩)
    · refine measure_mono_null (fun p hp ↦ ?_) hprod_compl
      intro hp_mem
      apply hp.2
      rw [mem_ofPred_eq]
      have hd_eq : intrinsicDelta k R p.1 p.2 = deltaExt p.1 p.2 := by
        rw [intrinsicDelta_def]
        dsimp [deltaExt, normalCutoffExt]
        rw [normalCutoff_eq_tau_paramExt hk hp_mem.1, normalCutoff_eq_tau_paramExt hk hp_mem.2]
      exact hd_eq ▸ hp.1
    · refine measure_mono_null (fun p hp ↦ ?_) hprod_compl
      intro hp_mem
      apply hp.2
      rw [mem_ofPred_eq]
      have hd_eq : intrinsicDelta k R p.1 p.2 = deltaExt p.1 p.2 := by
        rw [intrinsicDelta_def]
        dsimp [deltaExt, normalCutoffExt]
        rw [normalCutoff_eq_tau_paramExt hk hp_mem.1, normalCutoff_eq_tau_paramExt hk hp_mem.2]
      exact hd_eq.symm ▸ hp.1
  let ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ≥0∞ :=
    fun ω ω' r ↦ Set.indicator (Set.Ici (deltaExt ω ω')) (fun r' ↦ ENNReal.ofReal ((r' ^ 2)⁻¹)) r
  have hψ_meas_ω : ∀ ω, Measurable (Function.uncurry (ψ ω)) := fun ω ↦ by
    have hc_ω : Continuous (fun _ : EuclideanSpace ℝ (Fin 2) × ℝ ↦ ω) := continuous_const
    have hc_cut : Continuous (fun _ : EuclideanSpace ℝ (Fin 2) × ℝ ↦ normalCutoffExt k R ω) :=
      continuous_const
    have hc_lhs : Continuous (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ deltaExt ω q.1) :=
      (hc_ω.sub continuous_fst).norm.add
        (hc_cut.max ((continuous_normalCutoffExt hk hR).comp continuous_fst))
    have hm_set : MeasurableSet {q : EuclideanSpace ℝ (Fin 2) × ℝ | deltaExt ω q.1 ≤ q.2} :=
      measurableSet_le hc_lhs.measurable measurable_snd
    have heq : Function.uncurry (ψ ω) =
        {q : EuclideanSpace ℝ (Fin 2) × ℝ | deltaExt ω q.1 ≤ q.2}.indicator
          (fun q ↦ ENNReal.ofReal ((q.2 ^ 2)⁻¹)) := by
      ext ⟨ω', r⟩
      dsimp only [Function.uncurry, ψ]
      by_cases h : deltaExt ω ω' ≤ r
      · rw [Set.indicator_of_mem (show r ∈ Set.Ici (deltaExt ω ω') from h),
          Set.indicator_of_mem
            (show (ω', r) ∈ {q : EuclideanSpace ℝ (Fin 2) × ℝ | deltaExt ω q.1 ≤ q.2} from h)]
      · rw [Set.indicator_of_notMem (show r ∉ Set.Ici (deltaExt ω ω') from h),
          Set.indicator_of_notMem
            (show (ω', r) ∉ {q : EuclideanSpace ℝ (Fin 2) × ℝ | deltaExt ω q.1 ≤ q.2} from h)]
    rw [heq]
    exact (((measurable_snd.pow_const 2).inv).ennreal_ofReal).indicator hm_set
  let Ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ≥0∞ := fun ω r ↦ ∫⁻ ω', ψ ω ω' r ∂μ
  have hΨ_meas : Measurable (Function.uncurry Ψ) := by
    let Φ₃ : (EuclideanSpace ℝ (Fin 2) × ℝ) × EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ :=
      {q | deltaExt q.1.1 q.2 ≤ q.1.2}.indicator (fun q ↦ ENNReal.ofReal ((q.1.2 ^ 2)⁻¹))
    have hc₁ : Continuous
        (fun q : (EuclideanSpace ℝ (Fin 2) × ℝ) × EuclideanSpace ℝ (Fin 2) ↦ q.1.1) :=
      continuous_fst.comp continuous_fst
    have hc₂ : Continuous
        (fun q : (EuclideanSpace ℝ (Fin 2) × ℝ) × EuclideanSpace ℝ (Fin 2) ↦ q.2) :=
      continuous_snd
    have hc_lhs₃ : Continuous
        (fun q : (EuclideanSpace ℝ (Fin 2) × ℝ) × EuclideanSpace ℝ (Fin 2) ↦
          deltaExt q.1.1 q.2) :=
      (hc₁.sub hc₂).norm.add
        (((continuous_normalCutoffExt hk hR).comp hc₁).max
          ((continuous_normalCutoffExt hk hR).comp hc₂))
    have hm₃ : MeasurableSet
        {q : (EuclideanSpace ℝ (Fin 2) × ℝ) × EuclideanSpace ℝ (Fin 2) |
          deltaExt q.1.1 q.2 ≤ q.1.2} :=
      measurableSet_le hc_lhs₃.measurable (measurable_snd.comp measurable_fst)
    have hΦ₃_meas : Measurable Φ₃ :=
      ((((measurable_snd.comp measurable_fst).pow_const 2).inv).ennreal_ofReal).indicator hm₃
    have heq : Function.uncurry Ψ = fun p ↦ ∫⁻ ω', Φ₃ (p, ω') ∂μ := by
      ext ⟨ω, r⟩
      dsimp only [Function.uncurry, Ψ, ψ, Φ₃]
      refine lintegral_congr fun ω' ↦ ?_
      by_cases h : deltaExt ω ω' ≤ r
      · rw [Set.indicator_of_mem (show r ∈ Set.Ici (deltaExt ω ω') from h),
          Set.indicator_of_mem
            (show ((ω, r), ω') ∈
              {q : (EuclideanSpace ℝ (Fin 2) × ℝ) × EuclideanSpace ℝ (Fin 2) |
                deltaExt q.1.1 q.2 ≤ q.1.2} from h)]
      · rw [Set.indicator_of_notMem (show r ∉ Set.Ici (deltaExt ω ω') from h),
          Set.indicator_of_notMem
            (show ((ω, r), ω') ∉
              {q : (EuclideanSpace ℝ (Fin 2) × ℝ) × EuclideanSpace ℝ (Fin 2) |
                deltaExt q.1.1 q.2 ≤ q.1.2} from h)]
    rw [heq]
    exact hΦ₃_meas.lintegral_prod_right'
  have hlc : intrinsicEnergy k R ν =
      ∫⁻ r in Set.Ioi (0 : ℝ), tildePairMass k R r ν * ENNReal.ofReal ((r ^ 2)⁻¹) := by
    have hI_ext : intrinsicEnergy k R ν =
        ∫⁻ ω, ∫⁻ ω', (∫⁻ r in Set.Ioi (0 : ℝ), ψ ω ω' r) ∂μ ∂μ := by
      rw [intrinsicEnergy_def]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem (measurableSet_normalArc hk)] with ω hω
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem (measurableSet_normalArc hk)] with ω' hω'
      rw [intrinsicDelta_def, normalCutoff_eq_tau_paramExt hk hω,
        normalCutoff_eq_tau_paramExt hk hω']
      exact (setLIntegral_Ici_inv_sq (hdelta_pos ω ω')).symm
    have hswap1 : (∫⁻ ω, ∫⁻ ω', (∫⁻ r in Set.Ioi (0 : ℝ), ψ ω ω' r) ∂μ ∂μ) =
        ∫⁻ ω, (∫⁻ r in Set.Ioi (0 : ℝ), Ψ ω r) ∂μ := by
      refine lintegral_congr fun ω ↦ ?_
      exact lintegral_lintegral_swap (hψ_meas_ω ω).aemeasurable
    have hswap2 : (∫⁻ ω, (∫⁻ r in Set.Ioi (0 : ℝ), Ψ ω r) ∂μ) =
        ∫⁻ r in Set.Ioi (0 : ℝ), (∫⁻ ω, Ψ ω r ∂μ) :=
      lintegral_lintegral_swap hΨ_meas.aemeasurable
    have hrhs : (∫⁻ r in Set.Ioi (0 : ℝ), (∫⁻ ω, Ψ ω r ∂μ)) =
        ∫⁻ r in Set.Ioi (0 : ℝ), tildePairMass k R r ν * ENNReal.ofReal ((r ^ 2)⁻¹) := by
      refine lintegral_congr fun r ↦ ?_
      have hmeas_pair : MeasurableSet
          {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) | deltaExt p.1 p.2 ≤ r} :=
        (isClosed_le hdelta_cont continuous_const).measurableSet
      have hinner_ω : ∀ ω, Ψ ω r =
          ENNReal.ofReal ((r ^ 2)⁻¹) *
            μ (Prod.mk ω ⁻¹' {p | deltaExt p.1 p.2 ≤ r}) := fun ω ↦ by
        dsimp only [Ψ]
        have hmeas_slice : MeasurableSet (Prod.mk ω ⁻¹' {p | deltaExt p.1 p.2 ≤ r}) :=
          hmeas_pair.preimage (continuous_const.prodMk continuous_id).measurable
        have hfn : (fun ω' ↦ ψ ω ω' r) =
            Set.indicator (Prod.mk ω ⁻¹' {p | deltaExt p.1 p.2 ≤ r})
              (fun _ ↦ ENNReal.ofReal ((r ^ 2)⁻¹)) := by
          ext ω'
          dsimp only [ψ]
          by_cases h : deltaExt ω ω' ≤ r
          · rw [Set.indicator_of_mem (show r ∈ Set.Ici (deltaExt ω ω') from h),
              Set.indicator_of_mem
                (show ω' ∈ Prod.mk ω ⁻¹' {p | deltaExt p.1 p.2 ≤ r} from h)]
          · rw [Set.indicator_of_notMem (show r ∉ Set.Ici (deltaExt ω ω') from h),
              Set.indicator_of_notMem
                (show ω' ∉ Prod.mk ω ⁻¹' {p | deltaExt p.1 p.2 ≤ r} from h)]
        rw [hfn, lintegral_indicator hmeas_slice, setLIntegral_const]
      simp_rw [hinner_ω]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← Measure.prod_apply hmeas_pair,
        ← htilde_eq r, mul_comm]
    rw [hI_ext, hswap1, hswap2, hrhs]
  refine ⟨hlc, fun hpos_ν ↦ ?_⟩
  have hI_le : intrinsicEnergy k R ν ≤
      ENNReal.ofReal (R ^ ((k - 1) / k)) * (ν (normalArc k)) ^ 2 := by
    rw [intrinsicEnergy_def]
    calc ∫⁻ ω in normalArc k, ∫⁻ ω' in normalArc k,
            ENNReal.ofReal ((intrinsicDelta k R ω ω')⁻¹) ∂ν ∂ν
        ≤ ∫⁻ _ω in normalArc k, ∫⁻ _ω' in normalArc k,
            ENNReal.ofReal (R ^ ((k - 1) / k)) ∂ν ∂ν := by
          refine setLIntegral_mono' (measurableSet_normalArc hk) fun ω hω ↦
            setLIntegral_mono' (measurableSet_normalArc hk) fun ω' hω' ↦
              ENNReal.ofReal_le_ofReal ?_
          have hlo : R ^ (-((k - 1) / k)) ≤ intrinsicDelta k R ω ω' := by
            rw [intrinsicDelta_def, normalCutoff_eq_tau_paramExt hk hω,
              normalCutoff_eq_tau_paramExt hk hω']
            exact hdelta_lo ω ω'
          have hinv := inv_anti₀ (Real.rpow_pos_of_pos hR _) hlo
          rwa [Real.rpow_neg hR.le, inv_inv] at hinv
      _ = ENNReal.ofReal (R ^ ((k - 1) / k)) * (ν (normalArc k)) ^ 2 := by
          simp only [setLIntegral_const, sq]; ring
  have hI_fin : intrinsicEnergy k R ν ≠ ⊤ :=
    (lt_of_le_of_lt hI_le (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.pow_lt_top (lt_top_iff_ne_top.mpr hfin)))).ne
  refine ⟨hI_fin, ?_⟩
  set M_sq := (ν (normalArc k)).toReal ^ 2
  have hM_pos : 0 < M_sq := sq_pos_of_pos (ENNReal.toReal_pos hpos_ν.ne' hfin)
  have htilde_mono : Monotone (fun r ↦ tildePairMass k R r ν) := fun r₁ r₂ hr12 ↦ by
    dsimp only
    rw [htilde_eq r₁, htilde_eq r₂]
    exact measure_mono fun p hp ↦ le_trans hp hr12
  have htilde_fin : ∀ r, tildePairMass k R r ν ≠ ⊤ := fun r ↦ by
    rw [htilde_eq r]
    exact measure_ne_top _ _
  let g_real : ℝ → ℝ := fun r ↦
    ((tildePairMass k R r ν).toReal / ((ν (normalArc k)).toReal ^ 2 * r)) / r
  have hg_meas : Measurable g_real :=
    (((htilde_mono.measurable.ennreal_toReal).div
      (measurable_const.mul measurable_id)).div measurable_id)
  have hg_nn : ∀ᵐ r ∂volume.restrict (Set.Ioi (0 : ℝ)), 0 ≤ g_real r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    dsimp [g_real]
    positivity
  have hofReal_g : ∀ᵐ r ∂volume.restrict (Set.Ioi (0 : ℝ)),
      ENNReal.ofReal (g_real r) =
        ENNReal.ofReal M_sq⁻¹ * (tildePairMass k R r ν * ENNReal.ofReal ((r ^ 2)⁻¹)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    have hrewrite : g_real r = M_sq⁻¹ * ((tildePairMass k R r ν).toReal * (r ^ 2)⁻¹) := by
      dsimp [g_real, M_sq]; field_simp
    rw [hrewrite, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (htilde_fin r)]
  rw [integral_eq_lintegral_of_nonneg_ae hg_nn hg_meas.aestronglyMeasurable,
    lintegral_congr_ae hofReal_g, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← hlc, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  dsimp [M_sq]; ring

lemma pairMass_eq_setLIntegral {k R r : ℝ} (_hk : 3 ≤ k) (_hR : 0 < R)
    {ν : Measure (EuclideanSpace ℝ (Fin 2))} (hfin : ν (normalArc k) ≠ ⊤) :
    pairMass k R r ν =
      ∫⁻ ω in sublevelArc k R r, ν (Metric.closedBall ω r ∩ sublevelArc k R r) ∂ν := by
  set μ_sub := ν.restrict (sublevelArc k R r)
  have : IsFiniteMeasure μ_sub := by
    refine ⟨lt_of_le_of_lt ?_ (lt_top_iff_ne_top.mpr hfin)⟩
    rw [Measure.restrict_apply_univ]
    exact measure_mono (sublevelArc_subset_normalArc k R r)
  have hmeas : MeasurableSet
      {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) | ‖p.1 - p.2‖ ≤ r} :=
    (isClosed_le (continuous_fst.sub continuous_snd).norm continuous_const).measurableSet
  rw [pairMass_def, Measure.prod_apply hmeas]
  refine lintegral_congr fun ω ↦ ?_
  have hpre : Prod.mk ω ⁻¹'
      {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) | ‖p.1 - p.2‖ ≤ r} =
      Metric.closedBall ω r := by
    ext ω'
    simp only [mem_preimage, mem_ofPred_eq, Metric.mem_closedBall, dist_comm ω', dist_eq_norm]
  rw [hpre, Measure.restrict_apply Metric.isClosed_closedBall.measurableSet]

/-- Lemma `lem:P-tildeP` (`50_multiscale_frostman_RGM-EN.tex:84-93`, Comparison of pair masses):
for $r > 0$ and any measure $\nu$ with $\nu(\Omega_k) < \infty$,
$P_R(r / 2; \nu) \le \widetilde{P}_R(r; \nu) \le P_R(r; \nu)$ (assuming $k \ge 3$ and $R > 0$ so
$\rho_R > 0$ on $\Omega_k$). -/
theorem pairMass_le_tildePairMass_le {k R r : ℝ} (hk : 3 ≤ k) (hR : 0 < R) (_hr : 0 < r)
    {ν : Measure (EuclideanSpace ℝ (Fin 2))} (hfin : ν (normalArc k) ≠ ⊤) :
    pairMass k R (r / 2) ν ≤ tildePairMass k R r ν ∧
      tildePairMass k R r ν ≤ pairMass k R r ν := by
  set μ := ν.restrict (normalArc k)
  have : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hfin⟩
  let deltaExt : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun ω ω' ↦ ‖ω - ω'‖ + max (normalCutoffExt k R ω) (normalCutoffExt k R ω')
  have hdelta_cont : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      deltaExt p.1 p.2) :=
    (continuous_fst.sub continuous_snd).norm.add
      (((continuous_normalCutoffExt hk hR).comp continuous_fst).max
        ((continuous_normalCutoffExt hk hR).comp continuous_snd))
  have hμ_compl : μ (normalArc k)ᶜ = 0 := by
    rw [Measure.restrict_apply (measurableSet_normalArc hk).compl, Set.compl_inter_self,
      measure_empty]
  have hprod_compl : (μ.prod μ) (normalArc k ×ˢ normalArc k)ᶜ = 0 := by
    have hsub : (normalArc k ×ˢ normalArc k)ᶜ ⊆
        (normalArc k)ᶜ ×ˢ Set.univ ∪ Set.univ ×ˢ (normalArc k)ᶜ := by
      rintro ⟨x, y⟩ hxy
      rw [mem_compl_iff, mem_prod, not_and_or] at hxy
      exact hxy.elim (fun hx ↦ Or.inl ⟨hx, trivial⟩) (fun hy ↦ Or.inr ⟨trivial, hy⟩)
    refine measure_mono_null hsub ?_
    rw [← bot_eq_zero, eq_bot_iff, bot_eq_zero]
    exact (measure_union_le _ _).trans_eq (by simp [Measure.prod_prod, hμ_compl])
  have htilde_int : tildePairMass k R r ν =
      ∫⁻ ω in normalArc k, ν ({ω' | deltaExt ω ω' ≤ r} ∩ normalArc k) ∂ν := by
    have htilde_eq : tildePairMass k R r ν = (μ.prod μ) {p | deltaExt p.1 p.2 ≤ r} := by
      rw [tildePairMass_def]
      refine measure_congr (ae_eq_set.mpr ⟨?_, ?_⟩)
      · refine measure_mono_null (fun p hp ↦ ?_) hprod_compl
        rw [mem_compl_iff]
        intro hp_mem
        apply hp.2
        rw [mem_ofPred_eq]
        have hd_eq : intrinsicDelta k R p.1 p.2 = deltaExt p.1 p.2 := by
          rw [intrinsicDelta_def]; dsimp [deltaExt, normalCutoffExt]
          rw [normalCutoff_eq_tau_paramExt hk hp_mem.1, normalCutoff_eq_tau_paramExt hk hp_mem.2]
        exact hd_eq ▸ hp.1
      · refine measure_mono_null (fun p hp ↦ ?_) hprod_compl
        rw [mem_compl_iff]
        intro hp_mem
        apply hp.2
        rw [mem_ofPred_eq]
        have hd_eq : intrinsicDelta k R p.1 p.2 = deltaExt p.1 p.2 := by
          rw [intrinsicDelta_def]; dsimp [deltaExt, normalCutoffExt]
          rw [normalCutoff_eq_tau_paramExt hk hp_mem.1, normalCutoff_eq_tau_paramExt hk hp_mem.2]
        exact hd_eq.symm ▸ hp.1
    have hmeas_d : MeasurableSet
        {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) | deltaExt p.1 p.2 ≤ r} :=
      (isClosed_le hdelta_cont continuous_const).measurableSet
    rw [htilde_eq, Measure.prod_apply hmeas_d]
    refine lintegral_congr fun ω ↦ ?_
    have hslice : MeasurableSet (Prod.mk ω ⁻¹' {p | deltaExt p.1 p.2 ≤ r}) :=
      hmeas_d.preimage (continuous_const.prodMk continuous_id).measurable
    rw [Measure.restrict_apply hslice]
    rfl
  rw [pairMass_eq_setLIntegral hk hR hfin, pairMass_eq_setLIntegral hk hR hfin, htilde_int]
  constructor
  · refine (setLIntegral_mono' (measurableSet_sublevelArc hk hR) fun ω hω ↦ ?_).trans
      (lintegral_mono_set (sublevelArc_subset_normalArc k R (r / 2)))
    rw [mem_sublevelArc_iff] at hω
    refine measure_mono fun ω' ⟨hb, hω'⟩ ↦ ?_
    rw [mem_sublevelArc_iff] at hω'
    refine ⟨?_, hω'.1⟩
    rw [mem_ofPred_eq]
    dsimp [deltaExt, normalCutoffExt]
    rw [← normalCutoff_eq_tau_paramExt hk hω.1, ← normalCutoff_eq_tau_paramExt hk hω'.1]
    have hdist : ‖ω - ω'‖ ≤ r / 2 := by
      rw [← dist_eq_norm, dist_comm]; exact Metric.mem_closedBall.mp hb
    linarith [max_le hω.2 hω'.2]
  · have hrest_sub : ν.restrict (sublevelArc k R r) =
        (ν.restrict (normalArc k)).restrict (sublevelArc k R r) := by
      rw [Measure.restrict_restrict (measurableSet_sublevelArc hk hR),
        Set.inter_eq_left.mpr (sublevelArc_subset_normalArc k R r)]
    rw [hrest_sub, ← lintegral_indicator (measurableSet_sublevelArc hk hR)]
    refine setLIntegral_mono' (measurableSet_normalArc hk) fun ω hω ↦ ?_
    by_cases hω_sub : ω ∈ sublevelArc k R r
    · rw [Set.indicator_of_mem hω_sub]
      refine measure_mono fun ω' ⟨hd, hω'_arc⟩ ↦ ?_
      rw [mem_ofPred_eq] at hd
      dsimp [deltaExt, normalCutoffExt] at hd
      rw [← normalCutoff_eq_tau_paramExt hk hω, ← normalCutoff_eq_tau_paramExt hk hω'_arc] at hd
      have hc2_pos : 0 < normalCutoff k R ω' := by
        rw [normalCutoff_eq_tau_paramExt hk hω'_arc]
        exact monomialTau_pos hR (normalArcParamExt_mem_Icc k ω').1
      have hmax_nn : 0 ≤ max (normalCutoff k R ω) (normalCutoff k R ω') :=
        le_trans hc2_pos.le (le_max_right _ _)
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]; linarith
      · rw [mem_sublevelArc_iff]
        exact ⟨hω'_arc, (le_max_right _ _).trans (by linarith [norm_nonneg (ω - ω')])⟩
    · rw [Set.indicator_of_notMem hω_sub]
      have hempty : {ω' | deltaExt ω ω' ≤ r} ∩ normalArc k = ∅ := by
        ext ω'
        simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro hd hω'_arc
        apply hω_sub
        rw [mem_sublevelArc_iff]
        dsimp [deltaExt, normalCutoffExt] at hd
        rw [← normalCutoff_eq_tau_paramExt hk hω] at hd
        exact ⟨hω, (le_max_left _ _).trans (by linarith [norm_nonneg (ω - ω')])⟩
      rw [hempty, measure_empty]

/-! ### 3. Dyadic Energy Profile (`eq:dyadic-energy-profile`) and `cor:multiscale-detection` -/

/-- Maximal dyadic scale index $j_R^* = \lfloor \frac{k - 1}{k} \log_2 R \rfloor_+ + 1$, satisfying
$2^{-j_R^*} < R^{-(k - 1) / k} \le 2^{-(j_R^* - 1)}$. -/
noncomputable def dyadicScaleMax (k R : ℝ) : ℕ :=
  ⌊((k - 1) / k) * Real.logb 2 R⌋₊ + 1

lemma dyadicScaleMax_def (k R : ℝ) :
    dyadicScaleMax k R = ⌊((k - 1) / k) * Real.logb 2 R⌋₊ + 1 := by rfl

lemma dyadicScaleMax_bounds {k R : ℝ} (hk : 3 ≤ k) (hR : 1 ≤ R) :
    (2 : ℝ) ^ (-(dyadicScaleMax k R : ℝ)) < R ^ (-((k - 1) / k)) ∧
      R ^ (-((k - 1) / k)) ≤ 2 * (2 : ℝ) ^ (-(dyadicScaleMax k R : ℝ)) ∧
      ((dyadicScaleMax k R : ℝ) + 1) ≤ (3 + (Real.log 2)⁻¹) * (1 + Real.log R) := by
  have hRpos : 0 < R := by linarith
  set x := ((k - 1) / k) * Real.logb 2 R
  have hx_nn : 0 ≤ x := mul_nonneg (div_nonneg (by linarith) (by linarith))
    (Real.logb_nonneg (by norm_num) hR)
  have h2x : (2 : ℝ) ^ (-x) = R ^ (-((k - 1) / k)) := by
    dsimp [x]
    rw [show -(((k - 1) / k) * Real.logb 2 R) = Real.logb 2 R * (-((k - 1) / k)) by ring,
      Real.rpow_mul two_pos.le, Real.rpow_logb two_pos (by norm_num) hRpos]
  have hj_gt : x < (dyadicScaleMax k R : ℝ) := by
    rw [dyadicScaleMax_def, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one x
  have hj_le : (dyadicScaleMax k R : ℝ) - 1 ≤ x := by
    rw [dyadicScaleMax_def, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    exact Nat.floor_le hx_nn
  refine ⟨?_, ?_, ?_⟩
  · rw [← h2x]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  · rw [← h2x]
    have h1 : (2 : ℝ) ^ (-x) ≤ (2 : ℝ) ^ (1 - (dyadicScaleMax k R : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h2 : (2 : ℝ) ^ (1 - (dyadicScaleMax k R : ℝ)) =
        2 * (2 : ℝ) ^ (-(dyadicScaleMax k R : ℝ)) := by
      rw [sub_eq_add_neg, Real.rpow_add two_pos, Real.rpow_one]
    exact h1.trans_eq h2
  · have hk_le1 : (k - 1) / k ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hlogR_nn : 0 ≤ Real.log R := Real.log_nonneg hR
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hx_le : x ≤ (Real.log 2)⁻¹ * Real.log R := by
      dsimp only [x]
      rw [Real.logb, div_eq_inv_mul (Real.log R)]
      calc ((k - 1) / k) * ((Real.log 2)⁻¹ * Real.log R)
          ≤ 1 * ((Real.log 2)⁻¹ * Real.log R) :=
            mul_le_mul_of_nonneg_right hk_le1 (by positivity)
        _ = (Real.log 2)⁻¹ * Real.log R := one_mul _
    calc (dyadicScaleMax k R : ℝ) + 1
        = (⌊x⌋₊ : ℝ) + 2 := by rw [dyadicScaleMax_def, Nat.cast_add, Nat.cast_one]; ring
      _ ≤ x + 2 := by linarith [Nat.floor_le hx_nn]
      _ ≤ (Real.log 2)⁻¹ * Real.log R + 2 := by linarith
      _ ≤ (3 + (Real.log 2)⁻¹) * (1 + Real.log R) := by
          nlinarith [inv_pos.mpr hlog2_pos]

lemma pairMass_mono {k R r₁ r₂ : ℝ} (hk : 3 ≤ k) (hR : 0 < R) (hr : r₁ ≤ r₂)
    {ν : Measure (EuclideanSpace ℝ (Fin 2))} (hfin : ν (normalArc k) ≠ ⊤) :
    pairMass k R r₁ ν ≤ pairMass k R r₂ ν := by
  have hsub : sublevelArc k R r₁ ⊆ sublevelArc k R r₂ := fun ω hω ↦ by
    rw [mem_sublevelArc_iff] at hω ⊢
    exact ⟨hω.1, hω.2.trans hr⟩
  rw [pairMass_eq_setLIntegral hk hR hfin, pairMass_eq_setLIntegral hk hR hfin]
  refine (setLIntegral_mono' (measurableSet_sublevelArc hk hR) fun ω _ ↦ ?_).trans
    (lintegral_mono_set hsub)
  exact measure_mono (Set.inter_subset_inter (Metric.closedBall_subset_closedBall hr) hsub)

lemma tildePairMass_eq_zero_of_lt {k R r : ℝ} (hk : 3 ≤ k) (hR : 1 ≤ R)
    (hr : r < R ^ (-((k - 1) / k)))
    {ν : Measure (EuclideanSpace ℝ (Fin 2))} (hfin : ν (normalArc k) ≠ ⊤) :
    tildePairMass k R r ν = 0 := by
  set μ := ν.restrict (normalArc k)
  have : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hfin⟩
  have hμ_compl : μ (normalArc k)ᶜ = 0 := by
    rw [Measure.restrict_apply (measurableSet_normalArc hk).compl, Set.compl_inter_self,
      measure_empty]
  rw [tildePairMass_def]
  refine measure_mono_null (fun p hp ↦ ?_)
    (show (μ.prod μ) ((normalArc k)ᶜ ×ˢ Set.univ ∪ Set.univ ×ˢ (normalArc k)ᶜ) = 0 by
      rw [← bot_eq_zero, eq_bot_iff, bot_eq_zero]
      exact (measure_union_le _ _).trans_eq (by simp [Measure.prod_prod, hμ_compl]))
  by_contra hnot
  have hp_arc : p.1 ∈ normalArc k ∧ p.2 ∈ normalArc k :=
    ⟨by by_contra h1; exact hnot (Or.inl ⟨h1, trivial⟩),
      by by_contra h2; exact hnot (Or.inr ⟨trivial, h2⟩)⟩
  have hlo := (normalCutoff_bounds hk hR hp_arc.1).1
  rw [mem_ofPred_eq, intrinsicDelta_def] at hp
  have hmax : normalCutoff k R p.1 ≤ max (normalCutoff k R p.1) (normalCutoff k R p.2) :=
    le_max_left _ _
  linarith [norm_nonneg (p.1 - p.2)]

lemma tildePairMass_le_sq {k R r : ℝ} (ν : Measure (EuclideanSpace ℝ (Fin 2)))
    [SFinite (ν.restrict (normalArc k))] :
    tildePairMass k R r ν ≤ (ν (normalArc k)) ^ 2 := by
  rw [tildePairMass_def]
  calc ((ν.restrict (normalArc k)).prod (ν.restrict (normalArc k)))
          {p | intrinsicDelta k R p.1 p.2 ≤ r}
      ≤ ((ν.restrict (normalArc k)).prod (ν.restrict (normalArc k))) Set.univ :=
        measure_mono (Set.subset_univ _)
    _ = (ν (normalArc k)) ^ 2 := by
        rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, sq]

lemma pairMass_le_sq {k R r : ℝ} (_hk : 3 ≤ k) (_hR : 0 < R)
    {ν : Measure (EuclideanSpace ℝ (Fin 2))} (hfin : ν (normalArc k) ≠ ⊤) :
    pairMass k R r ν ≤ (ν (normalArc k)) ^ 2 := by
  have : IsFiniteMeasure (ν.restrict (sublevelArc k R r)) := by
    refine ⟨lt_of_le_of_lt ?_ (lt_top_iff_ne_top.mpr hfin)⟩
    rw [Measure.restrict_apply_univ]
    exact measure_mono (sublevelArc_subset_normalArc k R r)
  rw [pairMass_def]
  calc ((ν.restrict (sublevelArc k R r)).prod (ν.restrict (sublevelArc k R r)))
          {p | ‖p.1 - p.2‖ ≤ r}
      ≤ ((ν.restrict (sublevelArc k R r)).prod (ν.restrict (sublevelArc k R r))) Set.univ :=
        measure_mono (Set.subset_univ _)
    _ = (ν (sublevelArc k R r)) ^ 2 := by
        rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, sq]
    _ ≤ (ν (normalArc k)) ^ 2 :=
        pow_le_pow_left₀ bot_le (measure_mono (sublevelArc_subset_normalArc k R r)) 2

private lemma setLIntegral_biUnion_finset_le {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset β) (t : β → Set α) (f : α → ℝ≥0∞) :
    ∫⁻ x in ⋃ i ∈ s, t i, f x ∂μ ≤ ∑ i ∈ s, ∫⁻ x in t i, f x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (lintegral_union_le _ _ _).trans (add_le_add le_rfl ih)

lemma normPairMass_nonneg {k R r : ℝ} (hr : 0 < r)
    (ν : Measure (EuclideanSpace ℝ (Fin 2))) :
    0 ≤ normPairMass k R r ν := by
  rw [normPairMass_def]
  exact div_nonneg ENNReal.toReal_nonneg (mul_nonneg (sq_nonneg _) hr.le)

/-- General dyadic profile equivalence on the normal arc:
$\frac{\mathcal{I}_R(\nu)}{\nu(\Omega_k)^2} \asymp_k
1 + \sum_{j = 0}^{j_R^*} \mathfrak{q}_R(2^{-j}; \nu)$. -/
theorem intrinsicEnergy_dyadic_profile {k : ℝ} (hk : 3 ≤ k) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ {R : ℝ}, 1 ≤ R → ∀ {ν : Measure (EuclideanSpace ℝ (Fin 2))},
        0 < ν (normalArc k) → ν (normalArc k) ≠ ⊤ →
        let S := 1 + ∑ j ∈ Finset.range (dyadicScaleMax k R + 1),
          normPairMass k R ((2 : ℝ) ^ (-(j : ℝ))) ν
        c₁ * S ≤ (intrinsicEnergy k R ν).toReal / (ν (normalArc k)).toReal ^ 2 ∧
          (intrinsicEnergy k R ν).toReal / (ν (normalArc k)).toReal ^ 2 ≤ c₂ * S := by
  set D_max := 2 + (2 : ℝ) ^ ((k - 2) / 2)
  have hD_max_pos : 0 < D_max := by positivity
  set c₁ := min D_max⁻¹ (1 / 8) / 2
  have hc₁_pos : 0 < c₁ := half_pos (lt_min (inv_pos.mpr hD_max_pos) (by norm_num))
  refine ⟨c₁, 2, hc₁_pos, two_pos, fun {R} hR {ν} hpos hfin ↦ ?_⟩
  dsimp only
  have hRpos : 0 < R := by linarith
  set J := dyadicScaleMax k R
  set M_sq := (ν (normalArc k)).toReal ^ 2
  have hM1_ne : (ν (normalArc k)).toReal ≠ 0 := (ENNReal.toReal_pos hpos.ne' hfin).ne'
  have hM_pos : 0 < M_sq := sq_pos_of_pos (ENNReal.toReal_pos hpos.ne' hfin)
  have hM_enn : ENNReal.ofReal M_sq = (ν (normalArc k)) ^ 2 := by
    dsimp [M_sq]; rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin]
  have : IsFiniteMeasure (ν.restrict (normalArc k)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hfin⟩
  obtain ⟨hlc_enn, hI_fin_fn⟩ := layercake_intrinsicEnergy hk hRpos hfin
  have hI_fin : intrinsicEnergy k R ν ≠ ⊤ := (hI_fin_fn hpos).1
  set F : ℝ → ℝ≥0∞ := fun r ↦ tildePairMass k R r ν * ENNReal.ofReal ((r ^ 2)⁻¹)
  have hF_meas : Measurable F := by
    -- note `tildePairMass` is monotone, hence measurable!
    have hm_tilde : Monotone (fun r ↦ tildePairMass k R r ν) := fun r₁ r₂ h12 ↦ by
      dsimp only
      rw [tildePairMass_def, tildePairMass_def]
      exact measure_mono fun _ hp ↦ le_trans hp h12
    exact hm_tilde.measurable.mul (((measurable_id.pow_const 2).inv).ennreal_ofReal)
  -- Upper bound
  have hupper : (intrinsicEnergy k R ν).toReal / M_sq ≤
      2 * (1 + ∑ j ∈ Finset.range (J + 1), normPairMass k R ((2 : ℝ) ^ (-(j : ℝ))) ν) := by
    let U₀ : Set ℝ := Set.Ioc 0 ((2 : ℝ) ^ (-(J : ℝ)))
    let U_mid : ℕ → Set ℝ := fun j ↦
      Set.Ioc ((2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ))) ((2 : ℝ) ^ (-(j : ℝ)))
    let U_hi : Set ℝ := Set.Ioi 1
    have hcov : Set.Ioi (0 : ℝ) ⊆ U₀ ∪ (⋃ j ∈ Finset.range J, U_mid j) ∪ U_hi := by
      intro r (hr : 0 < r)
      rcases le_or_gt r ((2 : ℝ) ^ (-(J : ℝ))) with hle0 | hgt0
      · exact Or.inl (Or.inl ⟨hr, hle0⟩)
      · rcases lt_or_ge 1 r with hgt1 | hle1
        · exact Or.inr hgt1
        · left; right
          set y := -Real.logb 2 r
          have hy_nn : 0 ≤ y := neg_nonneg.mpr (Real.logb_nonpos (by norm_num) hr.le hle1)
          have hy_lt : y < (J : ℝ) := by
            have h1 := (Real.lt_logb_iff_rpow_lt (by norm_num) hr).mpr hgt0
            dsimp [y]; linarith
          set j := ⌊y⌋₊
          have hj_lt : j < J := (Nat.floor_lt hy_nn).mpr hy_lt
          rw [mem_iUnion₂]
          refine ⟨j, Finset.mem_range.mpr hj_lt, ?_, ?_⟩
          · have h1 : -(((j + 1 : ℕ) : ℝ)) < Real.logb 2 r := by
              push_cast; have := Nat.lt_floor_add_one y; dsimp [y] at this; linarith
            exact (Real.lt_logb_iff_rpow_lt (by norm_num) hr).mp h1
          · have h1 : Real.logb 2 r ≤ -(j : ℝ) := by
              have := Nat.floor_le hy_nn; dsimp [y] at this; linarith
            exact (Real.logb_le_iff_le_rpow (by norm_num) hr).mp h1
    have hU₀_zero : ∫⁻ r in U₀, F r = 0 := by
      have hj_lt_rho := (dyadicScaleMax_bounds hk hR).1
      refine nonpos_iff_eq_zero.mp ((setLIntegral_mono' (measurableSet_Ioc : MeasurableSet U₀)
        fun r hr ↦ ?_).trans_eq lintegral_zero)
      dsimp [F]
      rw [tildePairMass_eq_zero_of_lt hk hR (lt_of_le_of_lt hr.2 hj_lt_rho) hfin, zero_mul]
    have hU_hi_bd : ∫⁻ r in U_hi, F r ≤ ENNReal.ofReal M_sq := by
      have hpw : ∀ r ∈ U_hi, F r ≤ ENNReal.ofReal M_sq * ENNReal.ofReal ((r ^ 2)⁻¹) :=
        fun r _ ↦ by
          dsimp [F]
          rw [hM_enn]
          exact mul_le_mul_of_nonneg_right (tildePairMass_le_sq ν) bot_le
      have h1_int : ∫⁻ r in Set.Ioi (1 : ℝ), ENNReal.ofReal ((r ^ 2)⁻¹) = 1 := by
        have h := setLIntegral_Ici_inv_sq zero_lt_one
        rw [lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
          Set.inter_eq_left.mpr (fun _ hr ↦ lt_of_lt_of_le zero_lt_one hr),
          Measure.restrict_congr_set Ioi_ae_eq_Ici.symm, inv_one, ENNReal.ofReal_one] at h
        exact h
      calc ∫⁻ r in U_hi, F r
          ≤ ∫⁻ r in U_hi, ENNReal.ofReal M_sq * ENNReal.ofReal ((r ^ 2)⁻¹) :=
            setLIntegral_mono' measurableSet_Ioi hpw
        _ = ENNReal.ofReal M_sq * ∫⁻ r in Set.Ioi (1 : ℝ), ENNReal.ofReal ((r ^ 2)⁻¹) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal M_sq := by rw [h1_int, mul_one]
    have hU_mid_bd : ∀ j : ℕ, ∫⁻ r in U_mid j, F r ≤
        ENNReal.ofReal (2 * M_sq * normPairMass k R ((2 : ℝ) ^ (-(j : ℝ))) ν) := by
      intro j
      set rj := (2 : ℝ) ^ (-(j : ℝ))
      set rj1 := (2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ))
      have hrj_pos : 0 < rj := Real.rpow_pos_of_pos two_pos _
      have hrj1_pos : 0 < rj1 := Real.rpow_pos_of_pos two_pos _
      have hrj1_eq : rj1 = rj / 2 := by
        dsimp [rj, rj1]
        rw [Nat.cast_add, Nat.cast_one, neg_add, Real.rpow_add two_pos, Real.rpow_neg_one]
        ring
      have hpw : ∀ r ∈ U_mid j,
          F r ≤ pairMass k R rj ν * ENNReal.ofReal ((rj1 ^ 2)⁻¹) := fun r hr ↦ by
        dsimp [F]
        have h1 := (pairMass_le_tildePairMass_le hk hRpos (lt_trans hrj1_pos hr.1) hfin).2.trans
          (pairMass_mono hk hRpos hr.2 hfin)
        have h2 : (r ^ 2)⁻¹ ≤ (rj1 ^ 2)⁻¹ :=
          inv_anti₀ (sq_pos_of_pos hrj1_pos) (pow_le_pow_left₀ hrj1_pos.le hr.1.le 2)
        exact mul_le_mul h1 (ENNReal.ofReal_le_ofReal h2) bot_le bot_le
      have hp_fin : pairMass k R rj ν ≠ ⊤ :=
        (lt_of_le_of_lt (pairMass_le_sq hk hRpos hfin)
          (ENNReal.pow_lt_top (lt_top_iff_ne_top.mpr hfin))).ne
      calc ∫⁻ r in U_mid j, F r
          ≤ ∫⁻ _r in U_mid j, pairMass k R rj ν * ENNReal.ofReal ((rj1 ^ 2)⁻¹) :=
            setLIntegral_mono' measurableSet_Ioc hpw
        _ = pairMass k R rj ν * ENNReal.ofReal ((rj1 ^ 2)⁻¹) * volume (U_mid j) :=
            setLIntegral_const _ _
        _ = ENNReal.ofReal (2 * M_sq * normPairMass k R rj ν) := by
            dsimp [U_mid]
            change _ * volume (Set.Ioc rj1 rj) = _
            rw [Real.volume_Ioc, ← ENNReal.ofReal_toReal hp_fin,
              ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            rw [normPairMass_def, hrj1_eq]
            dsimp [M_sq]
            field_simp; ring
    have htot_enn : intrinsicEnergy k R ν ≤
        ENNReal.ofReal (M_sq * (1 + 2 * ∑ j ∈ Finset.range (J + 1),
          normPairMass k R ((2 : ℝ) ^ (-(j : ℝ))) ν)) := by
      have hbi : ∫⁻ r in ⋃ j ∈ Finset.range J, U_mid j, F r ≤
          ∑ j ∈ Finset.range (J + 1),
            ENNReal.ofReal (2 * M_sq * normPairMass k R ((2 : ℝ) ^ (-(j : ℝ))) ν) :=
        (setLIntegral_biUnion_finset_le _ _ _).trans
          ((Finset.sum_le_sum fun j _ ↦ hU_mid_bd j).trans
            (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_succ J))))
      calc intrinsicEnergy k R ν
          = ∫⁻ r in Set.Ioi (0 : ℝ), F r := hlc_enn
        _ ≤ ∫⁻ r in U₀ ∪ (⋃ j ∈ Finset.range J, U_mid j) ∪ U_hi, F r :=
            lintegral_mono_set hcov
        _ ≤ (∫⁻ r in U₀, F r) + (∫⁻ r in ⋃ j ∈ Finset.range J, U_mid j, F r) +
              (∫⁻ r in U_hi, F r) :=
            (lintegral_union_le _ _ _).trans (add_le_add (lintegral_union_le _ _ _) le_rfl)
        _ ≤ 0 + (∑ j ∈ Finset.range (J + 1),
              ENNReal.ofReal (2 * M_sq * normPairMass k R ((2 : ℝ) ^ (-(j : ℝ))) ν)) +
              ENNReal.ofReal M_sq :=
            add_le_add (add_le_add hU₀_zero.le hbi) hU_hi_bd
        _ = ENNReal.ofReal (M_sq * (1 + 2 * ∑ j ∈ Finset.range (J + 1),
              normPairMass k R ((2 : ℝ) ^ (-(j : ℝ))) ν)) := by
            have hnn_j : ∀ j ∈ Finset.range (J + 1),
                0 ≤ 2 * M_sq * normPairMass k R ((2 : ℝ) ^ (-(j : ℝ))) ν := fun j _ ↦
              mul_nonneg (by positivity)
                (normPairMass_nonneg (Real.rpow_pos_of_pos two_pos _) ν)
            rw [zero_add, ← ENNReal.ofReal_sum_of_nonneg hnn_j,
              ← ENNReal.ofReal_add (Finset.sum_nonneg hnn_j) hM_pos.le]
            congr 1; rw [← Finset.mul_sum]; ring
    have htot_real := (ENNReal.toReal_le_toReal hI_fin ENNReal.ofReal_ne_top).mpr htot_enn
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (J + 1),
        normPairMass k R ((2 : ℝ) ^ (-(j : ℝ))) ν :=
      Finset.sum_nonneg fun j _ ↦ normPairMass_nonneg (Real.rpow_pos_of_pos two_pos _) ν
    rw [ENNReal.toReal_ofReal (by positivity)] at htot_real
    have hdiv : (intrinsicEnergy k R ν).toReal / M_sq ≤
        1 + 2 * ∑ j ∈ Finset.range (J + 1), normPairMass k R ((2 : ℝ) ^ (-(j : ℝ))) ν :=
      (div_le_iff₀ hM_pos).mpr (by linarith)
    linarith
  -- Lower bound
  have hlower_mac : D_max⁻¹ ≤ (intrinsicEnergy k R ν).toReal / M_sq := by
    have hI_ge : ENNReal.ofReal (D_max⁻¹ * M_sq) ≤ intrinsicEnergy k R ν := by
      rw [ENNReal.ofReal_mul (by positivity), hM_enn, intrinsicEnergy_def]
      calc ENNReal.ofReal D_max⁻¹ * (ν (normalArc k)) ^ 2
          = ∫⁻ _ω in normalArc k, ∫⁻ _ω' in normalArc k, ENNReal.ofReal D_max⁻¹ ∂ν ∂ν := by
            simp only [setLIntegral_const, sq]; ring
        _ ≤ ∫⁻ ω in normalArc k, ∫⁻ ω' in normalArc k,
              ENNReal.ofReal ((intrinsicDelta k R ω ω')⁻¹) ∂ν ∂ν := by
            refine setLIntegral_mono' (measurableSet_normalArc hk) fun ω hω ↦
              setLIntegral_mono' (measurableSet_normalArc hk) fun ω' hω' ↦
                ENNReal.ofReal_le_ofReal ?_
            have hd_pos : 0 < intrinsicDelta k R ω ω' := by
              rw [intrinsicDelta_def]
              exact add_pos_of_nonneg_of_pos (norm_nonneg _)
                (lt_of_lt_of_le (lt_of_lt_of_le (Real.rpow_pos_of_pos hRpos _)
                  (normalCutoff_bounds hk hR hω).1) (le_max_left _ _))
            have hd_le : intrinsicDelta k R ω ω' ≤ D_max := by
              rw [intrinsicDelta_def]
              have hn_ω : ‖ω‖ = 1 := by
                rw [normalArc_def] at hω; rcases hω with ⟨t, ht, rfl⟩
                rw [monomialNormal_eq_normalVec ht.1, norm_normalVec]
              have hn_ω' : ‖ω'‖ = 1 := by
                rw [normalArc_def] at hω'; rcases hω' with ⟨t, ht, rfl⟩
                rw [monomialNormal_eq_normalVec ht.1, norm_normalVec]
              have hch : ‖ω - ω'‖ ≤ 2 :=
                (norm_sub_le ω ω').trans (by rw [hn_ω, hn_ω']; norm_num)
              have hR_half_le1 : R ^ (-(1 / 2 : ℝ)) ≤ 1 :=
                Real.rpow_le_one_of_one_le_of_nonpos hR (by norm_num)
              have hc_ω : normalCutoff k R ω ≤ (2 : ℝ) ^ ((k - 2) / 2) :=
                ((normalCutoff_bounds hk hR hω).2.1.trans
                  (normalCutoff_bounds hk hR hω).2.2).trans
                  (mul_le_of_le_one_right (Real.rpow_nonneg two_pos.le _) hR_half_le1)
              have hc_ω' : normalCutoff k R ω' ≤ (2 : ℝ) ^ ((k - 2) / 2) :=
                ((normalCutoff_bounds hk hR hω').2.1.trans
                  (normalCutoff_bounds hk hR hω').2.2).trans
                  (mul_le_of_le_one_right (Real.rpow_nonneg two_pos.le _) hR_half_le1)
              dsimp [D_max]; linarith [max_le hc_ω hc_ω']
            exact inv_anti₀ hd_pos hd_le
    have htr := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hI_fin).mpr hI_ge
    rw [ENNReal.toReal_ofReal (by positivity)] at htr
    exact (le_div_iff₀ hM_pos).mpr htr
  have hlower_sum : (1 / 8 : ℝ) *
      (∑ j ∈ Finset.range (J + 1), normPairMass k R ((2 : ℝ) ^ (-(j : ℝ))) ν) ≤
      (intrinsicEnergy k R ν).toReal / M_sq := by
    let K_int : ℕ → Set ℝ := fun j ↦
      Set.Ioc ((2 : ℝ) ^ (1 - (j : ℝ))) ((2 : ℝ) ^ (2 - (j : ℝ)))
    have hdisj : (↑(Finset.range (J + 1)) : Set ℕ).PairwiseDisjoint K_int := by
      intro i _ j _ hij
      rw [Function.onFun, Set.disjoint_left]
      intro r hri hrj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hij1 : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        have hexp : (2 : ℝ) ^ (2 - (j : ℝ)) ≤ (2 : ℝ) ^ (1 - (i : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        linarith [hri.1, hrj.2]
      · have hji1 : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        have hexp : (2 : ℝ) ^ (2 - (i : ℝ)) ≤ (2 : ℝ) ^ (1 - (j : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        linarith [hrj.1, hri.2]
    have hsub_Ioi : (⋃ j ∈ Finset.range (J + 1), K_int j) ⊆ Set.Ioi (0 : ℝ) := by
      rintro r hr
      rw [mem_iUnion₂] at hr
      rcases hr with ⟨j, _, hrj⟩
      exact lt_trans (Real.rpow_pos_of_pos two_pos _) hrj.1
    have hKj_lo : ∀ j : ℕ,
        ENNReal.ofReal ((1 / 8 : ℝ) * M_sq * normPairMass k R ((2 : ℝ) ^ (-(j : ℝ))) ν) ≤
          ∫⁻ r in K_int j, F r := by
      intro j
      set rj := (2 : ℝ) ^ (-(j : ℝ))
      have hrj_pos : 0 < rj := Real.rpow_pos_of_pos two_pos _
      have ha_eq : (2 : ℝ) ^ (1 - (j : ℝ)) = 2 * rj := by
        dsimp [rj]; rw [sub_eq_add_neg, Real.rpow_add two_pos, Real.rpow_one]
      have hb_eq : (2 : ℝ) ^ (2 - (j : ℝ)) = 4 * rj := by
        dsimp [rj]; rw [sub_eq_add_neg, Real.rpow_add two_pos]; norm_num
      have hpw : ∀ r ∈ K_int j,
          pairMass k R rj ν * ENNReal.ofReal (((4 * rj) ^ 2)⁻¹) ≤ F r := fun r hr ↦ by
        dsimp [K_int] at hr
        rw [ha_eq, hb_eq] at hr
        dsimp [F]
        have hr_pos : 0 < r := lt_trans (by positivity) hr.1
        have h1 : pairMass k R rj ν ≤ tildePairMass k R r ν :=
          (pairMass_mono hk hRpos (by linarith [hr.1] : rj ≤ r / 2) hfin).trans
            (pairMass_le_tildePairMass_le hk hRpos hr_pos hfin).1
        have h2 : ((4 * rj) ^ 2)⁻¹ ≤ (r ^ 2)⁻¹ :=
          inv_anti₀ (sq_pos_of_pos hr_pos) (pow_le_pow_left₀ hr_pos.le hr.2 2)
        exact mul_le_mul h1 (ENNReal.ofReal_le_ofReal h2) bot_le bot_le
      have hp_fin : pairMass k R rj ν ≠ ⊤ :=
        (lt_of_le_of_lt (pairMass_le_sq hk hRpos hfin)
          (ENNReal.pow_lt_top (lt_top_iff_ne_top.mpr hfin))).ne
      calc ENNReal.ofReal ((1 / 8 : ℝ) * M_sq * normPairMass k R rj ν)
          = pairMass k R rj ν * ENNReal.ofReal (((4 * rj) ^ 2)⁻¹) * volume (K_int j) := by
            dsimp [K_int]
            rw [Real.volume_Ioc, ha_eq, hb_eq, ← ENNReal.ofReal_toReal hp_fin,
              ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            rw [normPairMass_def]
            dsimp [M_sq]; field_simp; ring
        _ = ∫⁻ _r in K_int j, pairMass k R rj ν * ENNReal.ofReal (((4 * rj) ^ 2)⁻¹) :=
            (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ r in K_int j, F r := setLIntegral_mono' measurableSet_Ioc hpw
    have hnn_j : ∀ j ∈ Finset.range (J + 1),
        0 ≤ (1 / 8 : ℝ) * M_sq * normPairMass k R ((2 : ℝ) ^ (-(j : ℝ))) ν := fun j _ ↦
      mul_nonneg (by positivity) (normPairMass_nonneg (Real.rpow_pos_of_pos two_pos _) ν)
    have hsum_enn : ENNReal.ofReal ((1 / 8 : ℝ) * M_sq *
        ∑ j ∈ Finset.range (J + 1), normPairMass k R ((2 : ℝ) ^ (-(j : ℝ))) ν) ≤
        intrinsicEnergy k R ν := by
      calc ENNReal.ofReal ((1 / 8 : ℝ) * M_sq *
              ∑ j ∈ Finset.range (J + 1), normPairMass k R ((2 : ℝ) ^ (-(j : ℝ))) ν)
          = ∑ j ∈ Finset.range (J + 1),
              ENNReal.ofReal
                ((1 / 8 : ℝ) * M_sq * normPairMass k R ((2 : ℝ) ^ (-(j : ℝ))) ν) := by
            rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg hnn_j]
        _ ≤ ∑ j ∈ Finset.range (J + 1), ∫⁻ r in K_int j, F r :=
            Finset.sum_le_sum fun j _ ↦ hKj_lo j
        _ = ∫⁻ r in ⋃ j ∈ Finset.range (J + 1), K_int j, F r :=
            (lintegral_biUnion_finset hdisj (fun _ _ ↦ measurableSet_Ioc) F).symm
        _ ≤ ∫⁻ r in Set.Ioi (0 : ℝ), F r := lintegral_mono_set hsub_Ioi
        _ = intrinsicEnergy k R ν := hlc_enn.symm
    have htr := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hI_fin).mpr hsum_enn
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (J + 1),
        normPairMass k R ((2 : ℝ) ^ (-(j : ℝ))) ν :=
      Finset.sum_nonneg fun j _ ↦ normPairMass_nonneg (Real.rpow_pos_of_pos two_pos _) ν
    rw [ENNReal.toReal_ofReal (by positivity)] at htr
    exact (le_div_iff₀ hM_pos).mpr (by linarith)
  refine ⟨?_, hupper⟩
  have h1 : min D_max⁻¹ (1 / 8) ≤ (intrinsicEnergy k R ν).toReal / M_sq :=
    (min_le_left _ _).trans hlower_mac
  have h2 : min D_max⁻¹ (1 / 8) *
      (∑ j ∈ Finset.range (J + 1), normPairMass k R ((2 : ℝ) ^ (-(j : ℝ))) ν) ≤
      (intrinsicEnergy k R ν).toReal / M_sq :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _)
      (Finset.sum_nonneg fun _ _ ↦ normPairMass_nonneg (Real.rpow_pos_of_pos two_pos _) ν)).trans
      hlower_sum
  dsimp [c₁]; linarith

/-- Equation `eq:dyadic-energy-profile` (`50_multiscale_frostman_RGM-EN.tex:100-105`):
for real $k \ge 3$, $R \ge 1$, and $f \in L^2(\sigma)$ with $0 < \|f\|_2 < \infty$,
$\frac{\mathcal{E}_{R, k}(f)}{\|f\|_2^4} \asymp_k
1 + \sum_{j = 0}^{j_R^*} \mathfrak{q}_R(2^{-j}; \nu_f)$. -/
theorem dyadic_energy_profile {k : ℝ} (hk : 3 ≤ k) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ {R : ℝ}, 1 ≤ R → ∀ {f : ℝ → ℂ},
        AEStronglyMeasurable f (monomialSigma k) →
        0 < (∫⁻ t, ENNReal.ofReal (‖f t‖ ^ 2) ∂monomialSigma k) →
        (∫⁻ t, ENNReal.ofReal (‖f t‖ ^ 2) ∂monomialSigma k) ≠ ⊤ →
        let m₂ := (∫⁻ t, ENNReal.ofReal (‖f t‖ ^ 2) ∂monomialSigma k).toReal
        let S := 1 + ∑ j ∈ Finset.range (dyadicScaleMax k R + 1),
          normPairMass k R ((2 : ℝ) ^ (-(j : ℝ))) (monomialPushforward k f)
        c₁ * S ≤ (monomialEnergy k R f).toReal / m₂ ^ 2 ∧
          (monomialEnergy k R f).toReal / m₂ ^ 2 ≤ c₂ * S := by
  obtain ⟨b₁, b₂, hb₁, hb₂, hprof⟩ := intrinsicEnergy_dyadic_profile hk
  refine ⟨b₁, (2 : ℝ) ^ ((k - 2) / 2) * b₂, hb₁, mul_pos (Real.rpow_pos_of_pos two_pos _) hb₂,
    fun {R} hR {f} hf hpos hfin ↦ ?_⟩
  dsimp only
  set ν := monomialPushforward k f
  have hν_eq : ν (normalArc k) = ∫⁻ t, ENNReal.ofReal (‖f t‖ ^ 2) ∂monomialSigma k :=
    monomialPushforward_normalArc_eq hk f
  have hν_pos : 0 < ν (normalArc k) := hν_eq.symm ▸ hpos
  have hν_fin : ν (normalArc k) ≠ ⊤ := hν_eq.symm ▸ hfin
  have hEI := monomialEnergy_asymp_intrinsicEnergy hk hR hf
  have hI_fin : intrinsicEnergy k R ν ≠ ⊤ :=
    ((layercake_intrinsicEnergy hk (by linarith) hν_fin).2 hν_pos).1
  have hE_fin : monomialEnergy k R f ≠ ⊤ :=
    (lt_of_le_of_lt hEI.2 (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (lt_top_iff_ne_top.mpr hI_fin))).ne
  have hm2_pos : 0 < (ν (normalArc k)).toReal ^ 2 :=
    sq_pos_of_pos (ENNReal.toReal_pos hν_pos.ne' hν_fin)
  have hpr := hprof hR hν_pos hν_fin
  rw [← hν_eq]
  constructor
  · exact hpr.1.trans (div_le_div_of_nonneg_right
      ((ENNReal.toReal_le_toReal hI_fin hE_fin).mpr hEI.1) hm2_pos.le)
  · have htr := (ENNReal.toReal_le_toReal hE_fin
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI_fin)).mpr hEI.2
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg two_pos.le _)] at htr
    calc (monomialEnergy k R f).toReal / (ν (normalArc k)).toReal ^ 2
        ≤ ((2 : ℝ) ^ ((k - 2) / 2) * (intrinsicEnergy k R ν).toReal) /
            (ν (normalArc k)).toReal ^ 2 :=
          div_le_div_of_nonneg_right htr hm2_pos.le
      _ = (2 : ℝ) ^ ((k - 2) / 2) *
            ((intrinsicEnergy k R ν).toReal / (ν (normalArc k)).toReal ^ 2) :=
          mul_div_assoc _ _ _
      _ ≤ (2 : ℝ) ^ ((k - 2) / 2) *
            (b₂ * (1 + ∑ j ∈ Finset.range (dyadicScaleMax k R + 1),
              normPairMass k R ((2 : ℝ) ^ (-(j : ℝ))) ν)) :=
          mul_le_mul_of_nonneg_left hpr.2 (Real.rpow_nonneg two_pos.le _)
      _ = ((2 : ℝ) ^ ((k - 2) / 2) * b₂) *
            (1 + ∑ j ∈ Finset.range (dyadicScaleMax k R + 1),
              normPairMass k R ((2 : ℝ) ^ (-(j : ℝ))) ν) := by ring

/-- Corollary `cor:multiscale-detection` (`50_multiscale_frostman_RGM-EN.tex:111-129`, Distribution
of the energy across dyadic scales): there exist $C_k \ge 1$ and $c_k > 0$ depending only on $k$
such that whenever $\mathcal{E}_{R, k}(f) \ge \Lambda \|f\|_2^4$ (with $0 < \|f\|_2 < \infty$),
$\sum_{j = 0}^{j_R^*} \mathfrak{q}_R(2^{-j}; \nu_f) \ge c_k (\Lambda - C_k)$, and for
$\Lambda \ge 2 C_k$ one has $\sum_{j = 0}^{j_R^*} \mathfrak{q}_R(2^{-j}; \nu_f) \ge
\frac{c_k}{2} \Lambda$. -/
theorem multiscale_detection {k : ℝ} (hk : 3 ≤ k) :
    ∃ C_k c_k : ℝ, 1 ≤ C_k ∧ 0 < c_k ∧
      ∀ {R Λ : ℝ}, 1 ≤ R → ∀ {f : ℝ → ℂ},
        AEStronglyMeasurable f (monomialSigma k) →
        0 < (∫⁻ t, ENNReal.ofReal (‖f t‖ ^ 2) ∂monomialSigma k) →
        (∫⁻ t, ENNReal.ofReal (‖f t‖ ^ 2) ∂monomialSigma k) ≠ ⊤ →
        ENNReal.ofReal Λ * (∫⁻ t, ENNReal.ofReal (‖f t‖ ^ 2) ∂monomialSigma k) ^ 2 ≤
          monomialEnergy k R f →
        c_k * (Λ - C_k) ≤
            (∑ j ∈ Finset.range (dyadicScaleMax k R + 1),
              normPairMass k R ((2 : ℝ) ^ (-(j : ℝ))) (monomialPushforward k f)) ∧
          (2 * C_k ≤ Λ →
            (c_k / 2) * Λ ≤
              ∑ j ∈ Finset.range (dyadicScaleMax k R + 1),
                normPairMass k R ((2 : ℝ) ^ (-(j : ℝ))) (monomialPushforward k f)) := by
  obtain ⟨_, c₂, _, hc₂, hprof⟩ := dyadic_energy_profile hk
  set C_k := max 1 c₂
  have hC_ge1 : 1 ≤ C_k := le_max_left _ _
  have hC_pos : 0 < C_k := lt_of_lt_of_le zero_lt_one hC_ge1
  refine ⟨C_k, C_k⁻¹, hC_ge1, inv_pos.mpr hC_pos, fun {R Λ} hR {f} hf hpos hfin hΛ ↦ ?_⟩
  set m_enn := ∫⁻ t, ENNReal.ofReal (‖f t‖ ^ 2) ∂monomialSigma k
  set m₂ := m_enn.toReal
  have hm2_pos : 0 < m₂ ^ 2 := sq_pos_of_pos (ENNReal.toReal_pos hpos.ne' hfin)
  set Q_sum := ∑ j ∈ Finset.range (dyadicScaleMax k R + 1),
    normPairMass k R ((2 : ℝ) ^ (-(j : ℝ))) (monomialPushforward k f)
  have hQ_nn : 0 ≤ Q_sum :=
    Finset.sum_nonneg fun _ _ ↦ normPairMass_nonneg (Real.rpow_pos_of_pos two_pos _) _
  have hup : (monomialEnergy k R f).toReal / m₂ ^ 2 ≤ c₂ * (1 + Q_sum) :=
    (hprof hR hf hpos hfin).2
  have hE_fin : monomialEnergy k R f ≠ ⊤ := by
    set ν := monomialPushforward k f
    have hν_eq : ν (normalArc k) = m_enn := monomialPushforward_normalArc_eq hk f
    have hI_fin := ((layercake_intrinsicEnergy hk (by linarith : 0 < R) (hν_eq.symm ▸ hfin)).2
      (hν_eq.symm ▸ hpos)).1
    exact (lt_of_le_of_lt (monomialEnergy_asymp_intrinsicEnergy hk hR hf).2
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hI_fin))).ne
  have hmain : C_k⁻¹ * (Λ - C_k) ≤ Q_sum := by
    rcases le_or_gt Λ C_k with hle | hgt
    · have : C_k⁻¹ * (Λ - C_k) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hC_pos.le) (by linarith)
      linarith
    · have hΛ_pos : 0 < Λ := lt_trans hC_pos hgt
      have htr := (ENNReal.toReal_le_toReal
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.pow_ne_top hfin)) hE_fin).mpr hΛ
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hΛ_pos.le, ENNReal.toReal_pow] at htr
      have hΛ_le : Λ ≤ (monomialEnergy k R f).toReal / m₂ ^ 2 :=
        (le_div_iff₀ hm2_pos).mpr htr
      have h1 : Λ ≤ C_k * (1 + Q_sum) :=
        hΛ_le.trans (hup.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)))
      rw [inv_mul_le_iff₀ hC_pos]
      linarith
  refine ⟨hmain, fun h2C ↦ ?_⟩
  have hhalf : (C_k⁻¹ / 2) * Λ ≤ C_k⁻¹ * (Λ - C_k) := by
    have : Λ / 2 ≤ Λ - C_k := by linarith
    nlinarith [inv_pos.mpr hC_pos]
  exact hhalf.trans hmain

end Papers.arxiv_2609_20643
