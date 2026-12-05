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

public import Papers.arxiv_2609_20643.FrostmanCantor

/-!
# Sharpness of the Frostman Energy Bounds (`prop:frostman-sharpness`)

This module completes Section 5.2 (`50_multiscale_frostman_RGM-EN.tex:525-583`) of
`arXiv:2609.20643` by proving Proposition `prop:frostman-sharpness` (`frostman_sharpness`): for
every real $k \ge 3$ and $0 < s \le 1$, all four regimes of $\Phi_{k, s}(R)$ (including the
critical logarithmic growth at $s = s_c(k) = \frac{k - 2}{3 k - 4}$) are attained up to constants
depending only on $(k, s)$ by curve-realized angular measures $\nu_f = (\mathcal{N}_k)_\#(|f|^2\,
d\sigma)$ satisfying `IsAngularFrostman k s Fs` with a fixed $(k, s)$-Frostman constant $F_s$
independent of $R$.

All results are proved under standard Lean axioms.

## Formalization Notes

None.
-/

public section

open scoped Real ENNReal NNReal Topology
open MeasureTheory Set Filter

namespace Papers.arxiv_2609_20643

/-- Contraction ratio $\theta = 2^{-1 / s} \in (0, 1 / 2)$ and scaling identity
$(2^m)^{-1} = (\theta^m)^s$ for $0 < s < 1$. -/
private lemma cantorTheta_props {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    let θ := (2 : ℝ) ^ (-1 / s)
    0 < θ ∧ θ < 1 / 2 ∧ θ < 1 ∧ (∀ m : ℕ, ((2 : ℝ) ^ m)⁻¹ = (θ ^ m) ^ s) := by
  dsimp only
  set θ := (2 : ℝ) ^ (-1 / s)
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos two_pos _
  have hθ_half : θ < 1 / 2 := by
    have hexp : -1 / s < -1 := by rw [neg_div, neg_lt_neg_iff, one_lt_div hs0]; exact hs1
    calc θ < (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp
      _ = 1 / 2 := by norm_num
  have hθs : θ ^ s = 1 / 2 := by
    dsimp [θ]
    rw [← Real.rpow_mul two_pos.le, neg_div, neg_mul, one_div_mul_cancel hs0.ne',
      Real.rpow_neg_one]
    norm_num
  refine ⟨hθ0, hθ_half, by linarith, fun m ↦ ?_⟩
  rw [← Real.rpow_natCast θ m, ← Real.rpow_mul hθ0.le, mul_comm (m : ℝ) s,
    Real.rpow_mul hθ0.le, hθs, Real.rpow_natCast, one_div, inv_pow]

/-- Subcritical sharpness ($0 < s < s_c(k)$): concentrating a single generation-$m$ Cantor block at
the flat normal $\mathcal{N}_k(0)$ with $\theta^m \asymp \rho_0 / k$ yields
$\mathcal{I}_R(\nu_f) \gtrsim_{k, s} R^{\frac{k - 1}{k}(1 - 2 s)}$ for all $R \ge 1$. -/
private lemma frostman_sharpness_subcritical {k s : ℝ} (hk : 3 ≤ k)
    (hs0 : 0 < s) (hs_lt : s < criticalFrostmanExp k) :
    ∃ Fs > 0, ∃ c > 0, ∀ {R : ℝ}, 1 ≤ R → ∃ f : ℝ → ℂ,
      AEStronglyMeasurable f (monomialSigma k) ∧
      (∫⁻ t, ENNReal.ofReal (‖f t‖ ^ 2) ∂monomialSigma k = 1) ∧
      IsAngularFrostman k s Fs (monomialPushforward k f) ∧
      c * frostmanGrowth k s R ≤
        (intrinsicEnergy k R (monomialPushforward k f)).toReal /
          ((monomialPushforward k f) (normalArc k)).toReal ^ 2 := by
  have hsc_lt1 : criticalFrostmanExp k < 1 := by
    rw [criticalFrostmanExp_def, div_lt_one (by linarith)]; linarith
  have hs1 : s < 1 := lt_trans hs_lt hsc_lt1
  obtain ⟨Fs, hFs, hcant⟩ := isAngularFrostman_cantor hk hs0 hs1
  set θ := (2 : ℝ) ^ (-1 / s)
  obtain ⟨hθ0, hθ_half, hθ1, hθm_s⟩ := cantorTheta_props hs0 hs1
  set C_del := 1 + (2 : ℝ) ^ ((k - 2) / 2)
  have hC_del_pos : 0 < C_del := by positivity
  set c_sub := C_del⁻¹ * ((θ / k) ^ s) ^ 2
  refine ⟨Fs, hFs, c_sub, by positivity, fun {R} hR ↦ ?_⟩
  have hRpos : 0 < R := by linarith
  set ρ₀ := frostmanRho0 k R
  have hρ₀_pos : 0 < ρ₀ := (frostmanRho_bounds hk hR).1
  have hρ₀_le1 : ρ₀ ≤ 1 := by
    dsimp [ρ₀]; rw [frostmanRho0_def]
    exact Real.rpow_le_one_of_one_le_of_nonpos hR
      (neg_nonpos.mpr (div_nonneg (by linarith) (by linarith)))
  have hy0 : 0 < ρ₀ / k := div_pos hρ₀_pos (by linarith)
  have hy1 : ρ₀ / k ≤ 1 := (div_le_one (by linarith)).mpr (hρ₀_le1.trans (by linarith))
  set m := scaleGen θ (ρ₀ / k)
  have hm_spec := scaleGen_spec hθ0 hθ1 hy0 hy1
  set f := curveRealizeNormalDensity k (cantorDensity θ m)
  set ν := monomialPushforward k f
  have hf_m : AEStronglyMeasurable f (monomialSigma k) :=
    (measurable_curveRealizeNormalDensity hk (measurable_cantorDensity θ m)).aestronglyMeasurable
  have hν_arc : ν (normalArc k) = 1 := monomialPushforward_cantor_normalArc hk hθ0 hθ1.le m
  have hmass : ∫⁻ t, ENNReal.ofReal (‖f t‖ ^ 2) ∂monomialSigma k = 1 := by
    rw [← monomialPushforward_normalArc_eq hk f]; exact hν_arc
  have hF_ν : IsAngularFrostman k s Fs ν := hcant m
  have hI_fin : intrinsicEnergy k R ν ≠ ⊤ :=
    ((layercake_intrinsicEnergy hk hRpos (by rw [hν_arc]; exact ENNReal.one_ne_top)).2
      (by rw [hν_arc]; exact zero_lt_one)).1
  have hdelta_0 : ∀ q ∈ ({0} : Finset ℕ), ∀ ω ∈ cantorArc k θ m q,
      ∀ ω' ∈ cantorArc k θ m q, intrinsicDelta k R ω ω' ≤ C_del * ρ₀ := by
    intro q hq ω hω ω' hω'
    rw [Finset.mem_singleton] at hq; subst hq
    have hd_dist : ‖ω - ω'‖ ≤ ρ₀ :=
      (cantorArc_dist_le hk hω hω').trans
        ((mul_le_mul_of_nonneg_left hm_spec.2 (by linarith)).trans_eq
          (mul_div_cancel₀ _ (by linarith : k ≠ 0)))
    have hcut_le : ∀ η ∈ cantorArc k θ m 0, normalCutoff k R η ≤ (2 : ℝ) ^ ((k - 2) / 2) * ρ₀ := by
      intro η hη
      rw [mem_cantorArc_iff] at hη
      have hη_pow : (normalArcParamExt k η) ^ (k - 1) ≤ ρ₀ := by
        have h1 := ( by rw [cantorIcc_def] at hη; exact hη.2.2 :
          (normalArcParamExt k η) ^ (k - 1) ≤ cantorLeft θ m 0 + θ ^ m )
        rw [cantorLeft_zero_idx, zero_add] at h1
        exact h1.trans (hm_spec.2.trans (div_le_self hρ₀_pos.le (by linarith)))
      have hρ₀_eq : ρ₀ = (R ^ (-(1 / k))) ^ (k - 1) := by
        dsimp [ρ₀]
        rw [frostmanRho0_def, ← Real.rpow_mul hRpos.le,
          show -(1 / k) * (k - 1) = -((k - 1) / k) by ring]
      have hparam_le : normalArcParamExt k η ≤ R ^ (-(1 / k)) := by
        rw [hρ₀_eq] at hη_pow
        have hsm := Real.strictMonoOn_rpow_Ici_of_exponent_pos (by linarith : 0 < k - 1)
        by_contra hgt; push Not at hgt
        exact not_lt_of_ge hη_pow
          (hsm (Real.rpow_nonneg hRpos.le _) (normalArcParamExt_mem_Icc k η).1 hgt)
      rw [normalCutoff_eq_tau_paramExt hk hη.1]
      refine (monomialTau_mono (by linarith) hRpos (normalArcParamExt_mem_Icc k η).1
        hparam_le).trans ?_
      rw [monomialTau_eq_rho0_mul hk hRpos (Real.rpow_nonneg hRpos.le _),
        ← Real.rpow_add hRpos, neg_add_cancel, Real.rpow_zero, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (by norm_num) (by norm_num) (by linarith)) hρ₀_pos.le
    rw [intrinsicDelta_def]
    have hmax := max_le (hcut_le ω hω) (hcut_le ω' hω')
    dsimp [C_del]; linarith
  have hblk := intrinsicEnergy_ge_of_cantorArc hk hRpos hθ0 hθ_half le_rfl
    (Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr (pow_pos (by norm_num) m)))
    (mul_pos hC_del_pos hρ₀_pos) hdelta_0
  have htr := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hI_fin).mpr hblk
  rw [Finset.card_singleton, Nat.cast_one, one_mul, ENNReal.toReal_ofReal (by positivity)] at htr
  refine ⟨f, hf_m, hmass, hF_ν, ?_⟩
  rw [hν_arc, ENNReal.toReal_one, one_pow, div_one, frostmanGrowth_def,
    ite_eq_left_iff.mpr fun h ↦ absurd hs_lt h]
  have hm_lo : (θ / k) ^ s * ρ₀ ^ s ≤ ((2 : ℝ) ^ m)⁻¹ := by
    rw [hθm_s m, ← Real.mul_rpow (by positivity) hρ₀_pos.le,
      show θ / k * ρ₀ = θ * (ρ₀ / k) by ring]
    exact Real.rpow_le_rpow (by positivity) hm_spec.1 hs0.le
  have hsq_lo : ((θ / k) ^ s) ^ 2 * (ρ₀ ^ s) ^ 2 ≤ (((2 : ℝ) ^ m)⁻¹) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hm_lo 2
    rwa [mul_pow] at this
  have hρ₀_2s1 : ρ₀⁻¹ * (ρ₀ ^ s) ^ 2 = R ^ ((k - 1) / k * (1 - 2 * s)) := by
    rw [← Real.rpow_natCast (ρ₀ ^ s) 2, ← Real.rpow_mul hρ₀_pos.le, ← Real.rpow_neg_one ρ₀,
      ← Real.rpow_add hρ₀_pos]
    dsimp [ρ₀]
    rw [frostmanRho0_def, ← Real.rpow_mul hRpos.le]
    congr 1; ring
  calc c_sub * R ^ ((k - 1) / k * (1 - 2 * s))
      = C_del⁻¹ * ρ₀⁻¹ * (((θ / k) ^ s) ^ 2 * (ρ₀ ^ s) ^ 2) := by
        rw [← hρ₀_2s1]; dsimp [c_sub]; ring
    _ ≤ C_del⁻¹ * ρ₀⁻¹ * (((2 : ℝ) ^ m)⁻¹) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_lo (by positivity)
    _ = (C_del * ρ₀)⁻¹ * (((2 : ℝ) ^ m)⁻¹) ^ 2 := by rw [mul_inv]
    _ ≤ (intrinsicEnergy k R ν).toReal := htr

/-- Supercritical sharpness ($s_c(k) < s < 1$): summing over all $2^m$ disjoint generation-$m$
Cantor blocks at $\theta^m \asymp R^{-1 / 2} / k$ yields
$\mathcal{I}_R(\nu_f) \gtrsim_{k, s} R^{(1 - s) / 2}$ for all $R \ge 1$. -/
private lemma frostman_sharpness_supercritical {k s : ℝ} (hk : 3 ≤ k)
    (hs_gt : criticalFrostmanExp k < s) (hs1 : s < 1) :
    ∃ Fs > 0, ∃ c > 0, ∀ {R : ℝ}, 1 ≤ R → ∃ f : ℝ → ℂ,
      AEStronglyMeasurable f (monomialSigma k) ∧
      (∫⁻ t, ENNReal.ofReal (‖f t‖ ^ 2) ∂monomialSigma k = 1) ∧
      IsAngularFrostman k s Fs (monomialPushforward k f) ∧
      c * frostmanGrowth k s R ≤
        (intrinsicEnergy k R (monomialPushforward k f)).toReal /
          ((monomialPushforward k f) (normalArc k)).toReal ^ 2 := by
  have hsc_pos : 0 < criticalFrostmanExp k := by
    rw [criticalFrostmanExp_def]; exact div_pos (by linarith) (by linarith)
  have hs0 : 0 < s := lt_trans hsc_pos hs_gt
  obtain ⟨Fs, hFs, hcant⟩ := isAngularFrostman_cantor hk hs0 hs1
  set θ := (2 : ℝ) ^ (-1 / s)
  obtain ⟨hθ0, hθ_half, hθ1, hθm_s⟩ := cantorTheta_props hs0 hs1
  set C_del := 1 + (2 : ℝ) ^ ((k - 2) / 2)
  have hC_del_pos : 0 < C_del := by positivity
  set c_sup := C_del⁻¹ * (θ / k) ^ s
  refine ⟨Fs, hFs, c_sup, by positivity, fun {R} hR ↦ ?_⟩
  have hRpos : 0 < R := by linarith
  set rh := R ^ (-(1 / 2 : ℝ))
  have hrh_pos : 0 < rh := Real.rpow_pos_of_pos hRpos _
  have hrh_le1 : rh ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hR (by norm_num)
  have hy0 : 0 < rh / k := div_pos hrh_pos (by linarith)
  have hy1 : rh / k ≤ 1 := (div_le_one (by linarith)).mpr (hrh_le1.trans (by linarith))
  set m := scaleGen θ (rh / k)
  have hm_spec := scaleGen_spec hθ0 hθ1 hy0 hy1
  set f := curveRealizeNormalDensity k (cantorDensity θ m)
  set ν := monomialPushforward k f
  have hf_m : AEStronglyMeasurable f (monomialSigma k) :=
    (measurable_curveRealizeNormalDensity hk (measurable_cantorDensity θ m)).aestronglyMeasurable
  have hν_arc : ν (normalArc k) = 1 := monomialPushforward_cantor_normalArc hk hθ0 hθ1.le m
  have hmass : ∫⁻ t, ENNReal.ofReal (‖f t‖ ^ 2) ∂monomialSigma k = 1 := by
    rw [← monomialPushforward_normalArc_eq hk f]; exact hν_arc
  have hI_fin : intrinsicEnergy k R ν ≠ ⊤ :=
    ((layercake_intrinsicEnergy hk hRpos (by rw [hν_arc]; exact ENNReal.one_ne_top)).2
      (by rw [hν_arc]; exact zero_lt_one)).1
  have hdelta_all : ∀ q ∈ Finset.range (2 ^ m), ∀ ω ∈ cantorArc k θ m q,
      ∀ ω' ∈ cantorArc k θ m q, intrinsicDelta k R ω ω' ≤ C_del * rh := by
    intro _ _ ω hω ω' hω'
    have hd_dist : ‖ω - ω'‖ ≤ rh :=
      (cantorArc_dist_le hk hω hω').trans
        ((mul_le_mul_of_nonneg_left hm_spec.2 (by linarith)).trans_eq
          (mul_div_cancel₀ _ (by linarith : k ≠ 0)))
    have hω_arc : ω ∈ normalArc k := (mem_cantorArc_iff.mp hω).1
    have hω'_arc : ω' ∈ normalArc k := (mem_cantorArc_iff.mp hω').1
    have hc1 := (normalCutoff_bounds hk hR hω_arc).2.1.trans (normalCutoff_bounds hk hR hω_arc).2.2
    have hc2 :=
      (normalCutoff_bounds hk hR hω'_arc).2.1.trans (normalCutoff_bounds hk hR hω'_arc).2.2
    rw [intrinsicDelta_def]
    have hmax := max_le hc1 hc2
    dsimp [C_del, rh] at hmax ⊢
    linarith
  have hblk := intrinsicEnergy_ge_of_cantorArc hk hRpos hθ0 hθ_half le_rfl
    (Finset.Subset.refl (Finset.range (2 ^ m))) (mul_pos hC_del_pos hrh_pos) hdelta_all
  have htr := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hI_fin).mpr hblk
  rw [Finset.card_range, Nat.cast_pow, Nat.cast_ofNat,
    ENNReal.toReal_ofReal (by positivity)] at htr
  refine ⟨f, hf_m, hmass, hcant m, ?_⟩
  have hfg : frostmanGrowth k s R = R ^ ((1 - s) / 2) := by
    simp only [frostmanGrowth_def, not_lt_of_ge hs_gt.le, hs_gt.ne', hs1, ↓reduceIte]
  rw [hν_arc, ENNReal.toReal_one, one_pow, div_one, hfg]
  have hm_lo : (θ / k) ^ s * rh ^ s ≤ ((2 : ℝ) ^ m)⁻¹ := by
    rw [hθm_s m, ← Real.mul_rpow (by positivity) hrh_pos.le,
      show θ / k * rh = θ * (rh / k) by ring]
    exact Real.rpow_le_rpow (by positivity) hm_spec.1 hs0.le
  have hrh_prod : rh⁻¹ * rh ^ s = R ^ ((1 - s) / 2) := by
    rw [← Real.rpow_neg_one rh, ← Real.rpow_add hrh_pos]
    dsimp [rh]; rw [← Real.rpow_mul hRpos.le]; congr 1; ring
  have h2m_simp : (2 : ℝ) ^ m * (C_del * rh)⁻¹ * (((2 : ℝ) ^ m)⁻¹) ^ 2 =
      C_del⁻¹ * rh⁻¹ * ((2 : ℝ) ^ m)⁻¹ := by
    have h2ne : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m two_pos.ne'
    rw [mul_inv, sq]; field_simp
  calc c_sup * R ^ ((1 - s) / 2)
      = C_del⁻¹ * rh⁻¹ * ((θ / k) ^ s * rh ^ s) := by
        rw [← hrh_prod]; dsimp [c_sup]; ring
    _ ≤ C_del⁻¹ * rh⁻¹ * ((2 : ℝ) ^ m)⁻¹ :=
        mul_le_mul_of_nonneg_left hm_lo (by positivity)
    _ = (2 : ℝ) ^ m * (C_del * rh)⁻¹ * (((2 : ℝ) ^ m)⁻¹) ^ 2 := h2m_simp.symm
    _ ≤ (intrinsicEnergy k R ν).toReal := htr

/-- Endpoint sharpness ($s = 1$): uniform density in $u = t^{k - 1}$ achieves
$\mathcal{I}_R(\nu_f) \gtrsim_k 1 + \log R$ for all $R \ge 1$. -/
private lemma frostman_sharpness_one {k : ℝ} (hk : 3 ≤ k) :
    ∃ Fs > 0, ∃ c > 0, ∀ {R : ℝ}, 1 ≤ R → ∃ f : ℝ → ℂ,
      AEStronglyMeasurable f (monomialSigma k) ∧
      (∫⁻ t, ENNReal.ofReal (‖f t‖ ^ 2) ∂monomialSigma k = 1) ∧
      IsAngularFrostman k 1 Fs (monomialPushforward k f) ∧
      c * frostmanGrowth k 1 R ≤
        (intrinsicEnergy k R (monomialPushforward k f)).toReal /
          ((monomialPushforward k f) (normalArc k)).toReal ^ 2 := by
  obtain ⟨c₁, _, hc₁, _, hprof⟩ := intrinsicEnergy_dyadic_profile hk
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hk_pos : 0 < k := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set Fs := Real.pi * (1 + k ^ 2) / k
  set f := curveRealizeNormalDensity k (cantorDensity (1 / 2) 0)
  set ν := monomialPushforward k f
  have hf_m : AEStronglyMeasurable f (monomialSigma k) :=
    (measurable_curveRealizeNormalDensity hk
      (measurable_cantorDensity (1 / 2) 0)).aestronglyMeasurable
  have hν_arc : ν (normalArc k) = 1 :=
    monomialPushforward_cantor_normalArc hk (by norm_num) (by norm_num) 0
  have hmass : ∫⁻ t, ENNReal.ofReal (‖f t‖ ^ 2) ∂monomialSigma k = 1 := by
    rw [← monomialPushforward_normalArc_eq hk f]; exact hν_arc
  have hF_ν : IsAngularFrostman k 1 Fs ν := isAngularFrostman_cantor_zero hk
  -- Threshold `R₁ = 2 ^ (4 * k)` above which `ρ₁ ≤ R ^ (-1 / 4)` and `(1 / 4) * logb 2 R ≥ 1`
  set R₁ := (2 : ℝ) ^ (4 * k)
  have hR₁_ge1 : 1 ≤ R₁ := Real.one_le_rpow (by norm_num) (by linarith)
  set c_lo := min (c₁ / (1 + Real.log R₁)) (c₁ / (128 * k * (1 + Real.log 2)))
  have hc_lo_pos : 0 < c_lo := by
    refine lt_min (div_pos hc₁ ?_) (div_pos hc₁ ?_)
    · linarith [Real.log_nonneg hR₁_ge1]
    · positivity
  refine ⟨Fs, by positivity, c_lo, hc_lo_pos, fun {R} hR ↦ ⟨f, hf_m, hmass, hF_ν, ?_⟩⟩
  have hsc_lt1 : criticalFrostmanExp k < 1 := by
    rw [criticalFrostmanExp_def, div_lt_one (by linarith)]; linarith
  have hfg : frostmanGrowth k 1 R = 1 + Real.log R := by
    simp only [frostmanGrowth_def, not_lt_of_ge hsc_lt1.le, hsc_lt1.ne', lt_irrefl, ↓reduceIte]
  rw [hfg, hν_arc, ENNReal.toReal_one, one_pow, div_one]
  have hpr := (hprof hR (by rw [hν_arc]; exact zero_lt_one)
    (by rw [hν_arc]; exact ENNReal.one_ne_top)).1
  rw [hν_arc, ENNReal.toReal_one, one_pow, div_one] at hpr
  rcases le_or_gt R R₁ with hR_small | hR_big
  · have hRpos : 0 < R := by linarith
    have hlog_le : 1 + Real.log R ≤ 1 + Real.log R₁ := by
      linarith [Real.log_le_log hRpos hR_small]
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (dyadicScaleMax k R + 1),
        normPairMass k R ((2 : ℝ) ^ (-(j : ℝ))) ν :=
      Finset.sum_nonneg fun _ _ ↦ normPairMass_nonneg (Real.rpow_pos_of_pos two_pos _) ν
    calc c_lo * (1 + Real.log R)
        ≤ (c₁ / (1 + Real.log R₁)) * (1 + Real.log R₁) :=
          mul_le_mul (min_le_left _ _) hlog_le (by linarith [Real.log_nonneg hR])
            (div_nonneg hc₁.le (by linarith [Real.log_nonneg hR₁_ge1]))
      _ = c₁ := div_mul_cancel₀ _ (by linarith [Real.log_nonneg hR₁_ge1])
      _ ≤ c₁ * (1 + ∑ j ∈ Finset.range (dyadicScaleMax k R + 1),
            normPairMass k R ((2 : ℝ) ^ (-(j : ℝ))) ν) := by linarith [mul_nonneg hc₁.le hsum_nn]
      _ ≤ (intrinsicEnergy k R ν).toReal := hpr
  · -- Large `R > R₁`: every `j ≤ J₁ := ⌊(1 / 4) * logb 2 R⌋₊` has `ρ₁ ≤ 2 ^ (-j) ≤ 1`
    have hRpos : 0 < R := by linarith
    have hρ₁_le_qtr : frostmanRho1 k R ≤ R ^ (-(1 / 4 : ℝ)) := by
      have h1 := (frostmanRho_bounds hk hR).2.2.2.1
      have h2_le_R : (2 : ℝ) ^ ((k - 2) / 2) ≤ R ^ (1 / 4 : ℝ) := by
        calc (2 : ℝ) ^ ((k - 2) / 2) ≤ (2 : ℝ) ^ k :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = R₁ ^ (1 / 4 : ℝ) := by
              dsimp [R₁]; rw [← Real.rpow_mul two_pos.le]; congr 1; ring
          _ ≤ R ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hR_big.le (by norm_num)
      calc frostmanRho1 k R ≤ (2 : ℝ) ^ ((k - 2) / 2) * R ^ (-(1 / 2 : ℝ)) := h1
        _ ≤ R ^ (1 / 4 : ℝ) * R ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right h2_le_R (Real.rpow_nonneg hRpos.le _)
        _ = R ^ (-(1 / 4 : ℝ)) := by rw [← Real.rpow_add hRpos]; norm_num
    set J₁ := ⌊(1 / 4 : ℝ) * Real.logb 2 R⌋₊
    have hJ₁_sub : Finset.range (J₁ + 1) ⊆ Finset.range (dyadicScaleMax k R + 1) := by
      rw [dyadicScaleMax_def]
      refine Finset.range_mono (Nat.succ_le_succ ((Nat.floor_mono ?_).trans (Nat.le_succ _)))
      refine mul_le_mul_of_nonneg_right ?_ (Real.logb_nonneg (by norm_num) hR)
      rw [div_le_div_iff₀ (by norm_num) hk_pos]; linarith
    -- Lower bound `(16 * k)⁻¹ ≤ normPairMass k R (2 ^ (-j)) ν` for all `j ∈ Finset.range (J₁ + 1)`
    have hqj_lo : ∀ j ∈ Finset.range (J₁ + 1),
        (16 * k)⁻¹ ≤ normPairMass k R ((2 : ℝ) ^ (-(j : ℝ))) ν := by
      intro j hj
      have hj_le : (j : ℝ) ≤ (1 / 4 : ℝ) * Real.logb 2 R :=
        (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).trans
          (Nat.floor_le (mul_nonneg (by norm_num) (Real.logb_nonneg (by norm_num) hR)))
      set r := (2 : ℝ) ^ (-(j : ℝ))
      have hr_pos : 0 < r := Real.rpow_pos_of_pos two_pos _
      have hr_le1 : r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
        (neg_nonpos.mpr (Nat.cast_nonneg _))
      have hr_ge_ρ₁ : frostmanRho1 k R ≤ r := by
        have h2qtr : R ^ (-(1 / 4 : ℝ)) = (2 : ℝ) ^ (-((1 / 4 : ℝ) * Real.logb 2 R)) := by
          rw [show -((1 / 4 : ℝ) * Real.logb 2 R) = Real.logb 2 R * (-(1 / 4 : ℝ)) by ring,
            Real.rpow_mul two_pos.le, Real.rpow_logb two_pos (by norm_num) hRpos]
        exact hρ₁_le_qtr.trans (h2qtr.trans_le
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)))
      have hsub_all : sublevelArc k R r = normalArc k :=
        sublevelArc_eq_normalArc_of_ge hk hR hr_ge_ρ₁
      set δ := r / (4 * k)
      have hδ_pos : 0 < δ := div_pos hr_pos (by positivity)
      set M_cnt := ⌊1 / (2 * δ)⌋₊
      have h2δ_inv_ge2 : 2 ≤ 1 / (2 * δ) := by
        dsimp [δ]
        rw [show 2 * (r / (4 * k)) = r / (2 * k) by ring, one_div_div]
        exact (le_div_iff₀ hr_pos).mpr (by linarith)
      have hM_ge_kr : k / r ≤ (M_cnt : ℝ) := by
        have hfl := Nat.lt_floor_add_one (1 / (2 * δ))
        have hhalf : (1 / 2 : ℝ) * (1 / (2 * δ)) ≤ 1 / (2 * δ) - 1 := by linarith
        have heq_kr : (1 / 2 : ℝ) * (1 / (2 * δ)) = k / r := by
          dsimp [δ]; field_simp; norm_num
        linarith
      let slice : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun q ↦
        {ω ∈ normalArc k | (normalArcParamExt k ω) ^ (k - 1) ∈
          Set.Icc ((2 * q : ℝ) * δ) ((2 * q + 1 : ℝ) * δ)}
      have hm_slice : ∀ q, MeasurableSet (slice q) := fun q ↦
        ((isClosed_normalArc hk).inter (isClosed_Icc.preimage
          ((continuous_normalArcParamExt hk).rpow_const fun _ ↦
            Or.inr (by linarith)))).measurableSet
      have hdisj_sl : (↑(Finset.range M_cnt) : Set ℕ).PairwiseDisjoint slice := by
        intro q₁ _ q₂ _ hne
        rw [Function.onFun, Set.disjoint_left]
        intro ω h1 h2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hstep : (2 * q₁ + 1 : ℝ) < (2 * q₂ : ℝ) := by
            have : 2 * q₁ + 1 < 2 * q₂ := by omega
            exact_mod_cast this
          have := mul_lt_mul_of_pos_right hstep hδ_pos
          linarith [h1.2.2, h2.2.1]
        · have hstep : (2 * q₂ + 1 : ℝ) < (2 * q₁ : ℝ) := by
            have : 2 * q₂ + 1 < 2 * q₁ := by omega
            exact_mod_cast this
          have := mul_lt_mul_of_pos_right hstep hδ_pos
          linarith [h2.2.2, h1.2.1]
      have hsl_meas_eq : ∀ q ∈ Finset.range M_cnt, ENNReal.ofReal δ ≤ ν (slice q) := by
        intro q hq
        have hq_lt : q < M_cnt := Finset.mem_range.mp hq
        have hb_le1 : (2 * q + 1 : ℝ) * δ ≤ 1 := by
          have h1 : (2 * q + 1 : ℝ) ≤ 2 * (M_cnt : ℝ) := by
            have : 2 * q + 1 ≤ 2 * M_cnt := by omega
            exact_mod_cast this
          have h2 : (M_cnt : ℝ) ≤ 1 / (2 * δ) := Nat.floor_le (by positivity)
          have h3 : 2 * (M_cnt : ℝ) * δ ≤ 1 := by
            have := mul_le_mul_of_nonneg_right h2 (mul_nonneg two_pos.le hδ_pos.le)
            calc 2 * (M_cnt : ℝ) * δ = (M_cnt : ℝ) * (2 * δ) := by ring
              _ ≤ (1 / (2 * δ)) * (2 * δ) := this
              _ = 1 := one_div_mul_cancel (by positivity)
          exact (mul_le_mul_of_nonneg_right h1 hδ_pos.le).trans h3
        rw [show ν = monomialPushforward k f from rfl,
          monomialPushforward_cantor_apply hk (by norm_num) 0 (hm_slice q)]
        simp only [pow_zero, Finset.range_one, Finset.sum_singleton, inv_one, ENNReal.ofReal_one,
          one_mul]
        have hae : ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) 1),
            Set.indicator
              {t : ℝ | t ^ (k - 1) ∈ Set.Icc ((2 * q : ℝ) * δ) ((2 * q + 1 : ℝ) * δ)}
              (fun t ↦ ENNReal.ofReal ((k - 1) * t ^ (k - 2))) t ≤
            Set.indicator
              {t : ℝ | monomialNormal k t ∈ slice q ∧ t ^ (k - 1) ∈ cantorIcc (1 / 2) 0 0}
              (fun t ↦ ENNReal.ofReal ((k - 1) * t ^ (k - 2))) t := by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          by_cases hc : t ^ (k - 1) ∈ Set.Icc ((2 * q : ℝ) * δ) ((2 * q + 1 : ℝ) * δ)
          · have hsl : monomialNormal k t ∈ slice q := by
              refine ⟨by rw [normalArc_def]; exact ⟨t, ⟨ht.1.le, ht.2⟩, rfl⟩, ?_⟩
              rwa [normalArcParamExt_monomialNormal hk ⟨ht.1.le, ht.2⟩]
            have hc0 : t ^ (k - 1) ∈ cantorIcc (1 / 2) 0 0 := by
              rw [cantorIcc_def, cantorLeft_zero, pow_zero, zero_add]
              exact ⟨Real.rpow_nonneg ht.1.le _, Real.rpow_le_one ht.1.le ht.2 (by linarith)⟩
            have hm1 : t ∈ {t : ℝ |
                t ^ (k - 1) ∈ Set.Icc ((2 * q : ℝ) * δ) ((2 * q + 1 : ℝ) * δ)} := hc
            have hm2 : t ∈ {t : ℝ |
                monomialNormal k t ∈ slice q ∧ t ^ (k - 1) ∈ cantorIcc (1 / 2) 0 0} := ⟨hsl, hc0⟩
            rw [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2]
          · have hm1 : t ∉ {t : ℝ |
                t ^ (k - 1) ∈ Set.Icc ((2 * q : ℝ) * δ) ((2 * q + 1 : ℝ) * δ)} := hc
            rw [Set.indicator_of_notMem hm1]; exact bot_le
        calc ENNReal.ofReal δ
            = ENNReal.ofReal (((2 * q + 1 : ℝ) * δ) - ((2 * q : ℝ) * δ)) := by congr 1; ring
          _ = ∫⁻ t in Set.Ioc (0 : ℝ) 1,
                Set.indicator
                  {t : ℝ | t ^ (k - 1) ∈ Set.Icc ((2 * q : ℝ) * δ) ((2 * q + 1 : ℝ) * δ)}
                  (fun t ↦ ENNReal.ofReal ((k - 1) * t ^ (k - 2))) t :=
              (lintegral_u_Icc_jacobian hk (by positivity)
                (by linarith [hδ_pos]) hb_le1).symm
          _ ≤ _ := lintegral_mono_ae hae
      have hp_lo : ENNReal.ofReal ((M_cnt : ℝ) * δ ^ 2) ≤ pairMass k R r ν := by
        rw [pairMass_eq_setLIntegral hk hRpos (by rw [hν_arc]; exact ENNReal.one_ne_top),
          hsub_all]
        have hq_int : ∀ q ∈ Finset.range M_cnt,
            ENNReal.ofReal (δ ^ 2) ≤
              ∫⁻ ω in slice q, ν (Metric.closedBall ω r ∩ normalArc k) ∂ν := by
          intro q hq
          have hm_q := hsl_meas_eq q hq
          have hpw : ∀ ω ∈ slice q,
              ν (slice q) ≤ ν (Metric.closedBall ω r ∩ normalArc k) := fun ω hω ↦
            measure_mono fun ω' hω' ↦ by
              refine ⟨Metric.mem_closedBall.mpr ?_, hω'.1⟩
              rw [dist_comm, dist_eq_norm]
              have hω1 := hω.1; rw [normalArc_def] at hω1; rcases hω1 with ⟨u, hu, rfl⟩
              have hω'1 := hω'.1; rw [normalArc_def] at hω'1; rcases hω'1 with ⟨v, hv, rfl⟩
              have hu_s := hω.2; rw [normalArcParamExt_monomialNormal hk hu] at hu_s
              have hv_s := hω'.2; rw [normalArcParamExt_monomialNormal hk hv] at hv_s
              have habs : |u ^ (k - 1) - v ^ (k - 1)| ≤ δ := by
                rw [abs_le]
                constructor <;>
                  linarith [hu_s.1, hu_s.2, hv_s.1, hv_s.2,
                    show (2 * q + 1 : ℝ) * δ - (2 * q : ℝ) * δ = δ by ring]
              calc ‖monomialNormal k u - monomialNormal k v‖
                  ≤ k * |u ^ (k - 1) - v ^ (k - 1)| := (normal_param_monomial hk hu hv).2
                _ ≤ k * δ := mul_le_mul_of_nonneg_left habs hk_pos.le
                _ = r / 4 := by dsimp [δ]; field_simp
                _ ≤ r := by linarith
          calc ENNReal.ofReal (δ ^ 2) = ENNReal.ofReal δ * ENNReal.ofReal δ := by
                rw [sq, ENNReal.ofReal_mul hδ_pos.le]
            _ ≤ ν (slice q) * ν (slice q) := mul_le_mul hm_q hm_q bot_le bot_le
            _ = ∫⁻ _ω in slice q, ν (slice q) ∂ν := (setLIntegral_const _ _).symm
            _ ≤ _ := setLIntegral_mono' (hm_slice q) hpw
        calc ENNReal.ofReal ((M_cnt : ℝ) * δ ^ 2)
            = ∑ _q ∈ Finset.range M_cnt, ENNReal.ofReal (δ ^ 2) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
                ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          _ ≤ ∑ q ∈ Finset.range M_cnt,
                ∫⁻ ω in slice q, ν (Metric.closedBall ω r ∩ normalArc k) ∂ν :=
              Finset.sum_le_sum hq_int
          _ = ∫⁻ ω in ⋃ q ∈ Finset.range M_cnt, slice q,
                ν (Metric.closedBall ω r ∩ normalArc k) ∂ν :=
              (lintegral_biUnion_finset hdisj_sl (fun q _ ↦ hm_slice q) _).symm
          _ ≤ ∫⁻ ω in normalArc k, ν (Metric.closedBall ω r ∩ normalArc k) ∂ν :=
              lintegral_mono_set fun ω hω ↦ by
                rw [mem_iUnion₂] at hω; rcases hω with ⟨_, _, h⟩; exact h.1
      have hp_fin : pairMass k R r ν ≠ ⊤ :=
        (lt_of_le_of_lt (pairMass_le_sq hk hRpos (by rw [hν_arc]; exact ENNReal.one_ne_top))
          (by rw [hν_arc, one_pow]; exact ENNReal.one_lt_top)).ne
      have htr := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hp_fin).mpr hp_lo
      rw [ENNReal.toReal_ofReal (by positivity)] at htr
      rw [normPairMass_def, hν_arc, ENNReal.toReal_one, one_pow, one_mul, le_div_iff₀ hr_pos]
      calc (16 * k)⁻¹ * r = (k / r) * δ ^ 2 := by dsimp [δ]; field_simp; norm_num
        _ ≤ (M_cnt : ℝ) * δ ^ 2 := mul_le_mul_of_nonneg_right hM_ge_kr (sq_nonneg _)
        _ ≤ (pairMass k R r ν).toReal := htr
    have hsum_lo : ((J₁ : ℝ) + 1) * (16 * k)⁻¹ ≤
        ∑ j ∈ Finset.range (dyadicScaleMax k R + 1),
          normPairMass k R ((2 : ℝ) ^ (-(j : ℝ))) ν := by
      calc ((J₁ : ℝ) + 1) * (16 * k)⁻¹
          = ∑ _j ∈ Finset.range (J₁ + 1), (16 * k)⁻¹ := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        _ ≤ ∑ j ∈ Finset.range (J₁ + 1), normPairMass k R ((2 : ℝ) ^ (-(j : ℝ))) ν :=
            Finset.sum_le_sum hqj_lo
        _ ≤ ∑ j ∈ Finset.range (dyadicScaleMax k R + 1),
              normPairMass k R ((2 : ℝ) ^ (-(j : ℝ))) ν :=
            Finset.sum_le_sum_of_subset_of_nonneg hJ₁_sub fun _ _ _ ↦
              normPairMass_nonneg (Real.rpow_pos_of_pos two_pos _) ν
    have hJ₁_ge : (1 / 4 : ℝ) * (Real.log R / Real.log 2) ≤ (J₁ : ℝ) + 1 := by
      have hfl : (1 / 4 : ℝ) * Real.logb 2 R < (J₁ : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [Real.logb] at hfl
      linarith
    have h1log_le : 1 + Real.log R ≤ 8 * (1 + Real.log 2) * ((J₁ : ℝ) + 1) := by
      have hlogR_ge : Real.log R₁ ≤ Real.log R := Real.log_le_log (by positivity) hR_big.le
      have hlogR₁ : Real.log R₁ = 4 * k * Real.log 2 := by
        dsimp [R₁]; rw [Real.log_rpow two_pos]
      have h4k : Real.log 2 ≤ 4 * k * Real.log 2 :=
        le_mul_of_one_le_left hlog2_pos.le (by linarith)
      have h1_le_logR : 1 ≤ Real.log R / Real.log 2 := by
        rw [one_le_div hlog2_pos]; linarith
      have hquarter : (1 / 4 : ℝ) ≤ (J₁ : ℝ) + 1 := by linarith
      calc 1 + Real.log R ≤ (Real.log R / Real.log 2) + Real.log R := by linarith
        _ = (1 + Real.log 2) * (Real.log R / Real.log 2) := by
            rw [add_mul, one_mul, mul_div_cancel₀ _ hlog2_pos.ne']
        _ ≤ (1 + Real.log 2) * (4 * ((J₁ : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ 8 * (1 + Real.log 2) * ((J₁ : ℝ) + 1) := by
            have hnn : 0 ≤ (1 + Real.log 2) * ((J₁ : ℝ) + 1) := by positivity
            have h1 : (1 + Real.log 2) * (4 * ((J₁ : ℝ) + 1)) =
                4 * ((1 + Real.log 2) * ((J₁ : ℝ) + 1)) := by ring
            have h2 : 8 * (1 + Real.log 2) * ((J₁ : ℝ) + 1) =
                8 * ((1 + Real.log 2) * ((J₁ : ℝ) + 1)) := by ring
            linarith
    calc c_lo * (1 + Real.log R)
        ≤ (c₁ / (128 * k * (1 + Real.log 2))) *
            (8 * (1 + Real.log 2) * ((J₁ : ℝ) + 1)) :=
          mul_le_mul (min_le_right _ _) h1log_le (by linarith [Real.log_nonneg hR])
            (by positivity)
      _ = c₁ * (((J₁ : ℝ) + 1) * (16 * k)⁻¹) := by field_simp; norm_num
      _ ≤ c₁ * (1 + ∑ j ∈ Finset.range (dyadicScaleMax k R + 1),
            normPairMass k R ((2 : ℝ) ^ (-(j : ℝ))) ν) :=
          mul_le_mul_of_nonneg_left (by linarith) hc₁.le
      _ ≤ (intrinsicEnergy k R ν).toReal := hpr

/-- Single-scale lower bound in the flat transitional window $[C_0 \rho_0, R^{-1 / 2}]$ at the
critical Frostman exponent $s = s_c(k)$. -/
private lemma frostman_critical_flat_scale_lower {k R r : ℝ} (hk : 3 ≤ k) (hR : 1 ≤ R)
    (hr_ge_C₀ : max ((2 : ℝ) ^ ((k - 2) / 2)) ((k * (2 : ℝ) ^ (k - 1)) ^ ((k - 2) / k)) *
      frostmanRho0 k R ≤ r)
    (hr_le_rh : r ≤ R ^ (-(1 / 2 : ℝ))) :
    let s := criticalFrostmanExp k
    let θ := (2 : ℝ) ^ (-1 / s)
    let N := scaleGen θ (frostmanRho0 k R / k)
    let ν := monomialPushforward k (curveRealizeNormalDensity k (cantorDensity θ N))
    (θ * (1 / 2) ^ (k - 1)) ^ s * (θ / k) ^ s * R ^ ((k - 1) / (3 * k - 4)) ≤
      normPairMass k R r ν := by
  dsimp only
  have hRpos : 0 < R := by linarith
  have hk_pos : 0 < k := by linarith
  have hk2_pos : 0 < k - 2 := by linarith
  have h3k_pos : 0 < 3 * k - 4 := by linarith
  set s := criticalFrostmanExp k
  have hs0 : 0 < s := by
    rw [show s = criticalFrostmanExp k from rfl, criticalFrostmanExp_def]
    exact div_pos hk2_pos h3k_pos
  have hs1 : s < 1 := by
    rw [show s = criticalFrostmanExp k from rfl, criticalFrostmanExp_def, div_lt_one h3k_pos]
    linarith
  set θ := (2 : ℝ) ^ (-1 / s)
  obtain ⟨hθ0, hθ_half, hθ1, hθm_s⟩ := cantorTheta_props hs0 hs1
  set a_k := 2 * (k - 1) / (k - 2)
  have hs_ak : s * a_k + s = 1 := by
    dsimp [s, a_k]; rw [criticalFrostmanExp_def]
    have h3k_ne : 3 * k - 4 ≠ 0 := h3k_pos.ne'
    rw [div_mul_div_comm, div_add_div _ _ (mul_ne_zero h3k_ne hk2_pos.ne') h3k_ne]
    exact (div_eq_one_iff_eq (mul_ne_zero (mul_ne_zero h3k_ne hk2_pos.ne') h3k_ne)).mpr (by ring)
  set ρ₀ := frostmanRho0 k R
  have hρ₀_pos : 0 < ρ₀ := (frostmanRho_bounds hk hR).1
  have hC₀_ge1 : 1 ≤ max ((2 : ℝ) ^ ((k - 2) / 2)) ((k * (2 : ℝ) ^ (k - 1)) ^ ((k - 2) / k)) :=
    le_trans (Real.one_le_rpow (by norm_num) (by positivity)) (le_max_left _ _)
  have hr₀ : ρ₀ ≤ r := (le_mul_of_one_le_left hρ₀_pos.le hC₀_ge1).trans hr_ge_C₀
  have hr_pos : 0 < r := lt_of_lt_of_le hρ₀_pos hr₀
  have hr₁ : r ≤ frostmanRho1 k R := hr_le_rh.trans (frostmanRho_bounds hk hR).2.2.1
  obtain ⟨htR, _, himg_sub⟩ := sublevelArc_eq_image hk hR hr₀ hr₁
  set U := (sublevelParam k R r) ^ (k - 1)
  have hU_le1 : U ≤ 1 := Real.rpow_le_one htR.1 htR.2 (by linarith)
  have hU_eq : U = ρ₀ * ((r / ρ₀) ^ (2 / (k - 2)) - 1) ^ (k - 1) := by
    dsimp [U]
    rw [sublevelParam_def, show frostmanRho0 k R = ρ₀ from rfl,
      Real.mul_rpow (Real.rpow_nonneg hRpos.le _)
        (sub_nonneg.mpr (Real.one_le_rpow ((one_le_div hρ₀_pos).mpr hr₀) (by positivity)))]
    congr 1
    dsimp [ρ₀]
    rw [frostmanRho0_def, ← Real.rpow_mul hRpos.le,
      show -(1 / k) * (k - 1) = -((k - 1) / k) by ring]
  have hq_ge2 : 2 ≤ (r / ρ₀) ^ (2 / (k - 2)) := by
    have hrat_ge : (2 : ℝ) ^ ((k - 2) / 2) ≤ r / ρ₀ :=
      (le_div_iff₀ hρ₀_pos).mpr ((mul_le_mul_of_nonneg_right (le_max_left _ _) hρ₀_pos.le).trans
        hr_ge_C₀)
    calc (2 : ℝ) = ((2 : ℝ) ^ ((k - 2) / 2)) ^ (2 / (k - 2)) := by
          rw [← Real.rpow_mul two_pos.le,
            show (k - 2) / 2 * (2 / (k - 2)) = 1 by
              rw [← mul_div_assoc, div_mul_cancel₀ _ two_pos.ne', div_self hk2_pos.ne'],
            Real.rpow_one]
      _ ≤ (r / ρ₀) ^ (2 / (k - 2)) := Real.rpow_le_rpow (by positivity) hrat_ge (by positivity)
  have hU_lo_ak : (1 / 2 : ℝ) ^ (k - 1) * ρ₀ * (r / ρ₀) ^ a_k ≤ U := by
    have hhalf_q : (1 / 2 : ℝ) * (r / ρ₀) ^ (2 / (k - 2)) ≤
        (r / ρ₀) ^ (2 / (k - 2)) - 1 := by linarith
    have hpow_lo := Real.rpow_le_rpow (by positivity) hhalf_q (by linarith : 0 ≤ k - 1)
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
      show 2 / (k - 2) * (k - 1) = a_k by dsimp [a_k]; ring] at hpow_lo
    rw [hU_eq]
    calc (1 / 2 : ℝ) ^ (k - 1) * ρ₀ * (r / ρ₀) ^ a_k
        = ρ₀ * ((1 / 2 : ℝ) ^ (k - 1) * (r / ρ₀) ^ a_k) := by ring
      _ ≤ ρ₀ * ((r / ρ₀) ^ (2 / (k - 2)) - 1) ^ (k - 1) :=
          mul_le_mul_of_nonneg_left hpow_lo hρ₀_pos.le
  have hrk_le_U : r / k ≤ U := by
    have hrat_C₀ : (k * (2 : ℝ) ^ (k - 1)) ^ ((k - 2) / k) ≤ r / ρ₀ :=
      (le_div_iff₀ hρ₀_pos).mpr
        ((mul_le_mul_of_nonneg_right (le_max_right _ _) hρ₀_pos.le).trans hr_ge_C₀)
    have hpow_k : k * (2 : ℝ) ^ (k - 1) ≤ (r / ρ₀) ^ (k / (k - 2)) := by
      have hexp_mul : (k - 2) / k * (k / (k - 2)) = 1 := by
        have hk_ne : k ≠ 0 := hk_pos.ne'
        have hk2_ne : k - 2 ≠ 0 := hk2_pos.ne'
        field_simp
      calc k * (2 : ℝ) ^ (k - 1)
          = ((k * (2 : ℝ) ^ (k - 1)) ^ ((k - 2) / k)) ^ (k / (k - 2)) := by
            rw [← Real.rpow_mul (by positivity), hexp_mul, Real.rpow_one]
        _ ≤ (r / ρ₀) ^ (k / (k - 2)) :=
            Real.rpow_le_rpow (by positivity) hrat_C₀ (by positivity)
    have hak_split : ρ₀ * (r / ρ₀) ^ a_k = r * (r / ρ₀) ^ (k / (k - 2)) := by
      have hrat_pos : 0 < r / ρ₀ := div_pos hr_pos hρ₀_pos
      have hexp : a_k = 1 + k / (k - 2) := by
        dsimp [a_k]; rw [one_add_div hk2_pos.ne']; congr 1; ring
      rw [hexp, Real.rpow_add hrat_pos, Real.rpow_one, ← mul_assoc,
        mul_div_cancel₀ _ hρ₀_pos.ne']
    have hkr_le : k * r ≤ (1 / 2 : ℝ) ^ (k - 1) * ρ₀ * (r / ρ₀) ^ a_k := by
      have h12 : (1 / 2 : ℝ) ^ (k - 1) * (2 : ℝ) ^ (k - 1) = 1 := by
        rw [← Real.mul_rpow (by positivity) two_pos.le, one_div_mul_cancel two_pos.ne',
          Real.one_rpow]
      calc k * r = (1 / 2 : ℝ) ^ (k - 1) * r * (k * (2 : ℝ) ^ (k - 1)) := by
            calc k * r = r * k * ((1 / 2 : ℝ) ^ (k - 1) * (2 : ℝ) ^ (k - 1)) := by
                  rw [h12, mul_one]; ring
              _ = (1 / 2 : ℝ) ^ (k - 1) * r * (k * (2 : ℝ) ^ (k - 1)) := by ring
        _ ≤ (1 / 2 : ℝ) ^ (k - 1) * r * (r / ρ₀) ^ (k / (k - 2)) :=
            mul_le_mul_of_nonneg_left hpow_k (by positivity)
        _ = (1 / 2 : ℝ) ^ (k - 1) * (ρ₀ * (r / ρ₀) ^ a_k) := by rw [hak_split]; ring
        _ = (1 / 2 : ℝ) ^ (k - 1) * ρ₀ * (r / ρ₀) ^ a_k := by ring
    have hrk_le_kr : r / k ≤ k * r := by
      have h1 : r / k ≤ r := div_le_self hr_pos.le (by linarith)
      exact h1.trans (le_mul_of_one_le_left hr_pos.le (by linarith))
    exact hrk_le_kr.trans (hkr_le.trans hU_lo_ak)
  have hU_pos : 0 < U := lt_of_lt_of_le (div_pos hr_pos hk_pos) hrk_le_U
  set m_big := scaleGen θ U
  set m_sm := scaleGen θ (r / k)
  set N := scaleGen θ (ρ₀ / k)
  set ν := monomialPushforward k (curveRealizeNormalDensity k (cantorDensity θ N))
  have hν_arc : ν (normalArc k) = 1 := monomialPushforward_cantor_normalArc hk hθ0 hθ1.le N
  have hm_big_le_sm : m_big ≤ m_sm :=
    scaleGen_antitone hθ0 hθ1 (div_pos hr_pos hk_pos) hrk_le_U hU_le1
  have hm_sm_le_N : m_sm ≤ N :=
    scaleGen_antitone hθ0 hθ1 (div_pos hρ₀_pos hk_pos)
      (div_le_div_of_nonneg_right hr₀ hk_pos.le) (hrk_le_U.trans hU_le1)
  have hspec_big := scaleGen_spec hθ0 hθ1 hU_pos hU_le1
  have hspec_sm := scaleGen_spec hθ0 hθ1 (div_pos hr_pos hk_pos) (hrk_le_U.trans hU_le1)
  let S_q := Finset.range (2 ^ (m_sm - m_big))
  have hSq_sub : S_q ⊆ Finset.range (2 ^ m_sm) :=
    Finset.range_mono (Nat.pow_le_pow_right two_pos (Nat.sub_le _ _))
  have hsub_arc_q : ∀ q ∈ S_q, cantorArc k θ m_sm q ⊆ sublevelArc k R r := by
    intro q hq ω hω
    rw [mem_cantorArc_iff] at hω
    have hq_lt : q < 2 ^ (m_sm - m_big) := Finset.mem_range.mp hq
    have hdiv0 : q / 2 ^ (m_sm - m_big) = 0 := Nat.div_eq_of_lt hq_lt
    have hanc := cantorIcc_subset_ancestor hθ0.le hθ1.le hm_big_le_sm q hω.2
    rw [hdiv0, cantorIcc_def, cantorLeft_zero_idx, zero_add] at hanc
    have hpow_le_U : (normalArcParamExt k ω) ^ (k - 1) ≤ (sublevelParam k R r) ^ (k - 1) :=
      hanc.2.trans hspec_big.2
    have hparam_le : normalArcParamExt k ω ≤ sublevelParam k R r := by
      have hsm := Real.strictMonoOn_rpow_Ici_of_exponent_pos (by linarith : 0 < k - 1)
      by_contra hgt; push Not at hgt
      exact not_lt_of_ge hpow_le_U (hsm htR.1 (normalArcParamExt_mem_Icc k ω).1 hgt)
    rw [himg_sub]
    have hω_arc := hω.1; rw [normalArc_def] at hω_arc
    rcases hω_arc with ⟨t, ht, rfl⟩
    rw [normalArcParamExt_monomialNormal hk ht] at hparam_le
    exact ⟨t, ⟨ht.1, hparam_le⟩, rfl⟩
  have hdiam_sm : k * θ ^ m_sm ≤ r :=
    (mul_le_mul_of_nonneg_left hspec_sm.2 hk_pos.le).trans_eq (mul_div_cancel₀ _ hk_pos.ne')
  have hp_blk := pairMass_ge_of_cantorArc hk hRpos hθ0 hθ_half hm_sm_le_N
    hSq_sub hdiam_sm hsub_arc_q
  have hp_fin : pairMass k R r ν ≠ ⊤ :=
    (lt_of_le_of_lt (pairMass_le_sq hk hRpos (by rw [hν_arc]; exact ENNReal.one_ne_top))
      (by rw [hν_arc, one_pow]; exact ENNReal.one_lt_top)).ne
  have htr := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hp_fin).mpr hp_blk
  rw [ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))] at htr
  have hcard_prod : (S_q.card : ℝ) * (((2 : ℝ) ^ m_sm)⁻¹) ^ 2 =
      (θ ^ m_big) ^ s * (θ ^ m_sm) ^ s := by
    have hcard_eq : (S_q.card : ℝ) = (2 : ℝ) ^ (m_sm - m_big) := by
      dsimp [S_q]; rw [Finset.card_range, Nat.cast_pow, Nat.cast_ofNat]
    rw [hcard_eq, ← hθm_s m_big, ← hθm_s m_sm]
    have hpow_sm : (2 : ℝ) ^ m_sm = (2 : ℝ) ^ m_big * (2 : ℝ) ^ (m_sm - m_big) := by
      rw [← pow_add, Nat.add_sub_of_le hm_big_le_sm]
    have h1 : (2 : ℝ) ^ m_big ≠ 0 := pow_ne_zero _ two_pos.ne'
    have h2 : (2 : ℝ) ^ (m_sm - m_big) ≠ 0 := pow_ne_zero _ two_pos.ne'
    rw [hpow_sm]
    generalize (2 : ℝ) ^ m_big = A, (2 : ℝ) ^ (m_sm - m_big) = B at h1 h2 ⊢
    field_simp
  rw [hcard_prod] at htr
  have hrat_nn : 0 ≤ r / ρ₀ := div_nonneg hr_pos.le hρ₀_pos.le
  have hbig_base_nn : 0 ≤ ρ₀ * (r / ρ₀) ^ a_k :=
    mul_nonneg hρ₀_pos.le (Real.rpow_nonneg hrat_nn _)
  have hc1_nn : 0 ≤ θ * (1 / 2) ^ (k - 1) :=
    mul_nonneg hθ0.le (Real.rpow_nonneg (by norm_num) _)
  have hbig_s : (θ * (1 / 2) ^ (k - 1)) ^ s * (ρ₀ * (r / ρ₀) ^ a_k) ^ s ≤
      (θ ^ m_big) ^ s := by
    rw [← Real.mul_rpow hc1_nn hbig_base_nn,
      show θ * (1 / 2) ^ (k - 1) * (ρ₀ * (r / ρ₀) ^ a_k) =
        θ * ((1 / 2) ^ (k - 1) * ρ₀ * (r / ρ₀) ^ a_k) by ring]
    exact Real.rpow_le_rpow
      (mul_nonneg hθ0.le
        (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hρ₀_pos.le)
          (Real.rpow_nonneg hrat_nn _)))
      ((mul_le_mul_of_nonneg_left hU_lo_ak hθ0.le).trans hspec_big.1) hs0.le
  have hsm_s : (θ / k) ^ s * r ^ s ≤ (θ ^ m_sm) ^ s := by
    rw [← Real.mul_rpow (div_nonneg hθ0.le hk_pos.le) hr_pos.le,
      show θ / k * r = θ * (r / k) by ring]
    exact Real.rpow_le_rpow (mul_nonneg hθ0.le (div_nonneg hr_pos.le hk_pos.le))
      hspec_sm.1 hs0.le
  have hcrit_pow : (ρ₀ * (r / ρ₀) ^ a_k) ^ s * r ^ s =
      R ^ ((k - 1) / (3 * k - 4)) * r := by
    have hrat_pos : 0 < r / ρ₀ := div_pos hr_pos hρ₀_pos
    have hr_fac : r ^ s = ρ₀ ^ s * (r / ρ₀) ^ s := by
      rw [← Real.mul_rpow hρ₀_pos.le hrat_pos.le, mul_div_cancel₀ _ hρ₀_pos.ne']
    have hρ₀_2s1 : ρ₀ ^ (2 * s - 1) = R ^ ((k - 1) / (3 * k - 4)) := by
      have hexp_eq : -((k - 1) / k) * (2 * s - 1) = (k - 1) / (3 * k - 4) := by
        dsimp [s]; rw [criticalFrostmanExp_def]
        have h3k_ne : 3 * k - 4 ≠ 0 := h3k_pos.ne'
        rw [← mul_div_assoc (2 : ℝ), div_sub_one h3k_ne, ← neg_div, div_mul_div_comm]
        exact (div_eq_div_iff (mul_ne_zero hk_pos.ne' h3k_ne) h3k_ne).mpr (by ring)
      dsimp [ρ₀]; rw [frostmanRho0_def, ← Real.rpow_mul hRpos.le, hexp_eq]
    calc (ρ₀ * (r / ρ₀) ^ a_k) ^ s * r ^ s
        = (ρ₀ ^ s * ρ₀ ^ s) * ((r / ρ₀) ^ (s * a_k) * (r / ρ₀) ^ s) := by
          rw [Real.mul_rpow hρ₀_pos.le (Real.rpow_nonneg hrat_pos.le _),
            ← Real.rpow_mul hrat_pos.le, mul_comm a_k s, hr_fac]; ring
      _ = ρ₀ ^ (2 * s) * (r / ρ₀) ^ (1 : ℝ) := by
          rw [← Real.rpow_add hρ₀_pos, ← Real.rpow_add hrat_pos, hs_ak, two_mul]
      _ = ρ₀ ^ (2 * s - 1) * r := by
          have h1 : ρ₀ ^ (2 * s) = ρ₀ ^ (2 * s - 1) * ρ₀ := by
            rw [← Real.rpow_add_one hρ₀_pos.ne', sub_add_cancel]
          rw [Real.rpow_one, h1, mul_assoc, mul_div_cancel₀ _ hρ₀_pos.ne']
      _ = R ^ ((k - 1) / (3 * k - 4)) * r := by rw [hρ₀_2s1]
  rw [normPairMass_def, hν_arc, ENNReal.toReal_one, one_pow, one_mul, le_div_iff₀ hr_pos]
  calc (θ * (1 / 2) ^ (k - 1)) ^ s * (θ / k) ^ s * R ^ ((k - 1) / (3 * k - 4)) * r
      = ((θ * (1 / 2) ^ (k - 1)) ^ s * (ρ₀ * (r / ρ₀) ^ a_k) ^ s) *
          ((θ / k) ^ s * r ^ s) := by
        calc (θ * (1 / 2) ^ (k - 1)) ^ s * (θ / k) ^ s *
                R ^ ((k - 1) / (3 * k - 4)) * r
            = (θ * (1 / 2) ^ (k - 1)) ^ s * (θ / k) ^ s *
                (R ^ ((k - 1) / (3 * k - 4)) * r) := by ring
          _ = (θ * (1 / 2) ^ (k - 1)) ^ s * (θ / k) ^ s *
                ((ρ₀ * (r / ρ₀) ^ a_k) ^ s * r ^ s) := by rw [← hcrit_pow]
          _ = _ := by ring
    _ ≤ (θ ^ m_big) ^ s * (θ ^ m_sm) ^ s :=
        mul_le_mul hbig_s hsm_s
          (mul_nonneg (Real.rpow_nonneg (div_nonneg hθ0.le hk_pos.le) _)
            (Real.rpow_nonneg hr_pos.le _))
          (Real.rpow_nonneg (pow_nonneg hθ0.le _) _)
    _ ≤ (pairMass k R r ν).toReal := htr

/-- Critical sharpness ($s = s_c(k) = \frac{k - 2}{3 k - 4}$): each dyadic scale in the flat
window $[C_0 \rho_0, R^{-1 / 2}]$ contributes $\mathfrak{q}_R(2^{-j}; \nu_f) \gtrsim_k
R^{\frac{k - 1}{3 k - 4}}$, and summing across the $\asymp_k \log R$ flat dyadic scales yields
$\mathcal{I}_R(\nu_f) \gtrsim_k R^{\frac{k - 1}{3 k - 4}} (1 + \log R)$ for all $R \ge 1$. -/
private lemma frostman_sharpness_critical {k : ℝ} (hk : 3 ≤ k) :
    let s := criticalFrostmanExp k
    ∃ Fs > 0, ∃ c > 0, ∀ {R : ℝ}, 1 ≤ R → ∃ f : ℝ → ℂ,
      AEStronglyMeasurable f (monomialSigma k) ∧
      (∫⁻ t, ENNReal.ofReal (‖f t‖ ^ 2) ∂monomialSigma k = 1) ∧
      IsAngularFrostman k s Fs (monomialPushforward k f) ∧
      c * frostmanGrowth k s R ≤
        (intrinsicEnergy k R (monomialPushforward k f)).toReal /
          ((monomialPushforward k f) (normalArc k)).toReal ^ 2 := by
  dsimp only
  set s := criticalFrostmanExp k
  have hk_pos : 0 < k := by linarith
  have hk1_pos : 0 < k - 1 := by linarith
  have hk2_pos : 0 < k - 2 := by linarith
  have h3k_pos : 0 < 3 * k - 4 := by linarith
  have hs0 : 0 < s := by
    rw [show s = criticalFrostmanExp k from rfl, criticalFrostmanExp_def]
    exact div_pos hk2_pos h3k_pos
  have hs1 : s < 1 := by
    rw [show s = criticalFrostmanExp k from rfl, criticalFrostmanExp_def, div_lt_one h3k_pos]
    linarith
  obtain ⟨c₁, _, hc₁, _, hprof⟩ := intrinsicEnergy_dyadic_profile hk
  obtain ⟨Fs, hFs, hcant⟩ := isAngularFrostman_cantor hk hs0 hs1
  set θ := (2 : ℝ) ^ (-1 / s)
  obtain ⟨hθ0, hθ_half, hθ1, hθm_s⟩ := cantorTheta_props hs0 hs1
  set a_k := 2 * (k - 1) / (k - 2)
  have ha_k_pos : 0 < a_k := div_pos (by linarith) hk2_pos
  have hs_ak : s * a_k + s = 1 := by
    dsimp [s, a_k]; rw [criticalFrostmanExp_def]
    have h3k_ne : 3 * k - 4 ≠ 0 := h3k_pos.ne'
    rw [div_mul_div_comm, div_add_div _ _ (mul_ne_zero h3k_ne hk2_pos.ne') h3k_ne]
    exact (div_eq_one_iff_eq (mul_ne_zero (mul_ne_zero h3k_ne hk2_pos.ne') h3k_ne)).mpr (by ring)
  set C₀ := max ((2 : ℝ) ^ ((k - 2) / 2)) ((k * (2 : ℝ) ^ (k - 1)) ^ ((k - 2) / k))
  have hC₀_ge1 : 1 ≤ C₀ :=
    le_trans (Real.one_le_rpow (by norm_num) (by positivity)) (le_max_left _ _)
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one hC₀_ge1
  set γ := (k - 2) / (4 * k)
  have hγ_pos : 0 < γ := by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set R₁ := max ((2 : ℝ) ^ (4 / γ)) ((4 * C₀) ^ (1 / γ))
  have hR₁_ge1 : 1 ≤ R₁ :=
    le_trans (Real.one_le_rpow (by norm_num) (by positivity)) (le_max_left _ _)
  set c_q := (θ * (1 / 2) ^ (k - 1)) ^ s * (θ / k) ^ s
  have hcq_pos : 0 < c_q :=
    mul_pos
      (Real.rpow_pos_of_pos (mul_pos hθ0 (Real.rpow_pos_of_pos (by norm_num) _)) _)
      (Real.rpow_pos_of_pos (div_pos hθ0 hk_pos) _)
  set M_R₁ := R₁ ^ ((k - 1) / (3 * k - 4)) * (1 + Real.log R₁)
  have hMR₁_pos : 0 < M_R₁ := mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (by linarith [Real.log_nonneg hR₁_ge1])
  set c_crit := min (c₁ / M_R₁) (c₁ * c_q * γ / (4 * (1 + Real.log 2)))
  have hccrit_pos : 0 < c_crit := lt_min (div_pos hc₁ hMR₁_pos) (by positivity)
  refine ⟨Fs, hFs, c_crit, hccrit_pos, fun {R} hR ↦ ?_⟩
  have hRpos : 0 < R := by linarith
  set ρ₀ := frostmanRho0 k R
  have hρ₀_pos : 0 < ρ₀ := (frostmanRho_bounds hk hR).1
  have hρ₀_le1 : ρ₀ ≤ 1 := by
    dsimp [ρ₀]; rw [frostmanRho0_def]
    exact Real.rpow_le_one_of_one_le_of_nonpos hR
      (neg_nonpos.mpr (div_nonneg (by linarith) (by linarith)))
  set N := scaleGen θ (ρ₀ / k)
  set f := curveRealizeNormalDensity k (cantorDensity θ N)
  set ν := monomialPushforward k f
  have hf_m : AEStronglyMeasurable f (monomialSigma k) :=
    (measurable_curveRealizeNormalDensity hk (measurable_cantorDensity θ N)).aestronglyMeasurable
  have hν_arc : ν (normalArc k) = 1 := monomialPushforward_cantor_normalArc hk hθ0 hθ1.le N
  have hmass : ∫⁻ t, ENNReal.ofReal (‖f t‖ ^ 2) ∂monomialSigma k = 1 := by
    rw [← monomialPushforward_normalArc_eq hk f]; exact hν_arc
  refine ⟨f, hf_m, hmass, hcant N, ?_⟩
  have hfg : frostmanGrowth k s R = R ^ ((k - 1) / (3 * k - 4)) * (1 + Real.log R) := by
    simp only [frostmanGrowth_def, show s = criticalFrostmanExp k from rfl, lt_irrefl, ↓reduceIte]
  rw [hfg, hν_arc, ENNReal.toReal_one, one_pow, div_one]
  have hpr := (hprof hR (by rw [hν_arc]; exact zero_lt_one)
    (by rw [hν_arc]; exact ENNReal.one_ne_top)).1
  rw [hν_arc, ENNReal.toReal_one, one_pow, div_one] at hpr
  rcases le_or_gt R R₁ with hR_small | hR_big
  · have hpow_le : R ^ ((k - 1) / (3 * k - 4)) ≤ R₁ ^ ((k - 1) / (3 * k - 4)) :=
      Real.rpow_le_rpow hRpos.le hR_small (div_nonneg (by linarith) (by linarith))
    have hlog_le : 1 + Real.log R ≤ 1 + Real.log R₁ := by
      linarith [Real.log_le_log hRpos hR_small]
    have hprod_le : R ^ ((k - 1) / (3 * k - 4)) * (1 + Real.log R) ≤ M_R₁ :=
      mul_le_mul hpow_le hlog_le (by linarith [Real.log_nonneg hR])
        (Real.rpow_nonneg (by positivity) _)
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (dyadicScaleMax k R + 1),
        normPairMass k R ((2 : ℝ) ^ (-(j : ℝ))) ν :=
      Finset.sum_nonneg fun _ _ ↦ normPairMass_nonneg (Real.rpow_pos_of_pos two_pos _) ν
    calc c_crit * (R ^ ((k - 1) / (3 * k - 4)) * (1 + Real.log R))
        ≤ (c₁ / M_R₁) * M_R₁ :=
          mul_le_mul (min_le_left _ _) hprod_le
            (mul_nonneg (Real.rpow_nonneg hRpos.le _) (by linarith [Real.log_nonneg hR]))
            (div_nonneg hc₁.le hMR₁_pos.le)
      _ = c₁ := div_mul_cancel₀ _ hMR₁_pos.ne'
      _ ≤ c₁ * (1 + ∑ j ∈ Finset.range (dyadicScaleMax k R + 1),
            normPairMass k R ((2 : ℝ) ^ (-(j : ℝ))) ν) := by linarith [mul_nonneg hc₁.le hsum_nn]
      _ ≤ (intrinsicEnergy k R ν).toReal := hpr
  · -- Large `R > R₁`: flat window `j ∈ Finset.Icc j_lo j_hi`
    set j_lo := ⌈(1 / 2 : ℝ) * Real.logb 2 R⌉₊
    set j_hi := ⌊(1 / 2 + γ) * Real.logb 2 R⌋₊
    have hlogb_ge : 4 / γ ≤ Real.logb 2 R := by
      have h1 := (Real.le_logb_iff_rpow_le (by norm_num) hRpos).mpr
        ((le_max_left _ _).trans hR_big.le)
      exact h1
    have hgap_logb : 4 ≤ γ * Real.logb 2 R := by
      have := mul_le_mul_of_nonneg_left hlogb_ge hγ_pos.le
      rwa [mul_div_cancel₀ _ hγ_pos.ne'] at this
    have hj_lo_le_hi : j_lo ≤ j_hi := by
      have h1 : (j_lo : ℝ) < (1 / 2 : ℝ) * Real.logb 2 R + 1 :=
        Nat.ceil_lt_add_one (mul_nonneg (by norm_num) (Real.logb_nonneg (by norm_num) hR))
      have h2 : (1 / 2 + γ) * Real.logb 2 R - 1 < (j_hi : ℝ) := by
        have := Nat.lt_floor_add_one ((1 / 2 + γ) * Real.logb 2 R)
        linarith
      have hsplit : (1 / 2 + γ) * Real.logb 2 R =
          (1 / 2 : ℝ) * Real.logb 2 R + γ * Real.logb 2 R := by ring
      have hlt : (j_lo : ℝ) < (j_hi : ℝ) := by linarith
      exact (Nat.cast_lt.mp hlt).le
    have hC₀_ρ₀_le : C₀ * ρ₀ ≤ R ^ (-(1 / 2 : ℝ) - γ) := by
      have h4C₀ : 4 * C₀ ≤ R ^ γ := by
        calc 4 * C₀ = ((4 * C₀) ^ (1 / γ)) ^ γ := by
              rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hγ_pos.ne', Real.rpow_one]
          _ ≤ R₁ ^ γ := Real.rpow_le_rpow (by positivity) (le_max_right _ _) hγ_pos.le
          _ ≤ R ^ γ := Real.rpow_le_rpow (by positivity) hR_big.le hγ_pos.le
      have hexp_id : γ + (-((k - 1) / k)) = -(1 / 2 : ℝ) - γ := by
        dsimp [γ]
        rw [← sub_eq_add_neg, div_sub_div _ _ (mul_ne_zero (by norm_num) hk_pos.ne') hk_pos.ne',
          show -(1 / 2 : ℝ) = (-1) / 2 by norm_num,
          div_sub_div _ _ two_pos.ne' (mul_ne_zero (by norm_num) hk_pos.ne')]
        exact (div_eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) hk_pos.ne') hk_pos.ne')
          (mul_ne_zero two_pos.ne' (mul_ne_zero (by norm_num) hk_pos.ne'))).mpr (by ring)
      calc C₀ * ρ₀ ≤ (1 / 4 : ℝ) * R ^ γ * ρ₀ :=
            mul_le_mul_of_nonneg_right (by linarith) hρ₀_pos.le
        _ ≤ 1 * (R ^ γ * ρ₀) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = R ^ (-(1 / 2 : ℝ) - γ) := by
            dsimp [ρ₀]; rw [one_mul, frostmanRho0_def, ← Real.rpow_add hRpos, hexp_id]
    have hIcc_sub : Finset.Icc j_lo j_hi ⊆ Finset.range (dyadicScaleMax k R + 1) := by
      intro j hj
      rw [Finset.mem_range]
      have hj_le : (j : ℝ) ≤ (1 / 2 + γ) * Real.logb 2 R :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp hj).2).trans
          (Nat.floor_le (mul_nonneg (by positivity) (Real.logb_nonneg (by norm_num) hR)))
      have hrj_ge : ρ₀ ≤ (2 : ℝ) ^ (-(j : ℝ)) := by
        have h1 : R ^ (-(1 / 2 : ℝ) - γ) = (2 : ℝ) ^ (-((1 / 2 + γ) * Real.logb 2 R)) := by
          rw [show -(1 / 2 : ℝ) - γ = -(1 / 2 + γ) by ring,
            show -((1 / 2 + γ) * Real.logb 2 R) = Real.logb 2 R * (-(1 / 2 + γ)) by ring,
            Real.rpow_mul two_pos.le, Real.rpow_logb two_pos (by norm_num) hRpos]
        calc ρ₀ ≤ C₀ * ρ₀ := le_mul_of_one_le_left hρ₀_pos.le hC₀_ge1
          _ ≤ R ^ (-(1 / 2 : ℝ) - γ) := hC₀_ρ₀_le
          _ = (2 : ℝ) ^ (-((1 / 2 + γ) * Real.logb 2 R)) := h1
          _ ≤ (2 : ℝ) ^ (-(j : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hj_lt_max : j < dyadicScaleMax k R := by
        by_contra hge; push Not at hge
        have hle_pow : (2 : ℝ) ^ (-(j : ℝ)) ≤ (2 : ℝ) ^ (-(dyadicScaleMax k R : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg (by exact_mod_cast hge))
        dsimp [ρ₀] at hrj_ge
        rw [frostmanRho0_def] at hrj_ge
        linarith [(dyadicScaleMax_bounds hk hR).1]
      omega
    -- Lower bound `c_q * R ^ ((k - 1) / (3 * k - 4)) ≤ normPairMass` for `j ∈ Finset.Icc j_lo j_hi`
    have hqj_lo : ∀ j ∈ Finset.Icc j_lo j_hi,
        c_q * R ^ ((k - 1) / (3 * k - 4)) ≤
          normPairMass k R ((2 : ℝ) ^ (-(j : ℝ))) ν := by
      intro j hj
      have hj_mem := Finset.mem_Icc.mp hj
      set r := (2 : ℝ) ^ (-(j : ℝ))
      have hr_le_rh : r ≤ R ^ (-(1 / 2 : ℝ)) := by
        have hj_ge : (1 / 2 : ℝ) * Real.logb 2 R ≤ (j : ℝ) :=
          (Nat.le_ceil _).trans (Nat.cast_le.mpr hj_mem.1)
        have h1 : R ^ (-(1 / 2 : ℝ)) = (2 : ℝ) ^ (-((1 / 2 : ℝ) * Real.logb 2 R)) := by
          rw [show -((1 / 2 : ℝ) * Real.logb 2 R) = Real.logb 2 R * (-(1 / 2 : ℝ)) by ring,
            Real.rpow_mul two_pos.le, Real.rpow_logb two_pos (by norm_num) hRpos]
        rw [h1]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hr_ge_C₀ : C₀ * ρ₀ ≤ r := by
        have hj_le : (j : ℝ) ≤ (1 / 2 + γ) * Real.logb 2 R :=
          (Nat.cast_le.mpr hj_mem.2).trans
            (Nat.floor_le (mul_nonneg (by positivity) (Real.logb_nonneg (by norm_num) hR)))
        have h1 : R ^ (-(1 / 2 : ℝ) - γ) = (2 : ℝ) ^ (-((1 / 2 + γ) * Real.logb 2 R)) := by
          rw [show -(1 / 2 : ℝ) - γ = -(1 / 2 + γ) by ring,
            show -((1 / 2 + γ) * Real.logb 2 R) = Real.logb 2 R * (-(1 / 2 + γ)) by ring,
            Real.rpow_mul two_pos.le, Real.rpow_logb two_pos (by norm_num) hRpos]
        exact hC₀_ρ₀_le.trans (h1.trans_le
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)))
      exact frostman_critical_flat_scale_lower hk hR hr_ge_C₀ hr_le_rh
    have hcard_Icc : (γ / 2) * Real.logb 2 R ≤ ((Finset.Icc j_lo j_hi).card : ℝ) := by
      have hcard_eq : (Finset.Icc j_lo j_hi).card = j_hi + 1 - j_lo := Nat.card_Icc _ _
      have hcast : ((Finset.Icc j_lo j_hi).card : ℝ) = (j_hi : ℝ) + 1 - (j_lo : ℝ) := by
        rw [hcard_eq, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      have h1 : (j_lo : ℝ) < (1 / 2 : ℝ) * Real.logb 2 R + 1 :=
        Nat.ceil_lt_add_one (mul_nonneg (by norm_num) (Real.logb_nonneg (by norm_num) hR))
      have h2 : (1 / 2 + γ) * Real.logb 2 R < (j_hi : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hdiff_eq : (1 / 2 + γ) * Real.logb 2 R - (1 / 2 : ℝ) * Real.logb 2 R =
          γ * Real.logb 2 R := by ring
      rw [hcast]
      linarith
    have h1log_le : 1 + Real.log R ≤
        (4 * (1 + Real.log 2) / γ) * ((Finset.Icc j_lo j_hi).card : ℝ) := by
      have h1_le_logb : 1 ≤ Real.log R / Real.log 2 := by
        have : 1 ≤ 4 / γ := by
          have hγ_lt1 : γ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
          exact le_trans (by norm_num : (1 : ℝ) ≤ 4)
            ((le_div_iff₀ hγ_pos).mpr (by linarith))
        rw [← Real.logb]; exact this.trans hlogb_ge
      calc 1 + Real.log R ≤ (Real.log R / Real.log 2) + Real.log R := by linarith
        _ = (1 + Real.log 2) * Real.logb 2 R := by
            rw [Real.logb, add_mul, one_mul, mul_div_cancel₀ _ hlog2_pos.ne']
        _ ≤ (1 + Real.log 2) * ((2 / γ) * ((Finset.Icc j_lo j_hi).card : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [div_mul_eq_mul_div, le_div_iff₀ hγ_pos]
            linarith
        _ ≤ (4 * (1 + Real.log 2) / γ) * ((Finset.Icc j_lo j_hi).card : ℝ) := by
            have hnn : 0 ≤ (1 + Real.log 2) / γ * ((Finset.Icc j_lo j_hi).card : ℝ) := by
              positivity
            have heq1 : (1 + Real.log 2) * ((2 / γ) * ((Finset.Icc j_lo j_hi).card : ℝ)) =
                2 * ((1 + Real.log 2) / γ * ((Finset.Icc j_lo j_hi).card : ℝ)) := by ring
            have heq2 : (4 * (1 + Real.log 2) / γ) * ((Finset.Icc j_lo j_hi).card : ℝ) =
                4 * ((1 + Real.log 2) / γ * ((Finset.Icc j_lo j_hi).card : ℝ)) := by ring
            linarith
    have hsum_lo : ((Finset.Icc j_lo j_hi).card : ℝ) *
        (c_q * R ^ ((k - 1) / (3 * k - 4))) ≤
        ∑ j ∈ Finset.range (dyadicScaleMax k R + 1),
          normPairMass k R ((2 : ℝ) ^ (-(j : ℝ))) ν := by
      calc ((Finset.Icc j_lo j_hi).card : ℝ) * (c_q * R ^ ((k - 1) / (3 * k - 4)))
          = ∑ _j ∈ Finset.Icc j_lo j_hi, (c_q * R ^ ((k - 1) / (3 * k - 4))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Finset.Icc j_lo j_hi, normPairMass k R ((2 : ℝ) ^ (-(j : ℝ))) ν :=
            Finset.sum_le_sum hqj_lo
        _ ≤ ∑ j ∈ Finset.range (dyadicScaleMax k R + 1),
              normPairMass k R ((2 : ℝ) ^ (-(j : ℝ))) ν :=
            Finset.sum_le_sum_of_subset_of_nonneg hIcc_sub fun _ _ _ ↦
              normPairMass_nonneg (Real.rpow_pos_of_pos two_pos _) ν
    calc c_crit * (R ^ ((k - 1) / (3 * k - 4)) * (1 + Real.log R))
        ≤ (c₁ * c_q * γ / (4 * (1 + Real.log 2))) *
            (R ^ ((k - 1) / (3 * k - 4)) *
              ((4 * (1 + Real.log 2) / γ) * ((Finset.Icc j_lo j_hi).card : ℝ))) :=
          mul_le_mul (min_le_right _ _)
            (mul_le_mul_of_nonneg_left h1log_le (Real.rpow_nonneg hRpos.le _))
            (mul_nonneg (Real.rpow_nonneg hRpos.le _) (by linarith [Real.log_nonneg hR]))
            (by positivity)
      _ = c₁ * (((Finset.Icc j_lo j_hi).card : ℝ) *
            (c_q * R ^ ((k - 1) / (3 * k - 4)))) := by
          have h12_ne : 1 + Real.log 2 ≠ 0 := by positivity
          have hγ_ne : γ ≠ 0 := hγ_pos.ne'
          field_simp
      _ ≤ c₁ * (1 + ∑ j ∈ Finset.range (dyadicScaleMax k R + 1),
            normPairMass k R ((2 : ℝ) ^ (-(j : ℝ))) ν) :=
          mul_le_mul_of_nonneg_left (by linarith) hc₁.le
      _ ≤ (intrinsicEnergy k R ν).toReal := hpr

/-- Proposition `prop:frostman-sharpness` (`50_multiscale_frostman_RGM-EN.tex:525-583`, Sharpness
of the energy powers): for every real $k \ge 3$ and $0 < s \le 1$, there exist a fixed
$(k, s)$-Frostman constant $F_s > 0$ and $c_{\mathrm{sharp}} > 0$ depending only on $(k, s)$ such
that for every $R \ge 1$, there exists a measurable function $f : \mathbb{R} \to \mathbb{C}$ on
$([0, 1], \sigma)$ with $\|f\|_{L^2(\sigma)}^2 = 1$ whose normal pushforward
$\nu_f = (\mathcal{N}_k)_\#(|f|^2 \, d\sigma)$ satisfies `IsAngularFrostman k s Fs ν_f` and attains
the growth $\Phi_{k, s}(R)$ of Theorem `thm:frostman-phase` in both $\mathcal{I}_R(\nu_f)$ and
$\mathcal{E}_{R, k}(f)$:
$c_{\mathrm{sharp}} \Phi_{k, s}(R) \le \frac{\mathcal{I}_R(\nu_f)}{\nu_f(\Omega_k)^2} \le
\frac{\mathcal{E}_{R, k}(f)}{\|f\|_{L^2(\sigma)}^4}$. -/
theorem frostman_sharpness {k s : ℝ} (hk : 3 ≤ k) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ∃ Fs > 0, ∃ c_sharp > 0, ∀ {R : ℝ}, 1 ≤ R → ∃ f : ℝ → ℂ,
      AEStronglyMeasurable f (monomialSigma k) ∧
      (∫⁻ t, ENNReal.ofReal (‖f t‖ ^ 2) ∂monomialSigma k = 1) ∧
      IsAngularFrostman k s Fs (monomialPushforward k f) ∧
      c_sharp * frostmanGrowth k s R ≤
        (intrinsicEnergy k R (monomialPushforward k f)).toReal /
          ((monomialPushforward k f) (normalArc k)).toReal ^ 2 ∧
      c_sharp * frostmanGrowth k s R ≤ (monomialEnergy k R f).toReal := by
  have hbase : ∃ Fs > 0, ∃ c > 0, ∀ {R : ℝ}, 1 ≤ R → ∃ f : ℝ → ℂ,
      AEStronglyMeasurable f (monomialSigma k) ∧
      (∫⁻ t, ENNReal.ofReal (‖f t‖ ^ 2) ∂monomialSigma k = 1) ∧
      IsAngularFrostman k s Fs (monomialPushforward k f) ∧
      c * frostmanGrowth k s R ≤
        (intrinsicEnergy k R (monomialPushforward k f)).toReal /
          ((monomialPushforward k f) (normalArc k)).toReal ^ 2 := by
    rcases eq_or_lt_of_le hs1 with rfl | hs_lt1
    · exact frostman_sharpness_one hk
    · rcases lt_trichotomy s (criticalFrostmanExp k) with hlt | rfl | hgt
      · exact frostman_sharpness_subcritical hk hs0 hlt
      · exact frostman_sharpness_critical hk
      · exact frostman_sharpness_supercritical hk hgt hs_lt1
  obtain ⟨Fs, hFs, c, hc, hgen⟩ := hbase
  refine ⟨Fs, hFs, c, hc, fun {R} hR ↦ ?_⟩
  obtain ⟨f, hf, hmass, hF, hI_lo⟩ := hgen hR
  refine ⟨f, hf, hmass, hF, hI_lo, ?_⟩
  have hν_eq : monomialPushforward k f (normalArc k) = 1 := by
    rw [monomialPushforward_normalArc_eq hk f, hmass]
  have hEI := monomialEnergy_asymp_intrinsicEnergy hk hR hf
  have hI_fin : intrinsicEnergy k R (monomialPushforward k f) ≠ ⊤ :=
    ((layercake_intrinsicEnergy hk (by linarith : 0 < R)
      (by rw [hν_eq]; exact ENNReal.one_ne_top)).2
      (by rw [hν_eq]; exact zero_lt_one)).1
  have hE_fin : monomialEnergy k R f ≠ ⊤ :=
    (lt_of_le_of_lt hEI.2 (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (lt_top_iff_ne_top.mpr hI_fin))).ne
  have hle_tr := (ENNReal.toReal_le_toReal hI_fin hE_fin).mpr hEI.1
  rw [hν_eq, ENNReal.toReal_one, one_pow, div_one] at hI_lo
  exact hI_lo.trans hle_tr

end Papers.arxiv_2609_20643
