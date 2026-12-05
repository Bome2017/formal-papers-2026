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

public import Papers.arxiv_2609_20643.FrostmanPhase

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sharpness of the Frostman Energy Bounds (`prop:frostman-sharpness`)

This module formalizes Subsection 5.2.4 (`50_multiscale_frostman_RGM-EN.tex:486-583`) of
`arXiv:2609.20643`:

- `curveRealizeNormalDensity` and `monomialPushforward_curveRealize_eq`: explicit realization of
  any nonnegative normal-coordinate density on $u = t^{k - 1} \in [0, 1]$ as the normal pushforward
  $\nu_f = (\mathcal{N}_k)_\#(|f|^2 \, d\sigma)$ of a measurable function $f : \mathbb{R} \to
  \mathbb{C}$ on $([0, 1], \sigma)$.
- `cantorLeft`, `cantorIcc`, `cantorDensity`: explicit $N$-generation self-similar $s$-Ahlfors
  regular step densities on $[0, 1]$ with contraction $\theta = 2^{-1 / s} \in (0, 1 / 2)$,
  satisfying the upper $s$-Frostman condition `IsAngularFrostman k s Fs` with a constant $F_s$
  depending only on $(k, s)$ (uniform in the regularization generation $N$ and radius $R$).
- `exists_curve_angularFrostman`: non-vacuity producer showing that for every $k \ge 3$ and
  $0 < s \le 1$, there exist $F_s > 0$ and $f \in L^2(\sigma)$ with $\|f\|_{L^2(\sigma)}^2 = 1$
  such that `IsAngularFrostman k s Fs (monomialPushforward k f)` holds.
- `frostman_sharpness` (Proposition `prop:frostman-sharpness`): asymptotic sharpness as
  $R \to \infty$ of all four regimes of $\Phi_{k, s}(R)$ (including the critical logarithmic factor
  at $s = s_c(k)$) within the class of curve-realized angular measures with fixed $(k, s)$-Frostman
  constant.

All results are proved under standard Lean axioms.

## Formalization Notes

None.
-/

public section

open scoped Real ENNReal NNReal Topology
open MeasureTheory Set Filter

namespace Papers.arxiv_2609_20643

/-! ### 1. Curve Realization of Normal-Coordinate Densities -/

/-- Realizes a nonnegative density $g(u)$ in the normal coordinate $u = t^{k - 1} \in [0, 1]$ as a
function $f : \mathbb{R} \to \mathbb{C}$ on $([0, 1], \sigma)$ satisfying
$|f(t)|^2 \, d\sigma(t) = g(t^{k - 1}) (k - 1) t^{k - 2} \, dt$ on $(0, 1]$. -/
noncomputable def curveRealizeNormalDensity (k : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℂ :=
  if t ∈ Set.Ioc 0 1 then
    Complex.ofReal
      (Real.sqrt
        (max 0 (g ((max 0 t) ^ (k - 1))) * (k - 1) * (max 0 t) ^ (k - 2) / monomialSpeed k t))
  else 0

private lemma measurable_rpow_of_nonneg {p : ℝ} (hp : 0 ≤ p) :
    Measurable (fun t : ℝ ↦ t ^ p) :=
  (continuous_id.rpow_const fun _ ↦ Or.inr hp).measurable

lemma measurable_curveRealizeNormalDensity {k : ℝ} (hk : 3 ≤ k) {g : ℝ → ℝ}
    (hg : Measurable g) :
    Measurable (curveRealizeNormalDensity k g) := by
  have hm_pow1 : Measurable (fun t : ℝ ↦ (max 0 t) ^ (k - 1)) :=
    ((continuous_const.max continuous_id).rpow_const fun _ ↦ Or.inr (by linarith)).measurable
  have hm_pow2 : Measurable (fun t : ℝ ↦ (max 0 t) ^ (k - 2)) :=
    ((continuous_const.max continuous_id).rpow_const fun _ ↦ Or.inr (by linarith)).measurable
  have hm_sp : Measurable (monomialSpeed k) := by
    have hfun : monomialSpeed k = fun t : ℝ ↦ Real.sqrt (1 + k ^ 2 * t ^ (2 * k - 2)) :=
      funext (monomialSpeed_def k)
    rw [hfun]
    exact Real.continuous_sqrt.measurable.comp
      (measurable_const.add (measurable_const.mul (measurable_rpow_of_nonneg (by linarith))))
  have hm_branch : Measurable (fun t : ℝ ↦
      Complex.ofReal
        (Real.sqrt
          (max 0 (g ((max 0 t) ^ (k - 1))) * (k - 1) * (max 0 t) ^ (k - 2) /
            monomialSpeed k t))) :=
    Complex.continuous_ofReal.measurable.comp
      (Real.continuous_sqrt.measurable.comp
        ((((measurable_const.max (hg.comp hm_pow1)).mul measurable_const).mul hm_pow2).div hm_sp))
  exact Measurable.ite measurableSet_Ioc hm_branch measurable_const

lemma norm_sq_curveRealize_mul_speed {k : ℝ} (hk : 3 ≤ k) {g : ℝ → ℝ} {t : ℝ}
    (ht : t ∈ Set.Ioc 0 1) (hg : 0 ≤ g (t ^ (k - 1))) :
    ‖curveRealizeNormalDensity k g t‖ ^ 2 * monomialSpeed k t =
      g (t ^ (k - 1)) * ((k - 1) * t ^ (k - 2)) := by
  have hsp_pos : 0 < monomialSpeed k t :=
    lt_of_lt_of_le zero_lt_one (monomialSpeed_bounds hk ⟨ht.1.le, ht.2⟩).1
  unfold curveRealizeNormalDensity
  simp only [ht, ↓reduceIte]
  rw [max_eq_right ht.1.le, max_eq_right hg, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, Real.sq_sqrt (div_nonneg (mul_nonneg (mul_nonneg hg (by linarith))
      (Real.rpow_nonneg ht.1.le _)) hsp_pos.le),
    div_mul_cancel₀ _ hsp_pos.ne']
  ring

/-- Pushforward evaluation for `curveRealizeNormalDensity k g` on any measurable subset
$B \subseteq \mathbb{R}^2$. -/
lemma monomialPushforward_curveRealize_eq {k : ℝ} (hk : 3 ≤ k) {g : ℝ → ℝ}
    (hg_meas : Measurable g) (hg_nn : ∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ g u)
    {B : Set (EuclideanSpace ℝ (Fin 2))} (hB : MeasurableSet B) :
    monomialPushforward k (curveRealizeNormalDensity k g) B =
      ∫⁻ t in Set.Ioc (0 : ℝ) 1,
        (monomialNormal k ⁻¹' B).indicator
          (fun t ↦ ENNReal.ofReal (g (t ^ (k - 1)) * ((k - 1) * t ^ (k - 2)))) t := by
  set f := curveRealizeNormalDensity k g
  have hf_meas : Measurable f := measurable_curveRealizeNormalDensity hk hg_meas
  set μ := (monomialSigma k).withDensity (fun t ↦ ENNReal.ofReal (‖f t‖ ^ 2))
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
  have hm_pre : MeasurableSet (monomialNormalExt k ⁻¹' B) :=
    hB.preimage (continuous_monomialNormalExt hk).measurable
  rw [monomialPushforward_def, Measure.map_congr hae_ext,
    Measure.map_apply (continuous_monomialNormalExt hk).measurable hB,
    withDensity_apply _ hm_pre, ← lintegral_indicator hm_pre,
    monomialSigma_def,
    lintegral_withDensity_eq_lintegral_mul₀
      (by
        have hfun : monomialSpeed k = fun t : ℝ ↦ Real.sqrt (1 + k ^ 2 * t ^ (2 * k - 2)) :=
          funext (monomialSpeed_def k)
        rw [hfun]
        exact (Real.continuous_sqrt.measurable.comp
          (measurable_const.add (measurable_const.mul
            (measurable_rpow_of_nonneg (by linarith))))).ennreal_ofReal.aemeasurable)
      (((hf_meas.norm.pow_const 2).ennreal_ofReal).indicator hm_pre).aemeasurable,
    Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  simp only [Pi.mul_apply]
  have hpow_mem : t ^ (k - 1) ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨Real.rpow_pos_of_pos ht.1 _, Real.rpow_le_one ht.1.le ht.2 (by linarith)⟩
  have hsp_nn : 0 ≤ monomialSpeed k t :=
    le_trans zero_le_one (monomialSpeed_bounds hk ⟨ht.1.le, ht.2⟩).1
  by_cases hmem : monomialNormal k t ∈ B
  · have hm_ext : t ∈ monomialNormalExt k ⁻¹' B := by
      rw [mem_preimage, monomialNormalExt_eq_of_nonneg ht.1.le]; exact hmem
    have hm_pre_t : t ∈ monomialNormal k ⁻¹' B := hmem
    rw [Set.indicator_of_mem hm_ext, Set.indicator_of_mem hm_pre_t,
      ← ENNReal.ofReal_mul hsp_nn, mul_comm (monomialSpeed k t),
      norm_sq_curveRealize_mul_speed hk ht (hg_nn _ hpow_mem)]
  · have hm_ext : t ∉ monomialNormalExt k ⁻¹' B := by
      rw [mem_preimage, monomialNormalExt_eq_of_nonneg ht.1.le]; exact hmem
    have hm_pre_t : t ∉ monomialNormal k ⁻¹' B := hmem
    rw [Set.indicator_of_notMem hm_ext, Set.indicator_of_notMem hm_pre_t, mul_zero]

/-- Exact Jacobian identity $\int_{\{t \in (0, 1] : t^{k - 1} \in [a, b]\}} (k - 1) t^{k - 2}\,dt
= b - a$ for $0 \le a \le b \le 1$. -/
lemma lintegral_u_Icc_jacobian {k a b : ℝ} (hk : 3 ≤ k)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        Set.indicator {t : ℝ | t ^ (k - 1) ∈ Set.Icc a b}
          (fun t ↦ ENNReal.ofReal ((k - 1) * t ^ (k - 2))) t) =
      ENNReal.ofReal (b - a) := by
  have hk1_pos : 0 < k - 1 := by linarith
  set ta := a ^ (1 / (k - 1))
  set tb := b ^ (1 / (k - 1))
  have hta_nn : 0 ≤ ta := Real.rpow_nonneg ha _
  have htb_le1 : tb ≤ 1 := Real.rpow_le_one (ha.trans hab) hb (by positivity)
  have htatb : ta ≤ tb := Real.rpow_le_rpow ha hab (by positivity)
  have hta_pow : ta ^ (k - 1) = a := by
    dsimp [ta]; rw [← Real.rpow_mul ha, one_div_mul_cancel hk1_pos.ne', Real.rpow_one]
  have htb_pow : tb ^ (k - 1) = b := by
    dsimp [tb]; rw [← Real.rpow_mul (ha.trans hab), one_div_mul_cancel hk1_pos.ne', Real.rpow_one]
  -- On `Ioc 0 1`, `{t | t ^ (k - 1) ∈ Icc a b}` agrees a.e. with `Ioc ta tb`
  have hae_ind : ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) 1),
      Set.indicator {t : ℝ | t ^ (k - 1) ∈ Set.Icc a b}
        (fun t ↦ ENNReal.ofReal ((k - 1) * t ^ (k - 2))) t =
      Set.indicator (Set.Ioc ta tb)
        (fun t ↦ ENNReal.ofReal ((k - 1) * t ^ (k - 2))) t := by
    have hnot_ta : ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) 1), t ≠ ta :=
      ae_restrict_of_ae (by rw [ae_iff]; simp)
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hnot_ta] with t ht hne
    have hiff : t ^ (k - 1) ∈ Set.Icc a b ↔ t ∈ Set.Ioc ta tb := by
      rw [← hta_pow, ← htb_pow, mem_Icc, mem_Ioc]
      have hsm := Real.strictMonoOn_rpow_Ici_of_exponent_pos hk1_pos
      constructor
      · rintro ⟨h1, h2⟩
        have hge : ta ≤ t := by
          by_contra hlt; push Not at hlt
          exact not_lt_of_ge h1 (hsm ht.1.le hta_nn hlt)
        have hle : t ≤ tb := by
          by_contra hgt; push Not at hgt
          exact not_lt_of_ge h2 (hsm (hta_nn.trans htatb) ht.1.le hgt)
        exact ⟨lt_of_le_of_ne hge hne.symm, hle⟩
      · rintro ⟨h1, h2⟩
        exact ⟨hsm.monotoneOn hta_nn ht.1.le h1.le, hsm.monotoneOn ht.1.le (hta_nn.trans htatb) h2⟩
    by_cases h : t ∈ Set.Ioc ta tb
    · have hm1 : t ∈ {t : ℝ | t ^ (k - 1) ∈ Set.Icc a b} := hiff.mpr h
      rw [Set.indicator_of_mem hm1, Set.indicator_of_mem h]
    · have hm1 : t ∉ {t : ℝ | t ^ (k - 1) ∈ Set.Icc a b} := mt hiff.mp h
      rw [Set.indicator_of_notMem hm1, Set.indicator_of_notMem h]
  rw [lintegral_congr_ae hae_ind, lintegral_indicator measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc]
  rcases eq_or_lt_of_le htatb with heq_ab | hlt_ab
  · have hemp : Set.Ioc ta tb = ∅ := Set.Ioc_eq_empty (by linarith)
    have hab_eq : a = b := by rw [← hta_pow, ← htb_pow, heq_ab]
    rw [hemp, Set.empty_inter, Measure.restrict_empty, lintegral_zero_measure, hab_eq, sub_self,
      ENNReal.ofReal_zero]
  · have hsub_Ioc : Set.Ioc ta tb ⊆ Set.Ioc 0 1 := fun t ht ↦
      ⟨lt_of_le_of_lt hta_nn ht.1, ht.2.trans htb_le1⟩
    rw [Set.inter_eq_left.mpr hsub_Ioc]
    have hcont_f : ContinuousOn (fun t : ℝ ↦ (k - 1) * t ^ (k - 2)) (Set.Icc ta tb) :=
      continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith))
    have hint_on : IntegrableOn (fun t : ℝ ↦ (k - 1) * t ^ (k - 2)) (Set.Ioc ta tb) volume :=
      hcont_f.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint_on
        (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
          mul_nonneg hk1_pos.le (Real.rpow_nonneg (lt_of_le_of_lt hta_nn ht.1).le _)),
      ← intervalIntegral.integral_of_le htatb]
    have hcont_F : ContinuousOn (fun t : ℝ ↦ t ^ (k - 1)) (Set.Icc ta tb) :=
      continuousOn_id.rpow_const fun _ _ ↦ Or.inr hk1_pos.le
    have hderiv_F : ∀ t ∈ Set.Ioo ta tb,
        HasDerivAt (fun x : ℝ ↦ x ^ (k - 1)) ((k - 1) * t ^ (k - 2)) t := by
      intro t ht
      have ht_pos : 0 < t := lt_of_le_of_lt hta_nn ht.1
      have hd := Real.hasDerivAt_rpow_const (x := t) (p := k - 1) (Or.inl ht_pos.ne')
      rwa [show k - 1 - 1 = k - 2 by ring] at hd
    have hint_iv : IntervalIntegrable (fun t : ℝ ↦ (k - 1) * t ^ (k - 2)) volume ta tb :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le htatb).mpr hint_on
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le htatb hcont_F hderiv_F hint_iv,
      htb_pow, hta_pow]

/-! ### 2. Self-Similar $s$-Ahlfors Cantor Step Densities -/

/-- Left endpoint of the `idx`-th interval (`0 ≤ idx < 2 ^ n`) at generation `n` of the
self-similar Cantor family on `[0, 1]` with contraction ratio `θ`. -/
noncomputable def cantorLeft (θ : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n + 1, idx => cantorLeft θ n (idx / 2) + if idx % 2 = 0 then 0 else (1 - θ) * θ ^ n

/-- Closed generation-`n` Cantor interval
$[a_{n, \mathrm{idx}}, a_{n, \mathrm{idx}} + \theta^n]$. -/
noncomputable def cantorIcc (θ : ℝ) (n idx : ℕ) : Set ℝ :=
  Set.Icc (cantorLeft θ n idx) (cantorLeft θ n idx + θ ^ n)

lemma cantorLeft_zero (θ : ℝ) (idx : ℕ) : cantorLeft θ 0 idx = 0 := by rfl

lemma cantorIcc_def (θ : ℝ) (n idx : ℕ) :
    cantorIcc θ n idx = Set.Icc (cantorLeft θ n idx) (cantorLeft θ n idx + θ ^ n) := by rfl

lemma cantorLeft_zero_idx (θ : ℝ) (n : ℕ) : cantorLeft θ n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ m ih => simp [cantorLeft, ih]

lemma cantorIcc_subset_parent {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (n idx : ℕ) :
    cantorIcc θ (n + 1) idx ⊆ cantorIcc θ n (idx / 2) := by
  intro u hu
  rw [cantorIcc, mem_Icc] at hu ⊢
  simp only [cantorLeft] at hu
  by_cases hpar : idx % 2 = 0
  · simp only [hpar, ↓reduceIte, add_zero] at hu
    have hpow : θ ^ (n + 1) ≤ θ ^ n := by
      rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hθ0 n) hθ1
    exact ⟨hu.1, by linarith⟩
  · simp only [hpar, ↓reduceIte] at hu
    have hnn : 0 ≤ (1 - θ) * θ ^ n := mul_nonneg (by linarith) (pow_nonneg hθ0 n)
    have heq : (1 - θ) * θ ^ n + θ ^ (n + 1) = θ ^ n := by rw [pow_succ]; ring
    exact ⟨by linarith, by linarith⟩

lemma cantorIcc_subset_add {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (m d idx : ℕ) :
    cantorIcc θ (m + d) idx ⊆ cantorIcc θ m (idx / 2 ^ d) := by
  induction d generalizing idx with
  | zero => simp
  | succ d ih =>
    have h1 := cantorIcc_subset_parent hθ0 hθ1 (m + d) idx
    have h2 := ih (idx / 2)
    rw [Nat.div_div_eq_div_mul, ← pow_succ'] at h2
    exact h1.trans h2

lemma cantorIcc_subset_ancestor {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {m N : ℕ} (hm : m ≤ N) (idx : ℕ) :
    cantorIcc θ N idx ⊆ cantorIcc θ m (idx / 2 ^ (N - m)) := by
  have h := cantorIcc_subset_add hθ0 hθ1 m (N - m) idx
  rwa [Nat.add_sub_of_le hm] at h

lemma cantorIcc_subset_Icc01 {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (n idx : ℕ) :
    cantorIcc θ n idx ⊆ Set.Icc 0 1 := by
  have h := cantorIcc_subset_add hθ0 hθ1 0 n idx
  simpa [cantorIcc, cantorLeft] using h

lemma cantorLeft_bounds {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (n idx : ℕ) :
    0 ≤ cantorLeft θ n idx ∧ cantorLeft θ n idx + θ ^ n ≤ 1 := by
  have hmem : cantorLeft θ n idx ∈ cantorIcc θ n idx :=
    ⟨le_rfl, le_add_of_nonneg_right (pow_nonneg hθ0 n)⟩
  have hmem2 : cantorLeft θ n idx + θ ^ n ∈ cantorIcc θ n idx :=
    ⟨le_add_of_nonneg_right (pow_nonneg hθ0 n), le_rfl⟩
  exact ⟨(cantorIcc_subset_Icc01 hθ0 hθ1 n idx hmem).1,
    (cantorIcc_subset_Icc01 hθ0 hθ1 n idx hmem2).2⟩

/-- Exact separation gap between distinct generation-`n` Cantor intervals (`n ≥ 1`):
if `i < j < 2 ^ n`, then the gap between `cantorIcc θ n i` and `cantorIcc θ n j` is at least
`(1 - 2 * θ) * θ ^ (n - 1)`. -/
lemma cantorLeft_gap {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ_half : θ ≤ 1 / 2) :
    ∀ {n : ℕ}, 1 ≤ n → ∀ {i j : ℕ}, i < j → j < 2 ^ n →
      cantorLeft θ n i + θ ^ n + (1 - 2 * θ) * θ ^ (n - 1) ≤ cantorLeft θ n j
  | 0, hn, _, _, _, _ => absurd hn (by omega)
  | m + 1, _, i, j, hij, hj => by
    have hθ1 : θ ≤ 1 := by linarith
    by_cases hdiv : i / 2 = j / 2
    · have hi_mod : i % 2 = 0 := by omega
      have hj_ne : ¬ j % 2 = 0 := by omega
      simp only [cantorLeft, hdiv, hi_mod, hj_ne, ↓reduceIte, add_zero, Nat.add_sub_cancel]
      rw [pow_succ]
      exact le_of_eq (by ring)
    · have hdiv_lt : i / 2 < j / 2 := by omega
      have hj_div : j / 2 < 2 ^ m := by
        rw [pow_succ'] at hj; exact Nat.div_lt_of_lt_mul hj
      have hm1 : 1 ≤ m := by
        by_contra hm0
        have hm_eq : m = 0 := by omega
        subst hm_eq; omega
      have ih := cantorLeft_gap hθ0 hθ_half hm1 hdiv_lt hj_div
      have hi_par : cantorLeft θ (m + 1) i + θ ^ (m + 1) ≤ cantorLeft θ m (i / 2) + θ ^ m :=
        (cantorIcc_subset_parent hθ0 hθ1 m i
          ⟨le_add_of_nonneg_right (pow_nonneg hθ0 (m + 1)), le_rfl⟩).2
      have hj_par : cantorLeft θ m (j / 2) ≤ cantorLeft θ (m + 1) j :=
        (cantorIcc_subset_parent hθ0 hθ1 m j
          ⟨le_rfl, le_add_of_nonneg_right (pow_nonneg hθ0 (m + 1))⟩).1
      have hgap_le : (1 - 2 * θ) * θ ^ m ≤ (1 - 2 * θ) * θ ^ (m - 1) := by
        have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm1).symm
        conv_lhs => rw [hm_eq, pow_succ]
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right (pow_nonneg hθ0 _) hθ1) (by linarith)
      simp only [Nat.add_sub_cancel]
      linarith

/-- Step density $((2 \theta)^N)^{-1} \sum_{\mathrm{idx} < 2^N} \mathbf{1}_{I_{N, \mathrm{idx}}}$
of the generation-`N` Cantor measure on `[0, 1]`. -/
noncomputable def cantorDensity (θ : ℝ) (N : ℕ) (u : ℝ) : ℝ :=
  ∑ idx ∈ Finset.range (2 ^ N), (cantorIcc θ N idx).indicator (fun _ ↦ ((2 * θ) ^ N)⁻¹) u

lemma measurable_cantorDensity (θ : ℝ) (N : ℕ) : Measurable (cantorDensity θ N) :=
  Finset.measurable_sum _ fun _ _ ↦ measurable_const.indicator measurableSet_Icc

lemma cantorDensity_nonneg {θ : ℝ} (hθ : 0 < θ) (N : ℕ) (u : ℝ) :
    0 ≤ cantorDensity θ N u :=
  Finset.sum_nonneg fun _ _ ↦
    Set.indicator_nonneg (fun _ _ ↦ inv_nonneg.mpr (pow_nonneg (by positivity) N)) u

/-- Decomposition of the pushforward measure of `curveRealizeNormalDensity k (cantorDensity θ N)`
as a sum over the `2 ^ N` leaves. -/
lemma monomialPushforward_cantor_apply {k θ : ℝ} (hk : 3 ≤ k) (hθ0 : 0 < θ)
    (N : ℕ) {B : Set (EuclideanSpace ℝ (Fin 2))} (hB : MeasurableSet B) :
    monomialPushforward k (curveRealizeNormalDensity k (cantorDensity θ N)) B =
      ENNReal.ofReal (((2 * θ) ^ N)⁻¹) *
        ∑ idx ∈ Finset.range (2 ^ N),
          ∫⁻ t in Set.Ioc (0 : ℝ) 1,
            Set.indicator {t : ℝ | monomialNormal k t ∈ B ∧ t ^ (k - 1) ∈ cantorIcc θ N idx}
              (fun t ↦ ENNReal.ofReal ((k - 1) * t ^ (k - 2))) t := by
  rw [monomialPushforward_curveRealize_eq hk (measurable_cantorDensity θ N)
    (fun u _ ↦ cantorDensity_nonneg hθ0 N u) hB]
  have hcongr : ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) 1),
      (monomialNormal k ⁻¹' B).indicator
        (fun t ↦ ENNReal.ofReal (cantorDensity θ N (t ^ (k - 1)) * ((k - 1) * t ^ (k - 2)))) t =
      ∑ idx ∈ Finset.range (2 ^ N),
        ENNReal.ofReal (((2 * θ) ^ N)⁻¹) *
          Set.indicator {t : ℝ | monomialNormal k t ∈ B ∧ t ^ (k - 1) ∈ cantorIcc θ N idx}
            (fun t ↦ ENNReal.ofReal ((k - 1) * t ^ (k - 2))) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hjac_nn : 0 ≤ (k - 1) * t ^ (k - 2) :=
      mul_nonneg (by linarith) (Real.rpow_nonneg ht.1.le _)
    have hw_nn : 0 ≤ ((2 * θ) ^ N)⁻¹ := inv_nonneg.mpr (pow_nonneg (by positivity) N)
    by_cases hmem : monomialNormal k t ∈ B
    · have hm_pre : t ∈ monomialNormal k ⁻¹' B := hmem
      rw [Set.indicator_of_mem hm_pre]
      unfold cantorDensity
      rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun idx _ ↦
        mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ hw_nn) _) hjac_nn]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      by_cases hc : t ^ (k - 1) ∈ cantorIcc θ N idx
      · have hand : t ∈ {t : ℝ | monomialNormal k t ∈ B ∧ t ^ (k - 1) ∈ cantorIcc θ N idx} :=
          ⟨hmem, hc⟩
        rw [Set.indicator_of_mem hc, Set.indicator_of_mem hand, ENNReal.ofReal_mul hw_nn]
      · have hnot : t ∉ {t : ℝ | monomialNormal k t ∈ B ∧ t ^ (k - 1) ∈ cantorIcc θ N idx} :=
          fun h ↦ hc h.2
        rw [Set.indicator_of_notMem hc, zero_mul, ENNReal.ofReal_zero,
          Set.indicator_of_notMem hnot, mul_zero]
    · have hm_pre : t ∉ monomialNormal k ⁻¹' B := hmem
      rw [Set.indicator_of_notMem hm_pre]
      symm
      refine Finset.sum_eq_zero fun idx _ ↦ ?_
      have hnot : t ∉ {t : ℝ | monomialNormal k t ∈ B ∧ t ^ (k - 1) ∈ cantorIcc θ N idx} :=
        fun h ↦ hmem h.1
      rw [Set.indicator_of_notMem hnot, mul_zero]
  have hm_term : ∀ idx ∈ Finset.range (2 ^ N), Measurable fun t : ℝ ↦
      ENNReal.ofReal (((2 * θ) ^ N)⁻¹) *
        Set.indicator {t : ℝ | monomialNormal k t ∈ B ∧ t ^ (k - 1) ∈ cantorIcc θ N idx}
          (fun t ↦ ENNReal.ofReal ((k - 1) * t ^ (k - 2))) t := by
    intro idx _
    exact measurable_const.mul (by
      have hm_n0 : Measurable (fun t : ℝ ↦ -k * t ^ (k - 1) / monomialSpeed k t) := by
        have hfun : monomialSpeed k = fun t : ℝ ↦ Real.sqrt (1 + k ^ 2 * t ^ (2 * k - 2)) :=
          funext (monomialSpeed_def k)
        rw [hfun]
        exact ((measurable_const.mul (measurable_rpow_of_nonneg (by linarith))).div
          (Real.continuous_sqrt.measurable.comp
            (measurable_const.add
              (measurable_const.mul (measurable_rpow_of_nonneg (by linarith))))))
      have hm_n1 : Measurable (fun t : ℝ ↦ 1 / monomialSpeed k t) := by
        have hfun : monomialSpeed k = fun t : ℝ ↦ Real.sqrt (1 + k ^ 2 * t ^ (2 * k - 2)) :=
          funext (monomialSpeed_def k)
        rw [hfun]
        exact measurable_const.div (Real.continuous_sqrt.measurable.comp
          (measurable_const.add
            (measurable_const.mul (measurable_rpow_of_nonneg (by linarith)))))
      have hm_norm : Measurable (monomialNormal k) := by
        have hfun : monomialNormal k = fun t : ℝ ↦
            (-k * t ^ (k - 1) / monomialSpeed k t) • planeVec 1 0 +
              (1 / monomialSpeed k t) • planeVec 0 1 := by
          ext t i; fin_cases i <;> simp [monomialNormal_def, planeVec_def]
        rw [hfun]
        exact (hm_n0.smul_const _).add (hm_n1.smul_const _)
      have hm_set : MeasurableSet
          {t : ℝ | monomialNormal k t ∈ B ∧ t ^ (k - 1) ∈ cantorIcc θ N idx} :=
        (hB.preimage hm_norm).inter
          (measurableSet_Icc.preimage (measurable_rpow_of_nonneg (by linarith)))
      exact ((measurable_const.mul
        (measurable_rpow_of_nonneg (by linarith))).ennreal_ofReal).indicator hm_set)
  have hlsum : ∀ S : Finset ℕ, (∀ idx ∈ S, Measurable fun t : ℝ ↦
      ENNReal.ofReal (((2 * θ) ^ N)⁻¹) *
        Set.indicator {t : ℝ | monomialNormal k t ∈ B ∧ t ^ (k - 1) ∈ cantorIcc θ N idx}
          (fun t ↦ ENNReal.ofReal ((k - 1) * t ^ (k - 2))) t) →
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        ∑ idx ∈ S, ENNReal.ofReal (((2 * θ) ^ N)⁻¹) *
          Set.indicator {t : ℝ | monomialNormal k t ∈ B ∧ t ^ (k - 1) ∈ cantorIcc θ N idx}
            (fun t ↦ ENNReal.ofReal ((k - 1) * t ^ (k - 2))) t) =
      ∑ idx ∈ S, ∫⁻ t in Set.Ioc (0 : ℝ) 1,
        ENNReal.ofReal (((2 * θ) ^ N)⁻¹) *
          Set.indicator {t : ℝ | monomialNormal k t ∈ B ∧ t ^ (k - 1) ∈ cantorIcc θ N idx}
            (fun t ↦ ENNReal.ofReal ((k - 1) * t ^ (k - 2))) t := by
    intro S; classical
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | @insert a s ha ih =>
      intro hm
      simp only [Finset.sum_insert ha]
      rw [lintegral_add_left (hm a (Finset.mem_insert_self a s)),
        ih fun idx hidx ↦ hm idx (Finset.mem_insert_of_mem hidx)]
  rw [lintegral_congr_ae hcongr, hlsum _ hm_term, Finset.mul_sum]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- Exact unit mass $\nu_N(\Omega_k) = 1$ for every generation $N \in \mathbb{N}$. -/
lemma monomialPushforward_cantor_normalArc {k θ : ℝ} (hk : 3 ≤ k)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (N : ℕ) :
    monomialPushforward k (curveRealizeNormalDensity k (cantorDensity θ N)) (normalArc k) = 1 := by
  rw [monomialPushforward_cantor_apply hk hθ0 N (measurableSet_normalArc hk)]
  have hterm : ∀ idx ∈ Finset.range (2 ^ N),
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        Set.indicator {t : ℝ | monomialNormal k t ∈ normalArc k ∧ t ^ (k - 1) ∈ cantorIcc θ N idx}
          (fun t ↦ ENNReal.ofReal ((k - 1) * t ^ (k - 2))) t) =
        ENNReal.ofReal (θ ^ N) := by
    intro idx _
    have hae : ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) 1),
        Set.indicator {t : ℝ | monomialNormal k t ∈ normalArc k ∧ t ^ (k - 1) ∈ cantorIcc θ N idx}
          (fun t ↦ ENNReal.ofReal ((k - 1) * t ^ (k - 2))) t =
        Set.indicator {t : ℝ | t ^ (k - 1) ∈ cantorIcc θ N idx}
          (fun t ↦ ENNReal.ofReal ((k - 1) * t ^ (k - 2))) t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have harc : monomialNormal k t ∈ normalArc k := by
        rw [normalArc_def]; exact ⟨t, ⟨ht.1.le, ht.2⟩, rfl⟩
      by_cases hc : t ^ (k - 1) ∈ cantorIcc θ N idx
      · have hm1 : t ∈ {t : ℝ | monomialNormal k t ∈ normalArc k ∧
            t ^ (k - 1) ∈ cantorIcc θ N idx} := ⟨harc, hc⟩
        have hm2 : t ∈ {t : ℝ | t ^ (k - 1) ∈ cantorIcc θ N idx} := hc
        rw [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2]
      · have hm1 : t ∉ {t : ℝ | monomialNormal k t ∈ normalArc k ∧
            t ^ (k - 1) ∈ cantorIcc θ N idx} := fun h ↦ hc h.2
        have hm2 : t ∉ {t : ℝ | t ^ (k - 1) ∈ cantorIcc θ N idx} := hc
        rw [Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2]
    have hbds := cantorLeft_bounds hθ0.le hθ1 N idx
    rw [lintegral_congr_ae hae, cantorIcc,
      lintegral_u_Icc_jacobian hk hbds.1 (le_add_of_nonneg_right (pow_nonneg hθ0.le N)) hbds.2,
      add_sub_cancel_left]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hw_nn : 0 ≤ ((2 * θ) ^ N)⁻¹ := inv_nonneg.mpr (pow_nonneg (by positivity) N)
  have hcast : ((2 ^ N : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((2 : ℝ) ^ N) := by
    rw [ENNReal.ofReal_pow two_pos.le, ENNReal.ofReal_ofNat, Nat.cast_pow, Nat.cast_ofNat]
  rw [hcast, ← ENNReal.ofReal_mul (pow_nonneg two_pos.le N), ← ENNReal.ofReal_mul hw_nn,
    ← mul_pow, mul_comm (2 : ℝ) θ,
    inv_mul_cancel₀ (pow_ne_zero N (by positivity)), ENNReal.ofReal_one]

/-- Normal-arc image of the generation-`m`, index-`q` Cantor interval:
$\{\omega \in \Omega_k : (\mathrm{param}(\omega))^{k - 1} \in I_{m, q}\}$. -/
noncomputable def cantorArc (k θ : ℝ) (m q : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {ω ∈ normalArc k | (normalArcParamExt k ω) ^ (k - 1) ∈ cantorIcc θ m q}

lemma mem_cantorArc_iff {k θ : ℝ} {m q : ℕ} {ω : EuclideanSpace ℝ (Fin 2)} :
    ω ∈ cantorArc k θ m q ↔
      ω ∈ normalArc k ∧ (normalArcParamExt k ω) ^ (k - 1) ∈ cantorIcc θ m q := by
  rfl

lemma measurableSet_cantorArc {k θ : ℝ} (hk : 3 ≤ k) (m q : ℕ) :
    MeasurableSet (cantorArc k θ m q) := by
  have hc : Continuous (fun ω : EuclideanSpace ℝ (Fin 2) ↦ (normalArcParamExt k ω) ^ (k - 1)) :=
    (continuous_normalArcParamExt hk).rpow_const fun _ ↦ Or.inr (by linarith)
  exact ((isClosed_normalArc hk).inter (isClosed_Icc.preimage hc)).measurableSet

lemma cantorArc_subset_normalArc (k θ : ℝ) (m q : ℕ) :
    cantorArc k θ m q ⊆ normalArc k := fun _ h ↦ h.1

lemma pairwiseDisjoint_cantorArc {k θ : ℝ} (hθ0 : 0 < θ) (hθ_half : θ < 1 / 2) (m : ℕ) :
    (↑(Finset.range (2 ^ m)) : Set ℕ).PairwiseDisjoint (cantorArc k θ m) := by
  intro q₁ hq₁ q₂ hq₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro ω h1 h2
  have hq₁_lt : q₁ < 2 ^ m := Finset.mem_range.mp hq₁
  have hq₂_lt : q₂ < 2 ^ m := Finset.mem_range.mp hq₂
  have hm1 : 1 ≤ m := by
    by_contra hm0
    have hm_eq : m = 0 := by omega
    subst hm_eq; omega
  have hpos_gap : 0 < (1 - 2 * θ) * θ ^ (m - 1) :=
    mul_pos (by linarith) (pow_pos hθ0 _)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hgap := cantorLeft_gap hθ0.le hθ_half.le hm1 hlt hq₂_lt
    linarith [h1.2.2, h2.2.1]
  · have hgap := cantorLeft_gap hθ0.le hθ_half.le hm1 hgt hq₁_lt
    linarith [h2.2.2, h1.2.1]

lemma cantorArc_dist_le {k θ : ℝ} (hk : 3 ≤ k) {m q : ℕ}
    {ω ω' : EuclideanSpace ℝ (Fin 2)}
    (hω : ω ∈ cantorArc k θ m q) (hω' : ω' ∈ cantorArc k θ m q) :
    ‖ω - ω'‖ ≤ k * θ ^ m := by
  have hω1 := hω.1; rw [normalArc_def] at hω1
  rcases hω1 with ⟨u, hu, rfl⟩
  have hω'1 := hω'.1; rw [normalArc_def] at hω'1
  rcases hω'1 with ⟨v, hv, rfl⟩
  have hu_c : u ^ (k - 1) ∈ cantorIcc θ m q := by
    have := hω.2; rwa [normalArcParamExt_monomialNormal hk hu] at this
  have hv_c : v ^ (k - 1) ∈ cantorIcc θ m q := by
    have := hω'.2; rwa [normalArcParamExt_monomialNormal hk hv] at this
  have habs : |u ^ (k - 1) - v ^ (k - 1)| ≤ θ ^ m := by
    rw [abs_le]; constructor <;> linarith [hu_c.1, hu_c.2, hv_c.1, hv_c.2]
  exact (normal_param_monomial hk hu hv).2.trans
    (mul_le_mul_of_nonneg_left habs (by linarith))

lemma cantorArc_measure_ge {k θ : ℝ} (hk : 3 ≤ k) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    {m N : ℕ} (hm : m ≤ N) {q : ℕ} (hq : q < 2 ^ m) :
    ENNReal.ofReal (((2 : ℝ) ^ m)⁻¹) ≤
      monomialPushforward k (curveRealizeNormalDensity k (cantorDensity θ N))
        (cantorArc k θ m q) := by
  rw [monomialPushforward_cantor_apply hk hθ0 N (measurableSet_cantorArc hk m q)]
  set d := N - m
  let I_sub := Finset.Ico (q * 2 ^ d) ((q + 1) * 2 ^ d)
  have hsub_range : I_sub ⊆ Finset.range (2 ^ N) := by
    intro idx hidx
    rw [Finset.mem_range]
    have hlt := (Finset.mem_Ico.mp hidx).2
    have hpow_eq : 2 ^ m * 2 ^ d = 2 ^ N := by
      rw [← pow_add, Nat.add_sub_of_le hm]
    have hle : (q + 1) * 2 ^ d ≤ 2 ^ m * 2 ^ d := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hq)
    omega
  have hterm_eq : ∀ idx ∈ I_sub,
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        Set.indicator {t : ℝ | monomialNormal k t ∈ cantorArc k θ m q ∧
          t ^ (k - 1) ∈ cantorIcc θ N idx}
          (fun t ↦ ENNReal.ofReal ((k - 1) * t ^ (k - 2))) t) =
        ENNReal.ofReal (θ ^ N) := by
    intro idx hidx
    have hmem_Ico := Finset.mem_Ico.mp hidx
    have hdiv_eq : idx / 2 ^ d = q := by
      have hpos_d : 0 < 2 ^ d := pow_pos (by norm_num) d
      have h1 : q ≤ idx / 2 ^ d := (Nat.le_div_iff_mul_le hpos_d).mpr hmem_Ico.1
      have h2 : idx / 2 ^ d < q + 1 := (Nat.div_lt_iff_lt_mul hpos_d).mpr hmem_Ico.2
      omega
    have hanc : cantorIcc θ N idx ⊆ cantorIcc θ m q := by
      have h := cantorIcc_subset_ancestor hθ0.le hθ1 hm idx
      rwa [show N - m = d from rfl, hdiv_eq] at h
    have hae : ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) 1),
        Set.indicator {t : ℝ | monomialNormal k t ∈ cantorArc k θ m q ∧
          t ^ (k - 1) ∈ cantorIcc θ N idx}
          (fun t ↦ ENNReal.ofReal ((k - 1) * t ^ (k - 2))) t =
        Set.indicator {t : ℝ | t ^ (k - 1) ∈ cantorIcc θ N idx}
          (fun t ↦ ENNReal.ofReal ((k - 1) * t ^ (k - 2))) t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      by_cases hc : t ^ (k - 1) ∈ cantorIcc θ N idx
      · have harc : monomialNormal k t ∈ cantorArc k θ m q := by
          refine ⟨by rw [normalArc_def]; exact ⟨t, ⟨ht.1.le, ht.2⟩, rfl⟩, ?_⟩
          rw [normalArcParamExt_monomialNormal hk ⟨ht.1.le, ht.2⟩]
          exact hanc hc
        have hm1 : t ∈ {t : ℝ | monomialNormal k t ∈ cantorArc k θ m q ∧
            t ^ (k - 1) ∈ cantorIcc θ N idx} := ⟨harc, hc⟩
        have hm2 : t ∈ {t : ℝ | t ^ (k - 1) ∈ cantorIcc θ N idx} := hc
        rw [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2]
      · have hm1 : t ∉ {t : ℝ | monomialNormal k t ∈ cantorArc k θ m q ∧
            t ^ (k - 1) ∈ cantorIcc θ N idx} := fun h ↦ hc h.2
        have hm2 : t ∉ {t : ℝ | t ^ (k - 1) ∈ cantorIcc θ N idx} := hc
        rw [Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2]
    have hbds := cantorLeft_bounds hθ0.le hθ1 N idx
    rw [lintegral_congr_ae hae, cantorIcc,
      lintegral_u_Icc_jacobian hk hbds.1 (le_add_of_nonneg_right (pow_nonneg hθ0.le N)) hbds.2,
      add_sub_cancel_left]
  calc ENNReal.ofReal (((2 : ℝ) ^ m)⁻¹)
      = ENNReal.ofReal (((2 * θ) ^ N)⁻¹) * ∑ idx ∈ I_sub, ENNReal.ofReal (θ ^ N) := by
        have hcard : I_sub.card = 2 ^ d := by
          dsimp [I_sub]; rw [Nat.card_Ico, add_one_mul, Nat.add_sub_cancel_left]
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
        have hcast : ((2 ^ d : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((2 : ℝ) ^ d) := by
          rw [ENNReal.ofReal_pow two_pos.le, ENNReal.ofReal_ofNat, Nat.cast_pow, Nat.cast_ofNat]
        rw [hcast, ← ENNReal.ofReal_mul (pow_nonneg two_pos.le d),
          ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg (by positivity) N))]
        congr 1
        have hpow_N : (2 : ℝ) ^ N = (2 : ℝ) ^ m * (2 : ℝ) ^ d := by
          rw [← pow_add, Nat.add_sub_of_le hm]
        rw [mul_pow, mul_inv, hpow_N]
        field_simp
    _ = ENNReal.ofReal (((2 * θ) ^ N)⁻¹) *
          ∑ idx ∈ I_sub,
            ∫⁻ t in Set.Ioc (0 : ℝ) 1,
              Set.indicator {t : ℝ | monomialNormal k t ∈ cantorArc k θ m q ∧
                t ^ (k - 1) ∈ cantorIcc θ N idx}
                (fun t ↦ ENNReal.ofReal ((k - 1) * t ^ (k - 2))) t := by
        rw [Finset.sum_congr rfl hterm_eq]
    _ ≤ ENNReal.ofReal (((2 * θ) ^ N)⁻¹) *
          ∑ idx ∈ Finset.range (2 ^ N),
            ∫⁻ t in Set.Ioc (0 : ℝ) 1,
              Set.indicator {t : ℝ | monomialNormal k t ∈ cantorArc k θ m q ∧
                t ^ (k - 1) ∈ cantorIcc θ N idx}
                (fun t ↦ ENNReal.ofReal ((k - 1) * t ^ (k - 2))) t :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hsub_range fun _ _ _ ↦ bot_le) bot_le

/-! ### 3. Uniform `IsAngularFrostman` Bounds for Cantor Step Realizations -/

/-- Single-leaf integral bound against an interval `[c - δ, c + δ]` in `u = t ^ (k - 1)`
coordinates. -/
private lemma cantor_leaf_ball_le {k θ : ℝ} (hk : 3 ≤ k) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    {N idx : ℕ} {c δ : ℝ} (hδ : 0 < δ)
    [Decidable (cantorIcc θ N idx ∩ Set.Icc (c - δ) (c + δ)).Nonempty]
    {B : Set (EuclideanSpace ℝ (Fin 2))}
    (hB_sub : ∀ t ∈ Set.Ioc (0 : ℝ) 1, monomialNormal k t ∈ B →
      t ^ (k - 1) ∈ Set.Icc (c - δ) (c + δ)) :
    (∫⁻ t in Set.Ioc (0 : ℝ) 1,
      Set.indicator {t : ℝ | monomialNormal k t ∈ B ∧ t ^ (k - 1) ∈ cantorIcc θ N idx}
        (fun t ↦ ENNReal.ofReal ((k - 1) * t ^ (k - 2))) t) ≤
      if (cantorIcc θ N idx ∩ Set.Icc (c - δ) (c + δ)).Nonempty then
        ENNReal.ofReal (min (θ ^ N) (2 * δ))
      else 0 := by
  split_ifs with hne
  · set a := max (cantorLeft θ N idx) (c - δ)
    set b := min (cantorLeft θ N idx + θ ^ N) (c + δ)
    rcases hne with ⟨u₀, hu₀_c, hu₀_d⟩
    have hab : a ≤ b :=
      max_le (le_min (by linarith [hu₀_c.1, hu₀_c.2]) (by linarith [hu₀_c.1, hu₀_d.2]))
        (le_min (by linarith [hu₀_d.1, hu₀_c.2]) (by linarith [hu₀_d.1, hu₀_d.2]))
    have hbds := cantorLeft_bounds hθ0.le hθ1 N idx
    have ha0 : 0 ≤ a := le_trans hbds.1 (le_max_left _ _)
    have hb1 : b ≤ 1 := le_trans (min_le_left _ _) hbds.2
    have hpw : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        Set.indicator {t : ℝ | monomialNormal k t ∈ B ∧ t ^ (k - 1) ∈ cantorIcc θ N idx}
          (fun t ↦ ENNReal.ofReal ((k - 1) * t ^ (k - 2))) t ≤
        Set.indicator {t : ℝ | t ^ (k - 1) ∈ Set.Icc a b}
          (fun t ↦ ENNReal.ofReal ((k - 1) * t ^ (k - 2))) t := fun t ht ↦ by
      by_cases h : monomialNormal k t ∈ B ∧ t ^ (k - 1) ∈ cantorIcc θ N idx
      · have hd := hB_sub t ht h.1
        have hm1 : t ∈ {t : ℝ | monomialNormal k t ∈ B ∧ t ^ (k - 1) ∈ cantorIcc θ N idx} := h
        have hm2 : t ∈ {t : ℝ | t ^ (k - 1) ∈ Set.Icc a b} :=
          ⟨max_le h.2.1 hd.1, le_min h.2.2 hd.2⟩
        rw [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2]
      · have hm1 : t ∉ {t : ℝ | monomialNormal k t ∈ B ∧ t ^ (k - 1) ∈ cantorIcc θ N idx} := h
        rw [Set.indicator_of_notMem hm1]; exact bot_le
    have hlen : b - a ≤ min (θ ^ N) (2 * δ) := by
      refine le_min ?_ ?_
      · linarith [min_le_left (cantorLeft θ N idx + θ ^ N) (c + δ),
          le_max_left (cantorLeft θ N idx) (c - δ)]
      · linarith [min_le_right (cantorLeft θ N idx + θ ^ N) (c + δ),
          le_max_right (cantorLeft θ N idx) (c - δ), hδ]
    calc (∫⁻ t in Set.Ioc (0 : ℝ) 1,
            Set.indicator {t : ℝ | monomialNormal k t ∈ B ∧ t ^ (k - 1) ∈ cantorIcc θ N idx}
              (fun t ↦ ENNReal.ofReal ((k - 1) * t ^ (k - 2))) t)
        ≤ ∫⁻ t in Set.Ioc (0 : ℝ) 1,
            Set.indicator {t : ℝ | t ^ (k - 1) ∈ Set.Icc a b}
              (fun t ↦ ENNReal.ofReal ((k - 1) * t ^ (k - 2))) t :=
          setLIntegral_mono' measurableSet_Ioc hpw
      _ = ENNReal.ofReal (b - a) := lintegral_u_Icc_jacobian hk ha0 hab hb1
      _ ≤ ENNReal.ofReal (min (θ ^ N) (2 * δ)) := ENNReal.ofReal_le_ofReal hlen
  · have hae0 : ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) 1),
        Set.indicator {t : ℝ | monomialNormal k t ∈ B ∧ t ^ (k - 1) ∈ cantorIcc θ N idx}
          (fun t ↦ ENNReal.ofReal ((k - 1) * t ^ (k - 2))) t = 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hnot : t ∉ {t : ℝ | monomialNormal k t ∈ B ∧ t ^ (k - 1) ∈ cantorIcc θ N idx} := by
        rintro ⟨h1, h2⟩
        exact hne ⟨t ^ (k - 1), h2, hB_sub t ht h1⟩
      rw [Set.indicator_of_notMem hnot]
    rw [lintegral_congr_ae hae0, lintegral_zero]

/-- At generation `N = 0` (`cantorDensity (1 / 2) 0`), the pushforward measure satisfies
`IsAngularFrostman k 1 Fs` with $F_1 = \pi (1 + k^2) / k$. -/
lemma isAngularFrostman_cantor_zero {k : ℝ} (hk : 3 ≤ k) :
    let f := curveRealizeNormalDensity k (cantorDensity (1 / 2) 0)
    IsAngularFrostman k 1 (Real.pi * (1 + k ^ 2) / k) (monomialPushforward k f) := by
  dsimp only
  set f := curveRealizeNormalDensity k (cantorDensity (1 / 2) 0)
  set ν := monomialPushforward k f
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hk_pos : 0 < k := by linarith
  set Fs := Real.pi * (1 + k ^ 2) / k
  have hFs_pos : 0 < Fs := by positivity
  have hν_arc : ν (normalArc k) = 1 :=
    monomialPushforward_cantor_normalArc hk (by norm_num) (by norm_num) 0
  rw [isAngularFrostman_iff]
  refine ⟨hFs_pos, monomialPushforward_compl_normalArc hk f,
    by rw [hν_arc]; exact zero_lt_one, by rw [hν_arc]; exact ENNReal.one_ne_top, ?_⟩
  intro ω₀ hω₀ r hr0 _
  rw [hν_arc, mul_one, Real.rpow_one]
  rw [normalArc_def] at hω₀
  rcases hω₀ with ⟨t₀, ht₀, rfl⟩
  set c_np := (2 * k) / (Real.pi * (1 + k ^ 2))
  have hc_np_pos : 0 < c_np := by positivity
  set δ := r / c_np
  have hδ_pos : 0 < δ := div_pos hr0 hc_np_pos
  have hball_u : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      monomialNormal k t ∈ Metric.ball (monomialNormal k t₀) r →
      t ^ (k - 1) ∈ Set.Icc (t₀ ^ (k - 1) - δ) (t₀ ^ (k - 1) + δ) := by
    intro t ht hmem
    rw [Metric.mem_ball, dist_eq_norm] at hmem
    have hnp := (normal_param_monomial hk ⟨ht.1.le, ht.2⟩ ht₀).1
    have habs : |t ^ (k - 1) - t₀ ^ (k - 1)| ≤ δ :=
      (le_div_iff₀ hc_np_pos).mpr (by rw [mul_comm]; linarith)
    rw [abs_le] at habs
    exact ⟨by linarith, by linarith⟩
  rw [monomialPushforward_cantor_apply hk (by norm_num) 0 Metric.isOpen_ball.measurableSet]
  simp only [pow_zero, Finset.range_one, Finset.sum_singleton, inv_one, ENNReal.ofReal_one,
    one_mul]
  classical
  have hleaf := cantor_leaf_ball_le (θ := 1 / 2) (N := 0) (idx := 0) hk
    (by norm_num) (by norm_num) hδ_pos hball_u
  refine hleaf.trans ?_
  split_ifs
  · apply ENNReal.ofReal_le_ofReal
    have h1 : min ((1 / 2 : ℝ) ^ (0 : ℕ)) (2 * δ) ≤ 2 * δ := min_le_right _ _
    have h2 : 2 * δ = Fs * r := by
      dsimp [δ, c_np, Fs]
      have hden_ne : Real.pi * (1 + k ^ 2) ≠ 0 := by positivity
      field_simp
    linarith
  · exact bot_le

/-- Uniform `IsAngularFrostman` bound for the $N$-generation Cantor realization when $0 < s < 1$
and $\theta = 2^{-1 / s}$, with Frostman constant depending only on $(k, s)$ (uniform in $N$). -/
lemma isAngularFrostman_cantor {k s : ℝ} (hk : 3 ≤ k) (hs0 : 0 < s) (hs1 : s < 1) :
    let θ := (2 : ℝ) ^ (-1 / s)
    ∃ Fs > 0, ∀ N : ℕ,
      IsAngularFrostman k s Fs
        (monomialPushforward k (curveRealizeNormalDensity k (cantorDensity θ N))) := by
  dsimp only
  set θ := (2 : ℝ) ^ (-1 / s)
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos two_pos _
  have hθ_half : θ < 1 / 2 := by
    have hexp : -1 / s < -1 := by
      rw [neg_div, neg_lt_neg_iff, one_lt_div hs0]; exact hs1
    calc θ < (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp
      _ = 1 / 2 := by norm_num
  have hθ1 : θ ≤ 1 := by linarith
  have hθs : θ ^ s = 1 / 2 := by
    dsimp [θ]
    rw [← Real.rpow_mul two_pos.le, neg_div, neg_mul, one_div_mul_cancel hs0.ne',
      Real.rpow_neg_one]
    norm_num
  have hθm_s : ∀ m : ℕ, (θ ^ m) ^ s = ((2 : ℝ) ^ m)⁻¹ := fun m ↦ by
    rw [← Real.rpow_natCast θ m, ← Real.rpow_mul hθ0.le, mul_comm (m : ℝ) s,
      Real.rpow_mul hθ0.le, hθs, Real.rpow_natCast, one_div, inv_pow]
  have hgap_pos : 0 < 1 - 2 * θ := by linarith
  set c_np := (2 * k) / (Real.pi * (1 + k ^ 2))
  have hk_pos : 0 < k := by linarith
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hc_np_pos : 0 < c_np := by positivity
  set C_u := max 2 ((2 / (1 - 2 * θ)) ^ s)
  have hCu_pos : 0 < C_u := lt_of_lt_of_le two_pos (le_max_left _ _)
  set Fs := C_u * c_np ^ (-s)
  refine ⟨Fs, mul_pos hCu_pos (Real.rpow_pos_of_pos hc_np_pos _), fun N ↦ ?_⟩
  set f := curveRealizeNormalDensity k (cantorDensity θ N)
  set ν := monomialPushforward k f
  have hν_arc : ν (normalArc k) = 1 := monomialPushforward_cantor_normalArc hk hθ0 hθ1 N
  rw [isAngularFrostman_iff]
  refine ⟨mul_pos hCu_pos (Real.rpow_pos_of_pos hc_np_pos _),
    monomialPushforward_compl_normalArc hk f,
    by rw [hν_arc]; exact zero_lt_one, by rw [hν_arc]; exact ENNReal.one_ne_top, ?_⟩
  intro ω₀ hω₀ r hr0 _
  rw [hν_arc, mul_one]
  rw [normalArc_def] at hω₀
  rcases hω₀ with ⟨t₀, ht₀, rfl⟩
  set δ := min 1 (r / c_np)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hr0 hc_np_pos)
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hball_u : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      monomialNormal k t ∈ Metric.ball (monomialNormal k t₀) r →
      t ^ (k - 1) ∈ Set.Icc (t₀ ^ (k - 1) - δ) (t₀ ^ (k - 1) + δ) := by
    intro t ht hmem
    rw [Metric.mem_ball, dist_eq_norm] at hmem
    have hnp := (normal_param_monomial hk ⟨ht.1.le, ht.2⟩ ht₀).1
    have habs_r : |t ^ (k - 1) - t₀ ^ (k - 1)| ≤ r / c_np :=
      (le_div_iff₀ hc_np_pos).mpr (by rw [mul_comm]; linarith)
    have hu1 : 0 ≤ t ^ (k - 1) ∧ t ^ (k - 1) ≤ 1 :=
      ⟨Real.rpow_nonneg ht.1.le _, Real.rpow_le_one ht.1.le ht.2 (by linarith)⟩
    have hu0 : 0 ≤ t₀ ^ (k - 1) ∧ t₀ ^ (k - 1) ≤ 1 :=
      ⟨Real.rpow_nonneg ht₀.1 _, Real.rpow_le_one ht₀.1 ht₀.2 (by linarith)⟩
    have habs_1 : |t ^ (k - 1) - t₀ ^ (k - 1)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    have habs : |t ^ (k - 1) - t₀ ^ (k - 1)| ≤ δ := le_min habs_1 habs_r
    rw [abs_le] at habs
    exact ⟨by linarith, by linarith⟩
  -- Suffices to show `ν (ball) ≤ ENNReal.ofReal (C_u * δ ^ s)`
  have hδs_le : C_u * δ ^ s ≤ Fs * r ^ s := by
    have h1 : δ ^ s ≤ (r / c_np) ^ s := Real.rpow_le_rpow hδ_pos.le (min_le_right _ _) hs0.le
    have h2 : (r / c_np) ^ s = c_np ^ (-s) * r ^ s := by
      rw [div_eq_mul_inv, Real.mul_rpow hr0.le (inv_nonneg.mpr hc_np_pos.le),
        Real.inv_rpow hc_np_pos.le, ← Real.rpow_neg hc_np_pos.le, mul_comm]
    dsimp [Fs]
    calc C_u * δ ^ s ≤ C_u * (c_np ^ (-s) * r ^ s) := by
          rw [← h2]; exact mul_le_mul_of_nonneg_left h1 hCu_pos.le
      _ = C_u * c_np ^ (-s) * r ^ s := by ring
  suffices hmain : ν (Metric.ball (monomialNormal k t₀) r) ≤ ENNReal.ofReal (C_u * δ ^ s) by
    exact hmain.trans (ENNReal.ofReal_le_ofReal hδs_le)
  -- Three cases on `(N, δ)`
  by_cases hbig : 1 - 2 * θ ≤ 2 * δ
  · have hle1 : ν (Metric.ball (monomialNormal k t₀) r) ≤ 1 := by
      rw [← hν_arc]
      calc ν (Metric.ball (monomialNormal k t₀) r)
          ≤ ν (Metric.ball (monomialNormal k t₀) r ∩ normalArc k) +
              ν (Metric.ball (monomialNormal k t₀) r \ normalArc k) :=
            measure_le_inter_add_sdiff _ _ _
        _ ≤ ν (normalArc k) + ν (normalArc k)ᶜ :=
            add_le_add (measure_mono Set.inter_subset_right)
              (measure_mono fun _ (h : _ ∈ _ \ normalArc k) ↦ h.2)
        _ = ν (normalArc k) := by rw [monomialPushforward_compl_normalArc hk f, add_zero]
    have h1_le : 1 ≤ C_u * δ ^ s := by
      have hrat : 1 ≤ (2 / (1 - 2 * θ)) * δ := by
        rw [div_mul_eq_mul_div, one_le_div hgap_pos]; exact hbig
      have hpow := Real.one_le_rpow hrat hs0.le
      rw [Real.mul_rpow (by positivity) hδ_pos.le] at hpow
      exact hpow.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hδ_pos.le _))
    exact hle1.trans (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h1_le)
  push Not at hbig
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · -- `N = 0`
    rw [show ν = monomialPushforward k f from rfl,
      monomialPushforward_cantor_apply hk hθ0 0 Metric.isOpen_ball.measurableSet]
    simp only [pow_zero, Finset.range_one, Finset.sum_singleton, inv_one, ENNReal.ofReal_one,
      one_mul]
    classical
    refine (cantor_leaf_ball_le (N := 0) (idx := 0) hk hθ0 hθ1 hδ_pos hball_u).trans ?_
    split_ifs
    · apply ENNReal.ofReal_le_ofReal
      have h1 : min (θ ^ 0) (2 * δ) ≤ 2 * δ := min_le_right _ _
      have hδ_le_s : δ ≤ δ ^ s := by
        calc δ = δ ^ (1 : ℝ) := (Real.rpow_one δ).symm
          _ ≤ δ ^ s := Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_le1 hs1.le
      have h2_le : (2 : ℝ) ≤ C_u := le_max_left _ _
      calc min (θ ^ 0) (2 * δ) ≤ 2 * δ := h1
        _ ≤ 2 * δ ^ s := mul_le_mul_of_nonneg_left hδ_le_s two_pos.le
        _ ≤ C_u * δ ^ s := mul_le_mul_of_nonneg_right h2_le (Real.rpow_nonneg hδ_pos.le _)
    · exact bot_le
  · -- `N ≥ 1` and `2 * δ < 1 - 2 * θ`
    rw [show ν = monomialPushforward k f from rfl,
      monomialPushforward_cantor_apply hk hθ0 N Metric.isOpen_ball.measurableSet]
    let activeLeaf : ℕ → Prop := fun idx ↦
      (cantorIcc θ N idx ∩ Set.Icc (t₀ ^ (k - 1) - δ) (t₀ ^ (k - 1) + δ)).Nonempty
    classical
    let S_act := (Finset.range (2 ^ N)).filter activeLeaf
    have hsum_act : (∑ idx ∈ Finset.range (2 ^ N),
        ∫⁻ t in Set.Ioc (0 : ℝ) 1,
          Set.indicator {t : ℝ | monomialNormal k t ∈ Metric.ball (monomialNormal k t₀) r ∧
            t ^ (k - 1) ∈ cantorIcc θ N idx}
            (fun t ↦ ENNReal.ofReal ((k - 1) * t ^ (k - 2))) t) ≤
        ∑ _idx ∈ S_act, ENNReal.ofReal (min (θ ^ N) (2 * δ)) := by
      calc (∑ idx ∈ Finset.range (2 ^ N),
              ∫⁻ t in Set.Ioc (0 : ℝ) 1,
                Set.indicator {t : ℝ | monomialNormal k t ∈ Metric.ball (monomialNormal k t₀) r ∧
                  t ^ (k - 1) ∈ cantorIcc θ N idx}
                  (fun t ↦ ENNReal.ofReal ((k - 1) * t ^ (k - 2))) t)
          ≤ ∑ idx ∈ Finset.range (2 ^ N),
              if activeLeaf idx then ENNReal.ofReal (min (θ ^ N) (2 * δ)) else 0 :=
            Finset.sum_le_sum fun idx _ ↦
              cantor_leaf_ball_le (N := N) (idx := idx) hk hθ0 hθ1 hδ_pos hball_u
        _ = ∑ _idx ∈ S_act, ENNReal.ofReal (min (θ ^ N) (2 * δ)) := by
            rw [← Finset.sum_filter]
    rcases lt_or_ge (2 * δ) ((1 - 2 * θ) * θ ^ (N - 1)) with hsmall | hmed
    · -- Below generation-`N` gap: at most 1 active leaf!
      have hcard_le1 : S_act.card ≤ 1 := by
        refine Finset.card_le_one.mpr fun i hi j hj ↦ ?_
        by_contra hij
        have hi_lt : i < 2 ^ N := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
        have hj_lt : j < 2 ^ N := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
        rcases (Finset.mem_filter.mp hi).2 with ⟨ui, hui_c, hui_d⟩
        rcases (Finset.mem_filter.mp hj).2 with ⟨uj, huj_c, huj_d⟩
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · have hgap := cantorLeft_gap hθ0.le hθ_half.le hN_pos hlt hj_lt
          linarith [hui_c.2, hui_d.1, huj_c.1, huj_d.2]
        · have hgap := cantorLeft_gap hθ0.le hθ_half.le hN_pos hgt hi_lt
          linarith [huj_c.2, huj_d.1, hui_c.1, hui_d.2]
      have hprod_le : ((2 * θ) ^ N)⁻¹ * min (θ ^ N) (2 * δ) ≤ 2 * δ ^ s := by
        have hw_eq : ((2 * θ) ^ N)⁻¹ = (θ ^ N) ^ s * (θ ^ N)⁻¹ := by
          rw [mul_pow, mul_inv, hθm_s N]
        rcases le_or_gt δ (θ ^ N) with hδ_le_θ | hθ_lt_δ
        · have hmin : min (θ ^ N) (2 * δ) ≤ 2 * δ := min_le_right _ _
          have hpow_s1 : (θ ^ N) ^ (s - 1) ≤ δ ^ (s - 1) :=
            Real.rpow_le_rpow_of_nonpos hδ_pos hδ_le_θ (by linarith)
          calc ((2 * θ) ^ N)⁻¹ * min (θ ^ N) (2 * δ)
              ≤ ((θ ^ N) ^ s * (θ ^ N)⁻¹) * (2 * δ) := by
                rw [← hw_eq]
                exact mul_le_mul_of_nonneg_left hmin (inv_nonneg.mpr (pow_nonneg (by positivity) N))
            _ = 2 * ((θ ^ N) ^ (s - 1) * δ) := by
                have hθN_pos : 0 < θ ^ N := pow_pos hθ0 N
                rw [Real.rpow_sub hθN_pos, Real.rpow_one, div_eq_mul_inv]; ring
            _ ≤ 2 * (δ ^ (s - 1) * δ) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hpow_s1 hδ_pos.le) two_pos.le
            _ = 2 * δ ^ s := by rw [← Real.rpow_add_one hδ_pos.ne', sub_add_cancel]
        · have hmin : min (θ ^ N) (2 * δ) ≤ θ ^ N := min_le_left _ _
          have hθN_pos : 0 < θ ^ N := pow_pos hθ0 N
          calc ((2 * θ) ^ N)⁻¹ * min (θ ^ N) (2 * δ)
              ≤ ((θ ^ N) ^ s * (θ ^ N)⁻¹) * θ ^ N := by
                rw [← hw_eq]
                exact mul_le_mul_of_nonneg_left hmin (inv_nonneg.mpr (pow_nonneg (by positivity) N))
            _ = (θ ^ N) ^ s := by rw [mul_assoc, inv_mul_cancel₀ hθN_pos.ne', mul_one]
            _ ≤ δ ^ s := Real.rpow_le_rpow hθN_pos.le hθ_lt_δ.le hs0.le
            _ ≤ 2 * δ ^ s := by linarith [Real.rpow_nonneg hδ_pos.le s]
      calc ENNReal.ofReal (((2 * θ) ^ N)⁻¹) *
              ∑ idx ∈ Finset.range (2 ^ N),
                ∫⁻ t in Set.Ioc (0 : ℝ) 1,
                  Set.indicator {t : ℝ | monomialNormal k t ∈ Metric.ball (monomialNormal k t₀) r ∧
                    t ^ (k - 1) ∈ cantorIcc θ N idx}
                    (fun t ↦ ENNReal.ofReal ((k - 1) * t ^ (k - 2))) t
          ≤ ENNReal.ofReal (((2 * θ) ^ N)⁻¹) *
              ∑ _idx ∈ S_act, ENNReal.ofReal (min (θ ^ N) (2 * δ)) :=
            mul_le_mul_of_nonneg_left hsum_act bot_le
        _ ≤ ENNReal.ofReal (((2 * θ) ^ N)⁻¹) * ENNReal.ofReal (min (θ ^ N) (2 * δ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_left ?_ bot_le
            have hc1 : (S_act.card : ℝ≥0∞) ≤ 1 := by exact_mod_cast hcard_le1
            exact (mul_le_mul_of_nonneg_right hc1 bot_le).trans_eq (one_mul _)
        _ = ENNReal.ofReal (((2 * θ) ^ N)⁻¹ * min (θ ^ N) (2 * δ)) :=
            (ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg (by positivity) N))).symm
        _ ≤ ENNReal.ofReal (C_u * δ ^ s) :=
            ENNReal.ofReal_le_ofReal (hprod_le.trans
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hδ_pos.le _)))
    · -- Intermediate scale: select maximal generation `1 ≤ M < N` with gap `> 2 * δ`
      let S_m := (Finset.Icc 1 N).filter (fun m ↦ 2 * δ < (1 - 2 * θ) * θ ^ (m - 1))
      have h1_mem : 1 ∈ S_m := by
        rw [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨le_rfl, hN_pos⟩, by simpa using hbig⟩
      have hSm_ne : S_m.Nonempty := ⟨1, h1_mem⟩
      set M := S_m.max' hSm_ne
      have hM_mem : M ∈ S_m := S_m.max'_mem hSm_ne
      have hM_bounds : 1 ≤ M ∧ M ≤ N := Finset.mem_Icc.mp (Finset.mem_filter.mp hM_mem).1
      have hM_gap : 2 * δ < (1 - 2 * θ) * θ ^ (M - 1) := (Finset.mem_filter.mp hM_mem).2
      have hM_lt_N : M < N := by
        refine lt_of_le_of_ne hM_bounds.2 fun heq ↦ ?_
        rw [heq] at hM_gap; linarith
      have hM_succ_le : (1 - 2 * θ) * θ ^ M ≤ 2 * δ := by
        by_contra hgt; push Not at hgt
        have hmem_succ : M + 1 ∈ S_m := by
          rw [Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨by omega, hM_lt_N⟩, by simpa using hgt⟩
        have := S_m.le_max' (M + 1) hmem_succ
        omega
      rcases S_act.eq_empty_or_nonempty with hemp | ⟨idx₀, hidx₀⟩
      · calc ENNReal.ofReal (((2 * θ) ^ N)⁻¹) * _
            ≤ ENNReal.ofReal (((2 * θ) ^ N)⁻¹) *
                ∑ _idx ∈ S_act, ENNReal.ofReal (min (θ ^ N) (2 * δ)) :=
              mul_le_mul_of_nonneg_left hsum_act bot_le
          _ = 0 := by rw [hemp, Finset.sum_empty, mul_zero]
          _ ≤ ENNReal.ofReal (C_u * δ ^ s) := bot_le
      · set d := N - M
        set q₀ := idx₀ / 2 ^ d
        have hsub_Ico : S_act ⊆ Finset.Ico (q₀ * 2 ^ d) ((q₀ + 1) * 2 ^ d) := by
          intro idx hidx
          have hidx_lt : idx < 2 ^ N := Finset.mem_range.mp (Finset.mem_filter.mp hidx).1
          have hidx₀_lt : idx₀ < 2 ^ N := Finset.mem_range.mp (Finset.mem_filter.mp hidx₀).1
          rcases (Finset.mem_filter.mp hidx).2 with ⟨u, hu_c, hu_d⟩
          rcases (Finset.mem_filter.mp hidx₀).2 with ⟨u₀', hu₀_c, hu₀_d⟩
          have hanc := cantorIcc_subset_ancestor hθ0.le hθ1 hM_bounds.2 idx hu_c
          have hanc₀ := cantorIcc_subset_ancestor hθ0.le hθ1 hM_bounds.2 idx₀ hu₀_c
          have hdiv_eq : idx / 2 ^ d = q₀ := by
            by_contra hne
            have hq_lt : idx / 2 ^ d < 2 ^ M := by
              have hpow_eq : 2 ^ N = 2 ^ M * 2 ^ d := by
                rw [← pow_add, Nat.add_sub_of_le hM_bounds.2]
              exact Nat.div_lt_of_lt_mul (by rwa [mul_comm, ← hpow_eq])
            have hq₀_lt : q₀ < 2 ^ M := by
              have hpow_eq : 2 ^ N = 2 ^ M * 2 ^ d := by
                rw [← pow_add, Nat.add_sub_of_le hM_bounds.2]
              exact Nat.div_lt_of_lt_mul (by rwa [mul_comm, ← hpow_eq])
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hgap := cantorLeft_gap hθ0.le hθ_half.le hM_bounds.1 hlt hq₀_lt
              linarith [hanc.2, hu_d.1, hanc₀.1, hu₀_d.2]
            · have hgap := cantorLeft_gap hθ0.le hθ_half.le hM_bounds.1 hgt hq_lt
              linarith [hanc₀.2, hu₀_d.1, hanc.1, hu_d.2]
          have hpos_d : 0 < 2 ^ d := pow_pos (by norm_num) d
          rw [Finset.mem_Ico]
          exact ⟨by rw [← hdiv_eq]; exact Nat.div_mul_le_self idx (2 ^ d),
            (Nat.div_lt_iff_lt_mul hpos_d).mp (by omega)⟩
        have hcard_le : S_act.card ≤ 2 ^ d := by
          have h1 := Finset.card_le_card hsub_Ico
          rwa [Nat.card_Ico, add_one_mul, Nat.add_sub_cancel_left] at h1
        have hθM_le : (θ ^ M) ^ s ≤ C_u * δ ^ s := by
          have h1 : θ ^ M ≤ (2 / (1 - 2 * θ)) * δ := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hgap_pos, mul_comm]; exact hM_succ_le
          calc (θ ^ M) ^ s ≤ ((2 / (1 - 2 * θ)) * δ) ^ s :=
                Real.rpow_le_rpow (pow_nonneg hθ0.le M) h1 hs0.le
            _ = (2 / (1 - 2 * θ)) ^ s * δ ^ s := Real.mul_rpow (by positivity) hδ_pos.le
            _ ≤ C_u * δ ^ s :=
                mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hδ_pos.le _)
        calc ENNReal.ofReal (((2 * θ) ^ N)⁻¹) * _
            ≤ ENNReal.ofReal (((2 * θ) ^ N)⁻¹) *
                ∑ _idx ∈ S_act, ENNReal.ofReal (min (θ ^ N) (2 * δ)) :=
              mul_le_mul_of_nonneg_left hsum_act bot_le
          _ ≤ ENNReal.ofReal (((2 * θ) ^ N)⁻¹) *
                ((2 ^ d : ℕ) * ENNReal.ofReal (θ ^ N)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ bot_le bot_le) bot_le
              · exact_mod_cast hcard_le
              · exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
          _ = ENNReal.ofReal ((θ ^ M) ^ s) := by
              have hcast : ((2 ^ d : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((2 : ℝ) ^ d) := by
                rw [ENNReal.ofReal_pow two_pos.le, ENNReal.ofReal_ofNat, Nat.cast_pow,
                  Nat.cast_ofNat]
              rw [hcast, ← ENNReal.ofReal_mul (pow_nonneg two_pos.le d),
                ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg (by positivity) N)), hθm_s M]
              congr 1
              have hpow_N : (2 : ℝ) ^ N = (2 : ℝ) ^ M * (2 : ℝ) ^ d := by
                rw [← pow_add, Nat.add_sub_of_le hM_bounds.2]
              rw [mul_pow, mul_inv, hpow_N]
              field_simp
          _ ≤ ENNReal.ofReal (C_u * δ ^ s) := ENNReal.ofReal_le_ofReal hθM_le

/-- Non-vacuity producer for `IsAngularFrostman`: for every real $k \ge 3$ and $0 < s \le 1$, there
exist $F_s > 0$ and a measurable function $f : \mathbb{R} \to \mathbb{C}$ with unit $L^2(\sigma)$
norm whose normal pushforward satisfies `IsAngularFrostman k s Fs (monomialPushforward k f)`. -/
theorem exists_curve_angularFrostman {k s : ℝ} (hk : 3 ≤ k) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ∃ Fs > 0, ∃ f : ℝ → ℂ,
      AEStronglyMeasurable f (monomialSigma k) ∧
      (∫⁻ t, ENNReal.ofReal (‖f t‖ ^ 2) ∂monomialSigma k = 1) ∧
      IsAngularFrostman k s Fs (monomialPushforward k f) := by
  rcases eq_or_lt_of_le hs1 with rfl | hs_lt1
  · set f := curveRealizeNormalDensity k (cantorDensity (1 / 2) 0)
    have hf_m : AEStronglyMeasurable f (monomialSigma k) :=
      (measurable_curveRealizeNormalDensity hk
        (measurable_cantorDensity (1 / 2) 0)).aestronglyMeasurable
    have hmass : ∫⁻ t, ENNReal.ofReal (‖f t‖ ^ 2) ∂monomialSigma k = 1 := by
      rw [← monomialPushforward_normalArc_eq hk f]
      exact monomialPushforward_cantor_normalArc hk (by norm_num) (by norm_num) 0
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    exact ⟨Real.pi * (1 + k ^ 2) / k, by positivity, f, hf_m, hmass,
      isAngularFrostman_cantor_zero hk⟩
  · obtain ⟨Fs, hFs, hcant⟩ := isAngularFrostman_cantor hk hs0 hs_lt1
    set θ := (2 : ℝ) ^ (-1 / s)
    have hθ0 : 0 < θ := Real.rpow_pos_of_pos two_pos _
    have hθ1 : θ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
    set f := curveRealizeNormalDensity k (cantorDensity θ 1)
    have hf_m : AEStronglyMeasurable f (monomialSigma k) :=
      (measurable_curveRealizeNormalDensity hk (measurable_cantorDensity θ 1)).aestronglyMeasurable
    have hmass : ∫⁻ t, ENNReal.ofReal (‖f t‖ ^ 2) ∂monomialSigma k = 1 := by
      rw [← monomialPushforward_normalArc_eq hk f]
      exact monomialPushforward_cantor_normalArc hk hθ0 hθ1 1
    exact ⟨Fs, hFs, f, hf_m, hmass, hcant 1⟩

/-! ### 4. Diagonal Cantor-Block Lower Bounds -/

/-- Generation selector $m(\theta, y) = \lceil \log y / \log \theta \rceil_+$ satisfying
$\theta y \le \theta^m \le y$ for $0 < \theta < 1$ and $0 < y \le 1$. -/
noncomputable def scaleGen (θ y : ℝ) : ℕ :=
  ⌈Real.log y / Real.log θ⌉₊

lemma scaleGen_spec {θ y : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hy0 : 0 < y) (hy1 : y ≤ 1) :
    θ * y ≤ θ ^ scaleGen θ y ∧ θ ^ scaleGen θ y ≤ y := by
  have hlogθ_neg : Real.log θ < 0 := Real.log_neg hθ0 hθ1
  have hlogy_np : Real.log y ≤ 0 := Real.log_nonpos hy0.le hy1
  set x := Real.log y / Real.log θ
  have hx_nn : 0 ≤ x := div_nonneg_of_nonpos hlogy_np hlogθ_neg.le
  set m := scaleGen θ y
  have hx_le_m : x ≤ (m : ℝ) := Nat.le_ceil x
  have hm_lt : (m : ℝ) < x + 1 := Nat.ceil_lt_add_one hx_nn
  have hxy : x * Real.log θ = Real.log y := div_mul_cancel₀ _ hlogθ_neg.ne
  have hm_pow : θ ^ m = Real.exp ((m : ℝ) * Real.log θ) := by
    rw [← Real.rpow_natCast θ m, Real.rpow_def_of_pos hθ0, mul_comm]
  constructor
  · have hmul : Real.log θ + Real.log y ≤ (m : ℝ) * Real.log θ := by
      have := mul_le_mul_of_nonpos_right hm_lt.le hlogθ_neg.le
      linarith
    calc θ * y = Real.exp (Real.log θ + Real.log y) := by
          rw [Real.exp_add, Real.exp_log hθ0, Real.exp_log hy0]
      _ ≤ Real.exp ((m : ℝ) * Real.log θ) := Real.exp_le_exp.mpr hmul
      _ = θ ^ m := hm_pow.symm
  · have hmul : (m : ℝ) * Real.log θ ≤ Real.log y := by
      have := mul_le_mul_of_nonpos_right hx_le_m hlogθ_neg.le
      linarith
    calc θ ^ m = Real.exp ((m : ℝ) * Real.log θ) := hm_pow
      _ ≤ Real.exp (Real.log y) := Real.exp_le_exp.mpr hmul
      _ = y := Real.exp_log hy0

lemma scaleGen_antitone {θ y₁ y₂ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hy₁ : 0 < y₁) (hle : y₁ ≤ y₂) (_hy₂ : y₂ ≤ 1) :
    scaleGen θ y₂ ≤ scaleGen θ y₁ := by
  have hlogθ_neg : Real.log θ < 0 := Real.log_neg hθ0 hθ1
  have hlog_le : Real.log y₁ ≤ Real.log y₂ := Real.log_le_log hy₁ hle
  have hdiv_le : Real.log y₂ / Real.log θ ≤ Real.log y₁ / Real.log θ := by
    simpa only [div_eq_mul_inv] using
      mul_le_mul_of_nonpos_right hlog_le (inv_nonpos.mpr hlogθ_neg.le)
  exact Nat.ceil_mono hdiv_le

/-- Diagonal block lower bound on `intrinsicEnergy` over a subset `S_q ⊆ Finset.range (2 ^ m)` of
disjoint generation-`m` Cantor arcs. -/
lemma intrinsicEnergy_ge_of_cantorArc {k θ R D : ℝ} (hk : 3 ≤ k) (hR : 0 < R)
    (hθ0 : 0 < θ) (hθ_half : θ < 1 / 2) {m N : ℕ} (hm : m ≤ N)
    {S_q : Finset ℕ} (hSq : S_q ⊆ Finset.range (2 ^ m)) (hD_pos : 0 < D)
    (hdelta : ∀ q ∈ S_q, ∀ ω ∈ cantorArc k θ m q, ∀ ω' ∈ cantorArc k θ m q,
      intrinsicDelta k R ω ω' ≤ D) :
    ENNReal.ofReal ((S_q.card : ℝ) * D⁻¹ * (((2 : ℝ) ^ m)⁻¹) ^ 2) ≤
      intrinsicEnergy k R
        (monomialPushforward k (curveRealizeNormalDensity k (cantorDensity θ N))) := by
  set ν := monomialPushforward k (curveRealizeNormalDensity k (cantorDensity θ N))
  have hθ1 : θ ≤ 1 := by linarith
  have hdisj : (↑S_q : Set ℕ).PairwiseDisjoint (cantorArc k θ m) :=
    (pairwiseDisjoint_cantorArc hθ0 hθ_half m).subset hSq
  have hsub_arc : (⋃ q ∈ S_q, cantorArc k θ m q) ⊆ normalArc k := by
    rintro ω hω
    rw [mem_iUnion₂] at hω
    rcases hω with ⟨q, _, hq⟩
    exact hq.1
  have hq_lo : ∀ q ∈ S_q,
      ENNReal.ofReal (D⁻¹ * (((2 : ℝ) ^ m)⁻¹) ^ 2) ≤
        ∫⁻ ω in cantorArc k θ m q,
          (∫⁻ ω' in normalArc k, ENNReal.ofReal ((intrinsicDelta k R ω ω')⁻¹) ∂ν) ∂ν := by
    intro q hq
    have hq_lt : q < 2 ^ m := Finset.mem_range.mp (hSq hq)
    have hm_ge := cantorArc_measure_ge hk hθ0 hθ1 hm hq_lt
    have hpw : ∀ ω ∈ cantorArc k θ m q,
        ENNReal.ofReal D⁻¹ * ν (cantorArc k θ m q) ≤
          ∫⁻ ω' in normalArc k, ENNReal.ofReal ((intrinsicDelta k R ω ω')⁻¹) ∂ν := by
      intro ω hω
      calc ENNReal.ofReal D⁻¹ * ν (cantorArc k θ m q)
          = ∫⁻ _ω' in cantorArc k θ m q, ENNReal.ofReal D⁻¹ ∂ν :=
            (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ ω' in cantorArc k θ m q, ENNReal.ofReal ((intrinsicDelta k R ω ω')⁻¹) ∂ν := by
            refine setLIntegral_mono' (measurableSet_cantorArc hk m q) fun ω' hω' ↦
              ENNReal.ofReal_le_ofReal ?_
            have hd_pos : 0 < intrinsicDelta k R ω ω' := by
              rw [intrinsicDelta_def, normalCutoff_eq_tau_paramExt hk hω.1]
              exact add_pos_of_nonneg_of_pos (norm_nonneg _)
                (lt_of_lt_of_le (monomialTau_pos hR (normalArcParamExt_mem_Icc k ω).1)
                  (le_max_left _ _))
            exact inv_anti₀ hd_pos (hdelta q hq ω hω ω' hω')
        _ ≤ ∫⁻ ω' in normalArc k, ENNReal.ofReal ((intrinsicDelta k R ω ω')⁻¹) ∂ν :=
            lintegral_mono_set (cantorArc_subset_normalArc k θ m q)
    calc ENNReal.ofReal (D⁻¹ * (((2 : ℝ) ^ m)⁻¹) ^ 2)
        = ENNReal.ofReal D⁻¹ * ENNReal.ofReal (((2 : ℝ) ^ m)⁻¹) *
            ENNReal.ofReal (((2 : ℝ) ^ m)⁻¹) := by
          rw [sq, ← mul_assoc, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_mul (by positivity)]
      _ ≤ (ENNReal.ofReal D⁻¹ * ν (cantorArc k θ m q)) * ν (cantorArc k θ m q) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hm_ge bot_le) hm_ge bot_le bot_le
      _ = ∫⁻ _ω in cantorArc k θ m q, (ENNReal.ofReal D⁻¹ * ν (cantorArc k θ m q)) ∂ν :=
          (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ ω in cantorArc k θ m q,
            (∫⁻ ω' in normalArc k, ENNReal.ofReal ((intrinsicDelta k R ω ω')⁻¹) ∂ν) ∂ν :=
          setLIntegral_mono' (measurableSet_cantorArc hk m q) hpw
  rw [intrinsicEnergy_def]
  calc ENNReal.ofReal ((S_q.card : ℝ) * D⁻¹ * (((2 : ℝ) ^ m)⁻¹) ^ 2)
      = ∑ _q ∈ S_q, ENNReal.ofReal (D⁻¹ * (((2 : ℝ) ^ m)⁻¹) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_assoc]
    _ ≤ ∑ q ∈ S_q, ∫⁻ ω in cantorArc k θ m q,
          (∫⁻ ω' in normalArc k, ENNReal.ofReal ((intrinsicDelta k R ω ω')⁻¹) ∂ν) ∂ν :=
        Finset.sum_le_sum hq_lo
    _ = ∫⁻ ω in ⋃ q ∈ S_q, cantorArc k θ m q,
          (∫⁻ ω' in normalArc k, ENNReal.ofReal ((intrinsicDelta k R ω ω')⁻¹) ∂ν) ∂ν :=
        (lintegral_biUnion_finset hdisj (fun q _ ↦ measurableSet_cantorArc hk m q) _).symm
    _ ≤ ∫⁻ ω in normalArc k,
          (∫⁻ ω' in normalArc k, ENNReal.ofReal ((intrinsicDelta k R ω ω')⁻¹) ∂ν) ∂ν :=
        lintegral_mono_set hsub_arc

/-- Diagonal block lower bound on `pairMass` over disjoint generation-`m` Cantor arcs contained in
`sublevelArc k R r`. -/
lemma pairMass_ge_of_cantorArc {k θ R r : ℝ} (hk : 3 ≤ k) (hR : 0 < R)
    (hθ0 : 0 < θ) (hθ_half : θ < 1 / 2) {m N : ℕ} (hm : m ≤ N)
    {S_q : Finset ℕ} (hSq : S_q ⊆ Finset.range (2 ^ m))
    (hdiam : k * θ ^ m ≤ r)
    (hsub : ∀ q ∈ S_q, cantorArc k θ m q ⊆ sublevelArc k R r) :
    ENNReal.ofReal ((S_q.card : ℝ) * (((2 : ℝ) ^ m)⁻¹) ^ 2) ≤
      pairMass k R r
        (monomialPushforward k (curveRealizeNormalDensity k (cantorDensity θ N))) := by
  set ν := monomialPushforward k (curveRealizeNormalDensity k (cantorDensity θ N))
  have hθ1 : θ ≤ 1 := by linarith
  have hν_fin : ν (normalArc k) ≠ ⊤ := by
    rw [monomialPushforward_cantor_normalArc hk hθ0 hθ1 N]; exact ENNReal.one_ne_top
  have hdisj : (↑S_q : Set ℕ).PairwiseDisjoint (cantorArc k θ m) :=
    (pairwiseDisjoint_cantorArc hθ0 hθ_half m).subset hSq
  have hsub_u : (⋃ q ∈ S_q, cantorArc k θ m q) ⊆ sublevelArc k R r := by
    rintro ω hω
    rw [mem_iUnion₂] at hω
    rcases hω with ⟨q, hq, hωq⟩
    exact hsub q hq hωq
  rw [pairMass_eq_setLIntegral hk hR hν_fin]
  have hq_lo : ∀ q ∈ S_q,
      ENNReal.ofReal ((((2 : ℝ) ^ m)⁻¹) ^ 2) ≤
        ∫⁻ ω in cantorArc k θ m q, ν (Metric.closedBall ω r ∩ sublevelArc k R r) ∂ν := by
    intro q hq
    have hq_lt : q < 2 ^ m := Finset.mem_range.mp (hSq hq)
    have hm_ge := cantorArc_measure_ge hk hθ0 hθ1 hm hq_lt
    have hpw : ∀ ω ∈ cantorArc k θ m q,
        ν (cantorArc k θ m q) ≤ ν (Metric.closedBall ω r ∩ sublevelArc k R r) := fun ω hω ↦
      measure_mono fun ω' hω' ↦
        ⟨Metric.mem_closedBall.mpr
          (by rw [dist_comm, dist_eq_norm]; exact (cantorArc_dist_le hk hω hω').trans hdiam),
          hsub q hq hω'⟩
    calc ENNReal.ofReal ((((2 : ℝ) ^ m)⁻¹) ^ 2)
        = ENNReal.ofReal (((2 : ℝ) ^ m)⁻¹) * ENNReal.ofReal (((2 : ℝ) ^ m)⁻¹) := by
          rw [sq, ENNReal.ofReal_mul (by positivity)]
      _ ≤ ν (cantorArc k θ m q) * ν (cantorArc k θ m q) :=
          mul_le_mul hm_ge hm_ge bot_le bot_le
      _ = ∫⁻ _ω in cantorArc k θ m q, ν (cantorArc k θ m q) ∂ν := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ ω in cantorArc k θ m q, ν (Metric.closedBall ω r ∩ sublevelArc k R r) ∂ν :=
          setLIntegral_mono' (measurableSet_cantorArc hk m q) hpw
  calc ENNReal.ofReal ((S_q.card : ℝ) * (((2 : ℝ) ^ m)⁻¹) ^ 2)
      = ∑ _q ∈ S_q, ENNReal.ofReal ((((2 : ℝ) ^ m)⁻¹) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ ∑ q ∈ S_q, ∫⁻ ω in cantorArc k θ m q,
          ν (Metric.closedBall ω r ∩ sublevelArc k R r) ∂ν := Finset.sum_le_sum hq_lo
    _ = ∫⁻ ω in ⋃ q ∈ S_q, cantorArc k θ m q,
          ν (Metric.closedBall ω r ∩ sublevelArc k R r) ∂ν :=
        (lintegral_biUnion_finset hdisj (fun q _ ↦ measurableSet_cantorArc hk m q) _).symm
    _ ≤ ∫⁻ ω in sublevelArc k R r, ν (Metric.closedBall ω r ∩ sublevelArc k R r) ∂ν :=
        lintegral_mono_set hsub_u


end Papers.arxiv_2609_20643
