module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Poland, Gordon Rogelberg, "Maximally
   heavy dynamics in the causal diamond", arXiv:2603.28853 (v1),
   https://arxiv.org/abs/2603.28853v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_28853.ClassicalMeasures
public import Papers.arxiv_2603_28853.ClassicalMoments
public import Papers.arxiv_2603_28853.Defs
public import Papers.arxiv_2603_28853.GFF
public import Papers.arxiv_2603_28853.GFFLimits
public import Papers.arxiv_2603_28853.LocalMatching

import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Real
import TauCeti.MeasureTheory.Measure.Dirac

/-!
# Quasi-Local "Fragmenton" GFF Heavying Limits

Formalizes Section 4.1.1 ("Quasi-local 'fragmentons'", `\label{fragmentons}`,
`main.tex:1427-1459`) of Poland and Rogelberg, `arXiv:2603.28853v1`, under standard Lean axioms.

## Main declarations

- `gffFragmentonThreshold`, `gffFragmentonM`, `gffFragmentonL`, `gffFragmentonDeltaPhi`,
  `gffFragmentonHeavying`: fragmenton parameter sequence $M_n \to \infty$,
  $L_n = \lfloor M_n^{1 - \alpha_c} / \kappa \rfloor \ge 1$,
  $\Delta_{\phi, n} = \kappa M_n^{\alpha_c}$, and the resulting `HeavyingSequence` with total
  dimension $\Delta_n = L_n \Delta_{\phi, n} \sim M_n$.
- `gffFragmenton_rescaledMeasure_tendsto`, `gffFragmenton_nuGFFFixedL_tendsto`: weak
  convergence of the rescaled OPE measures and fixed-$L$ measures $\nu^{(L_n)}$ to
  `nuZero` $= \delta_{(1/\sqrt{2}, 1/\sqrt{2})}$.
- `gffFragmenton_hasSuperExpTightness_of_gt`,
  `gffFragmenton_alphaLocalFreeEnergyReg_tendsto_of_gt`: super-exponential tightness `$(\star)$`
  at every speed $\beta \in (\alpha_c, 1)$ outside $\mathrm{supp}(\nu^{(0)})$ and the resulting
  coherent-state rate function matching for all $\alpha \in (\alpha_c, 1)$.
- `gffFragmenton_alphaLocalFreeEnergy_tendsto_of_lt`,
  `gffFragmenton_alphaLocalFreeEnergy_tendsto_critical`,
  `gffFragmenton_alphaLocalFreeEnergy_tendsto_of_gt_lt_one`,
  `gffFragmenton_alphaLocalFreeEnergy_tendsto_one`,
  `gffFragmenton_alphaLocalFreeEnergy_tendsto_of_gt`,
  `gffFragmenton_alphaLocalFreeEnergy_tendsto`: three-regime $\alpha$-local rate function limit on
  all of $\mathbb{R}^2$ for $\alpha \in [0, 1]$ (`main.tex:1451-1458`).

## Source correspondence

- `\label{fragmentons}` (Sec. 4.1.1, `main.tex:1427-1459`): `gffFragmentonM`, `gffFragmentonL`,
  `gffFragmentonDeltaPhi`, `gffFragmentonHeavying`, `gffFragmenton_rescaledMeasure_tendsto`,
  `gffFragmenton_nuGFFFixedL_tendsto`, `gffFragmenton_hasSuperExpTightness_of_gt`,
  `gffFragmenton_alphaLocalFreeEnergyReg_tendsto_of_gt`,
  `gffFragmenton_alphaLocalFreeEnergy_tendsto_of_lt`,
  `gffFragmenton_alphaLocalFreeEnergy_tendsto_critical`,
  `gffFragmenton_alphaLocalFreeEnergy_tendsto_of_gt_lt_one`,
  `gffFragmenton_alphaLocalFreeEnergy_tendsto_one`,
  `gffFragmenton_alphaLocalFreeEnergy_tendsto`.
-/

public section

namespace Papers.arxiv_2603_28853

open BoundedContinuousFunction Complex Filter Function MeasureTheory Set TopologicalSpace Topology
open scoped Real InnerProductSpace ENNReal

/-! ### 1. Fragmenton parameter sequence and genuine `HeavyingSequence` -/

/-- Explicit base scale $M_0(\alpha_c, \kappa) \ge 1$ guaranteeing $M_n^{1 - \alpha_c} / \kappa
\ge 4$ and strict monotonicity of $\Delta_n = L_n \Delta_{\phi, n}$. -/
noncomputable def gffFragmentonThreshold (αc κ : ℝ) : ℝ :=
  max 1 ((4 * κ) ^ (1 / (1 - αc)))

theorem gffFragmentonThreshold_def (αc κ : ℝ) :
    gffFragmentonThreshold αc κ = max 1 ((4 * κ) ^ (1 / (1 - αc))) := by rfl

theorem one_le_gffFragmentonThreshold (αc κ : ℝ) : 1 ≤ gffFragmentonThreshold αc κ :=
  le_max_left _ _

theorem gffFragmentonThreshold_pos (αc κ : ℝ) : 0 < gffFragmentonThreshold αc κ :=
  lt_of_lt_of_le zero_lt_one (one_le_gffFragmentonThreshold αc κ)

/-- Fragmenton total mass scale $M_n = M_0(\alpha_c, \kappa) (n + 1)$. -/
noncomputable def gffFragmentonM (αc κ : ℝ) (n : ℕ) : ℝ :=
  gffFragmentonThreshold αc κ * ((n + 1 : ℕ) : ℝ)

theorem gffFragmentonM_def (αc κ : ℝ) (n : ℕ) :
    gffFragmentonM αc κ n = gffFragmentonThreshold αc κ * ((n + 1 : ℕ) : ℝ) := by rfl

theorem gffFragmentonM_pos (αc κ : ℝ) (n : ℕ) : 0 < gffFragmentonM αc κ n :=
  mul_pos (gffFragmentonThreshold_pos αc κ) (by positivity)

theorem gffFragmentonM_strictMono (αc κ : ℝ) : StrictMono (gffFragmentonM αc κ) :=
  fun _ _ h ↦ mul_lt_mul_of_pos_left (Nat.cast_lt.mpr (Nat.succ_lt_succ h))
    (gffFragmentonThreshold_pos αc κ)

theorem gffFragmentonM_tendsto (αc κ : ℝ) : Tendsto (gffFragmentonM αc κ) atTop atTop :=
  (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).const_mul_atTop
    (gffFragmentonThreshold_pos αc κ)

/-- Fragmenton particle multiplicity $L_n = \lfloor M_n^{1 - \alpha_c} / \kappa \rfloor$. -/
noncomputable def gffFragmentonL (αc κ : ℝ) (n : ℕ) : ℕ :=
  Nat.floor (gffFragmentonM αc κ n ^ (1 - αc) / κ)

theorem gffFragmentonL_def (αc κ : ℝ) (n : ℕ) :
    gffFragmentonL αc κ n = Nat.floor (gffFragmentonM αc κ n ^ (1 - αc) / κ) := by rfl

/-- Fragmenton constituent dimension $\Delta_{\phi, n} = \kappa M_n^{\alpha_c}$. -/
noncomputable def gffFragmentonDeltaPhi (αc κ : ℝ) (n : ℕ) : ℝ :=
  κ * gffFragmentonM αc κ n ^ αc

theorem gffFragmentonDeltaPhi_def (αc κ : ℝ) (n : ℕ) :
    gffFragmentonDeltaPhi αc κ n = κ * gffFragmentonM αc κ n ^ αc := by rfl

theorem gffFragmentonDeltaPhi_pos {αc κ : ℝ} (hκ : 0 < κ) (n : ℕ) :
    0 < gffFragmentonDeltaPhi αc κ n :=
  mul_pos hκ (Real.rpow_pos_of_pos (gffFragmentonM_pos αc κ n) αc)

theorem gffFragmentonDeltaPhi_strictMono {αc κ : ℝ} (hαc : αc ∈ Set.Ioo 0 1) (hκ : 0 < κ) :
    StrictMono (gffFragmentonDeltaPhi αc κ) := fun m _ hmn ↦
  mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (gffFragmentonM_pos αc κ m).le
    (gffFragmentonM_strictMono αc κ hmn) hαc.1) hκ

theorem gffFragmentonDeltaPhi_tendsto {αc κ : ℝ} (hαc : αc ∈ Set.Ioo 0 1) (hκ : 0 < κ) :
    Tendsto (gffFragmentonDeltaPhi αc κ) atTop atTop :=
  ((tendsto_rpow_atTop hαc.1).comp (gffFragmentonM_tendsto αc κ)).const_mul_atTop hκ

private lemma four_le_gffFragmentonRatio {αc κ : ℝ} (hαc : αc ∈ Set.Ioo 0 1) (hκ : 0 < κ)
    (n : ℕ) : 4 ≤ gffFragmentonM αc κ n ^ (1 - αc) / κ := by
  have h1m : 0 < 1 - αc := sub_pos.mpr hαc.2
  have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hM_ge : (4 * κ) ^ (1 / (1 - αc)) ≤ gffFragmentonM αc κ n :=
    (le_max_right (1 : ℝ) _).trans
      (le_mul_of_one_le_right (gffFragmentonThreshold_pos αc κ).le hn1)
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hM_ge h1m.le
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1m.ne', Real.rpow_one] at hpow
  exact (le_div_iff₀ hκ).mpr hpow

theorem four_le_gffFragmentonL {αc κ : ℝ} (hαc : αc ∈ Set.Ioo 0 1) (hκ : 0 < κ) (n : ℕ) :
    4 ≤ gffFragmentonL αc κ n :=
  Nat.le_floor (by push_cast; exact four_le_gffFragmentonRatio hαc hκ n)

theorem one_le_gffFragmentonL {αc κ : ℝ} (hαc : αc ∈ Set.Ioo 0 1) (hκ : 0 < κ) (n : ℕ) :
    1 ≤ gffFragmentonL αc κ n :=
  le_trans (by norm_num) (four_le_gffFragmentonL hαc hκ n)

theorem gffFragmentonL_mono {αc κ : ℝ} (hαc : αc ∈ Set.Ioo 0 1) (hκ : 0 < κ) :
    Monotone (gffFragmentonL αc κ) := fun m _ hmn ↦
  Nat.floor_mono (div_le_div_of_nonneg_right (Real.rpow_le_rpow (gffFragmentonM_pos αc κ m).le
    ((gffFragmentonM_strictMono αc κ).monotone hmn) (sub_pos.mpr hαc.2).le) hκ.le)

theorem gffFragmentonL_le_ratio {αc κ : ℝ} (hκ : 0 < κ) (n : ℕ) :
    (gffFragmentonL αc κ n : ℝ) ≤ gffFragmentonM αc κ n ^ (1 - αc) / κ :=
  Nat.floor_le (div_nonneg (Real.rpow_nonneg (gffFragmentonM_pos αc κ n).le _) hκ.le)

theorem ratio_sub_one_lt_gffFragmentonL {αc κ : ℝ} (n : ℕ) :
    gffFragmentonM αc κ n ^ (1 - αc) / κ - 1 < (gffFragmentonL αc κ n : ℝ) :=
  Nat.sub_one_lt_floor _

theorem gffFragmentonL_real_ge_half_ratio {αc κ : ℝ} (hαc : αc ∈ Set.Ioo 0 1) (hκ : 0 < κ)
    (n : ℕ) : gffFragmentonM αc κ n ^ (1 - αc) / (2 * κ) ≤ (gffFragmentonL αc κ n : ℝ) := by
  have h1 := four_le_gffFragmentonRatio hαc hκ n
  have h2 := ratio_sub_one_lt_gffFragmentonL (αc := αc) (κ := κ) n
  rw [show gffFragmentonM αc κ n ^ (1 - αc) / (2 * κ) =
    (gffFragmentonM αc κ n ^ (1 - αc) / κ) / 2 by ring]
  linarith

theorem gffFragmentonL_tendsto {αc κ : ℝ} (hαc : αc ∈ Set.Ioo 0 1) (hκ : 0 < κ) :
    Tendsto (fun n ↦ (gffFragmentonL αc κ n : ℝ)) atTop atTop :=
  tendsto_atTop_mono (fun n ↦ gffFragmentonL_real_ge_half_ratio hαc hκ n)
    (((tendsto_rpow_atTop (sub_pos.mpr hαc.2)).comp (gffFragmentonM_tendsto αc κ)).atTop_div_const
      (by positivity))

theorem gffFragmenton_dim_bounds {αc κ : ℝ} (_hαc : αc ∈ Set.Ioo 0 1) (hκ : 0 < κ) (n : ℕ) :
    gffFragmentonM αc κ n - gffFragmentonDeltaPhi αc κ n <
        (gffFragmentonL αc κ n : ℝ) * gffFragmentonDeltaPhi αc κ n ∧
      (gffFragmentonL αc κ n : ℝ) * gffFragmentonDeltaPhi αc κ n ≤ gffFragmentonM αc κ n := by
  have hM := gffFragmentonM_pos αc κ n
  have hΔ := gffFragmentonDeltaPhi_pos (αc := αc) hκ n
  have hprod : (gffFragmentonM αc κ n ^ (1 - αc) / κ) * gffFragmentonDeltaPhi αc κ n =
      gffFragmentonM αc κ n := by
    rw [gffFragmentonDeltaPhi_def, show gffFragmentonM αc κ n ^ (1 - αc) / κ *
        (κ * gffFragmentonM αc κ n ^ αc) =
      gffFragmentonM αc κ n ^ (1 - αc) * gffFragmentonM αc κ n ^ αc by field_simp [hκ.ne'],
      ← Real.rpow_add hM, sub_add_cancel, Real.rpow_one]
  refine ⟨?_, (mul_le_mul_of_nonneg_right (gffFragmentonL_le_ratio hκ n) hΔ.le).trans_eq hprod⟩
  have hlt := mul_lt_mul_of_pos_right (ratio_sub_one_lt_gffFragmentonL (αc := αc) (κ := κ) n) hΔ
  rwa [sub_mul, one_mul, hprod] at hlt

theorem gffFragmenton_dim_ge_half_M {αc κ : ℝ} (hαc : αc ∈ Set.Ioo 0 1) (hκ : 0 < κ) (n : ℕ) :
    gffFragmentonM αc κ n / 2 ≤ (gffFragmentonL αc κ n : ℝ) * gffFragmentonDeltaPhi αc κ n := by
  have hM := gffFragmentonM_pos αc κ n
  have hΔ := gffFragmentonDeltaPhi_pos (αc := αc) hκ n
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (gffFragmentonL_real_ge_half_ratio hαc hκ n) hΔ.le)
  rw [gffFragmentonDeltaPhi_def, show gffFragmentonM αc κ n ^ (1 - αc) / (2 * κ) *
      (κ * gffFragmentonM αc κ n ^ αc) =
    (gffFragmentonM αc κ n ^ (1 - αc) * gffFragmentonM αc κ n ^ αc) / 2 by
      field_simp [hκ.ne'], ← Real.rpow_add hM, sub_add_cancel, Real.rpow_one]

/-- Fragmenton `HeavyingSequence` at parameters $\alpha_c \in (0, 1)$ and $\kappa > 0$,
realized by `gffCrossingCorrelator (L n) _ (Δφ n) _` with total scaling dimension
$\Delta_n = L_n \Delta_{\phi, n}$. -/
@[expose] noncomputable def gffFragmentonHeavying {αc κ : ℝ} (hαc : αc ∈ Set.Ioo 0 1)
    (hκ : 0 < κ) : HeavyingSequence where
  dim n := (gffFragmentonL αc κ n : ℝ) * gffFragmentonDeltaPhi αc κ n
  dim_mono _ _ h := mul_le_mul (Nat.cast_le.mpr (gffFragmentonL_mono hαc hκ h))
    ((gffFragmentonDeltaPhi_strictMono hαc hκ).monotone h)
    (gffFragmentonDeltaPhi_pos hκ _).le (Nat.cast_nonneg _)
  dim_tendsto := tendsto_atTop_mono (gffFragmenton_dim_ge_half_M hαc hκ)
    ((gffFragmentonM_tendsto αc κ).atTop_div_const two_pos)
  corr n := gffCrossingCorrelator (gffFragmentonL αc κ n) (one_le_gffFragmentonL hαc hκ n)
    (gffFragmentonDeltaPhi αc κ n) (gffFragmentonDeltaPhi_pos hκ n)

@[simp] theorem gffFragmentonHeavying_dim {αc κ : ℝ} (hαc : αc ∈ Set.Ioo 0 1) (hκ : 0 < κ)
    (n : ℕ) : (gffFragmentonHeavying hαc hκ).dim n =
      (gffFragmentonL αc κ n : ℝ) * gffFragmentonDeltaPhi αc κ n := by rfl

@[simp] theorem gffFragmentonHeavying_corr {αc κ : ℝ} (hαc : αc ∈ Set.Ioo 0 1) (hκ : 0 < κ)
    (n : ℕ) : (gffFragmentonHeavying hαc hκ).corr n =
      gffCrossingCorrelator (gffFragmentonL αc κ n) (one_le_gffFragmentonL hαc hκ n)
        (gffFragmentonDeltaPhi αc κ n) (gffFragmentonDeltaPhi_pos hκ n) := by rfl

theorem gffFragmentonHeavying_dim_div_M_tendsto {αc κ : ℝ} (hαc : αc ∈ Set.Ioo 0 1)
    (hκ : 0 < κ) : Tendsto (fun n ↦ (gffFragmentonHeavying hαc hκ).dim n /
      gffFragmentonM αc κ n) atTop (𝓝 1) := by
  have hlo : Tendsto (fun n ↦ 1 - gffFragmentonDeltaPhi αc κ n / gffFragmentonM αc κ n)
      atTop (𝓝 1) := by
    have hpow : Tendsto (fun n ↦ κ * gffFragmentonM αc κ n ^ (αc - 1)) atTop (𝓝 0) := by
      simpa only [mul_zero] using ((tendsto_rpow_neg_atTop (sub_pos.mpr hαc.2)).comp
        (gffFragmentonM_tendsto αc κ)).congr (fun n ↦ by simp [neg_sub]) |>.const_mul κ
    have hsub := tendsto_const_nhds (x := (1 : ℝ)) |>.sub hpow
    rw [sub_zero] at hsub
    refine hsub.congr fun n ↦ ?_
    rw [gffFragmentonDeltaPhi_def, mul_div_assoc,
      ← Real.rpow_sub_one (gffFragmentonM_pos αc κ n).ne']
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_ <;>
    filter_upwards with n
  · have hM := gffFragmentonM_pos αc κ n
    have hdiv := (div_lt_div_iff_of_pos_right hM).mpr (gffFragmenton_dim_bounds hαc hκ n).1
    rw [sub_div, div_self hM.ne'] at hdiv; exact hdiv.le
  · exact (div_le_one (gffFragmentonM_pos αc κ n)).mpr (gffFragmenton_dim_bounds hαc hκ n).2

/-! ### 2. Weak convergence to $\nu^{(0)}$ and super-exponential tightness for $\beta > \alpha_c$ -/

private lemma gffFragmenton_tail_exp_le {αc κ : ℝ} (hαc : αc ∈ Set.Ioo 0 1) (hκ : 0 < κ)
    {δ : ℝ} (hδ : 0 < δ) : ∃ (N₀ : ℕ) (c : ℝ), 0 < c ∧ ∀ n ≥ N₀,
      ((gffFragmentonL αc κ n : ℝ) * (gffFragmentonDeltaPhi αc κ n /
        (gffFragmentonDeltaPhi αc κ n + 1)) * (min 1 δ) ^ 2 / 32) ≥
      c * gffFragmentonM αc κ n ^ (1 - αc) := by
  obtain ⟨N₀, hN₀⟩ := Eventually.exists_forall_of_atTop
    ((gffFragmentonDeltaPhi_tendsto hαc hκ).eventually_ge_atTop 1)
  set c : ℝ := (min 1 δ) ^ 2 / (128 * κ)
  refine ⟨N₀, c, by positivity, fun n hn ↦ ?_⟩
  have hΔ_ge : 1 ≤ gffFragmentonDeltaPhi αc κ n := hN₀ n hn
  have hfrac : (1 / 2 : ℝ) ≤ gffFragmentonDeltaPhi αc κ n / (gffFragmentonDeltaPhi αc κ n + 1) := by
    rw [div_le_div_iff₀ two_pos (by linarith)]; linarith
  have hL := gffFragmentonL_real_ge_half_ratio hαc hκ n
  have hd_nn : 0 ≤ (min 1 δ) ^ 2 := sq_nonneg _
  calc c * gffFragmentonM αc κ n ^ (1 - αc)
      = (gffFragmentonM αc κ n ^ (1 - αc) / (2 * κ)) * (1 / 2) * (min 1 δ) ^ 2 / 32 := by
        dsimp [c]; field_simp [hκ.ne']; ring
    _ ≤ (gffFragmentonL αc κ n : ℝ) *
          (gffFragmentonDeltaPhi αc κ n / (gffFragmentonDeltaPhi αc κ n + 1)) *
          (min 1 δ) ^ 2 / 32 := by gcongr

private lemma gffFragmenton_four_mul_L_add_one_sq_le {αc κ : ℝ} (hαc : αc ∈ Set.Ioo 0 1)
    (hκ : 0 < κ) (n : ℕ) :
    4 * ((gffFragmentonL αc κ n : ℝ) + 1) ^ 2 ≤
      (16 / κ ^ 2) * (gffFragmentonM αc κ n ^ (1 - αc)) ^ 2 := by
  have hL1 : (1 : ℝ) ≤ (gffFragmentonL αc κ n : ℝ) := by
    exact_mod_cast one_le_gffFragmentonL hαc hκ n
  have hL_le := gffFragmentonL_le_ratio (αc := αc) hκ n
  calc 4 * ((gffFragmentonL αc κ n : ℝ) + 1) ^ 2
      ≤ 4 * (2 * (gffFragmentonL αc κ n : ℝ)) ^ 2 := by gcongr; linarith
    _ = 16 * (gffFragmentonL αc κ n : ℝ) ^ 2 := by ring
    _ ≤ 16 * (gffFragmentonM αc κ n ^ (1 - αc) / κ) ^ 2 := by gcongr
    _ = (16 / κ ^ 2) * (gffFragmentonM αc κ n ^ (1 - αc)) ^ 2 := by ring

private lemma tendsto_log_M_rpow_div (αc κ : ℝ) {γ : ℝ} (hγ : 0 < γ) (A : ℝ) (hA : 0 < A) :
    Tendsto (fun n ↦ Real.log (A * (gffFragmentonM αc κ n ^ (1 - αc)) ^ 2) /
      (gffFragmentonM αc κ n / 2) ^ γ) atTop (𝓝 0) := by
  have hM_atTop := gffFragmentonM_tendsto αc κ
  have h0 := (isLittleO_log_rpow_atTop hγ).tendsto_div_nhds_zero.comp hM_atTop
  have ht1 : Tendsto (fun n ↦ (2 * (1 - αc) * Real.log (gffFragmentonM αc κ n)) /
      (gffFragmentonM αc κ n / 2) ^ γ) atTop (𝓝 0) := by
    have hm := h0.const_mul (2 * (1 - αc) * (2 : ℝ) ^ γ)
    rw [mul_zero] at hm
    refine hm.congr' ?_
    filter_upwards [hM_atTop.eventually_gt_atTop 0] with n hMn
    dsimp [Function.comp_apply]
    rw [Real.div_rpow hMn.le zero_le_two]
    field_simp [(Real.rpow_pos_of_pos hMn γ).ne']
  have ht2 : Tendsto (fun n ↦ Real.log A / (gffFragmentonM αc κ n / 2) ^ γ) atTop (𝓝 0) := by
    have hm := (tendsto_const_nhds (x := Real.log A * (2 : ℝ) ^ γ)).mul
      ((tendsto_rpow_neg_atTop hγ).comp hM_atTop)
    rw [mul_zero] at hm
    refine hm.congr' ?_
    filter_upwards [hM_atTop.eventually_gt_atTop 0] with n hMn
    dsimp [Function.comp_apply]
    rw [Real.div_rpow hMn.le zero_le_two, Real.rpow_neg hMn.le]
    field_simp [(Real.rpow_pos_of_pos hMn γ).ne']
  have hsum := ht1.add ht2
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [hM_atTop.eventually_gt_atTop 0] with n hMn
  rw [← add_div, Real.log_mul hA.ne' (by positivity), Real.log_pow, Nat.cast_ofNat,
    Real.log_rpow hMn]
  ring

private lemma gffFragmenton_tail_prob_le {αc κ c : ℝ} (hαc : αc ∈ Set.Ioo 0 1) (hκ : 0 < κ)
    {δ : ℝ} (hδ : 0 < δ) {n : ℕ}
    (hrate : ((gffFragmentonL αc κ n : ℝ) * (gffFragmentonDeltaPhi αc κ n /
        (gffFragmentonDeltaPhi αc κ n + 1)) * (min 1 δ) ^ 2 / 32) ≥
      c * gffFragmentonM αc κ n ^ (1 - αc)) :
    (((gffFragmentonHeavying hαc hκ).corr n).rescaledMeasure : Measure R2).real
        {η : R2 | δ ≤ dist η (vec2 (1 / √2) (1 / √2))} ≤
      4 * ((gffFragmentonL αc κ n : ℝ) + 1) ^ 2 *
        Real.exp (-c * gffFragmentonM αc κ n ^ (1 - αc)) := by
  have htail := gffCrossingCorrelator_rescaledMeasure_tail_le (gffFragmentonL αc κ n)
    (one_le_gffFragmentonL hαc hκ n) (gffFragmentonDeltaPhi_pos (αc := αc) hκ n) hδ
  have hexp : Real.exp (-((gffFragmentonL αc κ n : ℝ) *
      (gffFragmentonDeltaPhi αc κ n / (gffFragmentonDeltaPhi αc κ n + 1)) * (min 1 δ) ^ 2 / 32)) ≤
      Real.exp (-c * gffFragmentonM αc κ n ^ (1 - αc)) :=
    Real.exp_le_exp.mpr (by linarith)
  exact htail.trans (mul_le_mul_of_nonneg_left hexp (by positivity))

/-- Weak convergence of the fragmenton rescaled OPE measures to the Type 0 Dirac measure
`nuZero` $= \delta_{(1/\sqrt{2}, 1/\sqrt{2})}$ (`main.tex:1433`). -/
theorem gffFragmenton_rescaledMeasure_tendsto {αc κ : ℝ} (hαc : αc ∈ Set.Ioo 0 1) (hκ : 0 < κ) :
    Tendsto (fun n ↦ ((gffFragmentonHeavying hαc hκ).corr n).rescaledMeasure)
      atTop (𝓝 nuZero) := by
  refine tendsto_nuZero_of_tail_tendsto fun {δ} hδ ↦ ?_
  obtain ⟨N₀, c, hc, hrate⟩ := gffFragmenton_tail_exp_le hαc hκ hδ
  have hM_atTop : Tendsto (fun n ↦ gffFragmentonM αc κ n ^ (1 - αc)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hαc.2)).comp (gffFragmentonM_tendsto αc κ)
  have hpoly : Tendsto (fun n ↦ (16 / κ ^ 2) * (gffFragmentonM αc κ n ^ (1 - αc)) ^ 2 *
      Real.exp (-c * gffFragmentonM αc κ n ^ (1 - αc))) atTop (𝓝 0) := by
    have h0 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
      (hM_atTop.const_mul_atTop hc)).const_mul ((16 / κ ^ 2) / c ^ 2)
    rw [mul_zero] at h0
    refine h0.congr fun n ↦ ?_
    dsimp [Function.comp_apply]; field_simp [hc.ne', hκ.ne']
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hpoly
  filter_upwards [eventually_ge_atTop N₀] with n hn
  exact (gffFragmenton_tail_prob_le hαc hκ hδ (hrate n hn)).trans
    (mul_le_mul_of_nonneg_right (gffFragmenton_four_mul_L_add_one_sq_le hαc hκ n)
      (Real.exp_pos _).le)

private lemma nuZero_support :
    (nuZero : Measure R2).support = {vec2 (1 / Real.sqrt 2) (1 / Real.sqrt 2)} := by
  have hdirac : (nuZero : Measure R2) = Measure.dirac (vec2 (1 / Real.sqrt 2) (1 / Real.sqrt 2)) :=
    by ext s hs; rw [nuZero_def, diracProba_toMeasure_apply' _ hs, Measure.dirac_apply' _ hs]
  rw [hdirac, Measure.support_dirac, closure_singleton]

private lemma convexHull_nuZero_support :
    convexHull ℝ (nuZero : Measure R2).support = {vec2 (1 / Real.sqrt 2) (1 / Real.sqrt 2)} := by
  rw [nuZero_support, convexHull_singleton]

/-- Super-exponential tightness `$(\star)$` holds for the fragmenton sequence at every speed
$\beta \in (\alpha_c, 1)$ (`main.tex:1437-1443`). -/
theorem gffFragmenton_hasSuperExpTightness_of_gt {αc κ β : ℝ} (hαc : αc ∈ Set.Ioo 0 1)
    (hκ : 0 < κ) (hβ : β ∈ Set.Ioo αc 1) :
    HasSuperExpTightness (gffFragmentonHeavying hαc hκ) (nuZero : Measure R2).support β := by
  rw [hasSuperExpTightness_def]; intro δ hδ
  obtain ⟨N₀, c, hc, hrate⟩ := gffFragmenton_tail_exp_le hαc hκ hδ
  rw [EReal.tendsto_nhds_bot_iff_real]; intro B
  have hexp_atTop : Tendsto (fun n ↦ gffFragmentonM αc κ n ^ (β - αc)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hβ.1)).comp (gffFragmentonM_tendsto αc κ)
  have h1mβ : 0 < 1 - β := sub_pos.mpr hβ.2
  have hlog_div : Tendsto (fun n ↦ Real.log (4 * ((gffFragmentonL αc κ n : ℝ) + 1) ^ 2) /
      ((gffFragmentonHeavying hαc hκ).dim n ^ (1 - β))) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ ?_) (fun n ↦ ?_)
      (tendsto_log_M_rpow_div αc κ h1mβ (16 / κ ^ 2) (by positivity))
    · have hL1 : (1 : ℝ) ≤ (gffFragmentonL αc κ n : ℝ) := by
        exact_mod_cast one_le_gffFragmentonL hαc hκ n
      exact div_nonneg (Real.log_nonneg (by nlinarith))
        (Real.rpow_nonneg ((gffFragmentonHeavying hαc hκ).dim_pos n).le _)
    · have hL1 : (1 : ℝ) ≤ (gffFragmentonL αc κ n : ℝ) := by
        exact_mod_cast one_le_gffFragmentonL hαc hκ n
      have hdim_pos := (gffFragmentonHeavying hαc hκ).dim_pos n
      have hM_pos := gffFragmentonM_pos αc κ n
      have h1 : Real.log (4 * ((gffFragmentonL αc κ n : ℝ) + 1) ^ 2) ≤
          Real.log ((16 / κ ^ 2) * (gffFragmentonM αc κ n ^ (1 - αc)) ^ 2) :=
        Real.log_le_log (by positivity) (gffFragmenton_four_mul_L_add_one_sq_le hαc hκ n)
      have h2 : (gffFragmentonM αc κ n / 2) ^ (1 - β) ≤
          (gffFragmentonHeavying hαc hκ).dim n ^ (1 - β) :=
        Real.rpow_le_rpow (div_pos hM_pos two_pos).le
          (gffFragmenton_dim_ge_half_M hαc hκ n) h1mβ.le
      have hlog_nn : 0 ≤ Real.log ((16 / κ ^ 2) * (gffFragmentonM αc κ n ^ (1 - αc)) ^ 2) :=
        (Real.log_nonneg (by nlinarith)).trans h1
      gcongr
  filter_upwards [eventually_ge_atTop N₀, hlog_div.eventually (Iio_mem_nhds one_pos),
    hexp_atTop.eventually_gt_atTop ((1 - B) / c)] with n hn hlog1 hMgt
  set p := (((gffFragmentonHeavying hαc hκ).corr n).rescaledMeasure : Measure R2)
    {η | δ < Metric.infDist η (nuZero : Measure R2).support}
  by_cases hp0 : p = 0
  · simp only [hp0, ENNReal.log_zero, EReal.coe_mul_bot_of_pos
      (inv_pos.mpr (Real.rpow_pos_of_pos ((gffFragmentonHeavying hαc hκ).dim_pos n) _)),
      EReal.bot_lt_coe]
  have hp_top : p ≠ ∞ := measure_ne_top _ _
  have hp_le_real : p.toReal ≤
      4 * ((gffFragmentonL αc κ n : ℝ) + 1) ^ 2 *
        Real.exp (-c * gffFragmentonM αc κ n ^ (1 - αc)) := by
    have hset : {η : R2 | δ < Metric.infDist η (nuZero : Measure R2).support} ⊆
        {η : R2 | δ ≤ dist η (vec2 (1 / Real.sqrt 2) (1 / Real.sqrt 2))} := fun η hη ↦ by
      rw [mem_ofPred_eq, nuZero_support, Metric.infDist_singleton] at hη; exact hη.le
    exact (measureReal_mono hset).trans (gffFragmenton_tail_prob_le hαc hκ hδ (hrate n hn))
  rw [ENNReal.log_pos_real hp0 hp_top, ← EReal.coe_mul, EReal.coe_lt_coe_iff]
  have hlog_p : Real.log p.toReal ≤ Real.log (4 * ((gffFragmentonL αc κ n : ℝ) + 1) ^ 2) -
      c * gffFragmentonM αc κ n ^ (1 - αc) := by
    have hl := Real.log_le_log (ENNReal.toReal_pos hp0 hp_top) hp_le_real
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at hl; linarith
  have hdim_pos : 0 < (gffFragmentonHeavying hαc hκ).dim n :=
    (gffFragmentonHeavying hαc hκ).dim_pos n
  have hdim_rpow_pos : 0 < (gffFragmentonHeavying hαc hκ).dim n ^ (1 - β) :=
    Real.rpow_pos_of_pos hdim_pos _
  have hdiv_rpow : gffFragmentonM αc κ n ^ (β - αc) ≤ gffFragmentonM αc κ n ^ (1 - αc) /
      (gffFragmentonHeavying hαc hκ).dim n ^ (1 - β) := by
    have hMpos := gffFragmentonM_pos αc κ n
    calc gffFragmentonM αc κ n ^ (β - αc)
        = gffFragmentonM αc κ n ^ (1 - αc) / gffFragmentonM αc κ n ^ (1 - β) := by
          rw [← Real.rpow_sub hMpos]; congr 1; ring
      _ ≤ gffFragmentonM αc κ n ^ (1 - αc) /
            (gffFragmentonHeavying hαc hκ).dim n ^ (1 - β) :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg hMpos.le _) hdim_rpow_pos
            (Real.rpow_le_rpow hdim_pos.le (gffFragmenton_dim_bounds hαc hκ n).2 h1mβ.le)
  have hbound : ((gffFragmentonHeavying hαc hκ).dim n ^ (1 - β))⁻¹ * Real.log p.toReal ≤
      Real.log (4 * ((gffFragmentonL αc κ n : ℝ) + 1) ^ 2) /
        ((gffFragmentonHeavying hαc hκ).dim n ^ (1 - β)) -
        c * gffFragmentonM αc κ n ^ (β - αc) := by
    rw [inv_mul_eq_div]
    refine (div_le_div_of_nonneg_right hlog_p hdim_rpow_pos.le).trans ?_
    rw [sub_div]; gcongr; rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hdiv_rpow hc.le
  have hcM : 1 - B < c * gffFragmentonM αc κ n ^ (β - αc) := by
    simpa [mul_comm] using (div_lt_iff₀ hc).mp hMgt
  linarith

/-- Coherent-state rate function of `nuZero` is $\tilde{\lambda}_{\nu^{(0)}}(\boldsymbol{x}) =
\frac{x_0 + x_1}{2}$. -/
theorem coherentStateRateFn_nuZero (x : R2) :
    coherentStateRateFn nuZero x = (x 0 + x 1) / 2 := by
  rw [isClassicalMeasure_nuZero.coherentStateRateFn_eq_supportFunction,
    ProbabilityTheory.supportFunction_apply, nuZero_support, Set.image_singleton, csSup_singleton,
    inner_smul_left, r2_inner_eq, vec2_zero, vec2_one, conj_trivial]
  have h2ne : √2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  rw [show (√2)⁻¹ * (x 0 * (1 / √2) + x 1 * (1 / √2)) = (x 0 + x 1) / (√2 * √2) by
    field_simp [h2ne], Real.mul_self_sqrt two_pos.le]

/-- Local matching on $C(\mathbb{R}^2, \mathbb{R})$ for the fragmenton sequence in the
supercritical regime $\alpha \in (\alpha_c, 1)$ (`main.tex:1443, 1452`). -/
theorem gffFragmenton_alphaLocalFreeEnergyReg_tendsto_of_gt {αc κ α : ℝ}
    (hαc : αc ∈ Set.Ioo 0 1) (hκ : 0 < κ) (hα : α ∈ Set.Ioo αc 1) :
    Tendsto ((alphaLocalFreeEnergyReg α (gffFragmentonHeavying hαc hκ).dim).regulatedSeq
      (gffFragmentonHeavying hαc hκ).corr) atTop
      (𝓝 ⟨fun x : R2 ↦ (x 0 + x 1) / 2, by fun_prop⟩) := by
  set β : ℝ := (αc + α) / 2
  have hβ_gt : αc < β := by dsimp [β]; linarith [hα.1]
  have hβ_lt_α : β < α := by dsimp [β]; linarith [hα.1]
  have hβ_lt1 : β < 1 := hβ_lt_α.trans hα.2
  have htight : HasSuperExpTightness (gffFragmentonHeavying hαc hκ)
      (convexHull ℝ (nuZero : Measure R2).support) β := by
    rw [convexHull_nuZero_support, ← nuZero_support]
    exact gffFragmenton_hasSuperExpTightness_of_gt hαc hκ ⟨hβ_gt, hβ_lt1⟩
  have hmatch := (matching_local_rate_functions (gffFragmenton_rescaledMeasure_tendsto hαc hκ)
    ⟨hαc.1.trans hβ_gt, hβ_lt1⟩).mpr htight α ⟨hβ_lt_α.le, hα.2⟩
  exact hmatch.trans_eq (congrArg 𝓝 (ContinuousMap.ext coherentStateRateFn_nuZero))

/-! ### 3. Three-regime $\alpha$-local rate function limit on all of $\mathbb{R}^2$ -/

private lemma gffFragmenton_exact_error_tendsto {αc κ : ℝ} (hαc : αc ∈ Set.Ioo 0 1) (hκ : 0 < κ)
    {α : ℝ} (hα : α ∈ Set.Ico 0 1) :
    Tendsto (fun n ↦ (gffFragmentonHeavying hαc hκ).dim n ^ α *
      (2 * Real.log ((gffFragmentonL αc κ n : ℝ) + 1) / (gffFragmentonHeavying hαc hκ).dim n))
      atTop (𝓝 0) := by
  have hdim_pos : ∀ n, 0 < (gffFragmentonHeavying hαc hκ).dim n :=
    fun n ↦ (gffFragmentonHeavying hαc hκ).dim_pos n
  have h1mα : 0 < 1 - α := sub_pos.mpr hα.2
  have hlog_M : Tendsto (fun n ↦ 2 * Real.log ((2 / κ) * gffFragmentonM αc κ n ^ (1 - αc)) /
      (gffFragmentonM αc κ n / 2) ^ (1 - α)) atTop (𝓝 0) := by
    have ht := tendsto_log_M_rpow_div αc κ h1mα (4 / κ ^ 2) (by positivity)
    refine ht.congr' ?_
    filter_upwards [(gffFragmentonM_tendsto αc κ).eventually_gt_atTop 0] with n _
    rw [show (4 / κ ^ 2) * (gffFragmentonM αc κ n ^ (1 - αc)) ^ 2 =
      ((2 / κ) * gffFragmentonM αc κ n ^ (1 - αc)) ^ 2 by ring, Real.log_pow, Nat.cast_ofNat]
  refine squeeze_zero (fun n ↦ ?_) (fun n ↦ ?_) hlog_M
  · have hL1 : (1 : ℝ) ≤ (gffFragmentonL αc κ n : ℝ) := by
      exact_mod_cast one_le_gffFragmentonL hαc hκ n
    exact mul_nonneg (Real.rpow_nonneg (hdim_pos n).le _)
      (div_nonneg (mul_nonneg two_pos.le (Real.log_nonneg (by linarith))) (hdim_pos n).le)
  · have hL1 : (1 : ℝ) ≤ (gffFragmentonL αc κ n : ℝ) := by
      exact_mod_cast one_le_gffFragmentonL hαc hκ n
    have hL_le : (gffFragmentonL αc κ n : ℝ) + 1 ≤
        (2 / κ) * gffFragmentonM αc κ n ^ (1 - αc) := by
      have hr := gffFragmentonL_le_ratio (αc := αc) hκ n
      have hM1 : 1 ≤ gffFragmentonM αc κ n ^ (1 - αc) / κ :=
        le_trans (by norm_num) (four_le_gffFragmentonRatio hαc hκ n)
      rw [show (2 / κ) * gffFragmentonM αc κ n ^ (1 - αc) =
        2 * (gffFragmentonM αc κ n ^ (1 - αc) / κ) by ring]; linarith
    have heq : (gffFragmentonHeavying hαc hκ).dim n ^ α *
        (2 * Real.log ((gffFragmentonL αc κ n : ℝ) + 1) / (gffFragmentonHeavying hαc hκ).dim n) =
        2 * Real.log ((gffFragmentonL αc κ n : ℝ) + 1) /
          (gffFragmentonHeavying hαc hκ).dim n ^ (1 - α) := by
      set d := (gffFragmentonHeavying hαc hκ).dim n
      have hp : d ^ (1 - α) * d ^ α = d := by
        rw [← Real.rpow_add (hdim_pos n), sub_add_cancel, Real.rpow_one]
      have ha_pos : d ^ α ≠ 0 := (Real.rpow_pos_of_pos (hdim_pos n) α).ne'
      have h1_pos : d ^ (1 - α) ≠ 0 := (Real.rpow_pos_of_pos (hdim_pos n) _).ne'
      calc d ^ α * (2 * Real.log ((gffFragmentonL αc κ n : ℝ) + 1) / d)
          = d ^ α * (2 * Real.log ((gffFragmentonL αc κ n : ℝ) + 1) / (d ^ (1 - α) * d ^ α)) := by
              rw [hp]
        _ = 2 * Real.log ((gffFragmentonL αc κ n : ℝ) + 1) / d ^ (1 - α) := by
              field_simp [ha_pos, h1_pos]
    rw [heq]
    exact div_le_div₀ (mul_nonneg two_pos.le (Real.log_nonneg (by linarith)))
      (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hL_le) two_pos.le)
      (Real.rpow_pos_of_pos (div_pos (gffFragmentonM_pos αc κ n) two_pos) _)
      (Real.rpow_le_rpow (div_pos (gffFragmentonM_pos αc κ n) two_pos).le
        (gffFragmenton_dim_ge_half_M hαc hκ n) h1mα.le)

private lemma gffFragmenton_deltaPhi_div_dim_rpow_eq {αc κ : ℝ} (hαc : αc ∈ Set.Ioo 0 1)
    (hκ : 0 < κ) (α : ℝ) (n : ℕ) :
    gffFragmentonDeltaPhi αc κ n / (gffFragmentonHeavying hαc hκ).dim n ^ α =
      κ * (((gffFragmentonHeavying hαc hκ).dim n / gffFragmentonM αc κ n) ^ α)⁻¹ *
        gffFragmentonM αc κ n ^ (αc - α) := by
  have hM := gffFragmentonM_pos αc κ n
  have hd := (gffFragmentonHeavying hαc hκ).dim_pos n
  have hdim_eq : (gffFragmentonHeavying hαc hκ).dim n ^ α =
      ((gffFragmentonHeavying hαc hκ).dim n / gffFragmentonM αc κ n) ^ α *
        gffFragmentonM αc κ n ^ α := by
    rw [← Real.mul_rpow (div_pos hd hM).le hM.le, div_mul_cancel₀ _ hM.ne']
  have hpow : gffFragmentonM αc κ n ^ αc / gffFragmentonM αc κ n ^ α =
      gffFragmentonM αc κ n ^ (αc - α) := (Real.rpow_sub hM αc α).symm
  rw [hdim_eq, gffFragmentonDeltaPhi_def]
  calc κ * gffFragmentonM αc κ n ^ αc /
        (((gffFragmentonHeavying hαc hκ).dim n / gffFragmentonM αc κ n) ^ α *
          gffFragmentonM αc κ n ^ α)
      = κ * (((gffFragmentonHeavying hαc hκ).dim n / gffFragmentonM αc κ n) ^ α)⁻¹ *
          (gffFragmentonM αc κ n ^ αc / gffFragmentonM αc κ n ^ α) := by ring
    _ = _ := by rw [hpow]

private lemma gffFragmenton_dim_div_M_inv_rpow_tendsto {αc κ : ℝ} (hαc : αc ∈ Set.Ioo 0 1)
    (hκ : 0 < κ) (α : ℝ) :
    Tendsto (fun n ↦ κ * (((gffFragmentonHeavying hαc hκ).dim n / gffFragmentonM αc κ n) ^ α)⁻¹)
      atTop (𝓝 κ) := by
  have hpow := (gffFragmentonHeavying_dim_div_M_tendsto hαc hκ).rpow
    (tendsto_const_nhds (x := α)) (Or.inl one_ne_zero)
  rw [Real.one_rpow] at hpow
  simpa using (hpow.inv₀ one_ne_zero).const_mul κ

private lemma abs_gffExactRateFn_sub_max_le {Δφ : ℝ} (hΔφ : 0 < Δφ) (y : R2) :
    |gffExactRateFn Δφ y - max 0 (y 0 + y 1)| ≤ 2 * Real.log 3 / Δφ := by
  set M : ℝ := max 0 (y 0 + y 1)
  set Q : ℝ := (1 + (zOfX (y 0) * zOfX (y 1)) ^ (Δφ / 2) + Real.exp (Δφ * (y 0 + y 1) / 2)) /
    (2 + (2 : ℝ) ^ (-Δφ))
  have hQ_pos : 0 < Q := by have := zOfX_pos (y 0); have := zOfX_pos (y 1); positivity
  obtain ⟨hBg, hBl⟩ := gffExpMaxBounds (by positivity : 0 ≤ Δφ / 2) y
  rw [show Δφ / 2 * (y 0 + y 1) = Δφ * (y 0 + y 1) / 2 by ring,
    show Δφ / 2 * M = Δφ * M / 2 by ring] at hBg hBl
  have hD2 : 2 ≤ 2 + (2 : ℝ) ^ (-Δφ) := by linarith [Real.rpow_pos_of_pos two_pos (-Δφ)]
  have hD3 : 2 + (2 : ℝ) ^ (-Δφ) ≤ 3 := by
    linarith [Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith : -Δφ ≤ 0)]
  have hD_pos : 0 < 2 + (2 : ℝ) ^ (-Δφ) := by positivity
  have hlo : Real.exp (Δφ * M / 2) / 3 ≤ Q := by
    dsimp [Q]
    exact div_le_div₀ ((Real.exp_pos _).le.trans hBg) hBg hD_pos hD3
  have hhi : Q ≤ 3 * Real.exp (Δφ * M / 2) := by
    dsimp [Q]
    calc (1 + (zOfX (y 0) * zOfX (y 1)) ^ (Δφ / 2) + Real.exp (Δφ * (y 0 + y 1) / 2)) /
          (2 + (2 : ℝ) ^ (-Δφ))
        ≤ 3 * Real.exp (Δφ * M / 2) / 2 :=
          div_le_div₀ (by positivity) hBl two_pos hD2
      _ ≤ 3 * Real.exp (Δφ * M / 2) := half_le_self (by positivity)
  have hl1 : Δφ * M / 2 - Real.log 3 ≤ Real.log Q := by
    have h := (Real.log_le_log (by positivity) hlo).trans_eq'
      (by rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp])
    linarith
  have hl2 : Real.log Q ≤ Real.log 3 + Δφ * M / 2 := by
    have h := (Real.log_le_log hQ_pos hhi).trans_eq
      (by rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp])
    linarith
  have h1 := mul_le_mul_of_nonneg_left hl1 (div_nonneg two_pos.le hΔφ.le)
  have h2 := mul_le_mul_of_nonneg_left hl2 (div_nonneg two_pos.le hΔφ.le)
  rw [gffExactRateFn_def]; change |2 / Δφ * Real.log Q - M| ≤ 2 * Real.log 3 / Δφ
  rw [show 2 / Δφ * (Δφ * M / 2 - Real.log 3) = M - 2 * Real.log 3 / Δφ by
    field_simp [hΔφ.ne']] at h1
  rw [show 2 / Δφ * (Real.log 3 + Δφ * M / 2) = 2 * Real.log 3 / Δφ + M by
    field_simp [hΔφ.ne']] at h2
  rw [abs_le]; constructor <;> linarith

/-- Subcritical fragmenton $\alpha$-local rate function limit ($\alpha \in [0, \alpha_c)$):
$\lambda^{(M_*)}(\alpha; \boldsymbol{x}) = \max(0, x_0 + x_1)$ (`main.tex:1454`). -/
theorem gffFragmenton_alphaLocalFreeEnergy_tendsto_of_lt {αc κ α : ℝ}
    (hαc : αc ∈ Set.Ioo 0 1) (hκ : 0 < κ) (hα : α ∈ Set.Ico 0 αc) (x : R2) :
    Tendsto (fun n ↦ ((gffFragmentonHeavying hαc hκ).corr n).alphaLocalFreeEnergy α x)
      atTop (𝓝 (max 0 (x 0 + x 1))) := by
  have herr1 := gffFragmenton_exact_error_tendsto hαc hκ ⟨hα.1, hα.2.trans hαc.2⟩
  have hdiv_atTop : Tendsto (fun n ↦ gffFragmentonDeltaPhi αc κ n /
      (gffFragmentonHeavying hαc hκ).dim n ^ α) atTop atTop := by
    simp_rw [gffFragmenton_deltaPhi_div_dim_rpow_eq hαc hκ α]
    exact (gffFragmenton_dim_div_M_inv_rpow_tendsto hαc hκ α).pos_mul_atTop hκ
      ((tendsto_rpow_atTop (sub_pos.mpr hα.2)).comp (gffFragmentonM_tendsto αc κ))
  have herr2 : Tendsto (fun n ↦ 2 * Real.log 3 /
      (gffFragmentonDeltaPhi αc κ n / (gffFragmentonHeavying hαc hκ).dim n ^ α))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop hdiv_atTop
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa using herr1.add herr2)
  set Δ := (gffFragmentonHeavying hαc hκ).dim n
  set y : R2 := (Δ ^ α)⁻¹ • x
  have hΔα_pos : 0 < Δ ^ α := Real.rpow_pos_of_pos ((gffFragmentonHeavying hαc hκ).dim_pos n) α
  have hmax : Δ ^ α * max 0 (y 0 + y 1) = max 0 (x 0 + x 1) := by
    simp only [y, PiLp.smul_apply, smul_eq_mul, ← mul_add, mul_max_of_nonneg _ _ hΔα_pos.le,
      mul_zero, ← mul_assoc, mul_inv_cancel₀ hΔα_pos.ne', one_mul]
  have hb1 : |((gffFragmentonHeavying hαc hκ).corr n).alphaLocalFreeEnergy α x -
      Δ ^ α * gffExactRateFn (gffFragmentonDeltaPhi αc κ n) y| ≤
      Δ ^ α * (2 * Real.log ((gffFragmentonL αc κ n : ℝ) + 1) / Δ) := by
    rw [CrossingCorrelator.alphaLocalFreeEnergy_eq_rescale, ← mul_sub, abs_mul, abs_of_pos hΔα_pos]
    exact mul_le_mul_of_nonneg_left (abs_gffCrossingCorrelator_dynFreeEnergy_sub_exact_le
      (gffFragmentonL αc κ n) (one_le_gffFragmentonL hαc hκ n)
      (gffFragmentonDeltaPhi_pos hκ n) y) hΔα_pos.le
  have hb2 : |Δ ^ α * gffExactRateFn (gffFragmentonDeltaPhi αc κ n) y - max 0 (x 0 + x 1)| ≤
      2 * Real.log 3 / (gffFragmentonDeltaPhi αc κ n / Δ ^ α) := by
    rw [← hmax, ← mul_sub, abs_mul, abs_of_pos hΔα_pos,
      show 2 * Real.log 3 / (gffFragmentonDeltaPhi αc κ n / Δ ^ α) =
        Δ ^ α * (2 * Real.log 3 / gffFragmentonDeltaPhi αc κ n) by
        rw [div_div_eq_mul_div]; ring]
    exact mul_le_mul_of_nonneg_left
      (abs_gffExactRateFn_sub_max_le (gffFragmentonDeltaPhi_pos hκ n) y) hΔα_pos.le
  rw [Real.norm_eq_abs]; exact (abs_sub_le _ _ _).trans (add_le_add hb1 hb2)

private lemma tendsto_half_rpow_atTop_nhds_zero {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) :
    Tendsto (fun n ↦ (1 / 2 : ℝ) ^ f n) atTop (𝓝 0) := by
  have hlog : 0 < -Real.log (1 / 2 : ℝ) := neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num))
  have hatBot : Tendsto (fun n ↦ Real.log (1 / 2 : ℝ) * f n) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp (hf.const_mul_atTop hlog)).congr fun n ↦ by dsimp; ring
  exact (Real.tendsto_exp_atBot.comp hatBot).congr fun n ↦ by
    rw [Function.comp_apply, Real.rpow_def_of_pos (by norm_num), mul_comm]

/-- Critical fragmenton $\alpha$-local rate function limit ($\alpha = \alpha_c$):
$\lambda^{(M_*)}(\alpha_c; \boldsymbol{x}) = \frac{2}{\kappa}\log\left(\frac{1 +
e^{\kappa(x_0 + x_1)/2}}{2}\right)$ (`main.tex:1453`). -/
theorem gffFragmenton_alphaLocalFreeEnergy_tendsto_critical {αc κ : ℝ}
    (hαc : αc ∈ Set.Ioo 0 1) (hκ : 0 < κ) (x : R2) :
    Tendsto (fun n ↦ ((gffFragmentonHeavying hαc hκ).corr n).alphaLocalFreeEnergy αc x)
      atTop (𝓝 ((2 / κ) * Real.log ((1 + Real.exp (κ * (x 0 + x 1) / 2)) / 2))) := by
  set H := gffFragmentonHeavying hαc hκ
  set c : ℕ → ℝ := fun n ↦ gffFragmentonDeltaPhi αc κ n / H.dim n ^ αc
  set y : ℕ → R2 := fun n ↦ (H.dim n ^ αc)⁻¹ • x
  have herr := gffFragmenton_exact_error_tendsto hαc hκ ⟨hαc.1.le, hαc.2⟩
  have hmain : Tendsto (fun n ↦ H.dim n ^ αc * gffExactRateFn (gffFragmentonDeltaPhi αc κ n)
      (y n)) atTop (𝓝 ((2 / κ) * Real.log ((1 + Real.exp (κ * (x 0 + x 1) / 2)) / 2))) := by
    have hc_tend : Tendsto c atTop (𝓝 κ) := by
      have heq : c = fun n ↦ κ * ((H.dim n / gffFragmentonM αc κ n) ^ αc)⁻¹ := by
        ext n
        dsimp [c]
        rw [gffFragmenton_deltaPhi_div_dim_rpow_eq hαc hκ αc, sub_self, Real.rpow_zero, mul_one]
      rw [heq]; exact gffFragmenton_dim_div_M_inv_rpow_tendsto hαc hκ αc
    have hy_tend (i : Fin 2) : Tendsto (fun n ↦ y n i) atTop (𝓝 0) := by
      simpa [y, PiLp.smul_apply, smul_eq_mul] using
        (tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop hαc.1).comp H.dim_tendsto)).mul_const
          (x i)
    have hz_cont : Continuous zOfX := (funext zOfX_apply).symm ▸ Real.continuous_exp.div
      (continuous_const.add Real.continuous_exp) fun t ↦ (add_pos one_pos (Real.exp_pos t)).ne'
    have hz_prod : Tendsto (fun n ↦ zOfX (y n 0) * zOfX (y n 1)) atTop (𝓝 (1 / 4 : ℝ)) := by
      simpa only [Function.comp_apply, zOfX_zero, show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num]
        using (hz_cont.continuousAt.tendsto.comp (hy_tend 0)).mul
          (hz_cont.continuousAt.tendsto.comp (hy_tend 1))
    have hz_rpow : Tendsto (fun n ↦ (zOfX (y n 0) * zOfX (y n 1)) ^
        (gffFragmentonDeltaPhi αc κ n / 2)) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun n ↦
        Real.rpow_nonneg (mul_pos (zOfX_pos _) (zOfX_pos _)).le _) ?_
        (tendsto_half_rpow_atTop_nhds_zero
          ((gffFragmentonDeltaPhi_tendsto hαc hκ).atTop_div_const two_pos))
      filter_upwards [hz_prod.eventually_le_const (by norm_num : (1 / 4 : ℝ) < 1 / 2)] with n hn
      exact Real.rpow_le_rpow (mul_pos (zOfX_pos _) (zOfX_pos _)).le hn
        (div_nonneg (gffFragmentonDeltaPhi_pos hκ n).le two_pos.le)
    have h2neg : Tendsto (fun n ↦ (2 : ℝ) ^ (-gffFragmentonDeltaPhi αc κ n)) atTop (𝓝 0) :=
      (tendsto_half_rpow_atTop_nhds_zero (gffFragmentonDeltaPhi_tendsto hαc hκ)).congr fun n ↦ by
        rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two]
    have hexp_tend : Tendsto (fun n ↦ Real.exp (c n * (x 0 + x 1) / 2)) atTop
        (𝓝 (Real.exp (κ * (x 0 + x 1) / 2))) :=
      Real.continuous_exp.continuousAt.tendsto.comp ((hc_tend.mul_const (x 0 + x 1)).div_const 2)
    have hlog_arg : Tendsto (fun n ↦ (1 + (zOfX (y n 0) * zOfX (y n 1)) ^
        (gffFragmentonDeltaPhi αc κ n / 2) + Real.exp (c n * (x 0 + x 1) / 2)) /
        (2 + (2 : ℝ) ^ (-gffFragmentonDeltaPhi αc κ n))) atTop
        (𝓝 ((1 + Real.exp (κ * (x 0 + x 1) / 2)) / 2)) := by
      have hnum := ((tendsto_const_nhds (x := (1 : ℝ))).add hz_rpow).add hexp_tend
      have hden := (tendsto_const_nhds (x := (2 : ℝ))).add h2neg
      rw [add_zero] at hnum hden; exact hnum.div hden two_ne_zero
    have hlog_tend := (Real.continuousAt_log (by positivity)).tendsto.comp hlog_arg
    refine ((tendsto_const_nhds.div hc_tend hκ.ne').mul hlog_tend).congr fun n ↦ ?_
    have hΔφ_pos := gffFragmentonDeltaPhi_pos (αc := αc) hκ n
    have hdα_pos : 0 < H.dim n ^ αc := Real.rpow_pos_of_pos (H.dim_pos n) αc
    have hpref_eq : H.dim n ^ αc * (2 / gffFragmentonDeltaPhi αc κ n) = 2 / c n := by
      dsimp [c]; field_simp [hdα_pos.ne', hΔφ_pos.ne']
    have hexp_eq : gffFragmentonDeltaPhi αc κ n * (y n 0 + y n 1) / 2 = c n * (x 0 + x 1) / 2 := by
      have hsub : y n 0 + y n 1 = (H.dim n ^ αc)⁻¹ * (x 0 + x 1) := by dsimp [y]; ring
      dsimp [c]; rw [hsub]; field_simp [hdα_pos.ne']
    dsimp [Function.comp_apply]
    rw [gffExactRateFn_def, ← mul_assoc, hpref_eq, hexp_eq]
  have hdiff : Tendsto (fun n ↦ (H.corr n).alphaLocalFreeEnergy αc x -
      H.dim n ^ αc * gffExactRateFn (gffFragmentonDeltaPhi αc κ n) (y n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) herr
    rw [Real.norm_eq_abs, CrossingCorrelator.alphaLocalFreeEnergy_eq_rescale, ← mul_sub, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos (H.dim_pos n) αc)]
    exact mul_le_mul_of_nonneg_left (abs_gffCrossingCorrelator_dynFreeEnergy_sub_exact_le
      (gffFragmentonL αc κ n) (one_le_gffFragmentonL hαc hκ n)
      (gffFragmentonDeltaPhi_pos hκ n) (y n)) (Real.rpow_nonneg (H.dim_pos n).le αc)
  simpa using hmain.add hdiff

/-- Supercritical fragmenton $\alpha$-local rate function limit for $\alpha \in (\alpha_c, 1)$:
$\lambda^{(M_*)}(\alpha; \boldsymbol{x}) = \frac{x_0 + x_1}{2}$ (`main.tex:1452`). -/
theorem gffFragmenton_alphaLocalFreeEnergy_tendsto_of_gt_lt_one {αc κ α : ℝ}
    (hαc : αc ∈ Set.Ioo 0 1) (hκ : 0 < κ) (hα : α ∈ Set.Ioo αc 1) (x : R2) :
    Tendsto (fun n ↦ ((gffFragmentonHeavying hαc hκ).corr n).alphaLocalFreeEnergy α x)
      atTop (𝓝 ((x 0 + x 1) / 2)) := by
  simpa only [Regularization.regulatedSeq_apply, alphaLocalFreeEnergyReg_map, ContinuousMap.coe_mk]
    using (gffFragmenton_alphaLocalFreeEnergyReg_tendsto_of_gt hαc hκ hα).eval_const x

private lemma nuGFFFixedL_tail_le (L : ℕ) (hL : 1 ≤ L) {δ : ℝ} (hδ : 0 < δ) :
    (nuGFFFixedL L : Measure R2).real {η : R2 | δ ≤ dist η (vec2 (1 / √2) (1 / √2))} ≤
      4 * (L + 1 : ℝ) ^ 2 * Real.exp (-((L : ℝ) * (min 1 δ) ^ 2 / 32)) := by
  set p0 : R2 := vec2 (1 / √2) (1 / √2)
  have hstep {δ' : ℝ} (hδ'0 : 0 < δ') (hδ'lt : δ' < δ) :
      (nuGFFFixedL L : Measure R2).real {η : R2 | δ ≤ dist η p0} ≤
        4 * (L + 1 : ℝ) ^ 2 * Real.exp (-((L : ℝ) * (min 1 δ') ^ 2 / 32)) := by
    set U : Set R2 := {η : R2 | δ' < dist η p0}
    have hU_open : IsOpen U := isOpen_lt continuous_const (continuous_id.dist continuous_const)
    have hsub : {η : R2 | δ ≤ dist η p0} ⊆ U := fun _ hη ↦ lt_of_lt_of_le hδ'lt hη
    have hliminf := ProbabilityMeasure.le_liminf_measure_open_of_tendsto
      (gffFixedL_rescaledMeasure_tendsto L hL) hU_open
    let b : ℕ → ℝ≥0∞ := fun m ↦ ENNReal.ofReal (4 * (L + 1 : ℝ) ^ 2 * Real.exp
      (-((L : ℝ) * (((m + 1 : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) + 1)) * (min 1 δ') ^ 2 / 32)))
    let B : ℝ≥0∞ := ENNReal.ofReal (4 * (L + 1 : ℝ) ^ 2 *
      Real.exp (-((L : ℝ) * (min 1 δ') ^ 2 / 32)))
    have hratio : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) + 1))
        atTop (𝓝 1) := by
      have hinv : Tendsto (fun m : ℕ ↦ ((m + 2 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
      have hsub1 := tendsto_const_nhds (x := (1 : ℝ)) |>.sub hinv
      rw [sub_zero] at hsub1
      refine hsub1.congr fun m ↦ ?_
      have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have hcast : ((m + 1 : ℕ) : ℝ) + 1 = ((m + 2 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast]; field_simp [hm2]; push_cast; ring
    have hb_tend : Tendsto b atTop (𝓝 B) := by
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp ?_))
      simpa [mul_one] using
        ((hratio.const_mul (L : ℝ)).mul_const ((min 1 δ') ^ 2) |>.div_const 32 |>.neg)
    have hle_b : ∀ m : ℕ,
        (((gffFixedLHeavying L hL).corr m).rescaledMeasure : Measure R2) U ≤ b m := fun m ↦ by
      have htail := gffCrossingCorrelator_rescaledMeasure_tail_le L hL
        (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ)) hδ'0
      have hm1 : ((((gffFixedLHeavying L hL).corr m).rescaledMeasure : Measure R2) U) ≤
          (((gffFixedLHeavying L hL).corr m).rescaledMeasure : Measure R2)
            {η : R2 | δ' ≤ dist η p0} :=
        measure_mono fun _ hη ↦ le_of_lt (show δ' < _ from hη)
      refine hm1.trans ?_
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal htail
    have hmeas_le : (nuGFFFixedL L : Measure R2) {η : R2 | δ ≤ dist η p0} ≤ B :=
      (measure_mono hsub).trans (hliminf.trans ((liminf_le_liminf
        (Eventually.of_forall hle_b)).trans_eq hb_tend.liminf_eq))
    rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  let δ' : ℕ → ℝ := fun m ↦ δ * ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)
  have hδ'_tend : Tendsto δ' atTop (𝓝 δ) := by
    have hinv : Tendsto (fun m : ℕ ↦ ((m + 2 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
    have hr : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) atTop (𝓝 1) := by
      have hsub1 := tendsto_const_nhds (x := (1 : ℝ)) |>.sub hinv
      rw [sub_zero] at hsub1
      refine hsub1.congr fun m ↦ ?_
      have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hm2]; push_cast; ring
    simpa [δ', mul_div_assoc] using hr.const_mul δ
  have hbound_tend : Tendsto (fun m ↦ 4 * (L + 1 : ℝ) ^ 2 *
      Real.exp (-((L : ℝ) * (min 1 (δ' m)) ^ 2 / 32))) atTop
      (𝓝 (4 * (L + 1 : ℝ) ^ 2 * Real.exp (-((L : ℝ) * (min 1 δ) ^ 2 / 32)))) :=
    tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp
      (((((tendsto_const_nhds.min hδ'_tend).pow 2).const_mul (L : ℝ)).div_const 32).neg))
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hbound_tend
    (Eventually.of_forall fun m ↦ hstep (by dsimp [δ']; positivity) ?_)
  dsimp [δ']; rw [mul_div_assoc]
  exact mul_lt_of_lt_one_right hδ ((div_lt_one (by positivity)).mpr
    (by exact_mod_cast Nat.lt_succ_self (m + 1)))

/-- Weak convergence of the fixed-$L$ fragmenton measures $\nu^{(L_n)}$ to `nuZero`. -/
theorem gffFragmenton_nuGFFFixedL_tendsto {αc κ : ℝ} (hαc : αc ∈ Set.Ioo 0 1) (hκ : 0 < κ) :
    Tendsto (fun n ↦ nuGFFFixedL (gffFragmentonL αc κ n)) atTop (𝓝 nuZero) := by
  refine tendsto_nuZero_of_tail_tendsto fun {δ} hδ ↦ ?_
  set c : ℝ := (min 1 δ) ^ 2 / 32
  have hc : 0 < c := by positivity
  have hpoly : Tendsto (fun n ↦ 16 * (gffFragmentonL αc κ n : ℝ) ^ 2 *
      Real.exp (-c * (gffFragmentonL αc κ n : ℝ))) atTop (𝓝 0) := by
    have h0 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
      ((gffFragmentonL_tendsto hαc hκ).const_mul_atTop hc)).const_mul (16 / c ^ 2)
    rw [mul_zero] at h0
    refine h0.congr fun n ↦ ?_; dsimp [Function.comp_apply]; field_simp [hc.ne']
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hpoly
  have hL := one_le_gffFragmentonL hαc hκ n
  have hL1 : (1 : ℝ) ≤ (gffFragmentonL αc κ n : ℝ) := by exact_mod_cast hL
  refine (nuGFFFixedL_tail_le (gffFragmentonL αc κ n) hL hδ).trans ?_
  have hsq : 4 * ((gffFragmentonL αc κ n : ℝ) + 1) ^ 2 ≤
      16 * (gffFragmentonL αc κ n : ℝ) ^ 2 := by nlinarith
  rw [show Real.exp (-((gffFragmentonL αc κ n : ℝ) * (min 1 δ) ^ 2 / 32)) =
    Real.exp (-c * (gffFragmentonL αc κ n : ℝ)) by dsimp [c]; ring_nf]
  exact mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le

private lemma inner_binomial_sum_bounds {v : ℝ} (hv : 0 < v) (Δφ : ℝ) {k L : ℕ}
    (hk : k ≤ L) :
    1 ≤ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) ^ 2 * v ^ (Δφ * j) ∧
    ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) ^ 2 * v ^ (Δφ * j) ≤
      (1 + v ^ (Δφ / 2)) ^ (2 * L) := by
  refine ⟨le_trans (by simp) (Finset.single_le_sum (f := fun j : ℕ ↦ (k.choose j : ℝ) ^ 2 *
    v ^ (Δφ * j)) (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.succ_pos k))), ?_⟩
  set a : ℝ := v ^ (Δφ / 2)
  have hterm (j : ℕ) : (k.choose j : ℝ) ^ 2 * v ^ (Δφ * j) = ((k.choose j : ℝ) * a ^ j) ^ 2 := by
    have ha2 : (a ^ j) ^ 2 = v ^ (Δφ * j) := by
      dsimp [a]
      rw [← pow_mul, ← Real.rpow_natCast (v ^ (Δφ / 2)) (j * 2), ← Real.rpow_mul hv.le]
      congr 1; push_cast; ring
    rw [mul_pow, ha2]
  have hsum_eq : ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * a ^ j = (1 + a) ^ k := by
    simpa [add_comm, one_pow, mul_one, mul_comm] using (add_pow a 1 k).symm
  simp_rw [hterm]
  refine (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ by positivity).trans ?_
  rw [hsum_eq, ← pow_mul, mul_comm k 2]
  exact pow_le_pow_right₀ (by linarith [Real.rpow_nonneg hv.le (Δφ / 2)]) (by omega)

private lemma gffFragmentonL_mul_half_rpow_tendsto {αc κ : ℝ} (hαc : αc ∈ Set.Ioo 0 1)
    (hκ : 0 < κ) :
    Tendsto (fun n ↦ (gffFragmentonL αc κ n : ℝ) *
      (1 / 2 : ℝ) ^ (gffFragmentonDeltaPhi αc κ n / 2)) atTop (𝓝 0) := by
  set k : ℕ := Nat.ceil ((1 - αc) / αc)
  have hk_mul : 1 - αc ≤ αc * (k : ℝ) := by
    simpa [mul_comm] using (div_le_iff₀ hαc.1).mp (Nat.le_ceil ((1 - αc) / αc))
  set c : ℝ := κ * Real.log 2 / 2
  have hc : 0 < c := by positivity
  have hM_αc : Tendsto (fun n ↦ gffFragmentonM αc κ n ^ αc) atTop atTop :=
    (tendsto_rpow_atTop hαc.1).comp (gffFragmentonM_tendsto αc κ)
  have hpoly : Tendsto (fun n ↦ κ⁻¹ * ((gffFragmentonM αc κ n ^ αc) ^ k *
      Real.exp (-c * gffFragmentonM αc κ n ^ αc))) atTop (𝓝 0) := by
    have h0 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
      (hM_αc.const_mul_atTop hc)).const_mul (κ⁻¹ / c ^ k)
    rw [mul_zero] at h0
    refine h0.congr fun n ↦ ?_
    dsimp [Function.comp_apply]
    have hexp : -(c * gffFragmentonM αc κ n ^ αc) = -c * gffFragmentonM αc κ n ^ αc := by ring
    rw [mul_pow, hexp]; field_simp [hc.ne']
  refine squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_) hpoly
  have hM_ge1 : 1 ≤ gffFragmentonM αc κ n := by
    have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    rw [gffFragmentonM_def]
    exact one_le_mul_of_one_le_of_one_le (one_le_gffFragmentonThreshold αc κ) hn1
  have hM_pow : gffFragmentonM αc κ n ^ (1 - αc) ≤ (gffFragmentonM αc κ n ^ αc) ^ k := by
    rw [← Real.rpow_natCast _ k, ← Real.rpow_mul (gffFragmentonM_pos αc κ n).le]
    exact Real.rpow_le_rpow_of_exponent_le hM_ge1 hk_mul
  have hL_le : (gffFragmentonL αc κ n : ℝ) ≤ κ⁻¹ * (gffFragmentonM αc κ n ^ αc) ^ k :=
    (gffFragmentonL_le_ratio hκ n).trans
      ((div_eq_inv_mul _ _).trans_le (mul_le_mul_of_nonneg_left hM_pow (inv_nonneg.mpr hκ.le)))
  have hexp_eq : (1 / 2 : ℝ) ^ (gffFragmentonDeltaPhi αc κ n / 2) =
      Real.exp (-c * gffFragmentonM αc κ n ^ αc) := by
    rw [Real.rpow_def_of_pos (by norm_num), one_div, Real.log_inv, gffFragmentonDeltaPhi_def]
    congr 1; dsimp [c]; ring
  rw [hexp_eq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hL_le (Real.exp_pos _).le

private lemma tendsto_one_add_rpow_two_mul_L_one {αc κ : ℝ} (hαc : αc ∈ Set.Ioo 0 1) (hκ : 0 < κ)
    {v : ℕ → ℝ} (hv : ∀ᶠ n in atTop, v n ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    Tendsto (fun n ↦ (1 + v n ^ (gffFragmentonDeltaPhi αc κ n / 2)) ^
      (2 * gffFragmentonL αc κ n)) atTop (𝓝 1) := by
  have hmul : Tendsto (fun n ↦ (gffFragmentonL αc κ n : ℝ) *
      v n ^ (gffFragmentonDeltaPhi αc κ n / 2)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (gffFragmentonL_mul_half_rpow_tendsto hαc hκ)
    · filter_upwards [hv] with n hvn
      exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hvn.1 _)
    · filter_upwards [hv] with n hvn
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hvn.1 hvn.2
        (div_nonneg (gffFragmentonDeltaPhi_pos hκ n).le two_pos.le)) (Nat.cast_nonneg _)
  have hexp : Tendsto (fun n ↦ Real.exp (2 * ((gffFragmentonL αc κ n : ℝ) *
      v n ^ (gffFragmentonDeltaPhi αc κ n / 2)))) atTop (𝓝 1) := by
    have h0 := Real.continuous_exp.continuousAt.tendsto.comp (hmul.const_mul 2)
    rwa [mul_zero, Real.exp_zero] at h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp ?_ ?_
  · filter_upwards [hv] with n hvn
    exact one_le_pow₀ (by linarith [Real.rpow_nonneg hvn.1 (gffFragmentonDeltaPhi αc κ n / 2)])
  · filter_upwards [hv] with n hvn
    have h1 := Real.add_one_le_exp (v n ^ (gffFragmentonDeltaPhi αc κ n / 2))
    rw [add_comm] at h1
    calc (1 + v n ^ (gffFragmentonDeltaPhi αc κ n / 2)) ^ (2 * gffFragmentonL αc κ n)
        ≤ (Real.exp (v n ^ (gffFragmentonDeltaPhi αc κ n / 2))) ^ (2 * gffFragmentonL αc κ n) :=
          pow_le_pow_left₀ (by linarith [Real.rpow_nonneg hvn.1 (gffFragmentonDeltaPhi αc κ n / 2)])
            h1 _
      _ = Real.exp (2 * ((gffFragmentonL αc κ n : ℝ) *
            v n ^ (gffFragmentonDeltaPhi αc κ n / 2))) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

private lemma integral_nuGFFFixedL_exp_clamped (L : ℕ) (hL : 1 ≤ L) (s : ℝ) :
    (∫ η : R2, Real.exp (max 0 (min (Real.sqrt 2) (η 0)) * s / Real.sqrt 2)
      ∂(nuGFFFixedL L : Measure R2)) =
      (Nat.centralBinom L : ℝ)⁻¹ * ∑ k ∈ Finset.range (L + 1), (L.choose k : ℝ) ^ 2 *
        Real.exp ((k : ℝ) / L * s) := by
  have hcont : Continuous (fun η : R2 ↦
      Real.exp (max 0 (min (Real.sqrt 2) (η 0)) * s / Real.sqrt 2)) := by fun_prop
  rw [integral_nuGFFFixedL L hcont]
  refine congrArg _ (Finset.sum_congr rfl fun k hk ↦ ?_)
  have hkL : (k : ℝ) ≤ L := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hle : √2 * (k : ℝ) / L ≤ √2 := (div_le_iff₀ hLpos).mpr
    (mul_le_mul_of_nonneg_left hkL (Real.sqrt_nonneg 2))
  have h2ne : √2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  rw [vec2_zero, min_eq_right hle, max_eq_right (by positivity),
    show √2 * (k : ℝ) / L * s / √2 = (k : ℝ) / L * s by field_simp [h2ne]]

private lemma gffCorrelator_eval_sandwich (L : ℕ) (_hL : 1 ≤ L) {Δφ : ℝ} (_hΔφ : 0 < Δφ)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (s : ℝ)
    (huv_pow : ∀ k : ℕ, (u / v) ^ (Δφ * k) = Real.exp ((k : ℝ) / L * s))
    (E : ℝ) (hE : E = (Nat.centralBinom L : ℝ)⁻¹ *
      ∑ k ∈ Finset.range (L + 1), (L.choose k : ℝ) ^ 2 * Real.exp ((k : ℝ) / L * s)) :
    ((1 + (1 / 4 : ℝ) ^ (Δφ / 2)) ^ (2 * L))⁻¹ * E ≤
        gffCorrelator L Δφ u v / gffCorrelator L Δφ (1 / 4) (1 / 4) ∧
      gffCorrelator L Δφ u v / gffCorrelator L Δφ (1 / 4) (1 / 4) ≤
        (1 + v ^ (Δφ / 2)) ^ (2 * L) * E := by
  have hcb_pos : (0 : ℝ) < Nat.centralBinom L := Nat.cast_pos.mpr (Nat.centralBinom_pos L)
  have hE_nn : 0 ≤ E := hE ▸ mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ by positivity)
  have hsum_cb : ∑ k ∈ Finset.range (L + 1), (L.choose k : ℝ) ^ 2 = (Nat.centralBinom L : ℝ) := by
    exact_mod_cast (Nat.sum_range_choose_sq L).trans (Nat.centralBinom_eq_two_mul_choose L).symm
  have hnum_ge : (Nat.centralBinom L : ℝ) * E ≤ gffCorrelator L Δφ u v := by
    rw [hE, mul_inv_cancel_left₀ hcb_pos.ne', gffCorrelator_def]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [huv_pow k]
    exact le_mul_of_one_le_right (by positivity)
      (inner_binomial_sum_bounds hv Δφ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).1
  have hnum_le : gffCorrelator L Δφ u v ≤
      (1 + v ^ (Δφ / 2)) ^ (2 * L) * ((Nat.centralBinom L : ℝ) * E) := by
    rw [hE, mul_inv_cancel_left₀ hcb_pos.ne', gffCorrelator_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [huv_pow k, mul_comm ((1 + _) ^ _)]
    exact mul_le_mul_of_nonneg_left (inner_binomial_sum_bounds hv Δφ
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).2 (by positivity)
  have hden_ge : (Nat.centralBinom L : ℝ) ≤ gffCorrelator L Δφ (1 / 4) (1 / 4) := by
    rw [gffCorrelator_def, ← hsum_cb]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [div_self (by norm_num), Real.one_rpow, mul_one]
    exact le_mul_of_one_le_right (by positivity)
      (inner_binomial_sum_bounds (by norm_num) Δφ
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).1
  have hden_le : gffCorrelator L Δφ (1 / 4) (1 / 4) ≤
      (Nat.centralBinom L : ℝ) * (1 + (1 / 4 : ℝ) ^ (Δφ / 2)) ^ (2 * L) := by
    rw [gffCorrelator_def, ← hsum_cb, Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [div_self (by norm_num), Real.one_rpow, mul_one]
    exact mul_le_mul_of_nonneg_left (inner_binomial_sum_bounds (by norm_num) Δφ
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).2 (by positivity)
  have hcorr_nn : 0 ≤ gffCorrelator L Δφ u v := gffCorrelator_nonneg L Δφ hu.le hv.le
  refine ⟨?_, ?_⟩
  · rw [inv_mul_eq_div]
    calc E / (1 + (1 / 4 : ℝ) ^ (Δφ / 2)) ^ (2 * L)
        = ((Nat.centralBinom L : ℝ) * E) /
            ((Nat.centralBinom L : ℝ) * (1 + (1 / 4 : ℝ) ^ (Δφ / 2)) ^ (2 * L)) := by
          field_simp [hcb_pos.ne']
      _ ≤ gffCorrelator L Δφ u v / gffCorrelator L Δφ (1 / 4) (1 / 4) :=
          div_le_div₀ hcorr_nn hnum_ge (gffCorrelator_selfDual_pos L Δφ) hden_le
  · calc gffCorrelator L Δφ u v / gffCorrelator L Δφ (1 / 4) (1 / 4)
        ≤ ((1 + v ^ (Δφ / 2)) ^ (2 * L) * ((Nat.centralBinom L : ℝ) * E)) /
            (Nat.centralBinom L : ℝ) :=
          div_le_div₀ (by positivity) hnum_le hcb_pos hden_ge
      _ = (1 + v ^ (Δφ / 2)) ^ (2 * L) * E := by field_simp [hcb_pos.ne']

/-- Boundary $\alpha = 1$ fragmenton rate function limit:
$\lambda^{(M_*)}(1; \boldsymbol{x}) = \frac{x_0 + x_1}{2}$ (`main.tex:1452`). -/
theorem gffFragmenton_alphaLocalFreeEnergy_tendsto_one {αc κ : ℝ}
    (hαc : αc ∈ Set.Ioo 0 1) (hκ : 0 < κ) (x : R2) :
    Tendsto (fun n ↦ ((gffFragmentonHeavying hαc hκ).corr n).alphaLocalFreeEnergy 1 x)
      atTop (𝓝 ((x 0 + x 1) / 2)) := by
  set H := gffFragmentonHeavying hαc hκ
  set s : ℝ := x 0 + x 1
  let g : R2 → ℝ := fun η ↦ Real.exp (max 0 (min (Real.sqrt 2) (η 0)) * s / Real.sqrt 2)
  have hg_bd (η : R2) : g η ≤ Real.exp |s| := by
    have h0 : 0 ≤ max 0 (min (Real.sqrt 2) (η 0)) := le_max_left _ _
    have h2 : max 0 (min (Real.sqrt 2) (η 0)) ≤ Real.sqrt 2 :=
      max_le (Real.sqrt_nonneg 2) (min_le_left _ _)
    have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
    have hmul1 : max 0 (min (Real.sqrt 2) (η 0)) * s / Real.sqrt 2 ≤
        max 0 (min (Real.sqrt 2) (η 0)) * |s| / Real.sqrt 2 := by
      gcongr; exact le_abs_self s
    have hmul2 : max 0 (min (Real.sqrt 2) (η 0)) * |s| / Real.sqrt 2 ≤
        Real.sqrt 2 * |s| / Real.sqrt 2 := by gcongr
    exact Real.exp_le_exp.mpr ((hmul1.trans hmul2).trans_eq (mul_div_cancel_left₀ _ h2pos.ne'))
  let f : R2 →ᵇ ℝ :=
    { toFun := g, continuous_toFun := by dsimp [g]; fun_prop
      map_bounded' := ⟨2 * Real.exp |s|, fun η₁ η₂ ↦ by
        rw [Real.dist_eq, abs_le]
        constructor <;> linarith [Real.exp_pos (max 0 (min (Real.sqrt 2) (η₁ 0)) * s / Real.sqrt 2),
          Real.exp_pos (max 0 (min (Real.sqrt 2) (η₂ 0)) * s / Real.sqrt 2), hg_bd η₁, hg_bd η₂]⟩ }
  let E : ℕ → ℝ := fun n ↦ ∫ η : R2, f η ∂(nuGFFFixedL (gffFragmentonL αc κ n) : Measure R2)
  have hE_tend : Tendsto E atTop (𝓝 (Real.exp (s / 2))) := by
    have hf_int := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
      (gffFragmenton_nuGFFFixedL_tendsto hαc hκ)) f
    have hdirac : (nuZero : Measure R2) =
        Measure.dirac (vec2 (1 / Real.sqrt 2) (1 / Real.sqrt 2)) := by
      ext t ht; rw [nuZero_def, diracProba_toMeasure_apply' _ ht, Measure.dirac_apply' _ ht]
    have hnu0_val : (∫ η : R2, f η ∂(nuZero : Measure R2)) = Real.exp (s / 2) := by
      rw [hdirac, integral_dirac' _ _ f.continuous.stronglyMeasurable]; dsimp [f, g]
      have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
      have h1le : 1 / Real.sqrt 2 ≤ Real.sqrt 2 := by
        rw [div_le_iff₀ h2pos, Real.mul_self_sqrt two_pos.le]; norm_num
      rw [vec2_zero, min_eq_right h1le, max_eq_right (by positivity)]
      congr 1; field_simp [h2pos.ne']; rw [Real.sq_sqrt two_pos.le]; ring
    simpa [E, hnu0_val] using hf_int
  let y : ℕ → R2 := fun n ↦ (H.dim n)⁻¹ • x
  let u : ℕ → ℝ := fun n ↦ zOfX (y n 0) * zOfX (y n 1)
  let v : ℕ → ℝ := fun n ↦ (1 - zOfX (y n 0)) * (1 - zOfX (y n 1))
  have hy_tend (i : Fin 2) : Tendsto (fun n ↦ y n i) atTop (𝓝 0) := by
    simpa [y, PiLp.smul_apply, smul_eq_mul] using
      (tendsto_inv_atTop_zero.comp H.dim_tendsto).mul_const (x i)
  have hz_cont : Continuous zOfX := (funext zOfX_apply).symm ▸ Real.continuous_exp.div
    (continuous_const.add Real.continuous_exp) fun t ↦ (add_pos one_pos (Real.exp_pos t)).ne'
  have hv_tend : Tendsto v atTop (𝓝 (1 / 4 : ℝ)) := by
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (hz_cont.continuousAt.tendsto.comp (hy_tend 0))).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (hz_cont.continuousAt.tendsto.comp (hy_tend 1)))
    have hlim : (1 - zOfX 0) * (1 - zOfX 0) = (1 / 4 : ℝ) := by rw [zOfX_zero]; norm_num
    exact hlim ▸ h1
  have hv_mem : ∀ᶠ n in atTop, v n ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    hv_tend.eventually (Icc_mem_nhds (by norm_num) (by norm_num))
  have hden_pow := tendsto_one_add_rpow_two_mul_L_one hαc hκ
    (v := fun _ ↦ (1 / 4 : ℝ)) (Eventually.of_forall fun _ ↦ ⟨by norm_num, by norm_num⟩)
  have hnum_pow := tendsto_one_add_rpow_two_mul_L_one hαc hκ hv_mem
  have hlo_tend : Tendsto (fun n ↦ ((1 + (1 / 4 : ℝ) ^ (gffFragmentonDeltaPhi αc κ n / 2)) ^
      (2 * gffFragmentonL αc κ n))⁻¹ * E n) atTop (𝓝 (Real.exp (s / 2))) := by
    simpa using (hden_pow.inv₀ one_ne_zero).mul hE_tend
  have hhi_tend : Tendsto (fun n ↦ (1 + v n ^ (gffFragmentonDeltaPhi αc κ n / 2)) ^
      (2 * gffFragmentonL αc κ n) * E n) atTop (𝓝 (Real.exp (s / 2))) := by
    simpa using hnum_pow.mul hE_tend
  have huv_pow (n k : ℕ) : (u n / v n) ^ (gffFragmentonDeltaPhi αc κ n * k) =
      Real.exp ((k : ℝ) / gffFragmentonL αc κ n * s) := by
    have huv_eq : u n / v n = Real.exp (y n 0 + y n 1) := by
      dsimp [u, v]
      rw [← div_mul_div_comm, ← zRadial_rhoOfX, ← zRadial_rhoOfX,
        zRadial_div_one_sub (rhoOfX_mem_Ioo _), zRadial_div_one_sub (rhoOfX_mem_Ioo _),
        chiOfRho_rhoOfX, chiOfRho_rhoOfX, ← Real.exp_add]
    rw [huv_eq, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    congr 1
    have hL0 : (gffFragmentonL αc κ n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
      (Nat.succ_le_iff.mp (one_le_gffFragmentonL hαc hκ n)).ne'
    have hΔφ0 : gffFragmentonDeltaPhi αc κ n ≠ 0 := (gffFragmentonDeltaPhi_pos hκ n).ne'
    have hys : y n 0 + y n 1 = (H.dim n)⁻¹ * s := by dsimp [y, s]; ring
    rw [hys, show H.dim n = (gffFragmentonL αc κ n : ℝ) * gffFragmentonDeltaPhi αc κ n from rfl]
    field_simp [hL0, hΔφ0]
  have heval_tend : Tendsto (fun n ↦ (H.corr n).evalX (y n)) atTop (𝓝 (Real.exp (s / 2))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo_tend hhi_tend (fun n ↦ ?_) (fun n ↦ ?_)
    · exact ((gffCorrelator_eval_sandwich (gffFragmentonL αc κ n) (one_le_gffFragmentonL hαc hκ n)
        (gffFragmentonDeltaPhi_pos hκ n) (mul_pos (zOfX_pos _) (zOfX_pos _))
        (mul_pos (sub_pos.mpr (zOfX_lt_one _)) (sub_pos.mpr (zOfX_lt_one _))) s (huv_pow n)
        (E n) (integral_nuGFFFixedL_exp_clamped (gffFragmentonL αc κ n)
          (one_le_gffFragmentonL hαc hκ n) s)).1).trans_eq
        (gffCrossingCorrelator_evalX _ (one_le_gffFragmentonL hαc hκ n)
          (gffFragmentonDeltaPhi_pos hκ n) (y n)).symm
    · exact ((gffCrossingCorrelator_evalX _ (one_le_gffFragmentonL hαc hκ n)
        (gffFragmentonDeltaPhi_pos hκ n) (y n)).trans_le
        (gffCorrelator_eval_sandwich (gffFragmentonL αc κ n) (one_le_gffFragmentonL hαc hκ n)
          (gffFragmentonDeltaPhi_pos hκ n) (mul_pos (zOfX_pos _) (zOfX_pos _))
          (mul_pos (sub_pos.mpr (zOfX_lt_one _)) (sub_pos.mpr (zOfX_lt_one _))) s (huv_pow n)
          (E n) (integral_nuGFFFixedL_exp_clamped (gffFragmentonL αc κ n)
            (one_le_gffFragmentonL hαc hκ n) s)).2)
  have hlog_tend : Tendsto (fun n ↦ Real.log ((H.corr n).evalX (y n))) atTop (𝓝 (s / 2)) := by
    have h0 := (Real.continuousAt_log (Real.exp_pos (s / 2)).ne').tendsto.comp heval_tend
    rwa [Real.log_exp] at h0
  refine hlog_tend.congr fun n ↦ ?_
  rw [CrossingCorrelator.alphaLocalFreeEnergy_def, sub_self, Real.rpow_zero, inv_one, one_mul,
    Real.rpow_one]

/-- Supercritical fragmenton $\alpha$-local rate function limit for all $\alpha \in (\alpha_c, 1]$:
$\lambda^{(M_*)}(\alpha; \boldsymbol{x}) = \frac{x_0 + x_1}{2}$ (`main.tex:1452`). -/
theorem gffFragmenton_alphaLocalFreeEnergy_tendsto_of_gt {αc κ α : ℝ}
    (hαc : αc ∈ Set.Ioo 0 1) (hκ : 0 < κ) (hα : α ∈ Set.Ioc αc 1) (x : R2) :
    Tendsto (fun n ↦ ((gffFragmentonHeavying hαc hκ).corr n).alphaLocalFreeEnergy α x)
      atTop (𝓝 ((x 0 + x 1) / 2)) := by
  rcases lt_or_eq_of_le hα.2 with hlt | rfl
  · exact gffFragmenton_alphaLocalFreeEnergy_tendsto_of_gt_lt_one hαc hκ ⟨hα.1, hlt⟩ x
  · exact gffFragmenton_alphaLocalFreeEnergy_tendsto_one hαc hκ x

/-- Three-regime $\alpha$-local rate function limit for the fragmenton sequence across all
$\alpha \in [0, 1]$ and $\boldsymbol{x} \in \mathbb{R}^2$ (`main.tex:1451-1455`). -/
theorem gffFragmenton_alphaLocalFreeEnergy_tendsto {αc κ α : ℝ}
    (hαc : αc ∈ Set.Ioo 0 1) (hκ : 0 < κ) (hα : α ∈ Set.Icc 0 1) (x : R2) :
    Tendsto (fun n ↦ ((gffFragmentonHeavying hαc hκ).corr n).alphaLocalFreeEnergy α x)
      atTop (𝓝 (if α < αc then max 0 (x 0 + x 1)
        else if α = αc then (2 / κ) * Real.log ((1 + Real.exp (κ * (x 0 + x 1) / 2)) / 2)
        else (x 0 + x 1) / 2)) := by
  rcases lt_trichotomy α αc with hlt | rfl | hgt
  · simp only [hlt, ↓reduceIte]
    exact gffFragmenton_alphaLocalFreeEnergy_tendsto_of_lt hαc hκ ⟨hα.1, hlt⟩ x
  · simp only [lt_irrefl, ↓reduceIte]
    exact gffFragmenton_alphaLocalFreeEnergy_tendsto_critical hαc hκ x
  · simp only [not_lt.mpr hgt.le, hgt.ne', ↓reduceIte]
    exact gffFragmenton_alphaLocalFreeEnergy_tendsto_of_gt hαc hκ ⟨hgt, hα.2⟩ x

end Papers.arxiv_2603_28853
