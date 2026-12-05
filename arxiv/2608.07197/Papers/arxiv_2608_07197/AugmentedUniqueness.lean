module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyu Liu, Fabrice Deluzet, Chang Yang, "An
   Asymptotic-Preserving Micro--Macro Scheme for Plasma Simulations in Quasi-Neutral and
   Low-Mach-Number Regimes with Kinetic Upgrades", arXiv:2608.07197,
   https://arxiv.org/abs/2608.07197. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07197.AugmentedFormulation
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import PaperLib.Analysis.Calculus.SecondOrderTaylor
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact

/-!
# Uniform-in-`λ` Dirichlet Non-Degeneracy of the Augmented Limit System

Formalization of the uniform-in-`λ` (`∀ λ : ℝ`, covering both quasi-neutral `λ = 0` and
non-quasi-neutral `λ ≠ 0`) Dirichlet uniqueness / structural non-degeneracy of Proposition
`prop2.4` Item 3 (`\eqref{eq:aug:wave:0}`--`\eqref{eq:aug:5:0}`) of `arXiv:2608.07197` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `augmented_elliptic_dirichlet_unique`: Dirichlet uniqueness of positive `C^2` pairs `(n_e, φ)`
  solving the coupled elliptic-Poisson equations `\eqref{eq:aug:3:0}` and `\eqref{eq:aug:5:0}` on
  `[a, b]` uniformly for all `λ : ℝ`.
- `solvesAugmentedLimit1D_elliptic_slice_unique`, `solvesAugmentedLimit1D_uniform_dirichlet_unique`:
  uniform-in-`λ` Dirichlet uniqueness for `(n_e, φ, L, g_e)` in `SolvesAugmentedLimit1D`.

## Formalization Notes

- Uses the repaired `+` sign `η ∂_x(n_e ∂_x φ) = T_{e,0} ∂_{xx} n_e` in
  `SolvesAugmentedLimit1D` (`\eqref{eq:aug:3:0}`, `paper-arxiv.tex:2197`); see
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2608_07197

open MeasureTheory Real Filter Topology
open scoped ContDiff Interval NNReal

section EllipticUniquenessHelpers

private lemma diff_of_c2 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) : Differentiable ℝ f :=
  hf.differentiable (by norm_num)

private lemma contDiff_one_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (deriv f) := by
  have h2 : (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 := by norm_num
  rw [h2, contDiff_succ_iff_deriv] at hf; exact hf.2.2

private lemma diff_deriv_of_c2 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) : Differentiable ℝ (deriv f) :=
  (contDiff_one_deriv hf).differentiable (by norm_num)

private lemma cont_deriv_of_c1 {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) : Continuous (deriv f) := by
  have h1 : (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 := by norm_num
  rw [h1, contDiff_succ_iff_deriv] at hf; exact hf.2.2.continuous

private lemma cont_deriv_of_c2 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) : Continuous (deriv f) :=
  (contDiff_one_deriv hf).continuous

private lemma cont_deriv2_of_c2 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (deriv (deriv f)) :=
  cont_deriv_of_c1 (contDiff_one_deriv hf)

private lemma continuous_eq_zero_on_Icc_of_Ioo {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : Continuous f) (hIoo : ∀ x ∈ Set.Ioo a b, f x = 0) :
    ∀ x ∈ Set.Icc a b, f x = 0 := by
  intro x hx; by_contra hfx
  have hxcl : x ∈ closure (Set.Ioo a b) := by rw [closure_Ioo hab.ne]; exact hx
  rcases mem_closure_iff.mp hxcl _ (hf.isOpen_preimage _ isOpen_compl_singleton) hfx with
    ⟨y, hyU, hyIoo⟩
  exact hyU (hIoo y hyIoo)

private lemma eq_zero_on_Icc_of_deriv_zero {f : ℝ → ℝ} {a : ℝ} (hf : ContDiff ℝ 1 f)
    (hfa : f a = 0) {b : ℝ} (hzero : ∀ x ∈ Set.Icc a b, deriv f x = 0) :
    ∀ x ∈ Set.Icc a b, f x = 0 := fun x hx ↦ by
  have hint0 : (∫ y in a..x, deriv f y) = 0 :=
    (intervalIntegral.integral_congr fun y hy ↦ hzero y (by
      rw [Set.uIcc_of_le hx.1] at hy; exact ⟨hy.1, hy.2.trans hx.2⟩)).trans
      intervalIntegral.integral_zero
  have hftc := intervalIntegral.integral_deriv_eq_sub
    (fun y _ ↦ (hf.differentiable (by norm_num)) y) ((cont_deriv_of_c1 hf).intervalIntegrable a x)
  rw [hint0, hfa, sub_zero] at hftc; exact hftc.symm

private lemma continuous_eq_zero_of_intervalIntegral_eq_zero {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hfCont : Continuous f) (hfNonneg : ∀ x ∈ Set.Icc a b, 0 ≤ f x)
    (hint : (∫ x in a..b, f x) = 0) : ∀ x ∈ Set.Icc a b, f x = 0 := by
  have hae : f =ᵐ[volume.restrict (Set.Ioc a b ∪ Set.Ioc b a)] 0 := by
    rw [← intervalIntegral.integral_eq_zero_iff_of_nonneg_ae _ (hfCont.intervalIntegrable a b)]
    · exact hint
    · refine (ae_restrict_iff' (measurableSet_Ioc.union measurableSet_Ioc)).mpr
        (Filter.Eventually.of_forall fun x hx ↦ ?_)
      rcases hx with ⟨hxa, hxb⟩ | ⟨hxb, hxa⟩
      · exact hfNonneg x ⟨hxa.le, hxb⟩
      · exfalso; linarith
  refine continuous_eq_zero_on_Icc_of_Ioo hab hfCont fun x hx ↦ ?_
  by_contra hfx
  let U : Set ℝ := f ⁻¹' {0}ᶜ ∩ Set.Ioo a b
  have hUopen : IsOpen U := (hfCont.isOpen_preimage _ isOpen_compl_singleton).inter isOpen_Ioo
  have hUpos : 0 < volume U := hUopen.measure_pos volume ⟨x, hfx, hx⟩
  have h1 : volume (U ∩ (Set.Ioc a b ∪ Set.Ioc b a)) = 0 := by
    rw [← MeasureTheory.Measure.restrict_apply hUopen.measurableSet,
      MeasureTheory.measure_eq_zero_iff_ae_notMem]
    filter_upwards [hae] with y hy hyU; exact hyU.1 hy
  rw [Set.inter_eq_left.mpr fun _ hy ↦ Or.inl ⟨hy.2.1, hy.2.2.le⟩] at h1
  exact hUpos.ne' h1

private lemma exists_pos_of_hasDerivAt_neg_right {f : ℝ → ℝ} {a b d : ℝ} (hab : a < b)
    (hfb : f b = 0) (hd : d < 0) (hf : HasDerivAt f d b) : ∃ x ∈ Set.Ioo a b, 0 < f x := by
  have hts : Tendsto (fun x ↦ (x - b)⁻¹ * (f x - f b)) (𝓝[<] b) (𝓝 d) :=
    ((hasDerivAt_iff_tendsto_slope.mp hf).mono_left
      (nhdsWithin_mono b fun _ hx ↦ ne_of_lt hx)).congr fun x ↦ by
      simp [slope_def_field, div_eq_inv_mul]
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hts (Iio_mem_nhds hd))
  let x : ℝ := max ((a + b) / 2) (b - δ / 2)
  have hax : a < x := lt_max_of_lt_left (by linarith)
  have hxb : x < b := max_lt (by linarith) (by linarith)
  have hxmem : x ∈ Metric.ball b δ ∩ Set.Iio b :=
    ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hxb)]
        have hbx : b - δ / 2 ≤ x := le_max_right _ _
        linarith, hxb⟩
  have hlt := hball hxmem
  change (x - b)⁻¹ * (f x - f b) < 0 at hlt
  have hinv_neg : (x - b)⁻¹ < 0 := inv_lt_zero.mpr (sub_neg.mpr hxb)
  have hfx_pos : 0 < f x := by
    by_contra! hle
    have hnn : 0 ≤ (x - b)⁻¹ * (f x - f b) :=
      mul_nonneg_of_nonpos_of_nonpos hinv_neg.le (by linarith [hfb])
    linarith
  exact ⟨x, ⟨hax, hxb⟩, hfx_pos⟩

private lemma exists_neg_of_hasDerivAt_neg_left {f : ℝ → ℝ} {a b d : ℝ} (hab : a < b)
    (hfa : f a = 0) (hd : d < 0) (hf : HasDerivAt f d a) : ∃ x ∈ Set.Ioo a b, f x < 0 := by
  have hts : Tendsto (fun x ↦ (x - a)⁻¹ * (f x - f a)) (𝓝[>] a) (𝓝 d) :=
    ((hasDerivAt_iff_tendsto_slope.mp hf).mono_left
      (nhdsWithin_mono a fun _ hx ↦ ne_of_gt hx)).congr fun x ↦ by
      simp [slope_def_field, div_eq_inv_mul]
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hts (Iio_mem_nhds hd))
  let x : ℝ := min ((a + b) / 2) (a + δ / 2)
  have hax : a < x := lt_min (by linarith) (by linarith)
  have hxb : x < b := min_lt_of_left_lt (by linarith)
  have hxmem : x ∈ Metric.ball a δ ∩ Set.Ioi a :=
    ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hax)]
        have hax2 : x ≤ a + δ / 2 := min_le_right _ _
        linarith, hax⟩
  have hlt := hball hxmem
  change (x - a)⁻¹ * (f x - f a) < 0 at hlt
  have hinv_pos : 0 < (x - a)⁻¹ := inv_pos.mpr (sub_pos.mpr hax)
  have hfx_neg : f x < 0 := by
    by_contra! hge
    have hnn : 0 ≤ (x - a)⁻¹ * (f x - f a) :=
      mul_nonneg hinv_pos.le (by linarith [hfa])
    linarith
  exact ⟨x, ⟨hax, hxb⟩, hfx_neg⟩

private lemma intervalIntegral_inv_pos {n : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hnCont : Continuous n) (hnPos : ∀ x ∈ Set.Icc a b, 0 < n x) :
    0 < ∫ x in a..b, (n x)⁻¹ := by
  have hInvCont : ContinuousOn (fun x ↦ (n x)⁻¹) (Set.Icc a b) :=
    hnCont.continuousOn.inv₀ fun x hx ↦ (hnPos x hx).ne'
  obtain ⟨x₀, hx₀, hx₀Min⟩ := (isCompact_Icc (a := a) (b := b)).exists_isMinOn
    ⟨a, Set.left_mem_Icc.mpr hab.le⟩ hInvCont
  have hc_pos : 0 < (n x₀)⁻¹ := inv_pos.mpr (hnPos x₀ hx₀)
  have hmono := intervalIntegral.integral_mono_on hab.le
    (continuousOn_const.intervalIntegrable_of_Icc (μ := volume) hab.le)
    (hInvCont.intervalIntegrable_of_Icc (μ := volume) hab.le) fun x hx ↦ hx₀Min hx
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hlhs : 0 < (b - a) * (n x₀)⁻¹ := mul_pos (sub_pos.mpr hab) hc_pos
  linarith

private lemma boltzmann_first_integral {a b eta T0 : ℝ}
    {n phi : ℝ → ℝ} (hn : ContDiff ℝ 2 n) (hphi : ContDiff ℝ 2 phi)
    (hEq : ∀ x ∈ Set.Icc a b, eta * deriv (fun y ↦ n y * deriv phi y) x = T0 * deriv (deriv n) x) :
    ∃ C : ℝ, ∀ x ∈ Set.Icc a b, T0 * deriv n x - eta * n x * deriv phi x = C := by
  let g : ℝ → ℝ := fun y ↦ T0 * deriv n y - eta * (n y * deriv phi y)
  have hgC1 : ContDiff ℝ 1 g :=
    (contDiff_const.mul (contDiff_one_deriv hn)).sub
      (contDiff_const.mul ((hn.of_le (by norm_num)).mul (contDiff_one_deriv hphi)))
  have hg_deriv : ∀ x ∈ Set.Icc a b, deriv g x = 0 := fun x hx ↦ by
    have hd := ((diff_deriv_of_c2 hn x).hasDerivAt.const_mul T0).fun_sub
      (((diff_of_c2 hn x).fun_mul (diff_deriv_of_c2 hphi x)).hasDerivAt.const_mul eta)
    rw [hd.deriv]; linarith [hEq x hx]
  refine ⟨g a, fun x hx ↦ ?_⟩
  have hz := eq_zero_on_Icc_of_deriv_zero (hgC1.sub contDiff_const) (sub_self (g a))
    (fun y hy ↦ by rw [deriv_sub_const]; exact hg_deriv y hy) x hx
  dsimp only [g] at hz
  linarith

private lemma log_potential_hasDerivAt {a b eta T0 C : ℝ} {n phi : ℝ → ℝ}
    (hn : ContDiff ℝ 2 n) (hphi : ContDiff ℝ 2 phi)
    (hnPos : ∀ x ∈ Set.Icc a b, 0 < n x)
    (hC : ∀ x ∈ Set.Icc a b, T0 * deriv n x - eta * n x * deriv phi x = C) :
    ∀ x ∈ Set.Icc a b,
      HasDerivAt (fun y ↦ T0 * Real.log (n y) - eta * phi y) (C / n x) x := fun x hx ↦ by
  have hd := (((diff_of_c2 hn x).hasDerivAt.log (hnPos x hx).ne').const_mul T0).fun_sub
    ((diff_of_c2 hphi x).hasDerivAt.const_mul eta)
  refine hd.congr_deriv ?_
  have hCx := hC x hx
  field_simp [(hnPos x hx).ne']
  linarith

private lemma elliptic_const_not_lt {a b eta T0 a0 C₁ C₂ : ℝ} (hab : a < b) (heta : 0 < eta)
    (hT0 : 0 < T0) (ha0 : 0 < a0) {nI n₁ phi₁ n₂ phi₂ : ℝ → ℝ}
    (hn₁ : ContDiff ℝ 2 n₁) (hphi₁ : ContDiff ℝ 2 phi₁)
    (hn₂ : ContDiff ℝ 2 n₂) (hphi₂ : ContDiff ℝ 2 phi₂)
    (hn₁Pos : ∀ x ∈ Set.Icc a b, 0 < n₁ x) (hn₂Pos : ∀ x ∈ Set.Icc a b, 0 < n₂ x)
    (hC₁ : ∀ x ∈ Set.Icc a b, T0 * deriv n₁ x - eta * n₁ x * deriv phi₁ x = C₁)
    (hC₂ : ∀ x ∈ Set.Icc a b, T0 * deriv n₂ x - eta * n₂ x * deriv phi₂ x = C₂)
    (hP₁ : ∀ x ∈ Set.Icc a b, a0 * deriv (deriv phi₁) x = n₁ x - nI x)
    (hP₂ : ∀ x ∈ Set.Icc a b, a0 * deriv (deriv phi₂) x = n₂ x - nI x)
    (hbna : n₁ a = n₂ a) (hbnb : n₁ b = n₂ b) (hbpa : phi₁ a = phi₂ a) (hbpb : phi₁ b = phi₂ b)
    (hC_lt : C₁ < C₂) (hSign : 0 < C₁ ∨ C₂ < 0) : False := by
  let du : ℝ → ℝ := fun x ↦ (T0 * Real.log (n₁ x) - eta * phi₁ x) -
    (T0 * Real.log (n₂ x) - eta * phi₂ x)
  let dphi : ℝ → ℝ := fun x ↦ phi₁ x - phi₂ x
  have hdu_a : du a = 0 := by simp [du, hbna, hbpa]
  have hdu_b : du b = 0 := by simp [du, hbnb, hbpb]
  have hdphi_a : dphi a = 0 := sub_eq_zero.mpr hbpa
  have hdphi_b : dphi b = 0 := sub_eq_zero.mpr hbpb
  have hdu_d : ∀ x ∈ Set.Icc a b, HasDerivAt du (C₁ / n₁ x - C₂ / n₂ x) x := fun x hx ↦
    (log_potential_hasDerivAt hn₁ hphi₁ hn₁Pos hC₁ x hx).fun_sub
      (log_potential_hasDerivAt hn₂ hphi₂ hn₂Pos hC₂ x hx)
  have hdu_cont : ContinuousOn du (Set.Icc a b) := fun x hx ↦
    (hdu_d x hx).continuousAt.continuousWithinAt
  have hdphiC2 : ContDiff ℝ 2 dphi := hphi₁.sub hphi₂
  have hdphi_cont : ContinuousOn dphi (Set.Icc a b) := hdphiC2.continuous.continuousOn
  have hd2_eq : ∀ x ∈ Set.Icc a b, a0 * deriv (deriv dphi) x = n₁ x - n₂ x := fun x hx ↦ by
    have hsub : deriv (deriv dphi) x = deriv (deriv phi₁) x - deriv (deriv phi₂) x := by
      rw [show deriv dphi = fun y ↦ deriv phi₁ y - deriv phi₂ y from
        funext fun y ↦ deriv_fun_sub (diff_of_c2 hphi₁ y) (diff_of_c2 hphi₂ y)]
      exact deriv_fun_sub (diff_deriv_of_c2 hphi₁ x) (diff_deriv_of_c2 hphi₂ x)
    rw [hsub]; linarith [hP₁ x hx, hP₂ x hx]
  rcases hSign with hC1_pos | hC2_neg
  · have hderiv_b : C₁ / n₁ b - C₂ / n₂ b < 0 := by
      rw [hbnb, ← sub_div]; exact div_neg_of_neg_of_pos (sub_neg.mpr hC_lt)
        (hn₂Pos b (Set.right_mem_Icc.mpr hab.le))
    obtain ⟨xPlus, hxPlus, hxPlus_pos⟩ := exists_pos_of_hasDerivAt_neg_right hab hdu_b hderiv_b
      (hdu_d b (Set.right_mem_Icc.mpr hab.le))
    obtain ⟨xm, hxm_mem, hxm_max⟩ := (isCompact_Icc (a := a) (b := b)).exists_isMaxOn
      ⟨a, Set.left_mem_Icc.mpr hab.le⟩ hdu_cont
    have hxm_pos : 0 < du xm :=
      lt_of_lt_of_le hxPlus_pos (hxm_max (Set.Ioo_subset_Icc_self hxPlus))
    have hxm_Ioo : xm ∈ Set.Ioo a b := by
      refine ⟨lt_of_le_of_ne hxm_mem.1 ?_, lt_of_le_of_ne hxm_mem.2 ?_⟩
      · rintro rfl; linarith [hdu_a]
      · rintro rfl; linarith [hdu_b]
    have hxm_lmax : IsLocalMax du xm :=
      (hxm_max.of_subset Set.Ioo_subset_Icc_self).isLocalMax (Ioo_mem_nhds hxm_Ioo.1 hxm_Ioo.2)
    have hxm_d0 : C₁ / n₁ xm - C₂ / n₂ xm = 0 :=
      hxm_lmax.hasDerivAt_eq_zero (hdu_d xm hxm_mem)
    have hn_lt : n₁ xm < n₂ xm := by
      have h1pos := hn₁Pos xm hxm_mem
      have h2pos := hn₂Pos xm hxm_mem
      have heq : C₁ * n₂ xm = C₂ * n₁ xm := by
        have h0 := congrArg (· * (n₁ xm * n₂ xm)) hxm_d0
        field_simp [h1pos.ne', h2pos.ne'] at h0; linarith
      nlinarith
    have hlog_neg : Real.log (n₁ xm) - Real.log (n₂ xm) < 0 :=
      sub_neg.mpr (Real.log_lt_log (hn₁Pos xm hxm_mem) hn_lt)
    have hdphi_xm_neg : dphi xm < 0 := by
      have h1 : eta * dphi xm = T0 * (Real.log (n₁ xm) - Real.log (n₂ xm)) - du xm := by
        dsimp only [du, dphi]; ring
      have h2 : T0 * (Real.log (n₁ xm) - Real.log (n₂ xm)) < 0 :=
        mul_neg_of_pos_of_neg hT0 hlog_neg
      nlinarith
    obtain ⟨ym, hym_mem, hym_min⟩ := (isCompact_Icc (a := a) (b := b)).exists_isMinOn
      ⟨a, Set.left_mem_Icc.mpr hab.le⟩ hdphi_cont
    have hym_neg : dphi ym < 0 := lt_of_le_of_lt (hym_min hxm_mem) hdphi_xm_neg
    have hym_Ioo : ym ∈ Set.Ioo a b := by
      refine ⟨lt_of_le_of_ne hym_mem.1 ?_, lt_of_le_of_ne hym_mem.2 ?_⟩
      · rintro rfl; linarith [hdphi_a]
      · rintro rfl; linarith [hdphi_b]
    have hym_lmin : IsLocalMin dphi ym :=
      (hym_min.of_subset Set.Ioo_subset_Icc_self).isLocalMin (Ioo_mem_nhds hym_Ioo.1 hym_Ioo.2)
    have hd2_nn : 0 ≤ deriv (deriv dphi) ym := ContDiff.second_deriv_nonneg_of_isLocalMin
      (Eventually.of_forall fun z ↦ diff_of_c2 hdphiC2 z) (diff_deriv_of_c2 hdphiC2 ym) hym_lmin
    have hn_ym_le : n₂ ym ≤ n₁ ym := by
      have hprod : 0 ≤ a0 * deriv (deriv dphi) ym := mul_nonneg ha0.le hd2_nn
      linarith [hd2_eq ym hym_mem]
    have hlog_ym_nn : 0 ≤ Real.log (n₁ ym) - Real.log (n₂ ym) :=
      sub_nonneg.mpr (Real.log_le_log (hn₂Pos ym hym_mem) hn_ym_le)
    have hdu_ym_le : du ym ≤ du xm := hxm_max hym_mem
    have hdu_xm_lt : du xm < -(eta * dphi xm) := by
      have h1 : du xm = T0 * (Real.log (n₁ xm) - Real.log (n₂ xm)) - eta * dphi xm := by
        dsimp only [du, dphi]; ring
      have h2 : T0 * (Real.log (n₁ xm) - Real.log (n₂ xm)) < 0 :=
        mul_neg_of_pos_of_neg hT0 hlog_neg
      linarith
    have hdu_ym_ge : -(eta * dphi ym) ≤ du ym := by
      have h1 : du ym = T0 * (Real.log (n₁ ym) - Real.log (n₂ ym)) - eta * dphi ym := by
        dsimp only [du, dphi]; ring
      have h2 : 0 ≤ T0 * (Real.log (n₁ ym) - Real.log (n₂ ym)) :=
        mul_nonneg hT0.le hlog_ym_nn
      linarith
    have hphi_comp : eta * dphi ym ≤ eta * dphi xm :=
      mul_le_mul_of_nonneg_left (hym_min hxm_mem) heta.le
    linarith
  · have hderiv_a : C₁ / n₁ a - C₂ / n₂ a < 0 := by
      rw [hbna, ← sub_div]; exact div_neg_of_neg_of_pos (sub_neg.mpr hC_lt)
        (hn₂Pos a (Set.left_mem_Icc.mpr hab.le))
    obtain ⟨xMinus, hxMinus, hxMinus_neg⟩ := exists_neg_of_hasDerivAt_neg_left hab hdu_a hderiv_a
      (hdu_d a (Set.left_mem_Icc.mpr hab.le))
    obtain ⟨xm, hxm_mem, hxm_min⟩ := (isCompact_Icc (a := a) (b := b)).exists_isMinOn
      ⟨a, Set.left_mem_Icc.mpr hab.le⟩ hdu_cont
    have hxm_neg : du xm < 0 :=
      lt_of_le_of_lt (hxm_min (Set.Ioo_subset_Icc_self hxMinus)) hxMinus_neg
    have hxm_Ioo : xm ∈ Set.Ioo a b := by
      refine ⟨lt_of_le_of_ne hxm_mem.1 ?_, lt_of_le_of_ne hxm_mem.2 ?_⟩
      · rintro rfl; linarith [hdu_a]
      · rintro rfl; linarith [hdu_b]
    have hxm_lmin : IsLocalMin du xm :=
      (hxm_min.of_subset Set.Ioo_subset_Icc_self).isLocalMin (Ioo_mem_nhds hxm_Ioo.1 hxm_Ioo.2)
    have hxm_d0 : C₁ / n₁ xm - C₂ / n₂ xm = 0 :=
      hxm_lmin.hasDerivAt_eq_zero (hdu_d xm hxm_mem)
    have hn_gt : n₂ xm < n₁ xm := by
      have h1pos := hn₁Pos xm hxm_mem
      have h2pos := hn₂Pos xm hxm_mem
      have heq : C₁ * n₂ xm = C₂ * n₁ xm := by
        have h0 := congrArg (· * (n₁ xm * n₂ xm)) hxm_d0
        field_simp [h1pos.ne', h2pos.ne'] at h0; linarith
      nlinarith
    have hlog_pos : 0 < Real.log (n₁ xm) - Real.log (n₂ xm) :=
      sub_pos.mpr (Real.log_lt_log (hn₂Pos xm hxm_mem) hn_gt)
    have hdphi_xm_pos : 0 < dphi xm := by
      have h1 : eta * dphi xm = T0 * (Real.log (n₁ xm) - Real.log (n₂ xm)) - du xm := by
        dsimp only [du, dphi]; ring
      have h2 : 0 < T0 * (Real.log (n₁ xm) - Real.log (n₂ xm)) :=
        mul_pos hT0 hlog_pos
      nlinarith
    obtain ⟨ym, hym_mem, hym_max⟩ := (isCompact_Icc (a := a) (b := b)).exists_isMaxOn
      ⟨a, Set.left_mem_Icc.mpr hab.le⟩ hdphi_cont
    have hym_pos : 0 < dphi ym := lt_of_lt_of_le hdphi_xm_pos (hym_max hxm_mem)
    have hym_Ioo : ym ∈ Set.Ioo a b := by
      refine ⟨lt_of_le_of_ne hym_mem.1 ?_, lt_of_le_of_ne hym_mem.2 ?_⟩
      · rintro rfl; linarith [hdphi_a]
      · rintro rfl; linarith [hdphi_b]
    have hym_lmax : IsLocalMax dphi ym :=
      (hym_max.of_subset Set.Ioo_subset_Icc_self).isLocalMax (Ioo_mem_nhds hym_Ioo.1 hym_Ioo.2)
    have hd2_np : deriv (deriv dphi) ym ≤ 0 := ContDiff.second_deriv_nonpos_of_isLocalMax
      (Eventually.of_forall fun z ↦ diff_of_c2 hdphiC2 z) (diff_deriv_of_c2 hdphiC2 ym) hym_lmax
    have hn_ym_ge : n₁ ym ≤ n₂ ym := by
      have hprod : a0 * deriv (deriv dphi) ym ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha0.le hd2_np
      linarith [hd2_eq ym hym_mem]
    have hlog_ym_np : Real.log (n₁ ym) - Real.log (n₂ ym) ≤ 0 :=
      sub_nonpos.mpr (Real.log_le_log (hn₁Pos ym hym_mem) hn_ym_ge)
    have hdu_ym_ge : du xm ≤ du ym := hxm_min hym_mem
    have hdu_xm_gt : -(eta * dphi xm) < du xm := by
      have h1 : du xm = T0 * (Real.log (n₁ xm) - Real.log (n₂ xm)) - eta * dphi xm := by
        dsimp only [du, dphi]; ring
      have h2 : 0 < T0 * (Real.log (n₁ xm) - Real.log (n₂ xm)) :=
        mul_pos hT0 hlog_pos
      linarith
    have hdu_ym_le : du ym ≤ -(eta * dphi ym) := by
      have h1 : du ym = T0 * (Real.log (n₁ ym) - Real.log (n₂ ym)) - eta * dphi ym := by
        dsimp only [du, dphi]; ring
      have h2 : T0 * (Real.log (n₁ ym) - Real.log (n₂ ym)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hT0.le hlog_ym_np
      linarith
    have hphi_comp : eta * dphi xm ≤ eta * dphi ym :=
      mul_le_mul_of_nonneg_left (hym_max hxm_mem) heta.le
    linarith

private lemma ode_eq_of_eq_at_interior {a b eta T0 a0 C y0 : ℝ} (hT0 : 0 < T0)
    (ha0 : 0 < a0) (hy0 : y0 ∈ Set.Ioo a b) {nI n₁ phi₁ n₂ phi₂ : ℝ → ℝ}
    (hn₁ : ContDiff ℝ 2 n₁) (hphi₁ : ContDiff ℝ 2 phi₁)
    (hn₂ : ContDiff ℝ 2 n₂) (hphi₂ : ContDiff ℝ 2 phi₂)
    (hC₁ : ∀ x ∈ Set.Icc a b, T0 * deriv n₁ x - eta * n₁ x * deriv phi₁ x = C)
    (hC₂ : ∀ x ∈ Set.Icc a b, T0 * deriv n₂ x - eta * n₂ x * deriv phi₂ x = C)
    (hP₁ : ∀ x ∈ Set.Icc a b, a0 * deriv (deriv phi₁) x = n₁ x - nI x)
    (hP₂ : ∀ x ∈ Set.Icc a b, a0 * deriv (deriv phi₂) x = n₂ x - nI x)
    (hy_n : n₁ y0 = n₂ y0) (hy_dp : deriv phi₁ y0 = deriv phi₂ y0) :
    ∀ x ∈ Set.Icc a b, n₁ x = n₂ x ∧ deriv phi₁ x = deriv phi₂ x := by
  obtain ⟨Mn₁, hMn₁⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    (s := Set.Icc a b) hn₁.continuous.continuousOn
  obtain ⟨Mn₂, hMn₂⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    (s := Set.Icc a b) hn₂.continuous.continuousOn
  obtain ⟨Mp₁, hMp₁⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    (s := Set.Icc a b) (cont_deriv_of_c2 hphi₁).continuousOn
  obtain ⟨Mp₂, hMp₂⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    (s := Set.Icc a b) (cont_deriv_of_c2 hphi₂).continuousOn
  let M0 : ℝ := max 0 (max (max Mn₁ Mn₂) (max Mp₁ Mp₂))
  have hM0_nn : 0 ≤ M0 := le_max_left 0 _
  let s : ℝ → Set (ℝ × ℝ) := fun _ ↦ Metric.closedBall (0 : ℝ × ℝ) M0
  let v : ℝ → ℝ × ℝ → ℝ × ℝ := fun x p ↦ ((eta * p.1 * p.2 + C) / T0, (p.1 - nI x) / a0)
  let K : ℝ≥0 := ⟨(|eta| * (2 * M0)) / T0 + a0⁻¹, by positivity⟩
  let f : ℝ → ℝ × ℝ := fun x ↦ (n₁ x, deriv phi₁ x)
  let g : ℝ → ℝ × ℝ := fun x ↦ (n₂ x, deriv phi₂ x)
  have hv : ∀ t ∈ Set.Ioo a b, LipschitzOnWith K (v t) (s t) := fun t _ ↦ by
    refine LipschitzOnWith.of_dist_le_mul fun p hp q hq ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hp hq
    have hp1 : |p.1| ≤ M0 := (le_max_left ‖p.1‖ ‖p.2‖).trans hp
    have hq1 : |q.1| ≤ M0 := (le_max_left ‖q.1‖ ‖q.2‖).trans hq
    have hp2 : |p.2| ≤ M0 := (le_max_right ‖p.1‖ ‖p.2‖).trans hp
    have hq2 : |q.2| ≤ M0 := (le_max_right ‖q.1‖ ‖q.2‖).trans hq
    have hd1 : |p.1 - q.1| ≤ dist p q := le_max_left _ _
    have hd2 : |p.2 - q.2| ≤ dist p q := le_max_right _ _
    have hdiff1 : |(eta * p.1 * p.2 + C) / T0 - (eta * q.1 * q.2 + C) / T0| ≤
        K * dist p q := by
      rw [show (eta * p.1 * p.2 + C) / T0 - (eta * q.1 * q.2 + C) / T0 =
          eta * ((p.1 - q.1) * p.2 + q.1 * (p.2 - q.2)) / T0 by ring,
        abs_div, abs_of_pos hT0, abs_mul]
      calc |eta| * |(p.1 - q.1) * p.2 + q.1 * (p.2 - q.2)| / T0
          ≤ |eta| * (|(p.1 - q.1) * p.2| + |q.1 * (p.2 - q.2)|) / T0 := by
            gcongr; exact abs_add_le _ _
        _ = |eta| * (|p.1 - q.1| * |p.2| + |q.1| * |p.2 - q.2|) / T0 := by
            rw [abs_mul, abs_mul]
        _ ≤ |eta| * (dist p q * M0 + M0 * dist p q) / T0 := by gcongr
        _ = ((|eta| * (2 * M0)) / T0) * dist p q := by ring
        _ ≤ (K : ℝ) * dist p q := by
            dsimp only [K, NNReal.coe_mk]
            exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) dist_nonneg
    have hdiff2 : |(p.1 - nI t) / a0 - (q.1 - nI t) / a0| ≤ K * dist p q := by
      rw [show (p.1 - nI t) / a0 - (q.1 - nI t) / a0 = (p.1 - q.1) / a0 by ring,
        abs_div, abs_of_pos ha0, div_eq_inv_mul]
      calc a0⁻¹ * |p.1 - q.1| ≤ a0⁻¹ * dist p q := by gcongr
        _ ≤ (K : ℝ) * dist p q := by
            dsimp only [K, NNReal.coe_mk]
            exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) dist_nonneg
    rw [Prod.dist_eq]; simp only [Real.dist_eq]
    exact max_le hdiff1 hdiff2
  have hf_cont : ContinuousOn f (Set.Icc a b) :=
    hn₁.continuous.continuousOn.prodMk (cont_deriv_of_c2 hphi₁).continuousOn
  have hg_cont : ContinuousOn g (Set.Icc a b) :=
    hn₂.continuous.continuousOn.prodMk (cont_deriv_of_c2 hphi₂).continuousOn
  have hf_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt f (v t (f t)) t := fun t ht ↦ by
    have hmem := Set.Ioo_subset_Icc_self ht
    have h1 := ((diff_of_c2 hn₁ t).hasDerivAt).congr_deriv
      (show deriv n₁ t = (eta * n₁ t * deriv phi₁ t + C) / T0 by
        have hCt := hC₁ t hmem; field_simp [hT0.ne']; linarith)
    have h2 := ((diff_deriv_of_c2 hphi₁ t).hasDerivAt).congr_deriv
      (show deriv (deriv phi₁) t = (n₁ t - nI t) / a0 by
        have hPt := hP₁ t hmem; field_simp [ha0.ne']; linarith)
    exact h1.prodMk h2
  have hg_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt g (v t (g t)) t := fun t ht ↦ by
    have hmem := Set.Ioo_subset_Icc_self ht
    have h1 := ((diff_of_c2 hn₂ t).hasDerivAt).congr_deriv
      (show deriv n₂ t = (eta * n₂ t * deriv phi₂ t + C) / T0 by
        have hCt := hC₂ t hmem; field_simp [hT0.ne']; linarith)
    have h2 := ((diff_deriv_of_c2 hphi₂ t).hasDerivAt).congr_deriv
      (show deriv (deriv phi₂) t = (n₂ t - nI t) / a0 by
        have hPt := hP₂ t hmem; field_simp [ha0.ne']; linarith)
    exact h1.prodMk h2
  have hfs : ∀ t ∈ Set.Ioo a b, f t ∈ s t := fun t ht ↦ by
    have hmem := Set.Ioo_subset_Icc_self ht
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    exact max_le
      ((hMn₁ t hmem).trans
        ((le_max_left Mn₁ Mn₂).trans ((le_max_left _ _).trans (le_max_right 0 _))))
      ((hMp₁ t hmem).trans
        ((le_max_left Mp₁ Mp₂).trans ((le_max_right _ _).trans (le_max_right 0 _))))
  have hgs : ∀ t ∈ Set.Ioo a b, g t ∈ s t := fun t ht ↦ by
    have hmem := Set.Ioo_subset_Icc_self ht
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    exact max_le
      ((hMn₂ t hmem).trans
        ((le_max_right Mn₁ Mn₂).trans ((le_max_left _ _).trans (le_max_right 0 _))))
      ((hMp₂ t hmem).trans
        ((le_max_right Mp₁ Mp₂).trans ((le_max_right _ _).trans (le_max_right 0 _))))
  have heq : f y0 = g y0 := Prod.ext hy_n hy_dp
  have hEqOn := ODE_solution_unique_of_mem_Icc hv hy0 hf_cont hf_deriv hfs hg_cont hg_deriv hgs heq
  intro x hx
  have hpx := congrArg Prod.fst (hEqOn hx)
  have hqx := congrArg Prod.snd (hEqOn hx)
  exact ⟨hpx, hqx⟩

private lemma du_eq_zero_of_same_const {a b eta T0 a0 C : ℝ} (hab : a < b) (heta : 0 < eta)
    (hT0 : 0 < T0) (ha0 : 0 < a0) {nI n₁ phi₁ n₂ phi₂ : ℝ → ℝ}
    (hn₁ : ContDiff ℝ 2 n₁) (hphi₁ : ContDiff ℝ 2 phi₁)
    (hn₂ : ContDiff ℝ 2 n₂) (hphi₂ : ContDiff ℝ 2 phi₂)
    (hn₁Pos : ∀ x ∈ Set.Icc a b, 0 < n₁ x) (hn₂Pos : ∀ x ∈ Set.Icc a b, 0 < n₂ x)
    (hC₁ : ∀ x ∈ Set.Icc a b, T0 * deriv n₁ x - eta * n₁ x * deriv phi₁ x = C)
    (hC₂ : ∀ x ∈ Set.Icc a b, T0 * deriv n₂ x - eta * n₂ x * deriv phi₂ x = C)
    (hP₁ : ∀ x ∈ Set.Icc a b, a0 * deriv (deriv phi₁) x = n₁ x - nI x)
    (hP₂ : ∀ x ∈ Set.Icc a b, a0 * deriv (deriv phi₂) x = n₂ x - nI x)
    (hbna : n₁ a = n₂ a) (hbnb : n₁ b = n₂ b) (hbpa : phi₁ a = phi₂ a) (hbpb : phi₁ b = phi₂ b) :
    ∀ x ∈ Set.Icc a b,
      (T0 * Real.log (n₁ x) - eta * phi₁ x) - (T0 * Real.log (n₂ x) - eta * phi₂ x) = 0 := by
  let du : ℝ → ℝ := fun x ↦ (T0 * Real.log (n₁ x) - eta * phi₁ x) -
    (T0 * Real.log (n₂ x) - eta * phi₂ x)
  let dphi : ℝ → ℝ := fun x ↦ phi₁ x - phi₂ x
  have hdu_a : du a = 0 := by simp [du, hbna, hbpa]
  have hdu_b : du b = 0 := by simp [du, hbnb, hbpb]
  have hdphi_a : dphi a = 0 := sub_eq_zero.mpr hbpa
  have hdphi_b : dphi b = 0 := sub_eq_zero.mpr hbpb
  have hdu_d : ∀ x ∈ Set.Icc a b, HasDerivAt du (C / n₁ x - C / n₂ x) x := fun x hx ↦
    (log_potential_hasDerivAt hn₁ hphi₁ hn₁Pos hC₁ x hx).fun_sub
      (log_potential_hasDerivAt hn₂ hphi₂ hn₂Pos hC₂ x hx)
  have hdu_cont : ContinuousOn du (Set.Icc a b) := fun x hx ↦
    (hdu_d x hx).continuousAt.continuousWithinAt
  have hdphiC2 : ContDiff ℝ 2 dphi := hphi₁.sub hphi₂
  have hdphi_cont : ContinuousOn dphi (Set.Icc a b) := hdphiC2.continuous.continuousOn
  have hd2_eq : ∀ x ∈ Set.Icc a b, a0 * deriv (deriv dphi) x = n₁ x - n₂ x := fun x hx ↦ by
    have hsub : deriv (deriv dphi) x = deriv (deriv phi₁) x - deriv (deriv phi₂) x := by
      rw [show deriv dphi = fun y ↦ deriv phi₁ y - deriv phi₂ y from
        funext fun y ↦ deriv_fun_sub (diff_of_c2 hphi₁ y) (diff_of_c2 hphi₂ y)]
      exact deriv_fun_sub (diff_deriv_of_c2 hphi₁ x) (diff_deriv_of_c2 hphi₂ x)
    rw [hsub]; linarith [hP₁ x hx, hP₂ x hx]
  by_cases hC0 : C = 0
  · subst hC0
    intro x hx
    have hder0 : ∀ y ∈ Set.uIcc a x, HasDerivAt du 0 y := fun y hy ↦ by
      rw [Set.uIcc_of_le hx.1] at hy
      simpa using hdu_d y ⟨hy.1, hy.2.trans hx.2⟩
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hder0
      intervalIntegrable_const
    rw [intervalIntegral.integral_zero, hdu_a, sub_zero] at hint
    exact hint.symm
  · by_contra! hne
    rcases hne with ⟨x₀, hx₀, hx₀_ne⟩
    have hcontra : ∀ y0 ∈ Set.Ioo a b, n₁ y0 = n₂ y0 → deriv phi₁ y0 = deriv phi₂ y0 → False :=
      fun y0 hy0 hyn hydp ↦ by
        have hode := ode_eq_of_eq_at_interior hT0 ha0 hy0 hn₁ hphi₁ hn₂ hphi₂
          hC₁ hC₂ hP₁ hP₂ hyn hydp
        have hdphi_x0 : dphi x₀ = 0 := by
          have hdphi'_0 : ∀ z ∈ Set.Icc a b, deriv dphi z = 0 := fun z hz ↦ by
            rw [deriv_fun_sub (diff_of_c2 hphi₁ z) (diff_of_c2 hphi₂ z), (hode z hz).2, sub_self]
          exact eq_zero_on_Icc_of_deriv_zero (hdphiC2.of_le (by norm_num)) hdphi_a hdphi'_0 x₀ hx₀
        have hnx0 : n₁ x₀ = n₂ x₀ := (hode x₀ hx₀).1
        have hdu0 : du x₀ = 0 := by
          dsimp only [du]; rw [hnx0]; dsimp only [dphi] at hdphi_x0; rw [sub_eq_zero.mp hdphi_x0]
          ring
        exact hx₀_ne hdu0
    rcases lt_or_gt_of_ne hx₀_ne with hneg | hpos
    · obtain ⟨xm, hxm_mem, hxm_min⟩ := (isCompact_Icc (a := a) (b := b)).exists_isMinOn
        ⟨a, Set.left_mem_Icc.mpr hab.le⟩ hdu_cont
      have hxm_neg : du xm < 0 := lt_of_le_of_lt (hxm_min hx₀) hneg
      have hxm_Ioo : xm ∈ Set.Ioo a b := by
        refine ⟨lt_of_le_of_ne hxm_mem.1 ?_, lt_of_le_of_ne hxm_mem.2 ?_⟩
        · rintro rfl; linarith [hdu_a]
        · rintro rfl; linarith [hdu_b]
      have hxm_lmin : IsLocalMin du xm :=
        (hxm_min.of_subset Set.Ioo_subset_Icc_self).isLocalMin (Ioo_mem_nhds hxm_Ioo.1 hxm_Ioo.2)
      have hxm_d0 : C / n₁ xm - C / n₂ xm = 0 :=
        hxm_lmin.hasDerivAt_eq_zero (hdu_d xm hxm_mem)
      have hn_xm : n₁ xm = n₂ xm := by
        have h1pos := hn₁Pos xm hxm_mem; have h2pos := hn₂Pos xm hxm_mem
        have h0 := congrArg (· * (n₁ xm * n₂ xm)) hxm_d0
        field_simp [h1pos.ne', h2pos.ne'] at h0
        have hmul : C * (n₂ xm - n₁ xm) = 0 := by linarith
        linarith [(mul_eq_zero.mp hmul).resolve_left hC0]
      have hdphi_xm_pos : 0 < dphi xm := by
        have h1 : du xm = -(eta * dphi xm) := by
          dsimp only [du, dphi]; rw [hn_xm]; ring
        nlinarith
      obtain ⟨ym, hym_mem, hym_max⟩ := (isCompact_Icc (a := a) (b := b)).exists_isMaxOn
        ⟨a, Set.left_mem_Icc.mpr hab.le⟩ hdphi_cont
      have hym_pos : 0 < dphi ym := lt_of_lt_of_le hdphi_xm_pos (hym_max hxm_mem)
      have hym_Ioo : ym ∈ Set.Ioo a b := by
        refine ⟨lt_of_le_of_ne hym_mem.1 ?_, lt_of_le_of_ne hym_mem.2 ?_⟩
        · rintro rfl; linarith [hdphi_a]
        · rintro rfl; linarith [hdphi_b]
      have hym_lmax : IsLocalMax dphi ym :=
        (hym_max.of_subset Set.Ioo_subset_Icc_self).isLocalMax (Ioo_mem_nhds hym_Ioo.1 hym_Ioo.2)
      have hydp : deriv phi₁ ym = deriv phi₂ ym := by
        have h0 := hym_lmax.hasDerivAt_eq_zero (diff_of_c2 hdphiC2 ym).hasDerivAt
        rw [deriv_fun_sub (diff_of_c2 hphi₁ ym) (diff_of_c2 hphi₂ ym)] at h0
        linarith
      have hd2_np : deriv (deriv dphi) ym ≤ 0 := ContDiff.second_deriv_nonpos_of_isLocalMax
        (Eventually.of_forall fun z ↦ diff_of_c2 hdphiC2 z) (diff_deriv_of_c2 hdphiC2 ym) hym_lmax
      have hn_ym_le : n₁ ym ≤ n₂ ym := by
        have hprod : a0 * deriv (deriv dphi) ym ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha0.le hd2_np
        linarith [hd2_eq ym hym_mem]
      have hlog_ym_np : Real.log (n₁ ym) - Real.log (n₂ ym) ≤ 0 :=
        sub_nonpos.mpr (Real.log_le_log (hn₁Pos ym hym_mem) hn_ym_le)
      have hTlog_np : T0 * (Real.log (n₁ ym) - Real.log (n₂ ym)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hT0.le hlog_ym_np
      have hdu_xm_eq : du xm = -(eta * dphi xm) := by dsimp only [du, dphi]; rw [hn_xm]; ring
      have hdu_ym_ge : du xm ≤ du ym := hxm_min hym_mem
      have hdu_ym_eq : du ym = T0 * (Real.log (n₁ ym) - Real.log (n₂ ym)) - eta * dphi ym := by
        dsimp only [du, dphi]; ring
      have hphi_le : eta * dphi xm ≤ eta * dphi ym :=
        mul_le_mul_of_nonneg_left (hym_max hxm_mem) heta.le
      have hlog_eq : Real.log (n₁ ym) = Real.log (n₂ ym) := by
        have h0 : T0 * (Real.log (n₁ ym) - Real.log (n₂ ym)) = 0 := by linarith
        linarith [(mul_eq_zero.mp h0).resolve_left hT0.ne']
      have hyn : n₁ ym = n₂ ym :=
        (Real.log_injOn_pos (hn₁Pos ym hym_mem) (hn₂Pos ym hym_mem)) hlog_eq
      exact hcontra ym hym_Ioo hyn hydp
    · obtain ⟨xm, hxm_mem, hxm_max⟩ := (isCompact_Icc (a := a) (b := b)).exists_isMaxOn
        ⟨a, Set.left_mem_Icc.mpr hab.le⟩ hdu_cont
      have hxm_pos : 0 < du xm := lt_of_lt_of_le hpos (hxm_max hx₀)
      have hxm_Ioo : xm ∈ Set.Ioo a b := by
        refine ⟨lt_of_le_of_ne hxm_mem.1 ?_, lt_of_le_of_ne hxm_mem.2 ?_⟩
        · rintro rfl; linarith [hdu_a]
        · rintro rfl; linarith [hdu_b]
      have hxm_lmax : IsLocalMax du xm :=
        (hxm_max.of_subset Set.Ioo_subset_Icc_self).isLocalMax (Ioo_mem_nhds hxm_Ioo.1 hxm_Ioo.2)
      have hxm_d0 : C / n₁ xm - C / n₂ xm = 0 :=
        hxm_lmax.hasDerivAt_eq_zero (hdu_d xm hxm_mem)
      have hn_xm : n₁ xm = n₂ xm := by
        have h1pos := hn₁Pos xm hxm_mem; have h2pos := hn₂Pos xm hxm_mem
        have h0 := congrArg (· * (n₁ xm * n₂ xm)) hxm_d0
        field_simp [h1pos.ne', h2pos.ne'] at h0
        have hmul : C * (n₂ xm - n₁ xm) = 0 := by linarith
        linarith [(mul_eq_zero.mp hmul).resolve_left hC0]
      have hdphi_xm_neg : dphi xm < 0 := by
        have h1 : du xm = -(eta * dphi xm) := by
          dsimp only [du, dphi]; rw [hn_xm]; ring
        nlinarith
      obtain ⟨ym, hym_mem, hym_min⟩ := (isCompact_Icc (a := a) (b := b)).exists_isMinOn
        ⟨a, Set.left_mem_Icc.mpr hab.le⟩ hdphi_cont
      have hym_neg : dphi ym < 0 := lt_of_le_of_lt (hym_min hxm_mem) hdphi_xm_neg
      have hym_Ioo : ym ∈ Set.Ioo a b := by
        refine ⟨lt_of_le_of_ne hym_mem.1 ?_, lt_of_le_of_ne hym_mem.2 ?_⟩
        · rintro rfl; linarith [hdphi_a]
        · rintro rfl; linarith [hdphi_b]
      have hym_lmin : IsLocalMin dphi ym :=
        (hym_min.of_subset Set.Ioo_subset_Icc_self).isLocalMin (Ioo_mem_nhds hym_Ioo.1 hym_Ioo.2)
      have hydp : deriv phi₁ ym = deriv phi₂ ym := by
        have h0 := hym_lmin.hasDerivAt_eq_zero (diff_of_c2 hdphiC2 ym).hasDerivAt
        rw [deriv_fun_sub (diff_of_c2 hphi₁ ym) (diff_of_c2 hphi₂ ym)] at h0
        linarith
      have hd2_nn : 0 ≤ deriv (deriv dphi) ym := ContDiff.second_deriv_nonneg_of_isLocalMin
        (Eventually.of_forall fun z ↦ diff_of_c2 hdphiC2 z) (diff_deriv_of_c2 hdphiC2 ym) hym_lmin
      have hn_ym_ge : n₂ ym ≤ n₁ ym := by
        have hprod : 0 ≤ a0 * deriv (deriv dphi) ym := mul_nonneg ha0.le hd2_nn
        linarith [hd2_eq ym hym_mem]
      have hlog_ym_nn : 0 ≤ Real.log (n₁ ym) - Real.log (n₂ ym) :=
        sub_nonneg.mpr (Real.log_le_log (hn₂Pos ym hym_mem) hn_ym_ge)
      have hTlog_nn : 0 ≤ T0 * (Real.log (n₁ ym) - Real.log (n₂ ym)) :=
        mul_nonneg hT0.le hlog_ym_nn
      have hdu_xm_eq : du xm = -(eta * dphi xm) := by dsimp only [du, dphi]; rw [hn_xm]; ring
      have hdu_ym_le : du ym ≤ du xm := hxm_max hym_mem
      have hdu_ym_eq : du ym = T0 * (Real.log (n₁ ym) - Real.log (n₂ ym)) - eta * dphi ym := by
        dsimp only [du, dphi]; ring
      have hphi_ge : eta * dphi ym ≤ eta * dphi xm :=
        mul_le_mul_of_nonneg_left (hym_min hxm_mem) heta.le
      have hlog_eq : Real.log (n₁ ym) = Real.log (n₂ ym) := by
        have h0 : T0 * (Real.log (n₁ ym) - Real.log (n₂ ym)) = 0 := by linarith
        linarith [(mul_eq_zero.mp h0).resolve_left hT0.ne']
      have hyn : n₁ ym = n₂ ym :=
        (Real.log_injOn_pos (hn₁Pos ym hym_mem) (hn₂Pos ym hym_mem)) hlog_eq
      exact hcontra ym hym_Ioo hyn hydp

end EllipticUniquenessHelpers

/-! ### 1. Uniform-in-`λ` Elliptic and Augmented Limit Dirichlet Uniqueness -/

section UniformNonDegeneracy

/-- Uniform-in-`λ` (`∀ λ : ℝ`, including `λ = 0` and `λ ≠ 0`) Dirichlet uniqueness for the
coupled elliptic--Poisson equations `\eqref{eq:aug:3:0}` and `\eqref{eq:aug:5:0}` on `[a, b]`
(`a < b`, `0 < η`, `0 < T0`, `0 < n₁, n₂` on `[a, b]`). -/
theorem augmented_elliptic_dirichlet_unique {lam eta T0 a b : ℝ}
    (hab : a < b) (heta : 0 < eta) (hT0 : 0 < T0)
    {nI n₁ phi₁ n₂ phi₂ : ℝ → ℝ}
    (hn₁Pos : ∀ x ∈ Set.Icc a b, 0 < n₁ x) (hn₂Pos : ∀ x ∈ Set.Icc a b, 0 < n₂ x)
    (hn₁ : ContDiff ℝ 2 n₁) (hphi₁ : ContDiff ℝ 2 phi₁)
    (hn₂ : ContDiff ℝ 2 n₂) (hphi₂ : ContDiff ℝ 2 phi₂)
    (hEll₁ : ∀ x ∈ Set.Icc a b, eta * deriv (fun y ↦ n₁ y * deriv phi₁ y) x =
      T0 * deriv (deriv n₁) x)
    (hEll₂ : ∀ x ∈ Set.Icc a b, eta * deriv (fun y ↦ n₂ y * deriv phi₂ y) x =
      T0 * deriv (deriv n₂) x)
    (hPoi₁ : ∀ x ∈ Set.Icc a b, n₁ x = nI x + lam ^ 2 * eta * deriv (deriv phi₁) x)
    (hPoi₂ : ∀ x ∈ Set.Icc a b, n₂ x = nI x + lam ^ 2 * eta * deriv (deriv phi₂) x)
    (hbna : n₁ a = n₂ a) (hbnb : n₁ b = n₂ b)
    (hbpa : phi₁ a = phi₂ a) (hbpb : phi₁ b = phi₂ b) :
    ∀ x ∈ Set.Icc a b, n₁ x = n₂ x ∧ phi₁ x = phi₂ x := by
  let dphi : ℝ → ℝ := fun x ↦ phi₁ x - phi₂ x
  have hdphiC2 : ContDiff ℝ 2 dphi := hphi₁.sub hphi₂
  have hdphi_a : dphi a = 0 := sub_eq_zero.mpr hbpa
  have hdphi_b : dphi b = 0 := sub_eq_zero.mpr hbpb
  by_cases hlam : lam = 0
  · subst hlam
    have hn_eq : ∀ x ∈ Set.Icc a b, n₁ x = n₂ x := fun x hx ↦ by
      have h1 := hPoi₁ x hx; have h2 := hPoi₂ x hx
      simp only [zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero] at h1 h2
      linarith
    have hdiv_zero_Ioo : ∀ x ∈ Set.Ioo a b, deriv (fun y ↦ n₁ y * deriv dphi y) x = 0 :=
      fun x hx ↦ by
        have hev_n : n₁ =ᶠ[𝓝 x] n₂ :=
          Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦
            hn_eq y (Set.Ioo_subset_Icc_self hy)
        have hev_prod : (fun y ↦ n₁ y * deriv phi₂ y) =ᶠ[𝓝 x] fun y ↦ n₂ y * deriv phi₂ y :=
          hev_n.mono fun y hy ↦ by dsimp only; rw [hy]
        have hev_dn : deriv n₁ =ᶠ[𝓝 x] deriv n₂ :=
          Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦
            Filter.EventuallyEq.deriv_eq
              (Filter.mem_of_superset (Ioo_mem_nhds hy.1 hy.2) fun z hz ↦
                hn_eq z (Set.Ioo_subset_Icc_self hz))
        have hdn2 : deriv (deriv n₁) x = deriv (deriv n₂) x := hev_dn.deriv_eq
        have hsub : (fun y ↦ n₁ y * deriv dphi y) =
            fun y ↦ n₁ y * deriv phi₁ y - n₁ y * deriv phi₂ y := funext fun y ↦ by
          rw [deriv_fun_sub (diff_of_c2 hphi₁ y) (diff_of_c2 hphi₂ y)]; ring
        rw [hsub, deriv_fun_sub ((diff_of_c2 hn₁ x).fun_mul (diff_deriv_of_c2 hphi₁ x))
          ((diff_of_c2 hn₁ x).fun_mul (diff_deriv_of_c2 hphi₂ x)), hev_prod.deriv_eq]
        have hE1 := hEll₁ x (Set.Ioo_subset_Icc_self hx)
        have hE2 := hEll₂ x (Set.Ioo_subset_Icc_self hx)
        have hmul : eta * (deriv (fun y ↦ n₁ y * deriv phi₁ y) x -
            deriv (fun y ↦ n₂ y * deriv phi₂ y) x) = 0 := by
          rw [mul_sub, hE1, hE2, hdn2, sub_self]
        exact (mul_eq_zero.mp hmul).resolve_left heta.ne'
    have hfluxC1 : ContDiff ℝ 1 (fun y ↦ n₁ y * deriv dphi y) :=
      (hn₁.of_le (by norm_num)).mul (contDiff_one_deriv hdphiC2)
    have hdiv_zero : ∀ x ∈ Set.Icc a b, deriv (fun y ↦ n₁ y * deriv dphi y) x = 0 :=
      continuous_eq_zero_on_Icc_of_Ioo hab (cont_deriv_of_c1 hfluxC1) hdiv_zero_Ioo
    let C : ℝ := n₁ a * deriv dphi a
    have hflux_C : ∀ x ∈ Set.Icc a b, n₁ x * deriv dphi x = C := fun x hx ↦ by
      have hz := eq_zero_on_Icc_of_deriv_zero (hfluxC1.sub contDiff_const) (sub_self C)
        (fun y hy ↦ by rw [deriv_sub_const]; exact hdiv_zero y hy) x hx
      linarith
    have hint_dphi : (∫ x in a..b, n₁ x * (deriv dphi x) ^ 2) = 0 := by
      have h1 : (fun x ↦ n₁ x * (deriv dphi x) ^ 2) =
          fun x ↦ (n₁ x * deriv dphi x) * deriv dphi x := funext fun _ ↦ by ring
      have hint_eq : (∫ x in a..b, n₁ x * (deriv dphi x) ^ 2) = ∫ x in a..b, C * deriv dphi x := by
        rw [h1]
        exact intervalIntegral.integral_congr fun x hx ↦ by
          rw [Set.uIcc_of_le hab.le] at hx; rw [hflux_C x hx]
      rw [hint_eq, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_deriv_eq_sub (fun x _ ↦ diff_of_c2 hdphiC2 x)
          ((cont_deriv_of_c2 hdphiC2).intervalIntegrable a b),
        hdphi_b, hdphi_a, sub_self, mul_zero]
    have hdphi'_0 : ∀ x ∈ Set.Icc a b, deriv dphi x = 0 := fun x hx ↦
      sq_eq_zero_iff.mp ((mul_eq_zero.mp (continuous_eq_zero_of_intervalIntegral_eq_zero hab
        (hn₁.continuous.mul ((cont_deriv_of_c2 hdphiC2).pow 2))
        (fun y hy ↦ mul_nonneg (hn₁Pos y hy).le (sq_nonneg _)) hint_dphi x hx)).resolve_left
        (hn₁Pos x hx).ne')
    have hdphi_0 := eq_zero_on_Icc_of_deriv_zero (hdphiC2.of_le (by norm_num)) hdphi_a hdphi'_0
    exact fun x hx ↦ ⟨hn_eq x hx, sub_eq_zero.mp (hdphi_0 x hx)⟩
  · let a0 : ℝ := lam ^ 2 * eta
    have ha0 : 0 < a0 := mul_pos (sq_pos_of_ne_zero hlam) heta
    have hP₁ : ∀ x ∈ Set.Icc a b, a0 * deriv (deriv phi₁) x = n₁ x - nI x := fun x hx ↦ by
      linarith [hPoi₁ x hx]
    have hP₂ : ∀ x ∈ Set.Icc a b, a0 * deriv (deriv phi₂) x = n₂ x - nI x := fun x hx ↦ by
      linarith [hPoi₂ x hx]
    obtain ⟨C₁, hC₁⟩ := boltzmann_first_integral hn₁ hphi₁ hEll₁
    obtain ⟨C₂, hC₂⟩ := boltzmann_first_integral hn₂ hphi₂ hEll₂
    have hI₁ : 0 < ∫ x in a..b, (n₁ x)⁻¹ := intervalIntegral_inv_pos hab hn₁.continuous hn₁Pos
    have hI₂ : 0 < ∫ x in a..b, (n₂ x)⁻¹ := intervalIntegral_inv_pos hab hn₂.continuous hn₂Pos
    have hC_int : C₁ * (∫ x in a..b, (n₁ x)⁻¹) = C₂ * (∫ x in a..b, (n₂ x)⁻¹) := by
      have hInt1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx ↦ log_potential_hasDerivAt hn₁ hphi₁ hn₁Pos hC₁ x (by
          rwa [Set.uIcc_of_le hab.le] at hx))
        ((continuousOn_const.div hn₁.continuous.continuousOn
          fun x hx ↦ (hn₁Pos x hx).ne').intervalIntegrable_of_Icc hab.le)
      have hInt2 := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx ↦ log_potential_hasDerivAt hn₂ hphi₂ hn₂Pos hC₂ x (by
          rwa [Set.uIcc_of_le hab.le] at hx))
        ((continuousOn_const.div hn₂.continuous.continuousOn
          fun x hx ↦ (hn₂Pos x hx).ne').intervalIntegrable_of_Icc hab.le)
      rw [show (fun x ↦ C₁ / n₁ x) = fun x ↦ C₁ * (n₁ x)⁻¹ from funext fun _ ↦ div_eq_mul_inv _ _,
        intervalIntegral.integral_const_mul] at hInt1
      rw [show (fun x ↦ C₂ / n₂ x) = fun x ↦ C₂ * (n₂ x)⁻¹ from funext fun _ ↦ div_eq_mul_inv _ _,
        intervalIntegral.integral_const_mul] at hInt2
      rw [hInt1, hInt2, hbnb, hbna, hbpb, hbpa]
    have hC_eq : C₁ = C₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hSign : 0 < C₁ ∨ C₂ < 0 := by
          rcases lt_trichotomy C₁ 0 with h1n | h1z | h1p
          · right
            by_contra! h2nn
            have hlhs : C₁ * (∫ x in a..b, (n₁ x)⁻¹) < 0 := mul_neg_of_neg_of_pos h1n hI₁
            have hrhs : 0 ≤ C₂ * (∫ x in a..b, (n₂ x)⁻¹) := mul_nonneg h2nn hI₂.le
            linarith
          · exfalso; subst h1z; rw [zero_mul] at hC_int
            have h2z := (mul_eq_zero.mp hC_int.symm).resolve_right hI₂.ne'
            linarith
          · exact Or.inl h1p
        exact elliptic_const_not_lt hab heta hT0 ha0 hn₁ hphi₁ hn₂ hphi₂ hn₁Pos hn₂Pos
          hC₁ hC₂ hP₁ hP₂ hbna hbnb hbpa hbpb hlt hSign
      · have hSign : 0 < C₂ ∨ C₁ < 0 := by
          rcases lt_trichotomy C₂ 0 with h2n | h2z | h2p
          · right
            by_contra! h1nn
            have hrhs : C₂ * (∫ x in a..b, (n₂ x)⁻¹) < 0 := mul_neg_of_neg_of_pos h2n hI₂
            have hlhs : 0 ≤ C₁ * (∫ x in a..b, (n₁ x)⁻¹) := mul_nonneg h1nn hI₁.le
            linarith
          · exfalso; subst h2z; rw [zero_mul] at hC_int
            have h1z := (mul_eq_zero.mp hC_int).resolve_right hI₁.ne'
            linarith
          · exact Or.inl h2p
        exact elliptic_const_not_lt hab heta hT0 ha0 hn₂ hphi₂ hn₁ hphi₁ hn₂Pos hn₁Pos
          hC₂ hC₁ hP₂ hP₁ hbna.symm hbnb.symm hbpa.symm hbpb.symm hgt hSign
    subst hC_eq
    have hdu_0 := du_eq_zero_of_same_const hab heta hT0 ha0 hn₁ hphi₁ hn₂ hphi₂ hn₁Pos hn₂Pos
      hC₁ hC₂ hP₁ hP₂ hbna hbnb hbpa hbpb
    have hibp : (∫ x in a..b, dphi x * (n₁ x - n₂ x)) =
        -(a0 * ∫ x in a..b, (deriv dphi x) ^ 2) := by
      have h_ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
        hdphiC2.continuous.continuousOn (cont_deriv_of_c2 hdphiC2).continuousOn
        (fun x _ ↦ (diff_of_c2 hdphiC2 x).hasDerivAt)
        (fun x _ ↦ (diff_deriv_of_c2 hdphiC2 x).hasDerivAt)
        ((cont_deriv_of_c2 hdphiC2).intervalIntegrable a b)
        ((cont_deriv2_of_c2 hdphiC2).intervalIntegrable a b)
      rw [hdphi_b, hdphi_a, zero_mul, zero_mul, sub_self, zero_sub] at h_ibp
      have hmul : (∫ x in a..b, dphi x * (n₁ x - n₂ x)) =
          a0 * ∫ x in a..b, dphi x * deriv (deriv dphi) x := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [Set.uIcc_of_le hab.le] at hx
        have hdsub : deriv (deriv dphi) x = deriv (deriv phi₁) x - deriv (deriv phi₂) x := by
          rw [show deriv dphi = fun y ↦ deriv phi₁ y - deriv phi₂ y from
            funext fun y ↦ deriv_fun_sub (diff_of_c2 hphi₁ y) (diff_of_c2 hphi₂ y)]
          exact deriv_fun_sub (diff_deriv_of_c2 hphi₁ x) (diff_deriv_of_c2 hphi₂ x)
        calc dphi x * (n₁ x - n₂ x)
            = dphi x * ((n₁ x - nI x) - (n₂ x - nI x)) := by ring
          _ = dphi x * (a0 * deriv (deriv phi₁) x - a0 * deriv (deriv phi₂) x) := by
                rw [← hP₁ x hx, ← hP₂ x hx]
          _ = a0 * (dphi x * deriv (deriv dphi) x) := by rw [hdsub]; ring
      rw [hmul, show (∫ x in a..b, dphi x * deriv (deriv dphi) x) =
          -(∫ x in a..b, deriv dphi x * deriv dphi x) from by linarith,
        show (fun x ↦ deriv dphi x * deriv dphi x) = fun x ↦ (deriv dphi x) ^ 2 from
          funext fun _ ↦ (sq _).symm]
      ring
    have hnonneg : ∀ x ∈ Set.Icc a b, 0 ≤ dphi x * (n₁ x - n₂ x) := fun x hx ↦ by
      have hdux := hdu_0 x hx
      have hphi_eq : dphi x = (T0 / eta) * (Real.log (n₁ x) - Real.log (n₂ x)) := by
        dsimp only [dphi]
        have h1 : eta * (phi₁ x - phi₂ x) = T0 * (Real.log (n₁ x) - Real.log (n₂ x)) := by
          linarith
        field_simp [heta.ne']; linarith
      rw [hphi_eq, mul_assoc]
      refine mul_nonneg (div_nonneg hT0.le heta.le) ?_
      rcases le_total (n₁ x) (n₂ x) with hle | hge
      · exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (Real.log_le_log (hn₁Pos x hx) hle)) (sub_nonpos.mpr hle)
      · exact mul_nonneg
          (sub_nonneg.mpr (Real.log_le_log (hn₂Pos x hx) hge)) (sub_nonneg.mpr hge)
    have hint_nn : 0 ≤ ∫ x in a..b, dphi x * (n₁ x - n₂ x) :=
      intervalIntegral.integral_nonneg hab.le hnonneg
    have hsq_nn : 0 ≤ ∫ x in a..b, (deriv dphi x) ^ 2 :=
      intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _
    have hint_sq0 : (∫ x in a..b, (deriv dphi x) ^ 2) = 0 := by nlinarith
    have hdphi'_0 : ∀ x ∈ Set.Icc a b, deriv dphi x = 0 := fun x hx ↦
      sq_eq_zero_iff.mp (continuous_eq_zero_of_intervalIntegral_eq_zero hab
        ((cont_deriv_of_c2 hdphiC2).pow 2) (fun _ _ ↦ sq_nonneg _) hint_sq0 x hx)
    have hdphi_0 := eq_zero_on_Icc_of_deriv_zero (hdphiC2.of_le (by norm_num)) hdphi_a hdphi'_0
    intro x hx
    have hpx := hdphi_0 x hx
    have hdux := hdu_0 x hx
    have hlog : Real.log (n₁ x) = Real.log (n₂ x) := by
      have h1 : T0 * (Real.log (n₁ x) - Real.log (n₂ x)) = 0 := by
        dsimp only [dphi] at hpx; linear_combination hdux + eta * hpx
      linarith [(mul_eq_zero.mp h1).resolve_left hT0.ne']
    exact ⟨(Real.log_injOn_pos (hn₁Pos x hx) (hn₂Pos x hx)) hlog, sub_eq_zero.mp hpx⟩

/-- Fixed-time slice Dirichlet uniqueness for `(n_e, φ, g_e)` in `SolvesAugmentedLimit1D`
uniformly for all `λ : ℝ` (including `λ = 0` and `λ ≠ 0`). -/
theorem solvesAugmentedLimit1D_elliptic_slice_unique {lam eta T0 a b t₀ : ℝ}
    (hab : a < b) (heta : 0 < eta) (hT0 : 0 < T0)
    {nI : ℝ → ℝ} {n₁ u₁ L₁ phi₁ n₂ u₂ L₂ phi₂ : ℝ → ℝ → ℝ} {g₁ g₂ : ℝ → ℝ → ℝ → ℝ}
    (hn₁Pos : ∀ x ∈ Set.Icc a b, 0 < n₁ t₀ x) (hn₂Pos : ∀ x ∈ Set.Icc a b, 0 < n₂ t₀ x)
    (hn₁ : ContDiff ℝ 2 (n₁ t₀)) (hphi₁ : ContDiff ℝ 2 (phi₁ t₀))
    (hn₂ : ContDiff ℝ 2 (n₂ t₀)) (hphi₂ : ContDiff ℝ 2 (phi₂ t₀))
    (hSol₁ : SolvesAugmentedLimit1D lam eta T0 nI n₁ u₁ L₁ phi₁ g₁)
    (hSol₂ : SolvesAugmentedLimit1D lam eta T0 nI n₂ u₂ L₂ phi₂ g₂)
    (hbna : n₁ t₀ a = n₂ t₀ a) (hbnb : n₁ t₀ b = n₂ t₀ b)
    (hbpa : phi₁ t₀ a = phi₂ t₀ a) (hbpb : phi₁ t₀ b = phi₂ t₀ b) :
    ∀ x ∈ Set.Icc a b,
      n₁ t₀ x = n₂ t₀ x ∧ phi₁ t₀ x = phi₂ t₀ x ∧ ∀ v : ℝ, g₁ t₀ x v = g₂ t₀ x v := by
  rcases (solvesAugmentedLimit1D_iff _ _ _ _ _ _ _ _ _).mp hSol₁ with ⟨_, _, hE₁, hg₁, hP₁⟩
  rcases (solvesAugmentedLimit1D_iff _ _ _ _ _ _ _ _ _).mp hSol₂ with ⟨_, _, hE₂, hg₂, hP₂⟩
  have huniq := augmented_elliptic_dirichlet_unique hab heta hT0 hn₁Pos hn₂Pos
    hn₁ hphi₁ hn₂ hphi₂ (fun x _ ↦ hE₁ t₀ x) (fun x _ ↦ hE₂ t₀ x)
    (fun x _ ↦ hP₁ t₀ x) (fun x _ ↦ hP₂ t₀ x) hbna hbnb hbpa hbpb
  intro x hx
  exact ⟨(huniq x hx).1, (huniq x hx).2, fun v ↦ by rw [hg₁ t₀ x v, hg₂ t₀ x v]⟩

/-- Uniform-in-`λ` (`∀ λ : ℝ`, both quasi-neutral `λ = 0` and non-quasi-neutral `λ ≠ 0`) Dirichlet
uniqueness / structural non-degeneracy of `SolvesAugmentedLimit1D` (`prop2.4` Item 3):
Dirichlet boundary data for `(n_e, φ)` (at all times) and `(L)` (at `t₀`), together with common
velocity `u_e(t₀)` on `[a, b]`, uniquely determine `(n_e, φ, L, g_e)` at time `t₀` on `[a, b]`. -/
theorem solvesAugmentedLimit1D_uniform_dirichlet_unique {lam eta T0 a b t₀ : ℝ}
    (hab : a < b) (heta : 0 < eta) (hT0 : 0 < T0)
    {nI : ℝ → ℝ} {n₁ u₁ L₁ phi₁ n₂ u₂ L₂ phi₂ : ℝ → ℝ → ℝ} {g₁ g₂ : ℝ → ℝ → ℝ → ℝ}
    (hn₁Pos : ∀ τ, ∀ x ∈ Set.Icc a b, 0 < n₁ τ x)
    (hn₂Pos : ∀ τ, ∀ x ∈ Set.Icc a b, 0 < n₂ τ x)
    (hn₁ : ∀ τ, ContDiff ℝ 2 (n₁ τ)) (hphi₁ : ∀ τ, ContDiff ℝ 2 (phi₁ τ))
    (hn₂ : ∀ τ, ContDiff ℝ 2 (n₂ τ)) (hphi₂ : ∀ τ, ContDiff ℝ 2 (phi₂ τ))
    (hL₁ : ContDiff ℝ 2 (L₁ t₀)) (hL₂ : ContDiff ℝ 2 (L₂ t₀))
    (hSol₁ : SolvesAugmentedLimit1D lam eta T0 nI n₁ u₁ L₁ phi₁ g₁)
    (hSol₂ : SolvesAugmentedLimit1D lam eta T0 nI n₂ u₂ L₂ phi₂ g₂)
    (hbna : ∀ τ, n₁ τ a = n₂ τ a) (hbnb : ∀ τ, n₁ τ b = n₂ τ b)
    (hbpa : ∀ τ, phi₁ τ a = phi₂ τ a) (hbpb : ∀ τ, phi₁ τ b = phi₂ τ b)
    (huEq : ∀ x ∈ Set.Icc a b, u₁ t₀ x = u₂ t₀ x)
    (hbLa : L₁ t₀ a = L₂ t₀ a) (hbLb : L₁ t₀ b = L₂ t₀ b) :
    ∀ x ∈ Set.Icc a b,
      n₁ t₀ x = n₂ t₀ x ∧ phi₁ t₀ x = phi₂ t₀ x ∧ L₁ t₀ x = L₂ t₀ x ∧
        ∀ v : ℝ, g₁ t₀ x v = g₂ t₀ x v := by
  rcases (solvesAugmentedLimit1D_iff _ _ _ _ _ _ _ _ _).mp hSol₁ with ⟨hW₁, _, hE₁, hg₁, hP₁⟩
  rcases (solvesAugmentedLimit1D_iff _ _ _ _ _ _ _ _ _).mp hSol₂ with ⟨hW₂, _, hE₂, hg₂, hP₂⟩
  have huniq : ∀ τ, ∀ x ∈ Set.Icc a b, n₁ τ x = n₂ τ x ∧ phi₁ τ x = phi₂ τ x := fun τ ↦
    augmented_elliptic_dirichlet_unique hab heta hT0 (hn₁Pos τ) (hn₂Pos τ)
      (hn₁ τ) (hphi₁ τ) (hn₂ τ) (hphi₂ τ) (fun x _ ↦ hE₁ τ x) (fun x _ ↦ hE₂ τ x)
      (fun x _ ↦ hP₁ τ x) (fun x _ ↦ hP₂ τ x) (hbna τ) (hbnb τ) (hbpa τ) (hbpb τ)
  let dL : ℝ → ℝ := fun x ↦ L₁ t₀ x - L₂ t₀ x
  have hdLC2 : ContDiff ℝ 2 dL := hL₁.sub hL₂
  have hdL_a : dL a = 0 := sub_eq_zero.mpr hbLa
  have hdL_b : dL b = 0 := sub_eq_zero.mpr hbLb
  have hd2L_Ioo : ∀ x ∈ Set.Ioo a b, deriv (deriv dL) x = 0 := fun x hx ↦ by
    have hdt2 : deriv (deriv (fun τ ↦ n₁ τ x)) t₀ = deriv (deriv (fun τ ↦ n₂ τ x)) t₀ := by
      have hfn : (fun τ ↦ n₁ τ x) = fun τ ↦ n₂ τ x :=
        funext fun τ ↦ (huniq τ x (Set.Ioo_subset_Icc_self hx)).1
      rw [hfn]
    have hdflux : deriv (deriv (fun y ↦ n₁ t₀ y * u₁ t₀ y ^ 2)) x =
        deriv (deriv (fun y ↦ n₂ t₀ y * u₂ t₀ y ^ 2)) x := by
      have hev2 : deriv (fun y ↦ n₁ t₀ y * u₁ t₀ y ^ 2) =ᶠ[𝓝 x]
          deriv (fun y ↦ n₂ t₀ y * u₂ t₀ y ^ 2) :=
        Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦
          Filter.EventuallyEq.deriv_eq
            (Filter.mem_of_superset (Ioo_mem_nhds hy.1 hy.2) fun z hz ↦
              show n₁ t₀ z * u₁ t₀ z ^ 2 = n₂ t₀ z * u₂ t₀ z ^ 2 from by
                rw [(huniq t₀ z (Set.Ioo_subset_Icc_self hz)).1,
                  huEq z (Set.Ioo_subset_Icc_self hz)])
      exact hev2.deriv_eq
    have hdsub : deriv (deriv dL) x = deriv (deriv (L₁ t₀)) x - deriv (deriv (L₂ t₀)) x := by
      rw [show deriv dL = fun y ↦ deriv (L₁ t₀) y - deriv (L₂ t₀) y from
        funext fun y ↦ deriv_fun_sub (diff_of_c2 hL₁ y) (diff_of_c2 hL₂ y)]
      exact deriv_fun_sub (diff_deriv_of_c2 hL₁ x) (diff_deriv_of_c2 hL₂ x)
    rw [hdsub]; linarith [hW₁ t₀ x, hW₂ t₀ x, hdt2, hdflux]
  have hd2L_0 : ∀ x ∈ Set.Icc a b, deriv (deriv dL) x = 0 :=
    continuous_eq_zero_on_Icc_of_Ioo hab (cont_deriv2_of_c2 hdLC2) hd2L_Ioo
  have hdL_int : (∫ x in a..b, (deriv dL x) ^ 2) = 0 := by
    have h_ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hdLC2.continuous.continuousOn (cont_deriv_of_c2 hdLC2).continuousOn
      (fun x _ ↦ (diff_of_c2 hdLC2 x).hasDerivAt)
      (fun x _ ↦ (diff_deriv_of_c2 hdLC2 x).hasDerivAt)
      ((cont_deriv_of_c2 hdLC2).intervalIntegrable a b)
      ((cont_deriv2_of_c2 hdLC2).intervalIntegrable a b)
    have hrhs : (∫ x in a..b, dL x * deriv (deriv dL) x) = 0 :=
      (intervalIntegral.integral_congr fun x hx ↦ by
        rw [Set.uIcc_of_le hab.le] at hx
        rw [hd2L_0 x hx, mul_zero]).trans intervalIntegral.integral_zero
    rw [hdL_b, hdL_a, zero_mul, zero_mul, sub_self, hrhs, zero_sub] at h_ibp
    rw [intervalIntegral.integral_congr (a := a) (b := b) fun x _ ↦ sq (deriv dL x)]
    linarith
  have hdL'_0 : ∀ x ∈ Set.Icc a b, deriv dL x = 0 := fun x hx ↦
    sq_eq_zero_iff.mp (continuous_eq_zero_of_intervalIntegral_eq_zero hab
      ((cont_deriv_of_c2 hdLC2).pow 2) (fun _ _ ↦ sq_nonneg _) hdL_int x hx)
  have hdL_0 := eq_zero_on_Icc_of_deriv_zero (hdLC2.of_le (by norm_num)) hdL_a hdL'_0
  intro x hx
  exact ⟨(huniq t₀ x hx).1, (huniq t₀ x hx).2, sub_eq_zero.mp (hdL_0 x hx),
    fun v ↦ by rw [hg₁ t₀ x v, hg₂ t₀ x v]⟩

end UniformNonDegeneracy

end Papers.arxiv_2608_07197
