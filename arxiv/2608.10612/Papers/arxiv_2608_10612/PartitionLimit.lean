module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuyang Wang, "Morrey's Derivation of
   Hydrodynamics from Statistical Mechanics: A Modern Exposition", arXiv:2608.10612,
   https://arxiv.org/abs/2608.10612. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Papers.arxiv_2608_10612.PartitionDensityDerivative

import PaperLib.Analysis.Convex.ConvexConvergence
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Convex.Function.Topology
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Partition Function Subsequential Limits and Asymptotic Identities (Lemma 6.4)

Formalization of Lemma 6.4 (`\label{lemmaClimit}`) and `(6.22)`–`(6.29)` of *Morrey's Derivation
of Hydrodynamics from Statistical Mechanics: A Modern Exposition* (`arXiv:2608.10612`,
Section 6.1, lines 2148–2347) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2608.10612».C_Nkl_rho_joint_continuousOn`,
  `Papers.«arxiv-2608.10612».C_Nkl_rho_lipschitzOn_interior`,
  `Papers.«arxiv-2608.10612».tauZero_tendsto_zero`,
  `Papers.«arxiv-2608.10612».C_Nkl_rho_equicontinuous_at_zero`,
  `Papers.«arxiv-2608.10612».exists_subseq_C_Nkl_rho_tendstoUniformlyOn`: joint continuity, uniform
  interior Lipschitz bounds, boundary equicontinuity at `b = 0`, and Arzelà–Ascoli subsequence
  extraction on compact subsets of `{(ρ, b) | 0 < ρ ∧ 0 ≤ b}`.
* `Papers.«arxiv-2608.10612».C_Nkl_rho_eq_zero_rescaled`,
  `Papers.«arxiv-2608.10612».C_limit_eq_zero_rescaled`,
  `Papers.«arxiv-2608.10612».tendstoUniformlyOn_C_Nkl_rho_of_shift`,
  `Papers.«arxiv-2608.10612».tendstoUniformlyOn_C_Nkl_rho_of_zero`,
  `Papers.«arxiv-2608.10612».c_nkl_pos_of_zero_pos`: rescaling `(6.24)`, `(k, l)`-independence,
  uniform convergence under real `k`-shifts, and positivity propagation.

## Source correspondence

* `main.tex` (`arXiv:2608.10612`, Section 6.1, lines 2148–2347):
  - Lemma 6.4 compactness and limit properties: `C_Nkl_rho_joint_continuousOn` through
    `C_limit_lipschitzOn_interior`.
  - `(6.24)` and `k`-shift propagation: `C_Nkl_rho_eq_zero_rescaled` through
    `c_nkl_pos_of_zero_pos`.

## Formalization notes

* Equation `(6.24)` (lines 2207–2210) omits `(1 - l / N)` on `b`, repaired in
  `C_Nkl_rho_eq_zero_rescaled` (see also `not_C_Nkl_eq_zero_rescaled_without_factor` in
  `PartitionIntegrals`).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Metric Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_10612

/-! ### 1. Joint Continuity, Interior Lipschitz Bounds, and Equicontinuity of `C_{Nkl}(ρ, b)` -/

private lemma eps_of_rho_pos {N : ℕ} (hN : 1 ≤ N) {D ρ : ℝ} (hD : 0 < D) (hρ : 0 < ρ)
    {R : Set Space3} (hR_pos : 0 < volume.real R) :
    0 < (ρ * volume.real R / ((N : ℝ) * D)) ^ (1 / 3 : ℝ) :=
  Real.rpow_pos_of_pos (div_pos (mul_pos hρ hR_pos)
    (mul_pos (Nat.cast_pos.mpr (by omega)) hD)) _

private lemma continuousOn_eps_of_rho {N : ℕ} {D : ℝ} {R : Set Space3} :
    ContinuousOn (fun ρ : ℝ ↦ (ρ * volume.real R / ((N : ℝ) * D)) ^ (1 / 3 : ℝ)) (Ioi 0) :=
  ((continuousOn_id.mul continuousOn_const).div_const _).rpow_const fun _ _ ↦
    Or.inr (by norm_num)

private lemma tendsto_finset_sum_loc {α ι : Type*} {l : Filter ι}
    {f : α → ι → ℝ} {b : α → ℝ} (s : Finset α) (hf : ∀ a ∈ s, Tendsto (f a) l (𝓝 (b a))) :
    Tendsto (fun x ↦ ∑ a ∈ s, f a x) l (𝓝 (∑ a ∈ s, b a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using tendsto_const_nhds
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

private lemma wFree_tendsto_of_tendsto_eps {ι : Type*} {l : Filter ι} {m : ℕ} {K ε₀ : ℝ}
    {Φ : ℝ → ℝ} (hΦ_cont : ContinuousOn Φ (Ioi 0)) (hε₀ : 0 < ε₀) {ε : ι → ℝ}
    (hε_lim : Tendsto ε l (𝓝 ε₀)) {y : Config3 m} (hy : Function.Injective y) :
    Tendsto (fun n ↦ W_Nl_free K (ε n) Φ y) l (𝓝 (W_Nl_free K ε₀ Φ y)) := by
  simp_rw [W_Nl_free_def]
  refine tendsto_const_nhds.mul (tendsto_finset_sum_loc Finset.univ fun i _ ↦
    tendsto_finset_sum_loc (Finset.univ.erase i) fun j hj ↦ ?_)
  have hd_pos : 0 < ‖y i - y j‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ (Finset.mem_erase.mp hj).1 (hy h).symm)
  have hq_pos : 0 < ‖y i - y j‖ / ε₀ := div_pos hd_pos hε₀
  exact ((hΦ_cont _ hq_pos).continuousAt (Ioi_mem_nhds hq_pos)).tendsto.comp
    (tendsto_const_nhds.div hε_lim hε₀.ne')

private lemma abs_fst_sub_le_dist (p q : ℝ × ℝ) : |p.1 - q.1| ≤ dist p q :=
  (le_of_eq (Real.dist_eq p.1 q.1).symm).trans
    ((le_max_left (dist p.1 q.1) (dist p.2 q.2)).trans_eq Prod.dist_eq.symm)

private lemma abs_snd_sub_le_dist (p q : ℝ × ℝ) : |p.2 - q.2| ≤ dist p q :=
  (le_of_eq (Real.dist_eq p.2 q.2).symm).trans
    ((le_max_right (dist p.1 q.1) (dist p.2 q.2)).trans_eq Prod.dist_eq.symm)

/-- Joint continuity of `(ρ, b) ↦ C_{Nkl}(ρ, b)` on `{(ρ, b) | 0 < ρ ∧ 0 ≤ b}`. -/
theorem C_Nkl_rho_joint_continuousOn {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) {N l : ℕ} (hN : 1 ≤ N)
    {k K D : ℝ} (hp : k < 3 * (N : ℝ) / 2) (hK : 0 ≤ K) (hD : 0 < D)
    {R : Set Space3} (hR_pos : 0 < volume.real R) :
    ContinuousOn (fun p : ℝ × ℝ ↦ C_Nkl_rho N k l K D Φ R p.1 p.2)
      (Set.Ioi 0 ×ˢ Set.Ici 0) := by
  intro p₀ hp₀
  let ρ₀ : ℝ := p₀.1; let b₀ : ℝ := p₀.2
  have hb₀_nn : 0 ≤ b₀ := hp₀.2
  let ll : Filter (ℝ × ℝ) := 𝓝[Set.Ioi 0 ×ˢ Set.Ici 0] p₀
  have hU_mem : Set.Ioi (ρ₀ / 2) ×ˢ Set.Ico 0 (b₀ + 1) ∈ ll := by
    refine mem_nhdsWithin.mpr ⟨Set.Ioi (ρ₀ / 2) ×ˢ Set.Iio (b₀ + 1),
      isOpen_Ioi.prod isOpen_Iio, ⟨half_lt_self hp₀.1, lt_add_one b₀⟩, ?_⟩
    rintro ⟨ρ, b⟩ ⟨⟨hρ1, hρ2⟩, ⟨_, hb2⟩⟩; exact ⟨hρ1, hb2, hρ2⟩
  have hρ_lim : Tendsto Prod.fst ll (𝓝 ρ₀) :=
    continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hb_lim : Tendsto Prod.snd ll (𝓝 b₀) :=
    continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let εf : (ℝ × ℝ) → ℝ := fun p ↦ (p.1 * volume.real R / ((N : ℝ) * D)) ^ (1 / 3 : ℝ)
  have hε₀ : 0 < εf p₀ := eps_of_rho_pos hN hD hp₀.1 hR_pos
  have hεf_lim : Tendsto εf ll (𝓝 (εf p₀)) :=
    ((continuousOn_eps_of_rho p₀.1 hp₀.1).continuousAt (Ioi_mem_nhds hp₀.1)).tendsto.comp hρ_lim
  let m : ℕ := N - l
  let S : Set (Config3 m) := Set.pi Set.univ (fun _ : Fin m ↦ R)
  let μ : Measure (Config3 m) := volume.restrict S
  have h_fin_S := fact_volume_pi_lt_top m hR_pos
  let n : ℝ := 3 * (N : ℝ) / 2
  have hn_pos : 0 < n := by positivity
  obtain ⟨L, hL_nn, hL⟩ := morrey_pair_sum_lower_bound_rescaled hΦ
  have hΦ_cont := hasMorreyPairPotential_continuousOn hΦ
  let F : (ℝ × ℝ) → Config3 m → ℝ :=
    fun p y ↦ posPart (1 - (p.2 / n) * W_Nl_free K (εf p) Φ y) ^ (n - k)
  let bound : Config3 m → ℝ := fun _ ↦ (1 + (2 / 3) * (b₀ + 1) * K * L) ^ (n - k)
  have hF_meas : ∀ᶠ p in ll, AEStronglyMeasurable (F p) μ := by
    filter_upwards [hU_mem] with p hp_mem
    have hεp : 0 < εf p := eps_of_rho_pos hN hD ((half_pos hp₀.1).trans hp_mem.1) hR_pos
    exact (continuous_posPart_rpow (sub_nonneg.mpr hp.le)).comp_aestronglyMeasurable
      (aestronglyMeasurable_const.sub
        ((aestronglyMeasurable_wFree K (εf p) hΦ_cont hεp S).const_mul (p.2 / n)))
  have hF_bd : ∀ᶠ p in ll, ∀ᵐ y ∂μ, ‖F p y‖ ≤ bound y := by
    filter_upwards [hU_mem] with p hp_mem
    have hεp : 0 < εf p := eps_of_rho_pos hN hD ((half_pos hp₀.1).trans hp_mem.1) hR_pos
    filter_upwards [ae_restrict_of_ae (ae_injective_config3 m)] with y hy
    dsimp only [F, bound]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (posPart_nonneg _) _)]
    refine Real.rpow_le_rpow (posPart_nonneg _) ?_ (sub_nonneg.mpr hp.le)
    rw [posPart_def]; refine max_le ?_ (by positivity)
    have hW : -((N : ℝ) * K * L) ≤ W_Nl_free K (εf p) Φ y := by
      rw [W_Nl_free_def]
      have h1 := mul_le_mul_of_nonneg_left (hL hεp m y hy) hK
      have hmN : (m : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N l
      nlinarith [mul_nonneg hK hL_nn]
    have h1 := mul_le_mul_of_nonneg_left hW (div_nonneg hp_mem.2.1 hn_pos.le)
    have hcalc : (p.2 / n) * ((N : ℝ) * K * L) = (2 / 3) * p.2 * K * L := by
      dsimp only [n]; field_simp [hN_pos.ne']
    have hKL : 0 ≤ K * L := mul_nonneg hK hL_nn
    nlinarith [hp_mem.2.2]
  have hF_lim : ∀ᵐ y ∂μ, Tendsto (fun p ↦ F p y) ll (𝓝 (F p₀ y)) := by
    filter_upwards [ae_restrict_of_ae (ae_injective_config3 m)] with y hy
    have hW_lim := wFree_tendsto_of_tendsto_eps (K := K) hΦ_cont hε₀ hεf_lim hy
    exact ((continuous_posPart_rpow (sub_nonneg.mpr hp.le)).tendsto _).comp
      (tendsto_const_nhds.sub ((hb_lim.div_const n).mul hW_lim))
  have hInt_lim : Tendsto (fun p ↦ ∫ y in S, F p y) ll (𝓝 (∫ y in S, F p₀ y)) :=
    tendsto_integral_filter_of_dominated_convergence bound hF_meas hF_bd
      (integrable_const _) hF_lim
  have hpow_lim : Tendsto (fun p : ℝ × ℝ ↦ C_Nkl_pow N k l K (εf p) Φ R p.2) ll
      (𝓝 (C_Nkl_pow N k l K (εf p₀) Φ R b₀)) := by
    simpa only [C_Nkl_pow_def] using hInt_lim.const_mul (volume.real R ^ (-(m : ℝ)))
  change Tendsto (fun p : ℝ × ℝ ↦ C_Nkl_rho N k l K D Φ R p.1 p.2) ll
    (𝓝 (C_Nkl_rho N k l K D Φ R ρ₀ b₀))
  simp only [C_Nkl_rho_def, C_Nkl_def]
  exact ((Real.continuous_rpow_const (inv_nonneg.mpr (sub_nonneg.mpr hp.le))).tendsto _).comp
    hpow_lim

private lemma lipschitzOn_Icc_of_deriv_le_on_pos {g : ℝ → ℝ} {a b M : ℝ} (_ : a ≤ b)
    (hM : 0 ≤ M) (hg_cont : ContinuousOn g (Icc a b)) (hg_nn : ∀ x ∈ Icc a b, 0 ≤ g x)
    (hg_diff : ∀ x ∈ Ioo a b, 0 < g x → DifferentiableAt ℝ g x ∧ |deriv g x| ≤ M) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |g y - g x| ≤ M * |y - x| := by
  have hnozero : ∀ x y, x ∈ Icc a b → y ∈ Icc a b → x ≤ y →
      (∀ t ∈ Ioo x y, 0 < g t) → |g y - g x| ≤ M * (y - x) := fun x y hx hy hxy hpos ↦ by
    rcases hxy.eq_or_lt with rfl | hlt; · simp
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (deriv g) hlt
      (hg_cont.mono (Icc_subset_Icc hx.1 hy.2)) fun t ht ↦
        (hg_diff t ⟨hx.1.trans_lt ht.1, ht.2.trans_le hy.2⟩ (hpos t ht)).1.hasDerivAt
    have hc_bd := (hg_diff c ⟨hx.1.trans_lt hc.1, hc.2.trans_le hy.2⟩ (hpos c hc)).2
    have hyx : 0 < y - x := sub_pos.mpr hlt
    calc |g y - g x| = |(g y - g x) / (y - x)| * (y - x) := by
          rw [abs_div, abs_of_pos hyx, div_mul_cancel₀ _ hyx.ne']
      _ = |deriv g c| * (y - x) := by rw [← hslope]
      _ ≤ M * (y - x) := mul_le_mul_of_nonneg_right hc_bd hyx.le
  intro x hx y hy
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm (g y), abs_sub_comm y]; exact this y hy x hx (le_of_not_ge hxy)
  rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
  by_cases hzero : ∃ t ∈ Icc x y, g t = 0
  · let Z : Set ℝ := Icc x y ∩ g ⁻¹' {0}
    have hZ_comp : IsCompact Z := isCompact_Icc.of_isClosed_subset
      ((hg_cont.mono (Icc_subset_Icc hx.1 hy.2)).preimage_isClosed_of_isClosed isClosed_Icc
        isClosed_singleton) Set.inter_subset_left
    obtain ⟨z₁, hz₁, hz₁_min⟩ := hZ_comp.exists_isMinOn (let ⟨t, ht, hgt⟩ := hzero; ⟨t, ht, hgt⟩)
      continuousOn_id
    obtain ⟨z₂, hz₂, hz₂_max⟩ := hZ_comp.exists_isMaxOn (let ⟨t, ht, hgt⟩ := hzero; ⟨t, ht, hgt⟩)
      continuousOn_id
    have hz₁_m : z₁ ∈ Icc a b := ⟨hx.1.trans hz₁.1.1, hz₁.1.2.trans hy.2⟩
    have hz₂_m : z₂ ∈ Icc a b := ⟨hx.1.trans hz₂.1.1, hz₂.1.2.trans hy.2⟩
    have hleft := hnozero x z₁ hx hz₁_m hz₁.1.1 fun t ht ↦
      lt_of_le_of_ne (hg_nn t ⟨hx.1.trans ht.1.le, ht.2.le.trans hz₁_m.2⟩) fun hgt0 ↦
        absurd (hz₁_min ⟨⟨ht.1.le, ht.2.le.trans hz₁.1.2⟩, hgt0.symm⟩) (not_le_of_gt ht.2)
    have hright := hnozero z₂ y hz₂_m hy hz₂.1.2 fun t ht ↦
      lt_of_le_of_ne (hg_nn t ⟨hz₂_m.1.trans ht.1.le, ht.2.le.trans hy.2⟩) fun hgt0 ↦
        absurd (hz₂_max ⟨⟨hz₂.1.1.trans ht.1.le, ht.2.le⟩, hgt0.symm⟩) (not_le_of_gt ht.1)
    have hz₁_le_z₂ : z₁ ≤ z₂ := hz₁_min hz₂
    have hgz1 : g z₁ = 0 := hz₁.2; have hgz2 : g z₂ = 0 := hz₂.2
    calc |g y - g x| = |(g y - g z₂) + (g z₁ - g x)| := by
          rw [hgz1, hgz2, sub_zero, zero_sub]; ring_nf
      _ ≤ |g y - g z₂| + |g z₁ - g x| := abs_add_le _ _
      _ ≤ M * (y - x) := by nlinarith
  · push Not at hzero
    exact hnozero x y hx hy hxy fun t ht ↦
      lt_of_le_of_ne (hg_nn t ⟨hx.1.trans ht.1.le, ht.2.le.trans hy.2⟩)
        (Ne.symm (hzero t ⟨ht.1.le, ht.2.le⟩))

/-- Uniform Lipschitz bound on compact interior rectangles `Icc ρ₁ ρ₂ ×ˢ Icc b₁ b₂` with
`0 < ρ₁ ≤ ρ₂` and `0 < b₁ ≤ b₂`, holding uniformly over all `l : ℕ` and all `N ≥ 1` with
`1 < 3 * N / 2 - k`. -/
theorem C_Nkl_rho_lipschitzOn_interior {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) {k K D ρ₁ ρ₂ b₁ b₂ : ℝ} (hK : 0 ≤ K) (hD : 0 < D)
    (hρ₁ : 0 < ρ₁) (hρ₁₂ : ρ₁ ≤ ρ₂) (hb₁ : 0 < b₁) (hb₁₂ : b₁ ≤ b₂) {R : Set Space3}
    (hR_pos : 0 < volume.real R) :
    ∃ M : ℝ≥0, ∀ {N l : ℕ}, 1 ≤ N → 1 < 3 * (N : ℝ) / 2 - k →
      LipschitzOnWith M (fun p : ℝ × ℝ ↦ C_Nkl_rho N k l K D Φ R p.1 p.2)
        (Icc ρ₁ ρ₂ ×ˢ Icc b₁ b₂) := by
  obtain ⟨L, hL_nn, hL⟩ := C_Nkl_rho_le hΦ
  obtain ⟨L₁, hL₁_nn, hL₁⟩ := abs_rho_mul_deriv_C_Nkl_rho_le hΦ
  obtain ⟨_, hδ_pos, _⟩ := (hasMorreyPairPotential_iff Φ Φ' s δ).mp hΦ
  have hb₂_nn : 0 ≤ b₂ := hb₁.le.trans hb₁₂
  let B₂ : ℝ := 1 + (2 / 3) * (b₂ + 1) * K * L
  let Lb : ℝ := max (max (1 / b₁) ((2 / 3) * K * L)) B₂
  let N_num : ℝ := (2 / 9) * K * L₁ * b₂ * B₂ + ((2 / 9) * K * L₁ * b₂ + (δ + 1) / 3)
  let Lρ : ℝ := N_num / ρ₁
  have hB₂_nn : 0 ≤ B₂ := by dsimp only [B₂]; positivity
  have hLb_nn : 0 ≤ Lb := le_trans hB₂_nn (le_max_right _ _)
  have hnum_nn : 0 ≤ N_num := by dsimp only [N_num]; positivity
  have hLρ_nn : 0 ≤ Lρ := div_nonneg hnum_nn hρ₁.le
  refine ⟨⟨Lb + Lρ, add_nonneg hLb_nn hLρ_nn⟩, fun {N l} hN hp ↦ ?_⟩
  have hkn : k < 3 * (N : ℝ) / 2 := by linarith
  have hb_lip : ∀ ρ ∈ Icc ρ₁ ρ₂, ∀ b ∈ Icc b₁ b₂, ∀ b' ∈ Icc b₁ b₂,
      |C_Nkl_rho N k l K D Φ R ρ b' - C_Nkl_rho N k l K D Φ R ρ b| ≤ Lb * |b' - b| := by
    intro ρ hρ b hb b' hb'
    have hρ_pos : 0 < ρ := hρ₁.trans_le hρ.1
    have hsec := Convex.abs_sub_le_of_convexOn_Icc
      (convexOn_C_Nkl_rho hΦ hN hp.le hK hD hρ_pos hR_pos (l := l))
      (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (by linarith : 0 ≤ b₂ + 1))
      hb₁ hb₁₂ (lt_add_one b₂) hb hb'
    have h0 := C_Nkl_rho_zero_right N k l K D Φ hR_pos ρ
    have hbd1 := hL hN hkn hK hD hρ_pos hb₁.le hR_pos (l := l)
    have hnn1 : 0 ≤ C_Nkl_rho N k l K D Φ R ρ b₁ := C_Nkl_rho_nonneg ..
    have hs1 : |(C_Nkl_rho N k l K D Φ R ρ b₁ - C_Nkl_rho N k l K D Φ R ρ 0) / (b₁ - 0)| ≤
        max (1 / b₁) ((2 / 3) * K * L) := by
      rw [h0, sub_zero, abs_div, abs_of_pos hb₁, div_le_iff₀ hb₁, abs_le]
      have h1 : 1 ≤ max (1 / b₁) ((2 / 3) * K * L) * b₁ :=
        (by field_simp [hb₁.ne'] : (1 : ℝ) = (1 / b₁) * b₁).trans_le
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hb₁.le)
      have h2 : (2 / 3) * b₁ * K * L ≤ max (1 / b₁) ((2 / 3) * K * L) * b₁ :=
        (by ring : (2 / 3) * b₁ * K * L = ((2 / 3) * K * L) * b₁).trans_le
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hb₁.le)
      exact ⟨by linarith, by linarith⟩
    have hKL : 0 ≤ K * L := mul_nonneg hK hL_nn
    have hbd2 : C_Nkl_rho N k l K D Φ R ρ b₂ ≤ B₂ := by
      have := hL hN hkn hK hD hρ_pos hb₂_nn hR_pos (l := l); dsimp only [B₂]; nlinarith
    have hbd3 : C_Nkl_rho N k l K D Φ R ρ (b₂ + 1) ≤ B₂ :=
      hL hN hkn hK hD hρ_pos (by linarith : 0 ≤ b₂ + 1) hR_pos (l := l)
    have hs2 : |(C_Nkl_rho N k l K D Φ R ρ (b₂ + 1) - C_Nkl_rho N k l K D Φ R ρ b₂) /
        (b₂ + 1 - b₂)| ≤ B₂ := by
      rw [show b₂ + 1 - b₂ = 1 by ring, div_one, abs_le]
      exact ⟨by linarith [C_Nkl_rho_nonneg N k l K D Φ R ρ (b₂ + 1), hbd2],
        by linarith [C_Nkl_rho_nonneg N k l K D Φ R ρ b₂, hbd3]⟩
    exact hsec.trans (mul_le_mul_of_nonneg_right
      (max_le (hs1.trans (le_max_left _ _)) (hs2.trans (le_max_right _ _))) (abs_nonneg _))
  have hρ_lip : ∀ b ∈ Icc b₁ b₂, ∀ ρ ∈ Icc ρ₁ ρ₂, ∀ ρ' ∈ Icc ρ₁ ρ₂,
      |C_Nkl_rho N k l K D Φ R ρ' b - C_Nkl_rho N k l K D Φ R ρ b| ≤ Lρ * |ρ' - ρ| := by
    intro b hb
    have hb_pos : 0 < b := hb₁.trans_le hb.1
    refine lipschitzOn_Icc_of_deriv_le_on_pos hρ₁₂ hLρ_nn
      ((continuousOn_C_Nkl_rho_left hΦ hN hp hK hD hb_pos.le hR_pos).mono fun ρ hρ ↦
        hρ₁.trans_le hρ.1) (fun ρ _ ↦ C_Nkl_rho_nonneg ..) fun ρ hρ hC_pos ↦ ?_
    have hρ_pos : 0 < ρ := hρ₁.trans hρ.1
    have hd_rho := hasDerivAt_C_Nkl_rho_left hΦ hN hp hK hD hρ_pos hb_pos.le hR_pos hC_pos
    refine ⟨hd_rho.differentiableAt, ?_⟩
    have h617c := hL₁ hN hp hK hD hρ_pos hb_pos hR_pos hC_pos
    have hC_eps : 0 < C_Nkl N k l K
        ((ρ * volume.real R / ((N : ℝ) * D)) ^ (1 / 3 : ℝ)) Φ R b := by
      rwa [← C_Nkl_rho_def]
    have hd_b : HasDerivAt (C_Nkl_rho N k l K D Φ R ρ) _ b :=
      (hasDerivAt_C_Nkl hΦ hN hp hK (eps_of_rho_pos hN hD hρ_pos hR_pos) hb_pos hR_pos
        hC_eps).congr_of_eventuallyEq
        (Eventually.of_forall fun b' ↦ C_Nkl_rho_def N k l K D Φ R ρ b')
    have hslope := (convexOn_C_Nkl_rho hΦ hN hp.le hK hD hρ_pos hR_pos (l := l)).slope_le_deriv
      (Set.mem_Ici.mpr le_rfl) hb_pos.le hb_pos hd_b.differentiableAt
    rw [slope_def_field, C_Nkl_rho_zero_right N k l K D Φ hR_pos ρ, sub_zero] at hslope
    have hb_deriv_ge : -1 ≤ b * deriv (C_Nkl_rho N k l K D Φ R ρ) b := by
      have hmul := mul_le_mul_of_nonneg_left hslope hb_pos.le
      rw [mul_div_cancel₀ _ hb_pos.ne'] at hmul; linarith [C_Nkl_rho_nonneg N k l K D Φ R ρ b]
    have hC_le : C_Nkl_rho N k l K D Φ R ρ b ≤ B₂ := by
      have := hL hN hkn hK hD hρ_pos hb_pos.le hR_pos (l := l)
      have : 0 ≤ K * L := mul_nonneg hK hL_nn; dsimp only [B₂]; nlinarith [hb.2]
    have hbd1 : (2 / 9) * K * L₁ * b * C_Nkl_rho N k l K D Φ R ρ b ≤
        (2 / 9) * K * L₁ * b₂ * B₂ :=
      mul_le_mul (mul_le_mul_of_nonneg_left hb.2 (by positivity)) hC_le
        (C_Nkl_rho_nonneg ..) (by positivity)
    have hbd2 : -(((2 / 9) * K * L₁ * b + (δ + 1) / 3) * b *
          deriv (C_Nkl_rho N k l K D Φ R ρ) b) ≤ (2 / 9) * K * L₁ * b₂ + (δ + 1) / 3 := by
      rw [mul_assoc ((2 / 9) * K * L₁ * b + (δ + 1) / 3)]
      have h1 : -(((2 / 9) * K * L₁ * b + (δ + 1) / 3) *
          (b * deriv (C_Nkl_rho N k l K D Φ R ρ) b)) ≤ (2 / 9) * K * L₁ * b + (δ + 1) / 3 := by
        nlinarith [show 0 ≤ (2 / 9) * K * L₁ * b + (δ + 1) / 3 by positivity]
      linarith [mul_le_mul_of_nonneg_left hb.2 (by positivity : 0 ≤ (2 / 9) * K * L₁)]
    have habs_mul : |ρ * deriv (fun ρ' ↦ C_Nkl_rho N k l K D Φ R ρ' b) ρ| ≤ N_num := by
      dsimp only [N_num]; linarith
    rw [abs_mul, abs_of_pos hρ_pos, ← le_div_iff₀' hρ_pos] at habs_mul
    exact habs_mul.trans (div_le_div_of_nonneg_left hnum_nn hρ₁ hρ.1.le)
  refine LipschitzOnWith.of_dist_le_mul fun p hp_mem q hq_mem ↦ ?_
  rw [Real.dist_eq]; change _ ≤ (Lb + Lρ) * dist p q
  calc |C_Nkl_rho N k l K D Φ R p.1 p.2 - C_Nkl_rho N k l K D Φ R q.1 q.2|
      ≤ |C_Nkl_rho N k l K D Φ R p.1 p.2 - C_Nkl_rho N k l K D Φ R q.1 p.2| +
        |C_Nkl_rho N k l K D Φ R q.1 p.2 - C_Nkl_rho N k l K D Φ R q.1 q.2| := abs_sub_le ..
    _ ≤ Lρ * |p.1 - q.1| + Lb * |p.2 - q.2| := by
        simpa only [abs_sub_comm q.1 p.1, abs_sub_comm q.2 p.2] using add_le_add
          (hρ_lip p.2 hp_mem.2 q.1 hq_mem.1 p.1 hp_mem.1)
          (hb_lip q.1 hq_mem.1 q.2 hq_mem.2 p.2 hp_mem.2)
    _ ≤ (Lb + Lρ) * dist p q := by
        nlinarith [abs_fst_sub_le_dist p q, abs_snd_sub_le_dist p q]

private lemma measurable_posPartPhi_piece {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) :
    Measurable fun r : ℝ ↦ if 0 < r then max (Φ r) 0 else 0 :=
  ((continuous_id.max continuous_const).comp_continuousOn
    (hasMorreyPairPotential_continuousOn hΦ)).measurable_piecewise continuousOn_const
    measurableSet_Ioi

private lemma ae_posPartPhi_piece_eq (Φ : ℝ → ℝ) :
    ∀ᵐ ξ : Space3 ∂volume,
      (if 0 < ‖ξ‖ then max (Φ ‖ξ‖) 0 else 0) = posPartPhi Φ ‖ξ‖ := by
  filter_upwards [(Set.countable_singleton (0 : Space3)).ae_notMem volume] with ξ hξ
  rw [posPartPhi_def]
  exact ite_eq_left_iff.mpr fun h ↦ False.elim (h (norm_pos_iff.mpr hξ))

private lemma integrable_tauZero_integrand' {Φ Φ' : ℝ → ℝ} {s δ K b : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) (hK : 0 ≤ K) (hb : 0 ≤ b) :
    Integrable fun ξ : Space3 ↦ 1 - Real.exp (-2 * K * b * posPartPhi Φ ‖ξ‖) := by
  obtain ⟨hs, _, _, _, _, hinf, _⟩ := (hasMorreyPairPotential_iff Φ Φ' s δ).mp hΦ
  obtain ⟨r₁, hr₁⟩ := Metric.tendsto_atTop.mp hinf 1 zero_lt_one
  let r₂ : ℝ := max 1 r₁; have hr₂_pos : 0 < r₂ := by positivity
  have hKb : 0 ≤ K * b := mul_nonneg hK hb
  let Φ₀ : ℝ → ℝ := fun r ↦ if 0 < r then max (Φ r) 0 else 0
  let g : Space3 → ℝ := fun ξ ↦ 1 - Real.exp (-2 * K * b * Φ₀ ‖ξ‖)
  have hg_meas : Measurable g := measurable_const.sub
    ((((measurable_posPartPhi_piece hΦ).comp measurable_norm).const_mul (-2 * K * b)).exp)
  have hball_int : IntegrableOn g (Metric.closedBall 0 r₂) := by
    have : Fact (volume (Metric.closedBall (0 : Space3) r₂) < ⊤) := ⟨measure_closedBall_lt_top⟩
    refine Integrable.of_bound hg_meas.aestronglyMeasurable.restrict 1
      (Eventually.of_forall fun ξ ↦ ?_)
    have hΦ₀_nn : 0 ≤ Φ₀ ‖ξ‖ := by dsimp only [Φ₀]; split_ifs <;> positivity
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))]
    linarith [Real.exp_pos (-2 * K * b * Φ₀ ‖ξ‖)]
  have hnorm_int : IntegrableOn (fun ξ : Space3 ↦ ‖ξ‖ ^ (-s)) (Metric.closedBall 0 r₂)ᶜ :=
    (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff hr₂_pos).mpr
      (by rw [finrank_euclideanSpace_fin]; norm_num; linarith)
  have hout_int : IntegrableOn g (Metric.closedBall 0 r₂)ᶜ := by
    refine (hnorm_int.const_mul (2 * K * b)).mono hg_meas.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with ξ hξ
    have hr_gt : r₂ < ‖ξ‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hξ
    have hpos : 0 < ‖ξ‖ := hr₂_pos.trans hr_gt
    have hdist : |‖ξ‖ ^ s * Φ ‖ξ‖| < 1 := by
      simpa [Real.dist_eq] using hr₁ ‖ξ‖ ((le_max_right 1 r₁).trans hr_gt.le)
    have hΦ_le : Φ ‖ξ‖ ≤ ‖ξ‖ ^ (-s) := by
      have hmul := mul_le_mul_of_nonneg_left (abs_lt.mp hdist).2.le
        (Real.rpow_pos_of_pos hpos (-s)).le
      rwa [mul_one, ← mul_assoc, ← Real.rpow_add hpos, neg_add_cancel, Real.rpow_zero,
        one_mul] at hmul
    have hΦ₀_le : Φ₀ ‖ξ‖ ≤ ‖ξ‖ ^ (-s) := by
      simp only [Φ₀, hpos, ↓reduceIte]; exact max_le hΦ_le (by positivity)
    have hΦ₀_nn : 0 ≤ Φ₀ ‖ξ‖ := by simp only [Φ₀, hpos, ↓reduceIte]; positivity
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))),
      Real.norm_of_nonneg (by positivity)]
    exact (by linarith [Real.add_one_le_exp (-2 * K * b * Φ₀ ‖ξ‖)] :
      1 - Real.exp (-2 * K * b * Φ₀ ‖ξ‖) ≤ 2 * K * b * Φ₀ ‖ξ‖).trans
      (mul_le_mul_of_nonneg_left hΦ₀_le (by positivity))
  have hg_int : Integrable g := by
    rw [← integrableOn_univ, ← (Metric.closedBall (0 : Space3) r₂).union_compl_self]
    exact hball_int.union hout_int
  refine hg_int.congr ?_
  filter_upwards [ae_posPartPhi_piece_eq Φ] with ξ hξ; dsimp only [g, Φ₀]; rw [hξ]

/-- Right-continuity at `b = 0`: `tauZero K b Φ → 0` as `b → 0⁺`. -/
theorem tauZero_tendsto_zero {Φ Φ' : ℝ → ℝ} {s δ K : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) (hK : 0 ≤ K) :
    Tendsto (fun b ↦ tauZero K b Φ) (𝓝[≥] 0) (𝓝 0) := by
  let F : ℝ → Space3 → ℝ := fun b ξ ↦ 1 - Real.exp (-2 * K * b * posPartPhi Φ ‖ξ‖)
  let bound : Space3 → ℝ := fun ξ ↦ 1 - Real.exp (-2 * K * 1 * posPartPhi Φ ‖ξ‖)
  have hF_meas : ∀ᶠ b in 𝓝[≥] (0 : ℝ), AEStronglyMeasurable (F b) volume :=
    Eventually.of_forall fun b ↦ by
      refine ((measurable_const (a := (1 : ℝ))).sub ((((measurable_posPartPhi_piece hΦ).comp
        measurable_norm).const_mul (-2 * K * b)).exp)).aestronglyMeasurable.congr ?_
      filter_upwards [ae_posPartPhi_piece_eq Φ] with ξ hξ
      change 1 - Real.exp (-2 * K * b * (if 0 < ‖ξ‖ then max (Φ ‖ξ‖) 0 else 0)) = F b ξ; rw [hξ]
  have hF_bd : ∀ᶠ b in 𝓝[≥] (0 : ℝ), ∀ᵐ ξ ∂volume, ‖F b ξ‖ ≤ bound ξ := by
    filter_upwards [Ico_mem_nhdsGE zero_lt_one] with b hb; filter_upwards with ξ
    have hpos : 0 ≤ posPartPhi Φ ‖ξ‖ := by rw [posPartPhi_def]; exact le_max_right _ _
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (by nlinarith [hb.1, mul_nonneg hK hpos])))]
    exact sub_le_sub_left (Real.exp_le_exp.mpr (by nlinarith [hb.2, mul_nonneg hK hpos])) 1
  have hF_lim : ∀ᵐ ξ ∂volume, Tendsto (fun b ↦ F b ξ) (𝓝[≥] 0) (𝓝 0) :=
    Eventually.of_forall fun ξ ↦ by
      have hid : Tendsto (fun b : ℝ ↦ b) (𝓝[≥] 0) (𝓝 0) :=
        continuousWithinAt_id (s := Ici (0 : ℝ)) (x := (0 : ℝ))
      simpa [F] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((Real.continuous_exp.tendsto 0).comp
          (by simpa [mul_assoc] using (hid.const_mul (-2 * K)).mul_const (posPartPhi Φ ‖ξ‖)))
  simpa [tauZero_def, F] using tendsto_integral_filter_of_dominated_convergence bound hF_meas
    hF_bd (integrable_tauZero_integrand' hΦ hK zero_le_one) hF_lim

/-- `L^p`-norm monotonicity in `k`: `C_{N, k₂, l} ≤ C_{N, k₁, l}` whenever `k₁ ≤ k₂ < 3 N / 2`. -/
theorem C_Nkl_anti_k {Φ Φ' : ℝ → ℝ} {s δ : ℝ} (hΦ : HasMorreyPairPotential Φ Φ' s δ)
    {N l : ℕ} (hN : 1 ≤ N) {k₁ k₂ K ε b : ℝ} (hk₁₂ : k₁ ≤ k₂)
    (hk₂ : k₂ < 3 * (N : ℝ) / 2) (hK : 0 ≤ K) (hε : 0 < ε) (hb : 0 ≤ b)
    {R : Set Space3} (hR_pos : 0 < volume.real R) :
    C_Nkl N k₂ l K ε Φ R b ≤ C_Nkl N k₁ l K ε Φ R b := by
  let m : ℕ := N - l
  let S : Set (Config3 m) := Set.pi Set.univ (fun _ : Fin m ↦ R)
  have h_fin_S := fact_volume_pi_lt_top m hR_pos
  let c : ℝ≥0∞ := ENNReal.ofReal (volume.real R ^ (-(m : ℝ)))
  let μ : Measure (Config3 m) := c • volume.restrict S
  have hμ_univ : μ Set.univ = 1 := by
    simp only [μ, smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter, c]
    rw [← ofReal_measureReal (s := S) h_fin_S.out.ne, volume_real_pi_config3 m R,
      ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_natCast (volume.real R) m,
      ← Real.rpow_add hR_pos, neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one]
  let n : ℝ := 3 * (N : ℝ) / 2
  have hn_pos : 0 < n := by have : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN; dsimp only [n]; linarith
  let f : Config3 m → ℝ := fun y ↦ posPart (1 - (b / n) * W_Nl_free K ε Φ y)
  have hW_meas := aestronglyMeasurable_wFree K ε (hasMorreyPairPotential_continuousOn hΦ) hε S
  obtain ⟨L, _, hW_lb⟩ := wFree_bddBelow_ae hΦ N l hK hε R
  have hf_meas_μ : AEStronglyMeasurable f μ :=
    ((continuous_id.max continuous_const).comp_aestronglyMeasurable
      (aestronglyMeasurable_const.sub (hW_meas.const_mul (b / n)))).smul_measure c
  have heLp_eq : ∀ {k : ℝ}, k < n →
      eLpNorm' f (n - k) μ = ENNReal.ofReal (C_Nkl N k l K ε Φ R b) := fun {k} hk ↦ by
    have hp_pos : 0 < n - k := sub_pos.mpr hk
    have hint_S : IntegrableOn (fun y ↦ f y ^ (n - k)) S :=
      integrableOn_posPart_energy hW_meas hW_lb (by positivity) (div_nonneg hb hn_pos.le)
        hp_pos.le hR_pos
    rw [eLpNorm'_eq_lintegral_eNorm, lintegral_smul_measure]
    have hcongr : ∫⁻ y in S, ‖f y‖ₑ ^ (n - k) = ∫⁻ y in S, ENNReal.ofReal (f y ^ (n - k)) :=
      lintegral_congr fun y ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (posPart_nonneg _),
          ← ENNReal.ofReal_rpow_of_nonneg (posPart_nonneg _) hp_pos.le]
    have hint_nn : 0 ≤ volume.real R ^ (-(m : ℝ)) * ∫ y in S, f y ^ (n - k) :=
      mul_nonneg (by positivity) (integral_nonneg fun _ ↦ Real.rpow_nonneg (posPart_nonneg _) _)
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint_S
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (posPart_nonneg _) _)]
    dsimp only [c]
    rw [smul_eq_mul, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_rpow_of_nonneg hint_nn (one_div_nonneg.mpr hp_pos.le),
      one_div, C_Nkl_def, C_Nkl_pow_def]
  have hle := eLpNorm'_le_eLpNorm'_mul_rpow_measure_univ (sub_pos.mpr hk₂)
    (show n - k₂ ≤ n - k₁ by linarith) hf_meas_μ
  rw [hμ_univ, ENNReal.one_rpow, mul_one, heLp_eq hk₂, heLp_eq (hk₁₂.trans_lt hk₂)] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (C_Nkl_nonneg ..)).mp hle

/-- `L^p`-norm monotonicity in `k` for `C_Nkl_rho`. -/
theorem C_Nkl_rho_anti_k {Φ Φ' : ℝ → ℝ} {s δ : ℝ} (hΦ : HasMorreyPairPotential Φ Φ' s δ)
    {N l : ℕ} (hN : 1 ≤ N) {k₁ k₂ K D ρ b : ℝ} (hk₁₂ : k₁ ≤ k₂)
    (hk₂ : k₂ < 3 * (N : ℝ) / 2) (hK : 0 ≤ K) (hD : 0 < D) (hρ : 0 < ρ) (hb : 0 ≤ b)
    {R : Set Space3} (hR_pos : 0 < volume.real R) :
    C_Nkl_rho N k₂ l K D Φ R ρ b ≤ C_Nkl_rho N k₁ l K D Φ R ρ b := by
  rw [C_Nkl_rho_def, C_Nkl_rho_def]
  exact C_Nkl_anti_k hΦ hN hk₁₂ hk₂ hK (eps_of_rho_pos hN hD hρ hR_pos) hb hR_pos

private lemma tauZero_nonneg {K b : ℝ} (hK : 0 ≤ K) (hb : 0 ≤ b) (Φ : ℝ → ℝ) :
    0 ≤ tauZero K b Φ := by
  rw [tauZero_def]; refine integral_nonneg fun ξ ↦ sub_nonneg.mpr (Real.exp_le_one_iff.mpr ?_)
  have h0 : 0 ≤ posPartPhi Φ ‖ξ‖ := by rw [posPartPhi_def]; exact le_max_right _ _
  nlinarith [mul_nonneg hK hb]

private lemma tauZero_mono {Φ Φ' : ℝ → ℝ} {s δ K : ℝ} (hΦ : HasMorreyPairPotential Φ Φ' s δ)
    (hK : 0 ≤ K) {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb₁₂ : b₁ ≤ b₂) :
    tauZero K b₁ Φ ≤ tauZero K b₂ Φ := by
  rw [tauZero_def, tauZero_def]
  refine integral_mono (integrable_tauZero_integrand' hΦ hK hb₁)
    (integrable_tauZero_integrand' hΦ hK (hb₁.trans hb₁₂)) fun ξ ↦ ?_
  have hpos : 0 ≤ posPartPhi Φ ‖ξ‖ := by rw [posPartPhi_def]; exact le_max_right _ _
  exact sub_le_sub_left (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hK hpos])) 1

private lemma morreyPhiSeries_le_self {h : ℝ} (hh : 0 ≤ h) (hh1 : h ≤ 1) :
    morreyPhiSeries h ≤ h := by
  have htel : ∀ M : ℕ, ∑ ν ∈ Finset.range M,
      (1 / (((ν + 1 : ℕ) : ℝ) * ((ν + 2 : ℕ) : ℝ))) = 1 - ((M : ℝ) + 1)⁻¹ := fun M ↦ by
    have hsub : ∀ ν : ℕ, (1 / (((ν + 1 : ℕ) : ℝ) * ((ν + 2 : ℕ) : ℝ))) =
        -((1 / ((ν + 2 : ℕ) : ℝ)) - (1 / ((ν + 1 : ℕ) : ℝ))) := fun ν ↦ by
      push_cast; field_simp; ring
    simp_rw [hsub, Finset.sum_neg_distrib,
      Finset.sum_range_sub (fun ν : ℕ ↦ 1 / ((ν + 1 : ℕ) : ℝ))]; push_cast; ring
  have hhas1 : HasSum (fun ν : ℕ ↦ 1 / (((ν + 1 : ℕ) : ℝ) * ((ν + 2 : ℕ) : ℝ))) 1 :=
    (hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ by positivity) 1).mpr (by
      simp_rw [htel]; simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))))
  have hsum : Summable fun ν : ℕ ↦ h ^ (ν + 1) / (((ν + 1 : ℕ) : ℝ) * ((ν + 2 : ℕ) : ℝ)) :=
    hhas1.summable.of_nonneg_of_le (fun _ ↦ by positivity) fun ν ↦
      div_le_div_of_nonneg_right (pow_le_one₀ hh hh1) (by positivity)
  rw [morreyPhiSeries_def]
  calc ∑' ν : ℕ, h ^ (ν + 1) / (((ν + 1 : ℕ) : ℝ) * ((ν + 2 : ℕ) : ℝ))
      ≤ ∑' ν : ℕ, h * (1 / (((ν + 1 : ℕ) : ℝ) * ((ν + 2 : ℕ) : ℝ))) :=
        hsum.tsum_le_tsum (fun ν ↦ by
          rw [pow_succ', mul_div_assoc]
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (pow_le_one₀ hh hh1) (by positivity)) hh)
          (hhas1.summable.mul_left h)
    _ = h := by rw [tsum_mul_left, hhas1.tsum_eq, mul_one]

/-- Boundary equicontinuity at `b = 0`: uniformly for `ρ ∈ [ρ₁, ρ₂]` (`0 < ρ₁ ≤ ρ₂`) and large
`N`, `C_{Nkl}(ρ, b) → 1` as `b → 0⁺`. -/
theorem C_Nkl_rho_equicontinuous_at_zero {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) (k : ℝ) (l : ℕ) {K D ρ₁ ρ₂ : ℝ} (hK : 0 ≤ K)
    (hD : 0 < D) (hρ₁ : 0 < ρ₁) (hρ₁₂ : ρ₁ ≤ ρ₂) {R : Set Space3} (hR_pos : 0 < volume.real R)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N₀ : ℕ) (b₁ : ℝ), 1 ≤ N₀ ∧ 1 < 3 * (N₀ : ℝ) / 2 - k ∧ 0 < b₁ ∧
      ∀ {N : ℕ}, N₀ ≤ N → ∀ ρ ∈ Icc ρ₁ ρ₂, ∀ b ∈ Icc 0 b₁,
        |C_Nkl_rho N k l K D Φ R ρ b - 1| < ε := by
  obtain ⟨L, hL_nn, hL⟩ := C_Nkl_rho_le hΦ
  have hupper_aux : ∀ {N : ℕ} {k' ρ b ε₀ : ℝ}, 1 ≤ N → k' < 3 * (N : ℝ) / 2 → 0 < ρ →
      0 ≤ b → 0 < ε₀ → b ≤ ε₀ / (2 * (K * L + 1)) →
      C_Nkl_rho N k' l K D Φ R ρ b - 1 < ε₀ := fun {N k' ρ b ε₀} hN hkn hρ hb hε₀ hb_le ↦ by
    have hKL : 0 ≤ K * L := mul_nonneg hK hL_nn
    have h1 := hL hN hkn hK hD hρ hb hR_pos (l := l)
    have h2 : b * (K * L) ≤ b * (K * L + 1) := mul_le_mul_of_nonneg_left (by linarith) hb
    have h3 : b * (2 * (K * L + 1)) ≤ ε₀ := (le_div_iff₀ (by positivity)).mp hb_le
    nlinarith [mul_nonneg hb hKL]
  have aux_nonneg : ∀ {k' : ℝ}, 0 ≤ k' →
      ∃ (N₀ : ℕ) (b₁ : ℝ), 1 ≤ N₀ ∧ 1 < 3 * (N₀ : ℝ) / 2 - k' ∧ 0 < b₁ ∧
        ∀ {N : ℕ}, N₀ ≤ N → ∀ ρ ∈ Icc ρ₁ ρ₂, ∀ b ∈ Icc 0 b₁,
          |C_Nkl_rho N k' l K D Φ R ρ b - 1| < ε := fun {k'} hk' ↦ by
    let ε₀ : ℝ := min ε (1 / 2); let η : ℝ := min (ε₀ / 4) (1 / 4)
    have hε₀ : 0 < ε₀ := lt_min hε (by norm_num)
    have hη : 0 < η := lt_min (by positivity) (by norm_num)
    have hpow_lim : Tendsto (fun N : ℕ ↦ (1 / 12 : ℝ) ^ ((3 * (N : ℝ) / 2 - k')⁻¹))
        atTop (𝓝 1) := by
      have hexp : Tendsto (fun N : ℕ ↦ (3 * (N : ℝ) / 2 - k')⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (((tendsto_natCast_atTop_atTop.const_mul_atTop
          (by norm_num : (0 : ℝ) < 3)).atTop_div_const (by norm_num : (0 : ℝ) < 2)).atTop_add
            tendsto_const_nhds)
      simpa using tendsto_const_nhds.rpow hexp (Or.inl (by norm_num : (1 / 12 : ℝ) ≠ 0))
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
      (hpow_lim.eventually (lt_mem_nhds (by linarith : 1 - η < 1)))
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 * (k' + 2))
    let N₀ : ℕ := max 1 (max N₁ N₂)
    have hN₀_1 : 1 ≤ N₀ := le_max_left _ _
    have hN₀_N1 : N₁ ≤ N₀ := (le_max_left N₁ N₂).trans (le_max_right 1 _)
    have hN₀_n2 : 2 * (k' + 2) < (N₀ : ℝ) :=
      hN₂.trans_le (Nat.cast_le.mpr ((le_max_right N₁ N₂).trans (le_max_right 1 _)))
    let T_lim : ℝ := min 1 ((3 / 2) * η) * D / ρ₂
    have hρ₂ : 0 < ρ₂ := hρ₁.trans_le hρ₁₂
    obtain ⟨δ₁, hδ₁, hδ₁_bd⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
      (Metric.tendsto_nhds.mp (tauZero_tendsto_zero hΦ hK) T_lim (by positivity)))
    let b₁ : ℝ := min (δ₁ / 2) (ε₀ / (2 * (K * L + 1)))
    have hb₁ : 0 < b₁ := lt_min (half_pos hδ₁) (by positivity)
    refine ⟨N₀, b₁, hN₀_1, by linarith, hb₁, fun {N} hN ρ hρ b hb ↦ ?_⟩
    have hN1 : 1 ≤ N := hN₀_1.trans hN
    have hN_n2 : 2 * (k' + 2) < (N : ℝ) := hN₀_n2.trans_le (Nat.cast_le.mpr hN)
    have hkn : k' < 3 * (N : ℝ) / 2 := by linarith
    have hρ_pos : 0 < ρ := hρ₁.trans_le hρ.1
    have hupper := (hupper_aux hN1 hkn hρ_pos hb.1 hε₀ (hb.2.trans (min_le_right _ _))).trans_le
      (min_le_left _ _)
    have hτ_b1 : tauZero K b₁ Φ < T_lim := by
      have h1 := hδ₁_bd (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hb₁]
        exact (min_le_left _ _).trans_lt (half_lt_self hδ₁)) hb₁.le
      rw [Real.dist_eq, sub_zero] at h1; exact (abs_lt.mp h1).2
    let h : ℝ := ρ * tauZero K b Φ / D
    have hτ_nn : 0 ≤ tauZero K b Φ := tauZero_nonneg hK hb.1 Φ
    have hh_nn : 0 ≤ h := div_nonneg (mul_nonneg hρ_pos.le hτ_nn) hD.le
    have hh_le_T : h ≤ min 1 ((3 / 2) * η) := by
      calc h ≤ ρ₂ * tauZero K b₁ Φ / D := div_le_div_of_nonneg_right
            (mul_le_mul hρ.2 (tauZero_mono hΦ hK hb.1 hb.2) hτ_nn hρ₂.le) hD.le
        _ ≤ ρ₂ * T_lim / D := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hτ_b1.le hρ₂.le) hD.le
        _ = min 1 ((3 / 2) * η) := by dsimp only [T_lim]; field_simp [hρ₂.ne', hD.ne']
    have hh1 : h ≤ 1 := hh_le_T.trans (min_le_left _ _)
    have hη_le : η ≤ 1 / 4 := min_le_right _ _
    have h1_phi : 1 - η ≤ 1 - (2 / 3) * morreyPhiSeries h := by
      linarith [(morreyPhiSeries_le_self hh_nn hh1).trans (hh_le_T.trans (min_le_right _ _))]
    have hn_pos : 0 < 3 * (N : ℝ) / 2 := by positivity
    have hnk_pos : 0 < 3 * (N : ℝ) / 2 - k' := by linarith
    have hpow2 : (1 - η) ^ (2 : ℝ) ≤
        (1 - (2 / 3) * morreyPhiSeries h) ^ ((3 * (N : ℝ) / 2) / (3 * (N : ℝ) / 2 - k')) :=
      (Real.rpow_le_rpow_of_exponent_ge (by linarith) (by linarith)
        ((div_le_iff₀ hnk_pos).mpr (by linarith))).trans
        (Real.rpow_le_rpow (by linarith) h1_phi (div_nonneg hn_pos.le hnk_pos.le))
    have h67 := C_Nkl_ge_one_twelfth_rpow hΦ hN1 hk' hkn hK (eps_of_rho_pos hN1 hD hρ_pos hR_pos)
      hb.1 hD hR_pos (by
        have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]
        norm_num; field_simp [hN_ne, hD.ne']) hh1 (l := l)
    rw [← C_Nkl_rho_def] at h67
    have h1 : (1 - η) * (1 - η) ^ 2 ≤ C_Nkl_rho N k' l K D Φ R ρ b := by
      rw [← Real.rpow_two]
      exact (mul_le_mul (hN₁ N (hN₀_N1.trans hN)).le hpow2
        (Real.rpow_nonneg (by linarith) 2) (Real.rpow_nonneg (by norm_num) _)).trans h67
    have h2 : 1 - 3 * η ≤ (1 - η) * (1 - η) ^ 2 := by nlinarith [sq_nonneg η]
    have hη_eps : 3 * η < ε := by linarith [min_le_left (ε₀ / 4) (1 / 4), min_le_left ε (1 / 2)]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  rcases le_or_gt 0 k with hk0 | hk0
  · exact aux_nonneg hk0
  · obtain ⟨N₀, b₁, hN₀_1, _, hb₁, hbd⟩ := aux_nonneg (k' := 0) le_rfl
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((2 / 3 : ℝ) * (1 - k))
    let N₁ : ℕ := max N₀ N₂; let b₂ : ℝ := min b₁ (ε / (2 * (K * L + 1)))
    refine ⟨N₁, b₂, hN₀_1.trans (le_max_left _ _), by
      have : (2 / 3 : ℝ) * (1 - k) < N₁ := hN₂.trans_le (Nat.cast_le.mpr (le_max_right _ _))
      linarith, lt_min hb₁ (by positivity), fun {N} hN ρ hρ b hb ↦ ?_⟩
    have hN0 : N₀ ≤ N := (le_max_left N₀ N₂).trans hN
    have hN1 : 1 ≤ N := hN₀_1.trans hN0
    have hkn : k < 3 * (N : ℝ) / 2 := by
      have : (2 / 3 : ℝ) * (1 - k) < N :=
        hN₂.trans_le (Nat.cast_le.mpr ((le_max_right _ _).trans hN))
      linarith
    have hρ_pos : 0 < ρ := hρ₁.trans_le hρ.1
    have hanti := C_Nkl_rho_anti_k hΦ hN1 hk0.le (by positivity) hK hD hρ_pos hb.1 hR_pos (l := l)
    have h0_bd := hbd hN0 ρ hρ b ⟨hb.1, hb.2.trans (min_le_left _ _)⟩
    have hupper := hupper_aux hN1 hkn hρ_pos hb.1 hε (hb.2.trans (min_le_right _ _))
    exact abs_lt.mpr ⟨by linarith [(abs_lt.mp h0_bd).1], by linarith⟩

/-- Arzelà–Ascoli subsequence extraction on compact subsets of `{(ρ, b) | 0 < ρ ∧ 0 ≤ b}`. -/
theorem exists_subseq_C_Nkl_rho_tendstoUniformlyOn {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) (k : ℝ) (l : ℕ) {K D : ℝ} (hK : 0 ≤ K) (hD : 0 < D)
    {R : Set Space3} (hR_pos : 0 < volume.real R) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (C : ℝ → ℝ → ℝ),
      ∀ Kset : Set (ℝ × ℝ), Kset ⊆ Set.Ioi 0 ×ˢ Set.Ici 0 → IsCompact Kset →
        TendstoUniformlyOn (fun m (p : ℝ × ℝ) ↦ C_Nkl_rho (ψ (φ m)) k l K D Φ R p.1 p.2)
          (fun p ↦ C p.1 p.2) atTop Kset := by
  obtain ⟨J₀_raw, hJ₀_raw⟩ := exists_nat_gt ((2 / 3 : ℝ) * (1 + k))
  let J₀ : ℕ := max 1 J₀_raw
  have hN_ge : ∀ j : ℕ, 1 ≤ ψ (j + J₀) ∧ 1 < 3 * (ψ (j + J₀) : ℝ) / 2 - k := fun j ↦ by
    have h_le : J₀ ≤ ψ (j + J₀) := (Nat.le_add_left J₀ j).trans (hψ.id_le (j + J₀))
    have hlt : (2 / 3 : ℝ) * (1 + k) < ψ (j + J₀) :=
      hJ₀_raw.trans_le (Nat.cast_le.mpr ((le_max_right 1 J₀_raw).trans h_le))
    exact ⟨(le_max_left 1 J₀_raw).trans h_le, by linarith⟩
  let F : ℕ → (ℝ × ℝ) → ℝ :=
    fun j p ↦ C_Nkl_rho (ψ (j + J₀)) k l K D Φ R (Real.exp p.1) |p.2|
  have hF_equi : Equicontinuous F := by
    intro p₀; rw [Metric.equicontinuousAt_iff]; intro ε hε
    rcases ne_or_eq p₀.2 0 with hu₀_ne | hu₀_eq
    · have hu₀_pos : 0 < |p₀.2| := abs_pos.mpr hu₀_ne
      obtain ⟨M, hM⟩ := C_Nkl_rho_lipschitzOn_interior hΦ (k := k) hK hD
        (Real.exp_pos (p₀.1 - 1)) (Real.exp_le_exp.mpr (by linarith : p₀.1 - 1 ≤ p₀.1 + 1))
        (half_pos hu₀_pos) (by linarith : |p₀.2| / 2 ≤ |p₀.2| + 1) hR_pos
      have hU_open : IsOpen (Ioo (p₀.1 - 1) (p₀.1 + 1) ×ˢ
          {u : ℝ | |p₀.2| / 2 < |u| ∧ |u| < |p₀.2| + 1}) := isOpen_Ioo.prod
        ((isOpen_lt continuous_const continuous_abs).inter
          (isOpen_lt continuous_abs continuous_const))
      obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.isOpen_iff.mp hU_open p₀
        ⟨⟨by linarith, by linarith⟩, ⟨half_lt_self hu₀_pos, by linarith⟩⟩
      obtain ⟨r₂, hr₂, hr₂_bd⟩ := Metric.continuousAt_iff.mp
        (((Real.continuous_exp.comp continuous_fst).prodMk
          (continuous_abs.comp continuous_snd)).continuousAt (x := p₀))
        (ε / ((M : ℝ) + 1)) (by positivity)
      refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun p hp j ↦ ?_⟩
      have hp_U := hr₁_sub (hp.trans_le (min_le_left _ _))
      have hp_rect : (Real.exp p.1, |p.2|) ∈
          Icc (Real.exp (p₀.1 - 1)) (Real.exp (p₀.1 + 1)) ×ˢ Icc (|p₀.2| / 2) (|p₀.2| + 1) :=
        ⟨⟨(Real.exp_lt_exp.mpr hp_U.1.1).le, (Real.exp_lt_exp.mpr hp_U.1.2).le⟩,
         ⟨hp_U.2.1.le, hp_U.2.2.le⟩⟩
      have hp₀_rect : (Real.exp p₀.1, |p₀.2|) ∈
          Icc (Real.exp (p₀.1 - 1)) (Real.exp (p₀.1 + 1)) ×ˢ Icc (|p₀.2| / 2) (|p₀.2| + 1) :=
        ⟨⟨(Real.exp_lt_exp.mpr (by linarith : p₀.1 - 1 < p₀.1)).le,
          (Real.exp_lt_exp.mpr (by linarith : p₀.1 < p₀.1 + 1)).le⟩,
         ⟨(half_lt_self hu₀_pos).le, by linarith⟩⟩
      have hlip := (hM (l := l) (hN_ge j).1 (hN_ge j).2).dist_le_mul _ hp_rect _ hp₀_rect
      have hdist_lt := hr₂_bd (hp.trans_le (min_le_right _ _))
      rw [dist_comm]
      calc dist (F j p) (F j p₀)
          ≤ (M : ℝ) * dist (Real.exp p.1, |p.2|) (Real.exp p₀.1, |p₀.2|) := hlip
        _ ≤ (M : ℝ) * (ε / ((M : ℝ) + 1)) := mul_le_mul_of_nonneg_left hdist_lt.le M.coe_nonneg
        _ < ((M : ℝ) + 1) * (ε / ((M : ℝ) + 1)) := by
            nlinarith [div_pos hε (by positivity : (0 : ℝ) < (M : ℝ) + 1)]
        _ = ε := by field_simp
    · obtain ⟨N₁, b₁, _, _, hb₁, hbd⟩ := C_Nkl_rho_equicontinuous_at_zero hΦ k l hK hD
        (Real.exp_pos (p₀.1 - 1)) (Real.exp_le_exp.mpr (by linarith : p₀.1 - 1 ≤ p₀.1 + 1))
        hR_pos (half_pos hε)
      obtain ⟨J₁, hJ₁⟩ := tendsto_atTop_atTop.mp
        (hψ.tendsto_atTop.comp (tendsto_add_atTop_nat J₀)) N₁
      have hF_cont : ∀ j : ℕ, Continuous (F j) := fun j ↦
        (C_Nkl_rho_joint_continuousOn hΦ (hN_ge j).1 (by linarith [(hN_ge j).2]) hK hD hR_pos
          (l := l)).comp_continuous ((Real.continuous_exp.comp continuous_fst).prodMk
          (continuous_abs.comp continuous_snd)) fun p ↦ ⟨Real.exp_pos _, abs_nonneg _⟩
      choose δ_j hδ_j_pos hδ_j_bd using
        fun j : ℕ ↦ Metric.continuousAt_iff.mp ((hF_cont j).continuousAt (x := p₀)) ε hε
      let δ_min : ℝ := (Finset.range (J₁ + 1)).inf' Finset.nonempty_range_add_one δ_j
      have hδ_min_pos : 0 < δ_min := (Finset.lt_inf'_iff _).mpr fun j _ ↦ hδ_j_pos j
      refine ⟨min (min 1 b₁) δ_min, lt_min (by positivity) hδ_min_pos, fun p hp j ↦ ?_⟩
      by_cases hj : j < J₁ + 1
      · rw [dist_comm]
        exact hδ_j_bd j ((hp.trans_le (min_le_right _ _)).trans_le
          (Finset.inf'_le _ (Finset.mem_range.mpr hj)))
      · have hdist_p : dist p p₀ < min 1 b₁ := hp.trans_le (min_le_left _ _)
        have h1 : |p.1 - p₀.1| < 1 :=
          (abs_fst_sub_le_dist p p₀).trans_lt (hdist_p.trans_le (min_le_left _ _))
        have h2 : |p.2| < b₁ := by
          have h2' := (abs_snd_sub_le_dist p p₀).trans_lt (hdist_p.trans_le (min_le_right _ _))
          rwa [hu₀_eq, sub_zero] at h2'
        have hFp0 : F j p₀ = 1 := by
          dsimp only [F]; rw [hu₀_eq, abs_zero]; exact C_Nkl_rho_zero_right _ _ _ _ _ _ hR_pos _
        rw [dist_comm, Real.dist_eq, hFp0]
        exact (hbd (hJ₁ j (by omega)) (Real.exp p.1)
          ⟨(Real.exp_lt_exp.mpr (by linarith [(abs_lt.mp h1).1])).le,
           (Real.exp_lt_exp.mpr (by linarith [(abs_lt.mp h1).2])).le⟩
          |p.2| ⟨abs_nonneg _, h2.le⟩).trans (half_lt_self hε)
  obtain ⟨L, _, hL⟩ := C_Nkl_rho_le hΦ
  let G : ℕ → C(ℝ × ℝ, ℝ) :=
    fun j ↦ ⟨F j, continuous_iff_continuousAt.mpr fun p ↦ (hF_equi p).continuousAt j⟩
  have hG_pt : ∀ p : ℝ × ℝ, ∃ Q, IsCompact Q ∧ ∀ j : ℕ, G j p ∈ Q := fun p ↦
    ⟨Icc 0 (1 + (2 / 3) * |p.2| * K * L), isCompact_Icc, fun j ↦
      ⟨C_Nkl_rho_nonneg .., hL (hN_ge j).1 (by linarith [(hN_ge j).2]) hK hD (Real.exp_pos _)
        (abs_nonneg _) hR_pos⟩⟩
  obtain ⟨g, _, φ₀, hφ₀_mono, hφ₀_lim⟩ :=
    (ArzelaAscoli.isCompact_closure_range_of_equicontinuous hF_equi hG_pt).tendsto_subseq
      (fun j ↦ subset_closure (Set.mem_range_self j))
  refine ⟨fun m ↦ φ₀ m + J₀, fun a b hab ↦ Nat.add_lt_add_right (hφ₀_mono hab) J₀,
    fun ρ b ↦ g (Real.log ρ, b), fun Kset hKsub hKcomp ↦ ?_⟩
  let lift : ℝ × ℝ → ℝ × ℝ := fun p ↦ (Real.log p.1, p.2)
  have hK_lift : IsCompact (lift '' Kset) := hKcomp.image_of_continuousOn
    ((continuousOn_fst.log fun p hp ↦ (hKsub hp).1.ne').prodMk continuousOn_snd)
  have hunif := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hφ₀_lim)
    (lift '' Kset) hK_lift
  rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
  intro ε hε
  filter_upwards [hunif ε hε] with m hm p hp
  have hp_mem := hKsub hp
  have heq : F (φ₀ m) (lift p) = C_Nkl_rho (ψ (φ₀ m + J₀)) k l K D Φ R p.1 p.2 := by
    dsimp only [F, lift]; rw [Real.exp_log hp_mem.1, abs_of_nonneg hp_mem.2]
  simpa [G, heq, lift] using hm (lift p) ⟨p, hp, rfl⟩

/-! ### 2. Limit Properties, Rescaling `(6.24)`, `k`-Squeeze, and `(6.25)`–`(6.29)` -/

private lemma ev_k_lt {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) (c : ℝ) :
    ∀ᶠ m in atTop, 1 ≤ φ m ∧ c < 3 * (φ m : ℝ) / 2 := by
  obtain ⟨M, hM⟩ := exists_nat_gt ((2 / 3 : ℝ) * (c + 1))
  filter_upwards [hφ.eventually_ge_atTop (max 1 M)] with m hm
  have : (2 / 3 : ℝ) * (c + 1) < φ m :=
    hM.trans_le (Nat.cast_le.mpr ((le_max_right 1 M).trans hm))
  exact ⟨(le_max_left 1 M).trans hm, by linarith⟩

/-- Continuity of the subsequential limit `C` on `{(ρ, b) | 0 < ρ ∧ 0 ≤ b}`. -/
theorem C_limit_continuousOn {Φ Φ' : ℝ → ℝ} {s δ : ℝ} (hΦ : HasMorreyPairPotential Φ Φ' s δ)
    {k : ℝ} {l : ℕ} {K D : ℝ} (hK : 0 ≤ K) (hD : 0 < D) {R : Set Space3}
    (hR_pos : 0 < volume.real R) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {C : ℝ → ℝ → ℝ}
    (hlim : ∀ Kset : Set (ℝ × ℝ), Kset ⊆ Set.Ioi 0 ×ˢ Set.Ici 0 → IsCompact Kset →
      TendstoUniformlyOn (fun m (p : ℝ × ℝ) ↦ C_Nkl_rho (φ m) k l K D Φ R p.1 p.2)
        (fun p ↦ C p.1 p.2) atTop Kset) :
    ContinuousOn (fun p : ℝ × ℝ ↦ C p.1 p.2) (Set.Ioi 0 ×ˢ Set.Ici 0) := by
  intro p₀ hp₀
  let Kset : Set (ℝ × ℝ) := Icc (p₀.1 / 2) (p₀.1 + 1) ×ˢ Icc 0 (p₀.2 + 1)
  have hKsub : Kset ⊆ Set.Ioi 0 ×ˢ Set.Ici 0 :=
    fun p hp ↦ ⟨(half_pos hp₀.1).trans_le hp.1.1, hp.2.1⟩
  have hev : ∀ᶠ m in atTop, ContinuousOn (fun p : ℝ × ℝ ↦ C_Nkl_rho (φ m) k l K D Φ R p.1 p.2)
      Kset := (ev_k_lt hφ k).mono fun m hm ↦
    (C_Nkl_rho_joint_continuousOn hΦ hm.1 hm.2 hK hD hR_pos (l := l)).mono hKsub
  have hCK := (hlim Kset hKsub (isCompact_Icc.prod isCompact_Icc)).continuousOn hev.frequently
  have hp02_nn : 0 ≤ p₀.2 := hp₀.2
  have hV_mem : Ioo (p₀.1 / 2) (p₀.1 + 1) ×ˢ Ioo (-1 : ℝ) (p₀.2 + 1) ∈ 𝓝 p₀ :=
    (isOpen_Ioo.prod isOpen_Ioo).mem_nhds
      ⟨⟨half_lt_self hp₀.1, lt_add_one _⟩, ⟨by linarith, lt_add_one _⟩⟩
  have hp₀K : p₀ ∈ Kset :=
    ⟨⟨(half_lt_self hp₀.1).le, (lt_add_one _).le⟩, ⟨hp₀.2, (lt_add_one _).le⟩⟩
  exact (continuousWithinAt_inter hV_mem).mp ((hCK.continuousWithinAt hp₀K).mono
    fun p hp ↦ ⟨⟨hp.2.1.1.le, hp.2.1.2.le⟩, ⟨hp.1.2, hp.2.2.2.le⟩⟩)

/-- Convexity of `b ↦ C ρ b` on `[0, ∞)` for any pointwise limit `C`. -/
theorem convexOn_C_limit {Φ Φ' : ℝ → ℝ} {s δ : ℝ} (hΦ : HasMorreyPairPotential Φ Φ' s δ)
    {k : ℝ} {l : ℕ} {K D ρ : ℝ} (hK : 0 ≤ K) (hD : 0 < D) (hρ : 0 < ρ)
    {R : Set Space3} (hR_pos : 0 < volume.real R) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {C : ℝ → ℝ → ℝ}
    (hpt : ∀ b ∈ Ici (0 : ℝ),
      Tendsto (fun m ↦ C_Nkl_rho (φ m) k l K D Φ R ρ b) atTop (𝓝 (C ρ b))) :
    ConvexOn ℝ (Ici 0) (C ρ) :=
  TauCeti.convexOn_of_tendsto ((ev_k_lt hφ (k + 1)).mono fun _ hm ↦
    convexOn_C_Nkl_rho hΦ hm.1 (by linarith [hm.2]) hK hD hρ hR_pos) hpt

/-- Boundary value `C ρ 0 = 1`. -/
theorem C_limit_zero_right {N_seq : ℕ → ℕ} {k : ℝ} {l : ℕ} {K D ρ c : ℝ} {Φ : ℝ → ℝ}
    {R : Set Space3} (hR_pos : 0 < volume.real R)
    (hlim : Tendsto (fun m ↦ C_Nkl_rho (N_seq m) k l K D Φ R ρ 0) atTop (𝓝 c)) : c = 1 :=
  tendsto_nhds_unique hlim (by
    simpa only [C_Nkl_rho_zero_right _ _ _ _ _ _ hR_pos ρ] using tendsto_const_nhds)

/-- Nonnegativity of any limit value of `C_Nkl_rho`. -/
theorem C_limit_nonneg {N_seq : ℕ → ℕ} {k : ℝ} {l : ℕ} {K D ρ b c : ℝ} {Φ : ℝ → ℝ}
    {R : Set Space3} (hlim : Tendsto (fun m ↦ C_Nkl_rho (N_seq m) k l K D Φ R ρ b) atTop (𝓝 c)) :
    0 ≤ c :=
  ge_of_tendsto hlim (Eventually.of_forall fun _ ↦ C_Nkl_rho_nonneg ..)

/-- Linear upper bound `C ρ b ≤ 1 + (2 / 3) * b * K * L` inherited by any limit. -/
theorem C_limit_le {Φ Φ' : ℝ → ℝ} {s δ : ℝ} (hΦ : HasMorreyPairPotential Φ Φ' s δ) :
    ∃ L ≥ 0, ∀ {l : ℕ} {k K D ρ b c : ℝ} {R : Set Space3} {φ : ℕ → ℕ},
      Tendsto φ atTop atTop → 0 ≤ K → 0 < D → 0 < ρ → 0 ≤ b → 0 < volume.real R →
      Tendsto (fun m ↦ C_Nkl_rho (φ m) k l K D Φ R ρ b) atTop (𝓝 c) →
      c ≤ 1 + (2 / 3) * b * K * L := by
  obtain ⟨L, hL_nn, hL⟩ := C_Nkl_rho_le hΦ
  exact ⟨L, hL_nn, fun hφ hK hD hρ hb hR_pos hlim ↦
    le_of_tendsto hlim ((ev_k_lt hφ _).mono fun _ hm ↦ hL hm.1 hm.2 hK hD hρ hb hR_pos)⟩

/-- Uniform Lipschitz bound on compact interior rectangles `Icc ρ₁ ρ₂ ×ˢ Icc b₁ b₂` (`0 < ρ₁`,
`0 < b₁`) for the limit function `C`. -/
theorem C_limit_lipschitzOn_interior {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) {k K D ρ₁ ρ₂ b₁ b₂ : ℝ} (hK : 0 ≤ K) (hD : 0 < D)
    (hρ₁ : 0 < ρ₁) (hρ₁₂ : ρ₁ ≤ ρ₂) (hb₁ : 0 < b₁) (hb₁₂ : b₁ ≤ b₂) {R : Set Space3}
    (hR_pos : 0 < volume.real R) {l : ℕ} {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {C : ℝ → ℝ → ℝ}
    (hpt : ∀ p ∈ Icc ρ₁ ρ₂ ×ˢ Icc b₁ b₂,
      Tendsto (fun m ↦ C_Nkl_rho (φ m) k l K D Φ R p.1 p.2) atTop (𝓝 (C p.1 p.2))) :
    ∃ M : ℝ≥0, LipschitzOnWith M (fun p : ℝ × ℝ ↦ C p.1 p.2) (Icc ρ₁ ρ₂ ×ˢ Icc b₁ b₂) := by
  obtain ⟨M, hM⟩ := C_Nkl_rho_lipschitzOn_interior hΦ (k := k) hK hD hρ₁ hρ₁₂ hb₁ hb₁₂ hR_pos
  refine ⟨M, LipschitzOnWith.of_dist_le_mul fun p hp q hq ↦
    le_of_tendsto ((hpt p hp).dist (hpt q hq)) ((ev_k_lt hφ (k + 1)).mono fun _ hm ↦
      (hM hm.1 (by linarith [hm.2])).dist_le_mul p hp q hq)⟩

/-- Repaired exact finite-`N` rescaling identity `(6.24)` for `C_Nkl_rho`, retaining the factor
`(1 - l / N)` on `b` as well as on `ρ`. -/
theorem C_Nkl_rho_eq_zero_rescaled {N l : ℕ} (hN : 1 ≤ N) (hl : l ≤ N) (k K D : ℝ)
    (Φ : ℝ → ℝ) {R : Set Space3} (ρ b : ℝ) :
    C_Nkl_rho N k l K D Φ R ρ b =
      C_Nkl_rho (N - l) (k - 3 * (l : ℝ) / 2) 0 K D Φ R
        (ρ * (1 - (l : ℝ) / (N : ℝ))) (b * (1 - (l : ℝ) / (N : ℝ))) := by
  rw [C_Nkl_rho_def, C_Nkl_rho_def]
  rcases eq_or_lt_of_le hl with rfl | hlt
  · have hw0 : ∀ (ε : ℝ) (y : Config3 (l - l)), W_Nl_free K ε Φ y = 0 := fun ε y ↦ by
      rw [W_Nl_free_def, Finset.sum_eq_zero, mul_zero]; intro i _; exact absurd i.isLt (by omega)
    rw [C_Nkl_def, C_Nkl_def, C_Nkl_pow_def, C_Nkl_pow_def]
    simp only [Nat.sub_self, Nat.sub_zero, Nat.cast_zero]
    rw [show 3 * (0 : ℝ) / 2 - (k - 3 * (l : ℝ) / 2) = 3 * (l : ℝ) / 2 - k by ring]
    congr 2; exact integral_congr_ae (Eventually.of_forall fun y ↦ by
      dsimp only; rw [hw0, hw0, mul_zero, mul_zero])
  · have hsub : ((N - l : ℕ) : ℝ) = (N : ℝ) - (l : ℝ) := Nat.cast_sub hl
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hNl0 : ((N - l : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have heps : ((ρ * (1 - (l : ℝ) / (N : ℝ))) * volume.real R /
        (((N - l : ℕ) : ℝ) * D)) ^ (1 / 3 : ℝ) =
        (ρ * volume.real R / ((N : ℝ) * D)) ^ (1 / 3 : ℝ) := by
      congr 1; rw [hsub]; field_simp [hN0, show (N : ℝ) - (l : ℝ) ≠ 0 by
        rw [← hsub]; exact hNl0]
    rw [heps]; exact C_Nkl_eq_zero_rescaled hl k K _ Φ R b

/-- Independence of `(k, l)` in `(6.24)`: any limit `C` of `C_{φ m, k, l}` coincides with the
limit `C₀` of `C_{φ m - l, k - 3 l / 2, 0}`. -/
theorem C_limit_eq_zero_rescaled {k : ℝ} {l : ℕ} {K D : ℝ} {Φ : ℝ → ℝ} {R : Set Space3}
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {C C₀ : ℝ → ℝ → ℝ}
    (hlim : ∀ ρ b, 0 < ρ → 0 ≤ b →
      Tendsto (fun m ↦ C_Nkl_rho (φ m) k l K D Φ R ρ b) atTop (𝓝 (C ρ b)))
    (hlim₀ : ∀ Kset : Set (ℝ × ℝ), Kset ⊆ Set.Ioi 0 ×ˢ Set.Ici 0 → IsCompact Kset →
      TendstoUniformlyOn (fun m (p : ℝ × ℝ) ↦
          C_Nkl_rho (φ m - l) (k - 3 * (l : ℝ) / 2) 0 K D Φ R p.1 p.2)
        (fun p ↦ C₀ p.1 p.2) atTop Kset)
    (hC₀_cont : ContinuousOn (fun p : ℝ × ℝ ↦ C₀ p.1 p.2) (Set.Ioi 0 ×ˢ Set.Ici 0)) :
    ∀ ρ b, 0 < ρ → 0 ≤ b → C ρ b = C₀ ρ b := by
  intro ρ b hρ hb
  let Kset : Set (ℝ × ℝ) := Icc (ρ / 2) ρ ×ˢ Icc 0 b
  have hKsub : Kset ⊆ Set.Ioi 0 ×ˢ Set.Ici 0 := fun p hp ↦ ⟨(half_pos hρ).trans_le hp.1.1, hp.2.1⟩
  let g : ℕ → ℝ × ℝ := fun m ↦ (ρ * (1 - (l : ℝ) / (φ m : ℝ)), b * (1 - (l : ℝ) / (φ m : ℝ)))
  have hfac : Tendsto (fun m ↦ (1 : ℝ) - (l : ℝ) / (φ m : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hφ))
  have hg_lim : Tendsto g atTop (𝓝 (ρ, b)) := by
    simpa using (tendsto_const_nhds.mul hfac).prodMk_nhds (tendsto_const_nhds.mul hfac)
  have hg_K : ∀ᶠ m in atTop, g m ∈ Kset := by
    filter_upwards [hφ.eventually_ge_atTop (max 1 (2 * l))] with m hm
    have h2l : 2 * (l : ℝ) ≤ φ m := by exact_mod_cast (le_max_right 1 (2 * l)).trans hm
    have hm_pos : (0 : ℝ) < φ m :=
      Nat.cast_pos.mpr (by have := (le_max_left 1 (2 * l)).trans hm; omega)
    have h12 : (1 / 2 : ℝ) ≤ 1 - (l : ℝ) / (φ m : ℝ) := by
      have hdiv : (l : ℝ) / (φ m : ℝ) ≤ 1 / 2 := (div_le_iff₀ hm_pos).mpr (by linarith)
      linarith
    have hle1 : 1 - (l : ℝ) / (φ m : ℝ) ≤ 1 := sub_le_self 1 (by positivity)
    exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
  have hrhs := (hlim₀ Kset hKsub (isCompact_Icc.prod isCompact_Icc)).tendsto_comp
    ((hC₀_cont (ρ, b) ⟨hρ, hb⟩).mono hKsub) (tendsto_nhdsWithin_iff.mpr ⟨hg_lim, hg_K⟩)
  have heq : ∀ᶠ m in atTop,
      C_Nkl_rho (φ m) k l K D Φ R ρ b =
        C_Nkl_rho (φ m - l) (k - 3 * (l : ℝ) / 2) 0 K D Φ R (g m).1 (g m).2 := by
    filter_upwards [hφ.eventually_ge_atTop (max 1 l)] with m hm
    exact C_Nkl_rho_eq_zero_rescaled ((le_max_left 1 l).trans hm) ((le_max_right 1 l).trans hm)
      k K D Φ ρ b
  exact tendsto_nhds_unique (hlim ρ b hρ hb) (hrhs.congr' (heq.mono fun _ h ↦ h.symm))

private lemma C_Nkl_pow_squeeze {Φ Φ' : ℝ → ℝ} {s δ : ℝ} (hΦ : HasMorreyPairPotential Φ Φ' s δ) :
    ∃ L ≥ 0, ∀ {N l : ℕ} {k₁ k₂ K ε b : ℝ} {R : Set Space3},
      1 ≤ N → k₁ ≤ k₂ → k₂ < 3 * (N : ℝ) / 2 → 0 ≤ K → 0 < ε → 0 ≤ b → 0 < volume.real R →
      C_Nkl_pow N k₁ l K ε Φ R b ≤
        C_Nkl_pow N k₂ l K ε Φ R b * (1 + (2 / 3) * b * K * L) ^ (k₂ - k₁) := by
  obtain ⟨L, hL_nn, hL⟩ := morrey_pair_sum_lower_bound_rescaled hΦ
  refine ⟨L, hL_nn, fun {N l k₁ k₂ K ε b R} hN hk₁₂ hk₂ hK hε hb hR_pos ↦ ?_⟩
  let m : ℕ := N - l; let S : Set (Config3 m) := Set.pi Set.univ (fun _ : Fin m ↦ R)
  have h_fin_S := fact_volume_pi_lt_top m hR_pos
  let n : ℝ := 3 * (N : ℝ) / 2
  have hn_pos : 0 < n := by have : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN; dsimp only [n]; linarith
  let A : ℝ := 1 + (2 / 3) * b * K * L
  have hW_lb : ∀ᵐ y ∂(volume.restrict S), -((N : ℝ) * K * L) ≤ W_Nl_free K ε Φ y := by
    filter_upwards [ae_restrict_of_ae (ae_injective_config3 m)] with y hy
    rw [W_Nl_free_def]
    have h1 := mul_le_mul_of_nonneg_left (hL hε m y hy) hK
    have hmN : (m : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N l
    nlinarith [mul_nonneg hK hL_nn]
  have hW_meas := aestronglyMeasurable_wFree K ε (hasMorreyPairPotential_continuousOn hΦ) hε S
  have hint1 := integrableOn_posPart_energy hW_meas hW_lb (by positivity)
    (div_nonneg hb hn_pos.le) (p := n - k₁) (by dsimp only [n]; linarith) hR_pos
  have hint2 := integrableOn_posPart_energy hW_meas hW_lb (by positivity)
    (div_nonneg hb hn_pos.le) (p := n - k₂) (by dsimp only [n]; linarith) hR_pos
  have hae : ∀ᵐ y ∂(volume.restrict S),
      posPart (1 - (b / n) * W_Nl_free K ε Φ y) ^ (n - k₁) ≤
        posPart (1 - (b / n) * W_Nl_free K ε Φ y) ^ (n - k₂) * A ^ (k₂ - k₁) := by
    filter_upwards [hW_lb] with y hy
    let u : ℝ := posPart (1 - (b / n) * W_Nl_free K ε Φ y)
    have hu_nn : 0 ≤ u := posPart_nonneg _
    have hu_le : u ≤ A := by
      dsimp only [u, A]; rw [posPart_def]
      have h1 := mul_le_mul_of_nonneg_left hy (div_nonneg hb hn_pos.le)
      have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hcalc : (b / n) * ((N : ℝ) * K * L) = (2 / 3) * b * K * L := by
        dsimp only [n]; field_simp [hN_ne]
      exact max_le (by linarith) (by positivity)
    rcases hu_nn.eq_or_lt with hu0 | hu_pos
    · change u ^ (n - k₁) ≤ u ^ (n - k₂) * A ^ (k₂ - k₁)
      rw [← hu0, Real.zero_rpow (by dsimp only [n]; linarith),
        Real.zero_rpow (by dsimp only [n]; linarith), zero_mul]
    · have hexp : n - k₁ = (n - k₂) + (k₂ - k₁) := by ring
      rw [show posPart (1 - (b / n) * W_Nl_free K ε Φ y) = u from rfl, hexp, Real.rpow_add hu_pos]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu_nn hu_le (sub_nonneg.mpr hk₁₂))
        (Real.rpow_nonneg hu_nn _)
  have hint_le := (integral_mono_ae hint1 (hint2.mul_const _) hae).trans_eq (integral_mul_const _ _)
  rw [C_Nkl_pow_def, C_Nkl_pow_def]
  exact (mul_le_mul_of_nonneg_left hint_le (Real.rpow_nonneg hR_pos.le _)).trans_eq (by ring)

private lemma C_Nkl_rho_squeeze_le {Φ Φ' : ℝ → ℝ} {s δ : ℝ} (hΦ : HasMorreyPairPotential Φ Φ' s δ) :
    ∃ L ≥ 0, ∀ {N l : ℕ} {k₁ k₂ K D ρ b : ℝ} {R : Set Space3},
      1 ≤ N → k₁ ≤ k₂ → k₂ < 3 * (N : ℝ) / 2 → 0 ≤ K → 0 < D → 0 < ρ → 0 ≤ b →
      0 < volume.real R →
      C_Nkl_rho N k₁ l K D Φ R ρ b ^ ((3 * (N : ℝ) / 2 - k₁) / (3 * (N : ℝ) / 2 - k₂)) ≤
        C_Nkl_rho N k₂ l K D Φ R ρ b *
          (1 + (2 / 3) * b * K * L) ^ ((k₂ - k₁) / (3 * (N : ℝ) / 2 - k₂)) := by
  obtain ⟨L, hL_nn, hsq⟩ := C_Nkl_pow_squeeze hΦ
  refine ⟨L, hL_nn, fun {N l k₁ k₂ K D ρ b R} hN hk₁₂ hk₂ hK hD hρ hb hR_pos ↦ ?_⟩
  let n : ℝ := 3 * (N : ℝ) / 2
  have hp1 : 0 < n - k₁ := by dsimp only [n]; linarith
  have hp2 : 0 < n - k₂ := by dsimp only [n]; linarith
  let ε : ℝ := (ρ * volume.real R / ((N : ℝ) * D)) ^ (1 / 3 : ℝ)
  have h1 := hsq hN hk₁₂ hk₂ hK (eps_of_rho_pos hN hD hρ hR_pos) hb hR_pos (l := l)
  have hpow1 : C_Nkl_rho N k₁ l K D Φ R ρ b ^ (n - k₁) = C_Nkl_pow N k₁ l K ε Φ R b := by
    rw [C_Nkl_rho_def, C_Nkl_def, ← Real.rpow_mul (C_Nkl_pow_nonneg ..)]
    dsimp only [n, ε]; rw [inv_mul_cancel₀ hp1.ne', Real.rpow_one]
  have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (C_Nkl_rho_nonneg ..) _) (hpow1 ▸ h1)
    (inv_nonneg.mpr hp2.le)
  have hA_nn : 0 ≤ 1 + (2 / 3) * b * K * L := by positivity
  rw [← Real.rpow_mul (C_Nkl_rho_nonneg ..),
    Real.mul_rpow (C_Nkl_pow_nonneg ..) (Real.rpow_nonneg hA_nn _), ← Real.rpow_mul hA_nn] at h2
  dsimp only [n, ε] at h2
  simpa only [C_Nkl_rho_def, C_Nkl_def, div_eq_mul_inv] using h2

private lemma tendstoUniformlyOn_rpow_mul {α : Type*} {F : ℕ → α → ℝ} {G : α → ℝ} {K : Set α}
    {t c : ℕ → ℝ} {B : ℝ} (_ : 0 ≤ B)
    (hF_bd : ∀ᶠ m in atTop, ∀ p ∈ K, 0 ≤ F m p ∧ F m p ≤ B)
    (hG_bd : ∀ p ∈ K, 0 ≤ G p ∧ G p ≤ B) (hFG : TendstoUniformlyOn F G atTop K)
    (ht : Tendsto t atTop (𝓝 1)) (hc : Tendsto c atTop (𝓝 1)) :
    TendstoUniformlyOn (fun m p ↦ F m p ^ t m * c m) G atTop K := by
  have hunif := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
    (s := Icc 0 B ×ˢ Icc (1 / 2 : ℝ) 2)
    fun q hq ↦ (Real.continuousAt_rpow_of_pos q (by linarith [hq.2.1])).continuousWithinAt
  rw [Metric.tendstoUniformlyOn_iff] at hFG ⊢; intro ε hε
  obtain ⟨δ, hδ, hδ_bd⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / 2) (half_pos hε)
  have ht_ev : ∀ᶠ m in atTop, |t m - 1| < δ ∧ t m ∈ Icc (1 / 2 : ℝ) 2 := by
    filter_upwards [Metric.tendsto_nhds.mp ht (min δ (1 / 2)) (lt_min hδ (by norm_num))] with m hm
    rw [Real.dist_eq] at hm; have hlt := abs_lt.mp hm
    exact ⟨abs_lt.mpr ⟨(neg_le_neg (min_le_left _ _)).trans_lt hlt.1,
        hlt.2.trans_le (min_le_left _ _)⟩,
      ⟨by linarith [hlt.1, min_le_right δ (1 / 2)], by linarith [hlt.2, min_le_right δ (1 / 2)]⟩⟩
  have hM_pos : 0 < B + ε / 2 + 1 := by positivity
  filter_upwards [hF_bd, hFG (min δ 1) (lt_min hδ zero_lt_one), ht_ev,
    Metric.tendsto_nhds.mp hc (ε / (2 * (B + ε / 2 + 1))) (by positivity)]
    with m hFm hFGm htm hcm p hp
  have hdist_lt : dist (G p, (1 : ℝ)) (F m p, t m) < δ := by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨(hFGm p hp).trans_le (min_le_left _ _),
      by simpa [Real.dist_eq, abs_sub_comm] using htm.1⟩
  have hrpow : |G p - F m p ^ t m| < ε / 2 := by
    simpa [Real.dist_eq, Real.rpow_one] using hδ_bd (G p, 1)
      ⟨hG_bd p hp, ⟨by norm_num, by norm_num⟩⟩ (F m p, t m) ⟨hFm p hp, htm.2⟩ hdist_lt
  have hX_bd : F m p ^ t m ≤ B + ε / 2 := by linarith [(hG_bd p hp).2, (abs_lt.mp hrpow).1]
  have hcm' : |c m - 1| < ε / (2 * (B + ε / 2 + 1)) := by simpa [Real.dist_eq] using hcm
  have hmul : |F m p ^ t m * (c m - 1)| < ε / 2 := by
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (hFm p hp).1 _)]
    calc F m p ^ t m * |c m - 1|
        ≤ (B + ε / 2) * (ε / (2 * (B + ε / 2 + 1))) :=
          mul_le_mul hX_bd hcm'.le (abs_nonneg _) (by positivity)
      _ < (B + ε / 2 + 1) * (ε / (2 * (B + ε / 2 + 1))) :=
          mul_lt_mul_of_pos_right (lt_add_one _) (by positivity)
      _ = ε / 2 := by field_simp [hM_pos.ne']
  rw [Real.dist_eq, show G p - F m p ^ t m * c m =
    (G p - F m p ^ t m) + (-(F m p ^ t m * (c m - 1))) by ring]
  exact (abs_add_le _ _).trans_lt (by rw [abs_neg]; linarith)

/-- Uniform convergence for any shift in `k`: if `C_{φ m, k₁, l}` converges uniformly on compact
subsets of `{(ρ, b) | 0 < ρ ∧ 0 ≤ b}` to `C`, then so does `C_{φ m, k₂, l}` for every `k₂ : ℝ`
(covering both `C > 0` and `C = 0`). -/
theorem tendstoUniformlyOn_C_Nkl_rho_of_shift {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) (k₁ k₂ : ℝ) (l : ℕ) {K D : ℝ} (hK : 0 ≤ K)
    (hD : 0 < D) {R : Set Space3} (hR_pos : 0 < volume.real R) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) {C : ℝ → ℝ → ℝ}
    (hlim : ∀ Kset : Set (ℝ × ℝ), Kset ⊆ Set.Ioi 0 ×ˢ Set.Ici 0 → IsCompact Kset →
      TendstoUniformlyOn (fun m (p : ℝ × ℝ) ↦ C_Nkl_rho (φ m) k₁ l K D Φ R p.1 p.2)
        (fun p ↦ C p.1 p.2) atTop Kset) :
    ∀ Kset : Set (ℝ × ℝ), Kset ⊆ Set.Ioi 0 ×ˢ Set.Ici 0 → IsCompact Kset →
      TendstoUniformlyOn (fun m (p : ℝ × ℝ) ↦ C_Nkl_rho (φ m) k₂ l K D Φ R p.1 p.2)
        (fun p ↦ C p.1 p.2) atTop Kset := by
  intro Kset hKsub hKcomp
  obtain ⟨L, hL_nn, hsq⟩ := C_Nkl_rho_squeeze_le hΦ
  obtain ⟨L₀, hL₀_nn, hL₀⟩ := C_Nkl_rho_le hΦ
  obtain ⟨R₀, hR₀⟩ := hKcomp.isBounded.subset_closedBall (0 : ℝ × ℝ)
  let B₀ : ℝ := max R₀ 0
  let B_max : ℝ := max (1 + (2 / 3) * B₀ * K * L) (1 + (2 / 3) * B₀ * K * L₀)
  have hB_ge : 1 ≤ B_max := le_trans (le_add_of_nonneg_right (by positivity)) (le_max_left _ _)
  have hp2_le : ∀ p ∈ Kset, p.2 ≤ B₀ := fun p hp ↦
    (le_abs_self p.2).trans (((by simpa [Real.norm_eq_abs] using norm_snd_le p : |p.2| ≤ ‖p‖).trans
      (mem_closedBall_zero_iff.mp (hR₀ hp))).trans (le_max_left _ _))
  let n : ℕ → ℝ := fun m ↦ 3 * (φ m : ℝ) / 2
  have hn_lim : Tendsto n atTop atTop :=
    ((tendsto_natCast_atTop_atTop.comp hφ).const_mul_atTop (by norm_num)).atTop_div_const
      (by norm_num)
  have hm_ev : ∀ᶠ m in atTop, 1 ≤ φ m ∧ k₁ < n m ∧ k₂ < n m :=
    (ev_k_lt hφ (max k₁ k₂)).mono fun _ hm ↦
      ⟨hm.1, by dsimp only [n]; linarith [le_max_left k₁ k₂, hm.2],
        by dsimp only [n]; linarith [le_max_right k₁ k₂, hm.2]⟩
  have hF_bd : ∀ᶠ m in atTop, ∀ p ∈ Kset,
      0 ≤ C_Nkl_rho (φ m) k₁ l K D Φ R p.1 p.2 ∧
        C_Nkl_rho (φ m) k₁ l K D Φ R p.1 p.2 ≤ B_max := by
    filter_upwards [hm_ev] with m hm p hp
    have h1 := hL₀ hm.1 hm.2.1 hK hD (hKsub hp).1 (hKsub hp).2 hR_pos (l := l)
    have hKL : 0 ≤ K * L₀ := mul_nonneg hK hL₀_nn; have hp2 := hp2_le p hp
    have h2 : 1 + (2 / 3) * p.2 * K * L₀ ≤ 1 + (2 / 3) * B₀ * K * L₀ := by nlinarith
    exact ⟨C_Nkl_rho_nonneg .., (h1.trans h2).trans (le_max_right _ _)⟩
  have hG_bd : ∀ p ∈ Kset, 0 ≤ C p.1 p.2 ∧ C p.1 p.2 ≤ B_max := fun p hp ↦ by
    have hpt := (hlim Kset hKsub hKcomp).tendsto_at hp
    exact ⟨C_limit_nonneg hpt, le_of_tendsto hpt (hF_bd.mono fun _ hm ↦ (hm p hp).2)⟩
  let t : ℕ → ℝ := fun m ↦ (n m - k₁) / (n m - k₂)
  let c : ℕ → ℝ := fun m ↦ B_max ^ ((k₁ - k₂) / (n m - k₂))
  have ht_lim : Tendsto t atTop (𝓝 1) := by
    have h1 : ∀ᶠ m in atTop, t m = (1 - k₁ / n m) / (1 - k₂ / n m) := by
      filter_upwards [hn_lim.eventually_gt_atTop (max 0 k₂)] with m hm
      have hn0 : n m ≠ 0 := (lt_of_le_of_lt (le_max_left _ _) hm).ne'
      have hnk : n m - k₂ ≠ 0 := sub_ne_zero.mpr (lt_of_le_of_lt (le_max_right _ _) hm).ne'
      dsimp only [t]; field_simp [hn0, hnk]
    have hl : Tendsto (fun m ↦ (1 - k₁ / n m) / (1 - k₂ / n m)) atTop
        (𝓝 ((1 - 0) / (1 - 0))) :=
      (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hn_lim)).div
        (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hn_lim)) (by norm_num)
    rw [sub_zero, div_one] at hl; exact hl.congr' (h1.mono fun _ h ↦ h.symm)
  have hc_lim : Tendsto c atTop (𝓝 1) := by
    have hexp : Tendsto (fun m ↦ (k₁ - k₂) / (n m - k₂)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (by simpa only [sub_eq_add_neg] using hn_lim.atTop_add tendsto_const_nhds)
    simpa [c] using tendsto_const_nhds.rpow hexp (Or.inl (by linarith : B_max ≠ 0))
  have hprod_unif := tendstoUniformlyOn_rpow_mul (by linarith) hF_bd hG_bd
    (hlim Kset hKsub hKcomp) ht_lim hc_lim
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  filter_upwards [hm_ev, Metric.tendstoUniformlyOn_iff.mp (hlim Kset hKsub hKcomp) ε hε,
    Metric.tendstoUniformlyOn_iff.mp hprod_unif ε hε] with m hm hu1 hu2 p hp
  have hp1 : 0 < n m - k₁ := sub_pos.mpr hm.2.1; have hp2 : 0 < n m - k₂ := sub_pos.mpr hm.2.2
  have hp2_nn : 0 ≤ p.2 := (hKsub hp).2
  have hA_nn : 0 ≤ 1 + (2 / 3) * p.2 * K * L := by positivity
  have hA_le_B : 1 + (2 / 3) * p.2 * K * L ≤ B_max := by
    have hKL : 0 ≤ K * L := mul_nonneg hK hL_nn; have hp2' := hp2_le p hp
    have h2 : 1 + (2 / 3) * p.2 * K * L ≤ 1 + (2 / 3) * B₀ * K * L := by nlinarith
    exact h2.trans (le_max_left _ _)
  have h1_lt := abs_lt.mp (by simpa [Real.dist_eq] using hu1 p hp)
  have h2_lt := abs_lt.mp (by simpa [Real.dist_eq] using hu2 p hp)
  rw [dist_comm, Real.dist_eq, abs_lt]
  rcases le_total k₁ k₂ with hk₁₂ | hk₂₁
  · have hanti := C_Nkl_rho_anti_k hΦ hm.1 hk₁₂ hm.2.2 hK hD (hKsub hp).1 hp2_nn hR_pos (l := l)
    have h0 := (hsq hm.1 hk₁₂ hm.2.2 hK hD (hKsub hp).1 hp2_nn hR_pos (l := l)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hA_nn hA_le_B
        (div_nonneg (sub_nonneg.mpr hk₁₂) hp2.le)) (C_Nkl_rho_nonneg ..))
    have hc_inv : (B_max ^ ((k₂ - k₁) / (n m - k₂)))⁻¹ = c m := by
      dsimp only [c]; rw [← Real.rpow_neg (by linarith)]; congr 1; ring
    have hlow : C_Nkl_rho (φ m) k₁ l K D Φ R p.1 p.2 ^ t m * c m ≤
        C_Nkl_rho (φ m) k₂ l K D Φ R p.1 p.2 := by
      rw [← div_le_iff₀ (Real.rpow_pos_of_pos (by linarith) _), div_eq_mul_inv, hc_inv] at h0
      exact h0
    exact ⟨by linarith, by linarith⟩
  · have hanti := C_Nkl_rho_anti_k hΦ hm.1 hk₂₁ hm.2.1 hK hD (hKsub hp).1 hp2_nn hR_pos (l := l)
    have h0 := (hsq hm.1 hk₂₁ hm.2.1 hK hD (hKsub hp).1 hp2_nn hR_pos (l := l)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hA_nn hA_le_B
        (div_nonneg (sub_nonneg.mpr hk₂₁) hp1.le)) (C_Nkl_rho_nonneg ..))
    have h1' := Real.rpow_le_rpow (Real.rpow_nonneg (C_Nkl_rho_nonneg ..) _) h0
      (div_nonneg hp1.le hp2.le)
    have hC1_nn : 0 ≤ C_Nkl_rho (φ m) k₁ l K D Φ R p.1 p.2 := C_Nkl_rho_nonneg ..
    have hB_nn : 0 ≤ B_max := by linarith
    rw [← Real.rpow_mul (C_Nkl_rho_nonneg ..),
      Real.mul_rpow hC1_nn (Real.rpow_nonneg hB_nn _), ← Real.rpow_mul hB_nn,
      show (n m - k₂) / (n m - k₁) * ((n m - k₁) / (n m - k₂)) = 1 by field_simp [hp1.ne', hp2.ne'],
      Real.rpow_one,
      show (k₁ - k₂) / (n m - k₁) * ((n m - k₁) / (n m - k₂)) = (k₁ - k₂) / (n m - k₂) by
        field_simp [hp1.ne', hp2.ne']] at h1'
    exact ⟨by linarith, by linarith⟩

/-- Uniform convergence for every real `k : ℝ` along a `k = 0` subsequence. -/
theorem tendstoUniformlyOn_C_Nkl_rho_of_zero {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) (k : ℝ) (l : ℕ) {K D : ℝ} (hK : 0 ≤ K)
    (hD : 0 < D) {R : Set Space3} (hR_pos : 0 < volume.real R) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) {C : ℝ → ℝ → ℝ}
    (hlim : ∀ Kset : Set (ℝ × ℝ), Kset ⊆ Set.Ioi 0 ×ˢ Set.Ici 0 → IsCompact Kset →
      TendstoUniformlyOn (fun m (p : ℝ × ℝ) ↦ C_Nkl_rho (φ m) 0 l K D Φ R p.1 p.2)
        (fun p ↦ C p.1 p.2) atTop Kset) :
    ∀ Kset : Set (ℝ × ℝ), Kset ⊆ Set.Ioi 0 ×ˢ Set.Ici 0 → IsCompact Kset →
      TendstoUniformlyOn (fun m (p : ℝ × ℝ) ↦ C_Nkl_rho (φ m) k l K D Φ R p.1 p.2)
        (fun p ↦ C p.1 p.2) atTop Kset :=
  tendstoUniformlyOn_C_Nkl_rho_of_shift hΦ 0 k l hK hD hR_pos hφ hlim

/-- Positivity propagation from `k = 0` to all `k < 3 * N / 2`. -/
theorem c_nkl_pos_of_zero_pos {Φ Φ' : ℝ → ℝ} {s δ : ℝ} (hΦ : HasMorreyPairPotential Φ Φ' s δ)
    {N l : ℕ} (hN : 1 ≤ N) {k K ε b : ℝ} (hk : k < 3 * (N : ℝ) / 2) (hK : 0 ≤ K) (hε : 0 < ε)
    (hb : 0 ≤ b) {R : Set Space3} (hR_pos : 0 < volume.real R)
    (hC0 : 0 < C_Nkl N 0 l K ε Φ R b) : 0 < C_Nkl N k l K ε Φ R b := by
  have hn_pos : 0 < 3 * (N : ℝ) / 2 := by
    have : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN; linarith
  rcases le_or_gt k 0 with hk0 | hk0
  · exact hC0.trans_le (C_Nkl_anti_k hΦ hN hk0 hn_pos hK hε hb hR_pos)
  · obtain ⟨L, _, hsq⟩ := C_Nkl_pow_squeeze hΦ
    have hpow0 : 0 < C_Nkl_pow N 0 l K ε Φ R b := (c_nkl_pos_iff_pow_pos (by linarith)).mp hC0
    have h1 := hsq hN hk0.le hk hK hε hb hR_pos (l := l)
    have hpow_k : 0 < C_Nkl_pow N k l K ε Φ R b := by
      by_contra hle; push Not at hle
      have h0 : C_Nkl_pow N k l K ε Φ R b = 0 := le_antisymm hle (C_Nkl_pow_nonneg ..)
      rw [h0, zero_mul] at h1; linarith
    exact (c_nkl_pos_iff_pow_pos (sub_pos.mpr hk)).mpr hpow_k

end Papers.arxiv_2608_10612




