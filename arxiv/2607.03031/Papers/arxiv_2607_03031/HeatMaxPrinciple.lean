module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengquan Xiang, Yu Xiao, Can Zhang,
   "Quantitative rapid boundary stabilization via modal decomposition and its application to the
   Allen-Cahn equation", arXiv:2607.03031, https://arxiv.org/abs/2607.03031. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03031.Defs
public import Papers.arxiv_2607_03031.LinearHeat

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
import TauCeti.MeasureTheory.Function.Lp.Order

/-!
# Parabolic Maximum Principle for Modal Transposition Heat Solutions

This module proves the parabolic maximum principle (Appendix A.1, Lemma A.2) for modal
transposition solutions `y ∈ C([t₁, t₂]; L²(0, 1))` of the boundary-inhomogeneous 1D heat equation
`y_t - y_{xx} = f`, `y(t, 0) = γ(t)`, `y(t, 1) = β(t)` under standard Lean axioms: if
`y₀ ≥ 0`, `γ, β ≥ 0`, and `f ≥ 0`, then `y(t) ≥ 0` on `[t₁, t₂]`.

## Main declarations

* `Papers.arxiv_2607_03031.nonneg_inhomogHeatTranspositionSolOn`

## Source correspondence

* Appendix A.1: `nonneg_inhomogHeatTranspositionSolOn`.

## Formalization Notes

None.
-/

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace Topology Convolution

public section

namespace Papers.arxiv_2607_03031

/-! ### Section 5: Parabolic Maximum Principle for Modal Transposition Solutions -/

private lemma exists_contDiff_compactSupport_approx {a b : ℝ} (hab : a < b)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {h : ℝ → ℝ} (hh_mem : MemLp h p (volume.restrict (Ioo a b)))
    (hh_nn : ∀ᵐ x ∂volume.restrict (Ioo a b), 0 ≤ h x)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ g : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧ tsupport g ⊆ Ioo a b ∧
      (∀ x, 0 ≤ g x) ∧ eLpNorm (h - g) p (volume.restrict (Ioo a b)) < ε := by
  have hp1 : 1 ≤ p := Fact.out; have hp0 : p ≠ 0 := by positivity
  have hpr_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  let h₀ : ℝ → ℝ := (Ioo a b).indicator (fun x ↦ max (h x) 0)
  have hh_eq_max : h =ᵐ[volume.restrict (Ioo a b)] fun x ↦ max (h x) 0 :=
    hh_nn.mono fun _ hxn ↦ (max_eq_left hxn).symm
  have hh_eq_h₀ : h =ᵐ[volume.restrict (Ioo a b)] h₀ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hh_eq_max] with x hx hxn
    simp [h₀, Set.indicator_of_mem hx, ← hxn]
  have hh₀_mem : MemLp h₀ p volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr
      (MemLp.ae_eq hh_eq_max hh_mem)
  let S : ℕ → Set ℝ := fun k ↦ Ioo (a + (b - a) / ((k : ℝ) + 3)) (b - (b - a) / ((k : ℝ) + 3))
  let hk : ℕ → ℝ → ℝ := fun k ↦ (S k).indicator h₀
  have hhk_mem : ∀ k : ℕ, MemLp (hk k) p volume := fun k ↦
    MemLp.indicator measurableSet_Ioo.nullMeasurableSet hh₀_mem
  have h_tendsto_int : Tendsto (fun k ↦ ∫ x, ‖h₀ x - hk k x‖ ^ p.toReal) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) by simp]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖h₀ x‖ ^ p.toReal)
      (fun k ↦ ((hh₀_mem.sub (hhk_mem k)).aestronglyMeasurable.norm.aemeasurable.pow_const
        p.toReal).aestronglyMeasurable) (hh₀_mem.integrable_norm_rpow hp0 hp)
      (fun k ↦ Filter.Eventually.of_forall fun x ↦ ?_) (Filter.Eventually.of_forall fun x ↦ ?_)
    · by_cases hx : x ∈ S k
      · simp [hk, Set.indicator_of_mem hx, hpr_pos.ne', Real.rpow_nonneg]
      · simp [hk, Set.indicator_of_notMem hx, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    · by_cases hx : x ∈ Ioo a b
      · have hdiv : Tendsto (fun k : ℕ ↦ (b - a) / ((k : ℝ) + 3)) atTop (𝓝 0) :=
          (tendsto_const_nhds (x := b - a)).div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        exact tendsto_nhds_of_eventually_eq
          ((((by simpa using (tendsto_const_nhds (x := a)).add hdiv :
              Tendsto (fun k : ℕ ↦ a + (b - a) / ((k : ℝ) + 3)) atTop (𝓝 a)).eventually
              (gt_mem_nhds hx.1)).and
            ((by simpa using (tendsto_const_nhds (x := b)).sub hdiv :
              Tendsto (fun k : ℕ ↦ b - (b - a) / ((k : ℝ) + 3)) atTop (𝓝 b)).eventually
              (lt_mem_nhds hx.2))).mono fun k (hkx : x ∈ S k) ↦ by
              simp [hk, Set.indicator_of_mem hkx, hpr_pos.ne'])
      · refine tendsto_nhds_of_eventually_eq (Filter.Eventually.of_forall fun k ↦ ?_)
        have hx0 : h₀ x = 0 := Set.indicator_of_notMem hx _
        have hxk : hk k x = 0 := by by_cases hm : x ∈ S k <;> simp [hk, hm, hx0]
        simp [hx0, hxk, hpr_pos.ne']
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  have h_tendsto_eLp : Tendsto (fun k ↦ eLpNorm (h₀ - hk k) p volume) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ ENNReal.ofReal ((∫ x, ‖h₀ x - hk k x‖ ^ p.toReal) ^ p.toReal⁻¹))
        atTop (𝓝 0) := by simpa [Real.zero_rpow (inv_ne_zero hpr_pos.ne')] using
        ENNReal.tendsto_ofReal (h_tendsto_int.rpow_const (Or.inr (inv_nonneg.mpr hpr_pos.le)))
    exact h1.congr fun k ↦ ((hh₀_mem.sub (hhk_mem k)).eLpNorm_eq_integral_rpow_norm hp0 hp).symm
  obtain ⟨K, hK⟩ := (h_tendsto_eLp.eventually (gt_mem_nhds hε2)).exists
  let δ : ℝ := (b - a) / ((K : ℝ) + 3)
  have hδ2 : 0 < δ / 2 := half_pos (div_pos (sub_pos.mpr hab) (by positivity))
  let φ : ℕ → ℝ → ℝ := fun n ↦ (ContDiffBump.shrinking (c := (0 : ℝ)) hδ2 n).normed volume
  let g : ℕ → ℝ → ℝ := fun n ↦ φ n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] hk K
  obtain ⟨N, hN⟩ := (((TauCeti.tendsto_eLpNorm_normed_convolution_sub hp
      (ContDiffBump.tendsto_rOut_shrinking (c := (0 : ℝ)) hδ2) (hhk_mem K)).congr fun n ↦ by
      rw [eLpNorm_sub_comm]).eventually (gt_mem_nhds hε2)).exists
  have hsupp : tsupport (g N) ⊆ Ioo a b := by
    refine (ContDiffBump.tsupport_normed_convolution_subset
      (ContDiffBump.shrinking (c := (0 : ℝ)) hδ2 N)).trans ?_
    rintro z ⟨u, hu, v, hv, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs,
      ContDiffBump.rOut_shrinking] at hu
    have hu_le : |u| ≤ δ / 2 :=
      hu.trans (div_le_self hδ2.le (by linarith [Nat.cast_nonneg (α := ℝ) N]))
    have hv_mem := (closure_minimal (fun x hx ↦ by
      by_cases hm : x ∈ S K
      · exact Ioo_subset_Icc_self hm
      · exfalso; exact hx (Set.indicator_of_notMem hm _)) isClosed_Icc) hv
    rcases abs_le.mp hu_le with ⟨hu1, hu2⟩; exact ⟨by linarith [hv_mem.1], by linarith [hv_mem.2]⟩
  refine ⟨g N, HasCompactSupport.contDiff_convolution_left _
      (ContDiffBump.hasCompactSupport_normed _) (ContDiffBump.contDiff_normed _)
      ((hhk_mem K).locallyIntegrable hp1),
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport (g N)) (hsupp.trans Ioo_subset_Icc_self),
    hsupp, fun x ↦ ?_, ?_⟩
  · dsimp only [g]; rw [convolution_def]
    refine integral_nonneg fun t ↦ mul_nonneg (ContDiffBump.nonneg_normed _ t)
      (Set.indicator_nonneg (fun y _ ↦ ?_) _)
    by_cases hy : y ∈ Ioo a b <;> simp [h₀, hy]
  · calc eLpNorm (h - g N) p (volume.restrict (Ioo a b))
        = eLpNorm (h₀ - g N) p (volume.restrict (Ioo a b)) :=
          eLpNorm_congr_ae (hh_eq_h₀.sub (Filter.Eventually.of_forall fun _ ↦ rfl))
      _ ≤ eLpNorm (h₀ - g N) p volume := eLpNorm_mono_measure _ Measure.restrict_le_self
      _ ≤ eLpNorm (h₀ - hk K) p volume + eLpNorm (hk K - g N) p volume := by
          simpa [sub_add_sub_cancel] using eLpNorm_add_le (f := h₀ - hk K) (g := hk K - g N) hp1
      _ < ε / 2 + ε / 2 := ENNReal.add_lt_add hK hN
      _ = ε := ENNReal.add_halves ε

private lemma integral_mul_dirichletSineFun_ibp2 {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (k : ℕ)
  :
    ∫ x in (0 : ℝ)..1, g x * dirichletSineFun k x =
      (Real.sqrt 2 * (((k : ℝ) + 1) * Real.pi) / dirichletEigenvalue k) *
        (g 0 - (-1 : ℝ) ^ (k + 1) * g 1) - (1 / dirichletEigenvalue k) *
        ∫ x in (0 : ℝ)..1, deriv (deriv g) x * dirichletSineFun k x := by
  set ω := ((k : ℝ) + 1) * Real.pi; set lam := dirichletEigenvalue k
  have hlam : lam ≠ 0 := (dirichletEigenvalue_pos k).ne'
  let dφ : ℝ → ℝ := fun x ↦ Real.sqrt 2 * ω * Real.cos (ω * x)
  have hdφ : ∀ x, HasDerivAt (dirichletSineFun k) (dφ x) x := fun x ↦ by
    rw [funext (dirichletSineFun_def k)]
    exact ((((hasDerivAt_id' x).const_mul ω).sin).const_mul (Real.sqrt 2)).congr_deriv (by ring)
  have hddφ : ∀ x, HasDerivAt dφ (-lam * dirichletSineFun k x) x := fun x ↦
    ((((hasDerivAt_id' x).const_mul ω).cos).const_mul (Real.sqrt 2 * ω)).congr_deriv (by
      dsimp only [ω, lam]; rw [dirichletSineFun_def, dirichletEigenvalue_def k]; ring)
  have hg1 := contDiff_infty_iff_deriv.mp hg; have hg2 := contDiff_infty_iff_deriv.mp hg1.2
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ ↦ hg1.1.differentiableAt.hasDerivAt) (fun x _ ↦ hddφ x)
    (hg1.2.continuous.intervalIntegrable 0 1)
    ((continuous_const.mul (continuous_dirichletSineFun k)).intervalIntegrable 0 1)
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ ↦ hg2.1.differentiableAt.hasDerivAt) (fun x _ ↦ hdφ x)
    (hg2.2.continuous.intervalIntegrable 0 1) ((by fun_prop : Continuous dφ).intervalIntegrable 0
      1)
  have hpull : ∫ x in (0 : ℝ)..1, g x * (-lam * dirichletSineFun k x) =
      -lam * ∫ x in (0 : ℝ)..1, g x * dirichletSineFun k x := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; ext x; ring
  have hdφ1 : dφ 1 = Real.sqrt 2 * ω * (-1 : ℝ) ^ (k + 1) := by
    have hc := Real.cos_nat_mul_pi (k + 1); push_cast at hc; simp [dφ, ω, hc]
  rw [hpull, show dφ 0 = Real.sqrt 2 * ω by simp [dφ], hdφ1] at hibp1
  rw [dirichletSineFun_zero, dirichletSineFun_one] at hibp2
  calc ∫ x in (0 : ℝ)..1, g x * dirichletSineFun k x
      = -(1 / lam) * (-lam * ∫ x in (0 : ℝ)..1, g x * dirichletSineFun k x) := by
          field_simp [hlam]
    _ = _ := by rw [hibp1, hibp2]; field_simp [hlam]; ring

private lemma omega_mul_abs_integral_dirichletSineFun_le {g : ℝ → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hsupp : tsupport g ⊆ Ioo 0 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ,
      (((k : ℝ) + 1) * Real.pi) * |∫ x in (0 : ℝ)..1, g x * dirichletSineFun k x| ≤
        C / dirichletEigenvalue k := by
  have hg2_cd := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hg).2).2
  have hg3_cont := (contDiff_infty_iff_deriv.mp hg2_cd).2.continuous
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg3_cont.continuousOn (s := Icc (0 : ℝ) 1))
  refine ⟨Real.sqrt 2 * max B 0, by positivity, fun k ↦ ?_⟩
  set ω := ((k : ℝ) + 1) * Real.pi; set lam := dirichletEigenvalue k
  have hω_pos : 0 < ω := mul_pos (by positivity) Real.pi_pos
  have hlam_pos : 0 < lam := dirichletEigenvalue_pos k
  have h0_not : (0 : ℝ) ∉ tsupport g := fun hm ↦ (hsupp hm).1.ne rfl
  have h1_not : (1 : ℝ) ∉ tsupport g := fun hm ↦ (hsupp hm).2.ne rfl
  have hibp2 := integral_mul_dirichletSineFun_ibp2 hg k
  rw [image_eq_zero_of_notMem_tsupport h0_not, image_eq_zero_of_notMem_tsupport h1_not] at hibp2
  let ψ : ℝ → ℝ := fun x ↦ Real.sqrt 2 * Real.cos (ω * x)
  have hibp3 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (v' := fun x ↦ -ω * dirichletSineFun k x)
    (fun x _ ↦ (contDiff_infty_iff_deriv.mp hg2_cd).1.differentiableAt.hasDerivAt)
    (fun x _ ↦ ((((hasDerivAt_id' x).const_mul ω).cos).const_mul (Real.sqrt 2)).congr_deriv
      (by rw [dirichletSineFun_def]; dsimp only [ω]; ring))
    (hg3_cont.intervalIntegrable 0 1)
    ((continuous_const.mul (continuous_dirichletSineFun k)).intervalIntegrable 0 1)
  rw [image_eq_zero_of_notMem_tsupport
      (fun hm ↦ h0_not (tsupport_deriv_subset (tsupport_deriv_subset hm))),
    image_eq_zero_of_notMem_tsupport
      (fun hm ↦ h1_not (tsupport_deriv_subset (tsupport_deriv_subset hm))),
    show ∫ x in (0 : ℝ)..1, deriv (deriv g) x * (-ω * dirichletSineFun k x) =
      -ω * ∫ x in (0 : ℝ)..1, deriv (deriv g) x * dirichletSineFun k x from by
      rw [← intervalIntegral.integral_const_mul]; congr 1; ext x; ring] at hibp3
  have heq : ω * (∫ x in (0 : ℝ)..1, g x * dirichletSineFun k x) =
      -(1 / lam) * ∫ x in (0 : ℝ)..1, deriv (deriv (deriv g)) x * ψ x := by
    have h1 : ω * ∫ x in (0 : ℝ)..1, deriv (deriv g) x * dirichletSineFun k x =
        ∫ x in (0 : ℝ)..1, deriv (deriv (deriv g)) x * ψ x := by linarith
    change ω * (∫ x in (0 : ℝ)..1, g x * dirichletSineFun k x) = _
    dsimp only [lam]; rw [hibp2, ← h1]; field_simp [hω_pos.ne', hlam_pos.ne']; ring
  rw [← abs_of_pos hω_pos, ← abs_mul, heq, neg_mul, abs_neg, abs_mul,
    abs_of_pos (one_div_pos.mpr hlam_pos)]
  have hint_le : |∫ x in (0 : ℝ)..1, deriv (deriv (deriv g)) x * ψ x| ≤ Real.sqrt 2 * max B 0 := by
    refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine (setIntegral_mono_on
        (f := fun x ↦ |deriv (deriv (deriv g)) x * ψ x|) (g := fun _ ↦ Real.sqrt 2 * max B 0)
        ((hg3_cont.mul (by fun_prop : Continuous ψ)).norm.integrableOn_Ioc)
        (integrableOn_const (μ := volume) (hs := by simp)) measurableSet_Ioc fun x hx ↦ ?_).trans_eq
      (by simp)
    have habs_ψ : |ψ x| = Real.sqrt 2 * |Real.cos (ω * x)| := by
      dsimp only [ψ]; simp [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    rw [abs_mul, mul_comm, habs_ψ]
    exact mul_le_mul (mul_le_of_le_one_right (Real.sqrt_nonneg 2) (Real.abs_cos_le_one _))
      ((hB x (Ioc_subset_Icc_self hx)).trans (le_max_left B 0))
      (abs_nonneg _) (Real.sqrt_nonneg 2)
  exact (mul_le_mul_of_nonneg_left hint_le (one_div_nonneg.mpr hlam_pos.le)).trans_eq (by ring)

private lemma time_ibp_exp_mul {t₁ t₂ lam : ℝ} (hlam : lam ≠ 0) {g : ℝ → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hsupp : tsupport g ⊆ Ioo t₁ t₂) (s : ℝ) :
    ∫ τ in t₁..s, Real.exp (-(s - τ) * lam) * g τ =
      (1 / lam) * g s - (1 / lam) * ∫ τ in t₁..s, Real.exp (-(s - τ) * lam) * deriv g τ := by
  have hg1 := contDiff_infty_iff_deriv.mp hg
  have hd_exp : ∀ τ : ℝ,
      HasDerivAt (fun x ↦ Real.exp (-(s - x) * lam)) (lam * Real.exp (-(s - τ) * lam)) τ := by
    intro τ
    rw [show (fun x ↦ Real.exp (-(s - x) * lam)) = fun x ↦ Real.exp (x * lam - s * lam) from
      funext fun x ↦ by congr 1; ring]
    exact ((((hasDerivAt_id' τ).mul_const lam).sub_const (s * lam)).exp).congr_deriv
      (by rw [show τ * lam - s * lam = -(s - τ) * lam by ring]; ring)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun τ _ ↦ hd_exp τ) (fun τ _ ↦ hg1.1.differentiableAt.hasDerivAt)
    ((by fun_prop : Continuous fun τ ↦ lam * Real.exp (-(s - τ) * lam)).intervalIntegrable t₁ s)
    (hg1.2.continuous.intervalIntegrable t₁ s)
  rw [show ∫ τ in t₁..s, (lam * Real.exp (-(s - τ) * lam)) * g τ =
      lam * ∫ τ in t₁..s, Real.exp (-(s - τ) * lam) * g τ from by
      rw [← intervalIntegral.integral_const_mul]; congr 1; ext τ; ring,
    image_eq_zero_of_notMem_tsupport (fun hm ↦ (hsupp hm).1.ne rfl)] at hibp
  simp only [sub_self, neg_zero, zero_mul, Real.exp_zero, one_mul, mul_zero, sub_zero] at hibp
  have hmul : lam * ∫ τ in t₁..s, Real.exp (-(s - τ) * lam) * g τ =
      g s - ∫ τ in t₁..s, Real.exp (-(s - τ) * lam) * deriv g τ := by
    linarith
  calc ∫ τ in t₁..s, Real.exp (-(s - τ) * lam) * g τ
      = (1 / lam) * (lam * ∫ τ in t₁..s, Real.exp (-(s - τ) * lam) * g τ) := by
          rw [← mul_assoc, one_div_mul_cancel hlam, one_mul]
    _ = _ := by rw [hmul]; ring

private lemma dirichlet_rpow_identities (k : ℕ) :
    (Real.sqrt 2 * (((k : ℝ) + 1) * Real.pi) / dirichletEigenvalue k ^ 2 =
      Real.sqrt 2 * dirichletEigenvalue k ^ (-(3 / 2 : ℝ))) ∧
    (Real.sqrt 2 * (((k : ℝ) + 1) * Real.pi) / dirichletEigenvalue k ^ 3 =
      Real.sqrt 2 * dirichletEigenvalue k ^ (-(5 / 2 : ℝ))) ∧
    (dirichletEigenvalue k ^ (-(5 / 2 : ℝ)) * (((k : ℝ) + 1) * Real.pi) =
      dirichletEigenvalue k ^ (-2 : ℝ)) ∧
    (dirichletEigenvalue k ^ (-(5 / 2 : ℝ)) * dirichletEigenvalue k =
      dirichletEigenvalue k ^ (-(3 / 2 : ℝ))) := by
  set ω := ((k : ℝ) + 1) * Real.pi; set lam := dirichletEigenvalue k
  have hω : 0 < ω := mul_pos (by positivity) Real.pi_pos
  have hlam : 0 < lam := dirichletEigenvalue_pos k
  have hlam_eq : lam = ω ^ 2 := dirichletEigenvalue_def k
  have hr : ∀ p : ℝ, lam ^ p = ω ^ (2 * p) := fun p ↦ by
    rw [hlam_eq, ← Real.rpow_natCast ω 2, ← Real.rpow_mul hω.le]; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hr, show (2 : ℝ) * -(3 / 2 : ℝ) = -3 by norm_num, hlam_eq, Real.rpow_neg hω.le]
    norm_cast; field_simp [hω.ne']
  · rw [hr, show (2 : ℝ) * -(5 / 2 : ℝ) = -5 by norm_num, hlam_eq, Real.rpow_neg hω.le]
    norm_cast; field_simp [hω.ne']
  · rw [hr, hr, show (2 : ℝ) * -(5 / 2 : ℝ) = -5 by norm_num,
      show (2 : ℝ) * (-2 : ℝ) = -4 by norm_num]
    conv_lhs => rhs; rw [← Real.rpow_one ω]
    rw [← Real.rpow_add hω]; norm_num
  · conv_lhs => rhs; rw [← Real.rpow_one lam]
    rw [← Real.rpow_add hlam]; norm_num

private lemma integral_tsum_mul_dirichletSineFun {a : ℕ → ℝ} {C p : ℝ}
    (hC : 0 ≤ C) (hp : 1 / 2 < p)
    (ha : ∀ j : ℕ, |a j| ≤ C * dirichletEigenvalue j ^ (-p)) (k : ℕ) :
    ∫ x in (0 : ℝ)..1, (∑' j : ℕ, a j * dirichletSineFun j x) * dirichletSineFun k x = a k := by
  have hsum := (summable_dirichletEigenvalue_rpow_iff p).mpr hp
  have hsin_le : ∀ j y, |dirichletSineFun j y| ≤ Real.sqrt 2 := fun j y ↦ by
    rw [dirichletSineFun_def, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg 2) (Real.abs_sin_le_one _)
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  let f : ℕ → ℝ → ℝ := fun j x ↦ (a j * dirichletSineFun j x) * dirichletSineFun k x
  have hf_meas : ∀ j : ℕ, AEStronglyMeasurable (f j) (volume.restrict (Ioo (0 : ℝ) 1)) := fun j ↦
    (((continuous_const.mul (continuous_dirichletSineFun j)).mul
      (continuous_dirichletSineFun k)).aestronglyMeasurable)
  rw [show (fun x : ℝ ↦ (∑' j : ℕ, a j * dirichletSineFun j x) *
      dirichletSineFun k x) = fun x : ℝ ↦ ∑' j : ℕ, f j x from
      funext fun _ ↦ tsum_mul_right.symm, integral_tsum hf_meas]
  · have hterm : ∀ j : ℕ, ∫ x in Ioo (0 : ℝ) 1, f j x = if j = k then a k else 0 := fun j ↦ by
      dsimp only [f]; rw [show (fun x ↦ (a j * dirichletSineFun j x) * dirichletSineFun k x) =
          fun x ↦ a j * (dirichletSineFun j x * dirichletSineFun k x)
            from
          funext fun x ↦ by ring, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_one,
        ← inner_dirichletSineL2_toLp k (memLp_dirichletSineFun j),
        ← dirichletSineL2_def j, inner_dirichletSineL2]
      by_cases hjk : j = k <;> simp [hjk]
    simp_rw [hterm]; exact tsum_ite_eq k (fun _ ↦ a k)
  · let M : ℝ := C * Real.sqrt 2 * Real.sqrt 2
    have hM_nn : 0 ≤ M := by positivity
    refine ne_of_lt ((tsum_le_tsum
      (g := fun j ↦ ENNReal.ofReal (M * dirichletEigenvalue j ^ (-p))) fun j ↦
      (lintegral_mono (g := fun _ ↦ ENNReal.ofReal (M * dirichletEigenvalue j ^ (-p)))
        fun x ↦ ?_).trans_eq (by simp [lintegral_const, Real.volume_Ioo])).trans_lt ?_)
    · rw [← ofReal_norm, Real.norm_eq_abs]; refine ENNReal.ofReal_le_ofReal ?_
      dsimp only [f, M]; rw [abs_mul, abs_mul]
      have h1 : 0 ≤ C * dirichletEigenvalue j ^ (-p) :=
        mul_nonneg hC (Real.rpow_nonneg (dirichletEigenvalue_pos j).le _)
      exact (mul_le_mul (mul_le_mul (ha j) (hsin_le j x) (abs_nonneg _) h1)
        (hsin_le k x) (abs_nonneg _) (mul_nonneg h1 (Real.sqrt_nonneg 2))).trans_eq (by ring)
    · rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun j ↦ mul_nonneg hM_nn (Real.rpow_nonneg (dirichletEigenvalue_pos j).le
          _))
        (hsum.mul_left M)]; exact ENNReal.ofReal_lt_top

private lemma boundaryLift_x_derivs (g₀ b₀ g₁ b₁ : ℝ) :
    let q : ℝ → ℝ := fun x ↦ (2 * x - 3 * x ^ 2 + x ^ 3) / 6
    let r : ℝ → ℝ := fun x ↦ g₁ * q x + b₁ * q (1 - x)
    let f : ℝ → ℝ := fun x ↦ g₀ * (1 - x) + b₀ * x - r x
    (deriv r = fun x ↦ g₁ * ((2 - 6 * x + 3 * x ^ 2) / 6) -
        b₁ * ((2 - 6 * (1 - x) + 3 * (1 - x) ^ 2) / 6)) ∧
      (deriv (deriv r) = fun x ↦ g₁ * (x - 1) - b₁ * x) ∧
      (deriv (deriv (deriv (deriv r))) = fun _ ↦ 0) ∧
      (deriv f = fun x ↦ -g₀ + b₀ - (g₁ * ((2 - 6 * x + 3 * x ^ 2) / 6) -
        b₁ * ((2 - 6 * (1 - x) + 3 * (1 - x) ^ 2) / 6))) ∧
      (deriv (deriv f) = fun x ↦ g₁ * (1 - x) + b₁ * x) ∧
      (deriv (deriv (deriv (deriv f))) = fun _ ↦ 0) := by
    intro q r f
    have h1m : ∀ x : ℝ, HasDerivAt (fun z : ℝ ↦ 1 - z) (-1) x := fun x ↦
      ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).congr_deriv (by ring)
    have hdr1 : deriv r = fun x ↦ g₁ * ((2 - 6 * x + 3 * x ^ 2) / 6) -
        b₁ * ((2 - 6 * (1 - x) + 3 * (1 - x) ^ 2) / 6) := funext fun x ↦
      ((((((((hasDerivAt_id' x).const_mul 2).sub (((hasDerivAt_id' x).pow 2).const_mul 3)).add
        ((hasDerivAt_id' x).pow 3)).div_const 6).const_mul g₁).add
        ((((((h1m x).const_mul 2).sub (((h1m x).pow 2).const_mul 3)).add
          ((h1m x).pow 3)).div_const 6).const_mul b₁)).congr_deriv (by ring)).deriv
    have hdr2 : deriv (deriv r) = fun x ↦ g₁ * (x - 1) - b₁ * x := funext fun x ↦ by
      rw [hdr1]
      have hd_a : HasDerivAt (fun z ↦ g₁ * ((2 - 6 * z + 3 * z ^ 2) / 6)) (g₁ * (x - 1)) x :=
        (((((hasDerivAt_const x 2).sub ((hasDerivAt_id' x).const_mul 6)).add
          (((hasDerivAt_id' x).pow 2).const_mul 3)).div_const 6).const_mul g₁).congr_deriv (by ring)
      have hd_b : HasDerivAt (fun z ↦ b₁ * ((2 - 6 * (1 - z) + 3 * (1 - z) ^ 2) / 6)) (b₁ * x) x :=
        (((((hasDerivAt_const x 2).sub ((h1m x).const_mul 6)).add
          (((h1m x).pow 2).const_mul 3)).div_const 6).const_mul b₁).congr_deriv (by ring)
      exact (hd_a.sub hd_b).deriv
    have hdr3 : deriv (deriv (deriv r)) = fun _ ↦ g₁ - b₁ := funext fun x ↦ by
      rw [hdr2]; exact (((((hasDerivAt_id' x).sub_const 1).const_mul g₁).sub
        ((hasDerivAt_id' x).const_mul b₁)).congr_deriv (by ring)).deriv
    have hdr4 : deriv (deriv (deriv (deriv r))) = fun _ ↦ 0 := funext fun _ ↦ by
      rw [hdr3, deriv_const]
    have hd_lin : ∀ c d : ℝ, deriv (fun z ↦ c * (1 - z) + d * z) = fun _ ↦ -c + d := fun c d ↦
      funext fun x ↦ ((((h1m x).const_mul c).add ((hasDerivAt_id' x).const_mul d)).congr_deriv
        (by ring)).deriv
    have hdf1 : deriv f = fun x ↦ -g₀ + b₀ - (g₁ * ((2 - 6 * x + 3 * x ^ 2) / 6) -
        b₁ * ((2 - 6 * (1 - x) + 3 * (1 - x) ^ 2) / 6)) := funext fun x ↦ by
      dsimp only [f]; rw [deriv_fun_sub (by fun_prop) (by fun_prop), congr_fun (hd_lin g₀ b₀) x,
        congr_fun hdr1 x]
    have hdf2 : deriv (deriv f) = fun x ↦ g₁ * (1 - x) + b₁ * x := funext fun x ↦ by
      rw [hdf1, deriv_const_sub, ← hdr1, congr_fun hdr2 x]; ring
    exact ⟨hdr1, hdr2, hdr4, hdf1, hdf2, funext fun _ ↦ by rw [hdf2, hd_lin g₁ b₁, deriv_const]⟩

private lemma cubicBoundaryPoly_fourier_eq (a b : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    a * ((2 * x - 3 * x ^ 2 + x ^ 3) / 6) +
      b * ((2 * (1 - x) - 3 * (1 - x) ^ 2 + (1 - x) ^ 3) / 6) =
    ∑' k : ℕ, ((Real.sqrt 2 * (((k : ℝ) + 1) * Real.pi) /
      dirichletEigenvalue k ^ 2) * (a - (-1 : ℝ) ^ (k + 1) * b)) * dirichletSineFun k x := by
  let r : ℝ → ℝ := fun y ↦ a * ((2 * y - 3 * y ^ 2 + y ^ 3) / 6) +
    b * ((2 * (1 - y) - 3 * (1 - y) ^ 2 + (1 - y) ^ 3) / 6)
  let c : ℕ → ℝ := fun k ↦ (Real.sqrt 2 * (((k : ℝ) + 1) * Real.pi) /
    dirichletEigenvalue k ^ 2) * (a - (-1 : ℝ) ^ (k + 1) * b)
  let r_ser : ℝ → ℝ := fun y ↦ ∑' k : ℕ, c k * dirichletSineFun k y
  have hsin_le : ∀ j y, |dirichletSineFun j y| ≤ Real.sqrt 2 := fun j y ↦ by
    rw [dirichletSineFun_def, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg 2) (Real.abs_sin_le_one _)
  have hc_bnd : ∀ k, |c k| ≤ Real.sqrt 2 * (|a| + |b|) *
      dirichletEigenvalue k ^ (-(3 / 2 : ℝ)) := fun k ↦ by
    have hω : 0 < ((k : ℝ) + 1) * Real.pi := mul_pos (by positivity) Real.pi_pos
    have hlam := dirichletEigenvalue_pos k
    dsimp only [c]; rw [abs_mul, abs_of_pos (by positivity)]
    exact (mul_le_mul_of_nonneg_left (by simpa [abs_mul] using abs_sub a ((-1 : ℝ) ^ (k + 1) * b))
      (by positivity)).trans_eq (by rw [(dirichlet_rpow_identities k).1]; ring)
  have hr_cont : Continuous r := by dsimp only [r]; fun_prop
  have hr_ser_cont : Continuous r_ser := continuous_tsum
    (fun k ↦ continuous_const.mul (continuous_dirichletSineFun k))
    (((summable_dirichletEigenvalue_rpow_iff (3 / 2)).mpr (by norm_num)).mul_left
      (Real.sqrt 2 * (|a| + |b|) * Real.sqrt 2)) fun k y ↦ by
      have hlam := dirichletEigenvalue_pos k; rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (hc_bnd k) (hsin_le k y) (abs_nonneg _) (by positivity)).trans_eq (by
        ring)
  have hr_inner : ∀ k, ∫ y in (0 : ℝ)..1, r y * dirichletSineFun k y = c k := fun k
    ↦ by
    obtain ⟨_, hr_d2, hr_d4, _, _, _⟩ := boundaryLift_x_derivs 0 0 a b
    have hibp_a := integral_mul_dirichletSineFun_ibp2 (by fun_prop : ContDiff ℝ (⊤ : ℕ∞) r) k
    have hibp_b := integral_mul_dirichletSineFun_ibp2
      (show ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv r)) by rw [hr_d2]; fun_prop) k
    have hr0 : r 0 = 0 := by dsimp only [r]; norm_num
    have hr1 : r 1 = 0 := by dsimp only [r]; norm_num
    have hd2_0 : deriv (deriv r) 0 = -a := by rw [hr_d2]; ring
    have hd2_1 : deriv (deriv r) 1 = -b := by rw [hr_d2]; ring
    rw [hr0, hr1] at hibp_a; rw [hd2_0, hd2_1, hr_d4] at hibp_b
    simp only [intervalIntegral.integral_zero, zero_mul] at hibp_b
    rw [hibp_a, hibp_b]; dsimp only [c]; field_simp [(dirichletEigenvalue_pos k).ne']; ring
  have hae_eq : r =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] r_ser := by
    have hr_mem := memLp_unitInterval_of_continuousOn hr_cont.continuousOn
    have hrs_mem := memLp_unitInterval_of_continuousOn hr_ser_cont.continuousOn
    have hL2_eq : hr_mem.toLp r = hrs_mem.toLp r_ser :=
      dirichletSineBasis.repr.injective (lp.ext (funext fun k ↦ by
        rw [dirichletSineBasis_repr_apply, dirichletSineBasis_repr_apply,
          real_inner_comm, real_inner_comm (x := hrs_mem.toLp r_ser),
          inner_dirichletSineL2_toLp, inner_dirichletSineL2_toLp,
          hr_inner k, integral_tsum_mul_dirichletSineFun (by positivity) (by norm_num) hc_bnd k]))
    exact (MemLp.coeFn_toLp hr_mem).symm.trans
      ((Lp.ext_iff.mp hL2_eq).trans (MemLp.coeFn_toLp hrs_mem))
  by_contra hne
  have hpos : 0 < volume ({y : ℝ | r y ≠ r_ser y} ∩ Ioo 0 1) :=
    ((isOpen_ne_fun hr_cont hr_ser_cont).inter isOpen_Ioo).measure_pos volume ⟨x, hne, hx⟩
  rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' measurableSet_Ioo] at hae_eq
  exact hpos.ne' hae_eq

private lemma abs_time_integral_exp_mul_le {t₁ t₂ lam B : ℝ} (hlt : t₁ < t₂)
    (hlam : 0 ≤ lam) (hB : 0 ≤ B) {g : ℝ → ℝ} (hg : Continuous g)
    (hsupp : tsupport g ⊆ Ioo t₁ t₂) (hg_bnd : ∀ τ, |g τ| ≤ B) (s : ℝ) :
    |∫ τ in t₁..s, Real.exp (-(s - τ) * lam) * g τ| ≤ B * (t₂ - t₁) := by
  have hint_g : Continuous fun τ ↦ Real.exp (-(s - τ) * lam) * g τ := by fun_prop
  by_cases hs1 : s ≤ t₁
  · rw [intervalIntegral.integral_of_ge hs1,
      setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ by
        rw [image_eq_zero_of_notMem_tsupport (fun hm ↦ not_lt_of_ge hτ.2 (hsupp hm).1), mul_zero],
      neg_zero, abs_zero]
    exact mul_nonneg hB (sub_nonneg.mpr hlt.le)
  · push Not at hs1
    let r := min s t₂; have hr_le : t₁ ≤ r := le_min hs1.le hlt.le
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hint_g.intervalIntegrable (μ := volume) t₁ r)
      (hint_g.intervalIntegrable (μ := volume) r s)).symm
    have htail : ∫ τ in r..s, Real.exp (-(s - τ) * lam) * g τ = 0 := by
      rcases le_total s t₂ with hst | hts
      · simp [r, min_eq_left hst]
      · rw [show r = t₂ from min_eq_right hts, intervalIntegral.integral_of_le hts]
        exact setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ by
          rw [image_eq_zero_of_notMem_tsupport (fun hm ↦ not_lt_of_ge hτ.1.le (hsupp hm).2),
            mul_zero]
    rw [hsplit, htail, add_zero]
    refine (intervalIntegral.abs_integral_le_integral_abs hr_le).trans ?_
    rw [intervalIntegral.integral_of_le hr_le]
    refine ((setIntegral_mono_on (f := fun τ ↦ |Real.exp (-(s - τ) * lam) * g τ|)
        (g := fun _ ↦ B)
        (hint_g.norm.integrableOn_Ioc)
        (integrableOn_const (hs := by simp))
        measurableSet_Ioc fun τ hτ ↦ ?_).trans_eq
      (by simp [max_eq_left (sub_nonneg.mpr hr_le), mul_comm, r])).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_right (min_le_right s t₂) t₁) hB)
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr
      (show -(s - τ) * lam ≤ 0 by
        nlinarith [hlam, sub_nonneg.mpr (hτ.2.trans (min_le_left s t₂))]))
      (abs_nonneg _)).trans ((one_mul _).trans_le (hg_bnd τ))

private lemma exists_smooth_boundary_heat_nonneg {t₁ t₂ : ℝ} (hlt : t₁ < t₂)
    {γ β : ℝ → ℝ} (hγ_cd : ContDiff ℝ (⊤ : ℕ∞) γ) (hβ_cd : ContDiff ℝ (⊤ : ℕ∞) β)
    (hγ_supp : tsupport γ ⊆ Ioo t₁ t₂) (hβ_supp : tsupport β ⊆ Ioo t₁ t₂)
    (hγ_nn : ∀ t, 0 ≤ γ t) (hβ_nn : ∀ t, 0 ≤ β t) :
    ∃ z : ℝ → UnitIntervalL2,
      IsInhomogHeatTranspositionSolOn t₁ t₂ 0 γ β 0 z ∧ ∀ t ∈ Icc t₁ t₂, 0 ≤ z t := by
  let ω : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) * Real.pi; let lam : ℕ → ℝ := dirichletEigenvalue
  let φ := dirichletSineFun; have hω : ∀ k, 0 < ω k := fun k ↦ mul_pos (by positivity) Real.pi_pos
  have hlam : ∀ k, 0 < lam k := dirichletEigenvalue_pos
  have hsin_le : ∀ j y, |φ j y| ≤ Real.sqrt 2 := fun j y ↦ by
    dsimp only [φ]; rw [dirichletSineFun_def, abs_mul, abs_of_nonneg
      (Real.sqrt_nonneg 2)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg 2) (Real.abs_sin_le_one _)
  have hcd_step : ∀ {g : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) g →
      Differentiable ℝ g ∧ ContDiff ℝ (⊤ : ℕ∞) (deriv g) := fun hg ↦ contDiff_infty_iff_deriv.mp
        hg
  have hγ1 := hcd_step hγ_cd; have hγ2 := hcd_step hγ1.2; have hγ3 := hcd_step hγ2.2
  have hβ1 := hcd_step hβ_cd; have hβ2 := hcd_step hβ1.2; have hβ3 := hcd_step hβ2.2
  let q : ℝ → ℝ := fun x ↦ (2 * x - 3 * x ^ 2 + x ^ 3) / 6
  let M : ℝ → ℝ → ℝ := fun s x ↦ γ s * (1 - x) + β s * x - (deriv γ s * q x + deriv β s * q (1 -
    x))
  let h : ℕ → ℝ → ℝ := fun k τ ↦ γ τ - (-1 : ℝ) ^ (k + 1) * β τ
  have hh_cd : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (h k) := fun k ↦ hγ_cd.sub (contDiff_const.mul hβ_cd)
  have hh_supp : ∀ k, tsupport (h k) ⊆ Ioo t₁ t₂ := fun k ↦
    (tsupport_sub _ _).trans (union_subset hγ_supp (tsupport_mul_subset_right.trans hβ_supp))
  have hh_derivs : ∀ k, deriv (h k) = (fun τ ↦ deriv γ τ - (-1 : ℝ) ^ (k + 1) * deriv β τ) ∧
      deriv (deriv (h k)) = (fun τ ↦ deriv (deriv γ) τ - (-1 : ℝ) ^ (k + 1) * deriv (deriv β) τ) ∧
      deriv (deriv (deriv (h k))) = (fun τ ↦
        deriv (deriv (deriv γ)) τ - (-1 : ℝ) ^ (k + 1) * deriv (deriv (deriv β)) τ) := fun k ↦ by
    have hstep : ∀ (f₁ f₂ : ℝ → ℝ), Differentiable ℝ f₁ → Differentiable ℝ f₂ →
        deriv (fun τ ↦ f₁ τ - (-1 : ℝ) ^ (k + 1) * f₂ τ) =
          fun τ ↦ deriv f₁ τ - (-1 : ℝ) ^ (k + 1) * deriv f₂ τ := fun f₁ f₂ hf₁ hf₂ ↦ funext fun τ
            ↦ by rw [deriv_fun_sub hf₁.differentiableAt (hf₂.differentiableAt.const_mul _),
        deriv_const_mul _ hf₂.differentiableAt]
    have hd1 := hstep γ β hγ1.1 hβ1.1
    have hd2 : deriv (deriv (h k)) =
        fun τ ↦ deriv (deriv γ) τ - (-1 : ℝ) ^ (k + 1) * deriv (deriv β) τ := by
      rw [hd1]; exact hstep (deriv γ) (deriv β) hγ2.1 hβ2.1
    have hd3 : deriv (deriv (deriv (h k))) =
        fun τ ↦ deriv (deriv (deriv γ)) τ - (-1 : ℝ) ^ (k + 1) * deriv (deriv (deriv β)) τ := by
      rw [hd2]; exact hstep (deriv (deriv γ)) (deriv (deriv β)) hγ3.1 hβ3.1
    exact ⟨hd1, hd2, hd3⟩
  let e : ℕ → ℝ → ℝ := fun k s ↦ (Real.sqrt 2 * ω k / lam k ^ 3) *
    (deriv (deriv (h k)) s - ∫ τ in t₁..s, Real.exp (-(s - τ) * lam k) * deriv (deriv (deriv (h
      k))) τ)
  have he_rel : ∀ k s, (∫ τ in t₁..s, Real.exp (-(s - τ) * lam k) * (Real.sqrt 2 * ω k * h k τ)) =
      (Real.sqrt 2 * ω k / lam k) * h k s - (Real.sqrt 2 * ω k / lam k ^ 2) * deriv (h k) s +
        e k s := fun k s ↦ by
    have hd1 := (hcd_step (hh_cd k)).2
    rw [show ∫ τ in t₁..s, Real.exp (-(s - τ) * lam k) * (Real.sqrt 2 * ω k * h k τ) =
        (Real.sqrt 2 * ω k) * ∫ τ in t₁..s, Real.exp (-(s - τ) * lam k) * h k τ from by
        rw [← intervalIntegral.integral_const_mul]; congr 1; ext τ; ring,
      time_ibp_exp_mul (hlam k).ne' (hh_cd k) (hh_supp k) s,
      time_ibp_exp_mul (hlam k).ne' hd1 (tsupport_deriv_subset.trans (hh_supp k)) s,
      time_ibp_exp_mul (hlam k).ne' (hcd_step hd1).2
        (tsupport_deriv_subset.trans (tsupport_deriv_subset.trans (hh_supp k))) s]
    dsimp only [e]; field_simp [(hlam k).ne', pow_ne_zero 2 (hlam k).ne', pow_ne_zero 3 (hlam
      k).ne']; ring
  have he_deriv : ∀ k s, HasDerivAt (e k)
      (-lam k * e k s + (Real.sqrt 2 * ω k / lam k ^ 2) * deriv (deriv (h k)) s) s := fun k s ↦ by
    have hd3 := hcd_step (hcd_step (hcd_step (hh_cd k)).2).2
    have hshift : ∀ r, Real.exp (-r * lam k) * ∫ τ in t₁..r, Real.exp (τ * lam k) *
        deriv (deriv (deriv (h k))) τ =
        ∫ τ in t₁..r, Real.exp (-(r - τ) * lam k) * deriv (deriv (deriv (h k))) τ := fun r ↦ by
      rw [← intervalIntegral.integral_const_mul]; congr 1; ext τ
      rw [← mul_assoc, ← Real.exp_add, show -r * lam k + τ * lam k = -(r - τ) * lam k by ring]
    have hcont : Continuous fun τ ↦ Real.exp (τ * lam k) * deriv (deriv (deriv (h k))) τ :=
      (by fun_prop : Continuous fun τ ↦ Real.exp (τ * lam k)).mul hd3.2.continuous
    have hint_der : HasDerivAt (fun r ↦ ∫ τ in t₁..r, Real.exp (-(r - τ) * lam k) *
        deriv (deriv (deriv (h k))) τ)
        (-lam k * (∫ τ in t₁..s, Real.exp (-(s - τ) * lam k) * deriv (deriv (deriv (h k))) τ) +
          deriv (deriv (deriv (h k))) s) s := by
      rw [← funext hshift, show (fun r ↦ Real.exp (-r * lam k) *
          ∫ τ in t₁..r, Real.exp (τ * lam k) * deriv (deriv (deriv (h k))) τ) =
        (fun r ↦ Real.exp (-lam k * r)) *
          (fun r ↦ ∫ τ in t₁..r, Real.exp (τ * lam k) * deriv (deriv (deriv (h k))) τ) from
        funext fun r ↦ by dsimp only [Pi.mul_apply]; congr 1; congr 1; ring]
      refine (((hasDerivAt_id' s).const_mul (-lam k)).exp.mul
        (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable t₁ s)
          (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt)).congr_deriv ?_
      calc Real.exp (-lam k * s) * (-lam k * 1) *
            (∫ τ in t₁..s, Real.exp (τ * lam k) * deriv (deriv (deriv (h k))) τ) +
            Real.exp (-lam k * s) * (Real.exp (s * lam k) * deriv (deriv (deriv (h k))) s)
          = -lam k * (Real.exp (-s * lam k) *
              ∫ τ in t₁..s, Real.exp (τ * lam k) * deriv (deriv (deriv (h k))) τ) +
              (Real.exp (-s * lam k) * Real.exp (s * lam k)) * deriv (deriv (deriv (h k))) s := by
                rw [show -lam k * s = -s * lam k by ring]; ring
        _ = _ := by rw [hshift s, ← Real.exp_add]; simp
    refine ((hd3.1.differentiableAt.hasDerivAt.sub hint_der).const_mul
      (Real.sqrt 2 * ω k / lam k ^ 3)).congr_deriv ?_
    dsimp only [e]; field_simp [(hlam k).ne', pow_ne_zero 2 (hlam k).ne', pow_ne_zero 3 (hlam
      k).ne']; ring
  have hex_bnd : ∀ {g : ℝ → ℝ}, Continuous g → tsupport g ⊆ Ioo t₁ t₂ → ∃ B, ∀ τ, |g τ| ≤ B := by
    intro g hg_c hg_s; obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      hg_c.continuousOn
    refine ⟨max B 0, fun τ ↦ ?_⟩; by_cases hm : τ ∈ Icc t₁ t₂
    · exact (hB τ hm).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport (fun m ↦ hm (Ioo_subset_Icc_self (hg_s m))), abs_zero]
      exact le_max_right _ _
  obtain ⟨B₂γ, hB₂γ⟩ := hex_bnd hγ2.2.continuous
    (tsupport_deriv_subset.trans (tsupport_deriv_subset.trans hγ_supp))
  obtain ⟨B₂β, hB₂β⟩ := hex_bnd hβ2.2.continuous
    (tsupport_deriv_subset.trans (tsupport_deriv_subset.trans hβ_supp))
  obtain ⟨B₃γ, hB₃γ⟩ := hex_bnd hγ3.2.continuous
    (tsupport_deriv_subset.trans (tsupport_deriv_subset.trans (tsupport_deriv_subset.trans
      hγ_supp)))
  obtain ⟨B₃β, hB₃β⟩ := hex_bnd hβ3.2.continuous
    (tsupport_deriv_subset.trans (tsupport_deriv_subset.trans (tsupport_deriv_subset.trans
      hβ_supp)))
  set B₂ := B₂γ + B₂β; set B₃ := B₃γ + B₃β; set C_e := Real.sqrt 2 * (B₂ + B₃ * (t₂ - t₁))
  have hd2_bnd : ∀ k τ, |deriv (deriv (h k)) τ| ≤ B₂ := fun k τ ↦ by
    rw [(hh_derivs k).2.1]
    have htri : |deriv (deriv γ) τ - (-1 : ℝ) ^ (k + 1) * deriv (deriv β) τ| ≤
        |deriv (deriv γ) τ| + |deriv (deriv β) τ| := by
      simpa [abs_mul] using abs_sub (deriv (deriv γ) τ) ((-1 : ℝ) ^ (k + 1) * deriv (deriv β) τ)
    exact htri.trans (add_le_add (hB₂γ τ) (hB₂β τ))
  have hd3_bnd : ∀ k τ, |deriv (deriv (deriv (h k))) τ| ≤ B₃ := fun k τ ↦ by
    rw [(hh_derivs k).2.2]
    have htri : |deriv (deriv (deriv γ)) τ - (-1 : ℝ) ^ (k + 1) * deriv (deriv (deriv β)) τ| ≤
        |deriv (deriv (deriv γ)) τ| + |deriv (deriv (deriv β)) τ| := by
      simpa [abs_mul] using
        abs_sub (deriv (deriv (deriv γ)) τ) ((-1 : ℝ) ^ (k + 1) * deriv (deriv (deriv β)) τ)
    exact htri.trans (add_le_add (hB₃γ τ) (hB₃β τ))
  have hB₂_nn : 0 ≤ B₂ := (abs_nonneg _).trans (hd2_bnd 0 0)
  have hB₃_nn : 0 ≤ B₃ := (abs_nonneg _).trans (hd3_bnd 0 0)
  have hCe : 0 ≤ C_e := by dsimp only [C_e]; positivity
  have he_bnd : ∀ k s, |e k s| ≤ C_e * lam k ^ (-(5 / 2 : ℝ)) := fun k s ↦ by
    have _ := hω k; have _ := hlam k
    have hint := abs_time_integral_exp_mul_le hlt (hlam k).le hB₃_nn
      (hcd_step (hcd_step (hcd_step (hh_cd k)).2).2).2.continuous
      (tsupport_deriv_subset.trans (tsupport_deriv_subset.trans
        (tsupport_deriv_subset.trans (hh_supp k)))) (hd3_bnd k) s
    dsimp only [e]; rw [abs_mul, abs_of_pos (by positivity : 0 < Real.sqrt 2 * ω k / lam k ^ 3)]
    exact (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hd2_bnd k s) hint))
      (by positivity)).trans_eq
      (by rw [(dirichlet_rpow_identities k).2.1]; dsimp only [C_e]; ring)
  have he_lam_bnd : ∀ k s, |-lam k * e k s| ≤ C_e * lam k ^ (-(3 / 2 : ℝ)) := fun k s ↦ by
    rw [abs_mul, abs_neg, abs_of_pos (hlam k)]; exact (mul_le_mul_of_nonneg_left (he_bnd k s)
      (hlam k).le).trans_eq (by rw [← mul_assoc, mul_comm (lam k) C_e, mul_assoc,
      mul_comm (lam k) _, (dirichlet_rpow_identities k).2.2.2])
  set C_de := Real.sqrt 2 * (C_e + B₂); have hCde : 0 ≤ C_de := by dsimp only [C_de]; positivity
  have hde_bnd : ∀ k s, |-lam k * e k s + (Real.sqrt 2 * ω k / lam k ^ 2) * deriv (deriv (h k)) s|
    ≤ C_de * lam k ^ (-(3 / 2 : ℝ)) := fun k s ↦ by
    have _ := hω k; have _ := hlam k
    have hterm2 : |(Real.sqrt 2 * ω k / lam k ^ 2) * deriv (deriv (h k)) s| ≤
        Real.sqrt 2 * B₂ * lam k ^ (-(3 / 2 : ℝ)) := by
      rw [abs_mul, abs_of_pos (by positivity)]
      exact (mul_le_mul_of_nonneg_left (hd2_bnd k s) (by positivity)).trans_eq
        (by dsimp only [lam, ω]; rw [(dirichlet_rpow_identities k).1]; ring)
    refine (abs_add_le _ _).trans ((add_le_add
      ((he_lam_bnd k s).trans
        (le_mul_of_one_le_left (by positivity) (Real.one_le_sqrt.mpr one_le_two)))
      hterm2).trans_eq (by dsimp only [C_de]; ring))
  have hsum_dir : ∀ {C p : ℝ} {a : ℕ → ℝ}, 0 ≤ C → 1 / 2 < p → (∀ k, |a k| ≤ C * lam k ^ (-p)) →
      ∀ y, Summable fun k ↦ a k * φ k y := fun {C p a} hC hp ha y ↦ Summable.of_norm_bounded
    (((summable_dirichletEigenvalue_rpow_iff p).mpr hp).mul_left (C * Real.sqrt 2))
    fun k ↦ by
      have _ := hlam k; rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (ha k) (hsin_le k y) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  let u : ℝ → ℝ → ℝ := fun s x ↦ M s x + ∑' k : ℕ, e k s * φ k x
  have hu_cont : Continuous (Function.uncurry u) := by
    have _ := hγ_cd.continuous; have _ := hβ_cd.continuous
    have _ := hγ1.2.continuous; have _ := hβ1.2.continuous
    refine (by dsimp only [Function.uncurry, M, q]; fun_prop : Continuous (Function.uncurry
      M)).add
      (continuous_tsum (fun k ↦ Continuous.mul
        (f := fun p : ℝ × ℝ ↦ e k p.1) (g := fun p : ℝ × ℝ ↦ φ k p.2)
        ((continuous_iff_continuousAt.mpr fun s ↦
          (he_deriv k s).differentiableAt.continuousAt).comp continuous_fst)
        ((continuous_dirichletSineFun k).comp continuous_snd))
        (((summable_dirichletEigenvalue_rpow_iff (5 / 2)).mpr (by norm_num)).mul_left
          (C_e * Real.sqrt 2)) fun k p ↦ ?_)
    have _ := hlam k; rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (he_bnd k p.1) (hsin_le k p.2) (abs_nonneg _) (by positivity)).trans_eq
      (by ring)
  have hu_t1 : ∀ x, u t₁ x = 0 := fun x ↦ by
    simp [u, M, e, image_eq_zero_of_notMem_tsupport (fun hm ↦ (hγ_supp hm).1.ne rfl),
      image_eq_zero_of_notMem_tsupport (fun hm ↦ (hβ_supp hm).1.ne rfl),
      image_eq_zero_of_notMem_tsupport (fun hm ↦ (hγ_supp (tsupport_deriv_subset hm)).1.ne rfl),
      image_eq_zero_of_notMem_tsupport (fun hm ↦ (hβ_supp (tsupport_deriv_subset hm)).1.ne rfl),
      fun k ↦ image_eq_zero_of_notMem_tsupport
        (fun hm ↦ (hh_supp k (tsupport_deriv_subset (tsupport_deriv_subset hm))).1.ne rfl)]
  have hu_dt : ∀ s x, HasDerivAt (fun τ ↦ u τ x)
      ((deriv γ s * (1 - x) + deriv β s * x - deriv (deriv γ) s * q x - deriv (deriv β) s * q (1 -
        x)) +
        ∑' k : ℕ, (-lam k * e k s + (Real.sqrt 2 * ω k / lam k ^ 2) * deriv (deriv (h k)) s) *
          φ k x) s := fun s x ↦ by
    have hser := hasDerivAt_tsum
      (((summable_dirichletEigenvalue_rpow_iff (3 / 2)).mpr (by norm_num)).mul_left
        (C_de * Real.sqrt 2))
      (fun k τ ↦ (he_deriv k τ).mul_const (φ k x))
      (fun k τ ↦ by
        have _ := hlam k; rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (hde_bnd k τ) (hsin_le k x) (abs_nonneg _) (by positivity)).trans_eq
          (by ring)) (hsum_dir hCe (by norm_num) (he_bnd · s) x) s
    exact (((((hγ1.1.differentiableAt.hasDerivAt.mul_const (1 - x)).add
      (hβ1.1.differentiableAt.hasDerivAt.mul_const x)).sub
      ((hγ2.1.differentiableAt.hasDerivAt.mul_const (q x)).add
        (hβ2.1.differentiableAt.hasDerivAt.mul_const (q (1 - x))))).congr_deriv (by ring)).add
          hser)
  have hu_pde : ∀ s : ℝ, ∀ x ∈ Ioo (0 : ℝ) 1,
      deriv (fun τ ↦ u τ x) s = deriv (deriv (fun y ↦ u s y)) x := fun s x hx ↦ by
    obtain ⟨_, _, _, hMd1, hMd2, _⟩ := boundaryLift_x_derivs (γ s) (β s) (deriv γ s) (deriv β s)
    have he_dphi_le : ∀ k z, ‖e k s * (Real.sqrt 2 * ω k) * Real.cos (ω k * z)‖ ≤
        C_e * Real.sqrt 2 * lam k ^ (-2 : ℝ) := fun k z ↦ by
      have _ := hω k; have _ := hlam k; rw [Real.norm_eq_abs, abs_mul, abs_mul (e k s),
        abs_mul (Real.sqrt 2), abs_of_pos (Real.sqrt_pos.mpr zero_lt_two),
        abs_of_pos (hω k)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_right (he_bnd k s) (by positivity))
        (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)).trans_eq
        (by rw [← (dirichlet_rpow_identities k).2.2.1]; ring)
    have hdx1 : ∀ y : ℝ, HasDerivAt (fun z ↦ u s z) (deriv (M s) y +
        ∑' k : ℕ, e k s * (Real.sqrt 2 * ω k * Real.cos (ω k * y))) y := by
      rw [show (fun z ↦ u s z) =
        fun z ↦ M s z + ∑' k : ℕ, e k s * (Real.sqrt 2 * Real.sin (ω k * z))
        from funext fun z ↦ by dsimp only [u, φ, ω]; simp_rw [dirichletSineFun_def]]
      exact fun y ↦
        ((by dsimp only [M, q]; fun_prop : Differentiable ℝ (M s)).differentiableAt.hasDerivAt).add
          (hasDerivAt_tsum
            (g' := fun k z ↦ e k s * (Real.sqrt 2 * ω k * Real.cos (ω k * z)))
            (((summable_dirichletEigenvalue_rpow_iff 2).mpr (by norm_num)).mul_left
              (C_e * Real.sqrt 2))
            (fun k z ↦ (((((hasDerivAt_id' z).const_mul (ω k)).sin).const_mul
              (Real.sqrt 2)).const_mul (e k s)).congr_deriv (by ring))
            (fun k z ↦ by
              have := he_dphi_le k z
              rwa [mul_assoc (e k s)] at this)
            (by
              have h0 := hsum_dir hCe (by norm_num) (he_bnd · s) 0
              dsimp only [φ, ω] at h0; simp_rw [dirichletSineFun_def] at h0; exact h0) y)
    have hdx2 : HasDerivAt (deriv (fun z ↦ u s z)) ((deriv γ s * (1 - x) + deriv β s * x) +
        ∑' k : ℕ, (-lam k * e k s) * φ k x) x := by
      rw [show deriv (fun z ↦ u s z) = fun y ↦ deriv (M s) y +
          ∑' k : ℕ, (e k s * (Real.sqrt 2 * ω k)) * Real.cos (ω k * y)
          from funext fun y ↦ by rw [(hdx1 y).deriv]; simp_rw [mul_assoc]]
      refine ((by rw [hMd1]; fun_prop : Differentiable ℝ (deriv (M
        s))).differentiableAt.hasDerivAt.congr_deriv
        (congr_fun hMd2 x)).add (hasDerivAt_tsum
        (g' := fun k y ↦ -lam k * e k s * φ k y)
        (u := fun k ↦ C_e * Real.sqrt 2 * lam k ^ (-(3 / 2 : ℝ)))
        (((summable_dirichletEigenvalue_rpow_iff (3 / 2)).mpr (by norm_num)).mul_left
          (C_e * Real.sqrt 2))
        (fun k y ↦ ((((hasDerivAt_id' y).const_mul (ω k)).cos).const_mul
          (e k s * (Real.sqrt 2 * ω k))).congr_deriv
          (by dsimp only [ω, lam, φ]; rw [dirichletSineFun_def, dirichletEigenvalue_def]; ring))
        (fun k y ↦ by
          have _ := hlam k; rw [Real.norm_eq_abs, abs_mul]
          exact (mul_le_mul (he_lam_bnd k s) (hsin_le k y) (abs_nonneg _) (by
            positivity)).trans_eq
            (by ring))
        (Summable.of_norm_bounded (((summable_dirichletEigenvalue_rpow_iff 2).mpr
          (by norm_num)).mul_left (C_e * Real.sqrt 2)) fun k ↦ he_dphi_le k 0) x)
    have hs1 := hsum_dir hCe (by norm_num) (he_lam_bnd · s) x
    have hs2 := hsum_dir (C := Real.sqrt 2 * B₂) (p := 3 / 2)
      (a := fun k ↦ (Real.sqrt 2 * ω k / lam k ^ 2) * deriv (deriv (h k)) s)
      (by positivity) (by norm_num) (fun k ↦ by
      have _ := hω k; have _ := hlam k; rw [abs_mul, abs_of_pos (by positivity)]
      exact (mul_le_mul_of_nonneg_left (hd2_bnd k s) (by positivity)).trans_eq
        (by rw [(dirichlet_rpow_identities k).1]; ring)) x
    rw [(hu_dt s x).deriv, hdx2.deriv, show
      (∑' k : ℕ, (-lam k * e k s + (Real.sqrt 2 * ω k / lam k ^ 2) * deriv (deriv (h k)) s) * φ k
        x) = (∑' k : ℕ, (-lam k * e k s) * φ k x) +
      (∑' k : ℕ, ((Real.sqrt 2 * ω k / lam k ^ 2) * deriv (deriv (h k)) s) * φ k x) from by
        rw [← hs1.tsum_add hs2]; congr 1; ext k; ring,
      ← show deriv (deriv γ) s * q x + deriv (deriv β) s * q (1 - x) =
        ∑' k : ℕ, ((Real.sqrt 2 * ω k / lam k ^ 2) * deriv (deriv (h k)) s) * φ k x from by
        dsimp only [q, ω, lam, φ]
        rw [cubicBoundaryPoly_fourier_eq (deriv (deriv γ) s) (deriv (deriv β) s) hx]
        congr 1; ext k; rw [(hh_derivs k).2.1]]; ring
  have hu_nonneg : ∀ t ∈ Icc t₁ t₂, ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ u t x := by
    intro t ht x hx; refine le_of_forall_pos_le_add fun ε₀ hε₀ ↦ ?_
    set ε := ε₀ / (t₂ - t₁ + 1); have hε : 0 < ε := div_pos hε₀ (by linarith)
    let w : ℝ × ℝ → ℝ := fun p ↦ u p.1 p.2 + ε * (p.1 - t₁)
    obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
      (⟨(t₁, 0), left_mem_Icc.mpr hlt.le, left_mem_Icc.mpr zero_le_one⟩ :
        (Icc t₁ t₂ ×ˢ Icc (0 : ℝ) 1).Nonempty)
      (show ContinuousOn w _ from
        (hu_cont.add (continuous_const.mul (continuous_fst.sub continuous_const))).continuousOn)
    have hw_p₀_nn : 0 ≤ w p₀ := by
      rcases eq_or_lt_of_le hp₀_mem.1.1 with hs1 | hs1
      · dsimp only [w]; rw [← hs1, hu_t1]; simp
      · rcases eq_or_lt_of_le hp₀_mem.2.1 with hx0 | hx0
        · dsimp only [w]; rw [← hx0]
          have : 0 ≤ u p₀.1 0 := by
            simp only [u, M, q, φ, dirichletSineFun_zero]; norm_num; exact hγ_nn p₀.1
          linarith [mul_pos hε (sub_pos.mpr hs1)]
        · rcases eq_or_lt_of_le hp₀_mem.2.2 with hx1 | hx1
          · dsimp only [w]; rw [hx1]
            have : 0 ≤ u p₀.1 1 := by
              simp only [u, M, q, φ, dirichletSineFun_one]; norm_num; exact hβ_nn p₀.1
            linarith [mul_pos hε (sub_pos.mpr hs1)]
          · exfalso
            have h1 := TauCeti.deriv_deriv_nonneg_of_isLocalMin
              ((hu_cont.comp (continuous_const.prodMk continuous_id)).continuousAt.add
                continuousAt_const)
              (Filter.eventually_of_mem (Ioo_mem_nhds hx0 hx1) fun y hy ↦
                hp₀_min ⟨hp₀_mem.1, Ioo_subset_Icc_self hy⟩)
            rw [show deriv ((Function.uncurry u ∘ fun x ↦ (p₀.1, id x)) +
              fun _ ↦ ε * (p₀.1 - t₁)) = deriv (fun y ↦ u p₀.1 y) from
              funext fun y ↦ deriv_add_const (ε * (p₀.1 - t₁))] at h1
            have hdt := (show IsLocalMinOn (fun τ ↦ w (τ, p₀.2)) (Iic p₀.1) p₀.1 by
              rw [IsLocalMinOn, nhdsWithin]; exact Filter.eventually_inf_principal.mpr
                (Filter.eventually_of_mem (Ioi_mem_nhds hs1) fun τ hτ1 hτ2 ↦
                  hp₀_min ⟨⟨hτ1.le, hτ2.trans hp₀_mem.1.2⟩,
                    hp₀_mem.2⟩)).hasDerivWithinAt_Iic_nonpos
              ((hu_dt p₀.1 p₀.2).differentiableAt.hasDerivAt.add
                ((((hasDerivAt_id' p₀.1).sub_const t₁).const_mul ε).congr_deriv
                  (mul_one ε))).hasDerivWithinAt
            have := hu_pde p₀.1 p₀.2 ⟨hx0, hx1⟩; linarith
    have hle_t : u p₀.1 p₀.2 + ε * (p₀.1 - t₁) ≤ u t x + ε * (t - t₁) :=
      hp₀_min (show (t, x) ∈ Icc t₁ t₂ ×ˢ Icc (0 : ℝ) 1 from ⟨ht, hx⟩)
    dsimp only [w] at hw_p₀_nn
    have hε_le : ε * (t - t₁) ≤ ε₀ := (mul_le_mul_of_nonneg_left
      (show t - t₁ ≤ t₂ - t₁ + 1 by linarith [ht.2]) hε.le).trans_eq
      (div_mul_cancel₀ ε₀ (by linarith : t₂ - t₁ + 1 ≠ 0))
    linarith [mul_nonneg hε.le (sub_nonneg.mpr hp₀_mem.1.1)]
  have hu_mem : ∀ r : ℝ, MemLp (u r) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := fun r ↦
    memLp_unitInterval_of_continuousOn (hu_cont.comp (continuous_const.prodMk
      continuous_id)).continuousOn
  let z : ℝ → UnitIntervalL2 := fun r ↦ (hu_mem r).toLp (u r)
  refine ⟨z, (isInhomogHeatTranspositionSolOn_def _ _ _ _ _ _ _).mpr ⟨?_, fun r _ k ↦ ?_⟩,
    fun r hr ↦ (Lp.coeFn_nonneg (z r)).mp (by
      filter_upwards [MemLp.coeFn_toLp (hu_mem r), ae_restrict_mem measurableSet_Ioo]
        with x hx_eq hx_ioo
      rw [hx_eq]; exact hu_nonneg r hr x (Ioo_subset_Icc_self hx_ioo))⟩
  · rw [Metric.continuousOn_iff]; intro r₀ hr₀ ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
      (((isCompact_Icc (a := t₁) (b := t₂)).prod (isCompact_Icc (a := (0 : ℝ)) (b :=
        1))).uniformContinuousOn_of_continuous
        hu_cont.continuousOn) (ε / 2) (half_pos hε)
    refine ⟨δ, hδ_pos, fun r hr hdist ↦ ?_⟩; rw [dist_eq_norm, Lp.norm_def]
    have h1 := eLpNorm_le_of_ae_bound (p := 2)
      (Lp.aestronglyMeasurable (z r - z r₀)) (by
        filter_upwards [Lp.coeFn_sub (z r) (z r₀), MemLp.coeFn_toLp (hu_mem r),
          MemLp.coeFn_toLp (hu_mem r₀), ae_restrict_mem measurableSet_Ioo]
          with x hx_sub hx1 hx2 hx_ioo
        rw [hx_sub, Pi.sub_apply, hx1, hx2, Real.norm_eq_abs, ← Real.dist_eq]
        exact (hδ (r, x) ⟨hr, Ioo_subset_Icc_self hx_ioo⟩ (r₀, x) ⟨hr₀, Ioo_subset_Icc_self
          hx_ioo⟩
          (by rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hdist)).le)
    rw [show volume.restrict (Ioo (0 : ℝ) 1) Set.univ = 1 by simp [Real.volume_Ioo],
      ENNReal.one_rpow, one_mul] at h1
    exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans_eq
      (ENNReal.toReal_ofReal (half_pos hε).le)).trans_lt (half_lt_self hε)
  · simp only [inner_zero_left, mul_zero, zero_add]; dsimp only [z]
    rw [inner_dirichletSineL2_toLp]
    obtain ⟨_, _, _, _, hMd2, hMd4⟩ := boundaryLift_x_derivs (γ r) (β r) (deriv γ r) (deriv β r)
    have hM_cd : ContDiff ℝ (⊤ : ℕ∞) (M r) := by dsimp only [M, q]; fun_prop
    have hM_ibp := integral_mul_dirichletSineFun_ibp2 hM_cd k
    have hMd2_ibp := integral_mul_dirichletSineFun_ibp2
      (show ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv (M r))) by rw [hMd2]; fun_prop) k
    rw [show M r 0 = γ r by dsimp only [M, q]; norm_num,
      show M r 1 = β r by dsimp only [M, q]; norm_num] at hM_ibp
    rw [show deriv (deriv (M r)) 0 = deriv γ r by rw [hMd2]; ring,
      show deriv (deriv (M r)) 1 = deriv β r by rw [hMd2]; ring, hMd4] at hMd2_ibp
    simp only [intervalIntegral.integral_zero, zero_mul] at hMd2_ibp
    have hint_M : IntervalIntegrable (fun x ↦ M r x * φ k x) volume 0 1 :=
      (hM_cd.continuous.mul (continuous_dirichletSineFun k)).intervalIntegrable 0 1
    have hint_rem : IntervalIntegrable (fun x ↦ (∑' j : ℕ, e j r * φ j x) * φ k x) volume 0 1 :=
      ((Continuous.intervalIntegrable
        (((hu_cont.comp (Continuous.prodMk (continuous_const (y := r)) continuous_id)).sub
          hM_cd.continuous).mul (continuous_dirichletSineFun k))
        (μ := volume) 0 1).congr fun x _ ↦ by
          simp only [Function.comp_apply, Function.uncurry_apply_pair, Pi.mul_apply,
            Pi.sub_apply, id_eq]; dsimp only [u]; ring)
    have he_kr := he_rel k r
    rw [congr_fun (hh_derivs k).1 r] at he_kr
    dsimp only [ω, lam, h] at he_kr
    simp_rw [Pi.zero_apply, inner_zero_left, zero_add]
    rw [show (fun x ↦ u r x * φ k x) = fun x ↦ M r x * φ k x + (∑' j : ℕ, e j r * φ j x) * φ k x
      from
        funext fun x ↦ by dsimp only [u]; ring,
      intervalIntegral.integral_add hint_M hint_rem, hM_ibp, hMd2_ibp,
      integral_tsum_mul_dirichletSineFun (by positivity) (by norm_num) (fun j ↦ he_bnd j r) k,
      he_kr]; ring

/-- Parabolic maximum principle (Appendix A.1, Lemma A.2): if `y_0 \ge 0`, `\gamma, \beta \ge 0`,
and `f \ge 0`, then any modal transposition solution `y \in C([t_1, t_2]; L^2(0, 1))` of
`y_t - y_{xx} = f`, `y(t, 0) = \gamma(t)`, `y(t, 1) = \beta(t)` satisfies `y(t) \ge 0` on
`[t_1, t_2]`. -/
theorem nonneg_inhomogHeatTranspositionSolOn {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂)
    {y₀ : UnitIntervalL2} {γ β : ℝ → ℝ} {f y : ℝ → UnitIntervalL2}
    (hγ_int : IntegrableOn γ (Ioo t₁ t₂)) (hβ_int : IntegrableOn β (Ioo t₁ t₂))
    (hf_int : IntegrableOn f (Ioo t₁ t₂)) (hy₀ : 0 ≤ y₀)
    (hγ : ∀ᵐ t ∂volume.restrict (Ioo t₁ t₂), 0 ≤ γ t)
    (hβ : ∀ᵐ t ∂volume.restrict (Ioo t₁ t₂), 0 ≤ β t)
    (hf : ∀ᵐ t ∂volume.restrict (Ioo t₁ t₂), 0 ≤ f t)
    (hsol : IsInhomogHeatTranspositionSolOn t₁ t₂ y₀ γ β f y) :
    ∀ t ∈ Icc t₁ t₂, 0 ≤ y t := by
  have hsol_modal := ((isInhomogHeatTranspositionSolOn_def _ _ _ _ _ _ _).mp hsol).2
  rcases eq_or_lt_of_le hle with rfl | hlt
  · intro t ht; obtain rfl : t = t₁ := le_antisymm ht.2 ht.1
    suffices y t = y₀ by rwa [this]
    refine dirichletSineBasis.repr.injective (lp.ext (funext fun k ↦ ?_))
    have hm := hsol_modal t ht k
    simp only [sub_self, neg_zero, zero_mul, Real.exp_zero, one_mul,
      intervalIntegral.integral_same, add_zero] at hm
    simp [dirichletSineBasis_repr_apply, real_inner_comm, hm]
  · intro t ht; let phiL2 := dirichletSineL2
    set ω : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) * Real.pi
    have h_inner_nn : ∀ φ : UnitIntervalL2, 0 ≤ φ → 0 ≤ ⟪y t, φ⟫_ℝ := by
      intro φ hφ; refine le_of_forall_pos_le_add fun η hη ↦ ?_
      have hy_norm_pos : 0 < ‖y t‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg (y t)) zero_lt_one
      obtain ⟨ψ, hψ_cd, _, hψ_supp, hψ_nn, hψ_err⟩ :=
        exists_contDiff_compactSupport_approx zero_lt_one (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
          (Lp.memLp φ) ((Lp.coeFn_nonneg φ).mpr hφ)
          (ENNReal.ofReal_pos.mpr (div_pos (half_pos hη) hy_norm_pos))
      have hψ_mem := memLp_unitInterval_of_continuousOn hψ_cd.continuous.continuousOn
      let ψL2 : UnitIntervalL2 := hψ_mem.toLp ψ
      have hψL2_nn : 0 ≤ ψL2 := (Lp.coeFn_nonneg ψL2).mp
        ((MemLp.coeFn_toLp hψ_mem).mono fun x hx ↦ hx ▸ hψ_nn x)
      have hφ_close : |⟪y t, φ⟫_ℝ - ⟪y t, ψL2⟫_ℝ| < η / 2 := by
        have h1 : ‖φ - ψL2‖ = (eLpNorm ((φ : ℝ → ℝ) - ψ) 2
            (volume.restrict (Ioo (0 : ℝ) 1))).toReal := by
          rw [Lp.norm_def]; congr 1; refine eLpNorm_congr_ae ?_
          filter_upwards [Lp.coeFn_sub φ ψL2, MemLp.coeFn_toLp hψ_mem]
            with x hx1 hx2; rw [hx1, Pi.sub_apply]; dsimp only [ψL2]; rw [hx2, Pi.sub_apply]
        rw [← inner_sub_right]
        exact ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
            (norm_nonneg _))).trans_lt
          ((mul_lt_mul_of_pos_left (by
              rw [h1, ← ENNReal.lt_ofReal_iff_toReal_lt
                (((Lp.memLp φ).sub hψ_mem).eLpNorm_lt_top.ne)]
              exact hψ_err) hy_norm_pos).trans_eq (mul_div_cancel₀ _ hy_norm_pos.ne'))
      obtain ⟨C_ψ, _, hCψ⟩ := omega_mul_abs_integral_dirichletSineFun_le hψ_cd hψ_supp
      have hsum_ψ : Summable fun k ↦ Real.sqrt 2 * ω k * |⟪phiL2 k, ψL2⟫_ℝ| :=
        Summable.of_norm_bounded
          (((summable_dirichletEigenvalue_rpow_iff 1).mpr (by norm_num)).mul_left
            (Real.sqrt 2 * C_ψ)) fun k ↦ by
          have hω : 0 < ω k := mul_pos (by positivity) Real.pi_pos
          have hlam := dirichletEigenvalue_pos k
          rw [Real.norm_of_nonneg (by positivity), real_inner_comm]
          dsimp only [phiL2]; rw [inner_dirichletSineL2_toLp]
          exact ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left (hCψ k) (by
            positivity))).trans_eq
            (by rw [Real.rpow_neg hlam.le, Real.rpow_one]; ring)
      let S_ψ := ∑' k : ℕ, Real.sqrt 2 * ω k * |⟪phiL2 k, ψL2⟫_ℝ|
      have hSψ_nn : 0 ≤ S_ψ := tsum_nonneg fun k ↦ by positivity
      let δ := (η / 4) / (S_ψ + 1)
      have hδ_pos : 0 < δ := div_pos (by linarith) (by linarith)
      obtain ⟨γ_s, hγs_cd, _, hγs_supp, hγs_nn, hγs_err⟩ := exists_contDiff_compactSupport_approx
        hlt (by norm_num : (1 : ℝ≥0∞) ≠ ∞) (memLp_one_iff_integrable.mpr hγ_int) hγ
        (ENNReal.ofReal_pos.mpr hδ_pos)
      obtain ⟨β_s, hβs_cd, _, hβs_supp, hβs_nn, hβs_err⟩ := exists_contDiff_compactSupport_approx
        hlt (by norm_num : (1 : ℝ≥0∞) ≠ ∞) (memLp_one_iff_integrable.mpr hβ_int) hβ
        (ENNReal.ofReal_pos.mpr hδ_pos)
      obtain ⟨z_s, hzs_sol, hzs_nn⟩ :=
        exists_smooth_boundary_heat_nonneg hlt hγs_cd hβs_cd hγs_supp hβs_supp hγs_nn hβs_nn
      have hzs_modal := ((isInhomogHeatTranspositionSolOn_def _ _ _ _ _ _ _).mp hzs_sol).2
      let y_s : ℝ → UnitIntervalL2 := fun r ↦ mildHeatCurve t₁ y₀ f r + z_s r
      have hys_inner_nn : 0 ≤ ⟪y_s t, ψL2⟫_ℝ := by
        have hm_nn : 0 ≤ mildHeatCurve t₁ y₀ f t := by
          rw [mildHeatCurve_def, intervalIntegral.integral_of_le ht.1,
            integral_Ioc_eq_integral_Ioo]
          refine add_nonneg (TauCeti.PDE.dirichletSemigroupL2_nonneg unitIntervalOpen _ hy₀)
            (integral_nonneg_of_ae ?_)
          filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) hf]
            with τ hτ
          exact TauCeti.PDE.dirichletSemigroupL2_nonneg unitIntervalOpen _ hτ
        rw [L2.inner_def]; refine integral_nonneg_of_ae ?_
        filter_upwards [(Lp.coeFn_nonneg (y_s t)).mpr (add_nonneg hm_nn (hzs_nn t
          ht)), (Lp.coeFn_nonneg ψL2).mpr hψL2_nn] with x hx1 hx2
        simpa [RCLike.inner_apply] using mul_nonneg hx2 hx1
      have hl1 : ∀ {g g_s : ℝ → ℝ}, IntegrableOn g (Ioo t₁ t₂) → Continuous g_s →
          eLpNorm (g - g_s) 1 (volume.restrict (Ioo t₁ t₂)) < ENNReal.ofReal δ →
          IntegrableOn (g - g_s) (Ioo t₁ t₂) ∧ ∫ τ in Ioo t₁ t₂, |g τ - g_s τ| < δ := by
        intro g g_s hg_i hgs_c herr
        have hsub := hg_i.sub (hgs_c.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        refine ⟨hsub, (ENNReal.ofReal_lt_ofReal_iff hδ_pos).mp ?_⟩
        rw [eLpNorm_one_eq_lintegral_eNorm hsub.1,
          ← ofReal_integral_norm_eq_lintegral_eNorm hsub] at herr; simpa using herr
      obtain ⟨hγ_sub_int, hγ_l1⟩ := hl1 hγ_int hγs_cd.continuous hγs_err
      obtain ⟨hβ_sub_int, hβ_l1⟩ := hl1 hβ_int hβs_cd.continuous hβs_err
      let E := (∫ τ in Ioo t₁ t₂, |γ τ - γ_s τ|) + ∫ τ in Ioo t₁ t₂, |β τ - β_s τ|
      have hmode_diff : ∀ k : ℕ, |⟪y t - y_s t, phiL2 k⟫_ℝ| ≤ Real.sqrt 2 * ω k * E := fun k ↦ by
        set lam := dirichletEigenvalue k; have hlam_pos := dirichletEigenvalue_pos k
        have hω : 0 < ω k := mul_pos (by positivity) Real.pi_pos
        have hy_k := hsol_modal t ht k; have hm_k := inner_mildHeatCurve_dirichletSineL2 y₀ hf_int
          ht k
        have hz_k := hzs_modal t ht k; simp only [Pi.zero_apply, inner_zero_left, mul_zero,
          zero_add] at hz_k
        have hint_f : IntervalIntegrable (fun τ ↦ Real.exp (-(t - τ) * lam) * ⟪f τ, phiL2 k⟫_ℝ)
            volume t₁ t := by
          rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1]
          have hf_sub := hf_int.mono_set (Ioo_subset_Ioo_right ht.2); refine hf_sub.norm.mono'
            (((by fun_prop : Continuous fun τ ↦ Real.exp (-(t - τ) *
              lam)).aestronglyMeasurable).mul
              (((innerSL ℝ (phiL2 k)).continuous.comp_aestronglyMeasurable
                hf_sub.aestronglyMeasurable).congr (Filter.Eventually.of_forall fun τ ↦ by
                  dsimp only; rw [innerSL_apply_apply, real_inner_comm]))) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact (mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr
            (show -(t - τ) * lam ≤ 0 by nlinarith [hlam_pos.le, sub_nonneg.mpr hτ.2.le]))
            (abs_nonneg _)).trans
            ((one_mul _).trans_le ((abs_real_inner_le_norm _ _).trans_eq
              (by dsimp only [phiL2]; rw [orthonormal_dirichletSineL2.1 k, mul_one])))
        have hint_b1 : IntervalIntegrable (fun τ ↦ Real.exp (-(t - τ) * lam) *
            (Real.sqrt 2 * ω k * (γ τ - (-1 : ℝ) ^ (k + 1) * β τ))) volume t₁ t :=
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr
            (IntegrableOn.mono_set
              ((hγ_int.sub (hβ_int.const_mul ((-1 : ℝ) ^ (k + 1)))).const_mul (Real.sqrt 2 * ω k))
              (Ioo_subset_Ioo_right ht.2))).continuousOn_mul
            (by fun_prop : Continuous fun τ ↦ Real.exp (-(t - τ) * lam)).continuousOn
        have hint_b2 : IntervalIntegrable (fun τ ↦ Real.exp (-(t - τ) * lam) *
            (Real.sqrt 2 * ω k * (γ_s τ - (-1 : ℝ) ^ (k + 1) * β_s τ))) volume t₁ t :=
          ((by fun_prop : Continuous fun τ ↦ Real.exp (-(t - τ) * lam) *
            (Real.sqrt 2 * ω k * (γ_s τ - (-1 : ℝ) ^ (k + 1) * β_s τ)))).intervalIntegrable t₁ t
        simp_rw [mul_add] at hy_k; rw [intervalIntegral.integral_add hint_f hint_b1] at hy_k
        have hdiff_eq : ⟪y t - y_s t, phiL2 k⟫_ℝ = ∫ τ in t₁..t, Real.exp (-(t - τ) * lam) *
            (Real.sqrt 2 * ω k * ((γ τ - γ_s τ) - (-1 : ℝ) ^ (k + 1) * (β τ - β_s τ))) := by
          dsimp only [y_s, phiL2] at *; rw [inner_sub_left, inner_add_left, hy_k, hm_k, hz_k]
          dsimp only [lam, ω] at hint_b1 hint_b2 ⊢
          have hlin : (Real.exp (-(t - t₁) * dirichletEigenvalue k) * ⟪y₀, dirichletSineL2 k⟫_ℝ +
                ((∫ x in t₁..t, Real.exp (-(t - x) * dirichletEigenvalue k) *
                  ⟪f x, dirichletSineL2 k⟫_ℝ) +
                  ∫ x in t₁..t, Real.exp (-(t - x) * dirichletEigenvalue k) *
                    (Real.sqrt 2 * (((k : ℝ) + 1) * Real.pi) *
                      (γ x - (-1 : ℝ) ^ (k + 1) * β x)))) -
              ((Real.exp (-(t - t₁) * dirichletEigenvalue k) * ⟪y₀, dirichletSineL2 k⟫_ℝ +
                ∫ τ in t₁..t, Real.exp (-(t - τ) * dirichletEigenvalue k) *
                  ⟪f τ, dirichletSineL2 k⟫_ℝ) +
                ∫ τ in t₁..t, Real.exp (-(t - τ) * dirichletEigenvalue k) *
                  (Real.sqrt 2 * (((k : ℝ) + 1) * Real.pi) *
                    (γ_s τ - (-1 : ℝ) ^ (k + 1) * β_s τ))) =
              (∫ τ in t₁..t, Real.exp (-(t - τ) * dirichletEigenvalue k) *
                (Real.sqrt 2 * (((k : ℝ) + 1) * Real.pi) * (γ τ - (-1 : ℝ) ^ (k + 1) * β τ))) -
                ∫ τ in t₁..t, Real.exp (-(t - τ) * dirichletEigenvalue k) *
                  (Real.sqrt 2 * (((k : ℝ) + 1) * Real.pi) *
                    (γ_s τ - (-1 : ℝ) ^ (k + 1) * β_s τ)) := by ring
          rw [hlin, ← intervalIntegral.integral_sub hint_b1 hint_b2]
          exact intervalIntegral.integral_congr fun _ _ ↦ by ring
        rw [hdiff_eq]; refine (intervalIntegral.abs_integral_le_integral_abs ht.1).trans ?_
        rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
        have hint_dom : IntegrableOn (fun τ ↦ Real.sqrt 2 * ω k * (|γ τ - γ_s τ| + |β τ - β_s τ|))
            (Ioo t₁ t₂) := (hγ_sub_int.norm.add hβ_sub_int.norm).const_mul _
        refine ((integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
            (hint_dom.mono_set (Ioo_subset_Ioo_right ht.2)) ?_).trans
          (setIntegral_mono_set hint_dom
            (Filter.Eventually.of_forall fun _ ↦ by positivity)
            (Eventually.of_forall (Ioo_subset_Ioo_right ht.2)))).trans_eq ?_
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
          rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_mul,
            abs_of_pos (by positivity : 0 < Real.sqrt 2 * ω k)]
          have htri : |(γ τ - γ_s τ) - (-1 : ℝ) ^ (k + 1) * (β τ - β_s τ)| ≤
              |γ τ - γ_s τ| + |β τ - β_s τ| := by
            simpa [abs_mul] using abs_sub (γ τ - γ_s τ) ((-1 : ℝ) ^ (k + 1) * (β τ - β_s τ))
          exact (mul_le_mul (Real.exp_le_one_iff.mpr
            (show -(t - τ) * lam ≤ 0 by nlinarith [hlam_pos.le, sub_nonneg.mpr hτ.2.le]))
            (mul_le_mul_of_nonneg_left htri (by positivity))
            (mul_nonneg (by positivity) (abs_nonneg _)) zero_le_one).trans_eq (one_mul _)
        · dsimp only [E]; rw [integral_const_mul, integral_add
            (by simpa [Real.norm_eq_abs] using hγ_sub_int.norm)
            (by simpa [Real.norm_eq_abs] using hβ_sub_int.norm)]
      have hinner_diff_lt : |⟪y t, ψL2⟫_ℝ - ⟪y_s t, ψL2⟫_ℝ| < η / 2 := by
        rw [← inner_sub_left, ← dirichletSineBasis.tsum_inner_mul_inner (y t - y_s t) ψL2]
        have hterm_bnd : ∀ k : ℕ, ‖⟪y t - y_s t, dirichletSineBasis k⟫_ℝ *
              ⟪dirichletSineBasis k, ψL2⟫_ℝ‖ ≤
            (Real.sqrt 2 * ω k * |⟪phiL2 k, ψL2⟫_ℝ|) * E := fun k ↦ by
          rw [dirichletSineBasis_apply, Real.norm_eq_abs, abs_mul]
          exact (mul_le_mul_of_nonneg_right (hmode_diff k) (abs_nonneg _)).trans_eq (by ring)
        have hsum_term := ((hsum_ψ.mul_right E).of_norm_bounded hterm_bnd).norm
        have hne : S_ψ + 1 ≠ 0 := by linarith
        have hE_nn : 0 ≤ E := add_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)
          (integral_nonneg fun _ ↦ abs_nonneg _)
        have hS_le : (∑' k : ℕ, Real.sqrt 2 * ω k * |⟪phiL2 k, ψL2⟫_ℝ|) ≤ S_ψ + 1 :=
          le_add_of_le_of_nonneg le_rfl zero_le_one
        exact (((norm_tsum_le_tsum_norm hsum_term).trans
          (hsum_term.tsum_le_tsum hterm_bnd (hsum_ψ.mul_right E))).trans
          (by rw [tsum_mul_right]; exact mul_le_mul_of_nonneg_right hS_le hE_nn)).trans_lt
          ((mul_lt_mul_of_pos_left (add_lt_add hγ_l1 hβ_l1) (by linarith : 0 < S_ψ + 1)).trans_eq
            (by dsimp only [δ]; field_simp [hne]; ring))
      rcases abs_lt.mp hφ_close with ⟨h1, _⟩; rcases abs_lt.mp hinner_diff_lt with ⟨h2, _⟩;
        linarith
    let v : UnitIntervalL2 := Lp.negPart (y t); have hv_nn : 0 ≤ v := (Lp.coeFn_nonneg v).mp
      ((Lp.coeFn_negPart_eq_max (y t)).mono fun _ hx ↦ hx ▸ le_max_right _ _)
    have hinner : 0 ≤ ∫ x, (y t) x * v x ∂volume.restrict (Ioo (0 : ℝ) 1) := by
      have h1 := h_inner_nn v hv_nn; rw [L2.inner_def] at h1
      simpa [RCLike.inner_apply, mul_comm] using h1
    have hsq_zero : ∫ x, (v x) ^ 2 ∂volume.restrict (Ioo (0 : ℝ) 1) = 0 := by
      have hneg : ∫ x, (v x) ^ 2 ∂volume.restrict (Ioo (0 : ℝ) 1) =
          ∫ x, -((y t) x * v x) ∂volume.restrict (Ioo (0 : ℝ) 1) := integral_congr_ae (by
          filter_upwards [Lp.coeFn_negPart_eq_max (y t)] with x hx
          have hxv : v x = max (-(y t) x) 0 := hx
          rw [hxv]; rcases le_total 0 ((y t) x) with hux | hux
          · rw [max_eq_right (neg_nonpos.mpr hux)]; ring
          · rw [max_eq_left (neg_nonneg.mpr hux)]; ring)
      rw [integral_neg] at hneg
      exact le_antisymm (by linarith) (integral_nonneg fun _ ↦ sq_nonneg _)
    have hv_ae := (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Lp.memLp v).integrable_sq).mp hsq_zero
    refine (Lp.coeFn_nonneg (y t)).mp ?_
    filter_upwards [hv_ae, Lp.coeFn_negPart_eq_max (y t)] with x hx1 hx2
    rw [sq_eq_zero_iff.mp hx1] at hx2
    have hle_max : -(y t : ℝ → ℝ) x ≤ max (-(y t : ℝ → ℝ) x) 0 := le_max_left _ _
    change (0 : ℝ) ≤ (y t : ℝ → ℝ) x; linarith

end Papers.arxiv_2607_03031
