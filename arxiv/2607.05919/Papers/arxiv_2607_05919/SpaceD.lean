/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiantian Zhou, Yutian Lei, "Distribution
   solutions of a static dispersion Schrödinger equation", arXiv:2607.05919,
   https://arxiv.org/abs/2607.05919. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_05919/README.md.
-/

public import Papers.arxiv_2607_05919.SpaceDDensity
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian

/-!
# Analytic Properties of the Energy Space $\mathcal{D}$

This module establishes continuity and $C_0$-decay of the canonical representative
`SpaceD.contFun`, identification `contFun =ᵐ sobolevFun`, the Sobolev-type embedding
`\eqref{zhao}` into $L^p(\mathbb{R}^3)$ for $p \in [6, \infty]$, distributional solution and
supersolution predicates `IsDistSol` and `IsDistSuperSol` (`\eqref{weak}`), and the
integration-by-parts characterization `\eqref{wu}`.

## Source correspondence

- §1 (`20236.tex:173-195`): `continuous_contFun`, `tendsto_contFun_cocompact`,
  `contFun_ae_eq_sobolevFun`, `memLp_contFun_of_six_le`,
  `exists_eLpNorm_contFun_le_of_six_le` (`\eqref{zhao}`).
- §1 (`20236.tex:255-269`) and §2 (`20236.tex:537-541`): `IsDistSol`, `IsDistSuperSol`,
  `isDistSol_iff_grad_laplacian` (`\eqref{wu}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2607_05919

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti TopologicalSpace
  Topology
open scoped ContDiff Distributions ENNReal Gradient NNReal RealInnerProductSpace

local instance instFactOneLeSixSpaceD : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩

/-! ### Continuity, $C_0$-Decay, and $L^p$ Embedding (`\eqref{zhao}`) of `SpaceD.contFun` -/

namespace SpaceD

theorem exists_seq_ofTestFunction_tendstoUniformly (u : SpaceD) :
    ∃ φ : ℕ → 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ),
      TendstoUniformly (fun n x ↦ (φ n : EuclideanSpace ℝ (Fin 3) → ℝ) x) u.contFun atTop ∧
        Tendsto (fun n ↦ normD 1 (ofTestFunction (φ n) - u)) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ eLpNorm ((φ n : EuclideanSpace ℝ (Fin 3) → ℝ) - u.sobolevFun) 6 volume)
          atTop (𝓝 0) := by
  obtain ⟨φ, h1, h2⟩ := exists_seq_ofTestFunction_tendsto_normD one_pos u
  refine ⟨φ, ?_, h1, h2⟩
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hmul : Tendsto (fun n ↦ contFunBoundConst * normD 1 (ofTestFunction (φ n) - u))
      atTop (𝓝 (contFunBoundConst * 0)) := tendsto_const_nhds.mul h1
  rw [mul_zero] at hmul
  filter_upwards [hmul.eventually (gt_mem_nhds hε)] with n hn x
  rw [Real.dist_eq, abs_sub_comm]
  calc |((φ n : EuclideanSpace ℝ (Fin 3) → ℝ) x) - u.contFun x|
      = |(ofTestFunction (φ n) - u).contFun x| := by
        rw [contFun_sub, contFun_ofTestFunction]
    _ ≤ contFunBoundConst * normD 1 (ofTestFunction (φ n) - u) :=
        abs_contFun_le_normD (ofTestFunction (φ n) - u) x
    _ < ε := hn

theorem continuous_contFun (u : SpaceD) : Continuous u.contFun := by
  obtain ⟨φ, hu, _, _⟩ := u.exists_seq_ofTestFunction_tendstoUniformly
  exact hu.continuous (Eventually.of_forall fun n ↦ (φ n).contDiff.continuous).frequently

theorem tendsto_contFun_cocompact (u : SpaceD) :
    Tendsto u.contFun (cocompact (EuclideanSpace ℝ (Fin 3))) (𝓝 0) := by
  obtain ⟨φ, hu, _, _⟩ := u.exists_seq_ofTestFunction_tendstoUniformly
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [Metric.tendstoUniformly_iff] at hu
  obtain ⟨n, hn⟩ := (hu (ε / 2) (half_pos hε)).exists
  have hsupp : IsCompact (tsupport (φ n : EuclideanSpace ℝ (Fin 3) → ℝ)) :=
    (φ n).hasCompactSupport.isCompact
  filter_upwards [mem_cocompact.mpr ⟨tsupport (φ n : EuclideanSpace ℝ (Fin 3) → ℝ), hsupp,
    fun _ hx ↦ hx⟩] with x hx
  have h0 : (φ n : EuclideanSpace ℝ (Fin 3) → ℝ) x = 0 :=
    image_eq_zero_of_notMem_tsupport hx
  have hd := hn x
  rw [Real.dist_eq, h0] at hd
  rw [Real.dist_eq]
  exact hd.trans (half_lt_self hε)

theorem contFun_ae_eq_sobolevFun (u : SpaceD) : u.contFun =ᵐ[volume] u.sobolevFun := by
  obtain ⟨φ, hu, _, hL6⟩ := u.exists_seq_ofTestFunction_tendstoUniformly
  have hzero_k : ∀ k : ℕ, volume {x : EuclideanSpace ℝ (Fin 3) |
      ((k : ℝ) + 1)⁻¹ ≤ |u.contFun x - u.sobolevFun x|} = 0 := by
    intro k
    set η : ℝ := ((k : ℝ) + 1)⁻¹
    have hη_pos : 0 < η := by positivity
    rw [Metric.tendstoUniformly_iff] at hu
    have hev_n : ∀ᶠ n in atTop,
        (∀ x, |(φ n : EuclideanSpace ℝ (Fin 3) → ℝ) x - u.contFun x| < η / 2) ∧
        eLpNorm ((φ n : EuclideanSpace ℝ (Fin 3) → ℝ) - u.sobolevFun) 6 volume <
          ENNReal.ofReal (η / 2) := by
      refine ((hu (η / 2) (half_pos hη_pos)).mono fun n hn x ↦ ?_).and
        (hL6.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hη_pos))))
      simpa [Real.dist_eq, abs_sub_comm] using hn x
    have hle_ep : ∀ ε : ℝ≥0∞, 0 < ε →
        volume {x | η ≤ |u.contFun x - u.sobolevFun x|} ≤ ε := by
      intro ε hε
      have hev_e : ∀ᶠ n in atTop,
          eLpNorm ((φ n : EuclideanSpace ℝ (Fin 3) → ℝ) - u.sobolevFun) 6 volume ^ 6 <
            ENNReal.ofReal (η / 2) ^ 6 * ε := by
        have hp6 : Tendsto (fun n ↦
            eLpNorm ((φ n : EuclideanSpace ℝ (Fin 3) → ℝ) - u.sobolevFun) 6 volume ^ 6)
            atTop (𝓝 0) := by
          simpa [zero_pow (by norm_num : (6 : ℕ) ≠ 0)] using
            (ENNReal.Tendsto.pow hL6 : Tendsto (fun n ↦
              eLpNorm ((φ n : EuclideanSpace ℝ (Fin 3) → ℝ) - u.sobolevFun) 6 volume ^ 6)
              atTop (𝓝 (0 ^ 6)))
        have hpos : 0 < ENNReal.ofReal (η / 2) ^ 6 * ε :=
          ENNReal.mul_pos (pow_ne_zero 6
            (ENNReal.ofReal_pos.mpr (half_pos hη_pos)).ne') hε.ne'
        exact hp6.eventually (gt_mem_nhds hpos)
      obtain ⟨n, ⟨hn_unif, _⟩, hn_p⟩ := (hev_n.and hev_e).exists
      have hsub : {x : EuclideanSpace ℝ (Fin 3) | η ≤ |u.contFun x - u.sobolevFun x|} ⊆
          {x : EuclideanSpace ℝ (Fin 3) |
            η / 2 ≤ |(φ n : EuclideanSpace ℝ (Fin 3) → ℝ) x - u.sobolevFun x|} := by
        intro x hx
        simp only [mem_ofPred_eq] at hx ⊢
        have htri : |u.contFun x - u.sobolevFun x| ≤
            |(φ n : EuclideanSpace ℝ (Fin 3) → ℝ) x - u.contFun x| +
              |(φ n : EuclideanSpace ℝ (Fin 3) → ℝ) x - u.sobolevFun x| := by
          rw [abs_sub_comm ((φ n : _ → ℝ) x) (u.contFun x)]
          exact abs_sub_le (u.contFun x) ((φ n : _ → ℝ) x) (u.sobolevFun x)
        linarith [hn_unif x]
      have hcheb : ENNReal.ofReal (η / 2) ^ 6 *
          volume {x : EuclideanSpace ℝ (Fin 3) |
            η / 2 ≤ |(φ n : EuclideanSpace ℝ (Fin 3) → ℝ) x - u.sobolevFun x|} ≤
          eLpNorm ((φ n : EuclideanSpace ℝ (Fin 3) → ℝ) - u.sobolevFun) 6 volume ^ 6 := by
        have hdiff_mem : AEStronglyMeasurable
            ((φ n : EuclideanSpace ℝ (Fin 3) → ℝ) - u.sobolevFun) volume :=
          (φ n).contDiff.continuous.aestronglyMeasurable.sub
            u.memLp_six_sobolevFun.aestronglyMeasurable
        rw [← ENNReal.rpow_natCast (eLpNorm _ 6 volume) 6,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hdiff_mem,
          ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_mul,
          show (6 : ℝ)⁻¹ * ↑(6 : ℕ) = 1 by norm_num, ENNReal.rpow_one]
        have hcheb' := mul_meas_ge_le_lintegral₀
          ((hdiff_mem.eNorm.pow_const (6 : ℝ))) (ENNReal.ofReal (η / 2) ^ (6 : ℝ))
        have hsub_m : ENNReal.ofReal (η / 2) ^ (6 : ℝ) *
            volume {x | η / 2 ≤ |(φ n : EuclideanSpace ℝ (Fin 3) → ℝ) x - u.sobolevFun x|} ≤
            ENNReal.ofReal (η / 2) ^ (6 : ℝ) *
              volume {x | ENNReal.ofReal (η / 2) ^ (6 : ℝ) ≤
                ‖(φ n : _ → ℝ) x - u.sobolevFun x‖ₑ ^ (6 : ℝ)} := by
          refine mul_le_mul_of_nonneg_left (measure_mono fun y hy ↦ ?_) (by positivity)
          simp only [mem_ofPred_eq] at hy ⊢
          have hr_le : ENNReal.ofReal (η / 2) ≤ ‖(φ n : _ → ℝ) y - u.sobolevFun y‖ₑ := by
            rw [Real.eNorm_eq_ofReal_abs]
            exact ENNReal.ofReal_le_ofReal hy
          exact ENNReal.rpow_le_rpow hr_le (by norm_num)
        simpa [ENNReal.rpow_natCast] using hsub_m.trans hcheb'
      have hmul_lt : ENNReal.ofReal (η / 2) ^ 6 *
          volume {x : EuclideanSpace ℝ (Fin 3) | η ≤ |u.contFun x - u.sobolevFun x|} <
          ENNReal.ofReal (η / 2) ^ 6 * ε := by
        have hmono : ENNReal.ofReal (η / 2) ^ 6 *
            volume {x | η ≤ |u.contFun x - u.sobolevFun x|} ≤
            ENNReal.ofReal (η / 2) ^ 6 *
              volume {x | η / 2 ≤ |(φ n : EuclideanSpace ℝ (Fin 3) → ℝ) x - u.sobolevFun x|} := by
          gcongr
        exact (hmono.trans hcheb).trans_lt hn_p
      have hc_ne_zero : ENNReal.ofReal (η / 2) ^ 6 ≠ 0 :=
        pow_ne_zero 6 (ENNReal.ofReal_pos.mpr (half_pos hη_pos)).ne'
      have hc_ne_top : ENNReal.ofReal (η / 2) ^ 6 ≠ (∞ : ℝ≥0∞) :=
        ENNReal.pow_ne_top ENNReal.ofReal_ne_top
      exact (ENNReal.mul_lt_mul_iff_right hc_ne_zero hc_ne_top).mp hmul_lt |>.le
    by_contra hne
    have hpos : 0 < volume {x | η ≤ |u.contFun x - u.sobolevFun x|} := pos_iff_ne_zero.mpr hne
    rcases eq_or_ne (volume {x | η ≤ |u.contFun x - u.sobolevFun x|}) ∞ with hinf | hfin
    · have h1 := hle_ep 1 one_pos
      rw [hinf] at h1
      exact absurd h1 (by simp)
    · have hhalf : 0 < volume {x | η ≤ |u.contFun x - u.sobolevFun x|} / 2 :=
        ENNReal.div_pos hne (by norm_num)
      have h1 := hle_ep _ hhalf
      have h2 : volume {x | η ≤ |u.contFun x - u.sobolevFun x|} / 2 <
          volume {x | η ≤ |u.contFun x - u.sobolevFun x|} :=
        ENNReal.half_lt_self hne hfin
      exact absurd (h1.trans_lt h2) (lt_irrefl _)
  have hunion : volume (⋃ k : ℕ, {x : EuclideanSpace ℝ (Fin 3) |
      ((k : ℝ) + 1)⁻¹ ≤ |u.contFun x - u.sobolevFun x|}) = 0 :=
    measure_iUnion_null hzero_k
  rw [EventuallyEq, ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) hunion
  have hne : |u.contFun x - u.sobolevFun x| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hx)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (lt_of_le_of_ne (abs_nonneg _) hne.symm)
  exact mem_iUnion.mpr ⟨k, by simpa [one_div] using hk.le⟩

theorem contFun_eq_of_continuous_ae {u : SpaceD} {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : Continuous f) (hae : f =ᵐ[volume] u.sobolevFun) : f = u.contFun := by
  exact (hf.ae_eq_iff_eq volume u.continuous_contFun).mp
    (hae.trans u.contFun_ae_eq_sobolevFun.symm)

theorem memLp_six_contFun (u : SpaceD) : MemLp u.contFun 6 volume :=
  u.memLp_six_sobolevFun.ae_eq u.contFun_ae_eq_sobolevFun.symm

theorem memLp_top_contFun (u : SpaceD) : MemLp u.contFun ∞ volume :=
  memLp_top_of_bound u.continuous_contFun.aestronglyMeasurable
    (contFunBoundConst * normD 1 u) (ae_of_all _ fun x ↦ by
      simpa [Real.norm_eq_abs] using abs_contFun_le_normD u x)

theorem eLpNorm_six_contFun_le (u : SpaceD) :
    eLpNorm u.contFun 6 volume ≤ ENNReal.ofReal (‖sobolev6L‖ * ‖u.d12‖) := by
  have hcongr : eLpNorm u.contFun 6 volume =
      eLpNorm (sobolev6L u.d12 : EuclideanSpace ℝ (Fin 3) → ℝ) 6 volume :=
    eLpNorm_congr_ae (u.contFun_ae_eq_sobolevFun.trans (by rw [sobolevFun_def]))
  have hvol : eLpNorm (sobolev6L u.d12 : EuclideanSpace ℝ (Fin 3) → ℝ) 6 volume =
      eLpNorm (sobolev6L u.d12 : EuclideanSpace ℝ (Fin 3) → ℝ) 6
        ((volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict
          ((⊤ : Opens (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3)))) := by
    have hmeas : ((volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3)))) = volume := by
      rw [Opens.coe_top, Measure.restrict_univ]
    exact congrArg (fun μ ↦ eLpNorm (sobolev6L u.d12 : EuclideanSpace ℝ (Fin 3) → ℝ) 6 μ)
      hmeas.symm
  have hnorm_eq : ENNReal.ofReal ‖sobolev6L u.d12‖ =
      eLpNorm (sobolev6L u.d12 : EuclideanSpace ℝ (Fin 3) → ℝ) 6
        ((volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict
          ((⊤ : Opens (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3)))) := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp (sobolev6L u.d12)).eLpNorm_lt_top.ne]
  rw [hcongr, hvol, ← hnorm_eq]
  exact ENNReal.ofReal_le_ofReal (sobolev6L.le_opNorm u.d12)

private lemma eLpNorm_le_max_six_top {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf6 : MemLp f 6 volume)
    (hft : MemLp f (∞ : ℝ≥0∞) volume) {p : ℝ≥0∞} (hp6 : 6 ≤ p) :
    eLpNorm f p volume ≤ max (eLpNorm f 6 volume) (eLpNorm f (∞ : ℝ≥0∞) volume) := by
  rcases eq_or_ne p (∞ : ℝ≥0∞) with rfl | hp_top
  · exact le_max_right _ _
  have hp_pos : (0 : ℝ≥0∞) < p := lt_of_lt_of_le (by norm_num) hp6
  set r : ℝ := p.toReal
  have hr6 : 6 ≤ r := by
    simpa [r] using ENNReal.toReal_mono hp_top hp6
  have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) hr6
  have hae : ∀ᵐ x ∂volume, ‖f x‖ₑ ≤ eLpNorm f (∞ : ℝ≥0∞) volume := by
    rw [eLpNorm_exponent_top hft.aestronglyMeasurable]
    exact ae_le_eLpNormEssSup
  have hint_le : ∫⁻ x, ‖f x‖ₑ ^ r ∂volume ≤
      eLpNorm f (∞ : ℝ≥0∞) volume ^ (r - 6) * eLpNorm f 6 volume ^ (6 : ℝ) := by
    have hpow_ae : ∀ᵐ x ∂volume,
        ‖f x‖ₑ ^ r ≤ eLpNorm f (∞ : ℝ≥0∞) volume ^ (r - 6) * ‖f x‖ₑ ^ (6 : ℝ) := by
      filter_upwards [hae] with x hx
      have hsplit : ‖f x‖ₑ ^ r = ‖f x‖ₑ ^ (r - 6) * ‖f x‖ₑ ^ (6 : ℝ) := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hr6) (by norm_num)]
        simp
      rw [hsplit]
      have hpow_le := ENNReal.rpow_le_rpow hx (sub_nonneg.mpr hr6)
      gcongr
    calc ∫⁻ x, ‖f x‖ₑ ^ r ∂volume
        ≤ ∫⁻ x, eLpNorm f (∞ : ℝ≥0∞) volume ^ (r - 6) * ‖f x‖ₑ ^ (6 : ℝ) ∂volume :=
          lintegral_mono_ae hpow_ae
      _ = eLpNorm f (∞ : ℝ≥0∞) volume ^ (r - 6) * ∫⁻ x, ‖f x‖ₑ ^ (6 : ℝ) ∂volume :=
          lintegral_const_mul' _ _
            (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hr6) hft.eLpNorm_lt_top.ne)
      _ = eLpNorm f (∞ : ℝ≥0∞) volume ^ (r - 6) * eLpNorm f 6 volume ^ (6 : ℝ) := by
          congr 1
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
            hf6.aestronglyMeasurable, ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_mul,
            inv_mul_cancel₀ (by norm_num : (6 : ℝ) ≠ 0), ENNReal.rpow_one]
  set M := max (eLpNorm f 6 volume) (eLpNorm f (∞ : ℝ≥0∞) volume)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_pos.ne' hp_top hf6.aestronglyMeasurable, one_div]
  calc (∫⁻ x, ‖f x‖ₑ ^ r ∂volume) ^ r⁻¹
      ≤ (eLpNorm f (∞ : ℝ≥0∞) volume ^ (r - 6) * eLpNorm f 6 volume ^ (6 : ℝ)) ^ r⁻¹ :=
        ENNReal.rpow_le_rpow hint_le (inv_nonneg.mpr hr_pos.le)
    _ ≤ (M ^ (r - 6) * M ^ (6 : ℝ)) ^ r⁻¹ := by
        refine ENNReal.rpow_le_rpow (mul_le_mul'
          (ENNReal.rpow_le_rpow (le_max_right _ _) (sub_nonneg.mpr hr6))
          (ENNReal.rpow_le_rpow (le_max_left _ _) (by norm_num))) (inv_nonneg.mpr hr_pos.le)
    _ = M := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hr6) (by norm_num),
          show r - 6 + 6 = r by ring, ← ENNReal.rpow_mul, mul_inv_cancel₀ hr_pos.ne',
          ENNReal.rpow_one]

/-- Every $u \in \mathcal{D}$ lies in $L^p(\mathbb{R}^3)$ for every $p \in [6, \infty]$
(`\eqref{zhao}`). -/
theorem memLp_contFun_of_six_le (u : SpaceD) {p : ℝ≥0∞} (hp : 6 ≤ p) :
    MemLp u.contFun p volume := by
  refine memLp_iff.mpr
    ((eLpNorm_le_max_six_top u.memLp_six_contFun u.memLp_top_contFun hp).trans_lt ?_)
  exact max_lt u.memLp_six_contFun.eLpNorm_lt_top u.memLp_top_contFun.eLpNorm_lt_top

/-- Sobolev-type embedding inequality `\eqref{zhao}` on $\mathcal{D}$ for all exponents
$p \in [6, \infty]$ (`20236.tex:188-192`). -/
theorem exists_eLpNorm_contFun_le_of_six_le {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (u : SpaceD) {p : ℝ≥0∞}, 6 ≤ p →
      eLpNorm u.contFun p volume ≤ C * ENNReal.ofReal (‖u.d12‖ + a * ‖u.laplacian‖) := by
  set C₀ : ℝ := max ‖sobolev6L‖ (contFunBoundConst * max 1 a⁻¹) + 1
  have hC₀_pos : 0 < C₀ := by
    have h1 : 0 ≤ ‖sobolev6L‖ := norm_nonneg _
    have h2 : 0 ≤ contFunBoundConst * max 1 a⁻¹ :=
      mul_nonneg contFunBoundConst_nonneg (by positivity)
    linarith [le_max_left ‖sobolev6L‖ (contFunBoundConst * max 1 a⁻¹)]
  set Cnn : ℝ≥0 := ⟨C₀, hC₀_pos.le⟩
  refine ⟨Cnn, hC₀_pos, fun u {p} hp ↦ ?_⟩
  have hnorm_le : normD a u ≤ ‖u.d12‖ + a * ‖u.laplacian‖ := by
    rw [normD_def]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have h1 := norm_nonneg u.d12
    have h2 := mul_nonneg ha.le (norm_nonneg u.laplacian)
    rw [← mul_pow]
    nlinarith
  have h6 : eLpNorm u.contFun 6 volume ≤
      ENNReal.ofReal (C₀ * (‖u.d12‖ + a * ‖u.laplacian‖)) := by
    refine u.eLpNorm_six_contFun_le.trans (ENNReal.ofReal_le_ofReal ?_)
    have hC_ge : ‖sobolev6L‖ ≤ C₀ := by
      dsimp only [C₀]; linarith [le_max_left ‖sobolev6L‖ (contFunBoundConst * max 1 a⁻¹)]
    calc ‖sobolev6L‖ * ‖u.d12‖
        ≤ C₀ * ‖u.d12‖ := mul_le_mul_of_nonneg_right hC_ge (norm_nonneg _)
      _ ≤ C₀ * (‖u.d12‖ + a * ‖u.laplacian‖) :=
          mul_le_mul_of_nonneg_left (by linarith [mul_nonneg ha.le (norm_nonneg u.laplacian)])
            hC₀_pos.le
  have htop : eLpNorm u.contFun ∞ volume ≤
      ENNReal.ofReal (C₀ * (‖u.d12‖ + a * ‖u.laplacian‖)) := by
    rw [eLpNorm_exponent_top u.continuous_contFun.aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_bound (ae_of_all _ fun x ↦ ?_)
    have hC_ge : contFunBoundConst * max 1 a⁻¹ ≤ C₀ := by
      dsimp only [C₀]; linarith [le_max_right ‖sobolev6L‖ (contFunBoundConst * max 1 a⁻¹)]
    calc ‖u.contFun x‖ = |u.contFun x| := Real.norm_eq_abs _
      _ ≤ contFunBoundConst * max 1 a⁻¹ * normD a u := abs_contFun_le_normD_of_pos ha u x
      _ ≤ C₀ * (‖u.d12‖ + a * ‖u.laplacian‖) :=
          mul_le_mul hC_ge hnorm_le (normD_nonneg a u) hC₀_pos.le
  have hmax : max (eLpNorm u.contFun 6 volume) (eLpNorm u.contFun ∞ volume) ≤
      (Cnn : ℝ≥0∞) * ENNReal.ofReal (‖u.d12‖ + a * ‖u.laplacian‖) := by
    have hmul_eq : (Cnn : ℝ≥0∞) * ENNReal.ofReal (‖u.d12‖ + a * ‖u.laplacian‖) =
        ENNReal.ofReal (C₀ * (‖u.d12‖ + a * ‖u.laplacian‖)) := by
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg Cnn)]
      rfl
    rw [hmul_eq]
    exact max_le h6 htop
  exact (eLpNorm_le_max_six_top u.memLp_six_contFun u.memLp_top_contFun hp).trans hmax

end SpaceD

/-! ### Distribution Solutions and Supersolutions of `\eqref{A2}` (`\eqref{weak}`, `\eqref{wu}`) -/

/-- A function $u \in \mathcal{D}$ satisfies the static dispersion Schrödinger equation
`\eqref{A2}` in distribution sense (`\eqref{weak}`) if
$-\int u \Delta \varphi + a^2 \int u \Delta^2 \varphi = \int u^q \varphi$ for every
$\varphi \in C_0^\infty(\mathbb{R}^3)$. -/
def IsDistSol (a q : ℝ) (u : SpaceD) : Prop :=
  ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ),
    (-∫ x, u.contFun x * Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x) +
      a ^ 2 * ∫ x, u.contFun x * Δ (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ)) x =
        ∫ x, (u.contFun x) ^ q * (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x

theorem isDistSol_iff (a q : ℝ) (u : SpaceD) :
    IsDistSol a q u ↔
      ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ),
        (-∫ x, u.contFun x * Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x) +
          a ^ 2 * ∫ x, u.contFun x * Δ (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ)) x =
            ∫ x, (u.contFun x) ^ q * (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x :=
  Iff.rfl

/-- A function $u \in \mathcal{D}$ is a distribution supersolution of `\eqref{A2}` if
$-\int u \Delta \varphi + a^2 \int u \Delta^2 \varphi \ge \int u^q \varphi$ for every
nonnegative test function $\varphi \in C_0^\infty(\mathbb{R}^3)$. -/
def IsDistSuperSol (a q : ℝ) (u : SpaceD) : Prop :=
  ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ), (∀ x, 0 ≤ φ x) →
    ∫ x, (u.contFun x) ^ q * (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x ≤
      (-∫ x, u.contFun x * Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x) +
        a ^ 2 * ∫ x, u.contFun x * Δ (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ)) x

theorem isDistSuperSol_iff (a q : ℝ) (u : SpaceD) :
    IsDistSuperSol a q u ↔
      ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ), (∀ x, 0 ≤ φ x) →
        ∫ x, (u.contFun x) ^ q * (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x ≤
          (-∫ x, u.contFun x * Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x) +
            a ^ 2 * ∫ x, u.contFun x * Δ (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ)) x :=
  Iff.rfl

theorem IsDistSol.toSuperSol {a q : ℝ} {u : SpaceD} (h : IsDistSol a q u) :
    IsDistSuperSol a q u :=
  fun φ _ ↦ (h φ).ge

private lemma integral_contFun_laplacian_eq (a : ℝ) (u : SpaceD)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ)) :
    (-∫ x, u.contFun x * Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x) +
      a ^ 2 * ∫ x, u.contFun x * Δ (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ)) x =
      (∫ x, ⟪u.gradFun x, ∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x⟫_ℝ) +
        a ^ 2 * ∫ x, u.laplacianFun x * Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x := by
  have hae := u.contFun_ae_eq_sobolevFun
  have h1 : (-∫ x, u.contFun x * Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x) =
      ∫ x, ⟪u.gradFun x, ∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x⟫_ℝ := by
    have hmul : (∫ x, u.contFun x * Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x) =
        ∫ x, Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x * u.sobolevFun x := by
      refine integral_congr_ae (hae.mono fun x hx ↦ ?_)
      dsimp only
      rw [hx, mul_comm]
    rw [hmul, u.integral_laplacian_mul_sobolevFun_eq_neg_grad φ, neg_neg]
    refine integral_congr_ae (ae_of_all _ fun x ↦ real_inner_comm _ _)
  have h2 : (∫ x, u.contFun x * Δ (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ)) x) =
      ∫ x, u.laplacianFun x * Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x := by
    let ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ) :=
      ⟨Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ),
        φ.contDiff.laplacian (m := (⊤ : ℕ∞)) (by simp),
        φ.hasCompactSupport.laplacian, fun _ _ ↦ trivial⟩
    have hmul : (∫ x, u.contFun x * Δ (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ)) x) =
        ∫ x, Δ (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) x * u.sobolevFun x := by
      refine integral_congr_ae (hae.mono fun x hx ↦ ?_)
      change u.contFun x * Δ (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ)) x =
        Δ (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ)) x * u.sobolevFun x
      rw [hx, mul_comm]
    rw [hmul, u.integral_laplacian_mul_sobolevFun_eq_laplacian ψ]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    change Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x * u.laplacianFun x = _
    rw [mul_comm]
  rw [h1, h2]

/-- Integration-by-parts weak characterization `\eqref{wu}` of `IsDistSol` (`20236.tex:537-541`).
-/
theorem isDistSol_iff_grad_laplacian (a q : ℝ) (u : SpaceD) :
    IsDistSol a q u ↔
      ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ),
        (∫ x, ⟪u.gradFun x, ∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x⟫_ℝ) +
          a ^ 2 * ∫ x, u.laplacianFun x * Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x =
            ∫ x, (u.contFun x) ^ q * (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x := by
  constructor <;> intro h φ
  · rw [← integral_contFun_laplacian_eq a u φ]
    exact h φ
  · rw [integral_contFun_laplacian_eq a u φ]
    exact h φ

/-- Integration-by-parts weak characterization of `IsDistSuperSol`. -/
theorem isDistSuperSol_iff_grad_laplacian (a q : ℝ) (u : SpaceD) :
    IsDistSuperSol a q u ↔
      ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ), (∀ x, 0 ≤ φ x) →
        ∫ x, (u.contFun x) ^ q * (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x ≤
          (∫ x, ⟪u.gradFun x, ∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x⟫_ℝ) +
            a ^ 2 * ∫ x, u.laplacianFun x * Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x := by
  constructor <;> intro h φ hφ
  · rw [← integral_contFun_laplacian_eq a u φ]
    exact h φ hφ
  · rw [integral_contFun_laplacian_eq a u φ]
    exact h φ hφ

end Papers.arxiv_2607_05919

end
