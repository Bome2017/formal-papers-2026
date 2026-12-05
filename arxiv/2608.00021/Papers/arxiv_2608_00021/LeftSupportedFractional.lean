module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ceren Özden, Arran Fernandez,
   "Unique axiomatisation of fractional integral operators on the real line",
   arXiv:2608.00021 (v1), https://arxiv.org/abs/2608.00021. Original paper copyright (c) 2026
   the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
   Section 5). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md. -/

public import Papers.arxiv_2608_00021.LeftSupportedOperators

/-!
# Unique Axiomatisation of Fractional Integral Operators on Left-Supported Spaces

This module completes Section 5 (`\label{Sec:Lploc}`) of *Unique axiomatisation of fractional
integral operators on the real line* by Ceren Özden and Arran Fernandez (`arXiv:2608.00021v1`)
inside `Papers.«arxiv-2608.00021»` under standard Lean axioms:

1. **Riemann–Liouville operators & $m$-th roots (`\label{lem:root_inside_Rg}`,
   `\label{lem:root_without_assuming_Rg}`)**: `rlNegInftyLocallyLp`,
   `rlNegInftyLocallyLp_one_coeFn_ae`, `rlNegInftyContDiff`, `rlNegInftyContDiff_one_apply`,
   `eq_smul_rlNegInftyLocallyLp_of_pow_eq`, `eq_smul_rlNegInftyContDiff_of_pow_eq`,
   `eq_smul_rlNegInftyLocallyLp_one_div_of_pow_eq`, and
   `eq_smul_rlNegInftyContDiff_one_div_of_pow_eq`.
2. **Uniqueness & existence (`\label{Thm:Lploc}` and Remark `(iii*)`)**:
   `unique_fractional_integral_locallyLp_of_weakPositivity`, `unique_fractional_integral_locallyLp`,
   `rlNegInftyLocallyLp_satisfies_axioms`,
   `unique_fractional_integral_contDiff_of_weakPositivity`, `unique_fractional_integral_contDiff`,
   and `rlNegInftyContDiff_satisfies_axioms`.

## Source correspondence

- `arXiv:2608.00021v1`, Section 5 (`\label{Sec:Lploc}`):
  - `\label{lem:root_inside_Rg}`: `eq_smul_rlNegInftyLocallyLp_of_pow_eq`,
    `eq_smul_rlNegInftyContDiff_of_pow_eq`
  - `\label{lem:root_without_assuming_Rg}`: `eq_smul_rlNegInftyLocallyLp_one_div_of_pow_eq`,
    `eq_smul_rlNegInftyContDiff_one_div_of_pow_eq`
  - `\label{Thm:Lploc}`: `rlNegInftyLocallyLp_one_coeFn_ae`,
    `rlNegInftyContDiff_one_apply`, `unique_fractional_integral_locallyLp_of_weakPositivity`,
    `unique_fractional_integral_locallyLp`, `rlNegInftyLocallyLp_satisfies_axioms`,
    `unique_fractional_integral_contDiff_of_weakPositivity`, `unique_fractional_integral_contDiff`,
    `rlNegInftyContDiff_satisfies_axioms`

## Formalization notes

- See `README.md#formalization-notes` (Erratum 1 on `\label{Thm:Lploc}` and
  `\label{Prop:continuity}`: the inductive limit LF topology is used instead of the `{q_K}`
  subspace topology; Erratum 2 on Remark `(iii*)` and `\label{lem:root_without_assuming_Rg}`:
  weak positivity is formulated on a positive-measure subset $E_0$ and the $C^k_+$ proof uses a
  smooth kernel `rlKernelContDiffAddTwo k`; explicit counterexamples are in
  `ErrataCounterexamples.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2608_00021

open Bornology ContinuousLinearMap Distribution Filter Function MeasureTheory Set
  TopologicalSpace
open scoped CompactConvergenceCLM ComplexOrder ContDiff Convolution Distributions ENNReal NNReal
  Pointwise Topology Uniformity

/-! ### Riemann–Liouville Operators $I^\alpha_{-\infty}$ and $m$-th Root Lemmas -/

private theorem toLeftSupportedDist_rlKernelLeftSupported (α : ℝ) (hα : 0 < α) :
    toLeftSupportedDist 1 (rlKernelLeftSupported α hα) = rlDistKernel α hα := by
  rw [toLeftSupportedDist_def, rlDistKernel_def]
  exact (LeftSupported.ofLocallyIntegrable_congr_ae
    (hf := (rlKernelLeftSupported α hα).toLocallyLp.locallyIntegrable)
    (hg := locallyIntegrable_rlKernel hα)
    (haf := (rlKernelLeftSupported α hα).ae_eq_zero_Iio)
    (hag := ⟨0, rlKernel_ae_eq_zero_Iio α⟩)
    (coeFn_rlKernelLeftSupported α hα))

private theorem convLocallyLp_rlKernelLeftSupported {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    convLocallyLp 1 (rlKernelLeftSupported α hα) (rlKernelLeftSupported β hβ) =
      rlKernelLeftSupported (α + β) (add_pos hα hβ) :=
  toLeftSupportedDist_injective 1 (by
    rw [toLeftSupportedDist_convLocallyLp, toLeftSupportedDist_rlKernelLeftSupported,
      toLeftSupportedDist_rlKernelLeftSupported, toLeftSupportedDist_rlKernelLeftSupported,
      rlDistKernel_mul_rlDistKernel])

private theorem rlKernelLeftSupported_ne_zero {α : ℝ} (hα : 0 < α) :
    rlKernelLeftSupported α hα ≠ 0 := by
  intro h0
  have h1 : rlDistKernel α hα = 0 := by
    have h0' := congrArg (toLeftSupportedDist 1) h0
    rw [toLeftSupportedDist_rlKernelLeftSupported] at h0'
    have hzero : toLeftSupportedDist 1 0 = 0 := by
      simpa using toLeftSupportedDist_smul 1 (0 : ℂ) 0
    exact h0'.trans hzero
  have hpow : (rlDistKernel α hα) ^ 2 = rlDistKernel (α + α) (add_pos hα hα) := by
    rw [sq, rlDistKernel_mul_rlDistKernel]
  rw [h1, zero_pow two_ne_zero] at hpow
  have h2 : rlDistKernel (α + α) (add_pos hα hα) = 0 := hpow.symm
  have hprod : rlDistKernel (α + α) (add_pos hα hα) *
      rlDistKernel 1 zero_lt_one = 0 := by rw [h2, zero_mul]
  have hprod' : rlDistKernel (1 + (α + α)) (by positivity) = 0 := by
    have heq : rlDistKernel (1 + (α + α)) (by positivity) =
        rlDistKernel ((α + α) + 1) (by positivity) := by congr 1; ring
    exact heq.trans ((rlDistKernel_mul_rlDistKernel (add_pos hα hα) zero_lt_one).symm.trans hprod)
  have h1_mul := congrArg (fun d : LeftSupported ↦ d (LeftSupported.causalMollifier 0)) hprod'
  rw [LeftSupported.zero_apply, rlDistKernel_apply] at h1_mul
  have hint : Integrable (fun x : ℝ ↦
      (LeftSupported.causalMollifier 0 x : ℂ) * rlKernel (1 + (α + α)) x) volume := by
    have hloc1 : LocallyIntegrableOn (rlKernel (1 + (α + α))) ((⊤ : Opens ℝ) : Set ℝ) volume :=
      (locallyIntegrable_rlKernel (by positivity : 0 < 1 + (α + α))).locallyIntegrableOn univ
    simpa [Complex.real_smul] using (LeftSupported.causalMollifier 0).integrable_smul hloc1
  have hre : ∫ x : ℝ, LeftSupported.causalMollifier 0 x * (rlKernel (1 + (α + α)) x).re = 0 := by
    have hr := congrArg Complex.re h1_mul
    rw [Complex.zero_re, ← Complex.reCLM_apply,
      (Complex.reCLM.integral_comp_comm hint).symm] at hr
    simpa using hr
  have hcont : Continuous fun x : ℝ ↦
      LeftSupported.causalMollifier 0 x * (rlKernel (1 + (α + α)) x).re := by
    refine (LeftSupported.causalMollifier 0).contDiff.continuous.mul ?_
    have heq : (fun x : ℝ ↦ (rlKernel (1 + (α + α)) x).re) =
        fun x : ℝ ↦ (max x 0) ^ (α + α) / Real.Gamma (1 + (α + α)) := by
      ext x; by_cases hx : 0 < x
      · rw [rlKernel_of_pos hx, max_eq_left hx.le, Complex.ofReal_re]; ring_nf
      · rw [rlKernel_of_nonpos (not_lt.mp hx), max_eq_right (not_lt.mp hx),
          Real.zero_rpow (by positivity), zero_div, Complex.zero_re]
    rw [heq]
    exact ((continuous_id.max continuous_const).rpow_const
      fun _ ↦ Or.inr (by positivity)).div_const _
  have hae : (fun x : ℝ ↦ LeftSupported.causalMollifier 0 x *
      (rlKernel (1 + (α + α)) x).re) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg
      (fun x ↦ mul_nonneg (LeftSupported.causalMollifier_nonneg 0 x)
        (Complex.le_def.mp (rlKernel_nonneg (by positivity) x)).1)
      (by simpa [Complex.reCLM_apply] using Complex.reCLM.integrable_comp hint)).mp hre
  have hprod0 : ∀ x : ℝ, LeftSupported.causalMollifier 0 x *
      (rlKernel (1 + (α + α)) x).re = 0 := fun x ↦ by
    by_contra hne
    exact (isOpen_ne_fun hcont continuous_const).measure_ne_zero volume ⟨x, hne⟩ (ae_iff.mp hae)
  have hφ0 : ∀ x : ℝ, LeftSupported.causalMollifier 0 x = 0 := fun x ↦ by
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · exact image_eq_zero_of_notMem_tsupport fun hm ↦
        not_le_of_gt hx ((LeftSupported.tsupport_causalMollifier_subset 0 hm).1)
    · have hlim : Tendsto (fun t : ℝ ↦ LeftSupported.causalMollifier 0 t) (𝓝[>] 0)
          (𝓝 (LeftSupported.causalMollifier 0 0)) :=
        (LeftSupported.causalMollifier 0).contDiff.continuous.continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
      have hpos_z : ∀ t ∈ Ioi (0 : ℝ), 0 = LeftSupported.causalMollifier 0 t := fun t ht ↦ by
        have hk : 0 < (rlKernel (1 + (α + α)) t).re :=
          (Complex.lt_def.mp (rlKernel_pos (by positivity) ht)).1
        exact ((mul_eq_zero.mp (hprod0 t)).resolve_right hk.ne').symm
      exact tendsto_nhds_unique hlim
        (tendsto_const_nhds.congr' (Eventually.mono self_mem_nhdsWithin hpos_z))
    · have hk : 0 < (rlKernel (1 + (α + α)) x).re :=
        (Complex.lt_def.mp (rlKernel_pos (by positivity) hx)).1
      exact (mul_eq_zero.mp (hprod0 x)).resolve_right hk.ne'
  have hint1 := LeftSupported.causalMollifier_integral 0
  simp [hφ0] at hint1

private theorem continuousOn_rlKernelLeftSupported :
    ContinuousOn (fun α : ℝ ↦ if hα : 0 < α then rlKernelLeftSupported α hα else 0) (Ioi 0) := by
  intro α₀ hα₀
  have hα₀_pos : 0 < α₀ := mem_Ioi.mp hα₀
  let u : ℝ → LeftSupportedLocallyLp 1 := fun α ↦
    if hα : 0 < α then rlKernelLeftSupported α hα else 0
  have hu0 : ∀ α : ℝ, (u α : ℝ → ℂ) =ᵐ[volume.restrict (Iio (0 : ℝ))] 0 := fun α ↦ by
    dsimp only [u]; split_ifs with hα
    · filter_upwards [ae_restrict_of_ae (coeFn_rlKernelLeftSupported α hα),
        rlKernel_ae_eq_zero_Iio α] with x hx1 hx2
      exact hx1.trans hx2
    · exact ae_restrict_of_ae (LocallyLp.coeFn_zero (p := 1))
  have hlim : Tendsto (fun α : ℝ ↦ (u α).toLocallyLp) (𝓝 α₀) (𝓝 (u α₀).toLocallyLp) := by
    rw [(LocallyLp.withSeminorms_compactSeminorm 1).tendsto_nhds]
    intro K ε hε
    obtain ⟨M₀, hM₀⟩ := K.isCompact.bddAbove
    let R : ℝ := max 0 M₀
    have hR : 0 ≤ R := le_max_left 0 M₀
    have hK_sub : (K : Set ℝ) ⊆ Iic R := fun x hx ↦ (hM₀ hx).trans (le_max_right 0 M₀)
    have hlim_R := (tendsto_integral_norm_rlKernel_sub hR hα₀_pos).eventually (gt_mem_nhds hε)
    filter_upwards [Ioi_mem_nhds hα₀_pos, hlim_R] with α hα hbound
    have hα_pos : 0 < α := mem_Ioi.mp hα
    have hua : u α = rlKernelLeftSupported α hα_pos := by dsimp [u]; rw [dite_eq_left hα_pos]
    have hua₀ : u α₀ = rlKernelLeftSupported α₀ hα₀_pos := by
      dsimp [u]; rw [dite_eq_left hα₀_pos]
    rw [hua, hua₀, LocallyLp.compactSeminorm_eq_rpow_integral 1 ENNReal.one_ne_top]
    simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one]
    have hae_sub : (((rlKernelLeftSupported α hα_pos).toLocallyLp -
        (rlKernelLeftSupported α₀ hα₀_pos).toLocallyLp : LocallyLp 1) : ℝ → ℂ) =ᵐ[volume]
        fun x ↦ rlKernel α x - rlKernel α₀ x := by
      filter_upwards [LocallyLp.coeFn_sub (rlKernelLeftSupported α hα_pos).toLocallyLp
          (rlKernelLeftSupported α₀ hα₀_pos).toLocallyLp,
        coeFn_rlKernelLeftSupported α hα_pos,
        coeFn_rlKernelLeftSupported α₀ hα₀_pos] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    have hset_eq : (∫ x in (K : Set ℝ), ‖(((rlKernelLeftSupported α hα_pos).toLocallyLp -
        (rlKernelLeftSupported α₀ hα₀_pos).toLocallyLp : LocallyLp 1) : ℝ → ℂ) x‖) =
        ∫ x in (K : Set ℝ), ‖rlKernel α x - rlKernel α₀ x‖ :=
      setIntegral_congr_ae K.isCompact.measurableSet
        (hae_sub.mono fun x hx _ ↦ congrArg norm hx)
    rw [hset_eq]
    have hint_union : IntegrableOn (fun x ↦ ‖rlKernel α x - rlKernel α₀ x‖)
        ((K : Set ℝ) ∪ Icc 0 R) volume :=
      (((locallyIntegrable_rlKernel hα_pos).sub
        (locallyIntegrable_rlKernel hα₀_pos)).integrableOn_isCompact
          (K.isCompact.union isCompact_Icc)).norm
    have hle1 : (∫ x in (K : Set ℝ), ‖rlKernel α x - rlKernel α₀ x‖) ≤
        ∫ x in (K : Set ℝ) ∪ Icc 0 R, ‖rlKernel α x - rlKernel α₀ x‖ :=
      setIntegral_mono_set hint_union
        (Eventually.of_forall fun _ ↦ norm_nonneg _) subset_union_left.eventuallySubset
    have hdiff_zero : (fun x ↦ ‖rlKernel α x - rlKernel α₀ x‖) =ᵐ[
        volume.restrict ((K : Set ℝ) \ Icc 0 R)] 0 := by
      refine ae_restrict_of_forall_mem
        (K.isCompact.measurableSet.diff isCompact_Icc.measurableSet) fun x hx ↦ ?_
      have hx_lt : x < 0 := by
        by_contra h0; exact hx.2 ⟨not_lt.mp h0, hK_sub hx.1⟩
      dsimp only
      rw [Pi.zero_apply, rlKernel_of_nonpos hx_lt.le, rlKernel_of_nonpos hx_lt.le, sub_self,
        norm_zero]
    have heq2 : (∫ x in (K : Set ℝ) ∪ Icc 0 R, ‖rlKernel α x - rlKernel α₀ x‖) =
        ∫ x in Icc 0 R, ‖rlKernel α x - rlKernel α₀ x‖ := by
      rw [← sdiff_union_self,
        setIntegral_union disjoint_sdiff_self_left isCompact_Icc.measurableSet
          (hint_union.mono_set (sdiff_subset.trans subset_union_left))
          (hint_union.mono_set subset_union_right),
        integral_eq_zero_of_ae hdiff_zero, zero_add]
    exact (hle1.trans_eq heq2).trans_lt hbound
  exact (LeftSupportedLocallyLp.tendsto_of_threshold (p := 1) 0 hu0 (hu0 α₀) hlim).mono_left
    nhdsWithin_le_nhds

/-- Riemann–Liouville fractional integral operator $I^\alpha_{-\infty} f = f * h_\alpha$ on
`LeftSupportedLocallyLp p` ($1 \le p \le \infty$) for $\alpha > 0$. -/
def rlNegInftyLocallyLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (α : ℝ) (hα : 0 < α) :
    LeftSupportedLocallyLp p →L[ℂ] LeftSupportedLocallyLp p :=
  convOpLocallyLp p (rlKernelLeftSupported α hα)

lemma rlNegInftyLocallyLp_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (α : ℝ) (hα : 0 < α) :
    rlNegInftyLocallyLp p α hα = convOpLocallyLp p (rlKernelLeftSupported α hα) := by rfl

@[simp, grind =]
theorem rlNegInftyLocallyLp_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (α : ℝ) (hα : 0 < α)
    (f : LeftSupportedLocallyLp p) :
    rlNegInftyLocallyLp p α hα f = convLocallyLp p f (rlKernelLeftSupported α hα) := by
  rw [rlNegInftyLocallyLp_def, convOpLocallyLp_apply]

theorem rlNegInftyLocallyLp_coeFn_ae (p : ℝ≥0∞) [Fact (1 ≤ p)] (α : ℝ) (hα : 0 < α)
    (f : LeftSupportedLocallyLp p) :
    (rlNegInftyLocallyLp p α hα f : ℝ → ℂ) =ᵐ[volume] rlIntegralNegInfty α f := by
  have hcongr : ∀ x : ℝ, (fun t : ℝ ↦ f (x - t) * (rlKernelLeftSupported α hα : ℝ → ℂ) t) =ᵐ[
      volume] fun t : ℝ ↦ f (x - t) * rlKernel α t := fun _ ↦ by
    filter_upwards [coeFn_rlKernelLeftSupported α hα] with t ht; rw [ht]
  filter_upwards [coeFn_convLocallyLp p f (rlKernelLeftSupported α hα)] with x hx
  rw [rlNegInftyLocallyLp_apply, hx, rlIntegralNegInfty_def, fourierConv_apply, fourierConv_apply]
  exact integral_congr_ae (hcongr x)

/-- First-order integral formula (`\label{Thm:Lploc}`, axiom `(i)`):
$(I^1_{-\infty} f)(x) = \int_{-\infty}^x f(t)\,\mathrm{d}t$ for almost every $x \in \mathbb{R}$. -/
theorem rlNegInftyLocallyLp_one_coeFn_ae (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : LeftSupportedLocallyLp p) :
    (rlNegInftyLocallyLp p 1 zero_lt_one f : ℝ → ℂ) =ᵐ[volume]
      fun x ↦ ∫ t in Iic x, (f : ℝ → ℂ) t := by
  filter_upwards [rlNegInftyLocallyLp_coeFn_ae p 1 zero_lt_one f] with x hx
  rw [hx, rlIntegralNegInfty_eq_setIntegral_Iio 1, ← setIntegral_congr_set Iio_ae_eq_Iic]
  simp

theorem rlNegInftyLocallyLp_comp (p : ℝ≥0∞) [Fact (1 ≤ p)] {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (rlNegInftyLocallyLp p α hα).comp (rlNegInftyLocallyLp p β hβ) =
      rlNegInftyLocallyLp p (α + β) (add_pos hα hβ) := by
  rw [rlNegInftyLocallyLp_def, rlNegInftyLocallyLp_def, rlNegInftyLocallyLp_def,
    convOpLocallyLp_comp, convLocallyLp_rlKernelLeftSupported]

theorem rlNegInftyLocallyLp_pow (p : ℝ≥0∞) [Fact (1 ≤ p)] {α : ℝ} (hα : 0 < α)
    {m : ℕ} (hm : 1 ≤ m) :
    (rlNegInftyLocallyLp p α hα) ^ m =
      rlNegInftyLocallyLp p ((m : ℝ) * α) (mul_pos (Nat.cast_pos.mpr hm) hα) := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [pow_succ', ih]
    change (rlNegInftyLocallyLp p α hα).comp
      (rlNegInftyLocallyLp p ((k : ℝ) * α) (mul_pos (Nat.cast_pos.mpr hk) hα)) = _
    rw [rlNegInftyLocallyLp_comp]; congr 1; push_cast; ring

theorem rlNegInftyLocallyLp_injective (p : ℝ≥0∞) [Fact (1 ≤ p)] {α : ℝ} (hα : 0 < α) :
    Function.Injective (rlNegInftyLocallyLp p α hα) :=
  convOpLocallyLp_injective p (rlKernelLeftSupported_ne_zero hα)

theorem rlNegInftyLocallyLp_shift_comm (p : ℝ≥0∞) [Fact (1 ≤ p)] {α : ℝ} (hα : 0 < α) (τ : ℝ) :
    (rlNegInftyLocallyLp p α hα).comp (shiftLocallyLp p τ) =
      (shiftLocallyLp p τ).comp (rlNegInftyLocallyLp p α hα) :=
  commute_convOpLocallyLp_shiftLocallyLp p (rlKernelLeftSupported α hα) τ

theorem continuousOn_rlNegInftyLocallyLp (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ContinuousOn (fun α : ℝ ↦ if hα : 0 < α then rlNegInftyLocallyLp p α hα else 0) (Ioi 0) := by
  have heq : (fun α : ℝ ↦ if hα : 0 < α then rlNegInftyLocallyLp p α hα else 0) =
      convOpLocallyLpCLM p ∘ fun α : ℝ ↦ if hα : 0 < α then rlKernelLeftSupported α hα else 0 := by
    funext α; dsimp only [Function.comp_apply]
    by_cases hα : 0 < α
    · simp only [hα, dite_true]; rw [rlNegInftyLocallyLp_def, convOpLocallyLpCLM_apply]
    · simp only [hα, dite_false]; exact (map_zero (convOpLocallyLpCLM p)).symm
  rw [heq]
  exact (convOpLocallyLpCLM p).continuous.comp_continuousOn continuousOn_rlKernelLeftSupported

/-- Riemann–Liouville fractional integral operator $I^\alpha_{-\infty} f = f * h_\alpha$ on
`LeftSupportedContDiff k` ($k \in \mathbb{N}$) for $\alpha > 0$. -/
def rlNegInftyContDiff (k : ℕ) (α : ℝ) (hα : 0 < α) :
    LeftSupportedContDiff k →L[ℂ] LeftSupportedContDiff k :=
  convOpContDiff k (rlKernelLeftSupported α hα)

lemma rlNegInftyContDiff_def (k : ℕ) (α : ℝ) (hα : 0 < α) :
    rlNegInftyContDiff k α hα = convOpContDiff k (rlKernelLeftSupported α hα) := by rfl

@[simp, grind =]
theorem rlNegInftyContDiff_apply (k : ℕ) (α : ℝ) (hα : 0 < α)
    (f : LeftSupportedContDiff k) (x : ℝ) :
    rlNegInftyContDiff k α hα f x = rlIntegralNegInfty α f x := by
  have hcongr : ∀ x : ℝ, (fun t : ℝ ↦ f (x - t) * (rlKernelLeftSupported α hα : ℝ → ℂ) t) =ᵐ[
      volume] fun t : ℝ ↦ f (x - t) * rlKernel α t := fun _ ↦ by
    filter_upwards [coeFn_rlKernelLeftSupported α hα] with t ht; rw [ht]
  rw [rlNegInftyContDiff_def, convOpContDiff_apply, convContDiff_apply, rlIntegralNegInfty_def,
    fourierConv_apply, fourierConv_apply]
  exact integral_congr_ae (hcongr x)

/-- First-order integral formula on $C^k_+(\mathbb{R})$ (`\label{Thm:Lploc}`, axiom `(i)`):
$(I^1_{-\infty} f)(x) = \int_{-\infty}^x f(t)\,\mathrm{d}t$ for every $x \in \mathbb{R}$. -/
theorem rlNegInftyContDiff_one_apply (k : ℕ) (f : LeftSupportedContDiff k) (x : ℝ) :
    rlNegInftyContDiff k 1 zero_lt_one f x = ∫ t in Iic x, f t := by
  rw [rlNegInftyContDiff_apply, rlIntegralNegInfty_eq_setIntegral_Iio 1,
    ← setIntegral_congr_set Iio_ae_eq_Iic]
  simp

theorem rlNegInftyContDiff_comp (k : ℕ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (rlNegInftyContDiff k α hα).comp (rlNegInftyContDiff k β hβ) =
      rlNegInftyContDiff k (α + β) (add_pos hα hβ) := by
  rw [rlNegInftyContDiff_def, rlNegInftyContDiff_def, rlNegInftyContDiff_def,
    convOpContDiff_comp, convLocallyLp_rlKernelLeftSupported]

theorem rlNegInftyContDiff_pow (k : ℕ) {α : ℝ} (hα : 0 < α) {m : ℕ} (hm : 1 ≤ m) :
    (rlNegInftyContDiff k α hα) ^ m =
      rlNegInftyContDiff k ((m : ℝ) * α) (mul_pos (Nat.cast_pos.mpr hm) hα) := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    rw [pow_succ', ih]
    change (rlNegInftyContDiff k α hα).comp
      (rlNegInftyContDiff k ((j : ℝ) * α) (mul_pos (Nat.cast_pos.mpr hj) hα)) = _
    rw [rlNegInftyContDiff_comp]; congr 1; push_cast; ring

theorem rlNegInftyContDiff_injective (k : ℕ) {α : ℝ} (hα : 0 < α) :
    Function.Injective (rlNegInftyContDiff k α hα) :=
  convOpContDiff_injective k (rlKernelLeftSupported_ne_zero hα)

theorem rlNegInftyContDiff_shift_comm (k : ℕ) {α : ℝ} (hα : 0 < α) (τ : ℝ) :
    (rlNegInftyContDiff k α hα).comp (shiftContDiff k τ) =
      (shiftContDiff k τ).comp (rlNegInftyContDiff k α hα) :=
  commute_convOpContDiff_shiftContDiff k (rlKernelLeftSupported α hα) τ

theorem continuousOn_rlNegInftyContDiff (k : ℕ) :
    ContinuousOn (fun α : ℝ ↦ if hα : 0 < α then rlNegInftyContDiff k α hα else 0) (Ioi 0) := by
  have heq : (fun α : ℝ ↦ if hα : 0 < α then rlNegInftyContDiff k α hα else 0) =
      convOpContDiffCLM k ∘ fun α : ℝ ↦ if hα : 0 < α then rlKernelLeftSupported α hα else 0 := by
    ext α; dsimp only [Function.comp_apply]; split_ifs <;> simp [rlNegInftyContDiff_def]
  rw [heq]
  exact (convOpContDiffCLM k).continuous.comp_continuousOn continuousOn_rlKernelLeftSupported

private theorem convOpLocallyLp_pow (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (g : LeftSupportedLocallyLp 1) :
    ∀ {m : ℕ}, 1 ≤ m →
      ∃ gm : LeftSupportedLocallyLp 1,
        (convOpLocallyLp p g) ^ m = convOpLocallyLp p gm ∧
          toLeftSupportedDist 1 gm = (toLeftSupportedDist 1 g) ^ m
  | 1, _ => ⟨g, by simp, by simp⟩
  | k + 2, _ => by
    obtain ⟨gk, hgk_op, hgk_dist⟩ := convOpLocallyLp_pow p g (Nat.succ_pos k)
    refine ⟨convLocallyLp 1 g gk, ?_, ?_⟩
    · rw [pow_succ', hgk_op]; change (convOpLocallyLp p g).comp (convOpLocallyLp p gk) = _
      rw [convOpLocallyLp_comp]
    · rw [pow_succ', toLeftSupportedDist_convLocallyLp, hgk_dist]

private theorem convOpContDiff_pow (k : ℕ) (g : LeftSupportedLocallyLp 1) :
    ∀ {m : ℕ}, 1 ≤ m →
      ∃ gm : LeftSupportedLocallyLp 1,
        (convOpContDiff k g) ^ m = convOpContDiff k gm ∧
          toLeftSupportedDist 1 gm = (toLeftSupportedDist 1 g) ^ m
  | 1, _ => ⟨g, by simp, by simp⟩
  | j + 2, _ => by
    obtain ⟨gj, hgj_op, hgj_dist⟩ := convOpContDiff_pow k g (Nat.succ_pos j)
    refine ⟨convLocallyLp 1 g gj, ?_, ?_⟩
    · rw [pow_succ', hgj_op]; change (convOpContDiff k g).comp (convOpContDiff k gj) = _
      rw [convOpContDiff_comp]
    · rw [pow_succ', toLeftSupportedDist_convLocallyLp, hgj_dist]

/-- **$m$-th roots among convolution operators (`\label{lem:root_inside_Rg}`) on
$L^p_{\mathrm{loc}, +}(\mathbb{R})$**: if $R_g^m = I^\alpha_{-\infty}$ ($m \ge 1$, $\alpha > 0$),
then $g = \eta h_{\alpha / m}$ and $R_g = \eta I^{\alpha / m}_{-\infty}$ for some $m$-th root of
unity $\eta \in \mathbb{C}$. -/
theorem eq_smul_rlNegInftyLocallyLp_of_pow_eq (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {m : ℕ} (hm : 1 ≤ m) {α : ℝ} (hα : 0 < α) {g : LeftSupportedLocallyLp 1}
    (hpow : (convOpLocallyLp p g) ^ m = rlNegInftyLocallyLp p α hα) :
    ∃ η : ℂ, η ^ m = 1 ∧
      g = η • rlKernelLeftSupported (α / (m : ℝ))
        (div_pos hα (Nat.cast_pos.mpr hm)) ∧
      convOpLocallyLp p g =
        η • rlNegInftyLocallyLp p (α / (m : ℝ)) (div_pos hα (Nat.cast_pos.mpr hm)) := by
  obtain ⟨gm, hgm_op, hgm_dist⟩ := convOpLocallyLp_pow p g hm
  rw [hgm_op, rlNegInftyLocallyLp_def, ← convOpLocallyLpCLM_apply p gm,
    ← convOpLocallyLpCLM_apply p (rlKernelLeftSupported α hα)] at hpow
  have hgm_eq : gm = rlKernelLeftSupported α hα := convOpLocallyLpCLM_injective p hpow
  have hdist_pow : (toLeftSupportedDist 1 g) ^ m = rlDistKernel α hα := by
    rw [← hgm_dist, hgm_eq, toLeftSupportedDist_rlKernelLeftSupported]
  obtain ⟨η, hηm, hg_dist⟩ := exists_root_of_pow_eq_rlDistKernel hm hα hdist_pow
  have hg_eq : g = η • rlKernelLeftSupported (α / (m : ℝ)) (div_pos hα (Nat.cast_pos.mpr hm)) :=
    toLeftSupportedDist_injective 1 (by
      rw [hg_dist, toLeftSupportedDist_smul, toLeftSupportedDist_rlKernelLeftSupported])
  refine ⟨η, hηm, hg_eq, ?_⟩
  rw [hg_eq, convOpLocallyLp_smul, rlNegInftyLocallyLp_def]

/-- **$m$-th roots among convolution operators (`\label{lem:root_inside_Rg}`) on
$C^k_+(\mathbb{R})$**: if $R_g^m = I^\alpha_{-\infty}$ ($m \ge 1$, $\alpha > 0$), then
$g = \eta h_{\alpha / m}$ and $R_g = \eta I^{\alpha / m}_{-\infty}$ for some $m$-th root of unity
$\eta \in \mathbb{C}$. -/
theorem eq_smul_rlNegInftyContDiff_of_pow_eq (k : ℕ)
    {m : ℕ} (hm : 1 ≤ m) {α : ℝ} (hα : 0 < α) {g : LeftSupportedLocallyLp 1}
    (hpow : (convOpContDiff k g) ^ m = rlNegInftyContDiff k α hα) :
    ∃ η : ℂ, η ^ m = 1 ∧
      g = η • rlKernelLeftSupported (α / (m : ℝ))
        (div_pos hα (Nat.cast_pos.mpr hm)) ∧
      convOpContDiff k g =
        η • rlNegInftyContDiff k (α / (m : ℝ)) (div_pos hα (Nat.cast_pos.mpr hm)) := by
  obtain ⟨gm, hgm_op, hgm_dist⟩ := convOpContDiff_pow k g hm
  rw [hgm_op, rlNegInftyContDiff_def, ← convOpContDiffCLM_apply k gm,
    ← convOpContDiffCLM_apply k (rlKernelLeftSupported α hα)] at hpow
  have hgm_eq : gm = rlKernelLeftSupported α hα := convOpContDiffCLM_injective k hpow
  have hdist_pow : (toLeftSupportedDist 1 g) ^ m = rlDistKernel α hα := by
    rw [← hgm_dist, hgm_eq, toLeftSupportedDist_rlKernelLeftSupported]
  obtain ⟨η, hηm, hg_dist⟩ := exists_root_of_pow_eq_rlDistKernel hm hα hdist_pow
  have hg_eq : g = η • rlKernelLeftSupported (α / (m : ℝ)) (div_pos hα (Nat.cast_pos.mpr hm)) :=
    toLeftSupportedDist_injective 1 (by
      rw [hg_dist, toLeftSupportedDist_smul, toLeftSupportedDist_rlKernelLeftSupported])
  refine ⟨η, hηm, hg_eq, ?_⟩
  rw [hg_eq, convOpContDiff_smul, rlNegInftyContDiff_def]

private theorem rlKernelOneMemLp (p : ℝ≥0∞) (K : Compacts ℝ) :
    MemLp (rlKernel 1) p (volume.restrict (K : Set ℝ)) := by
  have : IsFiniteMeasure (volume.restrict (K : Set ℝ)) :=
    ⟨by simpa using K.isCompact.measure_lt_top⟩
  refine MemLp.of_bound
    ((locallyIntegrable_rlKernel zero_lt_one).integrableOn_isCompact
      K.isCompact).aestronglyMeasurable
    1 (ae_restrict_of_forall_mem K.isCompact.measurableSet fun x _ ↦ ?_)
  rw [rlKernel_one]; by_cases hx : (0 : ℝ) < x <;> simp [hx]

private def rlKernelOneLp (p : ℝ≥0∞) : LeftSupportedLocallyLp p :=
  ⟨LocallyLp.ofMemLp (rlKernel 1) (rlKernelOneMemLp p),
    ⟨0, by
      filter_upwards [ae_restrict_of_ae (LocallyLp.coeFn_ofMemLp (rlKernel 1)
          (rlKernelOneMemLp p)),
        rlKernel_ae_eq_zero_Iio 1] with x h1 h2
      exact h1.trans h2⟩⟩

private theorem toLeftSupportedDist_rlKernelOneLp (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    toLeftSupportedDist p (rlKernelOneLp p) = rlDistKernel 1 zero_lt_one := by
  rw [toLeftSupportedDist_def, rlDistKernel_def]
  exact LeftSupported.ofLocallyIntegrable_congr_ae
    (hf := (rlKernelOneLp p).toLocallyLp.locallyIntegrable)
    (hg := locallyIntegrable_rlKernel zero_lt_one)
    (haf := (rlKernelOneLp p).ae_eq_zero_Iio)
    (hag := ⟨0, rlKernel_ae_eq_zero_Iio 1⟩)
    (LocallyLp.coeFn_ofMemLp (rlKernel 1) (rlKernelOneMemLp p))

/-- **Characterization of $m$-th roots without assuming convolution operators
(`\label{lem:root_without_assuming_Rg}`) on $L^p_{\mathrm{loc}, +}(\mathbb{R})$**:
if $T \in \mathcal{L}(L^p_{\mathrm{loc}, +}(\mathbb{R}))$ ($1 \le p \le \infty$) commutes with all
shifts and satisfies $T^m = I^1_{-\infty}$ ($m \ge 1$), then $T = \eta I^{1 / m}_{-\infty}$ for
some $m$-th root of unity $\eta \in \mathbb{C}$. -/
theorem eq_smul_rlNegInftyLocallyLp_one_div_of_pow_eq
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {m : ℕ} (hm : 1 ≤ m)
    {T : LeftSupportedLocallyLp p →L[ℂ] LeftSupportedLocallyLp p}
    (hshift : ∀ τ : ℝ, T.comp (shiftLocallyLp p τ) = (shiftLocallyLp p τ).comp T)
    (hpow : T ^ m = rlNegInftyLocallyLp p 1 zero_lt_one) :
    ∃ η : ℂ, η ^ m = 1 ∧
      T = η • rlNegInftyLocallyLp p (1 / (m : ℝ))
        (one_div_pos.mpr (Nat.cast_pos.mpr hm)) := by
  let h1p : LeftSupportedLocallyLp p := rlKernelOneLp p
  let h1 : LeftSupportedLocallyLp 1 := rlKernelLeftSupported 1 zero_lt_one
  let R1 : LeftSupportedLocallyLp p →L[ℂ] LeftSupportedLocallyLp p := convOpLocallyLp p h1
  have hT_R1 : T.comp R1 = R1.comp T := by
    have hR1_eq : R1 = T ^ m := by rw [hpow, rlNegInftyLocallyLp_def]
    rw [hR1_eq]; exact (Commute.self_pow T m).eq
  have hT_comm : ∀ g : LeftSupportedLocallyLp 1,
      T.comp (convOpLocallyLp p g) = (convOpLocallyLp p g).comp T :=
    commute_convOpLocallyLp_of_commute_shift_and_one p hshift hT_R1
  have hmem_one : ∀ (f : LeftSupportedLocallyLp p) (K : Compacts ℝ),
      MemLp (f : ℝ → ℂ) 1 (volume.restrict (K : Set ℝ)) := fun f K ↦ by
    have : IsFiniteMeasure (volume.restrict (K : Set ℝ)) :=
      ⟨by simpa using K.isCompact.measure_lt_top⟩
    exact (f.toLocallyLp.2 K).mono_exponent Fact.out
  let toA : LeftSupportedLocallyLp p → LeftSupportedLocallyLp 1 := fun f ↦
    ⟨LocallyLp.ofMemLp (f : ℝ → ℂ) (hmem_one f), by
      obtain ⟨a, ha⟩ := f.ae_eq_zero_Iio
      refine ⟨a, ?_⟩
      filter_upwards [ae_restrict_of_ae (LocallyLp.coeFn_ofMemLp (f : ℝ → ℂ) (hmem_one f)), ha]
        with x h1 h2
      exact h1.trans h2⟩
  have htoA_dist : ∀ f : LeftSupportedLocallyLp p,
      toLeftSupportedDist 1 (toA f) = toLeftSupportedDist p f := fun f ↦ by
    rw [toLeftSupportedDist_def, toLeftSupportedDist_def]
    exact LeftSupported.ofLocallyIntegrable_congr_ae
      (hf := (toA f).toLocallyLp.locallyIntegrable)
      (hg := f.toLocallyLp.locallyIntegrable)
      (haf := (toA f).ae_eq_zero_Iio)
      (hag := f.ae_eq_zero_Iio)
      (LocallyLp.coeFn_ofMemLp (f : ℝ → ℂ) (hmem_one f))
  have hR1_h1p : ∀ f : LeftSupportedLocallyLp p,
      R1 f = convOpLocallyLp p (toA f) h1p := fun f ↦
    toLeftSupportedDist_injective p (by
      simp only [R1, h1, h1p, convOpLocallyLp_apply, toLeftSupportedDist_convLocallyLp,
        toLeftSupportedDist_rlKernelLeftSupported, toLeftSupportedDist_rlKernelOneLp,
        htoA_dist, mul_comm])
  let g : LeftSupportedLocallyLp 1 := toA (T h1p)
  let S : LeftSupportedLocallyLp p →L[ℂ] LeftSupportedLocallyLp p := R1.comp T
  have hS_eq : S = convOpLocallyLp p g := by
    apply ContinuousLinearMap.ext; intro f
    calc S f = T (R1 f) := DFunLike.congr_fun hT_R1.symm f
      _ = T (convOpLocallyLp p (toA f) h1p) := congrArg T (hR1_h1p f)
      _ = convOpLocallyLp p (toA f) (T h1p) := DFunLike.congr_fun (hT_comm (toA f)) h1p
      _ = convOpLocallyLp p g f := toLeftSupportedDist_injective p (by
            simp only [convOpLocallyLp_apply, toLeftSupportedDist_convLocallyLp, g, htoA_dist,
              mul_comm])
  have hS_pow : S ^ m = rlNegInftyLocallyLp p ((m : ℝ) + 1) (by positivity) := by
    have hcomm_R1T : Commute R1 T := hT_R1.symm
    rw [show S = R1 * T from rfl, hcomm_R1T.mul_pow, hpow,
      show R1 = rlNegInftyLocallyLp p 1 zero_lt_one from rfl,
      rlNegInftyLocallyLp_pow p zero_lt_one hm,
      show rlNegInftyLocallyLp p ((m : ℝ) * 1) _ * rlNegInftyLocallyLp p 1 zero_lt_one =
        (rlNegInftyLocallyLp p ((m : ℝ) * 1) _).comp (rlNegInftyLocallyLp p 1 zero_lt_one) from rfl,
      rlNegInftyLocallyLp_comp]
    congr 1; ring
  rw [hS_eq] at hS_pow
  obtain ⟨η, hηm, _, hg_op⟩ :=
    eq_smul_rlNegInftyLocallyLp_of_pow_eq p hm (by positivity : 0 < (m : ℝ) + 1) hS_pow
  rw [← hS_eq] at hg_op
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsplit : rlNegInftyLocallyLp p (((m : ℝ) + 1) / (m : ℝ)) (div_pos (by positivity) hm_pos) =
      R1.comp (rlNegInftyLocallyLp p (1 / (m : ℝ)) (one_div_pos.mpr hm_pos)) := by
    have hcomp := rlNegInftyLocallyLp_comp p zero_lt_one (one_div_pos.mpr hm_pos)
    have hcongr : rlNegInftyLocallyLp p (1 + 1 / (m : ℝ))
        (add_pos zero_lt_one (one_div_pos.mpr hm_pos)) =
        rlNegInftyLocallyLp p (((m : ℝ) + 1) / (m : ℝ)) (div_pos (by positivity) hm_pos) := by
      congr 1; field_simp [hm_pos.ne']
    exact hcongr.symm.trans hcomp.symm
  rw [hsplit, ← ContinuousLinearMap.comp_smul] at hg_op
  refine ⟨η, hηm, ?_⟩
  apply ContinuousLinearMap.ext; intro f
  exact rlNegInftyLocallyLp_injective p zero_lt_one (DFunLike.congr_fun hg_op f)

private def rlKernelContDiffAddTwo (k : ℕ) : LeftSupportedContDiff k :=
  ⟨⟨rlKernel ((k : ℝ) + 2), contDiff_rlKernel_add_two k⟩,
    ⟨0, fun _ hx ↦ rlKernel_of_nonpos hx.le⟩⟩

private theorem toLeftSupportedLocallyLp_rlKernelContDiffAddTwo (k : ℕ) :
    LeftSupportedContDiff.toLeftSupportedLocallyLp k 1 (rlKernelContDiffAddTwo k) =
      rlKernelLeftSupported ((k : ℝ) + 2) (by positivity) := by
  apply LeftSupportedLocallyLp.ext
  have h1 := LeftSupportedContDiff.coeFn_toLeftSupportedLocallyLp k 1 (rlKernelContDiffAddTwo k)
  filter_upwards [h1, coeFn_rlKernelLeftSupported ((k : ℝ) + 2) (by positivity)] with x hx1 hx2
  exact hx1.trans hx2.symm

/-- **Characterization of $m$-th roots without assuming convolution operators
(`\label{lem:root_without_assuming_Rg}`) on $C^k_+(\mathbb{R})$**:
if $T \in \mathcal{L}(C^k_+(\mathbb{R}))$ commutes with all shifts and satisfies
$T^m = I^1_{-\infty}$ ($m \ge 1$), then $T = \eta I^{1 / m}_{-\infty}$ for some $m$-th root of
unity $\eta \in \mathbb{C}$. -/
theorem eq_smul_rlNegInftyContDiff_one_div_of_pow_eq (k : ℕ) {m : ℕ} (hm : 1 ≤ m)
    {T : LeftSupportedContDiff k →L[ℂ] LeftSupportedContDiff k}
    (hshift : ∀ τ : ℝ, T.comp (shiftContDiff k τ) = (shiftContDiff k τ).comp T)
    (hpow : T ^ m = rlNegInftyContDiff k 1 zero_lt_one) :
    ∃ η : ℂ, η ^ m = 1 ∧
      T = η • rlNegInftyContDiff k (1 / (m : ℝ))
        (one_div_pos.mpr (Nat.cast_pos.mpr hm)) := by
  let R1 : LeftSupportedContDiff k →L[ℂ] LeftSupportedContDiff k :=
    convOpContDiff k (rlKernelLeftSupported 1 zero_lt_one)
  have hT_R1 : T.comp R1 = R1.comp T := by
    have hR1_eq : R1 = T ^ m := by rw [hpow, rlNegInftyContDiff_def]
    rw [hR1_eq]; exact (Commute.self_pow T m).eq
  have hT_comm : ∀ g : LeftSupportedLocallyLp 1,
      T.comp (convOpContDiff k g) = (convOpContDiff k g).comp T :=
    commute_convOpContDiff_of_commute_shift_and_one k hshift hT_R1
  let ψ : LeftSupportedContDiff k := rlKernelContDiffAddTwo k
  let Rψ : LeftSupportedContDiff k →L[ℂ] LeftSupportedContDiff k :=
    rlNegInftyContDiff k ((k : ℝ) + 2) (by positivity)
  have hRψ_hψ : ∀ f : LeftSupportedContDiff k,
      Rψ f = convOpContDiff k (LeftSupportedContDiff.toLeftSupportedLocallyLp k 1 f) ψ :=
    fun f ↦ toLeftSupportedLocallyLp_injective k (by
      dsimp only [Rψ, ψ]
      rw [rlNegInftyContDiff_def, convOpContDiff_apply, toLeftSupportedLocallyLp_convContDiff,
        convOpContDiff_apply, toLeftSupportedLocallyLp_convContDiff,
        toLeftSupportedLocallyLp_rlKernelContDiffAddTwo, convLocallyLp_comm])
  let g : LeftSupportedLocallyLp 1 := LeftSupportedContDiff.toLeftSupportedLocallyLp k 1 (T ψ)
  let S : LeftSupportedContDiff k →L[ℂ] LeftSupportedContDiff k := Rψ.comp T
  have hT_Rψ : T.comp Rψ = Rψ.comp T :=
    hT_comm (rlKernelLeftSupported ((k : ℝ) + 2) (by positivity))
  have hS_eq : S = convOpContDiff k g := by
    apply ContinuousLinearMap.ext; intro f
    calc S f = T (Rψ f) := DFunLike.congr_fun hT_Rψ.symm f
      _ = T (convOpContDiff k (LeftSupportedContDiff.toLeftSupportedLocallyLp k 1 f) ψ) :=
          congrArg T (hRψ_hψ f)
      _ = convOpContDiff k (LeftSupportedContDiff.toLeftSupportedLocallyLp k 1 f) (T ψ) :=
          DFunLike.congr_fun
            (hT_comm (LeftSupportedContDiff.toLeftSupportedLocallyLp k 1 f)) ψ
      _ = convOpContDiff k g f := toLeftSupportedLocallyLp_injective k (by
            simp only [convOpContDiff_apply, toLeftSupportedLocallyLp_convContDiff, g,
              convLocallyLp_comm])
  have hRψ_pow1 : Rψ = R1 ^ (k + 2) := by
    have h1 := rlNegInftyContDiff_pow k zero_lt_one (Nat.succ_pos (k + 1))
    have hcongr : rlNegInftyContDiff k (((k + 2 : ℕ) : ℝ) * 1)
        (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos (k + 1))) zero_lt_one) = Rψ := by
      dsimp only [Rψ]; congr 1; push_cast; ring
    exact hcongr.symm.trans h1.symm
  have hS_pow : S ^ m = rlNegInftyContDiff k ((m : ℝ) * ((k : ℝ) + 2) + 1) (by positivity) := by
    have hcomm_RψT : Commute Rψ T := hT_Rψ.symm
    rw [show S = Rψ * T from rfl, hcomm_RψT.mul_pow, hpow, hRψ_pow1, ← pow_mul,
      show R1 = rlNegInftyContDiff k 1 zero_lt_one from rfl,
      rlNegInftyContDiff_pow k zero_lt_one (Nat.mul_pos (Nat.succ_pos (k + 1)) hm),
      show rlNegInftyContDiff k ((((k + 2) * m : ℕ) : ℝ) * 1) _ *
          rlNegInftyContDiff k 1 zero_lt_one =
        (rlNegInftyContDiff k ((((k + 2) * m : ℕ) : ℝ) * 1) _).comp
          (rlNegInftyContDiff k 1 zero_lt_one) from rfl,
      rlNegInftyContDiff_comp]
    congr 1; push_cast; ring
  rw [hS_eq] at hS_pow
  obtain ⟨η, hηm, _, hg_op⟩ :=
    eq_smul_rlNegInftyContDiff_of_pow_eq k hm
      (by positivity : 0 < (m : ℝ) * ((k : ℝ) + 2) + 1) hS_pow
  rw [← hS_eq] at hg_op
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsplit :
      rlNegInftyContDiff k (((m : ℝ) * ((k : ℝ) + 2) + 1) / (m : ℝ))
        (div_pos (by positivity) hm_pos) =
      Rψ.comp (rlNegInftyContDiff k (1 / (m : ℝ)) (one_div_pos.mpr hm_pos)) := by
    have hcomp := rlNegInftyContDiff_comp k
      (by positivity : 0 < (k : ℝ) + 2) (one_div_pos.mpr hm_pos)
    have hcongr : rlNegInftyContDiff k ((k : ℝ) + 2 + 1 / (m : ℝ))
        (add_pos (by positivity) (one_div_pos.mpr hm_pos)) =
        rlNegInftyContDiff k (((m : ℝ) * ((k : ℝ) + 2) + 1) / (m : ℝ))
          (div_pos (by positivity) hm_pos) := by
      congr 1; field_simp [hm_pos.ne']
    exact hcongr.symm.trans hcomp.symm
  rw [hsplit, ← ContinuousLinearMap.comp_smul] at hg_op
  refine ⟨η, hηm, ?_⟩
  apply ContinuousLinearMap.ext; intro f
  exact rlNegInftyContDiff_injective k (by positivity : 0 < (k : ℝ) + 2)
    (DFunLike.congr_fun hg_op f)

/-! ### Uniqueness on Left-Supported Spaces (`\label{Thm:Lploc}`) and Weak Positivity (`(iii*)`) -/

private theorem eq_one_of_pow_eq_one_of_pos_smul {η z w : ℂ} {m : ℕ} (hm : 1 ≤ m)
    (hηm : η ^ m = 1) (hz : (0 : ℂ) < z) (hw : (0 : ℂ) < w) (hzw : z = η * w) : η = 1 := by
  have hz' := Complex.lt_def.mp hz; have hw' := Complex.lt_def.mp hw
  simp only [Complex.zero_re, Complex.zero_im] at hz' hw'
  have hw_ne : w ≠ 0 := by intro hw0; rw [hw0, Complex.zero_re] at hw'; linarith
  have hη_eq : η = z / w := eq_div_of_mul_eq hw_ne hzw.symm
  have hη_im : η.im = 0 := by rw [hη_eq, Complex.div_im, ← hz'.2, ← hw'.2]; simp
  have hη_re_pos : 0 < η.re := by
    have hz_re := congrArg Complex.re hzw
    rw [Complex.mul_re, hη_im, ← hw'.2, mul_zero, sub_zero] at hz_re
    nlinarith [hz'.1, hw'.1]
  have hη_real : η = (η.re : ℂ) := Complex.ext rfl hη_im
  have h1_re := congrArg Complex.re hηm
  rw [hη_real, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.one_re] at h1_re
  have hre1 : η.re = 1 :=
    (pow_eq_one_iff_of_nonneg hη_re_pos.le (by omega : m ≠ 0)).mp h1_re
  rw [hη_real, hre1, Complex.ofReal_one]

/-- Positivity of `rlNegInftyLocallyLp` (`\label{Thm:Lploc}`, axiom `(iii)`). -/
theorem rlNegInftyLocallyLp_nonneg (p : ℝ≥0∞) [Fact (1 ≤ p)] {α : ℝ} (hα : 0 < α)
    (f : LeftSupportedLocallyLp p) (hf : ∀ᵐ t ∂volume, (0 : ℂ) ≤ (f : ℝ → ℂ) t) :
    ∀ᵐ t ∂volume, (0 : ℂ) ≤ (rlNegInftyLocallyLp p α hα f : ℝ → ℂ) t := by
  filter_upwards [rlNegInftyLocallyLp_coeFn_ae p α hα f] with x hx
  rw [hx, rlIntegralNegInfty_def, fourierConv_apply]
  by_cases hint : Integrable (fun y : ℝ ↦ f (x - y) * rlKernel α y) volume
  · rw [Complex.le_def, Complex.zero_re, Complex.zero_im]
    refine ⟨?_, ?_⟩
    · rw [← Complex.reCLM_apply, (Complex.reCLM.integral_comp_comm hint).symm]
      refine integral_nonneg_of_ae ?_
      filter_upwards
        [(Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae_eq_comp
          (EventuallyEq.rfl : (f : ℝ → ℂ) =ᵐ[volume] f),
        (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.tendsto_ae.eventually
          hf] with y _ hfy
      have hfy' := Complex.le_def.mp hfy
      have hky' := Complex.le_def.mp (rlKernel_nonneg hα y)
      simp only [Complex.reCLM_apply, Complex.mul_re, Complex.zero_im, ← hfy'.2, ← hky'.2,
        mul_zero, sub_zero]
      exact mul_nonneg hfy'.1 hky'.1
    · rw [← Complex.imCLM_apply, (Complex.imCLM.integral_comp_comm hint).symm]
      refine (integral_eq_zero_of_ae ?_).symm
      filter_upwards
        [(Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.tendsto_ae.eventually
          hf] with y hfy
      have hfy' := Complex.le_def.mp hfy
      have hky' := Complex.le_def.mp (rlKernel_nonneg hα y)
      simp [Complex.imCLM_apply, Complex.mul_im, ← hfy'.2, ← hky'.2]
  · rw [integral_undef hint]

/-- Weak positivity of `rlNegInftyLocallyLp` (`\label{Sec:Lploc}`, Remark `(iii*)`). -/
theorem rlNegInftyLocallyLp_weakPositivity (p : ℝ≥0∞) [Fact (1 ≤ p)] {α : ℝ} (hα : 0 < α) :
    ∃ f : LeftSupportedLocallyLp p,
      (∀ᵐ t ∂volume, (0 : ℂ) ≤ (f : ℝ → ℂ) t) ∧
      ∃ E₀ : Set ℝ, MeasurableSet E₀ ∧ volume E₀ ≠ 0 ∧
        (∀ᵐ t ∂volume.restrict E₀, (0 : ℂ) < (f : ℝ → ℂ) t) ∧
        (∀ᵐ t ∂volume.restrict E₀, (0 : ℂ) < (rlNegInftyLocallyLp p α hα f : ℝ → ℂ) t) := by
  let g₀ : ℝ → ℂ := (Ioo (0 : ℝ) 1).indicator 1
  let f₀ : LeftSupportedLocallyLp p :=
    ofFiniteStepFunction p g₀ (Distribution.IsFiniteStepFunction.indicator_Ioo zero_lt_one)
  refine ⟨f₀, ?_, Ioo (0 : ℝ) 1, measurableSet_Ioo, by simp, ?_, ?_⟩
  · filter_upwards [coeFn_ofFiniteStepFunction p g₀ _] with t ht
    rw [ht]; dsimp only [g₀]; by_cases hmem : t ∈ Ioo (0 : ℝ) 1 <;> simp [hmem]
  · rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [coeFn_ofFiniteStepFunction p g₀ _] with t ht hmem
    rw [ht]; dsimp only [g₀]; rw [indicator_of_mem hmem]; exact zero_lt_one
  · rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [rlNegInftyLocallyLp_coeFn_ae p α hα f₀] with x hx hx_mem
    have hrl_eq : rlIntegralNegInfty α (f₀ : ℝ → ℂ) x = rlIntegralNegInfty α g₀ x := by
      rw [rlIntegralNegInfty_def, rlIntegralNegInfty_def, fourierConv_apply, fourierConv_apply]
      refine integral_congr_ae ?_
      filter_upwards
        [(Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae_eq_comp
          (coeFn_ofFiniteStepFunction p g₀ _)] with t ht
      dsimp only [Function.comp_apply] at ht
      exact congrArg (· * rlKernel α t) ht
    rw [hx, hrl_eq, rlIntegralNegInfty_eq_rlIntegralZero_of_support_subset_Ici α (fun y hy ↦ by
      dsimp only [g₀]
      exact indicator_of_notMem (fun (hm : y ∈ Ioo (0 : ℝ) 1) ↦ not_le.mpr hm.1 hy) _),
      rlIntegralZero_eq_intervalIntegral α g₀ hx_mem.1.le]
    have hcongr : (∫ t in (0 : ℝ)..x, (((x - t) ^ (α - 1) : ℝ) : ℂ) * g₀ t) =
        ∫ t in (0 : ℝ)..x, (((x - t) ^ (α - 1) : ℝ) : ℂ) * ((t ^ (0 : ℝ) : ℝ) : ℂ) := by
      refine intervalIntegral.integral_congr_ae
        (Eventually.of_forall fun t ht_mem ↦ ?_)
      rw [uIoc_of_le hx_mem.1.le] at ht_mem
      dsimp only [g₀]
      have ht_ioo : t ∈ Ioo (0 : ℝ) 1 := ⟨ht_mem.1, ht_mem.2.trans_lt hx_mem.2⟩
      rw [indicator_of_mem ht_ioo]; simp
    have hrp := rlIntegralZero_rpow hα (by norm_num : (-1 : ℝ) < 0) hx_mem.1
    rw [rlIntegralZero_eq_intervalIntegral α _ hx_mem.1.le] at hrp
    rw [hcongr, hrp]
    refine Complex.lt_def.mpr ⟨?_, ?_⟩
    · rw [Complex.zero_re, Complex.ofReal_re]
      have hx0 : 0 < x := hx_mem.1
      positivity
    · rw [Complex.zero_im, Complex.ofReal_im]

private theorem eq_of_continuousOn_Ioi_of_eq_rat_lp {L : Type*} [t₀ : TopologicalSpace L]
    (τ : TopologicalSpace L) (hT2 : @T2Space L τ) (hle : t₀ ≤ τ) {F G : ℝ → L}
    (hF : @ContinuousOn ℝ L _ τ F (Ioi 0)) (hG : @ContinuousOn ℝ L _ t₀ G (Ioi 0))
    (hrat : ∀ q : ℚ, 0 < q → F (q : ℝ) = G (q : ℝ)) {α : ℝ} (hα : 0 < α) :
    F α = G α := by
  have hGτ : @ContinuousOn ℝ L _ τ G (Ioi 0) :=
    @Continuous.comp_continuousOn ℝ L L _ t₀ τ id G (Ioi 0) (@continuous_id_of_le L t₀ τ hle) hG
  let _ : TopologicalSpace L := τ
  have _ : T2Space L := hT2
  let F' : Ioi (0 : ℝ) → L := fun x ↦ F x.1
  let G' : Ioi (0 : ℝ) → L := fun x ↦ G x.1
  have hclosed : IsClosed {x : Ioi (0 : ℝ) | F' x = G' x} :=
    isClosed_eq (continuousOn_iff_continuous_domRestrict.mp hF)
      (continuousOn_iff_continuous_domRestrict.mp hGτ)
  have hdense : Dense {x : Ioi (0 : ℝ) | ∃ q : ℚ, 0 < q ∧ x.1 = (q : ℝ)} := by
    rw [dense_iff_inter_open]
    rintro U ⟨V, hV, rfl⟩ ⟨⟨x₀, hx₀⟩, hx₀V⟩
    obtain ⟨q, hqV, hqpos⟩ :=
      Rat.denseRange_cast.exists_mem_open (hV.inter isOpen_Ioi) ⟨x₀, hx₀V, hx₀⟩
    exact ⟨⟨(q : ℝ), hqpos⟩, hqV, ⟨q, Rat.cast_pos.mp hqpos, rfl⟩⟩
  have hsub : {x : Ioi (0 : ℝ) | ∃ q : ℚ, 0 < q ∧ x.1 = (q : ℝ)} ⊆
      {x : Ioi (0 : ℝ) | F' x = G' x} := by rintro ⟨x, _⟩ ⟨q, hq, rfl⟩; exact hrat q hq
  have huniv : {x : Ioi (0 : ℝ) | F' x = G' x} = univ :=
    eq_univ_of_forall fun x ↦ hclosed.closure_subset_iff.mpr hsub (hdense x)
  exact eq_univ_iff_forall.mp huniv ⟨α, hα⟩

private lemma semigroup_clm_pow {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    {J : ℝ → E →L[ℂ] E} (hsemi : ∀ {α β : ℝ}, 0 < α → 0 < β → J α ∘L J β = J (α + β))
    (k : ℕ) {β : ℝ} (hβ : 0 < β) :
    (J β) ^ (k + 1) = J (((k + 1 : ℕ) : ℝ) * β) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkβ : 0 < ((k + 1 : ℕ) : ℝ) * β :=
      mul_pos (by exact_mod_cast Nat.cast_add_one_pos k) hβ
    rw [pow_succ', ih]; change J β ∘L J (((k + 1 : ℕ) : ℝ) * β) = _
    rw [hsemi hβ hkβ]; congr 1; push_cast; ring

private theorem eq_rlNegInftyLocallyLp_of_unit_frac (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (J : ℝ → LeftSupportedLocallyLp p →L[ℂ] LeftSupportedLocallyLp p)
    (hsemi : ∀ {α β : ℝ}, 0 < α → 0 < β → J α ∘L J β = J (α + β))
    (hcont : ∃ τ : TopologicalSpace (LeftSupportedLocallyLp p →L[ℂ] LeftSupportedLocallyLp p),
      @T2Space _ τ ∧ ContinuousLinearMap.topologicalSpace ≤ τ ∧
        @ContinuousOn ℝ (LeftSupportedLocallyLp p →L[ℂ] LeftSupportedLocallyLp p) _ τ J (Ioi 0))
    (hunit_frac : ∀ (m : ℕ) (hm : 1 ≤ m),
      J (1 / (m : ℝ)) =
        rlNegInftyLocallyLp p (1 / (m : ℝ)) (one_div_pos.mpr (Nat.cast_pos.mpr hm)))
    {α : ℝ} (hα : 0 < α) : J α = rlNegInftyLocallyLp p α hα := by
  have hrat : ∀ (q : ℚ) (hq : 0 < q),
      J (q : ℝ) = rlNegInftyLocallyLp p (q : ℝ) (Rat.cast_pos.mpr hq) := by
    intro q hq
    have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq
    let n : ℕ := q.num.natAbs; let m : ℕ := q.den
    have hn_pos : 0 < n := Int.natAbs_pos.mpr hnum_pos.ne'
    have hn_cast : (n : ℝ) = (q.num : ℝ) := by
      dsimp [n]; rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum_pos.le]
    have hm_pos : 0 < m := q.den_pos
    have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have h1m : 0 < 1 / (m : ℝ) := one_div_pos.mpr hmR
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
    have hstep : J (((k + 1 : ℕ) : ℝ) * (1 / (m : ℝ))) =
        rlNegInftyLocallyLp p (((k + 1 : ℕ) : ℝ) * (1 / (m : ℝ))) (by positivity) := by
      rw [← semigroup_clm_pow hsemi k h1m, hunit_frac m (by omega),
        rlNegInftyLocallyLp_pow p h1m (Nat.succ_pos k)]
    have hk_eq : (q : ℝ) = ((k + 1 : ℕ) : ℝ) * (1 / (m : ℝ)) := by
      rw [Rat.cast_def, ← hn_cast, div_eq_mul_one_div, hk]
    simp only [hk_eq] at hstep ⊢; exact hstep
  obtain ⟨τ, hT2, hle, hcontJ⟩ := hcont
  have heq := eq_of_continuousOn_Ioi_of_eq_rat_lp
    (t₀ := ContinuousLinearMap.topologicalSpace) τ hT2 hle hcontJ
    (continuousOn_rlNegInftyLocallyLp p)
    (fun q hq ↦ by have hq' : 0 < (q : ℝ) := Rat.cast_pos.mpr hq; split_ifs; exact hrat q hq) hα
  split_ifs at heq; exact heq

/-- **Uniqueness on $L^p_{\mathrm{loc}, +}(\mathbb{R})$ (`\label{Thm:Lploc}`)**
($1 \le p \le \infty$) with weak positivity (`(iii*)`). -/
theorem unique_fractional_integral_locallyLp_of_weakPositivity
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (J : ℝ → LeftSupportedLocallyLp p →L[ℂ] LeftSupportedLocallyLp p)
    (h1 : J 1 = rlNegInftyLocallyLp p 1 zero_lt_one)
    (hsemi : ∀ {α β : ℝ}, 0 < α → 0 < β → J α ∘L J β = J (α + β))
    (hpos : ∀ {α : ℝ}, 0 < α →
      ∃ f : LeftSupportedLocallyLp p,
        (∀ᵐ t ∂volume, (0 : ℂ) ≤ (f : ℝ → ℂ) t) ∧
        ∃ E₀ : Set ℝ, MeasurableSet E₀ ∧ volume E₀ ≠ 0 ∧
          (∀ᵐ t ∂volume.restrict E₀, (0 : ℂ) < (f : ℝ → ℂ) t) ∧
          (∀ᵐ t ∂volume.restrict E₀, (0 : ℂ) < (J α f : ℝ → ℂ) t))
    (hcont : ∃ τ : TopologicalSpace (LeftSupportedLocallyLp p →L[ℂ] LeftSupportedLocallyLp p),
      @T2Space _ τ ∧ ContinuousLinearMap.topologicalSpace ≤ τ ∧
        @ContinuousOn ℝ (LeftSupportedLocallyLp p →L[ℂ] LeftSupportedLocallyLp p) _ τ J (Ioi 0))
    (hshift : ∀ {α τ : ℝ}, 0 < α →
      J α ∘L shiftLocallyLp p τ = shiftLocallyLp p τ ∘L J α) :
    ∀ {α : ℝ} (hα : 0 < α), J α = rlNegInftyLocallyLp p α hα := by
  refine eq_rlNegInftyLocallyLp_of_unit_frac p J hsemi hcont fun m hm ↦ ?_
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h1m : 0 < 1 / (m : ℝ) := one_div_pos.mpr hmR
  have hJm : (J (1 / (m : ℝ))) ^ m = rlNegInftyLocallyLp p 1 zero_lt_one := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [semigroup_clm_pow hsemi k h1m, mul_one_div_cancel hmR.ne', h1]
  obtain ⟨η, hηm, hJ_eq⟩ :=
    eq_smul_rlNegInftyLocallyLp_one_div_of_pow_eq p hm (fun τ ↦ hshift h1m) hJm
  obtain ⟨f, hf_nn, E₀, _, hE₀_vol, _, hJf_pos⟩ := hpos h1m
  have hrl_nonneg : ∀ᵐ t ∂volume.restrict E₀,
      (0 : ℂ) ≤ (rlNegInftyLocallyLp p (1 / (m : ℝ)) h1m f : ℝ → ℂ) t :=
    ae_restrict_of_ae (rlNegInftyLocallyLp_nonneg p h1m f hf_nn)
  have hsm_ae : (J (1 / (m : ℝ)) f : ℝ → ℂ) =ᵐ[volume.restrict E₀]
      fun t ↦ η * (rlNegInftyLocallyLp p (1 / (m : ℝ)) h1m f : ℝ → ℂ) t := by
    rw [hJ_eq, smul_apply]
    filter_upwards [ae_restrict_of_ae
      (LocallyLp.coeFn_smul η (rlNegInftyLocallyLp p (1 / (m : ℝ)) h1m f).toLocallyLp)]
      with t ht
    exact ht
  have : NeBot (ae (volume.restrict E₀)) :=
    ae_neBot.mpr (by simpa [Measure.restrict_apply_univ] using hE₀_vol)
  obtain ⟨t, htJ, htrl_nn, ht_eq⟩ := (hJf_pos.and (hrl_nonneg.and hsm_ae)).exists
  have htrl_ne : (rlNegInftyLocallyLp p (1 / (m : ℝ)) h1m f : ℝ → ℂ) t ≠ 0 := by
    intro h0; dsimp only at ht_eq; rw [h0, mul_zero] at ht_eq; rw [ht_eq] at htJ
    exact lt_irrefl _ htJ
  have htrl_pos : (0 : ℂ) < (rlNegInftyLocallyLp p (1 / (m : ℝ)) h1m f : ℝ → ℂ) t :=
    lt_of_le_of_ne htrl_nn htrl_ne.symm
  rw [hJ_eq, eq_one_of_pow_eq_one_of_pos_smul hm hηm htJ htrl_pos ht_eq, one_smul]

/-- **Uniqueness on $L^p_{\mathrm{loc}, +}(\mathbb{R})$ (`\label{Thm:Lploc}`)**
($1 \le p \le \infty$) with full positivity `(iii)`. -/
theorem unique_fractional_integral_locallyLp
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (J : ℝ → LeftSupportedLocallyLp p →L[ℂ] LeftSupportedLocallyLp p)
    (h1 : J 1 = rlNegInftyLocallyLp p 1 zero_lt_one)
    (hsemi : ∀ {α β : ℝ}, 0 < α → 0 < β → J α ∘L J β = J (α + β))
    (hpos : ∀ {α : ℝ}, 0 < α → ∀ f : LeftSupportedLocallyLp p,
      (∀ᵐ t ∂volume, (0 : ℂ) ≤ (f : ℝ → ℂ) t) →
        ∀ᵐ t ∂volume, (0 : ℂ) ≤ (J α f : ℝ → ℂ) t)
    (hcont : ∃ τ : TopologicalSpace (LeftSupportedLocallyLp p →L[ℂ] LeftSupportedLocallyLp p),
      @T2Space _ τ ∧ ContinuousLinearMap.topologicalSpace ≤ τ ∧
        @ContinuousOn ℝ (LeftSupportedLocallyLp p →L[ℂ] LeftSupportedLocallyLp p) _ τ J (Ioi 0))
    (hshift : ∀ {α τ : ℝ}, 0 < α →
      J α ∘L shiftLocallyLp p τ = shiftLocallyLp p τ ∘L J α) :
    ∀ {α : ℝ} (hα : 0 < α), J α = rlNegInftyLocallyLp p α hα := by
  refine eq_rlNegInftyLocallyLp_of_unit_frac p J hsemi hcont fun m hm ↦ ?_
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h1m : 0 < 1 / (m : ℝ) := one_div_pos.mpr hmR
  have hJm : (J (1 / (m : ℝ))) ^ m = rlNegInftyLocallyLp p 1 zero_lt_one := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [semigroup_clm_pow hsemi k h1m, mul_one_div_cancel hmR.ne', h1]
  obtain ⟨η, hηm, hJ_eq⟩ :=
    eq_smul_rlNegInftyLocallyLp_one_div_of_pow_eq p hm (fun τ ↦ hshift h1m) hJm
  obtain ⟨f₀, hf₀_nn, E₀, _, hE₀_vol, _, hrl_pos⟩ :=
    rlNegInftyLocallyLp_weakPositivity p h1m
  have hJ_nn : ∀ᵐ t ∂volume.restrict E₀, (0 : ℂ) ≤ (J (1 / (m : ℝ)) f₀ : ℝ → ℂ) t :=
    ae_restrict_of_ae (hpos h1m f₀ hf₀_nn)
  have hsm_ae : (J (1 / (m : ℝ)) f₀ : ℝ → ℂ) =ᵐ[volume.restrict E₀]
      fun t ↦ η * (rlNegInftyLocallyLp p (1 / (m : ℝ)) h1m f₀ : ℝ → ℂ) t := by
    rw [hJ_eq, smul_apply]
    filter_upwards [ae_restrict_of_ae
      (LocallyLp.coeFn_smul η (rlNegInftyLocallyLp p (1 / (m : ℝ)) h1m f₀).toLocallyLp)]
      with t ht
    exact ht
  have hη_ne : η ≠ 0 := by intro h0; rw [h0, zero_pow (by omega)] at hηm; exact zero_ne_one hηm
  have : NeBot (ae (volume.restrict E₀)) :=
    ae_neBot.mpr (by simpa [Measure.restrict_apply_univ] using hE₀_vol)
  obtain ⟨t, htrl, hJnn, ht_eq⟩ := (hrl_pos.and (hJ_nn.and hsm_ae)).exists
  have htJ : (0 : ℂ) < (J (1 / (m : ℝ)) f₀ : ℝ → ℂ) t :=
    lt_of_le_of_ne hJnn
      (by dsimp only at ht_eq; rw [ht_eq, ne_comm]; exact mul_ne_zero hη_ne htrl.ne')
  rw [hJ_eq, eq_one_of_pow_eq_one_of_pos_smul hm hηm htJ htrl ht_eq, one_smul]

/-- Existence / non-vacuity on $L^p_{\mathrm{loc}, +}(\mathbb{R})$ (`\label{Thm:Lploc}`,
$1 \le p \le \infty$). -/
theorem rlNegInftyLocallyLp_satisfies_axioms (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    let J : ℝ → LeftSupportedLocallyLp p →L[ℂ] LeftSupportedLocallyLp p :=
      fun α ↦ if hα : 0 < α then rlNegInftyLocallyLp p α hα else 0
    J 1 = rlNegInftyLocallyLp p 1 zero_lt_one ∧
      (∀ {α β : ℝ}, 0 < α → 0 < β → J α ∘L J β = J (α + β)) ∧
      (∀ {α : ℝ}, 0 < α → ∀ f : LeftSupportedLocallyLp p,
        (∀ᵐ t ∂volume, (0 : ℂ) ≤ (f : ℝ → ℂ) t) →
          ∀ᵐ t ∂volume, (0 : ℂ) ≤ (J α f : ℝ → ℂ) t) ∧
      (∃ τ : TopologicalSpace (LeftSupportedLocallyLp p →L[ℂ] LeftSupportedLocallyLp p),
        @T2Space _ τ ∧ ContinuousLinearMap.topologicalSpace ≤ τ ∧
          @ContinuousOn ℝ (LeftSupportedLocallyLp p →L[ℂ] LeftSupportedLocallyLp p) _ τ J (Ioi 0)) ∧
      (∀ {α τ : ℝ}, 0 < α →
        J α ∘L shiftLocallyLp p τ = shiftLocallyLp p τ ∘L J α) := by
  dsimp only
  refine ⟨dite_eq_left zero_lt_one, ?_, ?_, ?_, ?_⟩
  · intro α β hα hβ
    rw [dite_eq_left hα, dite_eq_left hβ, dite_eq_left (add_pos hα hβ), rlNegInftyLocallyLp_comp]
  · intro α hα f hf
    rw [dite_eq_left hα]; exact rlNegInftyLocallyLp_nonneg p hα f hf
  · exact ⟨inferInstance, inferInstance, le_rfl, continuousOn_rlNegInftyLocallyLp p⟩
  · intro α τ hα
    rw [dite_eq_left hα]; exact rlNegInftyLocallyLp_shift_comm p hα τ

/-- Positivity of `rlNegInftyContDiff` (`\label{Thm:Lploc}`, axiom `(iii)`). -/
theorem rlNegInftyContDiff_nonneg (k : ℕ) {α : ℝ} (hα : 0 < α)
    (f : LeftSupportedContDiff k) (hf : ∀ x : ℝ, (0 : ℂ) ≤ f x) (x : ℝ) :
    (0 : ℂ) ≤ rlNegInftyContDiff k α hα f x := by
  rw [rlNegInftyContDiff_apply, rlIntegralNegInfty_def, fourierConv_apply]
  by_cases hint : Integrable (fun y : ℝ ↦ f (x - y) * rlKernel α y) volume
  · rw [Complex.le_def, Complex.zero_re, Complex.zero_im]
    refine ⟨?_, ?_⟩
    · rw [← Complex.reCLM_apply, (Complex.reCLM.integral_comp_comm hint).symm]
      refine integral_nonneg fun y ↦ ?_
      have hfy' := Complex.le_def.mp (hf (x - y))
      have hky' := Complex.le_def.mp (rlKernel_nonneg hα y)
      simp only [Complex.reCLM_apply, Complex.mul_re, Complex.zero_im, ← hfy'.2, ← hky'.2,
        mul_zero, sub_zero]
      exact mul_nonneg hfy'.1 hky'.1
    · rw [← Complex.imCLM_apply, (Complex.imCLM.integral_comp_comm hint).symm]
      refine (integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ ?_)).symm
      have hfy' := Complex.le_def.mp (hf (x - y))
      have hky' := Complex.le_def.mp (rlKernel_nonneg hα y)
      simp [Complex.imCLM_apply, Complex.mul_im, ← hfy'.2, ← hky'.2]
  · rw [integral_undef hint]

/-- Weak positivity of `rlNegInftyContDiff` (`\label{Sec:Lploc}`, Remark `(iii*)`). -/
theorem rlNegInftyContDiff_weakPositivity (k : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ f : LeftSupportedContDiff k,
      (∀ x : ℝ, (0 : ℂ) ≤ f x) ∧
      ∃ E₀ : Set ℝ, MeasurableSet E₀ ∧ volume E₀ ≠ 0 ∧
        (∀ t ∈ E₀, (0 : ℂ) < f t) ∧
        (∀ t ∈ E₀, (0 : ℂ) < rlNegInftyContDiff k α hα f t) := by
  let φ := LeftSupported.causalMollifier 0
  let f₀ := causalMollifierContDiff k
  let E₀ : Set ℝ := {t : ℝ | 0 < φ t}
  have hE₀_open : IsOpen E₀ := isOpen_lt continuous_const φ.contDiff.continuous
  have hE₀_ne : E₀.Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
    have h0 : ∀ t : ℝ, φ t = 0 := fun t ↦ by
      have hle : φ t ≤ 0 := not_lt.mp fun hlt ↦ by
        have : t ∈ E₀ := hlt; rw [hemp] at this; exact this
      exact le_antisymm hle (LeftSupported.causalMollifier_nonneg 0 t)
    have hint := LeftSupported.causalMollifier_integral 0
    have hint0 : ∫ x : ℝ, φ x = 0 := by simp [h0]
    exact zero_ne_one (hint0.symm.trans hint)
  have hf₀_apply : ∀ x : ℝ, f₀ x = (φ x : ℂ) := fun x ↦ causalMollifierContDiff_apply k x
  refine ⟨f₀, fun x ↦ Complex.le_def.mpr
      ⟨by rw [hf₀_apply, Complex.ofReal_re]; exact LeftSupported.causalMollifier_nonneg 0 x,
       by rw [hf₀_apply, Complex.ofReal_im, Complex.zero_im]⟩,
    E₀, hE₀_open.measurableSet, hE₀_open.measure_ne_zero volume hE₀_ne,
    fun t ht ↦ Complex.lt_def.mpr
      ⟨by rw [hf₀_apply, Complex.ofReal_re]; exact ht,
       by rw [hf₀_apply, Complex.ofReal_im, Complex.zero_im]⟩,
    fun x hx ↦ ?_⟩
  have hxφ : 0 < φ x := hx
  have hφ_le0 : ∀ y ≤ (0 : ℝ), φ y = 0 := fun y hy ↦ by
    rcases lt_or_eq_of_le hy with hy_lt | rfl
    · exact image_eq_zero_of_notMem_tsupport fun hm ↦
        not_le_of_gt hy_lt (LeftSupported.tsupport_causalMollifier_subset 0 hm).1
    · have hlim : Tendsto (fun t : ℝ ↦ φ t) (𝓝[<] 0) (𝓝 (φ 0)) :=
        φ.contDiff.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hz_ioo : ∀ t ∈ Iio (0 : ℝ), (0 : ℝ) = φ t := fun t ht ↦
        (image_eq_zero_of_notMem_tsupport fun hm ↦
          not_le_of_gt ht (LeftSupported.tsupport_causalMollifier_subset 0 hm).1).symm
      exact tendsto_nhds_unique hlim
        (tendsto_const_nhds.congr' (Eventually.mono self_mem_nhdsWithin hz_ioo))
  have hx_pos : 0 < x := by
    by_contra hle
    linarith [hφ_le0 x (not_lt.mp hle), hxφ]
  have hnn := rlNegInftyContDiff_nonneg k hα f₀
    (fun z ↦ Complex.le_def.mpr
      ⟨by rw [hf₀_apply, Complex.ofReal_re]; exact LeftSupported.causalMollifier_nonneg 0 z,
       by rw [hf₀_apply, Complex.ofReal_im, Complex.zero_im]⟩) x
  refine lt_of_le_of_ne hnn fun heq ↦ ?_
  rw [rlNegInftyContDiff_apply,
    rlIntegralNegInfty_eq_rlIntegralZero_of_support_subset_Ici α (fun y hy ↦ by
      rw [hf₀_apply, hφ_le0 y hy, Complex.ofReal_zero]),
    rlIntegralZero_eq_setIntegral_Ioo α f₀ hx_pos.le] at heq
  have hint_prod : IntegrableOn (fun y : ℝ ↦ (((x - y) ^ (α - 1) : ℝ) : ℂ) * f₀ y)
      (Ioo 0 x) volume := by
    have hpre : (Homeomorph.subLeft x) ⁻¹' Icc 0 x = Icc 0 x := by
      ext y; simp only [mem_preimage, Homeomorph.subLeft_apply, mem_Icc]
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    have hk_sub : IntegrableOn (fun y : ℝ ↦ (Real.Gamma α : ℂ) * rlKernel α (x - y))
        (Icc 0 x) volume := by
      rw [← hpre]
      exact (((Measure.measurePreserving_sub_left volume x).integrableOn_comp_preimage
        (Homeomorph.subLeft x).measurableEmbedding).mpr
          (integrableOn_rlKernel_Icc hα hx_pos.le)).const_mul (Real.Gamma α : ℂ)
    exact IntegrableOn.congr_fun
      ((IntegrableOn.continuousOn_mul f₀.contDiff.continuous.continuousOn hk_sub
        isCompact_Icc).mono_set Ioo_subset_Icc_self)
      (fun y hy ↦ by
        rw [mul_comm (f₀ y), rlKernel_of_pos (sub_pos.mpr hy.2), Complex.ofReal_div,
          mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hα).ne')])
      measurableSet_Ioo
  have hint_real : IntegrableOn (fun y : ℝ ↦ (x - y) ^ (α - 1) * φ y) (Ioo 0 x) volume :=
    IntegrableOn.congr_fun (Complex.reCLM.integrable_comp hint_prod)
      (fun y _ ↦ by
        simp only [Complex.reCLM_apply, hf₀_apply, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero])
      measurableSet_Ioo
  have hre_zero : ∫ y in Ioo 0 x, (x - y) ^ (α - 1) * φ y = 0 := by
    have h0 : (∫ y in Ioo 0 x, (((x - y) ^ (α - 1) : ℝ) : ℂ) * f₀ y) = 0 := by
      have hmul := congrArg ((Real.Gamma α : ℂ) * ·) heq.symm
      rw [mul_zero, ← mul_assoc,
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hα).ne'), one_mul]
        at hmul
      exact hmul
    have hr := congrArg Complex.re h0
    rw [Complex.zero_re, ← Complex.reCLM_apply,
      (Complex.reCLM.integral_comp_comm hint_prod).symm] at hr
    refine (integral_congr_ae (Eventually.of_forall fun y ↦ ?_)).symm.trans hr
    simp only [Complex.reCLM_apply, hf₀_apply, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
  have hae_zero : (fun y : ℝ ↦ (x - y) ^ (α - 1) * φ y) =ᵐ[volume.restrict (Ioo 0 x)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioo fun y hy ↦
        mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hy.2.le) _)
          (LeftSupported.causalMollifier_nonneg 0 y))
      hint_real).mp hre_zero
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp φ.contDiff.continuous.continuousAt (φ x / 2)
    (half_pos hxφ)
  let δ' := min (δ / 2) (x / 2)
  have hδ'_pos : 0 < δ' := lt_min (half_pos hδ) (half_pos hx_pos)
  have hsub_ioo : Ioo (x - δ') x ⊆ Ioo 0 x := fun y hy ↦
    ⟨by linarith [hy.1, min_le_right (δ / 2) (x / 2)], hy.2⟩
  have hsub_null : Ioo (x - δ') x ⊆ {y : ℝ | y ∈ Ioo 0 x ∧ (x - y) ^ (α - 1) * φ y ≠ 0} := by
    intro y hy; refine ⟨hsub_ioo hy, mul_ne_zero ?_ ?_⟩
    · exact (Real.rpow_pos_of_pos (sub_pos.mpr hy.2) _).ne'
    · have hdist : dist y x < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hy.2), neg_sub]
        linarith [hy.1, min_le_left (δ / 2) (x / 2)]
      have hφy : φ x / 2 < φ y := by
        have h1 := abs_lt.mp (by simpa [Real.dist_eq] using hball hdist)
        linarith
      linarith
  have hv_pos : volume (Ioo (x - δ') x) ≠ 0 :=
    isOpen_Ioo.measure_ne_zero volume ⟨x - δ' / 2, by constructor <;> linarith⟩
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at hae_zero
  have hae_null : volume {y : ℝ | y ∈ Ioo 0 x ∧ (x - y) ^ (α - 1) * φ y ≠ 0} = 0 := by
    have h1 := ae_iff.mp hae_zero
    simp only [not_imp] at h1
    exact h1
  exact hv_pos (measure_mono_null hsub_null hae_null)

private theorem eq_rlNegInftyContDiff_of_unit_frac (k : ℕ)
    (J : ℝ → LeftSupportedContDiff k →L[ℂ] LeftSupportedContDiff k)
    (hsemi : ∀ {α β : ℝ}, 0 < α → 0 < β → J α ∘L J β = J (α + β))
    (hcont : ∃ τ : TopologicalSpace (LeftSupportedContDiff k →L[ℂ] LeftSupportedContDiff k),
      @T2Space _ τ ∧ ContinuousLinearMap.topologicalSpace ≤ τ ∧
        @ContinuousOn ℝ (LeftSupportedContDiff k →L[ℂ] LeftSupportedContDiff k) _ τ J (Ioi 0))
    (hunit_frac : ∀ (m : ℕ) (hm : 1 ≤ m),
      J (1 / (m : ℝ)) =
        rlNegInftyContDiff k (1 / (m : ℝ)) (one_div_pos.mpr (Nat.cast_pos.mpr hm)))
    {α : ℝ} (hα : 0 < α) : J α = rlNegInftyContDiff k α hα := by
  have hrat : ∀ (q : ℚ) (hq : 0 < q),
      J (q : ℝ) = rlNegInftyContDiff k (q : ℝ) (Rat.cast_pos.mpr hq) := by
    intro q hq
    have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq
    let n : ℕ := q.num.natAbs; let m : ℕ := q.den
    have hn_pos : 0 < n := Int.natAbs_pos.mpr hnum_pos.ne'
    have hn_cast : (n : ℝ) = (q.num : ℝ) := by
      dsimp [n]; rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum_pos.le]
    have hm_pos : 0 < m := q.den_pos
    have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have h1m : 0 < 1 / (m : ℝ) := one_div_pos.mpr hmR
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
    have hstep : J (((j + 1 : ℕ) : ℝ) * (1 / (m : ℝ))) =
        rlNegInftyContDiff k (((j + 1 : ℕ) : ℝ) * (1 / (m : ℝ))) (by positivity) := by
      rw [← semigroup_clm_pow hsemi j h1m, hunit_frac m (by omega),
        rlNegInftyContDiff_pow k h1m (Nat.succ_pos j)]
    have hk_eq : (q : ℝ) = ((j + 1 : ℕ) : ℝ) * (1 / (m : ℝ)) := by
      rw [Rat.cast_def, ← hn_cast, div_eq_mul_one_div, hj]
    simp only [hk_eq] at hstep ⊢; exact hstep
  obtain ⟨τ, hT2, hle, hcontJ⟩ := hcont
  have heq := eq_of_continuousOn_Ioi_of_eq_rat_lp
    (t₀ := ContinuousLinearMap.topologicalSpace) τ hT2 hle hcontJ
    (continuousOn_rlNegInftyContDiff k)
    (fun q hq ↦ by have hq' : 0 < (q : ℝ) := Rat.cast_pos.mpr hq; split_ifs; exact hrat q hq) hα
  split_ifs at heq; exact heq

/-- **Uniqueness on $C^k_+(\mathbb{R})$ ($k \in \mathbb{N}$, `\label{Thm:Lploc}`)** with weak
positivity (`(iii*)`). -/
theorem unique_fractional_integral_contDiff_of_weakPositivity (k : ℕ)
    (J : ℝ → LeftSupportedContDiff k →L[ℂ] LeftSupportedContDiff k)
    (h1 : J 1 = rlNegInftyContDiff k 1 zero_lt_one)
    (hsemi : ∀ {α β : ℝ}, 0 < α → 0 < β → J α ∘L J β = J (α + β))
    (hpos : ∀ {α : ℝ}, 0 < α →
      ∃ f : LeftSupportedContDiff k,
        (∀ x : ℝ, (0 : ℂ) ≤ f x) ∧
        ∃ E₀ : Set ℝ, MeasurableSet E₀ ∧ volume E₀ ≠ 0 ∧
          (∀ t ∈ E₀, (0 : ℂ) < f t) ∧
          (∀ t ∈ E₀, (0 : ℂ) < J α f t))
    (hcont : ∃ τ : TopologicalSpace (LeftSupportedContDiff k →L[ℂ] LeftSupportedContDiff k),
      @T2Space _ τ ∧ ContinuousLinearMap.topologicalSpace ≤ τ ∧
        @ContinuousOn ℝ (LeftSupportedContDiff k →L[ℂ] LeftSupportedContDiff k) _ τ J (Ioi 0))
    (hshift : ∀ {α τ : ℝ}, 0 < α →
      J α ∘L shiftContDiff k τ = shiftContDiff k τ ∘L J α) :
    ∀ {α : ℝ} (hα : 0 < α), J α = rlNegInftyContDiff k α hα := by
  refine eq_rlNegInftyContDiff_of_unit_frac k J hsemi hcont fun m hm ↦ ?_
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h1m : 0 < 1 / (m : ℝ) := one_div_pos.mpr hmR
  have hJm : (J (1 / (m : ℝ))) ^ m = rlNegInftyContDiff k 1 zero_lt_one := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [semigroup_clm_pow hsemi j h1m, mul_one_div_cancel hmR.ne', h1]
  obtain ⟨η, hηm, hJ_eq⟩ :=
    eq_smul_rlNegInftyContDiff_one_div_of_pow_eq k hm (fun τ ↦ hshift h1m) hJm
  obtain ⟨f, hf_nn, E₀, _, hE₀_vol, _, hJf_pos⟩ := hpos h1m
  have hE₀_ne : E₀.Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp; simp [hemp] at hE₀_vol
  obtain ⟨t, htE₀⟩ := hE₀_ne
  have htrl_nn : (0 : ℂ) ≤ rlNegInftyContDiff k (1 / (m : ℝ)) h1m f t :=
    rlNegInftyContDiff_nonneg k h1m f hf_nn t
  have ht_eq : J (1 / (m : ℝ)) f t = η * rlNegInftyContDiff k (1 / (m : ℝ)) h1m f t := by
    rw [hJ_eq, smul_apply, LeftSupportedContDiff.smul_apply]
  have htJ : (0 : ℂ) < J (1 / (m : ℝ)) f t := hJf_pos t htE₀
  have htrl_ne : rlNegInftyContDiff k (1 / (m : ℝ)) h1m f t ≠ 0 := by
    intro h0; rw [h0, mul_zero] at ht_eq; rw [ht_eq] at htJ; exact lt_irrefl _ htJ
  have htrl_pos : (0 : ℂ) < rlNegInftyContDiff k (1 / (m : ℝ)) h1m f t :=
    lt_of_le_of_ne htrl_nn htrl_ne.symm
  rw [hJ_eq, eq_one_of_pow_eq_one_of_pos_smul hm hηm htJ htrl_pos ht_eq, one_smul]

/-- **Uniqueness on $C^k_+(\mathbb{R})$ ($k \in \mathbb{N}$, `\label{Thm:Lploc}`)** with full
positivity `(iii)`. -/
theorem unique_fractional_integral_contDiff (k : ℕ)
    (J : ℝ → LeftSupportedContDiff k →L[ℂ] LeftSupportedContDiff k)
    (h1 : J 1 = rlNegInftyContDiff k 1 zero_lt_one)
    (hsemi : ∀ {α β : ℝ}, 0 < α → 0 < β → J α ∘L J β = J (α + β))
    (hpos : ∀ {α : ℝ}, 0 < α → ∀ f : LeftSupportedContDiff k,
      (∀ x : ℝ, (0 : ℂ) ≤ f x) → ∀ x : ℝ, (0 : ℂ) ≤ J α f x)
    (hcont : ∃ τ : TopologicalSpace (LeftSupportedContDiff k →L[ℂ] LeftSupportedContDiff k),
      @T2Space _ τ ∧ ContinuousLinearMap.topologicalSpace ≤ τ ∧
        @ContinuousOn ℝ (LeftSupportedContDiff k →L[ℂ] LeftSupportedContDiff k) _ τ J (Ioi 0))
    (hshift : ∀ {α τ : ℝ}, 0 < α →
      J α ∘L shiftContDiff k τ = shiftContDiff k τ ∘L J α) :
    ∀ {α : ℝ} (hα : 0 < α), J α = rlNegInftyContDiff k α hα := by
  refine eq_rlNegInftyContDiff_of_unit_frac k J hsemi hcont fun m hm ↦ ?_
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h1m : 0 < 1 / (m : ℝ) := one_div_pos.mpr hmR
  have hJm : (J (1 / (m : ℝ))) ^ m = rlNegInftyContDiff k 1 zero_lt_one := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [semigroup_clm_pow hsemi j h1m, mul_one_div_cancel hmR.ne', h1]
  obtain ⟨η, hηm, hJ_eq⟩ :=
    eq_smul_rlNegInftyContDiff_one_div_of_pow_eq k hm (fun τ ↦ hshift h1m) hJm
  obtain ⟨f₀, hf₀_nn, E₀, _, hE₀_vol, _, hrl_pos⟩ := rlNegInftyContDiff_weakPositivity k h1m
  have hE₀_ne : E₀.Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp; simp [hemp] at hE₀_vol
  obtain ⟨t, htE₀⟩ := hE₀_ne
  have hJ_nn : (0 : ℂ) ≤ J (1 / (m : ℝ)) f₀ t := hpos h1m f₀ hf₀_nn t
  have ht_eq : J (1 / (m : ℝ)) f₀ t = η * rlNegInftyContDiff k (1 / (m : ℝ)) h1m f₀ t := by
    rw [hJ_eq, smul_apply, LeftSupportedContDiff.smul_apply]
  have hη_ne : η ≠ 0 := by intro h0; rw [h0, zero_pow (by omega)] at hηm; exact zero_ne_one hηm
  have htJ : (0 : ℂ) < J (1 / (m : ℝ)) f₀ t :=
    lt_of_le_of_ne hJ_nn (by rw [ht_eq, ne_comm]; exact mul_ne_zero hη_ne (hrl_pos t htE₀).ne')
  rw [hJ_eq, eq_one_of_pow_eq_one_of_pos_smul hm hηm htJ (hrl_pos t htE₀) ht_eq, one_smul]

/-- Existence / non-vacuity for uniqueness on $C^k_+(\mathbb{R})$ ($k \in \mathbb{N}$,
`\label{Thm:Lploc}`). -/
theorem rlNegInftyContDiff_satisfies_axioms (k : ℕ) :
    let J : ℝ → LeftSupportedContDiff k →L[ℂ] LeftSupportedContDiff k :=
      fun α ↦ if hα : 0 < α then rlNegInftyContDiff k α hα else 0
    J 1 = rlNegInftyContDiff k 1 zero_lt_one ∧
      (∀ {α β : ℝ}, 0 < α → 0 < β → J α ∘L J β = J (α + β)) ∧
      (∀ {α : ℝ}, 0 < α → ∀ f : LeftSupportedContDiff k,
        (∀ x : ℝ, (0 : ℂ) ≤ f x) → ∀ x : ℝ, (0 : ℂ) ≤ J α f x) ∧
      (∃ τ : TopologicalSpace (LeftSupportedContDiff k →L[ℂ] LeftSupportedContDiff k),
        @T2Space _ τ ∧ ContinuousLinearMap.topologicalSpace ≤ τ ∧
          @ContinuousOn ℝ (LeftSupportedContDiff k →L[ℂ] LeftSupportedContDiff k) _ τ J (Ioi 0)) ∧
      (∀ {α τ : ℝ}, 0 < α →
        J α ∘L shiftContDiff k τ = shiftContDiff k τ ∘L J α) := by
  dsimp only
  refine ⟨dite_eq_left zero_lt_one, ?_, ?_, ?_, ?_⟩
  · intro α β hα hβ
    rw [dite_eq_left hα, dite_eq_left hβ, dite_eq_left (add_pos hα hβ), rlNegInftyContDiff_comp]
  · intro α hα f hf x
    rw [dite_eq_left hα]; exact rlNegInftyContDiff_nonneg k hα f hf x
  · exact ⟨inferInstance, inferInstance, le_rfl, continuousOn_rlNegInftyContDiff k⟩
  · intro α τ hα
    rw [dite_eq_left hα]; exact rlNegInftyContDiff_shift_comm k hα τ

end Papers.arxiv_2608_00021

end
