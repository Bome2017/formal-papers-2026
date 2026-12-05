module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiantian Zhou, Yutian Lei, "Reversed
   inequality of the Herbst-type and the related Euler-Lagrange system", arXiv:2607.05928,
   https://arxiv.org/abs/2607.05928. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2607.05928/README.md.
-/

public import Papers.arxiv_2607_05928.WeightedRearrangement

import PaperLib.MeasureTheory.Integral.FunkHeckeSlice
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Integral.Dilation
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Reversed Herbst Inequality on `ℝⁿ` (`n ≥ 1`)

Formalization of the reversed Herbst inequality on `ℝⁿ` (`n ≥ 1`) in both `ℝ≥0∞` Lebesgue and
real-valued Bochner integral forms, together with strict positivity and finiteness of the sharp
variational constant `reversedHerbstBestConstant n α p q'` and the `L^s` bounds for the 1D and
higher-dimensional multiplicative Haar convolution kernels, proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2607.05928».herbstOneKernel`,
  `Papers.«arxiv-2607.05928».herbst_one_kernel_norm_pos_and_lt_top`: the 1D multiplicative Haar
  convolution kernel `K₁(u) = |u|^{1/q} |u - 1|^{α/q' - 1}` and its `L^s` positivity/finiteness.
- `Papers.«arxiv-2607.05928».herbstAxialKernel`,
  `Papers.«arxiv-2607.05928».herbstAxialKernel_lt_top`,
  `Papers.«arxiv-2607.05928».herbst_higher_kernel_norm_pos_and_lt_top`: the Funk–Hecke axial
  kernel `I_α(ρ)` for `n ≥ 2` and `L^s((0, ∞), dr/r)` positivity/finiteness of `ρ^{n/q} I_α(ρ)`.
- `Papers.«arxiv-2607.05928».herbstPotential_norm_bound`: uniform lower bound
  `C * ‖h‖_{L^p(ℝⁿ)} ≤ ‖V_α(h)‖_{L^q(ℝⁿ)}` (`q = negConjugate q'`) for all `1 ≤ n`.
- `Papers.«arxiv-2607.05928».reversed_herbst_inequality_lintegral`,
  `Papers.«arxiv-2607.05928».reversed_herbst_inequality`: the reversed Herbst inequality on `ℝⁿ`
  (`n ≥ 1`) in `ℝ≥0∞` and Bochner integral forms.
- `Papers.«arxiv-2607.05928».reversedHerbstBestConstant_pos_and_lt_top`: strict positivity and
  finiteness `0 < C_{n,α,p,q'} < ⊤` of the sharp variational constant.

## Source correspondence

- `20246.tex` (`arXiv:2607.05928v1`):
  - Theorem 1.1 (`\label{Rth1}`, `L320-332`, proof `L594-755`):
    - Case 1 (`n = 1`, `L606-677`): `herbstOneKernel`, `herbst_one_kernel_norm_pos_and_lt_top`.
    - Case 2 (`n ≥ 2`, `L681-754`): `herbstAxialKernel`,
      `herbst_higher_kernel_norm_pos_and_lt_top`.
    - Main theorem & sharp constant (`\label{500}`, `\label{cc1}`):
      `herbstPotential_norm_bound`, `reversed_herbst_inequality_lintegral`,
      `reversed_herbst_inequality`, `reversedHerbstBestConstant_pos_and_lt_top`.

## Formalization notes

In Case 2 (`n ≥ 2`, `L681-754`) of the proof of Theorem 1.1 in
`20246.tex` (`arXiv:2607.05928v1`), the invocation of Lemma 2.2(i)
uses unweighted rearrangement `h^*`, which fails (see `WeightedRearrangement.lean`). Replacing
`h^*` by `weightedRearrangement n α q' h` (`h^*_w`) repairs the symmetrization step via
`repaired_weighted_riesz_rearrangement` and `signedLpNorm_le_weightedRearrangement`, while leaving
the radial Funk–Hecke / reversed-Young argument on `(0, ∞)` unchanged.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_05928

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### Part 1: Multiplicative Haar, interval-splitting, and critical exponent helpers -/

private def finOneToReal : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  invFun t := EuclideanSpace.single 0 t
  left_inv x := by ext i; fin_cases i; simp
  right_inv t := by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    rw [EuclideanSpace.norm_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]; rfl

private lemma ennreal_mul_rpow {x y : ℝ≥0∞} (hx0 : x ≠ 0) (hxt : x ≠ ⊤) (z : ℝ) :
    (x * y) ^ z = x ^ z * y ^ z := by simp [ENNReal.mul_rpow_eq_ite, hx0, hxt]

private lemma ennreal_rpow_lt_top_of_neg {x : ℝ≥0∞} {r : ℝ} (hr : r < 0) (hx : x ≠ 0) :
    x ^ r < ⊤ := by
  by_contra htop; rw [not_lt, top_le_iff, ENNReal.rpow_eq_top_iff] at htop
  rcases htop with ⟨h0, _⟩ | ⟨_, hpos⟩
  · exact hx h0
  · exact hr.not_gt hpos

private lemma lintegral_comp_neg_real (f : ℝ → ℝ≥0∞) : (∫⁻ x : ℝ, f (-x)) = ∫⁻ x : ℝ, f x := by
  simpa [Module.finrank_self] using Measure.lintegral_comp_smul (μ := (volume : Measure ℝ)) f
    (show (-1 : ℝ) ≠ 0 by norm_num)

private lemma setLIntegral_Ioo_split {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x in Ioo a c, f x = (∫⁻ x in Ioo a b, f x) + ∫⁻ x in Ioo b c, f x := by
  rw [setLIntegral_congr Ioo_ae_eq_Ioc, ← Set.Ioc_union_Ioc_eq_Ioc hab hbc,
    lintegral_union measurableSet_Ioc
      (Set.disjoint_left.2 fun _ (h1 : _ ∈ Ioc a b) (h2 : _ ∈ Ioc b c) ↦ h1.2.not_gt h2.1),
    setLIntegral_congr Ioo_ae_eq_Ioc.symm, setLIntegral_congr Ioo_ae_eq_Ioc.symm]

private lemma setLIntegral_Ioi_split {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x in Ioi a, f x = (∫⁻ x in Ioo a b, f x) + ∫⁻ x in Ioi b, f x := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi hab, lintegral_union measurableSet_Ioi
      (Set.disjoint_left.2 fun _ (h1 : _ ∈ Ioc a b) (h2 : _ ∈ Ioi b) ↦ h1.2.not_gt h2),
    setLIntegral_congr Ioo_ae_eq_Ioc.symm]

private lemma lintegral_haarPosReal {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ r, f r ∂haarPosReal = ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r⁻¹ * f r := by
  rw [haarPosReal_def, lintegral_withDensity_eq_lintegral_mul _
    (by fun_prop : Measurable fun r : ℝ ↦ ENNReal.ofReal r⁻¹) hf]; rfl

private lemma lintegral_haarNeZeroReal {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂haarNeZeroReal = ∫⁻ x in ({0} : Set ℝ)ᶜ, ENNReal.ofReal |x|⁻¹ * f x := by
  have hset : {x : ℝ | x ≠ 0} = ({0} : Set ℝ)ᶜ := by ext x; simp
  rw [haarNeZeroReal_def, hset, lintegral_withDensity_eq_lintegral_mul _
    (by fun_prop : Measurable fun x : ℝ ↦ ENNReal.ofReal |x|⁻¹) hf]; rfl

private lemma herbst_exponents_props {n : ℕ} (hn : 1 ≤ n) {α p q' : ℝ}
    (hp0 : 0 < p) (hq'0 : 0 < q') (hq'1 : q' < 1) (hα : (n : ℝ) < α)
    (hcri : IsReversedHerbstCritical n α p q') :
    let q := negConjugate q'
    let s := (1 / q + 1 - 1 / p)⁻¹
    q < 0 ∧ s < 0 ∧ 1 / q + 1 = 1 / p + 1 / s ∧ 0 < s / q ∧
      (n : ℝ) * s / q + (α / q' - (n : ℝ)) * s < 0 ∧
      α / q' + (n : ℝ) / q = -(α / q') + (n : ℝ) / p := by
  intro q s
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hq_neg : q < 0 := negConjugate_neg hq'0 hq'1
  have hqq' : 1 / q + 1 / q' = 1 := one_div_negConjugate_add q'
  have hcri' := (isReversedHerbstCritical_iff n α p q').1 hcri
  have h1q : 1 / q = 1 - 1 / q' := by linarith
  have h2α_gt : 2 < 2 * α / (q' * (n : ℝ)) := by
    rw [lt_div_iff₀ (mul_pos hq'0 hn_pos)]; nlinarith
  have hs_neg : s < 0 := inv_lt_zero.2 (by linarith)
  have hpqs : 1 / q + 1 = 1 / p + 1 / s := by
    change 1 / q + 1 = 1 / p + 1 / (1 / q + 1 - 1 / p)⁻¹; rw [one_div (_⁻¹), inv_inv]; ring
  have hinf_exp : (n : ℝ) * s / q + (α / q' - (n : ℝ)) * s < 0 := by
    have hfac : (n : ℝ) * s / q + (α / q' - (n : ℝ)) * s = s * ((α - (n : ℝ)) / q') := by
      rw [show (n : ℝ) * s / q = (n : ℝ) * s * (1 - 1 / q') by
        rw [div_eq_mul_inv, ← one_div, h1q]]
      field_simp [hq'0.ne']; ring
    rw [hfac]; exact mul_neg_of_neg_of_pos hs_neg (div_pos (sub_pos.2 hα) hq'0)
  have hscale : α / q' + (n : ℝ) / q = -(α / q') + (n : ℝ) / p := by
    have hmul : (n : ℝ) / p + (n : ℝ) / q' - 2 * α / q' = (n : ℝ) := by
      calc (n : ℝ) / p + (n : ℝ) / q' - 2 * α / q'
          = (n : ℝ) * (1 / p + 1 / q' - 2 * α / (q' * (n : ℝ))) := by
              field_simp [hp0.ne', hq'0.ne', hn_pos.ne']
        _ = (n : ℝ) := by rw [hcri', mul_one]
    have hnq : (n : ℝ) / q = (n : ℝ) - (n : ℝ) / q' := by
      calc (n : ℝ) / q = (n : ℝ) * (1 / q) := by ring
        _ = (n : ℝ) - (n : ℝ) / q' := by rw [h1q]; ring
    linarith [show 2 * α / q' = α / q' + α / q' by ring]
  exact ⟨hq_neg, hs_neg, hpqs, div_pos_of_neg_of_neg hs_neg hq_neg, hinf_exp, hscale⟩

private lemma lintegral_ofReal_rpow_Ioo_shift {a b s : ℝ} (hab : a ≤ b) (hs : -1 < s) :
    ∫⁻ t in Ioo a b, ENNReal.ofReal ((t - a) ^ s) =
      ENNReal.ofReal ((b - a) ^ (s + 1) / (s + 1)) := by
  rw [← lintegral_indicator measurableSet_Ioo,
    ← (measurePreserving_add_right volume a).lintegral_comp_emb
      (Homeomorph.addRight a).measurableEmbedding]
  have hcongr : (fun t : ℝ ↦
      (Ioo a b).indicator (fun u ↦ ENNReal.ofReal ((u - a) ^ s)) (t + a)) =
      (Ioo 0 (b - a)).indicator (fun t ↦ ENNReal.ofReal (t ^ s)) := by
    ext t; by_cases ht : t ∈ Ioo 0 (b - a)
    · simp [ht, show t + a ∈ Ioo a b from ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    · simp [ht, show t + a ∉ Ioo a b from fun h ↦ ht ⟨by linarith [h.1], by linarith [h.2]⟩]
  rw [hcongr, lintegral_indicator measurableSet_Ioo,
    TauCeti.lintegral_ofReal_rpow_Ioo hs (sub_nonneg.2 hab)]

private lemma lintegral_ofReal_rpow_Ioo_sub_left {a b s : ℝ} (hab : a ≤ b) (hs : -1 < s) :
    ∫⁻ t in Ioo a b, ENNReal.ofReal ((b - t) ^ s) =
      ENNReal.ofReal ((b - a) ^ (s + 1) / (s + 1)) := by
  rw [← lintegral_indicator measurableSet_Ioo,
    ← (measurePreserving_add_right volume b).lintegral_comp_emb
      (Homeomorph.addRight b).measurableEmbedding, ← lintegral_comp_neg_real _]
  have hcongr : (fun t : ℝ ↦
      (Ioo a b).indicator (fun u ↦ ENNReal.ofReal ((b - u) ^ s)) (-t + b)) =
      (Ioo 0 (b - a)).indicator (fun t ↦ ENNReal.ofReal (t ^ s)) := by
    ext t; by_cases ht : t ∈ Ioo 0 (b - a)
    · simp [ht, show -t + b ∈ Ioo a b from ⟨by linarith [ht.2], by linarith [ht.1]⟩,
        show b - (-t + b) = t by ring]
    · simp [ht, show -t + b ∉ Ioo a b from fun h ↦ ht ⟨by linarith [h.2], by linarith [h.1]⟩]
  rw [hcongr, lintegral_indicator measurableSet_Ioo,
    TauCeti.lintegral_ofReal_rpow_Ioo hs (sub_nonneg.2 hab)]

/-! ### Part 2: One-dimensional reversed Herbst inequality (`n = 1`) -/

/-- The 1D convolution kernel `K₁(u) = |u|^{1/q} * |u - 1|^{α/q' - 1}` for the `n = 1` reversed
Herbst inequality on `(ℝ \ {0}, |x|⁻¹ dx)`. -/
def herbstOneKernel (α q' u : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (|u| ^ (1 / negConjugate q') * |u - 1| ^ (α / q' - 1))

/-- Definitional unfolding of `herbstOneKernel`. -/
theorem herbstOneKernel_def (α q' : ℝ) :
    herbstOneKernel α q' =
      fun u ↦ ENNReal.ofReal (|u| ^ (1 / negConjugate q') * |u - 1| ^ (α / q' - 1)) := by rfl

/-- Pointwise evaluation of `herbstOneKernel`. -/
@[simp]
theorem herbstOneKernel_apply (α q' u : ℝ) :
    herbstOneKernel α q' u =
      ENNReal.ofReal (|u| ^ (1 / negConjugate q') * |u - 1| ^ (α / q' - 1)) := by rfl

/-- Measurability of `herbstOneKernel`. -/
theorem measurable_herbstOneKernel (α q' : ℝ) : Measurable (herbstOneKernel α q') := by
  rw [herbstOneKernel_def]
  exact ENNReal.measurable_ofReal.comp
    (((continuous_abs.measurable).pow_const _).mul
      (((continuous_id.sub continuous_const).abs.measurable).pow_const _))

/-- Positivity and finiteness of `‖herbstOneKernel α q'‖_{L^s(ℝ \ {0}, |x|⁻¹ dx)}` for `n = 1`. -/
theorem herbst_one_kernel_norm_pos_and_lt_top {α p q' : ℝ}
    (hp0 : 0 < p) (hq'0 : 0 < q') (hq'1 : q' < 1) (hα : (1 : ℝ) < α)
    (hcri : IsReversedHerbstCritical 1 α p q') :
    let q := negConjugate q'
    let s := (1 / q + 1 - 1 / p)⁻¹
    0 < signedLpNorm (herbstOneKernel α q') s haarNeZeroReal ∧
      signedLpNorm (herbstOneKernel α q') s haarNeZeroReal < ⊤ := by
  intro q s
  have hα' : ((1 : ℕ) : ℝ) < α := by simpa using hα
  obtain ⟨hq_neg, hs_neg, _, hsq_pos, hinf_exp, _⟩ :=
    herbst_exponents_props le_rfl hp0 hq'0 hq'1 hα' hcri
  simp only [Nat.cast_one, one_mul] at hinf_exp
  have hγ_pos : 0 < α / q' - 1 := by simpa using alpha_div_q'_sub_n_pos (n := 1) hq'0 hq'1 hα'
  have hγs_neg : (α / q' - 1) * s < 0 := mul_neg_of_pos_of_neg hγ_pos hs_neg
  have hγs_gt : -1 < (α / q' - 1) * s := by
    have hcri' := (isReversedHerbstCritical_iff 1 α p q').1 hcri
    simp only [Nat.cast_one, mul_one] at hcri'
    have hqq' : 1 / q + 1 / q' = 1 := one_div_negConjugate_add q'
    have h1s : 1 / s = 1 - 2 * α / q' := by
      change 1 / (1 / q + 1 - 1 / p)⁻¹ = 1 - 2 * α / q'
      rw [one_div (_⁻¹), inv_inv]; linarith
    have hprod : 1 + (α / q' - 1) * s = s * (-α / q') := by
      calc 1 + (α / q' - 1) * s = s * (1 / s) + (α / q' - 1) * s := by
            rw [mul_one_div_cancel hs_neg.ne]
        _ = s * (1 / s + α / q' - 1) := by ring
        _ = s * (-α / q') := by rw [h1s]; ring
    have hpos : 0 < s * (-α / q') := mul_pos_of_neg_of_neg hs_neg
      (div_neg_of_neg_of_pos (neg_lt_zero.2 (zero_lt_one.trans hα)) hq'0)
    linarith
  let F : ℝ → ℝ := fun u ↦ |u| ^ (s / q - 1) * |u - 1| ^ ((α / q' - 1) * s)
  have hK_int : (∫⁻ u, herbstOneKernel α q' u ^ s ∂haarNeZeroReal) =
      ∫⁻ u in ({0} : Set ℝ)ᶜ, ENNReal.ofReal (F u) := by
    rw [lintegral_haarNeZeroReal ((measurable_herbstOneKernel α q').pow_const s)]
    refine setLIntegral_congr_fun_ae (measurableSet_singleton (0 : ℝ)).compl ?_
    filter_upwards [(volume : Measure ℝ).ae_ne 1] with u hu1 hu0
    have hu_abs : 0 < |u| := abs_pos.2 (by simpa using hu0)
    have hu1_abs : 0 < |u - 1| := abs_pos.2 (sub_ne_zero.2 hu1)
    dsimp only [F]; rw [herbstOneKernel_apply]
    rw [ENNReal.ofReal_rpow_of_pos (mul_pos (Real.rpow_pos_of_pos hu_abs _)
        (Real.rpow_pos_of_pos hu1_abs _)),
      Real.mul_rpow (Real.rpow_nonneg hu_abs.le _) (Real.rpow_nonneg hu1_abs.le _),
      ← Real.rpow_mul hu_abs.le, ← Real.rpow_mul hu1_abs.le,
      ← ENNReal.ofReal_mul (inv_nonneg.2 hu_abs.le)]
    congr 1
    calc |u|⁻¹ * (|u| ^ (1 / q * s) * |u - 1| ^ ((α / q' - 1) * s))
        = (|u| ^ (-1 : ℝ) * |u| ^ (1 / q * s)) * |u - 1| ^ ((α / q' - 1) * s) := by
          rw [Real.rpow_neg_one]; ring
      _ = |u| ^ (s / q - 1) * |u - 1| ^ ((α / q' - 1) * s) := by
          rw [← Real.rpow_add hu_abs]; congr 2; ring
  have hpos_int : 0 < ∫⁻ u, herbstOneKernel α q' u ^ s ∂haarNeZeroReal := by
    rw [hK_int]
    refine lt_of_lt_of_le ?_ (lintegral_mono_set (fun u (hu : u ∈ Ioo (2 : ℝ) 3) ↦ by
      simp only [mem_compl_iff, mem_singleton_iff]; linarith [hu.1]))
    refine lt_of_lt_of_le ?_ (setLIntegral_mono' measurableSet_Ioo fun u hu ↦
      ENNReal.ofReal_le_ofReal (show min (2 ^ (s / q - 1)) (3 ^ (s / q - 1)) *
          (2 : ℝ) ^ ((α / q' - 1) * s) ≤ F u by
        dsimp only [F]
        rw [abs_of_pos (by linarith [hu.1]), abs_of_pos (by linarith [hu.1])]
        have h1 : min (2 ^ (s / q - 1)) (3 ^ (s / q - 1)) ≤ u ^ (s / q - 1) := by
          rcases le_total 0 (s / q - 1) with he | he
          · exact (min_le_left _ _).trans (Real.rpow_le_rpow (by norm_num) hu.1.le he)
          · exact (min_le_right _ _).trans
              (Real.rpow_le_rpow_of_nonpos (by linarith [hu.1]) hu.2.le he)
        exact mul_le_mul h1
          (Real.rpow_le_rpow_of_nonpos (by linarith [hu.1]) (by linarith [hu.2]) hγs_neg.le)
          (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by linarith [hu.1]) _)))
    rw [setLIntegral_const, Real.volume_Ioo]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (mul_pos (lt_min
      (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (by norm_num) _))
      (Real.rpow_pos_of_pos (by norm_num) _))).ne' (by norm_num)
  have hfin_int : (∫⁻ u, herbstOneKernel α q' u ^ s ∂haarNeZeroReal) < ⊤ := by
    rw [hK_int]
    have hsplit_zero : ({0} : Set ℝ)ᶜ = Iio 0 ∪ Ioi 0 := by
      ext u; simp only [mem_compl_iff, mem_singleton_iff, mem_union, mem_Iio, mem_Ioi]
      exact ne_iff_lt_or_gt
    have hneg_side : (∫⁻ u in Iio (0 : ℝ), ENNReal.ofReal (F u)) < ⊤ := by
      have heq : (∫⁻ u in Iio (0 : ℝ), ENNReal.ofReal (F u)) =
          ∫⁻ r in Ioi (0 : ℝ),
            ENNReal.ofReal (r ^ (s / q - 1) * (r + 1) ^ ((α / q' - 1) * s)) := by
        rw [← lintegral_indicator measurableSet_Iio,
          ← lintegral_comp_neg_real ((Iio (0 : ℝ)).indicator fun u ↦ ENNReal.ofReal (F u))]
        have hcongr : (fun r : ℝ ↦ (Iio (0 : ℝ)).indicator (fun u ↦ ENNReal.ofReal (F u)) (-r)) =
            (Ioi (0 : ℝ)).indicator
              (fun r ↦ ENNReal.ofReal (r ^ (s / q - 1) * (r + 1) ^ ((α / q' - 1) * s))) := by
          ext r; by_cases hr : 0 < r
          · simp only [hr, mem_Ioi, Set.indicator_of_mem,
              show -r ∈ Iio (0 : ℝ) from neg_lt_zero.2 hr, F]
            rw [abs_neg, abs_of_pos hr, show -r - 1 = -(r + 1) by ring, abs_neg,
              abs_of_pos (by linarith)]
          · simp [hr, show -r ∉ Iio (0 : ℝ) by simp [hr]]
        rw [hcongr, lintegral_indicator measurableSet_Ioi]
      rw [heq, setLIntegral_Ioi_split zero_le_one]
      refine ENNReal.add_lt_top.2 ⟨?_, ?_⟩
      · refine (setLIntegral_mono' measurableSet_Ioo fun r hr ↦ ENNReal.ofReal_le_ofReal
          (mul_le_of_le_one_right (Real.rpow_nonneg hr.1.le _) (by
            simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith [hr.1])
              hγs_neg.le))).trans_lt ?_
        rw [TauCeti.lintegral_ofReal_rpow_Ioo (by linarith : -1 < s / q - 1) zero_le_one]
        exact ENNReal.ofReal_lt_top
      · refine (setLIntegral_mono'
          (g := fun r ↦ ENNReal.ofReal (r ^ (s / q + (α / q' - 1) * s - 1))) measurableSet_Ioi
          fun r (hr : 1 < r) ↦ ENNReal.ofReal_le_ofReal ?_).trans_lt ?_
        · calc r ^ (s / q - 1) * (r + 1) ^ ((α / q' - 1) * s)
              ≤ r ^ (s / q - 1) * r ^ ((α / q' - 1) * s) :=
                mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans hr)
                  (by linarith) hγs_neg.le) (Real.rpow_nonneg (zero_lt_one.trans hr).le _)
            _ = r ^ (s / q + (α / q' - 1) * s - 1) := by
                rw [← Real.rpow_add (zero_lt_one.trans hr)]; ring_nf
        · rw [TauCeti.lintegral_ofReal_rpow_Ioi_of_lt (by linarith) zero_lt_one]
          exact ENNReal.ofReal_lt_top
    have hpos_side : (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (F r)) < ⊤ := by
      rw [setLIntegral_Ioi_split (by norm_num : (0 : ℝ) ≤ 1 / 2),
        setLIntegral_Ioi_split (by norm_num : (1 / 2 : ℝ) ≤ 1),
        setLIntegral_Ioi_split (by norm_num : (1 : ℝ) ≤ 3 / 2)]
      refine ENNReal.add_lt_top.2 ⟨?_, ENNReal.add_lt_top.2 ⟨?_, ENNReal.add_lt_top.2 ⟨?_, ?_⟩⟩⟩
      · refine (setLIntegral_mono' (g := fun r ↦ ENNReal.ofReal
            ((1 / 2 : ℝ) ^ ((α / q' - 1) * s) * r ^ (s / q - 1))) measurableSet_Ioo
          fun r hr ↦ ENNReal.ofReal_le_ofReal ?_).trans_lt ?_
        · dsimp only [F]; rw [abs_of_pos hr.1, abs_of_neg (by linarith [hr.2]), neg_sub, mul_comm]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [hr.2]) hγs_neg.le)
            (Real.rpow_nonneg hr.1.le _)
        · simp_rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) _)]
          rw [lintegral_const_mul _ (by fun_prop),
            TauCeti.lintegral_ofReal_rpow_Ioo (by linarith) (by norm_num)]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
      · let C₂ : ℝ := max ((1 / 2 : ℝ) ^ (s / q - 1)) (1 ^ (s / q - 1))
        refine (setLIntegral_mono'
          (g := fun r ↦ ENNReal.ofReal (C₂ * (1 - r) ^ ((α / q' - 1) * s)))
          measurableSet_Ioo fun r hr ↦ ENNReal.ofReal_le_ofReal ?_).trans_lt ?_
        · dsimp only [F]
          rw [abs_of_pos (by linarith [hr.1]), abs_of_neg (by linarith [hr.2]), neg_sub]
          have h1 : r ^ (s / q - 1) ≤ C₂ := by
            rcases le_total 0 (s / q - 1) with he | he
            · exact (Real.rpow_le_rpow (by linarith [hr.1]) hr.2.le he).trans (le_max_right _ _)
            · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) hr.1.le he).trans (le_max_left _ _)
          exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (by linarith [hr.2]) _)
        · dsimp only [C₂]
          simp_rw [ENNReal.ofReal_mul (le_max_of_le_right (Real.rpow_nonneg zero_le_one _))]
          rw [lintegral_const_mul _ (by fun_prop),
            lintegral_ofReal_rpow_Ioo_sub_left (by norm_num : (1 / 2 : ℝ) ≤ 1) hγs_gt]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
      · let C₃ : ℝ := max (1 ^ (s / q - 1)) ((3 / 2 : ℝ) ^ (s / q - 1))
        refine (setLIntegral_mono'
          (g := fun r ↦ ENNReal.ofReal (C₃ * (r - 1) ^ ((α / q' - 1) * s)))
          measurableSet_Ioo fun r hr ↦ ENNReal.ofReal_le_ofReal ?_).trans_lt ?_
        · dsimp only [F]; rw [abs_of_pos (by linarith [hr.1]), abs_of_pos (by linarith [hr.1])]
          have h1 : r ^ (s / q - 1) ≤ C₃ := by
            rcases le_total 0 (s / q - 1) with he | he
            · exact (Real.rpow_le_rpow (by linarith [hr.1]) hr.2.le he).trans (le_max_right _ _)
            · exact (Real.rpow_le_rpow_of_nonpos zero_lt_one hr.1.le he).trans (le_max_left _ _)
          exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (by linarith [hr.1]) _)
        · dsimp only [C₃]
          simp_rw [ENNReal.ofReal_mul (le_max_of_le_left (Real.rpow_nonneg zero_le_one _))]
          rw [lintegral_const_mul _ (by fun_prop),
            lintegral_ofReal_rpow_Ioo_shift (by norm_num : (1 : ℝ) ≤ 3 / 2) hγs_gt]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
      · refine (setLIntegral_mono' (g := fun r ↦ ENNReal.ofReal
            ((1 / 3 : ℝ) ^ ((α / q' - 1) * s) * r ^ (s / q + (α / q' - 1) * s - 1)))
          measurableSet_Ioi fun r (hr : 3 / 2 < r) ↦ ENNReal.ofReal_le_ofReal ?_).trans_lt ?_
        · dsimp only [F]; have hr0 : 0 < r := by linarith
          rw [abs_of_pos hr0, abs_of_pos (by linarith)]
          have h1 : (r - 1) ^ ((α / q' - 1) * s) ≤
              (1 / 3 : ℝ) ^ ((α / q' - 1) * s) * r ^ ((α / q' - 1) * s) :=
            calc (r - 1) ^ ((α / q' - 1) * s)
                ≤ ((1 / 3 : ℝ) * r) ^ ((α / q' - 1) * s) :=
                  Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) hγs_neg.le
              _ = (1 / 3 : ℝ) ^ ((α / q' - 1) * s) * r ^ ((α / q' - 1) * s) :=
                  Real.mul_rpow (by norm_num) hr0.le
          calc r ^ (s / q - 1) * (r - 1) ^ ((α / q' - 1) * s)
              ≤ r ^ (s / q - 1) * ((1 / 3 : ℝ) ^ ((α / q' - 1) * s) * r ^ ((α / q' - 1) * s)) :=
                mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hr0.le _)
            _ = (1 / 3 : ℝ) ^ ((α / q' - 1) * s) * r ^ (s / q + (α / q' - 1) * s - 1) := by
                rw [mul_left_comm, ← Real.rpow_add hr0]; ring_nf
        · simp_rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3) _)]
          rw [lintegral_const_mul _ (by fun_prop),
            TauCeti.lintegral_ofReal_rpow_Ioi_of_lt (by linarith) (by norm_num)]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    rw [hsplit_zero, lintegral_union measurableSet_Ioi
      (Set.disjoint_left.2 fun _ (h1 : _ ∈ Iio 0) (h2 : _ ∈ Ioi 0) ↦ h1.not_gt h2)]
    exact ENNReal.add_lt_top.2 ⟨hneg_side, hpos_side⟩
  rw [signedLpNorm_def]
  exact ⟨ENNReal.rpow_pos hpos_int hfin_int.ne,
    ennreal_rpow_lt_top_of_neg (one_div_neg.2 hs_neg) hpos_int.ne'⟩

private lemma herbstPotential_one_norm_bound {α p q' : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq'0 : 0 < q') (hq'1 : q' < 1) (hα : (1 : ℝ) < α)
    (hcri : IsReversedHerbstCritical 1 α p q') :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ h : EuclideanSpace ℝ (Fin 1) → ℝ≥0∞, AEMeasurable h volume →
      ENNReal.ofReal C₁ * signedLpNorm h p volume ≤
        signedLpNorm (herbstPotential 1 α q' h) (negConjugate q') volume := by
  let q := negConjugate q'
  let s := (1 / q + 1 - 1 / p)⁻¹
  have hα' : ((1 : ℕ) : ℝ) < α := by simpa using hα
  obtain ⟨hq_neg, hs_neg, hpqs, _, _, hscale⟩ :=
    herbst_exponents_props le_rfl hp0 hq'0 hq'1 hα' hcri
  simp only [Nat.cast_one] at hscale
  let K₁ := herbstOneKernel α q'
  obtain ⟨hK_pos, hK_lt_top⟩ := herbst_one_kernel_norm_pos_and_lt_top hp0 hq'0 hq'1 hα hcri
  let C₁ : ℝ := (signedLpNorm K₁ s haarNeZeroReal).toReal
  have hC₁_pos : 0 < C₁ := ENNReal.toReal_pos hK_pos.ne' hK_lt_top.ne
  have hC₁_eq : ENNReal.ofReal C₁ = signedLpNorm K₁ s haarNeZeroReal :=
    ENNReal.ofReal_toReal hK_lt_top.ne
  have : SigmaFinite haarNeZeroReal := by
    rw [haarNeZeroReal_def]
    exact SigmaFinite.withDensity_of_ne_top
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_ne_top)
  refine ⟨C₁, hC₁_pos, fun h hh ↦ ?_⟩
  let hℝ : ℝ → ℝ≥0∞ := fun t ↦ hh.mk h (finOneToReal.symm t)
  have hhℝ_meas : Measurable hℝ := hh.measurable_mk.comp finOneToReal.symm.continuous.measurable
  have hh_ae : h =ᵐ[volume] fun x ↦ hℝ (finOneToReal x) :=
    hh.ae_eq_mk.mono fun x hx ↦ by simp [hℝ, hx]
  have hh_norm : signedLpNorm h p volume = signedLpNorm hℝ p volume := by
    rw [signedLpNorm_def, signedLpNorm_def]; congr 1
    rw [← finOneToReal.symm.measurePreserving.lintegral_comp_emb
      finOneToReal.symm.toHomeomorph.measurableEmbedding (fun x ↦ h x ^ p)]
    exact lintegral_congr_ae
      ((finOneToReal.symm.measurePreserving.quasiMeasurePreserving.ae_eq_comp hh_ae).mono
        fun t ht ↦ by
          simp only [Function.comp_apply, LinearIsometryEquiv.apply_symm_apply] at ht
          dsimp only; rw [ht])
  have hV_norm : signedLpNorm (herbstPotential 1 α q' h) q volume =
      signedLpNorm (fun x : ℝ ↦ ∫⁻ y : ℝ, ENNReal.ofReal (|x - y| ^ (α / q' - 1)) * hℝ y *
        ENNReal.ofReal (|y| ^ (α / q'))) q volume := by
    rw [signedLpNorm_def, signedLpNorm_def]; congr 1
    rw [← finOneToReal.symm.measurePreserving.lintegral_comp_emb
      finOneToReal.symm.toHomeomorph.measurableEmbedding
      (fun x ↦ herbstPotential 1 α q' h x ^ q)]
    refine lintegral_congr fun x ↦ congrArg (· ^ q) ?_
    rw [herbstPotential_congr_ae α q' hh_ae (finOneToReal.symm x), herbstPotential_apply,
      ← finOneToReal.symm.measurePreserving.lintegral_comp_emb
        finOneToReal.symm.toHomeomorph.measurableEmbedding
        (fun z ↦ ENNReal.ofReal (‖finOneToReal.symm x - z‖ ^ (α / q' - ((1 : ℕ) : ℝ))) *
          hℝ (finOneToReal z) * ENNReal.ofReal (‖z‖ ^ (α / q')))]
    refine lintegral_congr fun y ↦ ?_
    have hxy : ‖finOneToReal.symm x - finOneToReal.symm y‖ = |x - y| := by
      rw [← map_sub, finOneToReal.symm.norm_map, Real.norm_eq_abs]
    have hy : ‖finOneToReal.symm y‖ = |y| := by rw [finOneToReal.symm.norm_map, Real.norm_eq_abs]
    simp only [Nat.cast_one, LinearIsometryEquiv.apply_symm_apply, hxy, hy]
  let w : ℝ → ℝ≥0∞ := fun y ↦ hℝ y * ENNReal.ofReal (|y| ^ (1 / p))
  have hw_meas : Measurable w :=
    hhℝ_meas.mul (ENNReal.measurable_ofReal.comp ((continuous_abs.measurable).pow_const _))
  have hK_meas : Measurable K₁ := measurable_herbstOneKernel α q'
  have hne0_univ : (({0} : Set ℝ)ᶜ : Set ℝ) =ᵐ[volume] univ :=
    ae_eq_univ.2 (by rw [compl_compl]; exact measure_singleton (0 : ℝ))
  have hw_norm : signedLpNorm w p haarNeZeroReal = signedLpNorm hℝ p volume := by
    rw [signedLpNorm_def, signedLpNorm_def, lintegral_haarNeZeroReal (by fun_prop)]; congr 1
    have h1 : (∫⁻ y in ({0} : Set ℝ)ᶜ, ENNReal.ofReal |y|⁻¹ * w y ^ p) =
        ∫⁻ y in ({0} : Set ℝ)ᶜ, hℝ y ^ p :=
      setLIntegral_congr_fun (measurableSet_singleton (0 : ℝ)).compl fun y hy ↦ by
        have hy_abs : 0 < |y| := abs_pos.2 (by simpa using hy)
        dsimp only [w]
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
          ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hy_abs _),
          ← Real.rpow_mul hy_abs.le, one_div_mul_cancel hp0.ne', Real.rpow_one,
          mul_left_comm, ← ENNReal.ofReal_mul (inv_nonneg.2 hy_abs.le),
          inv_mul_cancel₀ hy_abs.ne', ENNReal.ofReal_one, mul_one]
    rw [h1, setLIntegral_congr hne0_univ, Measure.restrict_univ]
  have hconv_id : ∀ x : ℝ, x ≠ 0 → (∫⁻ y, w y * K₁ (x / y) ∂haarNeZeroReal) =
      ENNReal.ofReal (|x| ^ (1 / q)) * ∫⁻ y : ℝ,
        ENNReal.ofReal (|x - y| ^ (α / q' - 1)) * hℝ y * ENNReal.ofReal (|y| ^ (α / q')) := by
    intro x hx; rw [lintegral_haarNeZeroReal (by fun_prop)]
    have hpt : (fun y : ℝ ↦ ENNReal.ofReal |y|⁻¹ * (w y * K₁ (x / y)))
        =ᵐ[volume.restrict ({0} : Set ℝ)ᶜ] fun y : ℝ ↦ ENNReal.ofReal (|x| ^ (1 / q)) *
          (ENNReal.ofReal (|x - y| ^ (α / q' - 1)) * hℝ y * ENNReal.ofReal (|y| ^ (α / q'))) := by
      filter_upwards [ae_restrict_mem (measurableSet_singleton (0 : ℝ)).compl] with y hy
      have hy0 : y ≠ 0 := by simpa using hy
      have hx_abs : 0 < |x| := abs_pos.2 hx
      have hy_abs : 0 < |y| := abs_pos.2 hy0
      dsimp only [w, K₁]; rw [herbstOneKernel_apply]
      have hdiv1 : |x / y| ^ (1 / q) = |x| ^ (1 / q) * |y| ^ (-(1 / q)) := by
        rw [abs_div, div_eq_mul_inv, Real.mul_rpow hx_abs.le (inv_nonneg.2 hy_abs.le),
          ← Real.rpow_neg_one |y|, ← Real.rpow_mul hy_abs.le]; ring_nf
      have hdiv2 : |x / y - 1| ^ (α / q' - 1) =
          |x - y| ^ (α / q' - 1) * |y| ^ (-(α / q' - 1)) := by
        rw [show x / y - 1 = (x - y) / y by field_simp [hy0],
          abs_div, div_eq_mul_inv, Real.mul_rpow (abs_nonneg _) (inv_nonneg.2 hy_abs.le),
          ← Real.rpow_neg_one |y|, ← Real.rpow_mul hy_abs.le]; ring_nf
      have hcombine : ENNReal.ofReal |y|⁻¹ * (ENNReal.ofReal (|y| ^ (1 / p)) *
            ENNReal.ofReal (|x / y| ^ (1 / q) * |x / y - 1| ^ (α / q' - 1))) =
          ENNReal.ofReal (|x| ^ (1 / q)) *
            (ENNReal.ofReal (|x - y| ^ (α / q' - 1)) * ENNReal.ofReal (|y| ^ (α / q'))) := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hy_abs.le _),
          ← ENNReal.ofReal_mul (inv_nonneg.2 hy_abs.le),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hx_abs.le _),
          hdiv1, hdiv2, ← Real.rpow_neg_one |y|]; congr 1
        have hexp : (-1 : ℝ) + (1 / p + (-(1 / q) + -(α / q' - 1))) = α / q' := by linarith
        calc |y| ^ (-1 : ℝ) * (|y| ^ (1 / p) * (|x| ^ (1 / q) * |y| ^ (-(1 / q)) *
              (|x - y| ^ (α / q' - 1) * |y| ^ (-(α / q' - 1)))))
            = |x| ^ (1 / q) * (|x - y| ^ (α / q' - 1) * (|y| ^ (-1 : ℝ) * (|y| ^ (1 / p) *
                (|y| ^ (-(1 / q)) * |y| ^ (-(α / q' - 1)))))) := by ring
          _ = |x| ^ (1 / q) * (|x - y| ^ (α / q' - 1) * |y| ^ (α / q')) := by
              rw [← Real.rpow_add hy_abs, ← Real.rpow_add hy_abs, ← Real.rpow_add hy_abs, hexp]
      calc ENNReal.ofReal |y|⁻¹ * (hℝ y * ENNReal.ofReal (|y| ^ (1 / p)) *
              ENNReal.ofReal (|x / y| ^ (1 / q) * |x / y - 1| ^ (α / q' - 1)))
          = hℝ y * (ENNReal.ofReal |y|⁻¹ * (ENNReal.ofReal (|y| ^ (1 / p)) *
              ENNReal.ofReal (|x / y| ^ (1 / q) * |x / y - 1| ^ (α / q' - 1)))) := by ring
        _ = hℝ y * (ENNReal.ofReal (|x| ^ (1 / q)) *
              (ENNReal.ofReal (|x - y| ^ (α / q' - 1)) * ENNReal.ofReal (|y| ^ (α / q')))) := by
            rw [hcombine]
        _ = ENNReal.ofReal (|x| ^ (1 / q)) *
              (ENNReal.ofReal (|x - y| ^ (α / q' - 1)) * hℝ y *
                ENNReal.ofReal (|y| ^ (α / q'))) := by ring
    rw [lintegral_congr_ae hpt, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      setLIntegral_congr hne0_univ, Measure.restrict_univ]
  have hconv_meas : Measurable (fun x : ℝ ↦ ∫⁻ y, w y * K₁ (x / y) ∂haarNeZeroReal) :=
    Measurable.lintegral_prod_right'
      ((hw_meas.comp measurable_snd).mul (hK_meas.comp (measurable_fst.div measurable_snd)))
  have hconv_norm :
      signedLpNorm (fun x ↦ ∫⁻ y, w y * K₁ (x / y) ∂haarNeZeroReal) q haarNeZeroReal =
      signedLpNorm (fun x : ℝ ↦ ∫⁻ y : ℝ,
        ENNReal.ofReal (|x - y| ^ (α / q' - 1)) * hℝ y *
          ENNReal.ofReal (|y| ^ (α / q'))) q volume := by
    rw [signedLpNorm_def, signedLpNorm_def, lintegral_haarNeZeroReal (hconv_meas.pow_const q)]
    congr 1
    have hpt : (fun x : ℝ ↦ ENNReal.ofReal |x|⁻¹ *
        (∫⁻ y, w y * K₁ (x / y) ∂haarNeZeroReal) ^ q) =ᵐ[volume.restrict ({0} : Set ℝ)ᶜ]
        fun x : ℝ ↦ (∫⁻ y : ℝ,
          ENNReal.ofReal (|x - y| ^ (α / q' - 1)) * hℝ y *
            ENNReal.ofReal (|y| ^ (α / q'))) ^ q := by
      filter_upwards [ae_restrict_mem (measurableSet_singleton (0 : ℝ)).compl] with x hx
      have hx0 : x ≠ 0 := by simpa using hx
      have hx_abs : 0 < |x| := abs_pos.2 hx0
      rw [hconv_id x hx0,
        ennreal_mul_rpow (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hx_abs _)).ne'
          ENNReal.ofReal_ne_top q,
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hx_abs _),
        ← Real.rpow_mul hx_abs.le, one_div_mul_cancel hq_neg.ne, Real.rpow_one,
        ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hx_abs.le),
        inv_mul_cancel₀ hx_abs.ne', ENNReal.ofReal_one, one_mul]
    rw [lintegral_congr_ae hpt, setLIntegral_congr hne0_univ, Measure.restrict_univ]
  have hyoung := signedLpNorm_mul_le_signedLpNorm_conv_haarNeZeroReal
    hp0 hp1 hq_neg hs_neg hpqs hw_meas.aemeasurable hK_meas.aemeasurable
    (Filter.Eventually.of_forall fun u ↦ by
      dsimp only [K₁]; rw [herbstOneKernel_apply]; exact ENNReal.ofReal_ne_top)
  rw [hh_norm, hV_norm, ← hw_norm, ← hconv_norm, hC₁_eq, mul_comm]
  exact hyoung

/-! ### Part 3: Higher-dimensional reversed Herbst inequality (`n ≥ 2`) -/

/-- The Funk–Hecke axial kernel
`I_α(ρ) = ∫⁻_{(-1,1)} (1 - t^2)^{(n-3)/2} (1 - 2 ρ t + ρ^2)^{(α/q' - n)/2} dt` for `2 ≤ n`. -/
def herbstAxialKernel (n : ℕ) (α q' ρ : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioo (-1 : ℝ) 1,
    ENNReal.ofReal ((1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) *
      (1 - 2 * ρ * t + ρ ^ 2) ^ ((α / q' - (n : ℝ)) / 2))

/-- Definitional unfolding of `herbstAxialKernel`. -/
theorem herbstAxialKernel_def (n : ℕ) (α q' : ℝ) :
    herbstAxialKernel n α q' = fun ρ ↦ ∫⁻ t in Ioo (-1 : ℝ) 1,
      ENNReal.ofReal ((1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) *
        (1 - 2 * ρ * t + ρ ^ 2) ^ ((α / q' - (n : ℝ)) / 2)) := by rfl

/-- Pointwise evaluation of `herbstAxialKernel`. -/
@[simp]
theorem herbstAxialKernel_apply (n : ℕ) (α q' ρ : ℝ) :
    herbstAxialKernel n α q' ρ = ∫⁻ t in Ioo (-1 : ℝ) 1,
      ENNReal.ofReal ((1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) *
        (1 - 2 * ρ * t + ρ ^ 2) ^ ((α / q' - (n : ℝ)) / 2)) := by rfl

/-- Measurability of `herbstAxialKernel n α q'`. -/
theorem measurable_herbstAxialKernel (n : ℕ) (α q' : ℝ) :
    Measurable (herbstAxialKernel n α q') := by
  rw [herbstAxialKernel_def]
  exact Measurable.lintegral_prod_right' (ENNReal.measurable_ofReal.comp
    (((measurable_const.sub (measurable_snd.pow_const 2)).pow_const _).mul
      ((((measurable_const.sub ((measurable_const.mul measurable_fst).mul measurable_snd)).add
        (measurable_fst.pow_const 2)).pow_const _))))

private lemma sphere_measure_pos_and_lt_top (m : ℕ) (hm : 1 ≤ m) :
    0 < (volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere univ ∧
      (volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere univ < ⊤ := by
  let E := EuclideanSpace ℝ (Fin m)
  have : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  rw [Measure.toSphere_apply_univ, finrank_euclideanSpace_fin]
  exact ⟨ENNReal.mul_pos (Nat.cast_pos.2 hm).ne'
      (measure_ball_pos volume (0 : E) zero_lt_one).ne',
    ENNReal.mul_lt_top (ENNReal.natCast_lt_top m) measure_ball_lt_top⟩

private lemma axial_weight_integral_pos_and_lt_top {n : ℕ} (hn : 2 ≤ n) :
    let J := ∫⁻ t in Ioo (-1 : ℝ) 1, ENNReal.ofReal ((1 - t ^ 2) ^ (((n : ℝ) - 3) / 2))
    0 < J ∧ J < ⊤ := by
  intro J
  let E := EuclideanSpace ℝ (Fin n)
  have : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  obtain ⟨e₀, he₀⟩ := exists_norm_eq E zero_le_one
  let u₀ : sphere (0 : E) 1 := ⟨e₀, mem_sphere_zero_iff_norm.2 he₀⟩
  have hJ_rel : (volume : Measure E).toSphere univ =
      (volume : Measure (EuclideanSpace ℝ (Fin (n - 1)))).toSphere univ * J := by
    have h1 := lintegral_toSphere_inner hn u₀ (φ := fun _ ↦ (1 : ℝ≥0∞)) measurable_const
    rw [lintegral_one] at h1
    simpa only [one_mul, J] using h1
  obtain ⟨hSn_pos, hSn_top⟩ := sphere_measure_pos_and_lt_top n (by omega)
  obtain ⟨hSn1_pos, _⟩ := sphere_measure_pos_and_lt_top (n - 1) (by omega)
  refine ⟨by
      by_contra h0; rw [not_lt, nonpos_iff_eq_zero] at h0
      rw [h0, mul_zero] at hJ_rel; exact hSn_pos.ne' hJ_rel,
    by
      by_contra htop; rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.mul_top hSn1_pos.ne'] at hJ_rel; exact hSn_top.ne hJ_rel⟩

private lemma herbstAxialKernel_le_mul {n : ℕ} {α q' : ℝ}
    (hq'0 : 0 < q') (hq'1 : q' < 1) (hα : (n : ℝ) < α) (ρ : ℝ) :
    herbstAxialKernel n α q' ρ ≤
      ENNReal.ofReal ((1 + |ρ|) ^ (α / q' - (n : ℝ))) *
        ∫⁻ t in Ioo (-1 : ℝ) 1, ENNReal.ofReal ((1 - t ^ 2) ^ (((n : ℝ) - 3) / 2)) := by
  have hγ_pos : 0 < α / q' - (n : ℝ) := alpha_div_q'_sub_n_pos hq'0 hq'1 hα
  rw [herbstAxialKernel_apply, ← lintegral_const_mul _ (by fun_prop)]
  refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
  have ht2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have htabs : |t| ≤ 1 := abs_le.2 ⟨ht.1.le, ht.2.le⟩
  have hrt : |ρ * t| ≤ |ρ| := by
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_left htabs (abs_nonneg ρ)).trans_eq (mul_one _)
  have hsq : ρ ^ 2 = |ρ| ^ 2 := (sq_abs ρ).symm
  have hq_nn : 0 ≤ 1 - 2 * ρ * t + ρ ^ 2 := by
    have := abs_le.1 hrt; nlinarith [sq_nonneg (1 - |ρ|)]
  have hq_le : 1 - 2 * ρ * t + ρ ^ 2 ≤ (1 + |ρ|) ^ 2 := by
    have := abs_le.1 hrt; nlinarith
  have hpow : (1 - 2 * ρ * t + ρ ^ 2) ^ ((α / q' - (n : ℝ)) / 2) ≤
      (1 + |ρ|) ^ (α / q' - (n : ℝ)) := by
    calc (1 - 2 * ρ * t + ρ ^ 2) ^ ((α / q' - (n : ℝ)) / 2)
        ≤ ((1 + |ρ|) ^ 2) ^ ((α / q' - (n : ℝ)) / 2) :=
          Real.rpow_le_rpow hq_nn hq_le (by linarith)
      _ = (1 + |ρ|) ^ (α / q' - (n : ℝ)) := by
          rw [← Real.rpow_natCast (1 + |ρ|) 2, ← Real.rpow_mul (by positivity)]
          congr 1; ring
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _), mul_comm ((1 + |ρ|) ^ _)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg ht2.le _))

/-- Finiteness of `herbstAxialKernel n α q' ρ` for every `ρ : ℝ` (`2 ≤ n`). -/
theorem herbstAxialKernel_lt_top {n : ℕ} (hn : 2 ≤ n) {α q' : ℝ}
    (hq'0 : 0 < q') (hq'1 : q' < 1) (hα : (n : ℝ) < α) (ρ : ℝ) :
    herbstAxialKernel n α q' ρ < ⊤ :=
  (herbstAxialKernel_le_mul hq'0 hq'1 hα ρ).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (axial_weight_integral_pos_and_lt_top hn).2)

/-- Positivity and finiteness of `‖ρ ↦ ρ^{n/q} I_α(ρ)‖_{L^s((0, ∞), dr/r)}` for `2 ≤ n`. -/
theorem herbst_higher_kernel_norm_pos_and_lt_top {n : ℕ} (hn : 2 ≤ n) {α p q' : ℝ}
    (hp0 : 0 < p) (hq'0 : 0 < q') (hq'1 : q' < 1) (hα : (n : ℝ) < α)
    (hcri : IsReversedHerbstCritical n α p q') :
    let q := negConjugate q'
    let s := (1 / q + 1 - 1 / p)⁻¹
    let K : ℝ → ℝ≥0∞ := fun ρ ↦ ENNReal.ofReal (ρ ^ ((n : ℝ) / q)) * herbstAxialKernel n α q' ρ
    0 < signedLpNorm K s haarPosReal ∧ signedLpNorm K s haarPosReal < ⊤ := by
  intro q s K
  obtain ⟨hq_neg, hs_neg, _, _, hinf_exp, _⟩ :=
    herbst_exponents_props (by omega : 1 ≤ n) hp0 hq'0 hq'1 hα hcri
  have hγ_pos : 0 < α / q' - (n : ℝ) := alpha_div_q'_sub_n_pos hq'0 hq'1 hα
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let J_sph : ℝ≥0∞ :=
    ∫⁻ t in Ioo (-1 : ℝ) 1, ENNReal.ofReal ((1 - t ^ 2) ^ (((n : ℝ) - 3) / 2))
  obtain ⟨hJ_pos, hJ_top⟩ := axial_weight_integral_pos_and_lt_top hn
  have hI_ub : ∀ ρ : ℝ, 0 < ρ →
      herbstAxialKernel n α q' ρ ≤ ENNReal.ofReal ((1 + ρ) ^ (α / q' - (n : ℝ))) * J_sph :=
    fun ρ hρ ↦ by simpa [abs_of_pos hρ] using herbstAxialKernel_le_mul hq'0 hq'1 hα ρ
  have hK_meas : Measurable K :=
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul
      (measurable_herbstAxialKernel n α q')
  have hpos_int : 0 < ∫⁻ ρ, K ρ ^ s ∂haarPosReal := by
    rw [lintegral_haarPosReal (hK_meas.pow_const s)]
    refine lt_of_lt_of_le ?_
      (lintegral_mono_set (fun ρ (hρ : ρ ∈ Ioo (1 : ℝ) 2) ↦ zero_lt_one.trans hρ.1))
    have hlb : ∀ ρ ∈ Ioo (1 : ℝ) 2,
        ENNReal.ofReal (min ((1 : ℝ) ^ ((n : ℝ) * s / q - 1))
          ((2 : ℝ) ^ ((n : ℝ) * s / q - 1))) *
          (ENNReal.ofReal ((3 : ℝ) ^ (α / q' - (n : ℝ))) * J_sph) ^ s ≤
          ENNReal.ofReal ρ⁻¹ * K ρ ^ s := fun ρ hρ ↦ by
      have hρ0 : 0 < ρ := zero_lt_one.trans hρ.1
      have hIs_le : (ENNReal.ofReal ((3 : ℝ) ^ (α / q' - (n : ℝ))) * J_sph) ^ s ≤
          herbstAxialKernel n α q' ρ ^ s :=
        ENNReal.rpow_le_rpow_of_nonpos ((hI_ub ρ hρ0).trans (mul_le_mul_left
          (ENNReal.ofReal_le_ofReal
            (Real.rpow_le_rpow (by linarith) (by linarith [hρ.2]) hγ_pos.le)) J_sph))
          hs_neg.le
      dsimp only [K]
      rw [ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top
          (herbstAxialKernel_lt_top hn hq'0 hq'1 hα ρ).ne,
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hρ0 _),
        ← Real.rpow_mul hρ0.le, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hρ0.le),
        ← Real.rpow_neg_one ρ, ← Real.rpow_add hρ0,
        show -1 + (n : ℝ) / q * s = (n : ℝ) * s / q - 1 by ring]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) hIs_le
      rcases le_total 0 ((n : ℝ) * s / q - 1) with he | he
      · exact (min_le_left _ _).trans (Real.rpow_le_rpow zero_le_one hρ.1.le he)
      · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos hρ0 hρ.2.le he)
    refine lt_of_lt_of_le ?_ (setLIntegral_mono' measurableSet_Ioo hlb)
    rw [setLIntegral_const, Real.volume_Ioo]
    exact ENNReal.mul_pos (ENNReal.mul_pos (ENNReal.ofReal_pos.2 (lt_min
      (Real.rpow_pos_of_pos zero_lt_one _) (Real.rpow_pos_of_pos (by norm_num) _))).ne'
      (ENNReal.rpow_pos (ENNReal.mul_pos (ENNReal.ofReal_pos.2
        (Real.rpow_pos_of_pos (by norm_num) _)).ne' hJ_pos.ne')
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hJ_top).ne).ne').ne' (by norm_num)
  have hfin_int : (∫⁻ ρ, K ρ ^ s ∂haarPosReal) < ⊤ := by
    rw [lintegral_haarPosReal (hK_meas.pow_const s), setLIntegral_Ioi_split zero_le_one]
    let J_half : ℝ≥0∞ :=
      ∫⁻ t in Ioo (-1 : ℝ) 0, ENNReal.ofReal ((1 - t ^ 2) ^ (((n : ℝ) - 3) / 2))
    have hI_lb : ∀ ρ : ℝ, 0 < ρ →
        ENNReal.ofReal (max 1 ρ ^ (α / q' - (n : ℝ))) * J_half ≤
          herbstAxialKernel n α q' ρ := fun ρ hρ ↦ by
      rw [herbstAxialKernel_apply, ← lintegral_const_mul _ (by fun_prop)]
      refine (setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_).trans
        (lintegral_mono_set (fun t (ht : t ∈ Ioo (-1 : ℝ) 0) ↦ ⟨ht.1, by linarith [ht.2]⟩))
      have ht2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have hq : max 1 ρ ^ 2 ≤ 1 - 2 * ρ * t + ρ ^ 2 := by
        rcases le_total 1 ρ with h1 | h1
        · rw [max_eq_right h1]; nlinarith [ht.2]
        · rw [max_eq_left h1]; nlinarith [ht.2]
      have hpow : max 1 ρ ^ (α / q' - (n : ℝ)) ≤
          (1 - 2 * ρ * t + ρ ^ 2) ^ ((α / q' - (n : ℝ)) / 2) := by
        calc max 1 ρ ^ (α / q' - (n : ℝ))
            = (max 1 ρ ^ 2) ^ ((α / q' - (n : ℝ)) / 2) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; ring
          _ ≤ (1 - 2 * ρ * t + ρ ^ 2) ^ ((α / q' - (n : ℝ)) / 2) :=
              Real.rpow_le_rpow (sq_nonneg _) hq (by linarith)
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _), mul_comm (max 1 ρ ^ _)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg ht2.le _))
    have hsymm : J_sph = J_half + J_half := by
      dsimp only [J_sph, J_half]
      rw [setLIntegral_Ioo_split (by norm_num : (-1 : ℝ) ≤ 0) zero_le_one]; congr 1
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_comp_neg_real ((Ioo (0 : ℝ) 1)
        |>.indicator fun t ↦ ENNReal.ofReal ((1 - t ^ 2) ^ (((n : ℝ) - 3) / 2)))]
      have hcongr : (fun t : ℝ ↦ (Ioo (0 : ℝ) 1).indicator
          (fun u ↦ ENNReal.ofReal ((1 - u ^ 2) ^ (((n : ℝ) - 3) / 2))) (-t)) =
          (Ioo (-1 : ℝ) 0).indicator
            (fun t ↦ ENNReal.ofReal ((1 - t ^ 2) ^ (((n : ℝ) - 3) / 2))) := by
        ext t; by_cases ht : t ∈ Ioo (-1 : ℝ) 0
        · simp [ht, show -t ∈ Ioo (0 : ℝ) 1 from ⟨by linarith [ht.2], by linarith [ht.1]⟩]
        · simp [ht, show -t ∉ Ioo (0 : ℝ) 1 from
            fun h ↦ ht ⟨by linarith [h.2], by linarith [h.1]⟩]
      rw [hcongr, lintegral_indicator measurableSet_Ioo]
    have hJ_half_pos : 0 < J_half := by
      by_contra h0; rw [not_lt, nonpos_iff_eq_zero] at h0
      rw [h0, add_zero] at hsymm; exact hJ_pos.ne' hsymm
    have hJ_half_top : J_half < ⊤ := (le_self_add.trans_eq hsymm.symm).trans_lt hJ_top
    have hJ_half_s_top : J_half ^ s < ⊤ := ennreal_rpow_lt_top_of_neg hs_neg hJ_half_pos.ne'
    refine ENNReal.add_lt_top.2 ⟨?_, ?_⟩
    · refine (setLIntegral_mono'
        (g := fun ρ ↦ J_half ^ s * ENNReal.ofReal (ρ ^ ((n : ℝ) * s / q - 1)))
        measurableSet_Ioo fun ρ hρ ↦ ?_).trans_lt ?_
      · have hI_ge : J_half ≤ herbstAxialKernel n α q' ρ := by
          simpa [max_eq_left hρ.2.le] using hI_lb ρ hρ.1
        dsimp only [K]
        rw [ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top
            (herbstAxialKernel_lt_top hn hq'0 hq'1 hα ρ).ne,
          ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hρ.1 _),
          ← Real.rpow_mul hρ.1.le, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hρ.1.le),
          ← Real.rpow_neg_one ρ, ← Real.rpow_add hρ.1, mul_comm (ENNReal.ofReal _) _,
          show -1 + (n : ℝ) / q * s = (n : ℝ) * s / q - 1 by ring]
        exact mul_le_mul_left (ENNReal.rpow_le_rpow_of_nonpos hI_ge hs_neg.le) _
      · rw [lintegral_const_mul _ (by fun_prop),
          TauCeti.lintegral_ofReal_rpow_Ioo (by
            have : 0 < (n : ℝ) * s / q :=
              div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hn_pos hs_neg) hq_neg
            linarith) zero_le_one]
        exact ENNReal.mul_lt_top hJ_half_s_top ENNReal.ofReal_lt_top
    · refine (setLIntegral_mono' (g := fun ρ ↦ J_half ^ s *
          ENNReal.ofReal (ρ ^ ((n : ℝ) * s / q + (α / q' - (n : ℝ)) * s - 1)))
        measurableSet_Ioi fun ρ (hρ : 1 < ρ) ↦ ?_).trans_lt ?_
      · have hρ0 : 0 < ρ := zero_lt_one.trans hρ
        have hI_ge : ENNReal.ofReal (ρ ^ (α / q' - (n : ℝ))) * J_half ≤
            herbstAxialKernel n α q' ρ := by simpa [max_eq_right hρ.le] using hI_lb ρ hρ0
        have hIs_le : herbstAxialKernel n α q' ρ ^ s ≤
            J_half ^ s * ENNReal.ofReal (ρ ^ ((α / q' - (n : ℝ)) * s)) :=
          (ENNReal.rpow_le_rpow_of_nonpos hI_ge hs_neg.le).trans_eq (by
            rw [ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top hJ_half_top.ne,
              ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hρ0 _),
              ← Real.rpow_mul hρ0.le, mul_comm])
        dsimp only [K]
        rw [ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top
            (herbstAxialKernel_lt_top hn hq'0 hq'1 hα ρ).ne,
          ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hρ0 _),
          ← Real.rpow_mul hρ0.le, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hρ0.le),
          ← Real.rpow_neg_one ρ, ← Real.rpow_add hρ0]
        calc ENNReal.ofReal (ρ ^ (-1 + (n : ℝ) / q * s)) * herbstAxialKernel n α q' ρ ^ s
            ≤ ENNReal.ofReal (ρ ^ (-1 + (n : ℝ) / q * s)) *
                (J_half ^ s * ENNReal.ofReal (ρ ^ ((α / q' - (n : ℝ)) * s))) :=
              mul_le_mul_right hIs_le _
          _ = J_half ^ s *
                ENNReal.ofReal (ρ ^ ((n : ℝ) * s / q + (α / q' - (n : ℝ)) * s - 1)) := by
              rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.rpow_nonneg hρ0.le _),
                ← Real.rpow_add hρ0, show (-1 + (n : ℝ) / q * s) + (α / q' - (n : ℝ)) * s =
                  (n : ℝ) * s / q + (α / q' - (n : ℝ)) * s - 1 by ring]
      · rw [lintegral_const_mul _ (by fun_prop),
          TauCeti.lintegral_ofReal_rpow_Ioi_of_lt (by linarith) zero_lt_one]
        exact ENNReal.mul_lt_top hJ_half_s_top ENNReal.ofReal_lt_top
  rw [signedLpNorm_def]
  exact ⟨ENNReal.rpow_pos hpos_int hfin_int.ne,
    ennreal_rpow_lt_top_of_neg (one_div_neg.2 hs_neg) hpos_int.ne'⟩

private lemma herbstPotential_higher_norm_bound {n : ℕ} (hn : 2 ≤ n) {α p q' : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq'0 : 0 < q') (hq'1 : q' < 1) (hα : (n : ℝ) < α)
    (hcri : IsReversedHerbstCritical n α p q') :
    ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ h : EuclideanSpace ℝ (Fin n) → ℝ≥0∞, AEMeasurable h volume →
        ENNReal.ofReal C₂ * signedLpNorm h p volume ≤
          signedLpNorm (herbstPotential n α q' h) (negConjugate q') volume := by
  let E := EuclideanSpace ℝ (Fin n)
  have : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  let q := negConjugate q'
  let s := (1 / q + 1 - 1 / p)⁻¹
  obtain ⟨hq_neg, hs_neg, hpqs, _, _, hscale⟩ :=
    herbst_exponents_props (by omega : 1 ≤ n) hp0 hq'0 hq'1 hα hcri
  let K : ℝ → ℝ≥0∞ := fun ρ ↦ ENNReal.ofReal (ρ ^ ((n : ℝ) / q)) * herbstAxialKernel n α q' ρ
  obtain ⟨hK_pos, hK_top⟩ := herbst_higher_kernel_norm_pos_and_lt_top hn hp0 hq'0 hq'1 hα hcri
  obtain ⟨hSn_pos, hSn_top⟩ := sphere_measure_pos_and_lt_top n (by omega)
  obtain ⟨hSn1_pos, hSn1_top⟩ := sphere_measure_pos_and_lt_top (n - 1) (by omega)
  let ω_n2 : ℝ≥0∞ := (volume : Measure (EuclideanSpace ℝ (Fin (n - 1)))).toSphere univ
  let S_n1 : ℝ≥0∞ := (volume : Measure E).toSphere univ
  let C_tot : ℝ≥0∞ := S_n1 ^ (1 / q) * ω_n2 * signedLpNorm K s haarPosReal * S_n1 ^ (-(1 / p))
  have hC_pos : 0 < C_tot :=
    ENNReal.mul_pos (ENNReal.mul_pos (ENNReal.mul_pos
      (ENNReal.rpow_pos hSn_pos hSn_top.ne).ne' hSn1_pos.ne').ne' hK_pos.ne').ne'
      (ENNReal.rpow_pos hSn_pos hSn_top.ne).ne'
  have hC_top : C_tot < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top
      (ennreal_rpow_lt_top_of_neg (one_div_neg.2 hq_neg) hSn_pos.ne') hSn1_top) hK_top)
      (ennreal_rpow_lt_top_of_neg (neg_lt_zero.2 (one_div_pos.2 hp0)) hSn_pos.ne')
  let C₂ : ℝ := C_tot.toReal
  have hC₂_pos : 0 < C₂ := ENNReal.toReal_pos hC_pos.ne' hC_top.ne
  have hC₂_eq : ENNReal.ofReal C₂ = C_tot := ENNReal.ofReal_toReal hC_top.ne
  have : SigmaFinite haarPosReal := by
    rw [haarPosReal_def]
    exact SigmaFinite.withDensity_of_ne_top
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_ne_top)
  obtain ⟨e₀, he₀⟩ := exists_norm_eq E zero_le_one
  refine ⟨C₂, hC₂_pos, fun h hh ↦ ?_⟩
  let hW := weightedRearrangement n α q' h
  let htilde : E → ℝ≥0∞ := fun z ↦ h z * ENNReal.ofReal (‖z‖ ^ (α / q'))
  let F : ℝ → ℝ≥0∞ :=
    (Ici (0 : ℝ)).indicator (fun r ↦ TauCeti.schwarzRearrangement volume htilde (r • e₀))
  have hF_meas : Measurable F :=
    ((TauCeti.measurable_schwarzRearrangement volume htilde).comp
      (measurable_id.smul_const e₀)).indicator measurableSet_Ici
  have hhW_rad : ∀ y : E, y ≠ 0 →
      hW y * ENNReal.ofReal (‖y‖ ^ (α / q')) = F ‖y‖ := fun y hy ↦ by
    rw [weightedRearrangement_mul_weight_of_ne_zero α q' h hy]
    dsimp only [F, htilde]; rw [Set.indicator_of_mem (mem_Ici.2 (norm_nonneg y))]
    exact TauCeti.schwarzRearrangement_eq_of_norm_eq volume htilde
      (by rw [norm_smul, he₀, mul_one, Real.norm_of_nonneg (norm_nonneg y)])
  let w : ℝ → ℝ≥0∞ := fun r ↦ F r * ENNReal.ofReal (r ^ (-(α / q') + (n : ℝ) / p))
  have hw_meas : Measurable w :=
    hF_meas.mul (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _))
  have hK_meas : Measurable K :=
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul
      (measurable_herbstAxialKernel n α q')
  have hw_norm : signedLpNorm hW p volume = S_n1 ^ (1 / p) * signedLpNorm w p haarPosReal := by
    rw [signedLpNorm_def, signedLpNorm_def,
      TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi
        ((measurable_weightedRearrangement n α q' h).pow_const p),
      finrank_euclideanSpace_fin, lintegral_haarPosReal (hw_meas.pow_const p),
      ← ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hp0.le)]
    congr 1
    have hsph : ∀ ω : sphere (0 : E) 1,
        (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n - 1)) * hW (r • (ω : E)) ^ p) =
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r⁻¹ * w r ^ p := fun ω ↦
      setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ by
        have hnrm : ‖r • (ω : E)‖ = r := by
          rw [norm_smul, norm_eq_of_mem_sphere ω, mul_one, Real.norm_of_nonneg hr.le]
        have h1 := hhW_rad (r • (ω : E)) (by rw [← norm_ne_zero_iff, hnrm]; exact hr.ne')
        rw [hnrm] at h1
        have h2 : hW (r • (ω : E)) = F r * ENNReal.ofReal (r ^ (-(α / q'))) := by
          calc hW (r • (ω : E))
              = (hW (r • (ω : E)) * ENNReal.ofReal (r ^ (α / q'))) *
                  ENNReal.ofReal (r ^ (-(α / q'))) := by
                rw [mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _),
                  ← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one, mul_one]
            _ = F r * ENNReal.ofReal (r ^ (-(α / q'))) := by rw [h1]
        dsimp only [w]
        rw [h2, ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
          ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hr _),
          ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hr _),
          ← Real.rpow_mul hr.le, ← Real.rpow_mul hr.le]
        have hpow_eq : ENNReal.ofReal (r ^ (n - 1)) * ENNReal.ofReal (r ^ (-(α / q') * p)) =
            ENNReal.ofReal r⁻¹ * ENNReal.ofReal (r ^ ((-(α / q') + (n : ℝ) / p) * p)) := by
          rw [← ENNReal.ofReal_mul (pow_nonneg hr.le _),
            ← ENNReal.ofReal_mul (inv_nonneg.2 hr.le), ← Real.rpow_natCast r (n - 1),
            ← Real.rpow_neg_one r, ← Real.rpow_add hr, ← Real.rpow_add hr]
          have hn1 : (↑(n - 1) : ℝ) = (n : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
          have hmul_p : (-(α / q') + (n : ℝ) / p) * p = -(α / q') * p + (n : ℝ) := by
            field_simp [hp0.ne']
          rw [show (↑(n - 1) : ℝ) + -(α / q') * p =
              (-1 : ℝ) + (-(α / q') + (n : ℝ) / p) * p by linarith]
        rw [mul_left_comm, hpow_eq, mul_left_comm]
    rw [lintegral_congr hsph, lintegral_const, mul_comm _ S_n1]
  have hV_conv : ∀ x : E, x ≠ 0 →
      herbstPotential n α q' hW x = ω_n2 * ENNReal.ofReal (‖x‖ ^ (-((n : ℝ) / q))) *
        ∫⁻ r, w r * K (‖x‖ / r) ∂haarPosReal := fun x hx ↦ by
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hpot_rad : herbstPotential n α q' hW x =
        ∫⁻ y : E, ENNReal.ofReal (‖x - y‖ ^ (α / q' - (n : ℝ))) * F ‖y‖ := by
      rw [herbstPotential_apply]; refine lintegral_congr_ae ?_
      filter_upwards [(volume : Measure E).ae_ne 0] with y hy; rw [mul_assoc, hhW_rad y hy]
    rw [hpot_rad, lintegral_rpow_norm_sub_mul_radial_factored hn (α / q' - (n : ℝ)) hF_meas x,
      lintegral_haarPosReal (by fun_prop),
      mul_assoc ω_n2, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    dsimp only [ω_n2]; congr 1
    refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    dsimp only [w, K]
    have hdiv_rpow : (‖x‖ / r) ^ ((n : ℝ) / q) = ‖x‖ ^ ((n : ℝ) / q) * r ^ (-((n : ℝ) / q)) := by
      rw [div_eq_mul_inv, Real.mul_rpow hx_pos.le (inv_nonneg.2 hr.le),
        ← Real.rpow_neg_one r, ← Real.rpow_mul hr.le]; ring_nf
    have hcombine : ENNReal.ofReal (‖x‖ ^ (-((n : ℝ) / q))) *
        (ENNReal.ofReal r⁻¹ * (ENNReal.ofReal (r ^ (-(α / q') + (n : ℝ) / p)) *
          ENNReal.ofReal ((‖x‖ / r) ^ ((n : ℝ) / q)))) =
        ENNReal.ofReal (r ^ (n - 1) * r ^ (α / q' - (n : ℝ))) := by
      rw [hdiv_rpow, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _),
        ← ENNReal.ofReal_mul (inv_nonneg.2 hr.le),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hx_pos.le _),
        ← Real.rpow_neg_one r, ← Real.rpow_natCast r (n - 1), ← Real.rpow_add hr]
      congr 1
      have hn1 : (↑(n - 1) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      have hexp : (-1 : ℝ) + ((-(α / q') + (n : ℝ) / p) + -((n : ℝ) / q)) =
          (↑(n - 1) : ℝ) + (α / q' - (n : ℝ)) := by linarith
      calc ‖x‖ ^ (-((n : ℝ) / q)) * (r ^ (-1 : ℝ) *
            (r ^ (-(α / q') + (n : ℝ) / p) * (‖x‖ ^ ((n : ℝ) / q) * r ^ (-((n : ℝ) / q)))))
          = (‖x‖ ^ (-((n : ℝ) / q)) * ‖x‖ ^ ((n : ℝ) / q)) *
              (r ^ (-1 : ℝ) * (r ^ (-(α / q') + (n : ℝ) / p) * r ^ (-((n : ℝ) / q)))) := by ring
        _ = r ^ ((↑(n - 1) : ℝ) + (α / q' - (n : ℝ))) := by
              rw [← Real.rpow_add hx_pos, neg_add_cancel, Real.rpow_zero, one_mul,
                ← Real.rpow_add hr, ← Real.rpow_add hr, hexp]
    rw [← herbstAxialKernel_apply]
    calc F r * ENNReal.ofReal (r ^ (n - 1) * r ^ (α / q' - (n : ℝ))) *
            herbstAxialKernel n α q' (‖x‖ / r)
        = F r * (ENNReal.ofReal (‖x‖ ^ (-((n : ℝ) / q))) *
            (ENNReal.ofReal r⁻¹ * (ENNReal.ofReal (r ^ (-(α / q') + (n : ℝ) / p)) *
              ENNReal.ofReal ((‖x‖ / r) ^ ((n : ℝ) / q))))) *
            herbstAxialKernel n α q' (‖x‖ / r) := by rw [hcombine]
      _ = ENNReal.ofReal (‖x‖ ^ (-((n : ℝ) / q))) *
            (ENNReal.ofReal r⁻¹ * (F r * ENNReal.ofReal (r ^ (-(α / q') + (n : ℝ) / p)) *
              (ENNReal.ofReal ((‖x‖ / r) ^ ((n : ℝ) / q)) *
                herbstAxialKernel n α q' (‖x‖ / r)))) := by ring
  have hconv_meas : Measurable (fun ρ : ℝ ↦ ∫⁻ r, w r * K (ρ / r) ∂haarPosReal) :=
    Measurable.lintegral_prod_right'
      ((hw_meas.comp measurable_snd).mul (hK_meas.comp (measurable_fst.div measurable_snd)))
  have hV_norm : signedLpNorm (herbstPotential n α q' hW) q volume = S_n1 ^ (1 / q) * ω_n2 *
      signedLpNorm (fun ρ ↦ ∫⁻ r, w r * K (ρ / r) ∂haarPosReal) q haarPosReal := by
    rw [signedLpNorm_def, signedLpNorm_def,
      TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi
        ((measurable_herbstPotential α q'
          (measurable_weightedRearrangement n α q' h)).pow_const q),
      finrank_euclideanSpace_fin, lintegral_haarPosReal (hconv_meas.pow_const q)]
    have hsph : ∀ ω : sphere (0 : E) 1,
        (∫⁻ ρ in Ioi (0 : ℝ),
          ENNReal.ofReal (ρ ^ (n - 1)) * herbstPotential n α q' hW (ρ • (ω : E)) ^ q) =
        ω_n2 ^ q * ∫⁻ ρ in Ioi (0 : ℝ),
          ENNReal.ofReal ρ⁻¹ * (∫⁻ r, w r * K (ρ / r) ∂haarPosReal) ^ q := fun ω ↦ by
      rw [← lintegral_const_mul _ (by fun_prop)]
      refine setLIntegral_congr_fun measurableSet_Ioi fun ρ (hρ : 0 < ρ) ↦ ?_
      have hnrm : ‖ρ • (ω : E)‖ = ρ := by
        rw [norm_smul, norm_eq_of_mem_sphere ω, mul_one, Real.norm_of_nonneg hρ.le]
      have hfac0 : ω_n2 * ENNReal.ofReal (ρ ^ (-((n : ℝ) / q))) ≠ 0 :=
        (ENNReal.mul_pos hSn1_pos.ne'
          (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hρ _)).ne').ne'
      have hfact : ω_n2 * ENNReal.ofReal (ρ ^ (-((n : ℝ) / q))) ≠ ⊤ :=
        ENNReal.mul_ne_top hSn1_top.ne ENNReal.ofReal_ne_top
      rw [hV_conv (ρ • (ω : E)) (by rw [← norm_ne_zero_iff, hnrm]; exact hρ.ne'), hnrm,
        ennreal_mul_rpow hfac0 hfact q,
        ENNReal.mul_rpow_of_ne_top hSn1_top.ne ENNReal.ofReal_ne_top,
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hρ _),
        ← Real.rpow_mul hρ.le, neg_mul, div_mul_cancel₀ _ hq_neg.ne]
      have hρ_eq : ENNReal.ofReal (ρ ^ (n - 1)) * ENNReal.ofReal (ρ ^ (-(n : ℝ))) =
          ENNReal.ofReal ρ⁻¹ := by
        rw [← ENNReal.ofReal_mul (pow_nonneg hρ.le _), ← Real.rpow_natCast ρ (n - 1),
          ← Real.rpow_add hρ]
        have hexp : (↑(n - 1) : ℝ) + -(n : ℝ) = -1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring
        rw [hexp, Real.rpow_neg_one]
      calc ENNReal.ofReal (ρ ^ (n - 1)) * (ω_n2 ^ q * ENNReal.ofReal (ρ ^ (-(n : ℝ))) *
              (∫⁻ r, w r * K (ρ / r) ∂haarPosReal) ^ q)
          = ω_n2 ^ q * ((ENNReal.ofReal (ρ ^ (n - 1)) * ENNReal.ofReal (ρ ^ (-(n : ℝ)))) *
              (∫⁻ r, w r * K (ρ / r) ∂haarPosReal) ^ q) := by ring
        _ = ω_n2 ^ q * (ENNReal.ofReal ρ⁻¹ *
              (∫⁻ r, w r * K (ρ / r) ∂haarPosReal) ^ q) := by rw [hρ_eq]
    rw [lintegral_congr hsph, lintegral_const]
    have hω_pos : 0 < ω_n2 ^ q := ENNReal.rpow_pos hSn1_pos hSn1_top.ne
    have hω_top : ω_n2 ^ q < ⊤ := ennreal_rpow_lt_top_of_neg hq_neg hSn1_pos.ne'
    have hω_rpow : (ω_n2 ^ q) ^ (1 / q) = ω_n2 := by
      rw [← ENNReal.rpow_mul, mul_one_div_cancel hq_neg.ne, ENNReal.rpow_one]
    rw [mul_comm _ S_n1, ← mul_assoc,
      ennreal_mul_rpow (ENNReal.mul_pos hSn_pos.ne' hω_pos.ne').ne'
        (ENNReal.mul_ne_top hSn_top.ne hω_top.ne) (1 / q),
      ENNReal.mul_rpow_of_ne_top hSn_top.ne hω_top.ne, hω_rpow]
  have hyoung := signedLpNorm_mul_le_signedLpNorm_conv_haarPosReal
    hp0 hp1 hq_neg hs_neg hpqs hw_meas.aemeasurable hK_meas.aemeasurable
    (Filter.Eventually.of_forall fun ρ ↦
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (herbstAxialKernel_lt_top hn hq'0 hq'1 hα ρ).ne)
  have hw_step : S_n1 ^ (-(1 / p)) * signedLpNorm hW p volume = signedLpNorm w p haarPosReal := by
    rw [hw_norm, ← mul_assoc, ← ENNReal.rpow_add _ _ hSn_pos.ne' hSn_top.ne,
      neg_add_cancel, ENNReal.rpow_zero, one_mul]
  have hmain_w : ENNReal.ofReal C₂ * signedLpNorm hW p volume ≤
      signedLpNorm (herbstPotential n α q' hW) q volume := by
    rw [hC₂_eq, hV_norm]; dsimp only [C_tot]
    calc S_n1 ^ (1 / q) * ω_n2 * signedLpNorm K s haarPosReal * S_n1 ^ (-(1 / p)) *
          signedLpNorm hW p volume
        = S_n1 ^ (1 / q) * ω_n2 *
            ((S_n1 ^ (-(1 / p)) * signedLpNorm hW p volume) * signedLpNorm K s haarPosReal) := by
          ring
      _ = S_n1 ^ (1 / q) * ω_n2 * (signedLpNorm w p haarPosReal * signedLpNorm K s haarPosReal) :=
          by rw [hw_step]
      _ ≤ S_n1 ^ (1 / q) * ω_n2 *
            signedLpNorm (fun ρ ↦ ∫⁻ r, w r * K (ρ / r) ∂haarPosReal) q haarPosReal :=
          mul_le_mul_right hyoung _
  exact (mul_le_mul_right (signedLpNorm_le_weightedRearrangement (by omega) hp0 hq'0
    (lt_trans (by positivity) hα) hh) _).trans
    (hmain_w.trans (signedLpNorm_herbstPotential_weightedRearrangement_le (by omega)
      hq'0 hq'1 hα hh))

/-! ### Part 4: Unified reversed Herbst inequality and sharp constant (`n ≥ 1`) -/

/-- Uniform reversed Herbst potential bound on `ℝⁿ` (`1 ≤ n`): there exists `C > 0` such that
`C * ‖h‖_{L^p(ℝⁿ)} ≤ ‖V_α(h)‖_{L^q(ℝⁿ)}` (`q = negConjugate q'`) for all a.e.-measurable `h`. -/
theorem herbstPotential_norm_bound {n : ℕ} (hn : 1 ≤ n) {α p q' : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq'0 : 0 < q') (hq'1 : q' < 1) (hα : (n : ℝ) < α)
    (hcri : IsReversedHerbstCritical n α p q') :
    ∃ C : ℝ, 0 < C ∧
      ∀ h : EuclideanSpace ℝ (Fin n) → ℝ≥0∞, AEMeasurable h volume →
        ENNReal.ofReal C * signedLpNorm h p volume ≤
          signedLpNorm (herbstPotential n α q' h) (negConjugate q') volume := by
  by_cases hn1 : n = 1
  · subst hn1; exact herbstPotential_one_norm_bound hp0 hp1 hq'0 hq'1 (by simpa using hα) hcri
  · exact herbstPotential_higher_norm_bound (by omega) hp0 hp1 hq'0 hq'1 hα hcri

/-- **Reversed Herbst inequality** (`ℝ≥0∞` form): for `1 ≤ n`, `p ∈ (0, 1)`, `q' ∈ (0, 1)`,
`α > n` satisfying `IsReversedHerbstCritical n α p q'`, there exists `C > 0` such that for all
nonnegative a.e.-measurable `g, h : ℝⁿ → ℝ`,
`C * ‖g‖_{L^{q'}(ℝⁿ)} * ‖h‖_{L^p(ℝⁿ)} ≤ ∫⁻ x, ∫⁻ y, ‖x - y‖^{α/q' - n} ‖y‖^{α/q'} g(x) h(y)`. -/
theorem reversed_herbst_inequality_lintegral {n : ℕ} (hn : 1 ≤ n) {α p q' : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq'0 : 0 < q') (hq'1 : q' < 1) (hα : (n : ℝ) < α)
    (hcri : IsReversedHerbstCritical n α p q') :
    ∃ C : ℝ, 0 < C ∧
      ∀ (g h : EuclideanSpace ℝ (Fin n) → ℝ),
        AEMeasurable g volume → AEMeasurable h volume →
        (∀ x, 0 ≤ g x) → (∀ y, 0 ≤ h y) →
        ENNReal.ofReal C * realSignedLpNorm g q' volume * realSignedLpNorm h p volume ≤
          ∫⁻ x : EuclideanSpace ℝ (Fin n), ∫⁻ y : EuclideanSpace ℝ (Fin n),
            ENNReal.ofReal (‖x - y‖ ^ (α / q' - (n : ℝ)) * ‖y‖ ^ (α / q') * g x * h y) := by
  obtain ⟨C, hC_pos, hpot⟩ := herbstPotential_norm_bound hn hp0 hp1 hq'0 hq'1 hα hcri
  refine ⟨C, hC_pos, fun g h hg hh hg_nn hh_nn ↦ ?_⟩
  let g₀ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (g x)
  let h₀ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (h y)
  have hg₀ : AEMeasurable g₀ volume := ENNReal.measurable_ofReal.comp_aemeasurable hg
  have hh₀ : AEMeasurable h₀ volume := ENNReal.measurable_ofReal.comp_aemeasurable hh
  have hg_eq : realSignedLpNorm g q' volume = signedLpNorm g₀ q' volume := by
    rw [realSignedLpNorm_def]; congr 1; ext x; rw [abs_of_nonneg (hg_nn x)]
  have hh_eq : realSignedLpNorm h p volume = signedLpNorm h₀ p volume := by
    rw [realSignedLpNorm_def]; congr 1; ext y; rw [abs_of_nonneg (hh_nn y)]
  have hholder := signedLpNorm_mul_le_lintegral hq'0 hq'1
    (by linarith [one_div_negConjugate_add q'] : 1 / q' + 1 / negConjugate q' = 1)
    hg₀ (aemeasurable_herbstPotential α q' hh₀)
  have hrhs_eq : (∫⁻ x : EuclideanSpace ℝ (Fin n), g₀ x * herbstPotential n α q' h₀ x) =
      ∫⁻ x : EuclideanSpace ℝ (Fin n), ∫⁻ y : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (‖x - y‖ ^ (α / q' - (n : ℝ)) * ‖y‖ ^ (α / q') * g x * h y) := by
    refine lintegral_congr fun x ↦ ?_
    rw [herbstPotential_apply, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun y ↦ ?_
    dsimp only [g₀, h₀]
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _),
      ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hh_nn y)),
      ← ENNReal.ofReal_mul (hg_nn x)]
    congr 1; ring
  rw [hg_eq, hh_eq, ← hrhs_eq]
  calc ENNReal.ofReal C * signedLpNorm g₀ q' volume * signedLpNorm h₀ p volume
      = signedLpNorm g₀ q' volume * (ENNReal.ofReal C * signedLpNorm h₀ p volume) := by ring
    _ ≤ signedLpNorm g₀ q' volume *
          signedLpNorm (herbstPotential n α q' h₀) (negConjugate q') volume :=
        mul_le_mul_right (hpot h₀ hh₀) _
    _ ≤ ∫⁻ x, g₀ x * herbstPotential n α q' h₀ x := hholder

/-- **Reversed Herbst inequality** (Bochner integral form): for `1 ≤ n`, `p ∈ (0, 1)`,
`q' ∈ (0, 1)`, `α > n` satisfying `IsReversedHerbstCritical n α p q'`, there exists `C > 0`
such that for all nonnegative `g ∈ L^{q'}(ℝⁿ)` and `h ∈ L^p(ℝⁿ)` with integrable kernel pairing,
`C * (∫ g^{q'})^{1/q'} * (∫ h^p)^{1/p} ≤ |∫ x, ∫ y, ‖x - y‖^{α/q' - n} ‖y‖^{α/q'} g(x) h(y)|`. -/
theorem reversed_herbst_inequality {n : ℕ} (hn : 1 ≤ n) {α p q' : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq'0 : 0 < q') (hq'1 : q' < 1) (hα : (n : ℝ) < α)
    (hcri : IsReversedHerbstCritical n α p q') :
    ∃ C : ℝ, 0 < C ∧
      ∀ (g h : EuclideanSpace ℝ (Fin n) → ℝ),
        (∀ x, 0 ≤ g x) → (∀ y, 0 ≤ h y) →
        MemLp g (ENNReal.ofReal q') volume → MemLp h (ENNReal.ofReal p) volume →
        Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          ‖p.1 - p.2‖ ^ (α / q' - (n : ℝ)) * ‖p.2‖ ^ (α / q') * g p.1 * h p.2)
          (volume.prod volume) →
        C * (∫ x : EuclideanSpace ℝ (Fin n), g x ^ q') ^ (1 / q') *
            (∫ y : EuclideanSpace ℝ (Fin n), h y ^ p) ^ (1 / p) ≤
          |∫ x : EuclideanSpace ℝ (Fin n), ∫ y : EuclideanSpace ℝ (Fin n),
            ‖x - y‖ ^ (α / q' - (n : ℝ)) * ‖y‖ ^ (α / q') * g x * h y| := by
  obtain ⟨C, hC_pos, hlin⟩ := reversed_herbst_inequality_lintegral hn hp0 hp1 hq'0 hq'1 hα hcri
  refine ⟨C, hC_pos, fun g h hg_nn hh_nn hg_mem hh_mem h_int ↦ ?_⟩
  let E := EuclideanSpace ℝ (Fin n)
  have hto_boch : ∀ {f : E → ℝ} {r : ℝ} (hr0 : 0 < r) (hf_nn : ∀ x, 0 ≤ f x)
      (hf_mem : MemLp f (ENNReal.ofReal r) volume),
      (realSignedLpNorm f r volume).toReal = (∫ x : E, f x ^ r) ^ (1 / r) := by
    intro f r hr0 hf_nn hf_mem
    have hlt : ∫⁻ x : E, ENNReal.ofReal (f x) ^ r < ⊤ := by
      have h1 : realSignedLpNorm f r volume < ⊤ := by
        rw [realSignedLpNorm_eq_eLpNorm hr0 hf_mem.aestronglyMeasurable]
        exact hf_mem.eLpNorm_lt_top
      rw [realSignedLpNorm_def, signedLpNorm_def,
        show (∫⁻ x : E, ENNReal.ofReal |f x| ^ r) = ∫⁻ x : E, ENNReal.ofReal (f x) ^ r from
          lintegral_congr fun x ↦ by rw [abs_of_nonneg (hf_nn x)]] at h1
      by_contra htop; rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.2 hr0)] at h1
      exact lt_irrefl _ h1
    exact realSignedLpNorm_toReal_eq hr0.ne' hf_mem.aestronglyMeasurable.aemeasurable
      (Filter.Eventually.of_forall hf_nn) hlt
  let K : E × E → ℝ := fun p ↦
    ‖p.1 - p.2‖ ^ (α / q' - (n : ℝ)) * ‖p.2‖ ^ (α / q') * g p.1 * h p.2
  have hK_nn : 0 ≤ K := fun p ↦
    mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (norm_nonneg _) _)) (hg_nn p.1)) (hh_nn p.2)
  have hlint_eq : (∫⁻ x : E, ∫⁻ y : E, ENNReal.ofReal (K (x, y))) =
      ENNReal.ofReal (∫ x : E, ∫ y : E, K (x, y)) := by
    rw [← lintegral_prod (fun p : E × E ↦ ENNReal.ofReal (K p))
        (ENNReal.measurable_ofReal.comp_aemeasurable h_int.aemeasurable),
      ← ofReal_integral_eq_lintegral_ofReal h_int (Filter.Eventually.of_forall hK_nn),
      integral_prod K h_int]
  have h_ineq := hlin g h hg_mem.aestronglyMeasurable.aemeasurable
    hh_mem.aestronglyMeasurable.aemeasurable hg_nn hh_nn
  change ENNReal.ofReal C * realSignedLpNorm g q' volume * realSignedLpNorm h p volume ≤
    ∫⁻ x : E, ∫⁻ y : E, ENNReal.ofReal (K (x, y)) at h_ineq
  rw [hlint_eq] at h_ineq
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h_ineq
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_pos.le,
    hto_boch hq'0 hg_nn hg_mem, hto_boch hp0 hh_nn hh_mem,
    ENNReal.toReal_ofReal (integral_nonneg fun x ↦ integral_nonneg fun y ↦ hK_nn (x, y))]
    at htoReal
  exact htoReal.trans (le_abs_self _)

/-- Positivity and finiteness of the sharp reversed Herbst constant `C_{n,α,p,q'}`. -/
theorem reversedHerbstBestConstant_pos_and_lt_top {n : ℕ} (hn : 1 ≤ n) {α p q' : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq'0 : 0 < q') (hq'1 : q' < 1) (hα : (n : ℝ) < α)
    (hcri : IsReversedHerbstCritical n α p q') :
    0 < reversedHerbstBestConstant n α p q' ∧ reversedHerbstBestConstant n α p q' < ⊤ := by
  let E := EuclideanSpace ℝ (Fin n)
  have : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  let q := negConjugate q'
  have hq_neg : q < 0 := negConjugate_neg hq'0 hq'1
  obtain ⟨C, hC_pos, hpot⟩ := herbstPotential_norm_bound hn hp0 hp1 hq'0 hq'1 hα hcri
  refine ⟨?_, ?_⟩
  · refine lt_of_lt_of_le (ENNReal.ofReal_pos.2 hC_pos) ?_
    rw [reversedHerbstBestConstant_def]
    refine le_iInf fun h ↦ le_iInf fun hh ↦ le_iInf fun hh_nn ↦ le_iInf fun hh_norm ↦ ?_
    have heq : realSignedLpNorm h p volume =
        signedLpNorm (fun y ↦ ENNReal.ofReal (h y)) p volume := by
      rw [realSignedLpNorm_def]; congr 1; ext y; rw [abs_of_nonneg (hh_nn y)]
    rw [realHerbstPotential_def]
    calc ENNReal.ofReal C
        = ENNReal.ofReal C * signedLpNorm (fun y ↦ ENNReal.ofReal (h y)) p volume := by
          rw [← heq, hh_norm, mul_one]
      _ ≤ signedLpNorm (herbstPotential n α q' (fun y ↦ ENNReal.ofReal (h y))) q volume :=
          hpot _ (ENNReal.measurable_ofReal.comp_aemeasurable hh)
  · let h_raw : E → ℝ := (ball (0 : E) 1).indicator 1
    have hvol_pos : 0 < volume (ball (0 : E) 1) := measure_ball_pos volume (0 : E) zero_lt_one
    have hvol_top : volume (ball (0 : E) 1) < ⊤ := measure_ball_lt_top
    have hnorm_raw : realSignedLpNorm h_raw p volume = volume (ball (0 : E) 1) ^ (1 / p) := by
      rw [realSignedLpNorm_def, signedLpNorm_def]; congr 1
      have hpt : (fun y : E ↦ ENNReal.ofReal |h_raw y| ^ p) = (ball (0 : E) 1).indicator 1 := by
        ext y; by_cases hy : y ∈ ball (0 : E) 1 <;> simp [h_raw, hy, ENNReal.zero_rpow_of_pos hp0]
      rw [hpt, lintegral_indicator_one measurableSet_ball]
    have hnorm_pos : 0 < realSignedLpNorm h_raw p volume := by
      rw [hnorm_raw]; exact ENNReal.rpow_pos hvol_pos hvol_top.ne
    have hnorm_ne_top : realSignedLpNorm h_raw p volume ≠ ⊤ := by
      rw [hnorm_raw]
      exact (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.2 hp0.le) hvol_top.ne).ne
    let c₀ : ℝ := (realSignedLpNorm h_raw p volume).toReal⁻¹
    have hc₀_pos : 0 < c₀ := inv_pos.2 (ENNReal.toReal_pos hnorm_pos.ne' hnorm_ne_top)
    let h₀ : E → ℝ := fun y ↦ c₀ * h_raw y
    have hh₀_meas : Measurable h₀ :=
      measurable_const.mul (measurable_one.indicator measurableSet_ball)
    have hh₀_nn : ∀ y, 0 ≤ h₀ y := fun y ↦
      mul_nonneg hc₀_pos.le (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y)
    have hh₀_norm : realSignedLpNorm h₀ p volume = 1 := by
      rw [realSignedLpNorm_const_mul hp0.ne' hc₀_pos.ne' volume, abs_of_pos hc₀_pos]
      dsimp only [c₀]
      rw [ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hnorm_pos.ne' hnorm_ne_top),
        ENNReal.ofReal_toReal hnorm_ne_top, ENNReal.inv_mul_cancel hnorm_pos.ne' hnorm_ne_top]
    refine (reversedHerbstBestConstant_le hh₀_meas.aemeasurable hh₀_nn hh₀_norm).trans_lt ?_
    rw [signedLpNorm_def]
    refine ennreal_rpow_lt_top_of_neg (one_div_neg.2 hq_neg) (ne_of_gt ?_)
    have hγ_pos : 0 < α / q' - (n : ℝ) := alpha_div_q'_sub_n_pos hq'0 hq'1 hα
    have hαq'_pos : 0 < α / q' := div_pos (lt_trans (by positivity) hα) hq'0
    let M : ℝ≥0∞ := ENNReal.ofReal (c₀ * (2 : ℝ) ^ (α / q' - (n : ℝ))) * volume (ball (0 : E) 1)
    have hM_top : M < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol_top
    have hV_ub : ∀ x ∈ ball (0 : E) 1, realHerbstPotential n α q' h₀ x ≤ M := fun x hx ↦ by
      rw [realHerbstPotential_apply, herbstPotential_apply]
      refine (lintegral_mono fun y ↦ ?_).trans_eq
        (lintegral_indicator_const measurableSet_ball
          (ENNReal.ofReal (c₀ * (2 : ℝ) ^ (α / q' - (n : ℝ)))))
      by_cases hy : y ∈ ball (0 : E) 1
      · rw [Set.indicator_of_mem hy]
        have hxy : ‖x - y‖ ≤ 2 := (norm_sub_le x y).trans (by
          linarith [mem_ball_zero_iff.1 hx, mem_ball_zero_iff.1 hy])
        have h1 : ‖x - y‖ ^ (α / q' - (n : ℝ)) ≤ (2 : ℝ) ^ (α / q' - (n : ℝ)) :=
          Real.rpow_le_rpow (norm_nonneg _) hxy hγ_pos.le
        have h2 : ‖y‖ ^ (α / q') ≤ 1 := by
          simpa using Real.rpow_le_rpow (norm_nonneg _) (mem_ball_zero_iff.1 hy).le hαq'_pos.le
        rw [show h₀ y = c₀ by simp [h₀, h_raw, hy],
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _),
          ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hc₀_pos.le)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc ‖x - y‖ ^ (α / q' - (n : ℝ)) * c₀ * ‖y‖ ^ (α / q')
            ≤ (2 : ℝ) ^ (α / q' - (n : ℝ)) * c₀ * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_right h1 hc₀_pos.le) h2
                (Real.rpow_nonneg (norm_nonneg _) _)
                (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hc₀_pos.le)
          _ = c₀ * (2 : ℝ) ^ (α / q' - (n : ℝ)) := by ring
      · simp [h₀, h_raw, hy]
    refine lt_of_lt_of_le ?_ ((setLIntegral_mono' measurableSet_ball fun x hx ↦
      ENNReal.rpow_le_rpow_of_nonpos (hV_ub x hx) hq_neg.le).trans
      (setLIntegral_le_lintegral (ball (0 : E) 1) _))
    rw [setLIntegral_const]
    have hM_pos : 0 < M := ENNReal.mul_pos (ENNReal.ofReal_pos.2 (mul_pos hc₀_pos
      (Real.rpow_pos_of_pos (by norm_num) _))).ne' hvol_pos.ne'
    exact ENNReal.mul_pos (ENNReal.rpow_pos hM_pos hM_top.ne).ne' hvol_pos.ne'

/-- Sharp-constant reversed Herbst potential bound on `ℝⁿ`: for every nonnegative `h ∈ L^p(ℝⁿ)`,
`C_{n,α,p,q'} * ‖h‖_{L^p(ℝⁿ)} ≤ ‖V_α(h)‖_{L^q(ℝⁿ)}` where `C_{n,α,p,q'}` is the variational
infimum `reversedHerbstBestConstant n α p q'` (`\eqref{cc1}`). -/
theorem herbstPotential_norm_bound_bestConstant (n : ℕ) (α p q' : ℝ)
    (hp0 : 0 < p) (hq'0 : 0 < q') (hq'1 : q' < 1)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : AEMeasurable h volume) (hh_nn : ∀ y, 0 ≤ h y)
    (hh_lt : realSignedLpNorm h p volume < ⊤) :
    reversedHerbstBestConstant n α p q' * realSignedLpNorm h p volume ≤
      signedLpNorm (realHerbstPotential n α q' h) (negConjugate q') volume := by
  let q := negConjugate q'
  have hq_neg : q < 0 := negConjugate_neg hq'0 hq'1
  rcases eq_or_ne (realSignedLpNorm h p volume) 0 with h0 | hne0
  · simp [h0]
  · have hpos : 0 < realSignedLpNorm h p volume := pos_iff_ne_zero.2 hne0
    let c : ℝ := (realSignedLpNorm h p volume).toReal
    have hc_pos : 0 < c := ENNReal.toReal_pos hne0 hh_lt.ne
    have hc_enn : ENNReal.ofReal c = realSignedLpNorm h p volume := ENNReal.ofReal_toReal hh_lt.ne
    let h₁ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ c⁻¹ * h y
    have hh₁_meas : AEMeasurable h₁ volume := hh.const_mul c⁻¹
    have hh₁_nn : ∀ y, 0 ≤ h₁ y := fun y ↦ mul_nonneg (inv_nonneg.2 hc_pos.le) (hh_nn y)
    have hh₁_norm : realSignedLpNorm h₁ p volume = 1 := by
      rw [realSignedLpNorm_const_mul hp0.ne' (inv_ne_zero hc_pos.ne') volume,
        abs_of_pos (inv_pos.2 hc_pos), ENNReal.ofReal_inv_of_pos hc_pos, hc_enn,
        ENNReal.inv_mul_cancel hne0 hh_lt.ne]
    have hpot_scale : realHerbstPotential n α q' h₁ =
        fun x ↦ ENNReal.ofReal c⁻¹ * realHerbstPotential n α q' h x := by
      ext x
      simp only [realHerbstPotential_apply, herbstPotential_apply, h₁]
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun y ↦ ?_
      rw [ENNReal.ofReal_mul (inv_nonneg.2 hc_pos.le)]
      ring
    have hnorm_scale : signedLpNorm (realHerbstPotential n α q' h₁) q volume =
        ENNReal.ofReal c⁻¹ * signedLpNorm (realHerbstPotential n α q' h) q volume := by
      rw [hpot_scale]
      exact signedLpNorm_const_mul hq_neg.ne
        (ENNReal.ofReal_pos.2 (inv_pos.2 hc_pos)).ne' ENNReal.ofReal_ne_top volume
    have hbest := reversedHerbstBestConstant_le (α := α) (q' := q') hh₁_meas hh₁_nn hh₁_norm
    rw [hnorm_scale] at hbest
    have hmul := mul_le_mul_right hbest (ENNReal.ofReal c)
    rw [← mul_assoc, ← ENNReal.ofReal_mul hc_pos.le, mul_inv_cancel₀ hc_pos.ne',
      ENNReal.ofReal_one, one_mul, hc_enn, mul_comm] at hmul
    exact hmul

/-- Sharp-constant **Reversed Herbst inequality** (`ℝ≥0∞` form) with explicit variational
constant `C_{n,α,p,q'} = reversedHerbstBestConstant n α p q'`. -/
theorem reversed_herbst_inequality_lintegral_bestConstant (n : ℕ) (α p q' : ℝ)
    (hp0 : 0 < p) (hq'0 : 0 < q') (hq'1 : q' < 1)
    {g h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : AEMeasurable g volume) (hh : AEMeasurable h volume)
    (hg_nn : ∀ x, 0 ≤ g x) (hh_nn : ∀ y, 0 ≤ h y)
    (hh_lt : realSignedLpNorm h p volume < ⊤) :
    reversedHerbstBestConstant n α p q' * realSignedLpNorm g q' volume *
        realSignedLpNorm h p volume ≤
      ∫⁻ x : EuclideanSpace ℝ (Fin n), ∫⁻ y : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (‖x - y‖ ^ (α / q' - (n : ℝ)) * ‖y‖ ^ (α / q') * g x * h y) := by
  let g₀ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (g x)
  let h₀ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (h y)
  have hg₀ : AEMeasurable g₀ volume := ENNReal.measurable_ofReal.comp_aemeasurable hg
  have hh₀ : AEMeasurable h₀ volume := ENNReal.measurable_ofReal.comp_aemeasurable hh
  have hg_eq : realSignedLpNorm g q' volume = signedLpNorm g₀ q' volume := by
    rw [realSignedLpNorm_def]; congr 1; ext x; rw [abs_of_nonneg (hg_nn x)]
  have hholder := signedLpNorm_mul_le_lintegral hq'0 hq'1
    (by linarith [one_div_negConjugate_add q'] : 1 / q' + 1 / negConjugate q' = 1)
    hg₀ (aemeasurable_herbstPotential α q' hh₀)
  have hrhs_eq : (∫⁻ x : EuclideanSpace ℝ (Fin n), g₀ x * herbstPotential n α q' h₀ x) =
      ∫⁻ x : EuclideanSpace ℝ (Fin n), ∫⁻ y : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (‖x - y‖ ^ (α / q' - (n : ℝ)) * ‖y‖ ^ (α / q') * g x * h y) := by
    refine lintegral_congr fun x ↦ ?_
    rw [herbstPotential_apply, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun y ↦ ?_
    dsimp only [g₀, h₀]
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _),
      ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hh_nn y)),
      ← ENNReal.ofReal_mul (hg_nn x)]
    congr 1; ring
  have hpot := herbstPotential_norm_bound_bestConstant n α p q' hp0 hq'0 hq'1 hh hh_nn hh_lt
  rw [realHerbstPotential_def] at hpot
  rw [hg_eq, ← hrhs_eq]
  calc reversedHerbstBestConstant n α p q' * signedLpNorm g₀ q' volume *
        realSignedLpNorm h p volume
      = signedLpNorm g₀ q' volume *
          (reversedHerbstBestConstant n α p q' * realSignedLpNorm h p volume) := by ring
    _ ≤ signedLpNorm g₀ q' volume *
          signedLpNorm (herbstPotential n α q' h₀) (negConjugate q') volume :=
        mul_le_mul_right hpot _
    _ ≤ ∫⁻ x, g₀ x * herbstPotential n α q' h₀ x := hholder

/-- Sharp-constant **Reversed Herbst inequality** (Bochner integral form): for `1 ≤ n`,
`p ∈ (0, 1)`, `q' ∈ (0, 1)`, `α > n` satisfying `IsReversedHerbstCritical n α p q'`, the positive
variational constant `C_{n,α,p,q'} = (reversedHerbstBestConstant n α p q').toReal` satisfies
`C_{n,α,p,q'} * (∫ g^{q'})^{1/q'} * (∫ h^p)^{1/p} ≤`
`|∫ x, ∫ y, ‖x - y‖^{α/q' - n} ‖y‖^{α/q'} g(x) h(y)|`
for all nonnegative `g ∈ L^{q'}(ℝⁿ)` and `h ∈ L^p(ℝⁿ)` with integrable kernel pairing. -/
theorem reversed_herbst_inequality_bestConstant {n : ℕ} (hn : 1 ≤ n) {α p q' : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq'0 : 0 < q') (hq'1 : q' < 1) (hα : (n : ℝ) < α)
    (hcri : IsReversedHerbstCritical n α p q') :
    let C := (reversedHerbstBestConstant n α p q').toReal
    0 < C ∧
      ∀ (g h : EuclideanSpace ℝ (Fin n) → ℝ),
        (∀ x, 0 ≤ g x) → (∀ y, 0 ≤ h y) →
        MemLp g (ENNReal.ofReal q') volume → MemLp h (ENNReal.ofReal p) volume →
        Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          ‖p.1 - p.2‖ ^ (α / q' - (n : ℝ)) * ‖p.2‖ ^ (α / q') * g p.1 * h p.2)
          (volume.prod volume) →
        C * (∫ x : EuclideanSpace ℝ (Fin n), g x ^ q') ^ (1 / q') *
            (∫ y : EuclideanSpace ℝ (Fin n), h y ^ p) ^ (1 / p) ≤
          |∫ x : EuclideanSpace ℝ (Fin n), ∫ y : EuclideanSpace ℝ (Fin n),
            ‖x - y‖ ^ (α / q' - (n : ℝ)) * ‖y‖ ^ (α / q') * g x * h y| := by
  obtain ⟨hbest_pos, hbest_top⟩ :=
    reversedHerbstBestConstant_pos_and_lt_top hn hp0 hp1 hq'0 hq'1 hα hcri
  let C := (reversedHerbstBestConstant n α p q').toReal
  have hC_pos : 0 < C := ENNReal.toReal_pos hbest_pos.ne' hbest_top.ne
  refine ⟨hC_pos, fun g h hg_nn hh_nn hg_mem hh_mem h_int ↦ ?_⟩
  let E := EuclideanSpace ℝ (Fin n)
  have hto_boch : ∀ {f : E → ℝ} {r : ℝ} (hr0 : 0 < r) (hf_nn : ∀ x, 0 ≤ f x)
      (hf_mem : MemLp f (ENNReal.ofReal r) volume),
      (realSignedLpNorm f r volume).toReal = (∫ x : E, f x ^ r) ^ (1 / r) := by
    intro f r hr0 hf_nn hf_mem
    have hlt : ∫⁻ x : E, ENNReal.ofReal (f x) ^ r < ⊤ := by
      have h1 : realSignedLpNorm f r volume < ⊤ := by
        rw [realSignedLpNorm_eq_eLpNorm hr0 hf_mem.aestronglyMeasurable]
        exact hf_mem.eLpNorm_lt_top
      rw [realSignedLpNorm_def, signedLpNorm_def,
        show (∫⁻ x : E, ENNReal.ofReal |f x| ^ r) = ∫⁻ x : E, ENNReal.ofReal (f x) ^ r from
          lintegral_congr fun x ↦ by rw [abs_of_nonneg (hf_nn x)]] at h1
      by_contra htop; rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.2 hr0)] at h1
      exact lt_irrefl _ h1
    exact realSignedLpNorm_toReal_eq hr0.ne' hf_mem.aestronglyMeasurable.aemeasurable
      (Filter.Eventually.of_forall hf_nn) hlt
  have hh_lt : realSignedLpNorm h p volume < ⊤ := by
    rw [realSignedLpNorm_eq_eLpNorm hp0 hh_mem.aestronglyMeasurable]
    exact hh_mem.eLpNorm_lt_top
  let K : E × E → ℝ := fun p ↦
    ‖p.1 - p.2‖ ^ (α / q' - (n : ℝ)) * ‖p.2‖ ^ (α / q') * g p.1 * h p.2
  have hK_nn : 0 ≤ K := fun p ↦
    mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (norm_nonneg _) _)) (hg_nn p.1)) (hh_nn p.2)
  have hlint_eq : (∫⁻ x : E, ∫⁻ y : E, ENNReal.ofReal (K (x, y))) =
      ENNReal.ofReal (∫ x : E, ∫ y : E, K (x, y)) := by
    rw [← lintegral_prod (fun p : E × E ↦ ENNReal.ofReal (K p))
        (ENNReal.measurable_ofReal.comp_aemeasurable h_int.aemeasurable),
      ← ofReal_integral_eq_lintegral_ofReal h_int (Filter.Eventually.of_forall hK_nn),
      integral_prod K h_int]
  have h_ineq := reversed_herbst_inequality_lintegral_bestConstant n α p q' hp0 hq'0 hq'1
    hg_mem.aestronglyMeasurable.aemeasurable hh_mem.aestronglyMeasurable.aemeasurable
    hg_nn hh_nn hh_lt
  change reversedHerbstBestConstant n α p q' * realSignedLpNorm g q' volume *
      realSignedLpNorm h p volume ≤
    ∫⁻ x : E, ∫⁻ y : E, ENNReal.ofReal (K (x, y)) at h_ineq
  rw [hlint_eq] at h_ineq
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h_ineq
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
    hto_boch hq'0 hg_nn hg_mem, hto_boch hp0 hh_nn hh_mem,
    ENNReal.toReal_ofReal (integral_nonneg fun x ↦ integral_nonneg fun y ↦ hK_nn (x, y))]
    at htoReal
  exact htoReal.trans (le_abs_self _)

end Papers.arxiv_2607_05928

end
