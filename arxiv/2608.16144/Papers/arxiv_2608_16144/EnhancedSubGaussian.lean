module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen Fu, Jiange Li, "Central limit theorem
   in Rényi divergence for lattice random variables", arXiv:2608.16144,
   https://arxiv.org/abs/2608.16144. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_16144/README.md.
-/

public import Papers.arxiv_2608_16144.Basic
public import Papers.arxiv_2608_16144.DivergenceBridges
public import Mathlib.Probability.Moments.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.MGFAnalytic

/-!
# Enhanced Sub-Gaussianity and Discrete Gaussian Smoothing

This module formalizes Section 5 of Zhen Fu and Jiange Li, *"Central limit theorem in Rényi
divergence for lattice random variables"* (`arXiv:2608.16144`):

## Main declarations

* `Papers.arxiv_2608_16144.latticeHeatNormConst` ($C_{n,t}$),
  `Papers.arxiv_2608_16144.summable_latticeHeatNormConst`,
  `Papers.arxiv_2608_16144.latticeHeatNormConst_pos`, and
  `Papers.arxiv_2608_16144.latticeHeatNormConst_le`.
* `Papers.arxiv_2608_16144.latticeLpNorm` ($\Vert f \Vert_\alpha$) and
  `Papers.arxiv_2608_16144.latticeGaussSmooth` ($T_{n,t} f$).
* `Papers.arxiv_2608_16144.prop_Gaussian_smooth`: $\ell^\alpha$-contraction,
  $\ell^\alpha \to \ell^\infty$ bound, and $\ell^\alpha \to \ell^\gamma$ interpolation bound for
  $T_{n,t}$.
* `Papers.arxiv_2608_16144.prop_subGaussian_critical`: critical-exponent sub-Gaussianity
  $\mathbb{E} \exp(U_n^2 / (2\beta)) \le ((h + \sqrt{2\beta}) Q_{n_0}^{-1}
  e^{D_\alpha(\nu \Vert Z_{n_0})})^{n/\beta}$ for $n \ge \alpha$.
* `Papers.arxiv_2608_16144.integrable_exp_mul_of_renyiDiv_lt_top`: finite MGF at every real
  order when $D_\alpha(S_{n_0} \Vert Z_{n_0}) < \infty$.
* `Papers.arxiv_2608_16144.coro_integrability`: global $L^{\ell n_0}$ integrability and bound
  for $\psi(t) = \mathbb{E}[e^{t X}] e^{-\beta t^2 / 2}$ whenever $\ell \ge \alpha$.

## Source correspondence

* Section 5 (`sec:enhanced sub-Gaussianity`, `prop:Gaussian smooth`,
  `prop:sub-Gaussian-cricical`, `coro:integrability`) of
  `Renyi_CLT.tex` (`arXiv:2608.16144`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set InformationTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_16144

private lemma aemeasurable_normalizedSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) P) (n : ℕ) :
    AEMeasurable (normalizedSum X n) P := by
  rw [show normalizedSum X n = fun ω ↦ (∑ i ∈ Finset.range n, X i ω) / Real.sqrt n from
    funext (normalizedSum_def X n)]
  exact (Finset.aemeasurable_fun_sum _ fun i _ ↦ hX i).div_const _

/-! ### 1. Discrete Gaussian Smoothing Operator on `ℓ^α(L_n)` -/

private lemma summable_exp_neg_mul_int_sq {c : ℝ} (hc : 0 < c) :
    Summable fun k : ℤ ↦ Real.exp (-c * (k : ℝ) ^ 2) := by
  have hgeom : Summable fun n : ℕ ↦ (Real.exp (-c)) ^ n :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))
  have hnat : Summable fun n : ℕ ↦ Real.exp (-c * |((n : ℤ) : ℝ)|) :=
    hgeom.congr fun n ↦ by
      rw [← Real.exp_nat_mul]
      simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), mul_comm]
  have hint_abs : Summable fun k : ℤ ↦ Real.exp (-c * |(k : ℝ)|) :=
    summable_int_iff_summable_nat_and_neg.mpr ⟨hnat, by simpa using hnat⟩
  refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun k ↦ ?_) hint_abs
  refine Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ?_ (neg_nonpos.mpr hc.le))
  rw [← sq_abs (k : ℝ)]
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    nlinarith

/-- Normalizing constant `C_{n,t} = ∑' k : ℤ, exp(-k^2 * δ_n^2 / (2 * t))` of the discrete
Gaussian smoothing operator. -/
def latticeHeatNormConst (h : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑' k : ℤ, Real.exp (-(k : ℝ) ^ 2 * (latticeSpanN h n) ^ 2 / (2 * t))

/-- Definitional unfolding of `latticeHeatNormConst`. -/
theorem latticeHeatNormConst_def (h : ℝ) (n : ℕ) (t : ℝ) :
    latticeHeatNormConst h n t =
      ∑' k : ℤ, Real.exp (-(k : ℝ) ^ 2 * (latticeSpanN h n) ^ 2 / (2 * t)) := rfl

/-- Summability of the discrete Gaussian smoothing kernel weights. -/
theorem summable_latticeHeatNormConst {h : ℝ} (hh : 0 < h) {n : ℕ} (hn : 0 < n)
    {t : ℝ} (ht : 0 < t) :
    Summable fun k : ℤ ↦ Real.exp (-(k : ℝ) ^ 2 * (latticeSpanN h n) ^ 2 / (2 * t)) := by
  have hc : 0 < (latticeSpanN h n) ^ 2 / (2 * t) :=
    div_pos (sq_pos_of_pos (latticeSpanN_pos hh hn)) (by positivity)
  exact (summable_exp_neg_mul_int_sq hc).congr fun k ↦ by ring_nf

/-- Strict positivity of `latticeHeatNormConst h n t` when `0 < h`, `0 < n`, and `0 < t`. -/
theorem latticeHeatNormConst_pos {h : ℝ} (hh : 0 < h) {n : ℕ} (hn : 0 < n)
    {t : ℝ} (ht : 0 < t) : 0 < latticeHeatNormConst h n t := by
  rw [latticeHeatNormConst_def]
  exact (summable_latticeHeatNormConst hh hn ht).tsum_pos
    (fun _ ↦ (Real.exp_pos _).le) 0 (Real.exp_pos _)

private lemma summable_gaussKernel_left {h : ℝ} (hh : 0 < h) {n : ℕ} (hn : 0 < n)
    {t : ℝ} (ht : 0 < t) (j : ℤ) :
    Summable fun k : ℤ ↦ Real.exp (-((k - j : ℝ) ^ 2 * (latticeSpanN h n) ^ 2) / (2 * t)) := by
  refine ((summable_latticeHeatNormConst hh hn ht).comp_injective
    (Equiv.subRight j).injective).congr fun k ↦ ?_
  simp [Equiv.subRight_apply]

private lemma summable_gaussKernel_right {h : ℝ} (hh : 0 < h) {n : ℕ} (hn : 0 < n)
    {t : ℝ} (ht : 0 < t) (k : ℤ) :
    Summable fun j : ℤ ↦ Real.exp (-((k - j : ℝ) ^ 2 * (latticeSpanN h n) ^ 2) / (2 * t)) := by
  refine ((summable_latticeHeatNormConst hh hn ht).comp_injective
    (Equiv.subLeft k).injective).congr fun j ↦ ?_
  simp [Equiv.subLeft_apply]

private lemma tsum_gaussKernel_left (h : ℝ) (n : ℕ) (t : ℝ) (j : ℤ) :
    ∑' k : ℤ, Real.exp (-((k - j : ℝ) ^ 2 * (latticeSpanN h n) ^ 2) / (2 * t)) =
      latticeHeatNormConst h n t := by
  rw [latticeHeatNormConst_def, ← (Equiv.subRight j).tsum_eq
    (fun k : ℤ ↦ Real.exp (-(k : ℝ) ^ 2 * (latticeSpanN h n) ^ 2 / (2 * t)))]
  exact tsum_congr fun k ↦ by simp [Equiv.subRight_apply]

private lemma tsum_gaussKernel_right (h : ℝ) (n : ℕ) (t : ℝ) (k : ℤ) :
    ∑' j : ℤ, Real.exp (-((k - j : ℝ) ^ 2 * (latticeSpanN h n) ^ 2) / (2 * t)) =
      latticeHeatNormConst h n t := by
  rw [latticeHeatNormConst_def, ← (Equiv.subLeft k).tsum_eq
    (fun j : ℤ ↦ Real.exp (-(j : ℝ) ^ 2 * (latticeSpanN h n) ^ 2 / (2 * t)))]
  exact tsum_congr fun j ↦ by simp [Equiv.subLeft_apply]

/-- Monotone-comparison upper bound `C_{n,t} ≤ 1 + √(2π t) / δ_n`. -/
theorem latticeHeatNormConst_le {h : ℝ} (hh : 0 < h) {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t) :
    latticeHeatNormConst h n t ≤ 1 + Real.sqrt (2 * Real.pi * t) / latticeSpanN h n := by
  let δ : ℝ := latticeSpanN h n
  have hδ : 0 < δ := latticeSpanN_pos hh hn
  let c : ℝ := δ ^ 2 / (2 * t)
  have hc : 0 < c := div_pos (sq_pos_of_pos hδ) (by positivity)
  let g : ℝ → ℝ := fun s ↦ Real.exp (-c * s ^ 2)
  have hg_even : Function.Even (fun k : ℤ ↦ g (k : ℝ)) := fun k ↦ by simp [g]
  have hg_sum : Summable fun k : ℤ ↦ g (k : ℝ) := summable_exp_neg_mul_int_sq hc
  have hsplit : latticeHeatNormConst h n t = 1 + 2 * ∑' m : ℕ, g ((m + 1 : ℕ) : ℝ) := by
    rw [latticeHeatNormConst_def]
    have hfun : (fun k : ℤ ↦ Real.exp (-(k : ℝ) ^ 2 * δ ^ 2 / (2 * t))) =
        fun k : ℤ ↦ g (k : ℝ) := funext fun k ↦ by simp only [g, c]; ring_nf
    rw [hfun, tsum_int_eq_zero_add_two_mul_tsum_pnat hg_even hg_sum, nsmul_eq_mul]
    simp only [Int.cast_natCast, Nat.cast_ofNat]
    rw [tsum_pnat_eq_tsum_succ (f := fun m : ℕ ↦ g (m : ℝ))]
    simp [g]
  have hg_anti : AntitoneOn g (Set.Ici 0) := fun x hx y hy hxy ↦
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (by nlinarith [Set.mem_Ici.mp hx, Set.mem_Ici.mp hy]) (neg_nonpos.mpr hc.le))
  have hg_int : Integrable g volume := integrable_exp_neg_mul_sq hc
  let I : ℕ → Set ℝ := fun m ↦ Set.Ioc (m : ℝ) ((m : ℝ) + 1)
  have hI_meas : ∀ m : ℕ, MeasurableSet (I m) := fun _ ↦ measurableSet_Ioc
  have hI_disj : Pairwise fun i j ↦ Disjoint (I i) (I j) := fun i j hij ↦ by
    rcases lt_or_gt_of_ne hij with hlt | hgt <;> refine Set.disjoint_left.mpr fun x h1 h2 ↦ ?_
    · have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
      linarith [h1.2, h2.1]
    · have : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hgt
      linarith [h2.2, h1.1]
  have hI_union : (⋃ m : ℕ, I m) = Set.Ioi (0 : ℝ) := by
    ext x; simp only [Set.mem_iUnion, I, Set.mem_Ioc, Set.mem_Ioi]
    refine ⟨fun ⟨m, h1, _⟩ ↦ lt_of_le_of_lt (Nat.cast_nonneg m) h1, fun hx ↦ ?_⟩
    have hpos : 1 ≤ Nat.ceil x := Nat.ceil_pos.mpr hx
    refine ⟨Nat.ceil x - 1, ?_, ?_⟩ <;> rw [Nat.cast_sub hpos, Nat.cast_one]
    · linarith [Nat.ceil_lt_add_one hx.le]
    · linarith [Nat.le_ceil x]
  have hterm_le : ∀ m : ℕ, g ((m + 1 : ℕ) : ℝ) ≤ ∫ s in I m, g s := fun m ↦ by
    have hvol : volume.real (I m) = 1 := by
      simp [I, Real.volume_real_Ioc_of_le (by linarith : (m : ℝ) ≤ (m : ℝ) + 1)]
    rw [← show ∫ _ in I m, g ((m + 1 : ℕ) : ℝ) = g ((m + 1 : ℕ) : ℝ) by
      rw [setIntegral_const, hvol, smul_eq_mul, one_mul]]
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      hg_int.integrableOn measurableSet_Ioc fun s hs ↦ hg_anti
        (lt_of_le_of_lt (Nat.cast_nonneg m) hs.1).le (Nat.cast_nonneg _)
        (by exact_mod_cast (by simpa using hs.2))
  have hnat_sum : Summable fun m : ℕ ↦ g ((m + 1 : ℕ) : ℝ) :=
    (summable_nat_add_iff 1).mpr (summable_int_iff_summable_nat_and_neg.mp hg_sum).1
  have h_on : IntegrableOn g (⋃ m : ℕ, I m) := hI_union ▸ hg_int.integrableOn
  have hle_int : ∑' m : ℕ, g ((m + 1 : ℕ) : ℝ) ≤ ∫ s in Set.Ioi (0 : ℝ), g s :=
    (hnat_sum.tsum_le_tsum hterm_le
      (MeasureTheory.hasSum_integral_iUnion hI_meas hI_disj h_on).summable).trans_eq
        (by rw [← hI_union]; exact (MeasureTheory.integral_iUnion hI_meas hI_disj
          hg_int.integrableOn).symm)
  have hgauss : 2 * ∫ s in Set.Ioi (0 : ℝ), g s = Real.sqrt (2 * Real.pi * t) / δ := by
    have hpi : Real.pi / c = (2 * Real.pi * t) / δ ^ 2 := by
      simp only [c]; field_simp [hδ.ne', ht.ne']
    change 2 * ∫ s in Set.Ioi (0 : ℝ), Real.exp (-c * s ^ 2) = _
    rw [integral_gaussian_Ioi c, mul_div_cancel₀ _ two_ne_zero, hpi,
      Real.sqrt_div (by positivity), Real.sqrt_sq hδ.le]
  linarith

/-- Discrete `ℓ^α(ℤ)` norm `‖f‖_α = (∑' k : ℤ, |f k| ^ α) ^ (1 / α)`. -/
def latticeLpNorm (α : ℝ) (f : ℤ → ℝ) : ℝ :=
  (∑' k : ℤ, |f k| ^ α) ^ (1 / α)

/-- Definitional unfolding of `latticeLpNorm`. -/
theorem latticeLpNorm_def (α : ℝ) (f : ℤ → ℝ) :
    latticeLpNorm α f = (∑' k : ℤ, |f k| ^ α) ^ (1 / α) := rfl

/-- Nonnegativity of `latticeLpNorm α f`. -/
theorem latticeLpNorm_nonneg (α : ℝ) (f : ℤ → ℝ) : 0 ≤ latticeLpNorm α f :=
  Real.rpow_nonneg (tsum_nonneg fun k ↦ Real.rpow_nonneg (abs_nonneg (f k)) α) _

/-- Discrete Gaussian smoothing operator `T_{n,t}` on `ℓ^α(L_n)`:
`T_{n,t} f (k) = C_{n,t}⁻¹ * ∑' j : ℤ, exp(-((k - j) * δ_n)^2 / (2 * t)) * f j`. -/
def latticeGaussSmooth (h : ℝ) (n : ℕ) (t : ℝ) (f : ℤ → ℝ) (k : ℤ) : ℝ :=
  (latticeHeatNormConst h n t)⁻¹ *
    ∑' j : ℤ, Real.exp (-((k - j : ℝ) ^ 2 * (latticeSpanN h n) ^ 2) / (2 * t)) * f j

/-- Definitional unfolding of `latticeGaussSmooth`. -/
theorem latticeGaussSmooth_def (h : ℝ) (n : ℕ) (t : ℝ) (f : ℤ → ℝ) (k : ℤ) :
    latticeGaussSmooth h n t f k =
      (latticeHeatNormConst h n t)⁻¹ *
        ∑' j : ℤ, Real.exp (-((k - j : ℝ) ^ 2 * (latticeSpanN h n) ^ 2) / (2 * t)) * f j := rfl

private lemma holderConjugate_of_one_lt {α β : ℝ} (hα : 1 < α) (hβ : β = α / (α - 1)) :
    Real.HolderConjugate α β := by
  refine Real.holderConjugate_iff.mpr ⟨hα, ?_⟩
  have hα0 : α ≠ 0 := (zero_lt_one.trans hα).ne'
  have hα1 : α - 1 ≠ 0 := (sub_pos.mpr hα).ne'
  rw [hβ]; field_simp [hα0, hα1]; ring

private lemma gaussKernel_rpow_eq {h : ℝ} (n : ℕ) {t : ℝ} (ht : 0 < t) {β : ℝ} (hβ : 0 < β)
    (k j : ℤ) :
    (Real.exp (-((k - j : ℝ) ^ 2 * (latticeSpanN h n) ^ 2) / (2 * t))) ^ β =
      Real.exp (-((k - j : ℝ) ^ 2 * (latticeSpanN h n) ^ 2) / (2 * (t / β))) := by
  rw [← Real.exp_mul]; congr 1; field_simp [ht.ne', hβ.ne']

private lemma summable_gaussKernel_mul_abs {α β h : ℝ} (hα : 1 < α) (hβ : β = α / (α - 1))
    (hh : 0 < h) {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t) {f : ℤ → ℝ}
    (hf : Summable fun k : ℤ ↦ |f k| ^ α) (k : ℤ) :
    Summable fun j : ℤ ↦
      Real.exp (-((k - j : ℝ) ^ 2 * (latticeSpanN h n) ^ 2) / (2 * t)) * |f j| := by
  have hpq := holderConjugate_of_one_lt hα hβ
  have hK_sum : Summable fun j : ℤ ↦
      (Real.exp (-((k - j : ℝ) ^ 2 * (latticeSpanN h n) ^ 2) / (2 * t))) ^ β := by
    simp_rw [gaussKernel_rpow_eq n ht hpq.symm.pos k]
    exact summable_gaussKernel_right hh hn (div_pos ht hpq.symm.pos) k
  exact Real.summable_mul_of_Lp_Lq_of_nonneg hpq.symm
    (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ abs_nonneg _) hK_sum hf

private lemma abs_tsum_gaussKernel_mul_le {α β h : ℝ} (hα : 1 < α) (hβ : β = α / (α - 1))
    (hh : 0 < h) {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t) {f : ℤ → ℝ}
    (hf : Summable fun k : ℤ ↦ |f k| ^ α) (k : ℤ) :
    |∑' j : ℤ, Real.exp (-((k - j : ℝ) ^ 2 * (latticeSpanN h n) ^ 2) / (2 * t)) * f j| ≤
      ∑' j : ℤ, Real.exp (-((k - j : ℝ) ^ 2 * (latticeSpanN h n) ^ 2) / (2 * t)) * |f j| := by
  have hnorm_sum : Summable fun j : ℤ ↦
      ‖Real.exp (-((k - j : ℝ) ^ 2 * (latticeSpanN h n) ^ 2) / (2 * t)) * f j‖ :=
    (summable_gaussKernel_mul_abs hα hβ hh hn ht hf k).congr fun j ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  simpa [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)] using
    norm_tsum_le_tsum_norm hnorm_sum

private lemma abs_latticeGaussSmooth_le {α β h : ℝ} (hα : 1 < α) (hβ : β = α / (α - 1))
    (hh : 0 < h) {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t) {f : ℤ → ℝ}
    (hf : Summable fun k : ℤ ↦ |f k| ^ α) (k : ℤ) :
    |latticeGaussSmooth h n t f k| ≤
      ((latticeHeatNormConst h n (t / β)) ^ (1 / β) / latticeHeatNormConst h n t) *
        latticeLpNorm α f := by
  have hpq := holderConjugate_of_one_lt hα hβ
  have hC_pos : 0 < latticeHeatNormConst h n t := latticeHeatNormConst_pos hh hn ht
  have hK_sum : Summable fun j : ℤ ↦
      (Real.exp (-((k - j : ℝ) ^ 2 * (latticeSpanN h n) ^ 2) / (2 * t))) ^ β := by
    simp_rw [gaussKernel_rpow_eq n ht hpq.symm.pos k]
    exact summable_gaussKernel_right hh hn (div_pos ht hpq.symm.pos) k
  have hhold := Real.inner_le_Lp_mul_Lq_tsum_of_nonneg hpq
    (fun j ↦ abs_nonneg (f j)) (fun _ ↦ (Real.exp_pos _).le) hf hK_sum
  have hK_tsum : (∑' j : ℤ,
      (Real.exp (-((k - j : ℝ) ^ 2 * (latticeSpanN h n) ^ 2) / (2 * t))) ^ β) =
      latticeHeatNormConst h n (t / β) := by
    simp_rw [gaussKernel_rpow_eq n ht hpq.symm.pos k]
    exact tsum_gaussKernel_right h n (t / β) k
  rw [latticeGaussSmooth_def, abs_mul, abs_of_nonneg (inv_nonneg.mpr hC_pos.le)]
  calc (latticeHeatNormConst h n t)⁻¹ *
        |∑' j : ℤ, Real.exp (-((k - j : ℝ) ^ 2 * (latticeSpanN h n) ^ 2) / (2 * t)) * f j|
      ≤ (latticeHeatNormConst h n t)⁻¹ *
          ∑' j : ℤ, Real.exp (-((k - j : ℝ) ^ 2 * (latticeSpanN h n) ^ 2) / (2 * t)) * |f j| :=
        mul_le_mul_of_nonneg_left (abs_tsum_gaussKernel_mul_le hα hβ hh hn ht hf k)
          (inv_nonneg.mpr hC_pos.le)
    _ = (latticeHeatNormConst h n t)⁻¹ *
          ∑' j : ℤ, |f j| * Real.exp (-((k - j : ℝ) ^ 2 * (latticeSpanN h n) ^ 2) / (2 * t)) :=
        congrArg _ (tsum_congr fun j ↦ mul_comm _ _)
    _ ≤ (latticeHeatNormConst h n t)⁻¹ *
          ((∑' j : ℤ, |f j| ^ α) ^ (1 / α) *
            (∑' j : ℤ, (Real.exp (-((k - j : ℝ) ^ 2 * (latticeSpanN h n) ^ 2) /
              (2 * t))) ^ β) ^ (1 / β)) :=
        mul_le_mul_of_nonneg_left hhold (inv_nonneg.mpr hC_pos.le)
    _ = ((latticeHeatNormConst h n (t / β)) ^ (1 / β) / latticeHeatNormConst h n t) *
          latticeLpNorm α f := by rw [hK_tsum, ← latticeLpNorm_def]; ring

private lemma holder_rpow_tsum_weight {α β : ℝ} (hpq : Real.HolderConjugate α β)
    {w f : ℤ → ℝ} (hw : ∀ j, 0 ≤ w j) (hf : ∀ j, 0 ≤ f j)
    (hw_sum : Summable w) (hw_tsum : ∑' j, w j = 1)
    (hwf_sum : Summable fun j ↦ w j * f j ^ α) :
    (∑' j, w j * f j) ^ α ≤ ∑' j, w j * f j ^ α := by
  have hα_pos : 0 < α := hpq.pos
  have hβ_pos : 0 < β := hpq.symm.pos
  have hhold := Real.inner_le_Lp_mul_Lq_tsum_of_nonneg hpq
    (fun j ↦ mul_nonneg (Real.rpow_nonneg (hw j) _) (hf j))
    (fun j ↦ Real.rpow_nonneg (hw j) _)
    (hwf_sum.congr fun j ↦ by
      rw [Real.mul_rpow (Real.rpow_nonneg (hw j) _) (hf j), ← Real.rpow_mul (hw j),
        one_div_mul_cancel hα_pos.ne', Real.rpow_one])
    (hw_sum.congr fun j ↦ by
      rw [← Real.rpow_mul (hw j), one_div_mul_cancel hβ_pos.ne', Real.rpow_one])
  have hlhs : (∑' j, (w j ^ (1 / α) * f j) * w j ^ (1 / β)) = ∑' j, w j * f j :=
    tsum_congr fun j ↦ by
      have h1 : (1 : ℝ) / α + 1 / β = 1 := by simpa [one_div] using hpq.inv_add_inv_eq_one
      have hadd : w j ^ (1 / α) * w j ^ (1 / β) = w j := by
        rw [← Real.rpow_add' (hw j) (by rw [h1]; exact one_ne_zero), h1, Real.rpow_one]
      calc (w j ^ (1 / α) * f j) * w j ^ (1 / β)
          = (w j ^ (1 / α) * w j ^ (1 / β)) * f j := by ring
        _ = w j * f j := by rw [hadd]
  have hrhs1 : (∑' j, (w j ^ (1 / α) * f j) ^ α) = ∑' j, w j * f j ^ α :=
    tsum_congr fun j ↦ by
      rw [Real.mul_rpow (Real.rpow_nonneg (hw j) _) (hf j), ← Real.rpow_mul (hw j),
        one_div_mul_cancel hα_pos.ne', Real.rpow_one]
  have hrhs2 : (∑' j, (w j ^ (1 / β)) ^ β) = 1 := by
    rw [tsum_congr fun j ↦ by
      rw [← Real.rpow_mul (hw j), one_div_mul_cancel hβ_pos.ne', Real.rpow_one], hw_tsum]
  rw [hlhs, hrhs1, hrhs2, Real.one_rpow, mul_one] at hhold
  refine (Real.rpow_le_rpow (tsum_nonneg fun j ↦ mul_nonneg (hw j) (hf j)) hhold
    hα_pos.le).trans_eq ?_
  rw [← Real.rpow_mul (tsum_nonneg fun j ↦ mul_nonneg (hw j) (Real.rpow_nonneg (hf j) _)),
    one_div_mul_cancel hα_pos.ne', Real.rpow_one]

private lemma latticeGaussSmooth_contraction {α : ℝ} (hα : 1 < α)
    {h : ℝ} (hh : 0 < h) {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {f : ℤ → ℝ} (hf : Summable fun k : ℤ ↦ |f k| ^ α) :
    Summable (fun k : ℤ ↦ |latticeGaussSmooth h n t f k| ^ α) ∧
      latticeLpNorm α (latticeGaussSmooth h n t f) ≤ latticeLpNorm α f := by
  have hpq := holderConjugate_of_one_lt hα (rfl : α / (α - 1) = α / (α - 1))
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hC_pos : 0 < latticeHeatNormConst h n t := latticeHeatNormConst_pos hh hn ht
  let w : ℤ → ℤ → ℝ := fun k j ↦
    (latticeHeatNormConst h n t)⁻¹ *
      Real.exp (-((k - j : ℝ) ^ 2 * (latticeSpanN h n) ^ 2) / (2 * t))
  have hw_nn : ∀ k j, 0 ≤ w k j := fun k j ↦
    mul_nonneg (inv_nonneg.mpr hC_pos.le) (Real.exp_pos _).le
  have hw_le_inv : ∀ k j, w k j ≤ (latticeHeatNormConst h n t)⁻¹ := fun k j ↦
    mul_le_of_le_one_right (inv_nonneg.mpr hC_pos.le)
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (mul_nonneg (sq_nonneg _) (sq_nonneg _))) (by positivity)))
  have hw_sum_j : ∀ k : ℤ, Summable (w k) := fun k ↦
    (summable_gaussKernel_right hh hn ht k).mul_left _
  have hpoint : ∀ k : ℤ, |latticeGaussSmooth h n t f k| ^ α ≤ ∑' j : ℤ, w k j * |f j| ^ α := by
    intro k
    have htri : |latticeGaussSmooth h n t f k| ≤ ∑' j : ℤ, w k j * |f j| := by
      rw [latticeGaussSmooth_def, abs_mul, abs_of_nonneg (inv_nonneg.mpr hC_pos.le),
        show (∑' j : ℤ, w k j * |f j|) = (latticeHeatNormConst h n t)⁻¹ *
          ∑' j : ℤ, Real.exp (-((k - j : ℝ) ^ 2 * (latticeSpanN h n) ^ 2) / (2 * t)) * |f j| by
          simp only [w, mul_assoc]; exact tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (abs_tsum_gaussKernel_mul_le hα rfl hh hn ht hf k)
        (inv_nonneg.mpr hC_pos.le)
    have hwf_sum_j : Summable fun j : ℤ ↦ w k j * |f j| ^ α :=
      Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (hw_nn k j) (Real.rpow_nonneg (abs_nonneg _) _))
        (fun j ↦ mul_le_mul_of_nonneg_right (hw_le_inv k j) (Real.rpow_nonneg (abs_nonneg _) _))
        (hf.mul_left _)
    have hw_tsum_j : ∑' j : ℤ, w k j = 1 := by
      simp only [w]; rw [tsum_mul_left, tsum_gaussKernel_right, inv_mul_cancel₀ hC_pos.ne']
    exact (Real.rpow_le_rpow (abs_nonneg _) htri hα_pos.le).trans
      (holder_rpow_tsum_weight hpq (hw_nn k) (fun j ↦ abs_nonneg (f j))
        (hw_sum_j k) hw_tsum_j hwf_sum_j)
  have hcol_sum : ∀ j : ℤ, Summable fun k : ℤ ↦ w k j * |f j| ^ α := fun j ↦
    ((summable_gaussKernel_left hh hn ht j).mul_left _).mul_right _
  have hcol_tsum : ∀ j : ℤ, (∑' k : ℤ, w k j * |f j| ^ α) = |f j| ^ α := fun j ↦ by
    simp only [w]
    rw [tsum_mul_right, tsum_mul_left, tsum_gaussKernel_left, inv_mul_cancel₀ hC_pos.ne', one_mul]
  have hsw : Summable fun p : ℤ × ℤ ↦ w p.2 p.1 * |f p.1| ^ α :=
    (summable_prod_of_nonneg (fun p ↦ mul_nonneg (hw_nn p.2 p.1)
      (Real.rpow_nonneg (abs_nonneg _) _))).mpr
      ⟨hcol_sum, hf.congr fun j ↦ (hcol_tsum j).symm⟩
  have hprod_sum : Summable fun p : ℤ × ℤ ↦ w p.1 p.2 * |f p.2| ^ α :=
    ((Equiv.prodComm ℤ ℤ).summable_iff.mpr hsw).congr fun ⟨k, j⟩ ↦ rfl
  have hrow_split := (summable_prod_of_nonneg (fun p : ℤ × ℤ ↦ mul_nonneg (hw_nn p.1 p.2)
    (Real.rpow_nonneg (abs_nonneg _) _))).mp hprod_sum
  have hT_sum : Summable fun k : ℤ ↦ |latticeGaussSmooth h n t f k| ^ α :=
    Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hpoint hrow_split.2
  refine ⟨hT_sum, ?_⟩
  have htsum_le : ∑' k : ℤ, |latticeGaussSmooth h n t f k| ^ α ≤ ∑' j : ℤ, |f j| ^ α :=
    (hT_sum.tsum_le_tsum hpoint hrow_split.2).trans_eq
      ((Summable.tsum_comm' (f := fun k j ↦ w k j * |f j| ^ α)
        hprod_sum hrow_split.1 hcol_sum).symm.trans (tsum_congr hcol_tsum))
  rw [latticeLpNorm_def, latticeLpNorm_def]
  exact Real.rpow_le_rpow (tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) htsum_le
    (div_nonneg zero_le_one hα_pos.le)

private lemma latticeGaussSmooth_interp {α β h : ℝ} (hα : 1 < α) (hβ : β = α / (α - 1))
    (hh : 0 < h) {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {f : ℤ → ℝ} (hf : Summable fun k : ℤ ↦ |f k| ^ α) {γ : ℝ} (hγ : α ≤ γ) :
    Summable (fun k : ℤ ↦ |latticeGaussSmooth h n t f k| ^ γ) ∧
      latticeLpNorm γ (latticeGaussSmooth h n t f) ≤
        ((latticeHeatNormConst h n (t / β)) ^ (1 / β) / latticeHeatNormConst h n t) ^
          (1 - α / γ) * latticeLpNorm α f := by
  have hpart1 := latticeGaussSmooth_contraction hα hh hn ht hf
  rcases eq_or_lt_of_le hγ with rfl | hαγ
  · simpa [div_self (zero_lt_one.trans hα).ne'] using hpart1
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hγ_pos : 0 < γ := hα_pos.trans hαγ
  have hβ_pos : 0 < β := (holderConjugate_of_one_lt hα hβ).symm.pos
  have hM_nn : 0 ≤ (latticeHeatNormConst h n (t / β)) ^ (1 / β) / latticeHeatNormConst h n t :=
    div_nonneg (Real.rpow_nonneg (latticeHeatNormConst_pos hh hn (div_pos ht hβ_pos)).le _)
      (latticeHeatNormConst_pos hh hn ht).le
  let M : ℝ := (latticeHeatNormConst h n (t / β)) ^ (1 / β) / latticeHeatNormConst h n t
  have hpoint : ∀ k : ℤ, |latticeGaussSmooth h n t f k| ^ γ ≤
      (M * latticeLpNorm α f) ^ (γ - α) * |latticeGaussSmooth h n t f k| ^ α := fun k ↦ by
    rw [show |latticeGaussSmooth h n t f k| ^ γ =
        |latticeGaussSmooth h n t f k| ^ (γ - α) * |latticeGaussSmooth h n t f k| ^ α by
      rw [← Real.rpow_add' (abs_nonneg _) (by linarith : γ - α + α ≠ 0), sub_add_cancel]]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _)
      (abs_latticeGaussSmooth_le hα hβ hh hn ht hf k) (sub_pos.mpr hαγ).le)
      (Real.rpow_nonneg (abs_nonneg _) _)
  have hsum_γ : Summable fun k : ℤ ↦ |latticeGaussSmooth h n t f k| ^ γ :=
    Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hpoint
      (hpart1.1.mul_left _)
  refine ⟨hsum_γ, ?_⟩
  have hTα_pow : ∑' k : ℤ, |latticeGaussSmooth h n t f k| ^ α ≤ (latticeLpNorm α f) ^ α := by
    have hle := Real.rpow_le_rpow (latticeLpNorm_nonneg _ _) hpart1.2 hα_pos.le
    rwa [latticeLpNorm_def, ← Real.rpow_mul (tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      one_div_mul_cancel hα_pos.ne', Real.rpow_one] at hle
  have htsum_γ : ∑' k : ℤ, |latticeGaussSmooth h n t f k| ^ γ ≤
      M ^ (γ - α) * (latticeLpNorm α f) ^ γ := by
    calc ∑' k : ℤ, |latticeGaussSmooth h n t f k| ^ γ
        ≤ ∑' k : ℤ, (M * latticeLpNorm α f) ^ (γ - α) * |latticeGaussSmooth h n t f k| ^ α :=
          hsum_γ.tsum_le_tsum hpoint (hpart1.1.mul_left _)
      _ = (M * latticeLpNorm α f) ^ (γ - α) * ∑' k : ℤ, |latticeGaussSmooth h n t f k| ^ α :=
          tsum_mul_left
      _ ≤ (M * latticeLpNorm α f) ^ (γ - α) * (latticeLpNorm α f) ^ α :=
          mul_le_mul_of_nonneg_left hTα_pow
            (Real.rpow_nonneg (mul_nonneg hM_nn (latticeLpNorm_nonneg α f)) _)
      _ = M ^ (γ - α) * (latticeLpNorm α f) ^ γ := by
          rw [Real.mul_rpow hM_nn (latticeLpNorm_nonneg α f), mul_assoc,
            ← Real.rpow_add' (latticeLpNorm_nonneg α f) (by linarith : γ - α + α ≠ 0),
            sub_add_cancel]
  rw [latticeLpNorm_def]
  refine (Real.rpow_le_rpow (tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) htsum_γ
    (div_nonneg zero_le_one hγ_pos.le)).trans_eq ?_
  rw [Real.mul_rpow (Real.rpow_nonneg hM_nn _) (Real.rpow_nonneg (latticeLpNorm_nonneg α f) _),
    ← Real.rpow_mul hM_nn, ← Real.rpow_mul (latticeLpNorm_nonneg α f),
    mul_one_div_cancel hγ_pos.ne', Real.rpow_one]
  congr 2; field_simp [hγ_pos.ne']

/-- **Discrete Gaussian smoothing bounds (`prop:Gaussian smooth`)**: for `1 < α`, conjugate
`β = α / (α - 1)`, `0 < h`, `0 < n`, `0 < t`, and `f ∈ ℓ^α(ℤ)`:
1. `T_{n,t}` is a contraction on `ℓ^α(ℤ)`;
2. pointwise `ℓ^α → ℓ^∞` bound with factor `C_{n, t/β}^{1/β} / C_{n, t}`;
3. `ℓ^α → ℓ^γ` interpolation bound for all `α ≤ γ`. -/
theorem prop_Gaussian_smooth {α β : ℝ} (hα : 1 < α) (hβ : β = α / (α - 1))
    {h : ℝ} (hh : 0 < h) {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {f : ℤ → ℝ} (hf : Summable fun k : ℤ ↦ |f k| ^ α) :
    (Summable (fun k : ℤ ↦ |latticeGaussSmooth h n t f k| ^ α) ∧
      latticeLpNorm α (latticeGaussSmooth h n t f) ≤ latticeLpNorm α f) ∧
    (∀ k : ℤ, |latticeGaussSmooth h n t f k| ≤
      ((latticeHeatNormConst h n (t / β)) ^ (1 / β) / latticeHeatNormConst h n t) *
        latticeLpNorm α f) ∧
    (∀ γ : ℝ, α ≤ γ →
      Summable (fun k : ℤ ↦ |latticeGaussSmooth h n t f k| ^ γ) ∧
      latticeLpNorm γ (latticeGaussSmooth h n t f) ≤
        ((latticeHeatNormConst h n (t / β)) ^ (1 / β) / latticeHeatNormConst h n t) ^
          (1 - α / γ) * latticeLpNorm α f) :=
  ⟨latticeGaussSmooth_contraction hα hh hn ht hf,
   fun k ↦ abs_latticeGaussSmooth_le hα hβ hh hn ht hf k,
   fun _ hγ ↦ latticeGaussSmooth_interp hα hβ hh hn ht hf hγ⟩

/-! ### 2. Critical Sub-Gaussianity `prop_subGaussian_critical` -/

private lemma sum_sq_sub_eq {n : ℕ} (y : Fin n → ℝ) :
    ∑ r : Fin n, ∑ j : Fin n, (y r - y j) ^ 2 =
      2 * (n : ℝ) * ∑ j : Fin n, y j ^ 2 - 2 * (∑ j : Fin n, y j) ^ 2 := by
  have h1 : ∀ r : Fin n, ∑ j : Fin n, (y r - y j) ^ 2 =
      (n : ℝ) * y r ^ 2 - 2 * (y r * ∑ j : Fin n, y j) + ∑ j : Fin n, y j ^ 2 := fun r ↦ by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    simp only [mul_assoc]
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  ring

private lemma ennreal_tsum_prod_le_prod_tsum_rpow_inv {m : ℕ}
    (A : Fin (m + 1) → (Fin (m + 1) → ℤ) → ℝ≥0∞) :
    ∑' k : Fin (m + 1) → ℤ, ∏ r : Fin (m + 1), (A r k) ^ (((m + 1 : ℕ) : ℝ)⁻¹) ≤
      ∏ r : Fin (m + 1), (∑' k : Fin (m + 1) → ℤ, A r k) ^ (((m + 1 : ℕ) : ℝ)⁻¹) := by
  let N : ℝ := ((m + 1 : ℕ) : ℝ)
  have hN_pos : 0 < N := by positivity
  let S : Fin (m + 1) → ℝ≥0∞ := fun r ↦ ∑' k : Fin (m + 1) → ℤ, A r k
  by_cases h0 : ∃ r : Fin (m + 1), S r = 0
  · obtain ⟨r₀, hr₀⟩ := h0
    have hAr₀ : ∀ k, A r₀ k = 0 := tsum_eq_zero_iff.mp hr₀
    have hprod0 : ∀ k, ∏ r : Fin (m + 1), (A r k) ^ (((m + 1 : ℕ) : ℝ)⁻¹) = 0 := fun k ↦
      Finset.prod_eq_zero (Finset.mem_univ r₀)
        (by rw [hAr₀ k, ENNReal.zero_rpow_of_pos (inv_pos.mpr hN_pos)])
    simp only [hprod0, tsum_zero, zero_le]
  push Not at h0
  by_cases htop : ∃ r : Fin (m + 1), S r = ⊤
  · obtain ⟨r₀, hr₀⟩ := htop
    have hprod_top : ∏ r : Fin (m + 1), (S r) ^ N⁻¹ = ⊤ := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀), hr₀,
        ENNReal.top_rpow_of_pos (inv_pos.mpr hN_pos), ENNReal.top_mul]
      exact Finset.prod_ne_zero_iff.mpr fun r _ ↦
        (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr (h0 r))
          (inv_pos.mpr hN_pos).le).ne'
    rw [hprod_top]; exact le_top
  push Not at htop
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  let w : Fin (m + 1) → ℝ≥0 := fun _ ↦ (N.toNNReal)⁻¹
  have hw_sum : ∑ _r : Fin (m + 1), w _r = 1 := by
    simp only [w, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    exact NNReal.coe_injective (by simp [N])
  have hw_coe : ∀ r : Fin (m + 1), (w r : ℝ) = N⁻¹ := fun _ ↦ by
    simp [w, Real.coe_toNNReal N hN_pos.le]
  have ham : ∀ k : Fin (m + 1) → ℤ,
      ∏ r : Fin (m + 1), (A r k / S r) ^ N⁻¹ ≤ ∑ r : Fin (m + 1), (w r : ℝ≥0∞) * (A r k / S r) :=
    fun k ↦ by
      simpa [hw_coe] using ENNReal.geom_mean_le_arith_mean_weighted Finset.univ w
        (fun r ↦ A r k / S r) hw_sum
  have hsum_am : ∑ k ∈ s, ∏ r : Fin (m + 1), (A r k / S r) ^ N⁻¹ ≤ 1 := by
    calc ∑ k ∈ s, ∏ r : Fin (m + 1), (A r k / S r) ^ N⁻¹
        ≤ ∑ k ∈ s, ∑ r : Fin (m + 1), (w r : ℝ≥0∞) * (A r k / S r) :=
          Finset.sum_le_sum fun k _ ↦ ham k
      _ = ∑ r : Fin (m + 1), (w r : ℝ≥0∞) * ((∑ k ∈ s, A r k) / S r) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun r _ ↦ by
            simp only [← Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
      _ ≤ ∑ r : Fin (m + 1), (w r : ℝ≥0∞) * 1 := by
          gcongr with r
          exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact sum_le_tsum s)
      _ = 1 := by simp_rw [mul_one]; norm_cast
  have hprod_S : ∀ k, (∏ r : Fin (m + 1), (S r) ^ N⁻¹) *
      ∏ r : Fin (m + 1), (A r k / S r) ^ N⁻¹ = ∏ r : Fin (m + 1), (A r k) ^ N⁻¹ := fun k ↦ by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun r _ ↦ by
      rw [← ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hN_pos.le),
        ENNReal.mul_div_cancel (h0 r) (htop r)]
  calc ∑ k ∈ s, ∏ r : Fin (m + 1), (A r k) ^ N⁻¹
      = (∏ r : Fin (m + 1), (S r) ^ N⁻¹) * ∑ k ∈ s, ∏ r : Fin (m + 1), (A r k / S r) ^ N⁻¹ := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ (hprod_S k).symm
    _ ≤ (∏ r : Fin (m + 1), (S r) ^ N⁻¹) * 1 := by gcongr
    _ = ∏ r : Fin (m + 1), (S r) ^ N⁻¹ := mul_one _

private lemma ennreal_tsum_fin_pi :
    ∀ {m : ℕ} (a : Fin m → ℤ → ℝ≥0∞),
      ∑' k : Fin m → ℤ, ∏ i : Fin m, a i (k i) = ∏ i : Fin m, ∑' z : ℤ, a i z
  | 0, a => by simp
  | m + 1, a => by
    let e := Fin.insertNthEquiv (fun _ : Fin (m + 1) ↦ ℤ) 0
    rw [← e.tsum_eq]
    have hfun : (fun p : ℤ × (Fin m → ℤ) ↦ ∏ i : Fin (m + 1), a i (e p i)) =
        fun p : ℤ × (Fin m → ℤ) ↦ a 0 p.1 * ∏ i : Fin m, a i.succ (p.2 i) := by
      ext ⟨z, k'⟩; simp [e, Fin.prod_univ_succ]
    rw [hfun, tsum_prod']
    simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right,
      ennreal_tsum_fin_pi (fun i : Fin m ↦ a i.succ), Fin.prod_univ_succ]

private lemma lintegral_pi_lattice {a h : ℝ} {n₀ : ℕ} (hh : 0 < h) (hn₀ : 1 ≤ n₀)
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : IsLatticeLaw ν ((n₀ : ℝ) * a / Real.sqrt n₀) (latticeSpanN h n₀))
    {m : ℕ} {F : (Fin m → ℝ) → ℝ≥0∞} :
    ∫⁻ v : Fin m → ℝ, F v ∂(Measure.pi fun _ : Fin m ↦ ν) =
      ∑' k : Fin m → ℤ, F (fun i ↦ latticePoint a h n₀ (k i)) *
        ∏ i : Fin m, ν {latticePoint a h n₀ (k i)} := by
  let x : ℤ → ℝ := latticePoint a h n₀
  let Φ : (Fin m → ℤ) → (Fin m → ℝ) := fun k i ↦ x (k i)
  have hΦ_inj : Function.Injective Φ := fun _ _ hk ↦
    funext fun i ↦ latticePoint_injective hh hn₀ (congrFun hk i)
  have hdisj : Pairwise fun k₁ k₂ ↦ Disjoint ({Φ k₁} : Set (Fin m → ℝ)) ({Φ k₂} : Set _) :=
    fun _ _ hne ↦ Set.disjoint_singleton.mpr (hΦ_inj.ne hne)
  have hrange_x : (Set.range fun k : ℤ ↦
      ((n₀ : ℝ) * a / Real.sqrt n₀) + (k : ℝ) * latticeSpanN h n₀) = Set.range x := by
    ext y; simp [x, latticePoint_eq_add]
  have hν_null : ν (Set.range x)ᶜ = 0 := by
    rw [← hrange_x]; exact ((isLatticeLaw_iff _ _ _).mp hν).2
  have hcompl_sub : (Set.range Φ)ᶜ ⊆ ⋃ i : Fin m, (fun v : Fin m → ℝ ↦ v i) ⁻¹' (Set.range x)ᶜ := by
    intro v hv; by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_compl_iff, not_exists, not_not] at hnot
    choose k hk using hnot
    exact hv ⟨k, funext fun i ↦ hk i⟩
  have hpi_null : (Measure.pi fun _ : Fin m ↦ ν) (Set.range Φ)ᶜ = 0 := by
    refine measure_mono_null hcompl_sub (measure_iUnion_null fun i ↦ ?_)
    rw [(measurePreserving_eval (fun _ : Fin m ↦ ν) i).measure_preimage
      ((Set.countable_range x).measurableSet.compl).nullMeasurableSet]
    exact hν_null
  have hadd := lintegral_add_compl F (Set.countable_range Φ).measurableSet
    (μ := Measure.pi fun _ : Fin m ↦ ν)
  rw [show ∫⁻ v in (Set.range Φ)ᶜ, F v ∂(Measure.pi fun _ : Fin m ↦ ν) = 0 by
    simp [Measure.restrict_eq_zero.mpr hpi_null], add_zero] at hadd
  rw [← hadd, Set.range_eq_iUnion, lintegral_iUnion (fun _ ↦ measurableSet_singleton _) hdisj]
  refine tsum_congr fun k ↦ ?_
  rw [lintegral_singleton,
    show ({Φ k} : Set (Fin m → ℝ)) = Set.univ.pi fun i ↦ {x (k i)} by ext v; simp [Φ, funext_iff],
    Measure.pi_pi]

private lemma prod_latticePoint_sub_pow {a h : ℝ} (hh : 0 < h) {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    {β : ℝ} (hβ : 0 < β) (m : ℕ) (k : Fin (m + 1) → ℤ) :
    (Real.exp (((∑ i : Fin (m + 1), latticePoint a h n₀ (k i)) / Real.sqrt (m + 1 : ℕ)) ^ 2 /
        (2 * β))) *
      (∏ i : Fin (m + 1), (quantizedGaussianWeight a h n₀ (k i)) ^ (1 / β)) =
      (latticeSpanN h n₀ / Real.sqrt (2 * Real.pi)) ^ (((m + 1 : ℕ) : ℝ) / β) *
        Real.exp (-(∑ r : Fin (m + 1), ∑ j : Fin (m + 1),
          (latticePoint a h n₀ (k r) - latticePoint a h n₀ (k j)) ^ 2) /
            (4 * ((m + 1 : ℕ) : ℝ) * β)) := by
  let x : ℤ → ℝ := latticePoint a h n₀
  let δ : ℝ := latticeSpanN h n₀
  have hδ : 0 < δ := latticeSpanN_pos hh hn₀
  have h2pi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hq : ∀ i : Fin (m + 1), (quantizedGaussianWeight a h n₀ (k i)) ^ (1 / β) =
      (δ / Real.sqrt (2 * Real.pi)) ^ (1 / β) * Real.exp (-(x (k i)) ^ 2 / (2 * β)) := fun i ↦ by
    rw [quantizedGaussianWeight_def, stdGaussianPDF_eq, ← mul_assoc, ← div_eq_mul_inv,
      Real.mul_rpow (div_pos hδ h2pi).le (Real.exp_pos _).le, ← Real.exp_mul]
    dsimp only [x]; congr 2; field_simp [hβ.ne']
  simp_rw [hq, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  have hpow : ((δ / Real.sqrt (2 * Real.pi)) ^ (1 / β)) ^ (m + 1) =
      (δ / Real.sqrt (2 * Real.pi)) ^ (((m + 1 : ℕ) : ℝ) / β) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hδ h2pi).le, mul_comm (1 / β) _,
      mul_one_div]
  rw [← Real.exp_sum, hpow, mul_left_comm, ← Real.exp_add]
  congr 2
  have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  rw [sum_sq_sub_eq (fun i ↦ x (k i)), div_pow, Real.sq_sqrt hm_pos.le]
  simp_rw [neg_div, Finset.sum_neg_distrib, ← Finset.sum_div]
  field_simp [hm_pos.ne', hβ.ne']; ring

private lemma renorm_lp_eq_exp_renyiDiv {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {a h : ℝ} (hh : 0 < h) {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    (hν_lat : IsLatticeLaw ν ((n₀ : ℝ) * a / Real.sqrt n₀) (latticeSpanN h n₀))
    {α β : ℝ} (hα : 1 < α) (hβ : β = α / (α - 1))
    (hs : Summable fun k : ℤ ↦
      (ν.real {latticePoint a h n₀ k}) ^ α / (quantizedGaussianWeight a h n₀ k) ^ (α - 1)) :
    let f : ℤ → ℝ := fun k ↦
      ν.real {latticePoint a h n₀ k} / (quantizedGaussianWeight a h n₀ k) ^ (1 / β)
    (Summable fun k : ℤ ↦ |f k| ^ α) ∧
      latticeLpNorm α f =
        (Real.exp (renyiDiv (ENNReal.ofReal α) ν (quantizedGaussianMeasure a h n₀)).toReal /
          quantizedGaussianMassSum a h n₀) ^ (1 / β) := by
  intro f
  have hpq := holderConjugate_of_one_lt hα hβ
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hβ_pos : 0 < β := hpq.symm.pos
  have hQ_pos : 0 < quantizedGaussianMassSum a h n₀ := quantizedGaussianMassSum_pos hh hn₀
  have hA_pos : 0 < latticeRenyiSumA ν a h n₀ α :=
    latticeRenyiSumA_pos_of_summable hh hn₀ hν_lat hα hs
  have hf_nn : ∀ k : ℤ, 0 ≤ f k := fun k ↦ div_nonneg measureReal_nonneg
    (Real.rpow_nonneg (quantizedGaussianWeight_pos hh hn₀ k).le _)
  have hf_pow : ∀ k : ℤ, |f k| ^ α =
      (ν.real {latticePoint a h n₀ k}) ^ α /
        (quantizedGaussianWeight a h n₀ k) ^ (α - 1) := fun k ↦ by
    have hq_pos : 0 < quantizedGaussianWeight a h n₀ k := quantizedGaussianWeight_pos hh hn₀ k
    rw [abs_of_nonneg (hf_nn k)]
    dsimp only [f]
    rw [Real.div_rpow measureReal_nonneg (Real.rpow_nonneg hq_pos.le _), ← Real.rpow_mul hq_pos.le]
    congr 2; rw [hβ]; field_simp [hα_pos.ne', hα1.ne']
  have hf_sum : Summable fun k : ℤ ↦ |f k| ^ α := hs.congr fun k ↦ (hf_pow k).symm
  refine ⟨hf_sum, ?_⟩
  have hf_norm_eq : latticeLpNorm α f = (latticeRenyiSumA ν a h n₀ α) ^ (1 / α) := by
    rw [latticeLpNorm_def, latticeRenyiSumA_def]; congr 1; exact tsum_congr hf_pow
  have hq_rpow_sum : Summable fun k : ℤ ↦ ((quantizedGaussianWeight a h n₀ k) ^ (1 / β)) ^ β :=
    (summable_quantizedGaussianWeight hh hn₀).congr fun k ↦ by
      rw [← Real.rpow_mul (quantizedGaussianWeight_pos hh hn₀ k).le,
        one_div_mul_cancel hβ_pos.ne', Real.rpow_one]
  have hhold := Real.inner_le_Lp_mul_Lq_tsum_of_nonneg hpq hf_nn
    (fun k ↦ Real.rpow_nonneg (quantizedGaussianWeight_pos hh hn₀ k).le _)
    (hf_sum.congr fun k ↦ by rw [abs_of_nonneg (hf_nn k)]) hq_rpow_sum
  have h1_le_prod : 1 ≤ latticeLpNorm α f * (quantizedGaussianMassSum a h n₀) ^ (1 / β) := by
    calc (1 : ℝ) = ∑' k : ℤ, ν.real {latticePoint a h n₀ k} := by
          simpa only [latticePoint_eq_add] using hν_lat.tsum_measureReal_singleton_eq_one.symm
      _ = ∑' k : ℤ, f k * (quantizedGaussianWeight a h n₀ k) ^ (1 / β) :=
          tsum_congr fun k ↦ (div_mul_cancel₀ _
            (Real.rpow_pos_of_pos (quantizedGaussianWeight_pos hh hn₀ k) _).ne').symm
      _ ≤ (∑' k : ℤ, f k ^ α) ^ (1 / α) *
            (∑' k : ℤ, ((quantizedGaussianWeight a h n₀ k) ^ (1 / β)) ^ β) ^ (1 / β) := by
          simpa only [Real.norm_eq_abs] using hhold
      _ = latticeLpNorm α f * (quantizedGaussianMassSum a h n₀) ^ (1 / β) := by
          rw [latticeLpNorm_def, quantizedGaussianMassSum_def]
          have hpow_q : ∀ k : ℤ, ((quantizedGaussianWeight a h n₀ k) ^ (1 / β)) ^ β =
              quantizedGaussianWeight a h n₀ k := fun k ↦ by
            rw [← Real.rpow_mul (quantizedGaussianWeight_pos hh hn₀ k).le,
              one_div_mul_cancel hβ_pos.ne', Real.rpow_one]
          simp_rw [fun k ↦ abs_of_nonneg (hf_nn k), hpow_q]
  have hbase_pos : 0 < latticeRenyiSumA ν a h n₀ α ^ (α - 1)⁻¹ * quantizedGaussianMassSum a h n₀ :=
    mul_pos (Real.rpow_pos_of_pos hA_pos _) hQ_pos
  have h1_le_base :
      1 ≤ latticeRenyiSumA ν a h n₀ α ^ (α - 1)⁻¹ * quantizedGaussianMassSum a h n₀ := by
    have hrpow_eq : (latticeRenyiSumA ν a h n₀ α ^ (α - 1)⁻¹ *
        quantizedGaussianMassSum a h n₀) ^ (1 / β) =
        latticeLpNorm α f * (quantizedGaussianMassSum a h n₀) ^ (1 / β) := by
      rw [Real.mul_rpow (Real.rpow_nonneg hA_pos.le _) hQ_pos.le,
        ← Real.rpow_mul hA_pos.le, hf_norm_eq]
      congr 2; rw [hβ]; field_simp [hα_pos.ne', hα1.ne']
    by_contra hlt; push Not at hlt
    have := Real.rpow_lt_one hbase_pos.le hlt (one_div_pos.mpr hβ_pos)
    linarith [hrpow_eq ▸ h1_le_prod]
  have hlog_nn : 0 ≤ (α - 1)⁻¹ * Real.log (latticeRenyiSumA ν a h n₀ α) +
      Real.log (quantizedGaussianMassSum a h n₀) := by
    have h1 := Real.log_nonneg h1_le_base
    rwa [Real.log_mul (Real.rpow_pos_of_pos hA_pos _).ne' hQ_pos.ne', Real.log_rpow hA_pos] at h1
  rw [renyiDiv_eq_ofReal_log_latticeRenyiSumA hh hn₀ hν_lat hα hs,
    ENNReal.toReal_ofReal hlog_nn, Real.exp_add, mul_comm (α - 1)⁻¹, Real.exp_mul,
    Real.exp_log hA_pos, Real.exp_log hQ_pos, mul_div_cancel_right₀ _ hQ_pos.ne',
    ← Real.rpow_mul hA_pos.le, hf_norm_eq]
  congr 1; rw [hβ]; field_simp [hα_pos.ne', hα1.ne']

private lemma latticeHeatNormConst_two_mul_le {h : ℝ} (hh : 0 < h) {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    {s : ℝ} (hs : 0 < s) :
    latticeHeatNormConst h n₀ (2 * s) ≤ 1 + 2 * Real.sqrt (Real.pi * s) / latticeSpanN h n₀ := by
  refine (latticeHeatNormConst_le hh hn₀ (by positivity)).trans_eq ?_
  rw [show 2 * Real.pi * (2 * s) = 2 ^ 2 * (Real.pi * s) by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]

private lemma critical_single_bound {α β h : ℝ} (hα : 1 < α) (hβ : β = α / (α - 1))
    (hh : 0 < h) {n₀ m : ℕ} (hn₀ : 1 ≤ n₀) (hαn : α ≤ ((m + 1 : ℕ) : ℝ))
    {f : ℤ → ℝ} (hf_nn : ∀ k, 0 ≤ f k) (hf_sum : Summable fun k : ℤ ↦ |f k| ^ α) :
    let C2β := latticeHeatNormConst h n₀ (2 * β)
    let C_bd := 1 + 2 * Real.sqrt (Real.pi * β) / latticeSpanN h n₀
    C2β ^ m * ∑' z : ℤ, (latticeGaussSmooth h n₀ (2 * β) f z) ^ m * f z ≤
      C_bd ^ (((m + 1 : ℕ) : ℝ) / β) * (latticeLpNorm α f) ^ (m + 1 : ℕ) := by
  intro C2β C_bd
  have hpq := holderConjugate_of_one_lt hα hβ
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hβ_pos : 0 < β := hpq.symm.pos
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hβ_gt1 : 1 < β := by rw [hβ]; exact (one_lt_div hα1).mpr (sub_lt_self α zero_lt_one)
  have hm_pos : 1 ≤ m := by
    have : (1 : ℝ) < (m : ℝ) + 1 := by exact_mod_cast hα.trans_le hαn
    exact_mod_cast (by linarith : (0 : ℝ) < m)
  have hm_r : (0 : ℝ) < m := by positivity
  let γ : ℝ := β * (m : ℝ)
  have hαγ : α ≤ γ := by
    have hmα : α - 1 ≤ (m : ℝ) := by linarith [show α ≤ (m : ℝ) + 1 by simpa using hαn]
    calc α = β * (α - 1) := by rw [hβ]; field_simp [hα1.ne']
      _ ≤ β * (m : ℝ) := mul_le_mul_of_nonneg_left hmα hβ_pos.le
  have hγ_pos : 0 < γ := hα_pos.trans_le hαγ
  have hsmooth := (prop_Gaussian_smooth hα hβ hh hn₀ (by positivity : 0 < 2 * β) hf_sum).2.2 γ hαγ
  have hδ_pos : 0 < latticeSpanN h n₀ := latticeSpanN_pos hh hn₀
  have hC2β_pos : 0 < C2β := latticeHeatNormConst_pos hh hn₀ (by positivity)
  have hC2_pos : 0 < latticeHeatNormConst h n₀ 2 := latticeHeatNormConst_pos hh hn₀ two_pos
  have hC_bd_pos : 0 < C_bd := by dsimp only [C_bd]; positivity
  have hT_nn : ∀ z : ℤ, 0 ≤ latticeGaussSmooth h n₀ (2 * β) f z := fun z ↦ by
    rw [latticeGaussSmooth_def]
    exact mul_nonneg (inv_nonneg.mpr hC2β_pos.le)
      (tsum_nonneg fun j ↦ mul_nonneg (Real.exp_pos _).le (hf_nn j))
  have hT_sum_γ : Summable fun z : ℤ ↦ ((latticeGaussSmooth h n₀ (2 * β) f z) ^ m) ^ β :=
    hsmooth.1.congr fun z ↦ by
      rw [abs_of_nonneg (hT_nn z), ← Real.rpow_natCast, ← Real.rpow_mul (hT_nn z),
        mul_comm (m : ℝ) β]
  have hhold_T := Real.inner_le_Lp_mul_Lq_tsum_of_nonneg hpq.symm
    (fun z ↦ pow_nonneg (hT_nn z) m) hf_nn hT_sum_γ
    (hf_sum.congr fun z ↦ by rw [abs_of_nonneg (hf_nn z)])
  have hC2_le : latticeHeatNormConst h n₀ 2 ≤ C_bd := by
    rw [show (2 : ℝ) = 2 * 1 by norm_num]
    refine (latticeHeatNormConst_two_mul_le hh hn₀ one_pos).trans ?_
    dsimp only [C_bd]; gcongr
  have hC2β_le : C2β ≤ C_bd := latticeHeatNormConst_two_mul_le hh hn₀ hβ_pos
  have hnorm_T_le : C2β * latticeLpNorm γ (latticeGaussSmooth h n₀ (2 * β) f) ≤
      C_bd ^ ((m + 1 : ℝ) / γ) * latticeLpNorm α f := by
    have hstep1 := mul_le_mul_of_nonneg_left hsmooth.2 hC2β_pos.le
    rw [mul_div_cancel_right₀ 2 hβ_pos.ne'] at hstep1
    have h1_sub : 0 ≤ 1 - α / γ := sub_nonneg.mpr ((div_le_one hγ_pos).mpr hαγ)
    have hdiv_pow : (latticeHeatNormConst h n₀ 2 ^ (1 / β) / C2β) ^ (1 - α / γ) =
        latticeHeatNormConst h n₀ 2 ^ ((1 / β) * (1 - α / γ)) * C2β ^ (-(1 - α / γ)) := by
      rw [div_eq_mul_inv, Real.mul_rpow (Real.rpow_nonneg hC2_pos.le _)
          (inv_nonneg.mpr hC2β_pos.le), ← Real.rpow_mul hC2_pos.le, Real.inv_rpow hC2β_pos.le,
        ← Real.rpow_neg hC2β_pos.le]
    have hC2β_comb : C2β * C2β ^ (-(1 - α / γ)) = C2β ^ (α / γ) := by
      nth_rw 1 [← Real.rpow_one C2β]; rw [← Real.rpow_add hC2β_pos]; congr 1; ring
    have hexp_sum : (1 / β) * (1 - α / γ) + α / γ = (m + 1 : ℝ) / γ := by
      have hsum := hpq.inv_add_inv_eq_one
      simp only [← one_div] at hsum
      have h1β : 1 - 1 / β = 1 / α := by linarith
      calc (1 / β) * (1 - α / γ) + α / γ = 1 / β + (α / γ) * (1 - 1 / β) := by ring
        _ = 1 / β + (α / γ) * (1 / α) := by rw [h1β]
        _ = (m + 1 : ℝ) / γ := by simp only [γ]; field_simp [hα_pos.ne', hβ_pos.ne', hm_r.ne']
    have hnorm_nn : 0 ≤ latticeLpNorm α f := latticeLpNorm_nonneg α f
    calc C2β * latticeLpNorm γ (latticeGaussSmooth h n₀ (2 * β) f)
        ≤ C2β * ((latticeHeatNormConst h n₀ 2 ^ (1 / β) / C2β) ^ (1 - α / γ) *
            latticeLpNorm α f) := hstep1
      _ = (latticeHeatNormConst h n₀ 2 ^ ((1 / β) * (1 - α / γ)) * C2β ^ (α / γ)) *
            latticeLpNorm α f := by
          rw [hdiv_pow, show C2β * (latticeHeatNormConst h n₀ 2 ^ ((1 / β) * (1 - α / γ)) *
              C2β ^ (-(1 - α / γ)) * latticeLpNorm α f) =
              latticeHeatNormConst h n₀ 2 ^ ((1 / β) * (1 - α / γ)) *
                (C2β * C2β ^ (-(1 - α / γ))) * latticeLpNorm α f by ring, hC2β_comb]
      _ ≤ (C_bd ^ ((1 / β) * (1 - α / γ)) * C_bd ^ (α / γ)) * latticeLpNorm α f := by gcongr
      _ = C_bd ^ ((m + 1 : ℝ) / γ) * latticeLpNorm α f := by
          rw [← Real.rpow_add hC_bd_pos, hexp_sum]
  have hT_norm_eq : (∑' z : ℤ, ((latticeGaussSmooth h n₀ (2 * β) f z) ^ m) ^ β) ^ (1 / β) =
      (latticeLpNorm γ (latticeGaussSmooth h n₀ (2 * β) f)) ^ m := by
    have h_inner : (∑' z : ℤ, ((latticeGaussSmooth h n₀ (2 * β) f z) ^ m) ^ β) =
        (latticeLpNorm γ (latticeGaussSmooth h n₀ (2 * β) f)) ^ γ := by
      rw [latticeLpNorm_def,
        ← Real.rpow_mul (tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
        one_div_mul_cancel hγ_pos.ne', Real.rpow_one]
      exact tsum_congr fun z ↦ by
        rw [abs_of_nonneg (hT_nn z), ← Real.rpow_natCast, ← Real.rpow_mul (hT_nn z),
          mul_comm (m : ℝ) β]
    rw [h_inner, ← Real.rpow_mul (latticeLpNorm_nonneg γ _), ← Real.rpow_natCast]
    congr 1; simp only [γ]; field_simp [hβ_pos.ne']
  have hhold_T' : ∑' z : ℤ, (latticeGaussSmooth h n₀ (2 * β) f z) ^ m * f z ≤
      (latticeLpNorm γ (latticeGaussSmooth h n₀ (2 * β) f)) ^ m * latticeLpNorm α f := by
    refine hhold_T.trans_eq ?_
    rw [hT_norm_eq, latticeLpNorm_def]
    congr 2; exact tsum_congr fun z ↦ by rw [abs_of_nonneg (hf_nn z)]
  have h1 : C2β ^ m * ∑' z : ℤ, (latticeGaussSmooth h n₀ (2 * β) f z) ^ m * f z ≤
      (C2β * latticeLpNorm γ (latticeGaussSmooth h n₀ (2 * β) f)) ^ m * latticeLpNorm α f := by
    calc C2β ^ m * ∑' z : ℤ, (latticeGaussSmooth h n₀ (2 * β) f z) ^ m * f z
        ≤ C2β ^ m * ((latticeLpNorm γ (latticeGaussSmooth h n₀ (2 * β) f)) ^ m *
            latticeLpNorm α f) := mul_le_mul_of_nonneg_left hhold_T' (pow_nonneg hC2β_pos.le m)
      _ = (C2β * latticeLpNorm γ (latticeGaussSmooth h n₀ (2 * β) f)) ^ m *
            latticeLpNorm α f := by rw [mul_pow, mul_assoc]
  refine h1.trans ((mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (mul_nonneg hC2β_pos.le (latticeLpNorm_nonneg γ _)) hnorm_T_le m)
    (latticeLpNorm_nonneg α f)).trans_eq ?_)
  rw [mul_pow, ← Real.rpow_natCast (C_bd ^ ((m + 1 : ℝ) / γ)), ← Real.rpow_mul hC_bd_pos.le,
    mul_assoc, ← pow_succ]
  congr 2; simp only [γ, Nat.cast_add, Nat.cast_one]; field_simp [hm_r.ne', hβ_pos.ne']

/-- **Critical sub-Gaussianity for lattice normalized sums (`prop:sub-Gaussian-cricical`)**:
if `1 < α`, `β = α / (α - 1)`, `0 < h`, `1 ≤ n₀`, `Y` is an i.i.d. sequence with law `ν`
supported on `(n₀ * a / √n₀) + ℤ * δ_{n₀}` satisfying `D_α(ν ‖ Z_{n₀}) < ∞`, then for every
integer `n ≥ 1` with `n ≥ α`, `exp(U_n^2 / (2β))` is integrable and satisfies
`E[exp(U_n^2 / (2β))] ≤ ((h + √(2β)) / Q_{n₀} * exp(D_α(ν ‖ Z_{n₀}))) ^ (n / β)`. -/
theorem prop_subGaussian_critical {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α β a h : ℝ} (hα : 1 < α) (hβ : β = α / (α - 1)) (hh : 0 < h)
    {n₀ : ℕ} (hn₀ : 1 ≤ n₀) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_lat : IsLatticeLaw ν ((n₀ : ℝ) * a / Real.sqrt n₀) (latticeSpanN h n₀))
    (hν_div : renyiDiv (ENNReal.ofReal α) ν (quantizedGaussianMeasure a h n₀) < ⊤)
    {Y : ℕ → Ω → ℝ} (h_indep : iIndepFun Y P) (hY : ∀ i, AEMeasurable (Y i) P)
    (h_law : ∀ i, P.map (Y i) = ν) {n : ℕ} (hn : 1 ≤ n) (hαn : α ≤ (n : ℝ)) :
    Integrable (fun ω ↦ Real.exp ((normalizedSum Y n ω) ^ 2 / (2 * β))) P ∧
      ∫ ω, Real.exp ((normalizedSum Y n ω) ^ 2 / (2 * β)) ∂P ≤
        ((h + Real.sqrt (2 * β)) / quantizedGaussianMassSum a h n₀ *
          Real.exp (renyiDiv (ENNReal.ofReal α) ν (quantizedGaussianMeasure a h n₀)).toReal) ^
            ((n : ℝ) / β) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hpq := holderConjugate_of_one_lt hα hβ
  have hβ_pos : 0 < β := hpq.symm.pos
  have hδ_pos : 0 < latticeSpanN h n₀ := latticeSpanN_pos hh hn₀
  have hQ_pos : 0 < quantizedGaussianMassSum a h n₀ := quantizedGaussianMassSum_pos hh hn₀
  have h2pi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hs := (renyiDiv_lt_top_iff_summable hh hn₀ hν_lat hα).mp hν_div
  obtain ⟨hf_sum, hf_norm⟩ := renorm_lp_eq_exp_renyiDiv hh hn₀ hν_lat hα hβ hs
  let x : ℤ → ℝ := latticePoint a h n₀
  let q : ℤ → ℝ := quantizedGaussianWeight a h n₀
  let f : ℤ → ℝ := fun k ↦ ν.real {x k} / (q k) ^ (1 / β)
  have hf_nn : ∀ k : ℤ, 0 ≤ f k := fun k ↦ div_nonneg measureReal_nonneg
    (Real.rpow_nonneg (quantizedGaussianWeight_pos hh hn₀ k).le _)
  have hC2β_pos : 0 < latticeHeatNormConst h n₀ (2 * β) :=
    latticeHeatNormConst_pos hh hn₀ (by positivity)
  have hT_nn : ∀ z : ℤ, 0 ≤ latticeGaussSmooth h n₀ (2 * β) f z := fun z ↦ by
    rw [latticeGaussSmooth_def]
    exact mul_nonneg (inv_nonneg.mpr hC2β_pos.le)
      (tsum_nonneg fun j ↦ mul_nonneg (Real.exp_pos _).le (hf_nn j))
  let C_bd : ℝ := 1 + 2 * Real.sqrt (Real.pi * β) / latticeSpanN h n₀
  have hsingle_bound := critical_single_bound hα hβ hh hn₀ hαn hf_nn hf_sum
  have hfinal_le : (latticeSpanN h n₀ / Real.sqrt (2 * Real.pi)) ^ (((m + 1 : ℕ) : ℝ) / β) *
      (C_bd ^ (((m + 1 : ℕ) : ℝ) / β) * (latticeLpNorm α f) ^ (m + 1 : ℕ)) ≤
      ((h + Real.sqrt (2 * β)) / quantizedGaussianMassSum a h n₀ *
        Real.exp (renyiDiv (ENNReal.ofReal α) ν (quantizedGaussianMeasure a h n₀)).toReal) ^
          (((m + 1 : ℕ) : ℝ) / β) := by
    have hprod_C : latticeSpanN h n₀ / Real.sqrt (2 * Real.pi) * C_bd ≤ h + Real.sqrt (2 * β) := by
      have hid : latticeSpanN h n₀ / Real.sqrt (2 * Real.pi) * C_bd =
          h / Real.sqrt (2 * Real.pi * (n₀ : ℝ)) + Real.sqrt (2 * β) := by
        dsimp only [C_bd]
        rw [mul_add, mul_one, latticeSpanN_def, div_div]
        have hsqrt_n0 : Real.sqrt (n₀ : ℝ) * Real.sqrt (2 * Real.pi) =
            Real.sqrt (2 * Real.pi * (n₀ : ℝ)) := by
          rw [← Real.sqrt_mul (Nat.cast_nonneg n₀), mul_comm (n₀ : ℝ) (2 * Real.pi)]
        rw [hsqrt_n0]
        congr 1
        have hsqrt_div : 2 * Real.sqrt (Real.pi * β) / Real.sqrt (2 * Real.pi) =
            Real.sqrt (2 * β) := by
          rw [show (2 : ℝ) * Real.sqrt (Real.pi * β) = Real.sqrt (2 ^ 2 * (Real.pi * β)) by
            rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 ^ 2), Real.sqrt_sq zero_le_two],
            ← Real.sqrt_div (by positivity)]
          congr 1; field_simp [Real.pi_pos.ne']
        rw [← hsqrt_div, ← hsqrt_n0]
        field_simp [hh.ne', (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < n₀)).ne',
          (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi)).ne']
      have hsqrt_ge1 : 1 ≤ Real.sqrt (2 * Real.pi * (n₀ : ℝ)) := by
        rw [← Real.sqrt_one]; apply Real.sqrt_le_sqrt
        nlinarith [Real.two_le_pi, show (1 : ℝ) ≤ n₀ by exact_mod_cast hn₀]
      rw [hid]; gcongr; exact div_le_self hh.le hsqrt_ge1
    rw [← mul_assoc, ← Real.mul_rpow (div_nonneg hδ_pos.le h2pi_pos.le) (by positivity), hf_norm,
      ← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg (Real.exp_pos _).le hQ_pos.le),
      mul_comm (1 / β) _, mul_one_div, ← Real.mul_rpow (by positivity) (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    calc (latticeSpanN h n₀ / Real.sqrt (2 * Real.pi) * C_bd) * _
        ≤ (h + Real.sqrt (2 * β)) * _ := by gcongr
      _ = _ := by ring
  let g_fn : Ω → ℝ := fun ω ↦ Real.exp ((normalizedSum Y (m + 1) ω) ^ 2 / (2 * β))
  have hg_meas : AEMeasurable g_fn P :=
    (((aemeasurable_normalizedSum hY (m + 1)).pow_const 2).div_const (2 * β)).exp
  have hpi_map : P.map (fun ω (i : Fin (m + 1)) ↦ Y i.1 ω) =
      Measure.pi (fun _ : Fin (m + 1) ↦ ν) := by
    have hi : iIndepFun (fun i : Fin (m + 1) ↦ Y i.1) P :=
      h_indep.precomp (@Fin.val_injective (m + 1))
    rw [hi.map_fun_eq_pi_map (fun i : Fin (m + 1) ↦ hY i.1)]
    congr 1; funext i; exact h_law i.1
  let F_pi : (Fin (m + 1) → ℝ) → ℝ≥0∞ := fun v ↦
    ENNReal.ofReal (Real.exp (((∑ i : Fin (m + 1), v i) / Real.sqrt (m + 1 : ℕ)) ^ 2 / (2 * β)))
  have hF_pi_meas : Measurable F_pi := Measurable.ennreal_ofReal
    ((((Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i).div_const
      _).pow_const 2).div_const _).exp
  have hlintegral_eq : ∫⁻ ω, ENNReal.ofReal (g_fn ω) ∂P =
      ∑' k : Fin (m + 1) → ℤ, F_pi (fun i ↦ x (k i)) * ∏ i : Fin (m + 1), ν {x (k i)} := by
    have hcomp : (fun ω ↦ ENNReal.ofReal (g_fn ω)) =
        fun ω ↦ F_pi (fun i : Fin (m + 1) ↦ Y i.1 ω) := by
      ext ω; dsimp only [F_pi, g_fn]
      rw [normalizedSum_def, Fin.sum_univ_eq_sum_range (fun j ↦ Y j ω) (m + 1)]
    rw [hcomp, ← lintegral_map' hF_pi_meas.aemeasurable
      (AEMeasurable.of_eval fun i ↦ hY i.1), hpi_map]
    exact lintegral_pi_lattice hh hn₀ hν_lat
  let A_enn : Fin (m + 1) → (Fin (m + 1) → ℤ) → ℝ≥0∞ := fun r k ↦
    ENNReal.ofReal (Real.exp (-(∑ j : Fin (m + 1), (x (k r) - x (k j)) ^ 2) / (4 * β)) *
      ∏ i : Fin (m + 1), f (k i))
  have hsummand_eq : ∀ k : Fin (m + 1) → ℤ,
      F_pi (fun i ↦ x (k i)) * ∏ i : Fin (m + 1), ν {x (k i)} =
        ENNReal.ofReal ((latticeSpanN h n₀ / Real.sqrt (2 * Real.pi)) ^
          (((m + 1 : ℕ) : ℝ) / β)) *
          ∏ r : Fin (m + 1), (A_enn r k) ^ (((m + 1 : ℕ) : ℝ)⁻¹) := fun k ↦ by
    have hν_sing : ∀ i : Fin (m + 1),
        ν {x (k i)} = ENNReal.ofReal (f (k i) * (q (k i)) ^ (1 / β)) := fun i ↦ by
      dsimp only [f]
      rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos (quantizedGaussianWeight_pos hh hn₀ _) _).ne',
        measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have hprod_ν : (∏ i : Fin (m + 1), ν {x (k i)}) =
        ENNReal.ofReal ((∏ i : Fin (m + 1), f (k i)) * ∏ i : Fin (m + 1), (q (k i)) ^ (1 / β)) := by
      simp_rw [hν_sing]
      rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ mul_nonneg (hf_nn _)
        (Real.rpow_nonneg (quantizedGaussianWeight_pos hh hn₀ _).le _)), Finset.prod_mul_distrib]
    rw [hprod_ν, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    have hlhs_r : Real.exp (((∑ i : Fin (m + 1), x (k i)) / Real.sqrt (m + 1 : ℕ)) ^ 2 / (2 * β)) *
        ((∏ i : Fin (m + 1), f (k i)) * ∏ i : Fin (m + 1), (q (k i)) ^ (1 / β)) =
        (latticeSpanN h n₀ / Real.sqrt (2 * Real.pi)) ^ (((m + 1 : ℕ) : ℝ) / β) *
          (Real.exp (-(∑ r : Fin (m + 1), ∑ j : Fin (m + 1), (x (k r) - x (k j)) ^ 2) /
            (4 * ((m + 1 : ℕ) : ℝ) * β)) * ∏ i : Fin (m + 1), f (k i)) := by
      calc _ = (Real.exp (((∑ i : Fin (m + 1), x (k i)) / Real.sqrt (m + 1 : ℕ)) ^ 2 /
                (2 * β)) * ∏ i : Fin (m + 1), (q (k i)) ^ (1 / β)) *
                ∏ i : Fin (m + 1), f (k i) := by ring
        _ = _ := by rw [prod_latticePoint_sub_pow hh hn₀ hβ_pos m k]; ring
    rw [hlhs_r, ENNReal.ofReal_mul (Real.rpow_nonneg (div_nonneg hδ_pos.le h2pi_pos.le) _)]
    congr 1
    have hN_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hr_pow : ∀ r : Fin (m + 1), (A_enn r k) ^ (((m + 1 : ℕ) : ℝ)⁻¹) =
        ENNReal.ofReal ((Real.exp (-(∑ j : Fin (m + 1), (x (k r) - x (k j)) ^ 2) / (4 * β)) *
          ∏ i : Fin (m + 1), f (k i)) ^ (((m + 1 : ℕ) : ℝ)⁻¹)) := fun r ↦ by
      dsimp only [A_enn]
      exact ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Real.exp_pos _).le
        (Finset.prod_nonneg fun i _ ↦ hf_nn _)) (inv_nonneg.mpr hN_pos.le)
    simp_rw [hr_pow]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun r _ ↦ Real.rpow_nonneg
      (mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun i _ ↦ hf_nn _)) _)]
    congr 1
    rw [Finset.prod_congr rfl (fun r _ ↦ Real.mul_rpow (Real.exp_pos _).le
      (Finset.prod_nonneg fun i _ ↦ hf_nn _)), Finset.prod_mul_distrib]
    congr 1
    · rw [Finset.prod_congr rfl (fun r _ ↦ (Real.exp_mul _ _).symm), ← Real.exp_sum]
      congr 1
      rw [← Finset.sum_mul, ← Finset.sum_div, ← Finset.sum_neg_distrib]
      field_simp [hN_pos.ne', hβ_pos.ne']
    · rw [Finset.prod_const, Finset.card_fin, ← Real.rpow_natCast,
        ← Real.rpow_mul (Finset.prod_nonneg fun i _ ↦ hf_nn _), inv_mul_cancel₀ hN_pos.ne',
        Real.rpow_one]
  have htsum_Ar : ∀ r : Fin (m + 1), ∑' k : Fin (m + 1) → ℤ, A_enn r k =
      ENNReal.ofReal (latticeHeatNormConst h n₀ (2 * β) ^ m *
        ∑' z : ℤ, (latticeGaussSmooth h n₀ (2 * β) f z) ^ m * f z) := fun r ↦ by
    let e := Fin.insertNthEquiv (fun _ : Fin (m + 1) ↦ ℤ) r
    rw [← e.tsum_eq]
    have hfun : ∀ p : ℤ × (Fin m → ℤ), A_enn r (e p) =
        ENNReal.ofReal (f p.1) * ∏ j : Fin m,
          ENNReal.ofReal (Real.exp (-(x p.1 - x (p.2 j)) ^ 2 / (4 * β)) * f (p.2 j)) := by
      rintro ⟨z, k'⟩; dsimp only [A_enn]
      have hsum_k : ∑ j : Fin (m + 1), (x (e (z, k') r) - x (e (z, k') j)) ^ 2 =
          ∑ j : Fin m, (x z - x (k' j)) ^ 2 := by
        rw [Fin.sum_univ_succAbove _ r]; simp [e]
      have hprod_k : ∏ i : Fin (m + 1), f (e (z, k') i) = f z * ∏ j : Fin m, f (k' j) := by
        rw [Fin.prod_univ_succAbove _ r]; simp [e]
      rw [hsum_k, hprod_k, ← Finset.sum_neg_distrib, Finset.sum_div]
      rw [Real.exp_sum, mul_left_comm, ← Finset.prod_mul_distrib, ENNReal.ofReal_mul (hf_nn z),
        ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ mul_nonneg (Real.exp_pos _).le (hf_nn _))]
    simp_rw [hfun]
    rw [tsum_prod']
    have hkernel : ∀ z w : ℤ, Real.exp (-(x z - x w) ^ 2 / (4 * β)) =
        Real.exp (-((z - w : ℝ) ^ 2 * (latticeSpanN h n₀) ^ 2) / (2 * (2 * β))) := fun z w ↦ by
      congr 1
      have : x z - x w = (z - w : ℝ) * latticeSpanN h n₀ := by
        dsimp only [x]; rw [latticePoint_eq_add, latticePoint_eq_add]; ring
      rw [this]; ring
    have hinner : ∀ z : ℤ,
        (∑' k' : Fin m → ℤ, ENNReal.ofReal (f z) * ∏ j : Fin m,
          ENNReal.ofReal (Real.exp (-(x z - x (k' j)) ^ 2 / (4 * β)) * f (k' j))) =
        ENNReal.ofReal (f z * (latticeHeatNormConst h n₀ (2 * β) *
          latticeGaussSmooth h n₀ (2 * β) f z) ^ m) := fun z ↦ by
      rw [ENNReal.tsum_mul_left,
        ennreal_tsum_fin_pi (fun (_ : Fin m) w ↦
          ENNReal.ofReal (Real.exp (-(x z - x w) ^ 2 / (4 * β)) * f w)),
        Finset.prod_const, Finset.card_fin]
      have hsum_z' : Summable fun w : ℤ ↦ Real.exp (-(x z - x w) ^ 2 / (4 * β)) * f w :=
        (summable_gaussKernel_mul_abs hα hβ hh hn₀ (by positivity : 0 < 2 * β) hf_sum z).congr
          fun w ↦ by rw [hkernel z w, abs_of_nonneg (hf_nn w)]
      have htsum_z : (∑' w : ℤ, ENNReal.ofReal (Real.exp (-(x z - x w) ^ 2 / (4 * β)) * f w)) =
          ENNReal.ofReal (latticeHeatNormConst h n₀ (2 * β) *
            latticeGaussSmooth h n₀ (2 * β) f z) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun w ↦ mul_nonneg (Real.exp_pos _).le (hf_nn w))
          hsum_z', latticeGaussSmooth_def, mul_inv_cancel_left₀ hC2β_pos.ne']
        exact congrArg ENNReal.ofReal (tsum_congr fun w ↦ by rw [hkernel z w])
      rw [htsum_z, ← ENNReal.ofReal_pow (mul_nonneg hC2β_pos.le (hT_nn z)) m,
        ← ENNReal.ofReal_mul (hf_nn z)]
    have hprod_sum : Summable fun z : ℤ ↦ (latticeGaussSmooth h n₀ (2 * β) f z) ^ m * f z := by
      have hα1 : 0 < α - 1 := sub_pos.mpr hα
      have hαγ : α ≤ β * (m : ℝ) := by
        have : α - 1 ≤ (m : ℝ) := by linarith [show α ≤ (m : ℝ) + 1 by simpa using hαn]
        calc α = β * (α - 1) := by rw [hβ]; field_simp [hα1.ne']
          _ ≤ β * (m : ℝ) := mul_le_mul_of_nonneg_left this hβ_pos.le
      have hsm := (prop_Gaussian_smooth hα hβ hh hn₀ (by positivity : 0 < 2 * β) hf_sum).2.2
        (β * (m : ℝ)) hαγ
      exact Real.summable_mul_of_Lp_Lq_of_nonneg hpq.symm (fun z ↦ pow_nonneg (hT_nn z) m) hf_nn
        (hsm.1.congr fun z ↦ by
          rw [abs_of_nonneg (hT_nn z), ← Real.rpow_natCast, ← Real.rpow_mul (hT_nn z),
            mul_comm (m : ℝ) β])
        (hf_sum.congr fun k ↦ by rw [abs_of_nonneg (hf_nn k)])
    simp_rw [hinner]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun z ↦ mul_nonneg (hf_nn z)
      (pow_nonneg (mul_nonneg hC2β_pos.le (hT_nn z)) m))
      ((hprod_sum.mul_left (latticeHeatNormConst h n₀ (2 * β) ^ m)).congr
        fun z ↦ by rw [mul_pow]; ring)]
    congr 1
    rw [show (fun z : ℤ ↦ f z * (latticeHeatNormConst h n₀ (2 * β) *
        latticeGaussSmooth h n₀ (2 * β) f z) ^ m) = fun z ↦ latticeHeatNormConst h n₀ (2 * β) ^ m *
        ((latticeGaussSmooth h n₀ (2 * β) f z) ^ m * f z) by ext z; rw [mul_pow]; ring,
      tsum_mul_left]
  have hRHS_enn : ∫⁻ ω, ENNReal.ofReal (g_fn ω) ∂P ≤
      ENNReal.ofReal (((h + Real.sqrt (2 * β)) / quantizedGaussianMassSum a h n₀ *
        Real.exp (renyiDiv (ENNReal.ofReal α) ν (quantizedGaussianMeasure a h n₀)).toReal) ^
          (((m + 1 : ℕ) : ℝ) / β)) := by
    rw [hlintegral_eq]; simp_rw [hsummand_eq]; rw [ENNReal.tsum_mul_left]
    calc _ ≤ ENNReal.ofReal ((latticeSpanN h n₀ / Real.sqrt (2 * Real.pi)) ^
              (((m + 1 : ℕ) : ℝ) / β)) *
            ∏ r : Fin (m + 1), (∑' k : Fin (m + 1) → ℤ, A_enn r k) ^ (((m + 1 : ℕ) : ℝ)⁻¹) :=
          mul_le_mul_right (ennreal_tsum_prod_le_prod_tsum_rpow_inv A_enn) _
      _ = ENNReal.ofReal ((latticeSpanN h n₀ / Real.sqrt (2 * Real.pi)) ^
              (((m + 1 : ℕ) : ℝ) / β) * (latticeHeatNormConst h n₀ (2 * β) ^ m *
                ∑' z : ℤ, (latticeGaussSmooth h n₀ (2 * β) f z) ^ m * f z)) := by
          simp_rw [htsum_Ar]
          rw [Finset.prod_const, Finset.card_fin, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
            inv_mul_cancel₀ (by positivity : ((m + 1 : ℕ) : ℝ) ≠ 0), ENNReal.rpow_one,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg (div_nonneg hδ_pos.le h2pi_pos.le) _)]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (le_trans (mul_le_mul_of_nonneg_left hsingle_bound
            (Real.rpow_nonneg (div_nonneg hδ_pos.le h2pi_pos.le) _)) hfinal_le)
  have hg_int : Integrable g_fn P := by
    refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, show (fun ω ↦ ‖g_fn ω‖ₑ) = fun ω ↦ ENNReal.ofReal (g_fn ω) by
      ext ω; simp [g_fn, Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)]]
    exact hRHS_enn.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hg_int, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω ↦ (Real.exp_pos _).le)
    hg_int.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (Real.rpow_nonneg (by positivity) _) hRHS_enn

/-! ### 3. Block Sums, MGF Integrability, and `coro_integrability` -/

private lemma sum_range_mul_eq_sum_sum (g : ℕ → ℝ) (ℓ n₀ : ℕ) :
    ∑ i ∈ Finset.range (ℓ * n₀), g i =
      ∑ m ∈ Finset.range ℓ, ∑ j ∈ Finset.range n₀, g (m * n₀ + j) := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

private lemma normalizedSum_block_eq {Ω : Type*} (X : ℕ → Ω → ℝ) (ℓ n₀ : ℕ) (ω : Ω) :
    normalizedSum X (ℓ * n₀) ω =
      normalizedSum (fun m ω' ↦ normalizedSum (fun j ↦ X (m * n₀ + j)) n₀ ω') ℓ ω := by
  simp only [normalizedSum_def, sum_range_mul_eq_sum_sum (fun i ↦ X i ω) ℓ n₀]
  rw [← Finset.sum_div, div_div, mul_comm (Real.sqrt n₀) (Real.sqrt ℓ),
    ← Real.sqrt_mul (Nat.cast_nonneg ℓ), ← Nat.cast_mul]

private lemma block_normalizedSum_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P) {n₀ : ℕ} :
    iIndepFun (fun m ω ↦ normalizedSum (fun j ↦ X (m * n₀ + j)) n₀ ω) P := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  let Y : ℕ → Ω → ℝ := fun m ω ↦ normalizedSum (fun j ↦ X (m * n₀ + j)) n₀ ω
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  let idxSet : ℕ → Finset ℕ := fun m ↦ (Finset.range n₀).image (fun j ↦ m * n₀ + j)
  have hdisj : ∀ m₁ m₂ : ℕ, m₁ ≠ m₂ → Disjoint (idxSet m₁) (idxSet m₂) := by
    intro m₁ m₂ hne; rw [Finset.disjoint_left]; intro x hx₁ hx₂
    rcases Finset.mem_image.mp hx₁ with ⟨j₁, hj₁, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨j₂, hj₂, heq⟩
    rw [Finset.mem_range] at hj₁ hj₂
    rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
    · have : (m₁ + 1) * n₀ ≤ m₂ * n₀ := Nat.mul_le_mul_right n₀ hlt; nlinarith
    · exact hne rfl
    · have : (m₂ + 1) * n₀ ≤ m₁ * n₀ := Nat.mul_le_mul_right n₀ hgt; nlinarith
  intro T
  induction T using Finset.induction_on with
  | empty => intro sets _; simp [measure_univ]
  | @insert m₀ T hm₀ ih =>
    intro sets hsets
    let U : Finset ℕ := T.biUnion idxSet
    have hTU : Disjoint (idxSet m₀) U := by
      rw [Finset.disjoint_left]; intro x hx hxU
      rcases Finset.mem_biUnion.mp hxU with ⟨m₁, hm₁, hxm₁⟩
      exact Finset.disjoint_left.mp (hdisj m₀ m₁ (fun h ↦ hm₀ (h ▸ hm₁))) hx hxm₁
    have hind_TU := h_indep.indepFun_finset₀ (idxSet m₀) U hTU hX
    let φ₀ : (idxSet m₀ → ℝ) → ℝ := fun v ↦
      (∑ j : Fin n₀, v ⟨m₀ * n₀ + j.1,
        Finset.mem_image.mpr ⟨j.1, Finset.mem_range.mpr j.2, rfl⟩⟩) / Real.sqrt n₀
    let φT : (U → ℝ) → (T → ℝ) := fun v m ↦
      (∑ j : Fin n₀, v ⟨m.1 * n₀ + j.1, Finset.mem_biUnion.mpr ⟨m.1, m.2,
        Finset.mem_image.mpr ⟨j.1, Finset.mem_range.mpr j.2, rfl⟩⟩⟩) / Real.sqrt n₀
    have hcomp0 : φ₀ ∘ (fun ω (i : idxSet m₀) ↦ X i.1 ω) = Y m₀ := by
      ext ω; dsimp [φ₀, Y]
      rw [normalizedSum_def, Fin.sum_univ_eq_sum_range (fun j ↦ X (m₀ * n₀ + j) ω) n₀]
    have hcompT : φT ∘ (fun ω (i : U) ↦ X i.1 ω) = fun ω (m : T) ↦ Y m.1 ω := by
      ext ω m; dsimp [φT, Y]
      rw [normalizedSum_def, Fin.sum_univ_eq_sum_range (fun j ↦ X (m.1 * n₀ + j) ω) n₀]
    have hind_Y : IndepFun (Y m₀) (fun ω (m : T) ↦ Y m.1 ω) P := by
      rw [← hcomp0, ← hcompT]
      exact hind_TU.comp (by fun_prop) (Measurable.of_eval fun _ ↦ by fun_prop)
    let B : Set (T → ℝ) := Set.univ.pi fun m : T ↦ sets m.1
    have hB_meas : MeasurableSet B :=
      MeasurableSet.univ_pi fun m ↦ hsets m.1 (Finset.mem_insert_of_mem m.2)
    have hpre_B : ((fun ω (m : T) ↦ Y m.1 ω) ⁻¹' B) = ⋂ m ∈ T, Y m ⁻¹' sets m := by
      ext ω; simp [B]
    rw [Finset.set_biInter_insert, ← hpre_B,
      hind_Y.measure_inter_preimage_eq_mul _ _ (hsets m₀ (Finset.mem_insert_self m₀ T)) hB_meas,
      hpre_B, ih (fun m hm ↦ hsets m (Finset.mem_insert_of_mem hm)), Finset.prod_insert hm₀]

private lemma block_normalizedSum_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    {μ : Measure ℝ} (h_law : ∀ i, P.map (X i) = μ) (n₀ m : ℕ) :
    P.map (fun ω ↦ normalizedSum (fun j ↦ X (m * n₀ + j)) n₀ ω) = normalizedSumLaw P X n₀ := by
  let φ : (Fin n₀ → ℝ) → ℝ := fun v ↦ (∑ j : Fin n₀, v j) / Real.sqrt n₀
  have hφ_meas : Measurable φ := by fun_prop
  have hinj : Function.Injective (fun j : Fin n₀ ↦ m * n₀ + j.1) := fun _ _ h ↦
    Fin.ext (Nat.add_left_cancel h)
  have hpi1 : P.map (fun ω (j : Fin n₀) ↦ X (m * n₀ + j.1) ω) =
      Measure.pi (fun _ : Fin n₀ ↦ μ) := by
    have hi : iIndepFun (fun j : Fin n₀ ↦ X (m * n₀ + j.1)) P := h_indep.precomp hinj
    rw [hi.map_fun_eq_pi_map (fun j : Fin n₀ ↦ hX (m * n₀ + j.1))]
    congr 1; funext j; exact h_law (m * n₀ + j.1)
  have hpi2 : P.map (fun ω (j : Fin n₀) ↦ X j.1 ω) = Measure.pi (fun _ : Fin n₀ ↦ μ) := by
    have hi : iIndepFun (fun j : Fin n₀ ↦ X j.1) P := h_indep.precomp (@Fin.val_injective n₀)
    rw [hi.map_fun_eq_pi_map (fun j : Fin n₀ ↦ hX j.1)]
    congr 1; funext j; exact h_law j.1
  have h1 : (fun ω ↦ normalizedSum (fun j ↦ X (m * n₀ + j)) n₀ ω) =
      φ ∘ (fun ω (j : Fin n₀) ↦ X (m * n₀ + j.1) ω) := by
    ext ω; dsimp [φ]; rw [normalizedSum_def, Fin.sum_univ_eq_sum_range (fun j ↦ X (m * n₀ + j) ω)]
  have h2 : normalizedSum X n₀ = φ ∘ (fun ω (j : Fin n₀) ↦ X j.1 ω) := by
    ext ω; dsimp [φ]; rw [normalizedSum_def, Fin.sum_univ_eq_sum_range (fun j ↦ X j ω)]
  rw [normalizedSumLaw_def, h1, h2, ← AEMeasurable.map_map_of_aemeasurable hφ_meas.aemeasurable
    (AEMeasurable.of_eval fun j ↦ hX (m * n₀ + j.1)),
    ← AEMeasurable.map_map_of_aemeasurable hφ_meas.aemeasurable
      (AEMeasurable.of_eval fun j ↦ hX j.1), hpi1, hpi2]

/-- If `D_α(S_{n₀} ‖ Z_{n₀}) < ∞` for some `n₀ ≥ 1` and `α > 1`, then `X₀` has finite moment
generating function `E[exp(t * X₀)] < ∞` for every `t : ℝ`. -/
theorem integrable_exp_mul_of_renyiDiv_lt_top {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α a h : ℝ} (hα : 1 < α) {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    {μ : Measure ℝ} (h_law : ∀ i, P.map (X i) = μ) (hlat : IsLatticeLaw μ a h)
    (h_div : renyiDiv (ENNReal.ofReal α) (normalizedSumLaw P X n₀)
      (quantizedGaussianMeasure a h n₀) < ⊤) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * X 0 ω)) P := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have : IsProbabilityMeasure (normalizedSumLaw P X n₀) :=
    isProbabilityMeasure_normalizedSumLaw hX n₀
  let ℓ : ℕ := Nat.ceil α
  have hαℓ : α ≤ (ℓ : ℝ) := Nat.le_ceil α
  have hℓ : 1 ≤ ℓ := by
    have : (1 : ℝ) < (ℓ : ℝ) := hα.trans_le hαℓ
    exact_mod_cast (by linarith : (1 : ℝ) ≤ (ℓ : ℝ))
  let β : ℝ := α / (α - 1)
  have hβ_pos : 0 < β := div_pos (zero_lt_one.trans hα) (sub_pos.mpr hα)
  let Y : ℕ → Ω → ℝ := fun m ω ↦ normalizedSum (fun j ↦ X (m * n₀ + j)) n₀ ω
  have hY_meas : ∀ m, AEMeasurable (Y m) P := fun m ↦
    aemeasurable_normalizedSum (fun j ↦ hX (m * n₀ + j)) n₀
  have hcrit := (prop_subGaussian_critical hα (rfl : β = α / (α - 1)) hlat.pos_span hn₀
    (isLatticeLaw_normalizedSumLaw hX h_law hlat hn₀) h_div
    (block_normalizedSum_iIndepFun h_indep hX) hY_meas
    (block_normalizedSum_map h_indep hX h_law n₀) hℓ hαℓ).1
  let N : ℕ := ℓ * n₀
  have hN : 1 ≤ N := Nat.mul_pos hℓ hn₀
  let s : ℝ := t * Real.sqrt N
  have hSn_int : Integrable (fun ω ↦ Real.exp (t * ∑ i ∈ Finset.range N, X i ω)) P := by
    refine Integrable.mono' (hcrit.const_mul (Real.exp (β * s ^ 2 / 2)))
      (((Finset.aemeasurable_fun_sum _ fun i _ ↦ hX i).const_mul t).exp).aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hid : t * ∑ i ∈ Finset.range N, X i ω = s * normalizedSum Y ℓ ω := by
      rw [← normalizedSum_block_eq X ℓ n₀ ω, normalizedSum_def]
      dsimp only [s, N]
      rw [mul_assoc, mul_div_cancel₀ _ (Real.sqrt_pos.mpr (by positivity)).ne']
    rw [hid]
    have hsq : 0 ≤ (normalizedSum Y ℓ ω - β * s) ^ 2 / (2 * β) :=
      div_nonneg (sq_nonneg _) (by positivity)
    linarith [show (normalizedSum Y ℓ ω) ^ 2 / (2 * β) + β * s ^ 2 / 2 - s * normalizedSum Y ℓ ω =
      (normalizedSum Y ℓ ω - β * s) ^ 2 / (2 * β) by field_simp [hβ_pos.ne']; ring]
  let A : Ω → ℝ := fun ω ↦ Real.exp (t * X 0 ω)
  let B : Ω → ℝ := fun ω ↦ Real.exp (t * (∑ i ∈ Finset.Ico 1 N, X i) ω)
  have hind_AB : A ⟂ᵢ[P] B :=
    (h_indep.indepFun_finsetSum_of_notMem₀ hX (s := Finset.Ico 1 N) (i := 0) (by simp)).symm.comp
      (measurable_const_mul t).exp (measurable_const_mul t).exp
  have hAB_eq : (fun ω ↦ A ω * B ω) = fun ω ↦ Real.exp (t * ∑ i ∈ Finset.range N, X i ω) := by
    ext ω; dsimp only [A, B]
    rw [Finset.sum_apply, ← Real.exp_add, ← mul_add, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot hN]
  have hB_meas : AEStronglyMeasurable B P :=
    ((Finset.aemeasurable_sum _ fun i _ ↦ hX i).const_mul t).exp.aestronglyMeasurable
  have hB_ne0 : ¬ B =ᵐ[P] 0 := fun h0 ↦
    (h0.mono fun ω hω ↦ (Real.exp_pos _).ne' hω).exists.elim fun _ h ↦ h
  exact hind_AB.integrable_left_of_integrable_op (· * ·) 1 one_ne_zero
    (fun x y ↦ by simp [eNorm_mul]) (hAB_eq ▸ hSn_int)
    (((hX 0).const_mul t).exp).aestronglyMeasurable hB_meas hB_ne0

private lemma integral_exp_linear_sub_quad {b : ℝ} (hb : 0 < b) (c : ℝ) :
    ∫ t : ℝ, Real.exp (c * t - b * t ^ 2) =
      Real.sqrt (Real.pi / b) * Real.exp (c ^ 2 / (4 * b)) := by
  have hrew : ∀ t : ℝ, c * t - b * t ^ 2 = c ^ 2 / (4 * b) + (-b * (t - c / (2 * b)) ^ 2) :=
    fun t ↦ by field_simp [hb.ne']; ring
  simp_rw [hrew, Real.exp_add, integral_const_mul]
  rw [integral_sub_right_eq_self (fun t : ℝ ↦ Real.exp (-b * t ^ 2)) (c / (2 * b)),
    integral_gaussian b, mul_comm]

/-- **Global `L^{ℓ n₀}` integrability of the tilted MGF (`coro:integrability`)**:
under `1 < α`, `β = α / (α - 1)`, `1 ≤ n₀`, i.i.d. `X` on `a + ℤ * h`, and
`D_α(S_{n₀} ‖ Z_{n₀}) < ∞`, the function `ψ(t) = E[exp(t X₀)] exp(-β t^2 / 2)` belongs to
`L^{ℓ n₀}(ℝ)` for every integer `ℓ ≥ α`, with
`∫ t, ψ(t)^(ℓ n₀) ≤ √(2π / (β ℓ n₀)) * ((h + √(2β)) / Q_{n₀} * exp(D_α(S_{n₀} ‖ Z_{n₀})))^(ℓ / β)`.
-/
theorem coro_integrability {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α β a h : ℝ} (hα : 1 < α) (hβ : β = α / (α - 1))
    {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    {μ : Measure ℝ} (h_law : ∀ i, P.map (X i) = μ) (hlat : IsLatticeLaw μ a h)
    (h_div : renyiDiv (ENNReal.ofReal α) (normalizedSumLaw P X n₀)
      (quantizedGaussianMeasure a h n₀) < ⊤)
    {ℓ : ℕ} (hαℓ : α ≤ (ℓ : ℝ)) :
    Integrable (fun t : ℝ ↦ (mgf (X 0) P t * Real.exp (-β * t ^ 2 / 2)) ^ (ℓ * n₀)) ∧
      ∫ t : ℝ, (mgf (X 0) P t * Real.exp (-β * t ^ 2 / 2)) ^ (ℓ * n₀) ≤
        Real.sqrt (2 * Real.pi / (β * ((ℓ * n₀ : ℕ) : ℝ))) *
          ((h + Real.sqrt (2 * β)) / quantizedGaussianMassSum a h n₀ *
            Real.exp (renyiDiv (ENNReal.ofReal α) (normalizedSumLaw P X n₀)
              (quantizedGaussianMeasure a h n₀)).toReal) ^ ((ℓ : ℝ) / β) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have : IsProbabilityMeasure (normalizedSumLaw P X n₀) :=
    isProbabilityMeasure_normalizedSumLaw hX n₀
  have hh : 0 < h := hlat.pos_span
  have hQ_pos : 0 < quantizedGaussianMassSum a h n₀ := quantizedGaussianMassSum_pos hh hn₀
  have hℓ : 1 ≤ ℓ := by
    have : (1 : ℝ) < (ℓ : ℝ) := hα.trans_le hαℓ
    exact_mod_cast (by linarith : (1 : ℝ) ≤ (ℓ : ℝ))
  have hβ_pos : 0 < β := (holderConjugate_of_one_lt hα hβ).symm.pos
  let n : ℕ := ℓ * n₀
  have hn_pos : (0 : ℝ) < n := by positivity
  have hint_X0 : ∀ t : ℝ, Integrable (fun ω ↦ Real.exp (t * X 0 ω)) P :=
    integrable_exp_mul_of_renyiDiv_lt_top hα hn₀ h_indep hX h_law hlat h_div
  have hint_Xi : ∀ i : ℕ, ∀ t : ℝ, Integrable (fun ω ↦ Real.exp (t * X i ω)) P := fun i t ↦
    (IdentDistrib.comp ⟨hX i, hX 0, by rw [h_law i, h_law 0]⟩
      (measurable_const_mul t).exp).integrable_iff.mpr (hint_X0 t)
  let Y : ℕ → Ω → ℝ := fun m ω ↦ normalizedSum (fun j ↦ X (m * n₀ + j)) n₀ ω
  have hcrit := prop_subGaussian_critical hα hβ hh hn₀
    (isLatticeLaw_normalizedSumLaw hX h_law hlat hn₀) h_div
    (block_normalizedSum_iIndepFun h_indep hX)
    (fun m ↦ aemeasurable_normalizedSum (fun j ↦ hX (m * n₀ + j)) n₀)
    (block_normalizedSum_map h_indep hX h_law n₀) hℓ hαℓ
  rw [show normalizedSum Y ℓ = normalizedSum X n from
    funext fun ω ↦ (normalizedSum_block_eq X ℓ n₀ ω).symm] at hcrit
  have hψ_cont : Continuous fun t : ℝ ↦ (mgf (X 0) P t * Real.exp (-β * t ^ 2 / 2)) ^ n :=
    ((continuous_mgf hint_X0).mul (by fun_prop)).pow n
  have hψ_eq : ∀ t : ℝ, (mgf (X 0) P t * Real.exp (-β * t ^ 2 / 2)) ^ n =
      ∫ ω, Real.exp (t * Real.sqrt n * normalizedSum X n ω - (n : ℝ) * β * t ^ 2 / 2) ∂P := by
    intro t
    have hmgf_eq : (mgf (X 0) P t) ^ n = mgf (normalizedSum X n) P (t * Real.sqrt n) := by
      have hprod : ∏ i ∈ Finset.range n, mgf (X i) P t = (mgf (X 0) P t) ^ n := by
        rw [Finset.prod_congr rfl fun i _ ↦
            congrFun (mgf_congr_identDistrib ⟨hX i, hX 0, by rw [h_law i, h_law 0]⟩) t,
          Finset.prod_const, Finset.card_range]
      rw [← hprod, ← h_indep.mgf_sum₀ hX (Finset.range n)]
      simp only [mgf, Finset.sum_apply, normalizedSum_def]
      exact integral_congr_ae (ae_of_all _ fun ω ↦ by
        field_simp [(Real.sqrt_pos.mpr hn_pos).ne'])
    rw [mul_pow, hmgf_eq, ← Real.exp_nat_mul, mgf, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only; rw [← Real.exp_add]; congr 1; ring
  have hF_meas : AEMeasurable (fun p : ℝ × Ω ↦
      ENNReal.ofReal (Real.exp (p.1 * Real.sqrt n * normalizedSum X n p.2 -
        (n : ℝ) * β * p.1 ^ 2 / 2))) (volume.prod P) := by
    have h1 : AEMeasurable (fun p : ℝ × Ω ↦ p.1) (volume.prod P) := measurable_fst.aemeasurable
    have h2 : AEMeasurable (fun p : ℝ × Ω ↦ normalizedSum X n p.2) (volume.prod P) :=
      (aemeasurable_normalizedSum hX n).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd
    exact ((((h1.mul_const _).mul h2).sub
      (((h1.pow_const 2).const_mul _).div_const _)).exp).ennreal_ofReal
  have hint_t_fixed : ∀ t : ℝ, Integrable (fun ω ↦
      Real.exp (t * Real.sqrt n * normalizedSum X n ω - (n : ℝ) * β * t ^ 2 / 2)) P := by
    intro t
    have hind' : iIndepFun (fun i ↦ (hX i).mk (X i)) P :=
      (iIndepFun_congr (fun i ↦ (hX i).ae_eq_mk)).mp h_indep
    have hsum' := hind'.integrable_exp_mul_sum (s := Finset.range n)
      (fun i ↦ (hX i).measurable_mk) fun i _ ↦
      (hint_Xi i t).congr (by filter_upwards [(hX i).ae_eq_mk] with ω hω; rw [hω])
    have hsum_int : Integrable (fun ω ↦ Real.exp (t * ∑ i ∈ Finset.range n, X i ω)) P := by
      refine hsum'.congr ?_
      filter_upwards [(ae_ball_iff (Finset.countable_toSet _)).mpr fun i _ ↦
        (hX i).ae_eq_mk.symm] with ω hω
      simp only [Finset.sum_apply]; congr 2; exact Finset.sum_congr rfl hω
    rw [show (fun ω ↦ Real.exp (t * Real.sqrt n * normalizedSum X n ω - (n : ℝ) * β * t ^ 2 / 2)) =
        fun ω ↦ Real.exp (t * ∑ i ∈ Finset.range n, X i ω) *
          Real.exp (-((n : ℝ) * β * t ^ 2 / 2)) by
      ext ω; rw [← Real.exp_add, normalizedSum_def]
      congr 1; field_simp [(Real.sqrt_pos.mpr hn_pos).ne']; ring]
    exact hsum_int.mul_const _
  have htonelli : ∫⁻ t : ℝ, ENNReal.ofReal ((mgf (X 0) P t * Real.exp (-β * t ^ 2 / 2)) ^ n) =
      ENNReal.ofReal (Real.sqrt (2 * Real.pi / (β * (n : ℝ)))) *
        ∫⁻ ω, ENNReal.ofReal (Real.exp ((normalizedSum X n ω) ^ 2 / (2 * β))) ∂P := by
    simp_rw [fun t : ℝ ↦ (by
      rw [hψ_eq t, ofReal_integral_eq_lintegral_ofReal (hint_t_fixed t)
        (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)] :
      ENNReal.ofReal ((mgf (X 0) P t * Real.exp (-β * t ^ 2 / 2)) ^ n) =
        ∫⁻ ω, ENNReal.ofReal (Real.exp (t * Real.sqrt n * normalizedSum X n ω -
          (n : ℝ) * β * t ^ 2 / 2)) ∂P)]
    rw [lintegral_lintegral_swap hF_meas]
    have hinner : ∀ ω : Ω,
        (∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (t * Real.sqrt n * normalizedSum X n ω -
          (n : ℝ) * β * t ^ 2 / 2))) =
        ENNReal.ofReal (Real.sqrt (2 * Real.pi / (β * (n : ℝ)))) *
          ENNReal.ofReal (Real.exp ((normalizedSum X n ω) ^ 2 / (2 * β))) := fun ω ↦ by
      let b : ℝ := (n : ℝ) * β / 2
      have hb : 0 < b := by positivity
      let c : ℝ := Real.sqrt n * normalizedSum X n ω
      have hrew : ∀ t : ℝ, Real.exp (t * Real.sqrt n * normalizedSum X n ω -
          (n : ℝ) * β * t ^ 2 / 2) = Real.exp (c * t - b * t ^ 2) := fun t ↦ by
        dsimp only [b, c]; congr 1; ring
      have hint_t : Integrable (fun t : ℝ ↦ Real.exp (c * t - b * t ^ 2)) :=
        (((integrable_exp_neg_mul_sq hb).comp_sub_right (c / (2 * b))).const_mul
          (Real.exp (c ^ 2 / (4 * b)))).congr (ae_of_all _ fun t ↦ by
            dsimp only; rw [← Real.exp_add]; congr 1; field_simp [hb.ne']; ring)
      simp_rw [hrew]
      rw [← ofReal_integral_eq_lintegral_ofReal hint_t (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
        integral_exp_linear_sub_quad hb c, ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      congr 1
      · congr 1; dsimp only [b]; field_simp [hn_pos.ne', hβ_pos.ne']
      · congr 2; dsimp only [b, c]; rw [mul_pow, Real.sq_sqrt hn_pos.le]
        field_simp [hn_pos.ne', hβ_pos.ne']; ring
    simp_rw [hinner]
    exact lintegral_const_mul' _ _ (by finiteness)
  have hRHS_bound : ∫⁻ t : ℝ, ENNReal.ofReal ((mgf (X 0) P t * Real.exp (-β * t ^ 2 / 2)) ^ n) ≤
      ENNReal.ofReal (Real.sqrt (2 * Real.pi / (β * ((n : ℕ) : ℝ))) *
        ((h + Real.sqrt (2 * β)) / quantizedGaussianMassSum a h n₀ *
          Real.exp (renyiDiv (ENNReal.ofReal α) (normalizedSumLaw P X n₀)
            (quantizedGaussianMeasure a h n₀)).toReal) ^ ((ℓ : ℝ) / β)) := by
    rw [htonelli, ← ofReal_integral_eq_lintegral_ofReal hcrit.1
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le), ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hcrit.2 (Real.sqrt_nonneg _))
  have hψ_nn : ∀ t : ℝ, 0 ≤ (mgf (X 0) P t * Real.exp (-β * t ^ 2 / 2)) ^ n := fun t ↦
    pow_nonneg (mul_nonneg mgf_nonneg (Real.exp_pos _).le) n
  have hψ_int : Integrable (fun t : ℝ ↦ (mgf (X 0) P t * Real.exp (-β * t ^ 2 / 2)) ^ n) := by
    refine ⟨hψ_cont.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, show (fun t : ℝ ↦
        ‖(mgf (X 0) P t * Real.exp (-β * t ^ 2 / 2)) ^ n‖ₑ) = fun t ↦
        ENNReal.ofReal ((mgf (X 0) P t * Real.exp (-β * t ^ 2 / 2)) ^ n) by
      ext t; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hψ_nn t)]]
    exact hRHS_bound.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hψ_int, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hψ_nn) hψ_int.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (Real.sqrt_nonneg _)
    (Real.rpow_nonneg (by positivity) _)) hRHS_bound

end Papers.arxiv_2608_16144
