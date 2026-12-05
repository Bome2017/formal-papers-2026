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
public import Papers.arxiv_2608_16144.LaplaceEstimates
public import Papers.arxiv_2608_16144.RatioAsymptotics

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2608_16144.GaussianMoments
import Papers.arxiv_2608_16144.InfiniteOrderCLT

/-!
# Sublattice Concentration and Divergence Gap

This module formalizes the discrete Gaussian sublattice bound and the asymptotic sublattice
concentration divergence-gap lower bound (`rem:explanation-concentration`) of Zhen Fu and Jiange
Li, *"Central limit theorem in Rényi divergence for lattice random variables"* (`arXiv:2608.16144`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_16144.tsum_stdGaussianPDF_mul_delta_le`:
  exact discrete Gaussian sublattice bound `∑' m : ℤ, φ(c + m * δ) ≤ 1 / √(2π) + 1 / δ`.
* `Papers.arxiv_2608_16144.rem_explanation_concentration`:
  asymptotic sublattice concentration lower bound `2 ≤ liminf_{n → ∞} Γ_n` and
  `log 2 ≤ liminf_{n → ∞} D_∞(S_n ‖ Z_n)` (`rem:explanation-concentration`).

## Source correspondence

* Section 10.4 (`rem:explanation-concentration`, lines 2394--2432) of
  `Renyi_CLT.tex` (`arXiv:2608.16144`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_16144

private lemma isProbabilityMeasure_of_law_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    {μ : Measure ℝ} (h_law : ∀ i, P.map (X i) = μ) : IsProbabilityMeasure μ := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  exact h_law 0 ▸ (Measure.isProbabilityMeasure_map_iff (hX 0)).mpr inferInstance

private lemma isBigO_exp_neg_half_sq_cocompact :
    (fun x : ℝ ↦ ((Real.exp (-(x ^ 2 / 2)) : ℝ) : ℂ)) =O[cocompact ℝ] (|·| ^ (-2 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 8 ?_
  filter_upwards [(isCompact_closedBall (0 : ℝ) 1).compl_mem_cocompact] with x hx
  have hx1 : 1 < |x| := by simpa [Metric.mem_closedBall, Real.dist_eq] using hx
  have hx0 : 0 < |x| := zero_lt_one.trans hx1
  have hnorm_rhs : ‖|x| ^ (-2 : ℝ)‖ = (x ^ 2)⁻¹ := by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), Real.rpow_neg hx0.le]
    norm_cast; rw [sq_abs]
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, hnorm_rhs]
  have hexp := Real.pow_div_factorial_le_exp (x ^ 2 / 2) (by positivity) 2
  norm_num [Nat.factorial] at hexp
  have hpow : (x ^ 2) ^ 2 / 8 ≤ Real.exp (x ^ 2 / 2) := by
    have : (x ^ 2 / 2) ^ 2 / 2 = (x ^ 2) ^ 2 / 8 := by ring
    linarith
  have h1x : 1 ≤ x ^ 2 := by rw [← sq_abs]; nlinarith
  have hle : x ^ 2 ≤ (x ^ 2) ^ 2 := by nlinarith
  calc Real.exp (-(x ^ 2 / 2)) = (Real.exp (x ^ 2 / 2))⁻¹ := Real.exp_neg _
    _ ≤ ((x ^ 2) ^ 2 / 8)⁻¹ := inv_anti₀ (by positivity) hpow
    _ = 8 * ((x ^ 2) ^ 2)⁻¹ := by ring
    _ ≤ 8 * (x ^ 2)⁻¹ := by gcongr

private lemma isBigO_stdGaussianPDF_cocompact :
    (fun x : ℝ ↦ (stdGaussianPDF x : ℂ)) =O[cocompact ℝ] (|·| ^ (-2 : ℝ)) := by
  have hrew : (fun x : ℝ ↦ (stdGaussianPDF x : ℂ)) = fun x : ℝ ↦
      ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * ((Real.exp (-(x ^ 2 / 2)) : ℝ) : ℂ) := by
    ext x; rw [stdGaussianPDF_eq]; push_cast; rfl
  rw [hrew]
  exact isBigO_exp_neg_half_sq_cocompact.const_mul_left _

private lemma isBigO_stdGaussianPDF_fourier_cocompact :
    (fun t : ℝ ↦ ∫ x : ℝ, (stdGaussianPDF x : ℂ) * Complex.exp (Complex.I * t * x))
      =O[cocompact ℝ] (|·| ^ (-2 : ℝ)) := by
  have heq : (fun t : ℝ ↦ ∫ x : ℝ, (stdGaussianPDF x : ℂ) * Complex.exp (Complex.I * t * x)) =
      fun t : ℝ ↦ ((Real.exp (-(t ^ 2 / 2)) : ℝ) : ℂ) := by
    ext t
    simpa [pow_one] using stdGaussianPDF_rpow_fourierIntegral (ℓ := 1) le_rfl t
  rw [heq]
  exact isBigO_exp_neg_half_sq_cocompact

private lemma summable_stdGaussianPDF_shift (c : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Summable fun m : ℤ ↦ stdGaussianPDF (c + (m : ℝ) * δ) :=
  Complex.summable_ofReal.mp (summable_lattice_of_isBigO isBigO_stdGaussianPDF_cocompact c hδ)

private lemma integrable_stdGaussianPDF_local : Integrable stdGaussianPDF := by
  have : stdGaussianPDF = fun x ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) :=
    funext stdGaussianPDF_eq
  rw [this]
  exact (integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1 / 2)).congr
    (ae_of_all _ fun x ↦ by ring_nf) |>.const_mul _

private lemma integral_Ioi_stdGaussianPDF :
    ∫ x in Set.Ioi (0 : ℝ), stdGaussianPDF x = 1 / 2 := by
  have hint_all : ∫ x : ℝ, stdGaussianPDF x = 1 := by
    simpa [pow_one] using integral_stdGaussianPDF_pow (ℓ := 1) le_rfl
  have hint_neg : ∫ x in Set.Iic (0 : ℝ), stdGaussianPDF x =
      ∫ x in Set.Ioi (0 : ℝ), stdGaussianPDF x := by
    have hcomp := integral_comp_neg_Ioi (0 : ℝ) stdGaussianPDF
    rw [neg_zero] at hcomp
    simpa only [stdGaussianPDF_neg] using hcomp.symm
  have hint_split : (∫ x in Set.Iic (0 : ℝ), stdGaussianPDF x) +
      (∫ x in Set.Ioi (0 : ℝ), stdGaussianPDF x) = 1 := by
    rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      integrable_stdGaussianPDF_local.integrableOn integrable_stdGaussianPDF_local.integrableOn,
      Set.Iic_union_Ioi, setIntegral_univ, hint_all]
  linarith

private lemma stdGaussianPDF_riemann_sum_le {δ : ℝ} (hδ : 0 < δ) :
    δ * ∑' m : ℕ, stdGaussianPDF (((m : ℝ) + 1) * δ) ≤
      ∫ x in Set.Ioi (0 : ℝ), stdGaussianPDF x := by
  rw [← tsum_mul_left]
  refine Real.tsum_le_of_sum_le (fun _ ↦ mul_nonneg hδ.le (stdGaussianPDF_nonneg _)) fun s ↦ ?_
  let N : ℕ := (s.sup id) + 1
  have hs_sub : s ⊆ Finset.range N := fun m hm ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hm))
  have hterm : ∀ m : ℕ, δ * stdGaussianPDF (((m : ℝ) + 1) * δ) ≤
      ∫ x in Set.Ioc ((m : ℝ) * δ) (((m : ℝ) + 1) * δ), stdGaussianPDF x := fun m ↦ by
    have hle : (m : ℝ) * δ ≤ ((m : ℝ) + 1) * δ := by nlinarith
    let c : ℝ := stdGaussianPDF (((m : ℝ) + 1) * δ)
    have hconst : ∫ _ in Set.Ioc ((m : ℝ) * δ) (((m : ℝ) + 1) * δ), c = δ * c := by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le hle, smul_eq_mul,
        show ((m : ℝ) + 1) * δ - (m : ℝ) * δ = δ by ring, mul_comm]
    have hint_c : IntegrableOn (fun _ : ℝ ↦ c) (Set.Ioc ((m : ℝ) * δ) (((m : ℝ) + 1) * δ)) :=
      integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    have hbound : ∀ x ∈ Set.Ioc ((m : ℝ) * δ) (((m : ℝ) + 1) * δ), c ≤ stdGaussianPDF x :=
      fun x hx ↦ stdGaussianPDF_antitoneOn
        (le_trans (mul_nonneg (Nat.cast_nonneg m) hδ.le) hx.1.le)
        (mul_nonneg (by positivity) hδ.le) hx.2
    exact hconst.symm.trans_le (setIntegral_mono_on hint_c
      integrable_stdGaussianPDF_local.integrableOn measurableSet_Ioc hbound)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range N) : Set ℕ) fun m : ℕ ↦
      Set.Ioc ((m : ℝ) * δ) (((m : ℝ) + 1) * δ) := by
    intro m₁ _ m₂ _ hne
    rw [Function.onFun_apply]
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · rw [Set.disjoint_left]; intro x hx1 hx2
      have hle : ((m₁ : ℝ) + 1) * δ ≤ (m₂ : ℝ) * δ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) hδ.le
      linarith [hx1.2, hx2.1]
    · rw [Set.disjoint_left]; intro x hx1 hx2
      have hle : ((m₂ : ℝ) + 1) * δ ≤ (m₁ : ℝ) * δ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) hδ.le
      linarith [hx2.2, hx1.1]
  have hbiu : (⋃ m ∈ Finset.range N, Set.Ioc ((m : ℝ) * δ) (((m : ℝ) + 1) * δ)) ⊆
      Set.Ioi (0 : ℝ) := by
    refine Set.iUnion₂_subset fun m _ x hx ↦ ?_
    exact lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg m) hδ.le) hx.1
  have hsum_int : ∑ m ∈ Finset.range N,
      ∫ x in Set.Ioc ((m : ℝ) * δ) (((m : ℝ) + 1) * δ), stdGaussianPDF x =
      ∫ x in ⋃ m ∈ Finset.range N, Set.Ioc ((m : ℝ) * δ) (((m : ℝ) + 1) * δ),
        stdGaussianPDF x :=
    (integral_biUnion_finset (Finset.range N) (fun _ _ ↦ measurableSet_Ioc) hdisj
      fun _ _ ↦ integrable_stdGaussianPDF_local.integrableOn).symm
  calc ∑ m ∈ s, δ * stdGaussianPDF (((m : ℝ) + 1) * δ)
      ≤ ∑ m ∈ Finset.range N, δ * stdGaussianPDF (((m : ℝ) + 1) * δ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hs_sub
          fun m _ _ ↦ mul_nonneg hδ.le (stdGaussianPDF_nonneg _)
    _ ≤ ∑ m ∈ Finset.range N,
          ∫ x in Set.Ioc ((m : ℝ) * δ) (((m : ℝ) + 1) * δ), stdGaussianPDF x :=
        Finset.sum_le_sum fun m _ ↦ hterm m
    _ = ∫ x in ⋃ m ∈ Finset.range N, Set.Ioc ((m : ℝ) * δ) (((m : ℝ) + 1) * δ),
          stdGaussianPDF x := hsum_int
    _ ≤ ∫ x in Set.Ioi (0 : ℝ), stdGaussianPDF x :=
        setIntegral_mono_set integrable_stdGaussianPDF_local.integrableOn
          (ae_of_all _ fun _ ↦ stdGaussianPDF_nonneg _) (Eventually.of_forall hbiu)

private lemma tsum_stdGaussianPDF_shift_le_zero (c : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∑' m : ℤ, stdGaussianPDF (c + (m : ℝ) * δ) ≤
      ∑' m : ℤ, stdGaussianPDF ((m : ℝ) * δ) := by
  have hf_cont : Continuous (fun x : ℝ ↦ (stdGaussianPDF x : ℂ)) := by
    have hrew : (fun x : ℝ ↦ (stdGaussianPDF x : ℂ)) = fun x : ℝ ↦
        (((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) : ℝ) : ℂ) := by
      ext x; rw [stdGaussianPDF_eq]
    rw [hrew]; fun_prop
  have hps_c := poisson_summation_lattice hf_cont isBigO_stdGaussianPDF_cocompact
    isBigO_stdGaussianPDF_fourier_cocompact c hδ
  have hps_0 := poisson_summation_lattice hf_cont isBigO_stdGaussianPDF_cocompact
    isBigO_stdGaussianPDF_fourier_cocompact 0 hδ
  have hs_fourier :=
    summable_fourierIntegral_lattice_of_isBigO isBigO_stdGaussianPDF_fourier_cocompact c hδ
  have hs_fourier0 :=
    summable_fourierIntegral_lattice_of_isBigO isBigO_stdGaussianPDF_fourier_cocompact 0 hδ
  have hnorm_c : ‖(δ : ℂ) * ∑' k : ℤ, (stdGaussianPDF (c + (k : ℝ) * δ) : ℂ)‖ =
      δ * ∑' m : ℤ, stdGaussianPDF (c + (m : ℝ) * δ) := by
    rw [← Complex.ofReal_tsum, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg hδ.le (tsum_nonneg fun _ ↦ stdGaussianPDF_nonneg _))]
  have h0_eq : (δ : ℂ) * ∑' k : ℤ, (stdGaussianPDF (0 + (k : ℝ) * δ) : ℂ) =
      ((δ * ∑' m : ℤ, stdGaussianPDF ((m : ℝ) * δ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_tsum, ← Complex.ofReal_mul]; congr 2; simp only [zero_add]
  have hps0_re : δ * ∑' m : ℤ, stdGaussianPDF ((m : ℝ) * δ) =
      ∑' k : ℤ, Real.exp (-((2 * Real.pi * (k : ℝ) / δ) ^ 2 / 2)) := by
    have := congrArg Complex.re hps_0
    rw [h0_eq, Complex.ofReal_re, Complex.re_tsum hs_fourier0] at this
    refine this.trans (tsum_congr fun k ↦ ?_)
    have hhat := stdGaussianPDF_rpow_fourierIntegral (ℓ := 1) le_rfl (2 * Real.pi * k / δ)
    simp only [pow_one, Nat.cast_one, Real.one_rpow, Nat.sub_self, pow_zero, div_one, one_mul,
      mul_zero, zero_div, Complex.ofReal_zero, Complex.exp_zero, mul_one] at hhat ⊢
    rw [hhat, Complex.ofReal_re]
  have hnorm_le : ‖∑' k : ℤ,
      (∫ x : ℝ, (stdGaussianPDF x : ℂ) * Complex.exp (Complex.I *
        ((2 * Real.pi * (k : ℝ) / δ : ℝ) : ℂ) * x)) *
        Complex.exp (-Complex.I * ((2 * Real.pi * (k : ℝ) * c / δ : ℝ) : ℂ))‖ ≤
      ∑' k : ℤ, Real.exp (-((2 * Real.pi * (k : ℝ) / δ) ^ 2 / 2)) := by
    refine (norm_tsum_le_tsum_norm hs_fourier.norm).trans_eq (tsum_congr fun k ↦ ?_)
    have hexp1 : ‖Complex.exp (-Complex.I * ((2 * Real.pi * (k : ℝ) * c / δ : ℝ) : ℂ))‖ = 1 := by
      rw [show -Complex.I * ((2 * Real.pi * (k : ℝ) * c / δ : ℝ) : ℂ) =
        ((-(2 * Real.pi * (k : ℝ) * c / δ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    have hhat := stdGaussianPDF_rpow_fourierIntegral (ℓ := 1) le_rfl (2 * Real.pi * k / δ)
    simp only [pow_one, Nat.cast_one, Real.one_rpow, Nat.sub_self, pow_zero, div_one,
      one_mul] at hhat
    rw [norm_mul, hexp1, mul_one, hhat, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, mul_one]
  have hmul_le : δ * ∑' m : ℤ, stdGaussianPDF (c + (m : ℝ) * δ) ≤
      δ * ∑' m : ℤ, stdGaussianPDF ((m : ℝ) * δ) := by
    rw [← hnorm_c, hps_c]
    exact hnorm_le.trans_eq hps0_re.symm
  exact (mul_le_mul_iff_of_pos_left hδ).mp hmul_le

/-- Exact discrete Gaussian sublattice bound: for every shift `c : ℝ` and mesh `δ > 0`,
`∑' m : ℤ, stdGaussianPDF (c + m * δ) ≤ 1 / √(2π) + 1 / δ`. -/
theorem tsum_stdGaussianPDF_mul_delta_le (c : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∑' m : ℤ, stdGaussianPDF (c + (m : ℝ) * δ) ≤ 1 / Real.sqrt (2 * Real.pi) + 1 / δ := by
  have hre := tsum_stdGaussianPDF_shift_le_zero c hδ
  let f : ℤ → ℝ := fun m ↦ stdGaussianPDF ((m : ℝ) * δ)
  have hs0 : Summable f := by
    simpa only [f, zero_add] using summable_stdGaussianPDF_shift 0 hδ
  have hs1 : Summable fun m : ℕ ↦ f ((m : ℤ) + 1) :=
    hs0.comp_injective fun _ _ h ↦ by omega
  have hs2 : Summable fun m : ℕ ↦ f (-((m : ℤ) + 1)) :=
    hs0.comp_injective fun _ _ h ↦ by omega
  have hsplit_f : ∑' m : ℤ, f m =
      (∑' m : ℕ, f ((m : ℤ) + 1)) + f 0 + ∑' m : ℕ, f (-((m : ℤ) + 1)) :=
    tsum_of_add_one_of_neg_add_one hs1 hs2
  have hneg_eq : (∑' m : ℕ, f (-((m : ℤ) + 1))) =
      ∑' m : ℕ, stdGaussianPDF (((m : ℝ) + 1) * δ) :=
    tsum_congr fun m ↦ by
      dsimp only [f]
      rw [show ((-((m : ℤ) + 1) : ℤ) : ℝ) * δ = -(((m : ℝ) + 1) * δ) by
        push_cast; ring, stdGaussianPDF_neg]
  have hpos_eq : (∑' m : ℕ, f ((m : ℤ) + 1)) =
      ∑' m : ℕ, stdGaussianPDF (((m : ℝ) + 1) * δ) :=
    tsum_congr fun m ↦ by dsimp only [f]; push_cast; rfl
  have hf0 : f 0 = 1 / Real.sqrt (2 * Real.pi) := by
    dsimp only [f]
    rw [Int.cast_zero, zero_mul, stdGaussianPDF_eq, zero_pow two_ne_zero, zero_div, neg_zero,
      Real.exp_zero, mul_one, one_div]
  have hriemann := stdGaussianPDF_riemann_sum_le hδ
  rw [integral_Ioi_stdGaussianPDF] at hriemann
  have h2 : 2 * ∑' m : ℕ, stdGaussianPDF (((m : ℝ) + 1) * δ) ≤ 1 / δ := by
    rw [le_div_iff₀ hδ]; linarith
  have h0_bound : ∑' m : ℤ, f m ≤ 1 / Real.sqrt (2 * Real.pi) + 1 / δ := by
    rw [hsplit_f, hpos_eq, hneg_eq, hf0]; linarith
  exact hre.trans h0_bound

/-- Sublattice concentration lower bound (`rem:explanation-concentration`, lines 2403--2430):
if under `CondSG μ` there exist `t_k : ℝ` with `A(t_k) → 0` and integer multipliers `m_k ≥ 2`
(`h_k = m_k * h`) such that the `n`-fold tilted sum concentrates on the proper sublattice
`√n * a + ℤ * (h_k / √n)` as `k → ∞` for each `n ≥ 1`, then
`2 ≤ liminf_{n → ∞} Γ_n` (in `ℝ≥0∞`) and `log 2 ≤ liminf_{n → ∞} D_∞(S_n ‖ Z_n)`. -/
theorem rem_explanation_concentration {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    {μ : Measure ℝ} (h_law : ∀ i, P.map (X i) = μ) {a h : ℝ} (hlat : IsLatticeLaw μ a h)
    (hSG : CondSG μ) (t : ℕ → ℝ) (htA : Tendsto (fun k ↦ laplaceDefectA μ (t k)) atTop (𝓝 0))
    (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k)
    (hconc : ∀ n : ℕ, 1 ≤ n → Tendsto (fun k : ℕ ↦
      ∑' r : ℤ, Real.exp (Real.sqrt n * t k * latticePoint a ((m k : ℝ) * h) n r) *
        sumMass P X a h n (r * (m k : ℤ)) / (mgf id μ (t k)) ^ n) atTop (𝓝 1)) :
    (2 : ℝ≥0∞) ≤ liminf (fun n : ℕ ↦ ENNReal.ofReal (supRatioGamma P X a h n)) atTop ∧
      ENNReal.ofReal (Real.log 2) ≤
        liminf (fun n : ℕ ↦ maxDiv (normalizedSumLaw P X n) (quantizedGaussianMeasure a h n))
          atTop := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have : IsProbabilityMeasure μ := isProbabilityMeasure_of_law_sub h_indep hX h_law
  have hh := hlat.pos_span
  have hfixed_n : ∀ n : ℕ, 1 ≤ n →
      1 / (h / Real.sqrt (2 * Real.pi * (n : ℝ)) + 1 / 2) ≤ supRatioGamma P X a h n := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    have hbdd := bddAbove_sumMass_div_quantizedGaussianWeight h_indep hX h_law hSG a hh hn
    have hΓ_pos : 0 < supRatioGamma P X a h n :=
      lt_of_lt_of_le (inv_pos.mpr (quantizedGaussianMassSum_pos hh hn))
        ((inv_le_iff_one_le_mul₀' (quantizedGaussianMassSum_pos hh hn)).mpr
          (by rw [mul_comm]; exact
            one_le_mul_quantizedGaussianMassSum_supRatioGamma h_indep hX h_law hlat hn hbdd))
    have hk_bd : ∀ k : ℕ,
        Real.exp (-(n : ℝ) * laplaceDefectA μ (t k)) *
            (∑' r : ℤ, Real.exp (Real.sqrt n * t k * latticePoint a ((m k : ℝ) * h) n r) *
              sumMass P X a h n (r * (m k : ℤ)) / (mgf id μ (t k)) ^ n) /
            (h / Real.sqrt (2 * Real.pi * (n : ℝ)) + 1 / (m k : ℝ)) ≤
          supRatioGamma P X a h n := by
      intro k
      have hm_pos : (0 : ℝ) < (m k : ℝ) := by exact_mod_cast (by have := hm k; omega : 0 < m k)
      have hδk_pos : 0 < latticeSpanN ((m k : ℝ) * h) n := latticeSpanN_pos (mul_pos hm_pos hh) hn
      have hL_exp : (mgf id μ (t k)) ^ n =
          Real.exp ((n : ℝ) * (t k) ^ 2 / 2 - (n : ℝ) * laplaceDefectA μ (t k)) := by
        have h1 : mgf id μ (t k) = Real.exp ((t k) ^ 2 / 2 - laplaceDefectA μ (t k)) := by
          rw [laplaceDefectA_def, sub_sub_cancel, exp_cgf (X := id) (hSG.integrable_exp (t k))]
        rw [h1, ← Real.exp_nat_mul]; congr 1; ring
      have hpt_r : ∀ r : ℤ,
          Real.exp (-(n : ℝ) * laplaceDefectA μ (t k)) *
              (Real.exp (Real.sqrt n * t k * latticePoint a ((m k : ℝ) * h) n r) *
                sumMass P X a h n (r * (m k : ℤ)) / (mgf id μ (t k)) ^ n) ≤
            supRatioGamma P X a h n *
              (latticeSpanN h n *
                stdGaussianPDF (latticePoint a ((m k : ℝ) * h) n r - Real.sqrt n * t k)) := by
        intro r
        let j : ℤ := r * (m k : ℤ)
        have hxj : latticePoint a h n j = latticePoint a ((m k : ℝ) * h) n r := by
          simp only [latticePoint_def, j, Int.cast_mul, Int.cast_natCast]; ring
        have hsup_j := le_ciSup hbdd j
        rw [← supRatioGamma_def] at hsup_j
        have hp_le := (div_le_iff₀ (quantizedGaussianWeight_pos hh hn j)).mp hsup_j
        have hpdf_shift : stdGaussianPDF (latticePoint a h n j - Real.sqrt n * t k) =
            stdGaussianPDF (latticePoint a h n j) *
              Real.exp (Real.sqrt n * t k * latticePoint a h n j - (n : ℝ) * (t k) ^ 2 / 2) := by
          rw [stdGaussianPDF_eq, stdGaussianPDF_eq, mul_assoc, ← Real.exp_add]
          congr 2
          have hsqn : (Real.sqrt n) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
          calc -((latticePoint a h n j - Real.sqrt n * t k) ^ 2 / 2)
              = -((latticePoint a h n j) ^ 2 / 2) +
                  Real.sqrt n * t k * latticePoint a h n j - (Real.sqrt n) ^ 2 * (t k) ^ 2 / 2 := by
                  ring
            _ = -((latticePoint a h n j) ^ 2 / 2) +
                  (Real.sqrt n * t k * latticePoint a h n j - (n : ℝ) * (t k) ^ 2 / 2) := by
                  rw [hsqn]; ring
        rw [← hxj, hpdf_shift, ← mul_assoc (latticeSpanN h n), ← quantizedGaussianWeight_def,
          hL_exp]
        have hfactor : Real.exp (-(n : ℝ) * laplaceDefectA μ (t k)) *
            (Real.exp (Real.sqrt n * t k * latticePoint a h n j) * sumMass P X a h n j /
              Real.exp ((n : ℝ) * (t k) ^ 2 / 2 - (n : ℝ) * laplaceDefectA μ (t k))) =
            sumMass P X a h n j *
              Real.exp (Real.sqrt n * t k * latticePoint a h n j - (n : ℝ) * (t k) ^ 2 / 2) := by
          rw [show (n : ℝ) * (t k) ^ 2 / 2 - (n : ℝ) * laplaceDefectA μ (t k) =
            (n : ℝ) * (t k) ^ 2 / 2 + (-(n : ℝ) * laplaceDefectA μ (t k)) by ring,
            Real.exp_add, sub_eq_add_neg (Real.sqrt n * t k * latticePoint a h n j),
            Real.exp_add, Real.exp_neg]
          field_simp [(Real.exp_pos _).ne']
        rw [hfactor, ← mul_assoc (supRatioGamma P X a h n)]
        exact mul_le_mul_of_nonneg_right hp_le (Real.exp_pos _).le
      have hs0 := summable_stdGaussianPDF_shift
        ((n : ℝ) * a / Real.sqrt n - Real.sqrt n * t k) hδk_pos
      have hs_rhs : Summable fun r : ℤ ↦
          supRatioGamma P X a h n * (latticeSpanN h n *
            stdGaussianPDF (latticePoint a ((m k : ℝ) * h) n r - Real.sqrt n * t k)) :=
        ((hs0.congr fun r ↦ by
          rw [latticePoint_eq_add]; congr 1; ring).mul_left _).mul_left _
      have hs_lhs : Summable fun r : ℤ ↦
          Real.exp (-(n : ℝ) * laplaceDefectA μ (t k)) *
            (Real.exp (Real.sqrt n * t k * latticePoint a ((m k : ℝ) * h) n r) *
              sumMass P X a h n (r * (m k : ℤ)) / (mgf id μ (t k)) ^ n) :=
        Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (Real.exp_pos _).le
          (div_nonneg (mul_nonneg (Real.exp_pos _).le measureReal_nonneg)
            (pow_nonneg mgf_nonneg n))) hpt_r hs_rhs
      have hts := hs_lhs.tsum_le_tsum hpt_r hs_rhs
      rw [tsum_mul_left, tsum_mul_left, tsum_mul_left] at hts
      have hgauss_bd : latticeSpanN h n *
          ∑' r : ℤ, stdGaussianPDF (latticePoint a ((m k : ℝ) * h) n r - Real.sqrt n * t k) ≤
          h / Real.sqrt (2 * Real.pi * (n : ℝ)) + 1 / (m k : ℝ) := by
        have hsum_le := tsum_stdGaussianPDF_mul_delta_le
          ((n : ℝ) * a / Real.sqrt n - Real.sqrt n * t k) hδk_pos
        have hrew : (∑' r : ℤ,
            stdGaussianPDF (latticePoint a ((m k : ℝ) * h) n r - Real.sqrt n * t k)) =
            ∑' r : ℤ, stdGaussianPDF (((n : ℝ) * a / Real.sqrt n - Real.sqrt n * t k) +
              (r : ℝ) * latticeSpanN ((m k : ℝ) * h) n) :=
          tsum_congr fun r ↦ by rw [latticePoint_eq_add]; congr 1; ring
        rw [hrew]
        refine (mul_le_mul_of_nonneg_left hsum_le (latticeSpanN_pos hh hn).le).trans_eq ?_
        rw [latticeSpanN_def, latticeSpanN_def, Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi)]
        field_simp [hh.ne', hsqn_pos.ne', hm_pos.ne',
          (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne']
      have hdiv := hts.trans (mul_le_mul_of_nonneg_left hgauss_bd hΓ_pos.le)
      have hden_pos : 0 < h / Real.sqrt (2 * Real.pi * (n : ℝ)) + 1 / (m k : ℝ) := by positivity
      exact (div_le_iff₀ hden_pos).mpr (by linarith)
    have hk_bd2 : ∀ k : ℕ,
        Real.exp (-(n : ℝ) * laplaceDefectA μ (t k)) *
            (∑' r : ℤ, Real.exp (Real.sqrt n * t k * latticePoint a ((m k : ℝ) * h) n r) *
              sumMass P X a h n (r * (m k : ℤ)) / (mgf id μ (t k)) ^ n) /
            (h / Real.sqrt (2 * Real.pi * (n : ℝ)) + 1 / 2) ≤
          supRatioGamma P X a h n := fun k ↦ by
      have hm2 : (2 : ℝ) ≤ (m k : ℝ) := by exact_mod_cast hm k
      have hm_le : (1 : ℝ) / (m k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hm2
      have hnum_nn : 0 ≤ Real.exp (-(n : ℝ) * laplaceDefectA μ (t k)) *
          (∑' r : ℤ, Real.exp (Real.sqrt n * t k * latticePoint a ((m k : ℝ) * h) n r) *
            sumMass P X a h n (r * (m k : ℤ)) / (mgf id μ (t k)) ^ n) :=
        mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun _ ↦
          div_nonneg (mul_nonneg (Real.exp_pos _).le measureReal_nonneg) (pow_nonneg mgf_nonneg n))
      have hden_pos : 0 < h / Real.sqrt (2 * Real.pi * (n : ℝ)) + 1 / (m k : ℝ) := by positivity
      exact (div_le_div_of_nonneg_left hnum_nn hden_pos (by linarith)).trans (hk_bd k)
    have hexpA : Tendsto (fun k ↦ Real.exp (-(n : ℝ) * laplaceDefectA μ (t k))) atTop (𝓝 1) := by
      rw [← Real.exp_zero]
      exact (Real.continuous_exp.tendsto 0).comp (by simpa using (htA.const_mul (-(n : ℝ))))
    exact le_of_tendsto (by simpa only [one_mul] using ((hexpA.mul (hconc n hn)).div_const _))
      (Eventually.of_forall hk_bd2)
  have hb_lim : Tendsto (fun n : ℕ ↦
      1 / (h / Real.sqrt (2 * Real.pi * (n : ℝ)) + 1 / 2)) atTop (𝓝 2) := by
    have h0 : Tendsto (fun n : ℕ ↦ h / Real.sqrt (2 * Real.pi * (n : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_sqrt_atTop.comp
          (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : 0 < 2 * Real.pi)))
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).div (h0.add_const (1 / 2 : ℝ)) (by norm_num)
    simpa [Pi.div_def, one_div] using h1
  have hGamma_enn : (2 : ℝ≥0∞) ≤
      liminf (fun n : ℕ ↦ ENNReal.ofReal (supRatioGamma P X a h n)) atTop := by
    have hB_enn : Tendsto (fun n : ℕ ↦
        ENNReal.ofReal (1 / (h / Real.sqrt (2 * Real.pi * (n : ℝ)) + 1 / 2))) atTop
        (𝓝 (2 : ℝ≥0∞)) := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
      exact (ENNReal.continuous_ofReal.tendsto 2).comp hb_lim
    rw [← hB_enn.liminf_eq]
    refine liminf_le_liminf ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact ENNReal.ofReal_le_ofReal (hfixed_n n hn)
  exact ⟨hGamma_enn,
    ofReal_log_two_le_liminf_maxDiv_of_two_le h_indep hX h_law hlat hSG hGamma_enn⟩

end Papers.arxiv_2608_16144
