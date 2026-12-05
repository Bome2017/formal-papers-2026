module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan A. Judd, Amedeo Roberto Esposito,
   "On the Impossibility of Estimating the Average Mixing Time", arXiv:2610.10860,
   https://arxiv.org/abs/2610.10860. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_10860.BinomialDerivative

import PaperLib.Probability.Concentration.Cantelli
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Finset.Sort
import Mathlib.Probability.Moments.SubGaussian
import Papers.arxiv_2610_10860.BinomialAtom
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable

/-!
# Finite Binomial Inverse Modulus (`prop:finite-binomial-inverse`) and Pinsker Upper Bound

Formalization of `prop:finite-binomial-inverse` (`eq:Bk-inverse-lipschitz`, `eq:Bk-inverse-size`)
and the Pinsker upper bound $B_k(u) \le u\sqrt{k}$ on $[0, 1/2]$.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2610_10860

/-! ### 1. Finite-trial binomial inverse modulus (`prop:finite-binomial-inverse`) -/

section FiniteBinomialInverse

/-- Universal Lipschitz constant $L := \sqrt{2\pi} e^{17}$ in `prop:finite-binomial-inverse`. -/
noncomputable def rademacherLipConst : ℝ := Real.sqrt (2 * Real.pi) * Real.exp 17

lemma rademacherLipConst_def :
    rademacherLipConst = Real.sqrt (2 * Real.pi) * Real.exp 17 := by
  rw [rademacherLipConst]

lemma rademacherLipConst_pos : 0 < rademacherLipConst := by
  rw [rademacherLipConst_def]; positivity

private lemma measureReal_sub_le_half_tvDist {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (s : Set α) :
    μ.real s - ν.real s ≤ (1 / 2 : ℝ) * MeasureTheory.tvDist μ ν := by
  classical
  have := Fintype.ofFinite α
  have hsum_zero : ∑ x : α, (μ.real {x} - ν.real {x}) = 0 := by
    rw [Finset.sum_sub_distrib]; simp
  let S : Finset α := Finset.univ.filter (· ∈ s)
  have hmeas (ρ : Measure α) [IsFiniteMeasure ρ] : ρ.real s = ∑ x ∈ S, ρ.real {x} := by
    rw [show s = ⋃ x ∈ S, ({x} : Set α) by ext x; simp [S],
      measureReal_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
        fun _ _ ↦ measurableSet_singleton _]
  rw [hmeas μ, hmeas ν, ← Finset.sum_sub_distrib, MeasureTheory.tvDist_eq_tsum_abs_singleton,
    tsum_fintype]
  have h1 : ∑ x ∈ S, (μ.real {x} - ν.real {x}) ≤ ∑ x ∈ S, |μ.real {x} - ν.real {x}| :=
    Finset.sum_le_sum fun x _ ↦ le_abs_self _
  have h2 : ∑ x ∈ S, (μ.real {x} - ν.real {x}) ≤ ∑ x ∈ Sᶜ, |μ.real {x} - ν.real {x}| := by
    have hcompl : ∑ x ∈ S, (μ.real {x} - ν.real {x}) = -∑ x ∈ Sᶜ, (μ.real {x} - ν.real {x}) := by
      linarith [Finset.sum_add_sum_compl S (fun x ↦ μ.real {x} - ν.real {x})]
    rw [hcompl, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun x _ ↦ neg_le_abs _
  linarith [Finset.sum_add_sum_compl S (fun x ↦ |μ.real {x} - ν.real {x}|)]

private lemma three_div_sqrt_lt_one_and_pos {k : ℕ} (hk : 82 ≤ k) :
    (0 : ℝ) < k ∧ 0 < Real.sqrt k ∧ 9 ≤ Real.sqrt k ∧ 3 / Real.sqrt k ≤ 1 / 3 ∧
      3 / Real.sqrt k < 1 := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hsqrt_pos := Real.sqrt_pos.mpr hk_pos
  have hsqrt_ge9 : 9 ≤ Real.sqrt k := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9)]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 81 ≤ k))
  have ha13 : 3 / Real.sqrt k ≤ 1 / 3 :=
    (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqrt_ge9).trans (by norm_num)
  exact ⟨hk_pos, hsqrt_pos, hsqrt_ge9, ha13, by linarith⟩

private lemma rademacherBlockTV_three_div_sqrt_gt {k : ℕ} (hk : 10 ≤ k) :
    (3 / 8 : ℝ) < rademacherBlockTV k (3 / Real.sqrt k) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hsqrt_gt3 : 3 < Real.sqrt k := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num; exact_mod_cast (by omega : 9 < k))
  set a : ℝ := 3 / Real.sqrt k
  have ha0 : 0 < a := by positivity
  have ha1 : a < 1 := (div_lt_one (by positivity)).mpr hsqrt_gt3
  let μ := rademacherSignMeasure k a ha0.le ha1
  let Z : Fin k → (Fin k → Bool) → ℝ := fun i x ↦ if x i then (1 : ℝ) else -1
  let S : (Fin k → Bool) → ℝ := fun x ↦ ∑ i : Fin k, Z i x
  have hZ_memLp (i : Fin k) : MemLp (Z i) 2 μ :=
    MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by dsimp only [Z]; cases x i <;> simp)
  have hS_memLp : MemLp S 2 μ := memLp_finsetSum Finset.univ fun i _ ↦ hZ_memLp i
  have hZ_int (i : Fin k) : ∫ x, Z i x ∂μ = a := by
    have hcoord : HasLaw (Function.eval i : (Fin k → Bool) → Bool)
        (bernoulliMeasure true false ⟨(1 + a) / 2, rademacherMeanUnit_mem_Icc ha0.le ha1⟩)
        μ := by
      dsimp only [μ]; rw [rademacherSignMeasure_def]
      exact (measurePreserving_eval (fun _ : Fin k ↦
        bernoulliMeasure true false ⟨(1 + a) / 2, rademacherMeanUnit_mem_Icc ha0.le ha1⟩) i).hasLaw
    have hmp : ∫ x, Z i x ∂μ =
        ∫ b : Bool, (if b then (1 : ℝ) else -1)
          ∂(bernoulliMeasure true false ⟨(1 + a) / 2, rademacherMeanUnit_mem_Icc ha0.le ha1⟩) :=
      hcoord.integral_comp (f := fun b : Bool ↦ if b then (1 : ℝ) else -1)
        Measurable.of_discrete.aestronglyMeasurable
    rw [hmp, integral_bernoulliMeasure]
    simp only [smul_eq_mul, ↓reduceIte, Bool.false_eq_true]; ring
  have hZ_var (i : Fin k) : variance (Z i) μ = 1 - a ^ 2 := by
    rw [variance_eq_sub (hZ_memLp i), hZ_int i]
    have hsq : ∀ x : Fin k → Bool, Z i x ^ 2 = 1 := fun x ↦ by
      dsimp only [Z]; cases x i <;> norm_num
    simp_rw [Pi.pow_apply, hsq, integral_const, probReal_univ, smul_eq_mul, mul_one]
  have hS_int : μ[S] = (k : ℝ) * a := by
    change ∫ x, ∑ i : Fin k, Z i x ∂μ = (k : ℝ) * a
    rw [integral_finsetSum Finset.univ fun i _ ↦ (hZ_memLp i).integrable one_le_two]
    simp_rw [hZ_int, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hS_var : variance S μ = (k : ℝ) * (1 - a ^ 2) := by
    have hind : iIndepFun Z μ := by
      dsimp only [μ]; rw [rademacherSignMeasure_def]
      exact (iIndepFun_pi (μ := fun _ : Fin k ↦
        bernoulliMeasure true false ⟨(1 + a) / 2, rademacherMeanUnit_mem_Icc ha0.le ha1⟩)
        (fun _ ↦ aemeasurable_id)).comp (fun _ b ↦ if b then (1 : ℝ) else -1)
        (fun _ ↦ Measurable.of_discrete)
    have hS_fun : S = ∑ i : Fin k, Z i := by ext x; simp [S]
    rw [hS_fun, IndepFun.variance_sum (fun i _ ↦ hZ_memLp i) fun i _ j _ hij ↦ hind.indepFun hij]
    simp_rw [hZ_var, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hcant := ProbabilityTheory.measureReal_le_integral_sub_le_variance_div hS_memLp
    (t := (k : ℝ) * a) (mul_pos hk_pos ha0)
  rw [hS_int, hS_var, sub_self] at hcant
  have hka_sq : ((k : ℝ) * a) ^ 2 = 9 * (k : ℝ) := by
    dsimp only [a]; rw [mul_pow, div_pow, Real.sq_sqrt hk_pos.le]
    field_simp [hk_pos.ne']; ring
  have ha_sq : a ^ 2 = 9 / (k : ℝ) := by
    dsimp only [a]; rw [div_pow, Real.sq_sqrt hk_pos.le]; norm_num
  have hvar_lt :
      (k : ℝ) * (1 - a ^ 2) / ((k : ℝ) * (1 - a ^ 2) + ((k : ℝ) * a) ^ 2) < 1 / 10 := by
    have hkr9 : (9 : ℝ) < k := by exact_mod_cast (by omega : 9 < k)
    rw [hka_sq, ha_sq, show (k : ℝ) * (1 - 9 / (k : ℝ)) = (k : ℝ) - 9 by field_simp [hk_pos.ne'],
      div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hPa_pos : 9 / 10 < μ.real {x : Fin k → Bool | 0 < S x} := by
    have hcompl : {x : Fin k → Bool | 0 < S x} = {x : Fin k → Bool | S x ≤ 0}ᶜ := by
      ext x; simp [not_le]
    have hprob : μ.real {x : Fin k → Bool | S x ≤ 0} +
        μ.real {x : Fin k → Bool | S x ≤ 0}ᶜ = 1 := by
      simp only [Measure.real]
      rw [← ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _),
        measure_add_measure_compl MeasurableSet.of_discrete, measure_univ, ENNReal.toReal_one]
    rw [hcompl]; linarith [hcant.trans_lt hvar_lt]
  let μ₀ := rademacherSignMeasure k 0 (le_refl 0) (by norm_num)
  have hP0_pos_le : μ₀.real {x : Fin k → Bool | 0 < S x} ≤ 1 / 2 := by
    let flip : (Fin k → Bool) ≃ (Fin k → Bool) :=
      ⟨fun x i ↦ !(x i), fun x i ↦ !(x i), fun x ↦ funext fun i ↦ by simp,
        fun x ↦ funext fun i ↦ by simp⟩
    have hS_neg (x : Fin k → Bool) : S (flip x) = -S x := by
      dsimp only [S, Z, flip]; rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by cases hxi : x i <;> simp [hxi]
    have hmap : μ₀.map flip = μ₀ := by
      refine Measure.ext_of_measureReal_singleton fun y ↦ ?_
      rw [map_measureReal_apply Measurable.of_discrete (measurableSet_singleton y),
        show flip ⁻¹' {y} = {flip.symm y} by ext x; simp [Equiv.eq_symm_apply],
        rademacherSignMeasure_zero_real_singleton, rademacherSignMeasure_zero_real_singleton]
    have hneg_eq : μ₀.real {x : Fin k → Bool | S x < 0} =
        μ₀.real {x : Fin k → Bool | 0 < S x} := by
      rw [show {x : Fin k → Bool | 0 < S x} = flip ⁻¹' {x : Fin k → Bool | S x < 0} by
          ext x; simp [hS_neg],
        ← map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete, hmap]
    have hdisj : Disjoint {x : Fin k → Bool | 0 < S x} {x : Fin k → Bool | S x < 0} :=
      Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
        change 0 < S x at hx1; change S x < 0 at hx2; linarith
    have hunion : μ₀.real {x : Fin k → Bool | 0 < S x} +
        μ₀.real {x : Fin k → Bool | S x < 0} ≤ 1 := by
      rw [← measureReal_union hdisj MeasurableSet.of_discrete]
      exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    linarith
  have hB_ge : μ.real {x : Fin k → Bool | 0 < S x} -
      μ₀.real {x : Fin k → Bool | 0 < S x} ≤ rademacherBlockTV k a := by
    rw [rademacherBlockTV_eq_half_tvDist k a ha0.le ha1]
    exact measureReal_sub_le_half_tvDist μ μ₀ _
  linarith

private lemma rademacherBlockTV_deriv_lower_on_interval {k : ℕ} (hk : 883 ≤ k) {a : ℝ}
    (ha0 : 0 < a) (ha_le : a ≤ 3 / Real.sqrt k)
    (hloc : ∃ δ > 0, ∀ x ∈ Metric.ball a δ, rademacherBinomThreshold k x =
      rademacherBinomThreshold k a) :
    Real.sqrt k / rademacherLipConst ≤ deriv (rademacherBlockTV k) a := by
  obtain ⟨hk_pos, hsqrt_pos, hsqrt_ge9, h3_le13, h3_lt1⟩ :=
    three_div_sqrt_lt_one_and_pos (by omega : 82 ≤ k)
  have ha1 : a < 1 := ha_le.trans_lt h3_lt1
  have hk1 : 1 ≤ k := by omega
  rw [(rademacherBlockTV_hasDerivAt_of_locallyConstant hk1 ha0 ha1 hloc).deriv]
  set n : ℕ := k - 1
  set p : ℝ := (1 + a) / 2
  set j : ℕ := rademacherBinomThreshold k a - 1
  have hm1 := rademacherBinomThreshold_ge_one hk1 ha0.le ha1
  have hmk := rademacherBinomThreshold_le hk1 ha0.le ha1
  have hj_le : j ≤ n := by omega
  have hp0 : 1 / 3 ≤ p := by dsimp only [p]; linarith [ha_le.trans h3_le13]
  have hp1 : p ≤ 2 / 3 := by dsimp only [p]; linarith [ha_le.trans h3_le13]
  let A : ℝ := 7 * Real.sqrt 2 / 4
  have hA_sq : A ^ 2 = 49 / 8 := by
    dsimp only [A]; rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hceil : ⌈144 * A ^ 2⌉₊ = 882 := by
    rw [show 144 * A ^ 2 = 882 by rw [hA_sq]; norm_num]; norm_num
  have hn_bound : max 4 ⌈144 * A ^ 2⌉₊ ≤ n := by rw [hceil]; omega
  have hj_eq_r : (rademacherLatticeThreshold k a : ℝ) = 2 * (j : ℝ) + 2 - (k : ℝ) := by
    rw [rademacherLatticeThreshold_def, show rademacherBinomThreshold k a = j + 1 by omega]
    push_cast; ring
  have hr_gt := rademacherLatticeThreshold_gt hk1 ha0.le ha1
  have hr_le : (rademacherLatticeThreshold k a : ℝ) ≤ (k : ℝ) * rademacherThresholdH a + 2 := by
    rw [rademacherLatticeThreshold_def, rademacherBinomThreshold_def]
    have hh0 := rademacherThresholdH_nonneg ha0.le ha1
    have hfl_nn : 0 ≤ ⌊((k : ℝ) + (k : ℝ) * rademacherThresholdH a) / 2⌋ :=
      Int.floor_nonneg.mpr (by positivity)
    rw [Int.toNat_of_nonneg (by omega)]
    have := Int.floor_le (((k : ℝ) + (k : ℝ) * rademacherThresholdH a) / 2)
    push_cast; linarith
  have hn_eq : (n : ℝ) = (k : ℝ) - 1 := by dsimp only [n]; rw [Nat.cast_sub hk1]; norm_num
  have hdisp_eq : 2 * ((j : ℝ) - (n : ℝ) * p) = (k : ℝ) * (rademacherThresholdH a - a) +
      ((rademacherLatticeThreshold k a : ℝ) - (k : ℝ) * rademacherThresholdH a - 1 + a) := by
    rw [hj_eq_r, hn_eq]; dsimp only [p]; ring
  have hh_bounds := rademacherThresholdH_bounds ha0 ha1
  have hh_abs : |rademacherThresholdH a - a| ≤ a / 2 := abs_le.mpr
    ⟨by linarith [hh_bounds.1], by linarith [hh_bounds.2]⟩
  have hu_abs :
      |(rademacherLatticeThreshold k a : ℝ) - (k : ℝ) * rademacherThresholdH a - 1 + a| ≤ 2 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have h2_abs : 2 * |(j : ℝ) - (n : ℝ) * p| ≤ (3 / 2 + 2) * Real.sqrt k := by
    calc 2 * |(j : ℝ) - (n : ℝ) * p| = |2 * ((j : ℝ) - (n : ℝ) * p)| := by rw [abs_mul]; norm_num
      _ ≤ |(k : ℝ) * (rademacherThresholdH a - a)| +
            |(rademacherLatticeThreshold k a : ℝ) -
              (k : ℝ) * rademacherThresholdH a - 1 + a| := by
          rw [hdisp_eq]; exact abs_add_le _ _
      _ ≤ (k : ℝ) * (a / 2) + 2 := by rw [abs_mul, abs_of_pos hk_pos]; gcongr
      _ ≤ (k : ℝ) * (3 / Real.sqrt k / 2) + 2 := by gcongr
      _ = (Real.sqrt k ^ 2) * (3 / Real.sqrt k / 2) + 2 := by rw [Real.sq_sqrt hk_pos.le]
      _ = 3 / 2 * Real.sqrt k + 2 := by field_simp [hsqrt_pos.ne']
      _ ≤ (3 / 2 + 2) * Real.sqrt k := by linarith
  have hk2r : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
  have hsqrt_k_le : Real.sqrt k ≤ Real.sqrt 2 * Real.sqrt n := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by rw [hn_eq]; linarith)
  have hdev : |(j : ℝ) - (n : ℝ) * p| ≤ A * Real.sqrt n := by
    calc |(j : ℝ) - (n : ℝ) * p| ≤ (3 / 4 + 1) * Real.sqrt k := by linarith
      _ ≤ (3 / 4 + 1) * (Real.sqrt 2 * Real.sqrt n) := by gcongr
      _ = A * Real.sqrt n := by dsimp only [A]; ring
  have hatom := binomialAtom_ge (by positivity : 0 < A) hn_bound hp0 hp1 hj_le hdev
  have hpi_pos := Real.pi_pos
  have hsqrt_2pi : Real.sqrt (2 / Real.pi) * Real.sqrt (2 * Real.pi) = 2 := by
    rw [← Real.sqrt_mul (by positivity), show (2 / Real.pi) * (2 * Real.pi) = 4 by
        field_simp [hpi_pos.ne']; ring,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hcA_eq : Real.sqrt (2 / Real.pi) * Real.exp (-2 / 3 - 8 / 3 * A ^ 2) =
      2 / rademacherLipConst := by
    rw [rademacherLipConst_def, hA_sq, show (-2 / 3 - 8 / 3 * (49 / 8 : ℝ) : ℝ) = -17 by norm_num,
      Real.exp_neg]
    calc Real.sqrt (2 / Real.pi) * (Real.exp 17)⁻¹
        = (Real.sqrt (2 / Real.pi) * Real.sqrt (2 * Real.pi)) /
            (Real.sqrt (2 * Real.pi) * Real.exp 17) := by
          field_simp [hpi_pos.ne', (Real.exp_pos 17).ne']
      _ = 2 / (Real.sqrt (2 * Real.pi) * Real.exp 17) := by rw [hsqrt_2pi]
  have hsqrt_n_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
  have hsqrt_n_le : Real.sqrt n ≤ Real.sqrt k :=
    Real.sqrt_le_sqrt (by exact_mod_cast (by omega : n ≤ k))
  have hatom' : (2 / rademacherLipConst) / Real.sqrt k ≤
      (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) := by
    rw [hcA_eq] at hatom
    exact (div_le_div_of_nonneg_left (div_nonneg (by norm_num) rademacherLipConst_pos.le)
      hsqrt_n_pos hsqrt_n_le).trans hatom
  have h1mp : 1 - p = (1 - a) / 2 := by dsimp only [p]; ring
  have hkmul : (k : ℝ) / 2 * ((2 / rademacherLipConst) / Real.sqrt k) =
      Real.sqrt k / rademacherLipConst := by
    calc (k : ℝ) / 2 * ((2 / rademacherLipConst) / Real.sqrt k)
        = (Real.sqrt k ^ 2) / 2 * ((2 / rademacherLipConst) / Real.sqrt k) := by
          rw [Real.sq_sqrt hk_pos.le]
      _ = Real.sqrt k / rademacherLipConst := by
          field_simp [hsqrt_pos.ne', rademacherLipConst_pos.ne']
  calc Real.sqrt k / rademacherLipConst
      = (k : ℝ) / 2 * ((2 / rademacherLipConst) / Real.sqrt k) := hkmul.symm
    _ ≤ (k : ℝ) / 2 * ((n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j)) := by gcongr
    _ = (k : ℝ) / 2 * ((n.choose j : ℝ) * ((1 + a) / 2) ^ j * ((1 - a) / 2) ^ (n - j)) := by
        rw [h1mp]

private lemma convex_mul_sub_le_of_sorted_cuts {f : ℝ → ℝ} {C x y : ℝ}
    (hcont : Continuous f) (hxy : x ≤ y) (S : Finset ℝ)
    (hderiv : ∀ t ∈ Set.Ioo x y, t ∉ S → HasDerivAt f (deriv f t) t ∧ C ≤ deriv f t) :
    C * (y - x) ≤ f y - f x := by
  have hchain : ∀ (u v : ℝ), x ≤ u → u ≤ v → v ≤ y →
      (∀ t ∈ Set.Ioo u v, t ∉ S) → C * (v - u) ≤ f v - f u := by
    intro u v hxu huv hvy hno
    refine (convex_Icc u v).mul_sub_le_image_sub_of_le_deriv hcont.continuousOn
      (fun t ht ↦ ?_) (fun t ht ↦ ?_) u (Set.left_mem_Icc.mpr huv) v
      (Set.right_mem_Icc.mpr huv) huv
    · rw [interior_Icc] at ht
      exact (hderiv t ⟨hxu.trans_lt ht.1, ht.2.trans_le hvy⟩
        (hno t ht)).1.differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at ht
      exact (hderiv t ⟨hxu.trans_lt ht.1, ht.2.trans_le hvy⟩ (hno t ht)).2
  have hind : ∀ (l : List ℝ) (u : ℝ), x ≤ u → u ≤ y → (∀ t ∈ l, u < t ∧ t < y) →
      (∀ t ∈ Set.Ioo u y, t ∈ S → t ∈ l) → l.Pairwise (· < ·) → C * (y - u) ≤ f y - f u := by
    intro l
    induction l with
    | nil => exact fun u huy1 huy2 _ hno _ ↦
        hchain u y huy1 huy2 le_rfl fun t ht htS ↦ by simpa using hno t ht htS
    | cons a l ih =>
      intro u huy1 huy2 hbounds hcover hpw
      have ha_bounds := hbounds a List.mem_cons_self
      have hstep1 : C * (a - u) ≤ f a - f u :=
        hchain u a huy1 ha_bounds.1.le ha_bounds.2.le fun t ht htS ↦ by
          rcases List.mem_cons.mp (hcover t ⟨ht.1, ht.2.trans ha_bounds.2⟩ htS) with rfl | ht_l
          · exact absurd ht.2 (lt_irrefl _)
          · linarith [(List.pairwise_cons.mp hpw).1 t ht_l, ht.2]
      have hstep2 : C * (y - a) ≤ f y - f a :=
        ih a (huy1.trans ha_bounds.1.le) ha_bounds.2.le
          (fun t ht ↦
            ⟨(List.pairwise_cons.mp hpw).1 t ht, (hbounds t (List.mem_cons_of_mem a ht)).2⟩)
          (fun t ht htS ↦ by
            rcases List.mem_cons.mp (hcover t ⟨ha_bounds.1.trans ht.1, ht.2⟩ htS) with rfl | ht_l
            · exact absurd ht.1 (lt_irrefl _)
            · exact ht_l)
          (List.pairwise_cons.mp hpw).2
      linarith
  let P : Finset ℝ := S.filter (fun t ↦ x < t ∧ t < y)
  exact hind (P.sort (· ≤ ·)) x le_rfl hxy
    (fun _ ht ↦ by rw [Finset.mem_sort, Finset.mem_filter] at ht; exact ht.2)
    (fun _ ht htS ↦ by rw [Finset.mem_sort, Finset.mem_filter]; exact ⟨htS, ht⟩)
    P.sortedLT_sort.pairwise

private lemma rademacherBlockTV_strictMono_and_gap {k : ℕ} (hk : 883 ≤ k) :
    (∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 3 / Real.sqrt k →
      (Real.sqrt k / rademacherLipConst) * (y - x) ≤
        rademacherBlockTV k y - rademacherBlockTV k x) ∧
    StrictMonoOn (rademacherBlockTV k) (Set.Icc 0 (3 / Real.sqrt k)) := by
  classical
  obtain ⟨_, hsqrt_pos, _, _, h3_lt_1⟩ := three_div_sqrt_lt_one_and_pos (by omega : 82 ≤ k)
  let f : ℝ → ℝ := fun x ↦ ((k : ℝ) + (k : ℝ) * rademacherThresholdH x) / 2
  have hf_mono : StrictMonoOn f (Set.Ico 0 1) := fun x hx y hy hxy ↦ by
    have hh := rademacherThresholdH_strictMonoOn hx hy hxy; dsimp only [f]; nlinarith
  have hj_ex (j : ℕ) : {a ∈ Set.Icc (0 : ℝ) (3 / Real.sqrt k) | f a = (j : ℝ)}.Subsingleton :=
    fun _ ha₁ _ ha₂ ↦ hf_mono.injOn ⟨ha₁.1.1, ha₁.1.2.trans_lt h3_lt_1⟩
      ⟨ha₂.1.1, ha₂.1.2.trans_lt h3_lt_1⟩ (ha₁.2.trans ha₂.2.symm)
  let S : Finset ℝ := (Finset.Icc (0 : ℕ) k).image fun j : ℕ ↦
    if h : ∃ a ∈ Set.Icc (0 : ℝ) (3 / Real.sqrt k), f a = (j : ℝ) then (h.choose : ℝ) else 0
  have hgap : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 3 / Real.sqrt k →
      (Real.sqrt k / rademacherLipConst) * (y - x) ≤
        rademacherBlockTV k y - rademacherBlockTV k x := fun x y hx0 hxy hy3 ↦ by
    refine convex_mul_sub_le_of_sorted_cuts (rademacherBlockTV_continuous k) hxy S
      fun t ht htS ↦ ?_
    have ht0 : 0 < t := hx0.trans_lt ht.1
    have ht3 : t ≤ 3 / Real.sqrt k := ht.2.le.trans hy3
    have ht1 : t < 1 := ht3.trans_lt h3_lt_1
    have hfl_ge0 : 0 ≤ ⌊f t⌋ := Int.floor_nonneg.mpr
      (by have hh0 := rademacherThresholdH_nonneg ht0.le ht1; positivity)
    have hfl_lt_k : ⌊f t⌋ < (k : ℤ) := Int.floor_lt.mpr (by
      have hh1 := rademacherThresholdH_lt_one ht0.le ht1
      dsimp only [f]; exact_mod_cast (by nlinarith))
    have hne_fl : f t ≠ (⌊f t⌋ : ℝ) := fun heq ↦ htS <| by
      set j : ℕ := Int.toNat ⌊f t⌋
      have hjeq : (j : ℝ) = (⌊f t⌋ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hfl_ge0
      have hj_le_k : j ≤ k := by dsimp only [j]; omega
      have hex : ∃ a ∈ Set.Icc (0 : ℝ) (3 / Real.sqrt k), f a = (j : ℝ) :=
        ⟨t, ⟨ht0.le, ht3⟩, by linarith⟩
      refine Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨Nat.zero_le _, hj_le_k⟩, ?_⟩
      rw [dite_eq_left hex]
      exact hj_ex j hex.choose_spec ⟨⟨ht0.le, ht3⟩, by linarith⟩
    have hloc :=
      rademacherBinomThreshold_locallyConstant_of_ne_int (by omega : 1 ≤ k) ht0 ht1 hne_fl
    have hd := rademacherBlockTV_hasDerivAt_of_locallyConstant (by omega : 1 ≤ k) ht0 ht1 hloc
    exact ⟨hd.deriv ▸ hd, rademacherBlockTV_deriv_lower_on_interval hk ht0 ht3 hloc⟩
  refine ⟨hgap, fun x hx y hy hxy ↦ ?_⟩
  linarith [hgap x y hx.1 hxy.le hy.2,
    mul_pos (div_pos hsqrt_pos rademacherLipConst_pos) (sub_pos.mpr hxy)]

/-- Finite-trial binomial inverse modulus (`prop:finite-binomial-inverse`):
there exists $K_0 \ge 1$ such that for every $k \ge K_0$:
1. $B_k(B_k^{-1}(b)) = b$ for all $b \in [0, 3/8]$,
2. $B_k^{-1}(b) \le 3/\sqrt{k}$ for all $b \in [0, 3/8]$,
3. $B_k^{-1}(b_1) - B_k^{-1}(b_0) \le L (b_1 - b_0) / \sqrt{k}$ for $0 \le b_0 < b_1 \le 3/8$,
4. $B_k^{-1}(b_1) \le L b_1 / \sqrt{k}$ for $0 \le b_1 \le 3/8$. -/
theorem prop_finite_binomial_inverse :
    ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ k ≥ K₀,
      (∀ b ∈ Set.Icc (0 : ℝ) (3 / 8), rademacherBlockTV k (rademacherBlockTVInv k b) = b) ∧
      (∀ b ∈ Set.Icc (0 : ℝ) (3 / 8),
        0 ≤ rademacherBlockTVInv k b ∧ rademacherBlockTVInv k b ≤ 3 / Real.sqrt k) ∧
      (∀ b₀ b₁ : ℝ, 0 ≤ b₀ → b₀ < b₁ → b₁ ≤ 3 / 8 →
        rademacherBlockTVInv k b₁ - rademacherBlockTVInv k b₀ ≤
          rademacherLipConst * (b₁ - b₀) / Real.sqrt k) ∧
      (∀ b₁ : ℝ, 0 ≤ b₁ → b₁ ≤ 3 / 8 →
        rademacherBlockTVInv k b₁ ≤ rademacherLipConst * b₁ / Real.sqrt k) := by
  refine ⟨883, by norm_num, fun k hk ↦ ?_⟩
  obtain ⟨_, hsqrt_pos, _, _, h3_lt_1⟩ := three_div_sqrt_lt_one_and_pos (by omega : 82 ≤ k)
  have hgt := rademacherBlockTV_three_div_sqrt_gt (by omega : 10 ≤ k)
  obtain ⟨hgap, hmono⟩ := rademacherBlockTV_strictMono_and_gap hk
  have himg : ∀ b ∈ Set.Icc (0 : ℝ) (3 / 8),
      ∃ a ∈ Set.Icc (0 : ℝ) (3 / Real.sqrt k), rademacherBlockTV k a = b := fun b hb ↦
    intermediate_value_Icc (by positivity) (rademacherBlockTV_continuous k).continuousOn
      ⟨by rw [rademacherBlockTV_zero]; exact hb.1, hb.2.trans hgt.le⟩
  have hinv_props : ∀ b ∈ Set.Icc (0 : ℝ) (3 / 8),
      rademacherBlockTV k (rademacherBlockTVInv k b) = b ∧
      0 ≤ rademacherBlockTVInv k b ∧ rademacherBlockTVInv k b ≤ 3 / Real.sqrt k := by
    intro b hb
    obtain ⟨a, ha_mem, ha_eq⟩ := himg b hb
    set S : Set ℝ := {x : ℝ | 0 ≤ x ∧ x < 1 ∧ b ≤ rademacherBlockTV k x}
    have ha_mem_S : a ∈ S := ⟨ha_mem.1, ha_mem.2.trans_lt h3_lt_1, ha_eq.ge⟩
    have hinv_le_a : rademacherBlockTVInv k b ≤ a := by
      rw [rademacherBlockTVInv_def]; exact csInf_le ⟨0, fun _ hx ↦ hx.1⟩ ha_mem_S
    have hinv_ge0 : 0 ≤ rademacherBlockTVInv k b := by
      rw [rademacherBlockTVInv_def]; exact le_csInf ⟨a, ha_mem_S⟩ fun _ hx ↦ hx.1
    have hinv_le3 := hinv_le_a.trans ha_mem.2
    have hmem : rademacherBlockTVInv k b ∈ closure S := by
      rw [rademacherBlockTVInv_def]; exact csInf_mem_closure ⟨a, ha_mem_S⟩ ⟨0, fun _ hx ↦ hx.1⟩
    have hB_ge_b : b ≤ rademacherBlockTV k (rademacherBlockTVInv k b) := by
      refine (isClosed_Ici.preimage
        (rademacherBlockTV_continuous k)).closure_subset_iff.mpr ?_ hmem
      rintro x ⟨_, _, hbx⟩; exact hbx
    have hB_le_b : rademacherBlockTV k (rademacherBlockTVInv k b) ≤ b :=
      ha_eq ▸ hmono.monotoneOn ⟨hinv_ge0, hinv_le3⟩ ha_mem hinv_le_a
    exact ⟨le_antisymm hB_le_b hB_ge_b, hinv_ge0, hinv_le3⟩
  have hinv_zero : rademacherBlockTVInv k 0 = 0 := by
    have h0 := hinv_props 0 ⟨le_rfl, by norm_num⟩
    exact hmono.injOn ⟨h0.2.1, h0.2.2⟩ ⟨le_rfl, by positivity⟩
      (by rw [h0.1, rademacherBlockTV_zero])
  have hgap_inv : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 3 / Real.sqrt k →
      y - x ≤
        rademacherLipConst * (rademacherBlockTV k y - rademacherBlockTV k x) / Real.sqrt k :=
    fun x y hx0 hxy hy3 ↦ by
      rw [le_div_iff₀ hsqrt_pos]
      have hmul := mul_le_mul_of_nonneg_left (hgap x y hx0 hxy hy3) rademacherLipConst_pos.le
      rw [← mul_assoc, mul_div_cancel₀ _ rademacherLipConst_pos.ne',
        mul_comm (Real.sqrt k)] at hmul
      exact hmul
  refine ⟨fun b hb ↦ (hinv_props b hb).1, fun b hb ↦ (hinv_props b hb).2, ?_, ?_⟩
  · intro b₀ b₁ hb₀ hb01 hb₁
    have h0 := hinv_props b₀ ⟨hb₀, hb01.le.trans hb₁⟩
    have h1 := hinv_props b₁ ⟨hb₀.trans hb01.le, hb₁⟩
    have hle_a : rademacherBlockTVInv k b₀ ≤ rademacherBlockTVInv k b₁ := by
      by_contra! hgt_a; linarith [hmono ⟨h1.2.1, h1.2.2⟩ ⟨h0.2.1, h0.2.2⟩ hgt_a, h0.1, h1.1]
    have hg := hgap_inv _ _ h0.2.1 hle_a h1.2.2
    rwa [h0.1, h1.1] at hg
  · intro b₁ hb₁0 hb₁
    have h1 := hinv_props b₁ ⟨hb₁0, hb₁⟩
    have hg := hgap_inv 0 _ le_rfl h1.2.1 h1.2.2
    rwa [rademacherBlockTV_zero, h1.1, sub_zero, sub_zero] at hg

end FiniteBinomialInverse

/-! ### 2. Pinsker upper bound $B_k(u) \le u\sqrt{k}$ -/

section PinskerUpperBound

/-- Pinsker upper bound: for $k \ge 1$ and $0 \le u \le 1/2$, $B_k(u) \le u \sqrt{k}$. -/
theorem rademacherBlockTV_le_mul_sqrt {k : ℕ} {u : ℝ} (_hk : 1 ≤ k) (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1 / 2) : rademacherBlockTV k u ≤ u * Real.sqrt k := by
  have hu_lt : u < 1 := by linarith
  let μ := rademacherSignMeasure k u hu0 hu_lt
  let ν := rademacherSignMeasure k 0 (le_refl 0) (by norm_num)
  have hν_pos : ∀ x : Fin k → Bool, ν {x} ≠ 0 := fun x h0 ↦ by
    have hreal : ν.real {x} = 0 := by simp [Measure.real, h0]
    rw [rademacherSignMeasure_zero_real_singleton] at hreal
    linarith [(by positivity : (0 : ℝ) < (2 : ℝ) ^ (-(k : ℤ)))]
  have hkl_eq : InformationTheory.klDiv μ ν =
      ENNReal.ofReal ((k : ℝ) * bernoulliKL ((1 + u) / 2) ((1 + 0) / 2)) := by
    rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hν_pos, probReal_univ, probReal_univ,
      show ∀ s : ℝ, s + 1 - 1 = s from fun s ↦ by ring]
    congr 1
    let p_u : unitInterval := ⟨(1 + u) / 2, rademacherMeanUnit_mem_Icc hu0 hu_lt⟩
    let p_0 : unitInterval :=
      ⟨(1 + (0 : ℝ)) / 2, rademacherMeanUnit_mem_Icc (le_refl 0) (by norm_num)⟩
    have hlog_x (x : Fin k → Bool) :
        Real.log (μ.real {x} / ν.real {x}) =
          ∑ i : Fin k, Real.log
            ((bernoulliMeasure true false p_u).real {x i} /
              (bernoulliMeasure true false p_0).real {x i}) := by
      have hμ_prod : μ.real {x} =
          ∏ i : Fin k, (bernoulliMeasure true false p_u).real {x i} := by
        dsimp only [μ]
        rw [rademacherSignMeasure_def, Measure.real, Measure.pi_singleton, ENNReal.toReal_prod]
        rfl
      have hν_prod : ν.real {x} =
          ∏ i : Fin k, (bernoulliMeasure true false p_0).real {x i} := by
        dsimp only [ν]
        rw [rademacherSignMeasure_def, Measure.real, Measure.pi_singleton, ENNReal.toReal_prod]
        rfl
      have hνi_pos (i : Fin k) : (bernoulliMeasure true false p_0).real {x i} = 1 / 2 := by
        rw [bernoulliMeasure_true_false_singleton]; cases x i <;> dsimp only [p_0] <;> norm_num
      have hμi_ne (i : Fin k) : (bernoulliMeasure true false p_u).real {x i} ≠ 0 := by
        rw [bernoulliMeasure_true_false_singleton]
        cases x i <;> dsimp only [p_u]
        · simp only [Bool.false_eq_true, ↓reduceIte]; linarith
        · simp only [↓reduceIte]; linarith
      rw [hμ_prod, hν_prod, ← Finset.prod_div_distrib,
        Real.log_prod fun i _ ↦ div_ne_zero (hμi_ne i) (by rw [hνi_pos i]; norm_num)]
    have hsum_term (i : Fin k) :
        ∑ x : Fin k → Bool, μ.real {x} * Real.log
          ((bernoulliMeasure true false p_u).real {x i} /
            (bernoulliMeasure true false p_0).real {x i}) =
        bernoulliKL ((1 + u) / 2) ((1 + 0) / 2) := by
      let f : Bool → ℝ := fun b ↦ Real.log
        ((bernoulliMeasure true false p_u).real {b} / (bernoulliMeasure true false p_0).real {b})
      have heval : HasLaw (Function.eval i : (Fin k → Bool) → Bool)
          (bernoulliMeasure true false p_u) μ := by
        dsimp only [μ]; rw [rademacherSignMeasure_def]
        exact (measurePreserving_eval (fun _ : Fin k ↦ bernoulliMeasure true false p_u) i).hasLaw
      have hint_eq : ∑ x : Fin k → Bool, μ.real {x} * f (x i) =
          ∫ x : Fin k → Bool, f (Function.eval i x) ∂μ := by
        rw [integral_fintype Integrable.of_finite]; simp [smul_eq_mul, Function.eval]
      have hmap_int : ∫ x : Fin k → Bool, f (Function.eval i x) ∂μ =
          ∫ b : Bool, f b ∂(bernoulliMeasure true false p_u) := by
        change ∫ x : Fin k → Bool, (f ∘ Function.eval i) x ∂μ =
          ∫ b : Bool, f b ∂(bernoulliMeasure true false p_u)
        exact heval.integral_comp Measurable.of_discrete.aestronglyMeasurable
      rw [hint_eq, hmap_int, integral_fintype Integrable.of_finite, Fintype.sum_bool]
      simp only [smul_eq_mul, f, bernoulliMeasure_true_false_singleton, ↓reduceIte,
        Bool.false_eq_true]
      rw [bernoulliKL_apply, show (p_0 : ℝ) = 1 / 2 by dsimp only [p_0]; norm_num,
        show (p_u : ℝ) = (1 + u) / 2 from rfl, show 1 - (1 + u) / 2 = (1 - u) / 2 by ring,
        show (1 + (0 : ℝ)) / 2 = 1 / 2 by norm_num, show 1 - (1 / 2 : ℝ) = 1 / 2 by norm_num]
    calc ∑ x : Fin k → Bool, μ.real {x} * Real.log (μ.real {x} / ν.real {x})
        = ∑ x : Fin k → Bool, ∑ i : Fin k, μ.real {x} * Real.log
            ((bernoulliMeasure true false p_u).real {x i} /
              (bernoulliMeasure true false p_0).real {x i}) :=
          Finset.sum_congr rfl fun x _ ↦ by rw [hlog_x x, Finset.mul_sum]
      _ = ∑ i : Fin k, ∑ x : Fin k → Bool, μ.real {x} * Real.log
            ((bernoulliMeasure true false p_u).real {x i} /
              (bernoulliMeasure true false p_0).real {x i}) := Finset.sum_comm
      _ = (k : ℝ) * bernoulliKL ((1 + u) / 2) ((1 + 0) / 2) := by
          simp_rw [hsum_term, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hrade := bernoulliKL_rademacher_le (u := u) (v := 0) (by linarith) (by linarith)
    (by norm_num) (by norm_num)
  have hkl_le : InformationTheory.klDiv μ ν ≤ ENNReal.ofReal ((k : ℝ) * u ^ 2) := by
    rw [hkl_eq]
    exact ENNReal.ofReal_le_ofReal (by
      calc (k : ℝ) * bernoulliKL ((1 + u) / 2) ((1 + 0) / 2)
          ≤ (k : ℝ) * ((u - 0) ^ 2 / (1 - 0 ^ 2)) :=
            mul_le_mul_of_nonneg_left hrade (Nat.cast_nonneg _)
        _ = (k : ℝ) * u ^ 2 := by ring)
  have hetv_le : MeasureTheory.etvDist μ ν ^ 2 ≤ ENNReal.ofReal (2 * (k : ℝ) * u ^ 2) := by
    calc MeasureTheory.etvDist μ ν ^ 2 ≤ 2 * InformationTheory.klDiv μ ν :=
          TauCeti.etvDist_sq_le_two_mul_klDiv
      _ ≤ 2 * ENNReal.ofReal ((k : ℝ) * u ^ 2) := by gcongr
      _ = ENNReal.ofReal (2 * (k : ℝ) * u ^ 2) := by
          rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num), mul_assoc]
  have htv_sq : MeasureTheory.tvDist μ ν ^ 2 ≤ 2 * (k : ℝ) * u ^ 2 := by
    have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hetv_le
    rw [ENNReal.toReal_pow, ← MeasureTheory.tvDist.eq_def,
      ENNReal.toReal_ofReal (by positivity)] at htoReal
    exact htoReal
  have hB_sq : rademacherBlockTV k u ^ 2 ≤ (u * Real.sqrt k) ^ 2 := by
    rw [rademacherBlockTV_eq_half_tvDist k u hu0 hu_lt, mul_pow, mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg k)]
    nlinarith [sq_nonneg u]
  have hB_nn := rademacherBlockTV_nonneg k u
  have hrhs_nn : 0 ≤ u * Real.sqrt k := by positivity
  nlinarith [sq_nonneg (u * Real.sqrt k - rademacherBlockTV k u)]

end PinskerUpperBound

end Papers.arxiv_2610_10860
