module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaixuan Ji, Qingyue Zhao, Heyang Zhao,
   Qiwei Di, Quanquan Gu, "Near-Optimal Regret for KL-Regularized Multi-Armed Bandits",
   arXiv:2603.02155 (v1), https://arxiv.org/abs/2603.02155. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.Probability.Martingale.Azuma
public import PaperLib.Probability.Martingale.Concentration
public import Mathlib.InformationTheory.Hamming
public import Papers.arxiv_2603_02155.TrajectoryTheory

/-!
# Auxiliary Concentration and Minimax Lower-Bound Lemmas (Appendix C)

This module formalizes Appendix C of `arXiv:2603.02155v1`:
- Gaussian KL shift identity,
- Freedman's inequality for martingale difference sequences,
- Azuma–Hoeffding inequality for martingale difference sequences,
- Le Cam's two-point minimax lower bound, and
- Assouad's hypercube minimax lower bound.

## Main declarations

- `Papers.arxiv_2603_02155.klDiv_gaussianReal_shift`,
  `Papers.arxiv_2603_02155.toReal_klDiv_gaussianReal_shift`,
  `Papers.arxiv_2603_02155.toReal_klDiv_gaussianReal_pm`: Gaussian KL shift identities.
- `Papers.arxiv_2603_02155.freedman_ineq_mds`: Freedman's inequality.
- `Papers.arxiv_2603_02155.azuma_hoeffding_mds`: Azuma–Hoeffding inequality.
- `Papers.arxiv_2603_02155.leCam_two_point_sum`,
  `Papers.arxiv_2603_02155.leCam_two_point`: Le Cam's two-point method.
- `Papers.arxiv_2603_02155.assouad_lemma`: Assouad's lemma.

## Source correspondence

- Unit-variance Gaussian KL identity: `klDiv_gaussianReal_shift`,
  `toReal_klDiv_gaussianReal_shift`, `toReal_klDiv_gaussianReal_pm`.
- Freedman's inequality: `freedman_ineq_mds`.
- Azuma–Hoeffding inequality: `azuma_hoeffding_mds`.
- Le Cam's two-point method: `leCam_two_point_sum`, `leCam_two_point`.
- Assouad's lemma: `assouad_lemma`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2603_02155

/-! ### Unit-variance Gaussian KL divergence -/

/-- Extended-nonnegative Gaussian KL shift identity:
$\mathrm{KL}(\mathcal{N}(m, 1) \| \mathcal{N}(m + 2\delta, 1)) = 2\delta^2$. -/
theorem klDiv_gaussianReal_shift (m δ : ℝ) :
    klDiv (gaussianReal m 1) (gaussianReal (m + 2 * δ) 1) = ENNReal.ofReal (2 * δ ^ 2) := by
  rw [InformationTheory.klDiv_gaussianReal_same_var m (m + 2 * δ) one_ne_zero]
  congr 1; push_cast; ring

/-- Real-valued Gaussian KL shift identity:
$(\mathrm{KL}(\mathcal{N}(m, 1) \| \mathcal{N}(m + 2\delta, 1))).\mathrm{toReal} = 2\delta^2$. -/
theorem toReal_klDiv_gaussianReal_shift (m δ : ℝ) :
    (klDiv (gaussianReal m 1) (gaussianReal (m + 2 * δ) 1)).toReal = 2 * δ ^ 2 := by
  rw [InformationTheory.toReal_klDiv_gaussianReal_same_var m (m + 2 * δ) one_ne_zero]
  push_cast; ring

/-- Symmetric $\pm\delta$ Gaussian KL identity:
$(\mathrm{KL}(\mathcal{N}(x + \delta, 1) \| \mathcal{N}(x - \delta, 1))).\mathrm{toReal} =
2\delta^2$. -/
theorem toReal_klDiv_gaussianReal_pm (x δ : ℝ) :
    (klDiv (gaussianReal (x + δ) 1) (gaussianReal (x - δ) 1)).toReal = 2 * δ ^ 2 := by
  rw [InformationTheory.toReal_klDiv_gaussianReal_same_var (x + δ) (x - δ) one_ne_zero]
  push_cast; ring

/-! ### Freedman and Azuma–Hoeffding inequalities -/

section MartingaleConcentration

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma martingale_partialSum_mds {ℱ : Filtration ℕ m0} {x : ℕ → Ω → ℝ} {n : ℕ} {M : ℝ}
    (hx_meas : ∀ i < n, StronglyMeasurable[ℱ (i + 1)] (x i))
    (hx_zero : ∀ i < n, μ[x i | ℱ i] =ᵐ[μ] 0)
    (hx_bdd : ∀ i < n, ∀ᵐ ω ∂μ, |x i ω| ≤ M) :
    Martingale (fun k ω ↦ ∑ i ∈ Finset.range k, if i < n then x i ω else 0) ℱ μ ∧
      ∀ k, MemLp (fun ω ↦ ∑ i ∈ Finset.range k, if i < n then x i ω else 0) 2 μ := by
  let y : ℕ → Ω → ℝ := fun i ω ↦ if i < n then x i ω else 0
  let S : ℕ → Ω → ℝ := fun k ω ↦ ∑ i ∈ Finset.range k, y i ω
  have hy_meas : ∀ i, StronglyMeasurable[ℱ (i + 1)] (y i) := fun i ↦ by
    by_cases hi : i < n
    · simpa [y, hi] using hx_meas i hi
    · simp only [y, hi, ↓reduceIte]; exact stronglyMeasurable_const
  have hy_bdd : ∀ i, ∀ᵐ ω ∂μ, |y i ω| ≤ max M 0 := fun i ↦ by
    by_cases hi : i < n
    · filter_upwards [hx_bdd i hi] with ω hω
      simp only [y, hi, ↓reduceIte]
      exact hω.trans (le_max_left M 0)
    · exact ae_of_all _ fun ω ↦ by simp [y, hi]
  have hS_adap : StronglyAdapted ℱ S := fun k ↦ by
    change StronglyMeasurable[ℱ k] (fun ω ↦ ∑ i ∈ Finset.range k, y i ω)
    refine Finset.stronglyMeasurable_fun_sum (Finset.range k) fun i hi ↦ ?_
    exact (hy_meas i).mono (ℱ.mono (Finset.mem_range.mp hi))
  have hS_bdd : ∀ k, ∀ᵐ ω ∂μ, |S k ω| ≤ (k : ℝ) * max M 0 := fun k ↦ by
    have hall : ∀ᵐ ω ∂μ, ∀ i ∈ Finset.range k, |y i ω| ≤ max M 0 :=
      (Filter.eventually_all_finset (Finset.range k)).mpr fun i _ ↦ hy_bdd i
    filter_upwards [hall] with ω hω
    calc |∑ i ∈ Finset.range k, y i ω|
        ≤ ∑ i ∈ Finset.range k, |y i ω| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range k, max M 0 := Finset.sum_le_sum hω
      _ = (k : ℝ) * max M 0 := by simp
  have hS_L2 : ∀ k, MemLp (S k) 2 μ := fun k ↦
    MemLp.of_bound ((hS_adap k).mono (ℱ.le k)).aestronglyMeasurable ((k : ℝ) * max M 0)
      (by filter_upwards [hS_bdd k] with ω hω using by simpa [Real.norm_eq_abs] using hω)
  have hS_int : ∀ k, Integrable (S k) μ := fun k ↦ (hS_L2 k).integrable one_le_two
  have hmart : Martingale S ℱ μ := by
    refine martingale_of_condExp_sub_eq_zero_nat hS_adap hS_int fun k ↦ ?_
    have hdiff : S (k + 1) - S k = y k := by
      funext ω; simp [S, Finset.sum_range_succ]
    rw [hdiff]
    by_cases hk : k < n
    · simpa [y, hk] using hx_zero k hk
    · have hy0 : y k = 0 := by funext ω; simp [y, hk]
      rw [hy0, condExp_zero]
  exact ⟨hmart, hS_L2⟩

/-- **Freedman's Inequality** for martingale difference sequences:
if $\{x_i\}_{i < n}$ satisfies $\mathbb{E}[x_i \mid \mathcal{F}_i] = 0$, $|x_i| \le M$, and
$\sum_{i < n} \mathbb{E}[x_i^2 \mid \mathcal{F}_i] \le v$ almost surely ($M, v > 0$), then for
every $\delta > 0$,
$\mathbb{P}(\sum_{i < n} x_i \le \sqrt{2 v \log(1/\delta)} + \frac{2}{3} M \log(1/\delta)) \ge
1 - \delta$. -/
theorem freedman_ineq_mds {ℱ : Filtration ℕ m0} {x : ℕ → Ω → ℝ} {n : ℕ} {M v δ : ℝ}
    (hM : 0 < M) (hv : 0 < v) (hδ : 0 < δ)
    (hx_meas : ∀ i < n, StronglyMeasurable[ℱ (i + 1)] (x i))
    (hx_zero : ∀ i < n, μ[x i | ℱ i] =ᵐ[μ] 0)
    (hx_bdd : ∀ i < n, ∀ᵐ ω ∂μ, |x i ω| ≤ M)
    (hx_var : ∀ᵐ ω ∂μ, (∑ i ∈ Finset.range n, μ[fun ω' ↦ (x i ω') ^ 2 | ℱ i] ω) ≤ v) :
    1 - δ ≤ μ.real {ω | ∑ i ∈ Finset.range n, x i ω ≤
        Real.sqrt (2 * v * Real.log (1 / δ)) + (2 / 3) * M * Real.log (1 / δ)} := by
  by_cases hδ1 : 1 ≤ δ
  · linarith [measureReal_nonneg (μ := μ) (s := {ω | ∑ i ∈ Finset.range n, x i ω ≤
      Real.sqrt (2 * v * Real.log (1 / δ)) + (2 / 3) * M * Real.log (1 / δ)})]
  have hδ_lt1 : δ < 1 := lt_of_not_ge hδ1
  let L : ℝ := Real.log (1 / δ)
  have hL : 0 < L := Real.log_pos (one_lt_div hδ |>.mpr hδ_lt1)
  let ε : ℝ := Real.sqrt (2 * v * L) + (2 / 3) * M * L
  have hε : 0 < ε := by positivity
  obtain ⟨hmart, hS_L2⟩ := martingale_partialSum_mds hx_meas hx_zero hx_bdd
  let S : ℕ → Ω → ℝ := fun k ω ↦ ∑ i ∈ Finset.range k, if i < n then x i ω else 0
  have hS0 : S 0 =ᵐ[μ] 0 := ae_of_all _ fun _ ↦ by simp [S]
  have hS_inc : ∀ k, ∀ᵐ ω ∂μ, S (k + 1) ω - S k ω ≤ M := fun k ↦ by
    by_cases hk : k < n
    · filter_upwards [hx_bdd k hk] with ω hω
      simp only [S, Finset.sum_range_succ, hk, ↓reduceIte, add_sub_cancel_left]
      exact (le_abs_self _).trans hω
    · exact ae_of_all _ fun ω ↦ by
        simp only [S, Finset.sum_range_succ, hk, ↓reduceIte, add_zero, sub_self]
        exact hM.le
  have hfreed := hmart.supermartingale.measureReal_exists_ge_and_predictableQuadVariation_le
    hS0 hS_L2 hM.le hS_inc hε.le hv
  have hpqv : predictableQuadVariation S ℱ μ n =ᵐ[μ]
      fun ω ↦ ∑ i ∈ Finset.range n, μ[fun ω' ↦ (x i ω') ^ 2 | ℱ i] ω := by
    have hterm : ∀ i ∈ Finset.range n,
        μ[fun ω' ↦ ‖S (i + 1) ω' - S i ω'‖ ^ 2 | ℱ i] =ᵐ[μ]
          μ[fun ω' ↦ (x i ω') ^ 2 | ℱ i] := by
      intro i hi
      refine condExp_congr_ae (ae_of_all _ fun ω' ↦ ?_)
      simp [S, Finset.sum_range_succ, Finset.mem_range.mp hi, Real.norm_eq_abs, sq_abs]
    have hae_all : ∀ᵐ ω ∂μ, ∀ i ∈ Finset.range n,
        μ[fun ω' ↦ ‖S (i + 1) ω' - S i ω'‖ ^ 2 | ℱ i] ω =
          μ[fun ω' ↦ (x i ω') ^ 2 | ℱ i] ω :=
      (Filter.eventually_all_finset (Finset.range n)).mpr hterm
    filter_upwards [hae_all] with ω hω
    rw [predictableQuadVariation_def]
    exact Finset.sum_congr rfl fun i hi ↦ hω i hi
  have hSn_eq : ∀ ω, S n ω = ∑ i ∈ Finset.range n, x i ω := fun ω ↦ by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i < n := Finset.mem_range.mp hi
    simp [hi']
  have hsum_meas : Measurable (fun ω ↦ ∑ i ∈ Finset.range n, x i ω) := by
    refine Finset.measurable_sum (Finset.range n) fun i hi ↦ ?_
    exact ((hx_meas i (Finset.mem_range.mp hi)).mono (ℱ.le (i + 1))).measurable
  have hgood_meas : MeasurableSet {ω | ∑ i ∈ Finset.range n, x i ω ≤ ε} :=
    measurableSet_le hsum_meas measurable_const
  let N_null : Set Ω := {ω | ¬ (predictableQuadVariation S ℱ μ n ω =
      (∑ i ∈ Finset.range n, μ[fun ω' ↦ (x i ω') ^ 2 | ℱ i] ω) ∧
      (∑ i ∈ Finset.range n, μ[fun ω' ↦ (x i ω') ^ 2 | ℱ i] ω) ≤ v)}
  have hN_zero : μ N_null = 0 := by
    have hae : ∀ᵐ ω ∂μ, ω ∈ N_nullᶜ := by
      filter_upwards [hpqv, hx_var] with ω h1 h2
      simp [N_null, h1, h2]
    simpa [N_null] using ae_iff.mp hae
  have hN_real : μ.real N_null = 0 := by rw [Measure.real, hN_zero, ENNReal.toReal_zero]
  have hsub : ({ω | ∑ i ∈ Finset.range n, x i ω ≤ ε}ᶜ : Set Ω) ⊆
      {ω | ∃ k : ℕ, ε ≤ S k ω ∧ predictableQuadVariation S ℱ μ k ω ≤ v} ∪ N_null := by
    intro ω hω
    by_cases hN : ω ∈ N_null
    · exact Or.inr hN
    · simp only [N_null, Set.mem_ofPred_eq, not_not] at hN
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω
      exact Or.inl ⟨n, by rw [hSn_eq]; exact hω.le, hN.1.trans_le hN.2⟩
  have hexp_le : Real.exp (-ε ^ 2 / (2 * (v + M * ε / 3))) ≤ δ := by
    have hsq : 2 * L * (v + M * ε / 3) ≤ ε ^ 2 := by
      have hsqrt_sq : Real.sqrt (2 * v * L) ^ 2 = 2 * v * L := Real.sq_sqrt (by positivity)
      have hprod : 0 ≤ M * L * Real.sqrt (2 * v * L) := by positivity
      calc 2 * L * (v + M * ε / 3)
          = 2 * v * L + (2 / 3) * (M * L * Real.sqrt (2 * v * L)) +
              (4 / 9) * M ^ 2 * L ^ 2 := by dsimp [ε]; ring
        _ ≤ Real.sqrt (2 * v * L) ^ 2 + (4 / 3) * (M * L * Real.sqrt (2 * v * L)) +
              (4 / 9) * M ^ 2 * L ^ 2 := by rw [hsqrt_sq]; linarith
        _ = ε ^ 2 := by dsimp [ε]; ring
    have hdiv : -ε ^ 2 / (2 * (v + M * ε / 3)) ≤ -L := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    calc Real.exp (-ε ^ 2 / (2 * (v + M * ε / 3)))
        ≤ Real.exp (-L) := Real.exp_le_exp.mpr hdiv
      _ = δ := by dsimp [L]; rw [one_div, Real.log_inv, neg_neg, Real.exp_log hδ]
  have hcompl : μ.real ({ω | ∑ i ∈ Finset.range n, x i ω ≤ ε}ᶜ) ≤ δ := by
    calc μ.real ({ω | ∑ i ∈ Finset.range n, x i ω ≤ ε}ᶜ)
        ≤ μ.real ({ω | ∃ k : ℕ, ε ≤ S k ω ∧ predictableQuadVariation S ℱ μ k ω ≤ v} ∪ N_null) :=
          measureReal_mono hsub
      _ ≤ μ.real {ω | ∃ k : ℕ, ε ≤ S k ω ∧ predictableQuadVariation S ℱ μ k ω ≤ v} +
            μ.real N_null := measureReal_union_le _ _
      _ ≤ δ + 0 := add_le_add (hfreed.trans hexp_le) hN_real.le
      _ = δ := add_zero δ
  rw [probReal_compl_eq_one_sub hgood_meas] at hcompl
  linarith

/-- **Azuma–Hoeffding Inequality** for martingale difference sequences: if $\{x_i\}_{i < n}$
satisfies
$\mathbb{E}[x_i \mid \mathcal{F}_i] = 0$ and $|x_i| \le M$ almost surely ($M \ge 0$), then for
every $0 < \delta < 1$,
$\mathbb{P}(\sum_{i < n} x_i \le M \sqrt{2 n \log(1/\delta)}) \ge 1 - \delta$. -/
theorem azuma_hoeffding_mds {ℱ : Filtration ℕ m0} {x : ℕ → Ω → ℝ} {n : ℕ} {M δ : ℝ}
    (hM : 0 ≤ M) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hx_meas : ∀ i < n, StronglyMeasurable[ℱ (i + 1)] (x i))
    (hx_zero : ∀ i < n, μ[x i | ℱ i] =ᵐ[μ] 0)
    (hx_bdd : ∀ i < n, ∀ᵐ ω ∂μ, |x i ω| ≤ M) :
    1 - δ ≤ μ.real {ω | ∑ i ∈ Finset.range n, x i ω ≤
        M * Real.sqrt (2 * (n : ℝ) * Real.log (1 / δ))} := by
  let L : ℝ := Real.log (1 / δ)
  have hL : 0 < L := Real.log_pos (one_lt_div hδ |>.mpr hδ1)
  let ε : ℝ := M * Real.sqrt (2 * (n : ℝ) * L)
  have hε : 0 ≤ ε := by positivity
  obtain ⟨hmart, _⟩ := martingale_partialSum_mds hx_meas hx_zero hx_bdd
  let S : ℕ → Ω → ℝ := fun k ω ↦ ∑ i ∈ Finset.range k, if i < n then x i ω else 0
  have hinc : ∀ k < n, ∀ᵐ ω ∂μ, |S (k + 1) ω - S k ω| ≤ M := fun k hk ↦ by
    filter_upwards [hx_bdd k hk] with ω hω
    simpa [S, Finset.sum_range_succ, hk] using hω
  have hazuma := hmart.supermartingale.measureReal_sub_ge_le_exp_const hM n hinc hε
  have hsum_meas : Measurable (fun ω ↦ ∑ i ∈ Finset.range n, x i ω) := by
    refine Finset.measurable_sum (Finset.range n) fun i hi ↦ ?_
    exact ((hx_meas i (Finset.mem_range.mp hi)).mono (ℱ.le (i + 1))).measurable
  have hgood_meas : MeasurableSet {ω | ∑ i ∈ Finset.range n, x i ω ≤ ε} :=
    measurableSet_le hsum_meas measurable_const
  rcases eq_or_lt_of_le hM with rfl | hM_pos
  · have hzero_all : ∀ᵐ ω ∂μ, ∀ i ∈ Finset.range n, x i ω = 0 := by
      refine (Filter.eventually_all_finset (Finset.range n)).mpr fun i hi ↦ ?_
      filter_upwards [hx_bdd i (Finset.mem_range.mp hi)] with ω hω using abs_nonpos_iff.mp hω
    have hcompl0 : μ.real ({ω | ∑ i ∈ Finset.range n, x i ω ≤ ε}ᶜ) = 0 := by
      rw [Measure.real, measure_mono_null (t := {ω | ¬ ∀ i ∈ Finset.range n, x i ω = 0}) ?_
        (ae_iff.mp hzero_all), ENNReal.toReal_zero]
      intro ω hω hall
      apply hω
      simp [ε, Finset.sum_eq_zero hall]
    rw [probReal_compl_eq_one_sub hgood_meas] at hcompl0
    linarith
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have h1 : {ω : Ω | ∑ i ∈ Finset.range 0, x i ω ≤ ε} = Set.univ := by
      ext ω; simp [hε]
    rw [h1, probReal_univ]; linarith
  have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hsub : ({ω | ∑ i ∈ Finset.range n, x i ω ≤ ε}ᶜ : Set Ω) ⊆ {ω | ε ≤ S n ω - S 0 ω} := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢
    have hSn : S n ω - S 0 ω = ∑ i ∈ Finset.range n, x i ω := by
      simp only [S, Finset.range_zero, Finset.sum_empty, sub_zero]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' : i < n := Finset.mem_range.mp hi
      simp [hi']
    rw [hSn]; exact hω.le
  have hexp_eq : Real.exp (-ε ^ 2 / (2 * (n : ℝ) * M ^ 2)) = δ := by
    have hsq : ε ^ 2 = 2 * (n : ℝ) * M ^ 2 * L := by
      dsimp [ε]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      ring
    have hdiv : -ε ^ 2 / (2 * (n : ℝ) * M ^ 2) = -L := by
      rw [hsq]; field_simp [hn_real.ne', hM_pos.ne']
    rw [hdiv]; dsimp [L]; rw [one_div, Real.log_inv, neg_neg, Real.exp_log hδ]
  have hcompl : μ.real ({ω | ∑ i ∈ Finset.range n, x i ω ≤ ε}ᶜ) ≤ δ :=
    (measureReal_mono hsub).trans (hazuma.trans_eq hexp_eq)
  rw [probReal_compl_eq_one_sub hgood_meas] at hcompl
  linarith

end MartingaleConcentration

/-! ### Le Cam's two-point method and Assouad's lemma -/

section MinimaxLowerBounds

/-- Sum form of Le Cam's two-point method: if $f_1, f_2 \ge 0$ satisfy $f_1(\omega) + f_2(\omega)
\ge c$ ($c \ge 0$) and $\mathrm{KL}(P_1 \| P_2) < \infty$, then
$\mathbb{E}_{P_1}[f_1] + \mathbb{E}_{P_2}[f_2] \ge \frac{c}{2} \exp(-\mathrm{KL}(P_1 \| P_2))$. -/
theorem leCam_two_point_sum {Ω : Type*} [MeasurableSpace Ω] {P₁ P₂ : Measure Ω}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] {f₁ f₂ : Ω → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hf₁_nn : ∀ ω, 0 ≤ f₁ ω) (hf₂_nn : ∀ ω, 0 ≤ f₂ ω)
    (hf₁_int : Integrable f₁ P₁) (hf₂_int : Integrable f₂ P₂)
    (hsep : ∀ ω, c ≤ f₁ ω + f₂ ω) (hfin : klDiv P₁ P₂ ≠ ⊤) :
    (c / 2) * Real.exp (-(klDiv P₁ P₂).toReal) ≤ (∫ ω, f₁ ω ∂P₁) + ∫ ω, f₂ ω ∂P₂ := by
  let ξ : Measure Ω := P₁ + P₂
  have hac₁ : P₁ ≪ ξ := Measure.AbsolutelyContinuous.rfl.add_right P₂
  have hac₂ : P₂ ≪ ξ := by
    dsimp only [ξ]
    rw [add_comm]
    exact Measure.AbsolutelyContinuous.rfl.add_right P₁
  let p₁ : Ω → ℝ := fun ω ↦ (P₁.rnDeriv ξ ω).toReal
  let p₂ : Ω → ℝ := fun ω ↦ (P₂.rnDeriv ξ ω).toReal
  let S : Set Ω := {ω | p₁ ω ≤ p₂ ω}
  have hS : MeasurableSet S :=
    measurableSet_le (Measure.measurable_rnDeriv P₁ ξ).ennreal_toReal
      (Measure.measurable_rnDeriv P₂ ξ).ennreal_toReal
  have hint₁ : Integrable (fun ω ↦ p₁ ω * f₁ ω) ξ :=
    (integrable_toReal_rnDeriv_mul_iff hac₁).mpr hf₁_int
  have hint₂ : Integrable (fun ω ↦ p₂ ω * f₂ ω) ξ :=
    (integrable_toReal_rnDeriv_mul_iff hac₂).mpr hf₂_int
  have hp₁_int : Integrable p₁ ξ := Measure.integrable_toReal_rnDeriv
  have hp₂_int : Integrable p₂ ξ := Measure.integrable_toReal_rnDeriv
  have hpt : ∀ ω, c * (S.indicator p₁ ω + Sᶜ.indicator p₂ ω) ≤ p₁ ω * f₁ ω + p₂ ω * f₂ ω := by
    intro ω
    have hp₁_nn : 0 ≤ p₁ ω := ENNReal.toReal_nonneg
    have hp₂_nn : 0 ≤ p₂ ω := ENNReal.toReal_nonneg
    by_cases hω : ω ∈ S
    · have hωc : ω ∉ Sᶜ := by simp [hω]
      rw [Set.indicator_of_mem hω, Set.indicator_of_notMem hωc, add_zero]
      have hle : p₁ ω ≤ p₂ ω := hω
      calc c * p₁ ω ≤ (f₁ ω + f₂ ω) * p₁ ω := mul_le_mul_of_nonneg_right (hsep ω) hp₁_nn
        _ = p₁ ω * f₁ ω + p₁ ω * f₂ ω := by ring
        _ ≤ p₁ ω * f₁ ω + p₂ ω * f₂ ω :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right hle (hf₂_nn ω))
    · have hωc : ω ∈ Sᶜ := hω
      rw [Set.indicator_of_notMem hω, Set.indicator_of_mem hωc, zero_add]
      have hle : p₂ ω ≤ p₁ ω := le_of_not_ge hω
      calc c * p₂ ω ≤ (f₁ ω + f₂ ω) * p₂ ω := mul_le_mul_of_nonneg_right (hsep ω) hp₂_nn
        _ = p₂ ω * f₁ ω + p₂ ω * f₂ ω := by ring
        _ ≤ p₁ ω * f₁ ω + p₂ ω * f₂ ω :=
            add_le_add (mul_le_mul_of_nonneg_right hle (hf₁_nn ω)) le_rfl
  have hint_ind : Integrable (fun ω ↦ c * (S.indicator p₁ ω + Sᶜ.indicator p₂ ω)) ξ :=
    ((hp₁_int.indicator hS).add (hp₂_int.indicator hS.compl)).const_mul c
  have hint_rhs : Integrable (fun ω ↦ p₁ ω * f₁ ω + p₂ ω * f₂ ω) ξ := hint₁.add hint₂
  have hmono := integral_mono hint_ind hint_rhs hpt
  rw [integral_const_mul, integral_add (hp₁_int.indicator hS) (hp₂_int.indicator hS.compl),
    integral_indicator hS, integral_indicator hS.compl,
    Measure.setIntegral_toReal_rnDeriv hac₁ S, Measure.setIntegral_toReal_rnDeriv hac₂ Sᶜ,
    integral_add hint₁ hint₂, integral_toReal_rnDeriv_mul hac₁,
    integral_toReal_rnDeriv_mul hac₂] at hmono
  have hbh := InformationTheory.half_mul_exp_neg_toReal_klDiv_le_measureReal_compl_add
    (μ := P₁) (ν := P₂) (s := Sᶜ) hfin hS.compl
  rw [compl_compl] at hbh
  have hmul := mul_le_mul_of_nonneg_left hbh hc
  linarith

/-- **Le Cam's Two-Point Method**: if instances $r_1, r_2 \in R$ satisfy
$L(p, r_1) + L(p, r_2) \ge c$ ($c \ge 0$) for all $p \in D$ and
$\mathrm{KL}(P_{r_1} \| P_{r_2}) < \infty$, then for every estimator $\hat{\pi} : \Omega \to D$,
$\max(\mathbb{E}_{P_{r_1}}[L(\hat{\pi}, r_1)], \mathbb{E}_{P_{r_2}}[L(\hat{\pi}, r_2)]) \ge
\frac{c}{4} \exp(-\mathrm{KL}(P_{r_1} \| P_{r_2}))$. -/
theorem leCam_two_point {Ω D R : Type*} [MeasurableSpace Ω] (P : R → Measure Ω)
    [∀ r, IsProbabilityMeasure (P r)] (L : D → R → ℝ) (hatπ : Ω → D) {r₁ r₂ : R} {c : ℝ}
    (hc : 0 ≤ c) (hnn₁ : ∀ ω, 0 ≤ L (hatπ ω) r₁) (hnn₂ : ∀ ω, 0 ≤ L (hatπ ω) r₂)
    (hint₁ : Integrable (fun ω ↦ L (hatπ ω) r₁) (P r₁))
    (hint₂ : Integrable (fun ω ↦ L (hatπ ω) r₂) (P r₂))
    (hsep : ∀ p : D, c ≤ L p r₁ + L p r₂) (hfin : klDiv (P r₁) (P r₂) ≠ ⊤) :
    (c / 4) * Real.exp (-(klDiv (P r₁) (P r₂)).toReal) ≤
      max (∫ ω, L (hatπ ω) r₁ ∂(P r₁)) (∫ ω, L (hatπ ω) r₂ ∂(P r₂)) := by
  have hsum := leCam_two_point_sum hc hnn₁ hnn₂ hint₁ hint₂ (fun ω ↦ hsep (hatπ ω)) hfin
  have hm₁ := le_max_left (∫ ω, L (hatπ ω) r₁ ∂(P r₁)) (∫ ω, L (hatπ ω) r₂ ∂(P r₂))
  have hm₂ := le_max_right (∫ ω, L (hatπ ω) r₁ ∂(P r₁)) (∫ ω, L (hatπ ω) r₂ ∂(P r₂))
  linarith

private noncomputable def argminFin {Ω : Type*} {N : ℕ} (f : Fin N → Ω → ℝ) :
    (k : ℕ) → k < N → Ω → Fin N
  | 0, hk, _ => ⟨0, hk⟩
  | k + 1, hk, ω =>
      let prev := argminFin f k (Nat.lt_of_succ_lt hk) ω
      if f ⟨k + 1, hk⟩ ω < f prev ω then ⟨k + 1, hk⟩ else prev

private lemma measurable_argminFin {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {f : Fin N → Ω → ℝ}
    (hf : ∀ i : Fin N, Measurable (f i)) :
    ∀ (k : ℕ) (hk : k < N), Measurable (argminFin f k hk)
  | 0, _ => measurable_const
  | k + 1, hk => by
      let prev := argminFin f k (Nat.lt_of_succ_lt hk)
      have hm_prev : Measurable prev := measurable_argminFin hf k (Nat.lt_of_succ_lt hk)
      have hset : {ω | f ⟨k + 1, hk⟩ ω < f (prev ω) ω} =
          ⋃ j : Fin N, (prev ⁻¹' {j}) ∩ {ω | f ⟨k + 1, hk⟩ ω < f j ω} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
          Set.mem_singleton_iff]
        exact ⟨fun h ↦ ⟨prev ω, rfl, h⟩, fun ⟨j, hj, h⟩ ↦ hj ▸ h⟩
      have hmeas_lt : MeasurableSet {ω | f ⟨k + 1, hk⟩ ω < f (prev ω) ω} := by
        rw [hset]
        exact MeasurableSet.iUnion fun j ↦
          (hm_prev (measurableSet_singleton j)).inter (measurableSet_lt (hf _) (hf _))
      exact Measurable.ite hmeas_lt measurable_const hm_prev

private lemma argminFin_le {Ω : Type*} {N : ℕ} (f : Fin N → Ω → ℝ) (ω : Ω) :
    ∀ (k : ℕ) (hk : k < N) (i : Fin N), i.1 ≤ k → f (argminFin f k hk ω) ω ≤ f i ω
  | 0, hk, i, hi => by
      have hi0 : i = ⟨0, hk⟩ := Fin.ext (Nat.eq_zero_of_le_zero hi)
      rw [hi0]; exact le_rfl
  | k + 1, hk, i, hi => by
      simp only [argminFin]
      rcases Nat.of_le_succ hi with hik | hi_eq
      · have hprev := argminFin_le f ω k (Nat.lt_of_succ_lt hk) i hik
        split_ifs with hlt
        · exact hlt.le.trans hprev
        · exact hprev
      · have hi' : i = ⟨k + 1, hk⟩ := Fin.ext hi_eq
        rw [hi']
        split_ifs with hlt
        · exact le_rfl
        · exact le_of_not_gt hlt

/-- **Assouad's Lemma**: for a hypercube-indexed family of instances
$r_\nu$ ($\nu \in \mathcal{V} = \mathrm{Bool}^S$) satisfying pairwise Hamming separation
$L(p, r_\mu) + L(p, r_\lambda) \ge c \cdot d_H(\mu, \lambda)$ ($c \ge 0$), for every estimator
$\hat{\pi} : \Omega \to D$,
$\frac{1}{|\mathcal{V}|} \sum_{\nu \in \mathcal{V}} \mathbb{E}_{P_\nu}[L(\hat{\pi}, r_\nu)] \ge
\frac{c}{8 |\mathcal{V}|} \sum_{j \in S} \sum_{\mu \sim_j \lambda}
\exp(-\mathrm{KL}(P_\mu \| P_\lambda))$. -/
theorem assouad_lemma {S Ω D R : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace Ω]
    (P : (S → Bool) → Measure Ω) [∀ ν, IsProbabilityMeasure (P ν)]
    (r : (S → Bool) → R) (L : D → R → ℝ) (hatπ : Ω → D) {c : ℝ} (hc : 0 ≤ c)
    (hmeas : ∀ ν : S → Bool, Measurable (fun ω ↦ L (hatπ ω) (r ν)))
    (hint : ∀ ν : S → Bool, Integrable (fun ω ↦ L (hatπ ω) (r ν)) (P ν))
    (hsep : ∀ (μ lam : S → Bool) (p : D),
      c * (hammingDist μ lam : ℝ) ≤ L p (r μ) + L p (r lam))
    (hfin : ∀ (μ lam : S → Bool), hammingDist μ lam = 1 → klDiv (P μ) (P lam) ≠ ⊤) :
    (c / (8 * (Fintype.card (S → Bool) : ℝ))) *
        ∑ j : S, ∑ μ : S → Bool,
          Real.exp (-(klDiv (P μ) (P (Function.update μ j (!μ j)))).toReal) ≤
      (1 / (Fintype.card (S → Bool) : ℝ)) *
        ∑ ν : S → Bool, ∫ ω, L (hatπ ω) (r ν) ∂(P ν) := by
  classical
  let V := S → Bool
  have hN : 0 < Fintype.card V := Fintype.card_pos
  have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr hN
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let g : V → Ω → ℝ := fun ν ω ↦ L (hatπ ω) (r ν)
  let idxHat : Ω → Fin (Fintype.card V) :=
    argminFin (fun i ↦ g (e i)) (Fintype.card V - 1) (Nat.sub_lt hN zero_lt_one)
  have hidx_meas : Measurable idxHat :=
    measurable_argminFin (fun i ↦ hmeas (e i)) _ _
  let νHat : Ω → V := fun ω ↦ e (idxHat ω)
  have hνHat_coord_meas : ∀ j : S, Measurable (fun ω ↦ νHat ω j) := fun j ↦
    (show Measurable (fun i : Fin (Fintype.card V) ↦ e i j) from
      fun _ _ ↦ (Set.toFinite _).measurableSet).comp hidx_meas
  have hpt : ∀ (ν : V) (ω : Ω),
      (c / 2) * ∑ j : S, (if νHat ω j ≠ ν j then (1 : ℝ) else 0) ≤ g ν ω := by
    intro ν ω
    obtain ⟨i, hi⟩ := e.surjective ν
    have hmin : g (νHat ω) ω ≤ g ν ω := by
      rw [← hi]
      exact argminFin_le (fun k ↦ g (e k)) ω (Fintype.card V - 1)
        (Nat.sub_lt hN zero_lt_one) i (Nat.le_sub_one_of_lt i.2)
    have hs := hsep ν (νHat ω) (hatπ ω)
    have hham : (hammingDist ν (νHat ω) : ℝ) =
        ∑ j : S, if νHat ω j ≠ ν j then (1 : ℝ) else 0 := by
      rw [hammingDist, Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h : ν j = νHat ω j <;> simp [h, eq_comm]
    rw [hham] at hs
    dsimp [g] at hmin ⊢
    linarith
  have hint_ind : ∀ (ν : V) (j : S),
      Integrable (fun ω ↦ if νHat ω j ≠ ν j then (1 : ℝ) else 0) (P ν) := by
    intro ν j
    have hm : Measurable (fun ω ↦ if νHat ω j ≠ ν j then (1 : ℝ) else 0) :=
      Measurable.ite ((hνHat_coord_meas j) (measurableSet_singleton (ν j))).compl
        measurable_const measurable_const
    exact Integrable.of_bound hm.aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by split_ifs <;> simp)
  have hstep1 : (c / 2) * ∑ j : S, ∑ ν : V, (P ν).real {ω | νHat ω j ≠ ν j} ≤
      ∑ ν : V, ∫ ω, g ν ω ∂(P ν) := by
    have hsum_ν : ∀ ν : V,
        (c / 2) * ∑ j : S, (P ν).real {ω | νHat ω j ≠ ν j} ≤ ∫ ω, g ν ω ∂(P ν) := by
      intro ν
      have hle := integral_mono
        ((integrable_finsetSum Finset.univ fun j _ ↦ hint_ind ν j).const_mul (c / 2))
        (hint ν) (hpt ν)
      rw [integral_const_mul, integral_finsetSum Finset.univ (fun j _ ↦ hint_ind ν j)] at hle
      refine le_trans ?_ hle
      refine mul_le_mul_of_nonneg_left (le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_))
        (by positivity)
      have hset : MeasurableSet {ω | νHat ω j ≠ ν j} :=
        ((hνHat_coord_meas j) (measurableSet_singleton (ν j))).compl
      have hind : (fun ω ↦ if νHat ω j ≠ ν j then (1 : ℝ) else 0) =
          {ω | νHat ω j ≠ ν j}.indicator (fun _ ↦ (1 : ℝ)) := by
        funext ω; by_cases h : νHat ω j ≠ ν j <;> simp [h]
      rw [hind, integral_indicator hset, setIntegral_one_eq_measureReal]
    calc (c / 2) * ∑ j : S, ∑ ν : V, (P ν).real {ω | νHat ω j ≠ ν j}
        = ∑ ν : V, (c / 2) * ∑ j : S, (P ν).real {ω | νHat ω j ≠ ν j} := by
          rw [Finset.sum_comm, Finset.mul_sum]
      _ ≤ ∑ ν : V, ∫ ω, g ν ω ∂(P ν) := Finset.sum_le_sum fun ν _ ↦ hsum_ν ν
  have hstep2 : ∀ j : S,
      (1 / 4 : ℝ) * ∑ μ : V,
          Real.exp (-(klDiv (P μ) (P (Function.update μ j (!μ j)))).toReal) ≤
        ∑ ν : V, (P ν).real {ω | νHat ω j ≠ ν j} := by
    intro j
    let flip : V ≃ V :=
      { toFun := fun μ ↦ Function.update μ j (!μ j)
        invFun := fun μ ↦ Function.update μ j (!μ j)
        left_inv := fun μ ↦ by ext i; by_cases hi : i = j <;> simp [hi]
        right_inv := fun μ ↦ by ext i; by_cases hi : i = j <;> simp [hi] }
    have hpair : 2 * ∑ ν : V, (P ν).real {ω | νHat ω j ≠ ν j} =
        ∑ μ : V, ((P μ).real {ω | νHat ω j ≠ μ j} +
          (P (flip μ)).real {ω | νHat ω j ≠ flip μ j}) := by
      rw [Finset.sum_add_distrib, Equiv.sum_comp flip (fun ν ↦ (P ν).real {ω | νHat ω j ≠ ν j})]
      ring
    have hbh_each : ∀ μ : V,
        2⁻¹ * Real.exp (-(klDiv (P μ) (P (flip μ))).toReal) ≤
          (P μ).real {ω | νHat ω j ≠ μ j} + (P (flip μ)).real {ω | νHat ω j ≠ flip μ j} := by
      intro μ
      have hham1 : hammingDist μ (flip μ) = 1 := by
        rw [hammingDist]
        have hflt : Finset.filter (fun i ↦ μ i ≠ flip μ i) Finset.univ = {j} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, flip,
            Equiv.coe_fn_mk]
          by_cases hi : i = j <;> simp [hi]
        rw [hflt, Finset.card_singleton]
      let E : Set Ω := {ω | νHat ω j ≠ flip μ j}
      have hE : MeasurableSet E :=
        ((hνHat_coord_meas j) (measurableSet_singleton (flip μ j))).compl
      have hEc : Eᶜ = {ω | νHat ω j ≠ μ j} := by
        ext ω
        simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, flip, Equiv.coe_fn_mk,
          Function.update_self]
        cases h1 : νHat ω j <;> cases h2 : μ j <;> simp
      have h := InformationTheory.half_mul_exp_neg_toReal_klDiv_le_measureReal_compl_add
        (μ := P μ) (ν := P (flip μ)) (s := E) (hfin μ (flip μ) hham1) hE
      rwa [hEc] at h
    have hsum_bh := Finset.sum_le_sum fun μ (_ : μ ∈ Finset.univ) ↦ hbh_each μ
    rw [← Finset.mul_sum, ← hpair] at hsum_bh
    dsimp [flip] at hsum_bh
    linarith
  have hsum_j := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hstep2 j
  rw [← Finset.mul_sum] at hsum_j
  have hcomb : (c / 8) * ∑ j : S, ∑ μ : V,
        Real.exp (-(klDiv (P μ) (P (Function.update μ j (!μ j)))).toReal) ≤
      ∑ ν : V, ∫ ω, g ν ω ∂(P ν) := by
    have hm := mul_le_mul_of_nonneg_left hsum_j (div_nonneg hc zero_le_two)
    linarith
  have hdiv := mul_le_mul_of_nonneg_left hcomb (div_nonneg zero_le_one hcard_pos.le)
  calc (c / (8 * (Fintype.card V : ℝ))) *
          ∑ j : S, ∑ μ : V, Real.exp (-(klDiv (P μ) (P (Function.update μ j (!μ j)))).toReal)
      = (1 / (Fintype.card V : ℝ)) * ((c / 8) *
          ∑ j : S, ∑ μ : V,
            Real.exp (-(klDiv (P μ) (P (Function.update μ j (!μ j)))).toReal)) := by ring
    _ ≤ (1 / (Fintype.card V : ℝ)) * ∑ ν : V, ∫ ω, g ν ω ∂(P ν) := hdiv

/-- Unconditional **Le Cam's Two-Point Method**: with the extended-real
convention $\exp(-\infty) = 0$ when $\mathrm{KL}(P_{r_1} \| P_{r_2}) = \top$, no finite-KL
hypothesis is needed. -/
theorem leCam_two_point_of_nonneg {Ω D R : Type*} [MeasurableSpace Ω] (P : R → Measure Ω)
    [∀ r, IsProbabilityMeasure (P r)] (L : D → R → ℝ) (hatπ : Ω → D) {r₁ r₂ : R} {c : ℝ}
    (hc : 0 ≤ c) (hnn₁ : ∀ ω, 0 ≤ L (hatπ ω) r₁) (hnn₂ : ∀ ω, 0 ≤ L (hatπ ω) r₂)
    (hint₁ : Integrable (fun ω ↦ L (hatπ ω) r₁) (P r₁))
    (hint₂ : Integrable (fun ω ↦ L (hatπ ω) r₂) (P r₂))
    (hsep : ∀ p : D, c ≤ L p r₁ + L p r₂) :
    (c / 4) * (if klDiv (P r₁) (P r₂) = ⊤ then 0
        else Real.exp (-(klDiv (P r₁) (P r₂)).toReal)) ≤
      max (∫ ω, L (hatπ ω) r₁ ∂(P r₁)) (∫ ω, L (hatπ ω) r₂ ∂(P r₂)) := by
  by_cases hfin : klDiv (P r₁) (P r₂) = ⊤
  · simp only [hfin, ↓reduceIte, mul_zero]
    exact (integral_nonneg hnn₁).trans (le_max_left _ _)
  · simp only [hfin, ↓reduceIte]
    exact leCam_two_point P L hatπ hc hnn₁ hnn₂ hint₁ hint₂ hsep hfin

/-- Unconditional **Assouad's Lemma**: with $\exp(-\infty) = 0$ on infinite
neighbor KL divergences, no finite-KL hypothesis is needed. -/
theorem assouad_lemma_of_nonneg {S Ω D R : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace Ω]
    (P : (S → Bool) → Measure Ω) [∀ ν, IsProbabilityMeasure (P ν)]
    (r : (S → Bool) → R) (L : D → R → ℝ) (hatπ : Ω → D) {c : ℝ} (hc : 0 ≤ c)
    (hmeas : ∀ ν : S → Bool, Measurable (fun ω ↦ L (hatπ ω) (r ν)))
    (hint : ∀ ν : S → Bool, Integrable (fun ω ↦ L (hatπ ω) (r ν)) (P ν))
    (hsep : ∀ (μ lam : S → Bool) (p : D),
      c * (hammingDist μ lam : ℝ) ≤ L p (r μ) + L p (r lam)) :
    (c / (8 * (Fintype.card (S → Bool) : ℝ))) *
        ∑ j : S, ∑ μ : S → Bool,
          (if klDiv (P μ) (P (Function.update μ j (!μ j))) = ⊤ then 0
            else Real.exp (-(klDiv (P μ) (P (Function.update μ j (!μ j)))).toReal)) ≤
      (1 / (Fintype.card (S → Bool) : ℝ)) *
        ∑ ν : S → Bool, ∫ ω, L (hatπ ω) (r ν) ∂(P ν) := by
  classical
  let V := S → Bool
  have hN : 0 < Fintype.card V := Fintype.card_pos
  have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr hN
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let g : V → Ω → ℝ := fun ν ω ↦ L (hatπ ω) (r ν)
  let idxHat : Ω → Fin (Fintype.card V) :=
    argminFin (fun i ↦ g (e i)) (Fintype.card V - 1) (Nat.sub_lt hN zero_lt_one)
  have hidx_meas : Measurable idxHat := measurable_argminFin (fun i ↦ hmeas (e i)) _ _
  let νHat : Ω → V := fun ω ↦ e (idxHat ω)
  have hνHat_coord_meas : ∀ j : S, Measurable (fun ω ↦ νHat ω j) := fun j ↦
    (show Measurable (fun i : Fin (Fintype.card V) ↦ e i j) from
      fun _ _ ↦ (Set.toFinite _).measurableSet).comp hidx_meas
  have hpt : ∀ (ν : V) (ω : Ω),
      (c / 2) * ∑ j : S, (if νHat ω j ≠ ν j then (1 : ℝ) else 0) ≤ g ν ω := by
    intro ν ω
    obtain ⟨i, hi⟩ := e.surjective ν
    have hmin : g (νHat ω) ω ≤ g ν ω := by
      rw [← hi]
      exact argminFin_le (fun k ↦ g (e k)) ω (Fintype.card V - 1)
        (Nat.sub_lt hN zero_lt_one) i (Nat.le_sub_one_of_lt i.2)
    have hs := hsep ν (νHat ω) (hatπ ω)
    have hham : (hammingDist ν (νHat ω) : ℝ) =
        ∑ j : S, if νHat ω j ≠ ν j then (1 : ℝ) else 0 := by
      rw [hammingDist, Finset.card_filter]; push_cast
      exact Finset.sum_congr rfl fun j _ ↦ by by_cases h : ν j = νHat ω j <;> simp [h, eq_comm]
    rw [hham] at hs; dsimp [g] at hmin ⊢; linarith
  have hint_ind : ∀ (ν : V) (j : S),
      Integrable (fun ω ↦ if νHat ω j ≠ ν j then (1 : ℝ) else 0) (P ν) := fun ν j ↦ by
    have hm : Measurable (fun ω ↦ if νHat ω j ≠ ν j then (1 : ℝ) else 0) :=
      Measurable.ite ((hνHat_coord_meas j) (measurableSet_singleton (ν j))).compl
        measurable_const measurable_const
    exact Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun _ ↦ by split_ifs <;> simp)
  have hstep1 : (c / 2) * ∑ j : S, ∑ ν : V, (P ν).real {ω | νHat ω j ≠ ν j} ≤
      ∑ ν : V, ∫ ω, g ν ω ∂(P ν) := by
    have hsum_ν : ∀ ν : V,
        (c / 2) * ∑ j : S, (P ν).real {ω | νHat ω j ≠ ν j} ≤ ∫ ω, g ν ω ∂(P ν) := fun ν ↦ by
      have hle := integral_mono
        ((integrable_finsetSum Finset.univ fun j _ ↦ hint_ind ν j).const_mul (c / 2))
        (hint ν) (hpt ν)
      rw [integral_const_mul, integral_finsetSum Finset.univ (fun j _ ↦ hint_ind ν j)] at hle
      refine (mul_le_mul_of_nonneg_left (le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_))
        (by positivity)).trans hle
      have hset : MeasurableSet {ω | νHat ω j ≠ ν j} :=
        ((hνHat_coord_meas j) (measurableSet_singleton (ν j))).compl
      have hind : (fun ω ↦ if νHat ω j ≠ ν j then (1 : ℝ) else 0) =
          {ω | νHat ω j ≠ ν j}.indicator (fun _ ↦ (1 : ℝ)) := by
        funext ω; by_cases h : νHat ω j ≠ ν j <;> simp [h]
      rw [hind, integral_indicator hset, setIntegral_one_eq_measureReal]
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_le_sum fun ν _ ↦ hsum_ν ν
  have hstep2 : ∀ j : S,
      (1 / 4 : ℝ) * ∑ μ : V,
          (if klDiv (P μ) (P (Function.update μ j (!μ j))) = ⊤ then 0
            else Real.exp (-(klDiv (P μ) (P (Function.update μ j (!μ j)))).toReal)) ≤
        ∑ ν : V, (P ν).real {ω | νHat ω j ≠ ν j} := fun j ↦ by
    let flip : V ≃ V :=
      { toFun := fun μ ↦ Function.update μ j (!μ j)
        invFun := fun μ ↦ Function.update μ j (!μ j)
        left_inv := fun μ ↦ by ext i; by_cases hi : i = j <;> simp [hi]
        right_inv := fun μ ↦ by ext i; by_cases hi : i = j <;> simp [hi] }
    have hpair : 2 * ∑ ν : V, (P ν).real {ω | νHat ω j ≠ ν j} =
        ∑ μ : V, ((P μ).real {ω | νHat ω j ≠ μ j} +
          (P (flip μ)).real {ω | νHat ω j ≠ flip μ j}) := by
      rw [Finset.sum_add_distrib, Equiv.sum_comp flip (fun ν ↦ (P ν).real {ω | νHat ω j ≠ ν j})]
      ring
    have hbh_each : ∀ μ : V,
        2⁻¹ * (if klDiv (P μ) (P (flip μ)) = ⊤ then 0
          else Real.exp (-(klDiv (P μ) (P (flip μ))).toReal)) ≤
          (P μ).real {ω | νHat ω j ≠ μ j} + (P (flip μ)).real {ω | νHat ω j ≠ flip μ j} := by
      intro μ
      by_cases htop : klDiv (P μ) (P (flip μ)) = ⊤
      · simp only [htop, ↓reduceIte, mul_zero]
        exact add_nonneg measureReal_nonneg measureReal_nonneg
      · simp only [htop, ↓reduceIte]
        let E : Set Ω := {ω | νHat ω j ≠ flip μ j}
        have hE : MeasurableSet E :=
          ((hνHat_coord_meas j) (measurableSet_singleton (flip μ j))).compl
        have hEc : Eᶜ = {ω | νHat ω j ≠ μ j} := by
          ext ω
          simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, flip, Equiv.coe_fn_mk,
            Function.update_self]
          cases h1 : νHat ω j <;> cases h2 : μ j <;> simp
        have h := InformationTheory.half_mul_exp_neg_toReal_klDiv_le_measureReal_compl_add
          (μ := P μ) (ν := P (flip μ)) (s := E) htop hE
        rwa [hEc] at h
    have hsum_bh := Finset.sum_le_sum fun μ (_ : μ ∈ Finset.univ) ↦ hbh_each μ
    rw [← Finset.mul_sum, ← hpair] at hsum_bh; dsimp [flip] at hsum_bh; linarith
  have hsum_j := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hstep2 j
  rw [← Finset.mul_sum] at hsum_j
  have hm := mul_le_mul_of_nonneg_left hsum_j (div_nonneg hc zero_le_two)
  have hcomb : (c / 8) * ∑ j : S, ∑ μ : V,
      (if klDiv (P μ) (P (Function.update μ j (!μ j))) = ⊤ then 0
        else Real.exp (-(klDiv (P μ) (P (Function.update μ j (!μ j)))).toReal)) ≤
      ∑ ν : V, ∫ ω, g ν ω ∂(P ν) := by linarith
  calc (c / (8 * (Fintype.card V : ℝ))) *
          ∑ j : S, ∑ μ : V,
            (if klDiv (P μ) (P (Function.update μ j (!μ j))) = ⊤ then 0
              else Real.exp (-(klDiv (P μ) (P (Function.update μ j (!μ j)))).toReal))
      = (1 / (Fintype.card V : ℝ)) * ((c / 8) * ∑ j : S, ∑ μ : V,
          (if klDiv (P μ) (P (Function.update μ j (!μ j))) = ⊤ then 0
            else Real.exp (-(klDiv (P μ) (P (Function.update μ j (!μ j)))).toReal))) := by ring
    _ ≤ (1 / (Fintype.card V : ℝ)) * ∑ ν : V, ∫ ω, g ν ω ∂(P ν) :=
        mul_le_mul_of_nonneg_left hcomb (div_nonneg zero_le_one hcard_pos.le)

end MinimaxLowerBounds

end Papers.arxiv_2603_02155
