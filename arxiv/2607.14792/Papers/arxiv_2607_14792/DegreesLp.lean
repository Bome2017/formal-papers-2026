module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vanessa Dan, "On the degree distribution of
   large tentacular Bienaymé-Galton-Watson trees", arXiv:2607.14792,
   https://arxiv.org/abs/2607.14792v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_14792.ConditionedExpectations
public import Papers.arxiv_2607_14792.WalkBridge
public import Papers.arxiv_2607_14792.SaddleExpansion
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import Mathlib.Combinatorics.Enumerative.Stirling

/-!
# Law of Large Numbers and $L^p$ Convergence for Supercritical Outdegrees

Formalizes Section 4.3 and Theorem 1.2(3) of `arXiv:2607.14792v1` for the outdegree count
$\phi_{d+1}(T_n^{k_n})$ in the supercritical regime $k_n^d / n^{d-1} \to \infty$ ($d \ge 2$).

## Main declarations

- `Papers.arxiv_2607_14792.tendsto_condBGWMeasure_descFactorial_treePhi`: exact $r$-th
  falling-factorial moment limit (`\eqref{eqesp_r}`).
- `tendsto_condBGWMeasure_treePhi_in_prob`: Lemma 4.1, convergence in probability.
- `Papers.arxiv_2607_14792.tendsto_condBGWMeasure_integral_treePhi_pow`,
  `Papers.arxiv_2607_14792.exists_condBGWMeasure_integral_treePhi_pow_le`,
  `bddAbove_condBGWMeasure_integral_treePhi_pow`: Lemma 4.2, $p$-th moment convergence and
  uniform $L^p$ boundedness.
- `Papers.arxiv_2607_14792.tendsto_condBGWMeasure_treePhi_Lp_integral`,
  `Papers.arxiv_2607_14792.tendsto_condBGWMeasure_treePhi_eLpNorm`: Theorem 1.2(3)
  (`\label{Th_degrees}` item 3), $L^p$ convergence for every real $p \ge 1$.

## Source correspondence

- `main.tex` (`arXiv:2607.14792v1`): Section 1 (Theorem 1.2(3)) and Section 4.3 (Lemma 4.1
  `\label{cvg_en_proba}`, Lemma 4.2
  `\label{borneLp}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_14792

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal Nat

/-! ### 1. Conditioned-space integrability and falling-factorial moment limits -/

private lemma isFiniteMeasure_condBGWMeasure (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (n k : ℕ) : IsFiniteMeasure (condBGWMeasure μ n k) where
  measure_univ_lt_top := by
    rw [condBGWMeasure_def, ProbabilityTheory.cond_apply (measurableSet_bgwSizeLeavesEvent n k),
      Set.inter_univ]
    by_cases h0 : (bgwMeasure μ) (bgwSizeLeavesEvent n k) = 0
    · rw [h0, mul_zero]; exact ENNReal.zero_lt_top
    · rw [ENNReal.inv_mul_cancel h0 (measure_ne_top _ _)]; exact ENNReal.one_lt_top

private lemma ae_mem_bgwSizeLeavesEvent_condBGWMeasure (μ : Measure ℕ)
    (n k : ℕ) : ∀ᵐ ω ∂(condBGWMeasure μ n k), ω ∈ bgwSizeLeavesEvent n k := by
  rw [ae_iff, condBGWMeasure_def,
    ProbabilityTheory.cond_apply (measurableSet_bgwSizeLeavesEvent n k)]
  have hinter : bgwSizeLeavesEvent n k ∩ {a | a ∉ bgwSizeLeavesEvent n k} = ∅ := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, and_not_self]
  rw [hinter, measure_empty, mul_zero]

private lemma treePhi_le_of_mem_bgwSizeLeavesEvent {n k d : ℕ} {ω : BGWSpace}
    (hω : ω ∈ bgwSizeLeavesEvent n k) : treePhi (d + 1) ω ≤ n := by
  obtain ⟨V, hVmem, htree⟩ := mem_bgwSizeLeavesEvent_iff.mp hω
  obtain ⟨hV, hnV, _⟩ := mem_treesOfSizeLeaves_iff.mp hVmem
  rw [treePhi_eq_of_aliveSet (d + 1) hV htree, ← hnV]
  exact Finset.card_filter_le _ _

private lemma integrable_comp_treePhi_condBGWMeasure (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (n k d : ℕ) (f : ℕ → ℝ) :
    Integrable (fun ω ↦ f (treePhi (d + 1) ω)) (condBGWMeasure μ n k) := by
  have : IsFiniteMeasure (condBGWMeasure μ n k) := isFiniteMeasure_condBGWMeasure μ n k
  let B : ℝ := (Finset.range (n + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩
    (fun m ↦ ‖f m‖)
  refine (integrable_const B).mono'
    (((measurable_from_top (f := f)).comp (measurable_treePhi (d + 1))).aestronglyMeasurable) ?_
  filter_upwards [ae_mem_bgwSizeLeavesEvent_condBGWMeasure μ n k] with ω hω
  exact Finset.le_sup' (fun m ↦ ‖f m‖)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le (treePhi_le_of_mem_bgwSizeLeavesEvent hω)))

private lemma tendsto_pi_shift_asymp_norm {μ : Measure ℕ} {k : ℕ → ℕ}
    (hreg : SublinearLeafRegime μ k) (h2 : HasPosBinaryOffspring μ) (d r : ℕ) {b : ℕ → ℝ}
    (hb : ∀ᶠ n in atTop, 0 < b n ∧ b n < 1 ∧
      natTiltLogDeriv (nonnegStepLaw μ) (b n) = (k n : ℝ) / ((n : ℝ) - (k n : ℝ))) :
    Tendsto (fun n : ℕ ↦
        (Measure.pi fun _ : Fin (n - k n - r) ↦ nonnegStepLaw μ).real
            {z | ∑ j, (z j : ℤ) = (k n : ℤ) - (r : ℤ) * (d : ℤ) - 1} /
          ((1 / Real.sqrt (2 * Real.pi * (k n : ℝ))) *
            (nonnegGenFun μ (b n) ^ (n - k n - r) / b n ^ (k n - r * d - 1))))
      atTop (𝓝 1) := by
  have := hreg.isProb
  have h0 := hreg.measure_real_zero_lt_one
  have h2' : 0 < μ.real {2} := by simpa using h2
  have := isProbabilityMeasure_nonnegStepLaw μ h0
  let s : ℤ := (r : ℤ) * (d : ℤ) + 1
  have hlim := tendsto_pi_prob_shift_asymp (nonnegStepLaw μ)
    (nonnegStepLaw_pos_of_pos h0 hreg.one_pos) (nonnegStepLaw_pos_of_pos h0 h2')
    hreg.sublinear hreg.tendsto_atTop r s hb
  refine hlim.congr' ?_
  filter_upwards [hreg.tendsto_atTop.eventually (eventually_ge_atTop (r * d + 1))] with n hkn
  have htoNat : ((k n : ℤ) - s).toNat = k n - r * d - 1 := by
    dsimp only [s]; zify [show r * d + 1 ≤ k n by omega]; omega
  have hset : {y : Fin (n - k n - r) → ℕ | ∑ j, (y j : ℤ) = (k n : ℤ) - s} =
      {z : Fin (n - k n - r) → ℕ | ∑ j, (z j : ℤ) = (k n : ℤ) - (r : ℤ) * (d : ℤ) - 1} := by
    ext z; dsimp only [s, Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
  rw [hset, htoNat, nonnegGenFun_eq_natGenFun]

private lemma pi_prob_shift_ratio_tendsto (μ : Measure ℕ) {k : ℕ → ℕ}
    (hreg : SublinearLeafRegime μ k) (h2 : HasPosBinaryOffspring μ) (d r : ℕ) {b : ℕ → ℝ}
    (hb : ∀ᶠ n in atTop, 0 < b n ∧ b n < 1 ∧
      natTiltLogDeriv (nonnegStepLaw μ) (b n) = (k n : ℝ) / ((n : ℝ) - (k n : ℝ))) :
    Tendsto (fun n : ℕ ↦
        ((Measure.pi fun _ : Fin (n - k n - r) ↦ nonnegStepLaw μ).real
            {z | ∑ j, (z j : ℤ) = (k n : ℤ) - (r : ℤ) * (d : ℤ) - 1} /
          (Measure.pi fun _ : Fin (n - k n) ↦ nonnegStepLaw μ).real
            {y | ∑ j, (y j : ℤ) = (k n : ℤ) - 1}) /
        (b n ^ (r * d) / nonnegGenFun μ (b n) ^ r))
      atTop (𝓝 1) := by
  have := hreg.isProb
  have hdiv := (tendsto_pi_shift_asymp_norm hreg h2 d r hb).div
    (tendsto_pi_shift_asymp_norm hreg h2 d 0 hb) one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [hb, hreg.tendsto_atTop.eventually (eventually_ge_atTop (r * d + 1)),
    hreg.tendsto_sub_k_atTop.eventually (eventually_ge_atTop r)] with n hbn hkn hsub
  let G := nonnegGenFun μ (b n)
  let Pr := (Measure.pi fun _ : Fin (n - k n - r) ↦ nonnegStepLaw μ).real
    {z | ∑ j, (z j : ℤ) = (k n : ℤ) - (r : ℤ) * (d : ℤ) - 1}
  let P0 := (Measure.pi fun _ : Fin (n - k n) ↦ nonnegStepLaw μ).real
    {y | ∑ j, (y j : ℤ) = (k n : ℤ) - 1}
  have hG_pos : 0 < G :=
    nonnegGenFun_pos μ hreg.measure_real_zero_lt_one hreg.one_pos hbn.1.le hbn.2.1.le
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi * (k n : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos Real.pi_pos) (Nat.cast_pos.mpr (by omega)))
  have hG_pow : G ^ (n - k n) = G ^ (n - k n - r) * G ^ r := by
    rw [← pow_add, show n - k n - r + r = n - k n by omega]
  have hb_pow : b n ^ (k n - 1) = b n ^ (k n - r * d - 1) * b n ^ (r * d) := by
    rw [← pow_add, show k n - r * d - 1 + r * d = k n - 1 by omega]
  simp only [Pi.div_apply, Nat.sub_zero, Nat.cast_zero, zero_mul, sub_zero]
  change Pr / ((1 / Real.sqrt (2 * Real.pi * (k n : ℝ))) *
      (G ^ (n - k n - r) / b n ^ (k n - r * d - 1))) /
    (P0 / ((1 / Real.sqrt (2 * Real.pi * (k n : ℝ))) * (G ^ (n - k n) / b n ^ (k n - 1)))) =
    Pr / P0 / (b n ^ (r * d) / G ^ r)
  rw [hG_pow, hb_pow]; field_simp [hsqrt_pos.ne', hG_pos.ne', hbn.1.ne']

/-- **Equation `\eqref{eqesp_r}` asymptotic**: for every $r \in \mathbb{N}$, the normalized $r$-th
falling-factorial moment $(n^{d-1}/k_n^d)^r \mathbb{E}[\phi_{d+1}(T_n^{k_n})^{\underline{r}}]$
converges to $(\mu(1)^{d-1}\mu(d+1)/\mu(2)^d)^r$. -/
theorem tendsto_condBGWMeasure_descFactorial_treePhi {μ : Measure ℕ} {k : ℕ → ℕ}
    (hreg : SublinearLeafRegime μ k) (h2 : HasPosBinaryOffspring μ)
    {d : ℕ} (hd : 2 ≤ d) (r : ℕ) :
    Tendsto (fun n : ℕ ↦
        ((n : ℝ) ^ (d - 1) / (k n : ℝ) ^ d) ^ r *
          ∫ ω, ((treePhi (d + 1) ω).descFactorial r : ℝ) ∂(condBGWMeasure μ n (k n)))
      atTop (𝓝 ((μ.real {1} ^ (d - 1) * μ.real {d + 1} / μ.real {2} ^ d) ^ r)) := by
  have := hreg.isProb
  obtain ⟨b, _, hb_full, _⟩ := exists_nonneg_and_trunc_saddlepoint hreg h2 hd
  have hb_nat : ∀ᶠ n in atTop, 0 < b n ∧ b n < 1 ∧
      natTiltLogDeriv (nonnegStepLaw μ) (b n) = (k n : ℝ) / ((n : ℝ) - (k n : ℝ)) :=
    hb_full.mono fun _ h ↦ ⟨h.1, h.2.1, h.2.2.1⟩
  have hb_ico : ∀ᶠ n in atTop, b n ∈ Set.Ico 0 1 := hb_full.mono fun _ h ↦ h.2.2.2.1
  have heq : ∀ᶠ n in atTop, nonnegTiltRatio μ (b n) = (k n : ℝ) / ((n - k n : ℕ) : ℝ) :=
    hb_full.mono fun _ h ↦ h.2.2.2.2
  have hprod := (tendsto_saddlepoint_moment_factor hreg h2 (by omega : 1 ≤ d) r hb_ico heq).mul
    (pi_prob_shift_ratio_tendsto μ hreg h2 d r hb_nat)
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_bgwSizeLeavesEvent_pos hreg h2,
    hreg.eventually_one_le_k, hreg.eventually_two_mul_k_le_n, hb_ico, heq] with
    n hn1 hpos hk1 hk2 hbn heqn
  have h0 := hreg.measure_real_zero_lt_one
  have h2' : 0 < μ.real {2} := by simpa using h2
  have hb_pos : 0 < b n := by
    have hq_pos : 0 < (k n : ℝ) / ((n - k n : ℕ) : ℝ) :=
      div_pos (Nat.cast_pos.mpr hk1) (Nat.cast_pos.mpr (by omega))
    rw [eq_mul_nonnegInvTilt_of_nonnegTiltRatio_eq μ h0 hreg.one_pos h2' hbn.1 hbn.2 heqn]
    exact mul_pos hq_pos (nonnegInvTilt_pos μ h0 hreg.one_pos h2' hbn.1 hbn.2)
  have hG_ne : nonnegGenFun μ (b n) ^ r ≠ 0 :=
    pow_ne_zero r (nonnegGenFun_pos μ h0 hreg.one_pos hbn.1 hbn.2.le).ne'
  rw [condBGWMeasure_integral_descFactorial_treePhi μ hn1 hpos d r]
  have hdesc : ((n - k n).descFactorial r : ℝ) =
      ∏ j ∈ Finset.range r, ((n - k n - j : ℕ) : ℝ) := by
    rw [Nat.descFactorial_eq_prod_range]; push_cast; rfl
  have hpow_scale : ((n : ℝ) ^ (d - 1) / (k n : ℝ) ^ d) ^ r =
      (n : ℝ) ^ (r * (d - 1)) / (k n : ℝ) ^ (r * d) := by
    rw [div_pow, ← pow_mul, ← pow_mul, mul_comm (d - 1) r, mul_comm d r]
  rw [hdesc, nonnegStepLaw_real_singleton, hpow_scale]
  field_simp [hG_ne, pow_ne_zero (r * d) hb_pos.ne']

/-! ### 2. Lemma 4.1: convergence in probability -/

/-- **Lemma 4.1**: in the supercritical regime
$k_n^d / n^{d-1} \to \infty$, $(n^{d-1}/k_n^d)\phi_{d+1}(T_n^{k_n})$ converges in probability to
$\mu(1)^{d-1}\mu(d+1)/\mu(2)^d$. -/
theorem tendsto_condBGWMeasure_treePhi_in_prob {μ : Measure ℕ} {k : ℕ → ℕ}
    (hreg : SublinearLeafRegime μ k) (h2 : HasPosBinaryOffspring μ)
    {d : ℕ} (hd : 2 ≤ d)
    (hk_sup : Tendsto (fun n : ℕ ↦ (k n : ℝ) ^ d / (n : ℝ) ^ (d - 1)) atTop atTop)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (condBGWMeasure μ n (k n)).real
        {ω | ε ≤ |((n : ℝ) ^ (d - 1) / (k n : ℝ) ^ d) * (treePhi (d + 1) ω : ℝ) -
          (μ.real {1} ^ (d - 1) * μ.real {d + 1} / μ.real {2} ^ d)|})
      atTop (𝓝 0) := by
  have := hreg.isProb
  let L : ℝ := μ.real {1} ^ (d - 1) * μ.real {d + 1} / μ.real {2} ^ d
  let scale : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (d - 1) / (k n : ℝ) ^ d
  by_cases hμd : μ.real {d + 1} = 0
  · have hL0 : L = 0 := by simp [L, hμd]
    have hev0 : ∀ᶠ n in atTop,
        (condBGWMeasure μ n (k n)).real {ω | ε ≤ |scale n * (treePhi (d + 1) ω : ℝ) - L|} = 0 := by
      filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_bgwSizeLeavesEvent_pos hreg h2] with
        n hn1 hpos
      have hint0 : ∫ ω, scale n * (treePhi (d + 1) ω : ℝ) ∂(condBGWMeasure μ n (k n)) = 0 := by
        rw [integral_const_mul, condBGWMeasure_integral_treePhi μ hn1 hpos d,
          nonnegStepLaw_real_singleton, hμd]; simp
      have hmk := mul_meas_ge_le_integral_of_nonneg (μ := condBGWMeasure μ n (k n))
        (f := fun ω ↦ scale n * (treePhi (d + 1) ω : ℝ))
        (Eventually.of_forall fun _ ↦ by positivity)
        ((integrable_comp_treePhi_condBGWMeasure μ n (k n) d Nat.cast).const_mul (scale n)) ε
      rw [hint0] at hmk
      rw [show {ω | ε ≤ |scale n * (treePhi (d + 1) ω : ℝ) - L|} =
          {ω | ε ≤ scale n * (treePhi (d + 1) ω : ℝ)} from
        Set.ext fun ω ↦ by simp [hL0, abs_of_nonneg (by positivity : 0 ≤ scale n)]]
      exact le_antisymm (nonpos_of_mul_nonpos_right hmk hε) measureReal_nonneg
    exact tendsto_const_nhds.congr' (hev0.mono fun _ h ↦ h.symm)
  · have hμd_pos : 0 < μ.real {d + 1} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hμd)
    have h2' : 0 < μ.real {2} := by simpa using h2
    have hL_pos : 0 < L := div_pos (mul_pos (pow_pos hreg.one_pos _) hμd_pos) (pow_pos h2' _)
    have := isProbabilityMeasure_nonnegStepLaw μ hreg.measure_real_zero_lt_one
    let E : ℕ → ℝ := fun n ↦ ∫ ω, (treePhi (d + 1) ω : ℝ) ∂(condBGWMeasure μ n (k n))
    have hE_scale : Tendsto (fun n ↦ scale n * E n) atTop (𝓝 L) := by
      simpa [scale, E, L] using tendsto_condBGWMeasure_descFactorial_treePhi hreg h2 hd 1
    have hE_atTop : Tendsto E atTop atTop := by
      refine (hE_scale.pos_mul_atTop hL_pos hk_sup).congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℕ), hreg.eventually_one_le_k] with n hn1 hk1
      dsimp only [scale]; field_simp [(Nat.cast_pos.mpr hn1).ne', (Nat.cast_pos.mpr hk1).ne']
    have hE_pos : ∀ᶠ n in atTop, 0 < E n := hE_atTop.eventually_gt_atTop 0
    obtain ⟨b, _, hb_full, _⟩ := exists_nonneg_and_trunc_saddlepoint hreg h2 hd
    have hb_nat : ∀ᶠ n in atTop, 0 < b n ∧ b n < 1 ∧
        natTiltLogDeriv (nonnegStepLaw μ) (b n) = (k n : ℝ) / ((n : ℝ) - (k n : ℝ)) :=
      hb_full.mono fun _ h ↦ ⟨h.1, h.2.1, h.2.2.1⟩
    have hb_ico : ∀ᶠ n in atTop, b n ∈ Set.Ico 0 1 := hb_full.mono fun _ h ↦ h.2.2.2.1
    have heq : ∀ᶠ n in atTop, nonnegTiltRatio μ (b n) = (k n : ℝ) / ((n - k n : ℕ) : ℝ) :=
      hb_full.mono fun _ h ↦ h.2.2.2.2
    have hpi_rat : Tendsto (fun n : ℕ ↦ (((n - k n - 1 : ℕ) : ℝ) / ((n - k n : ℕ) : ℝ)) *
        ((Measure.pi fun _ : Fin (n - k n - 2) ↦ nonnegStepLaw μ).real
            {z | ∑ j, (z j : ℤ) = (k n : ℤ) - 2 * (d : ℤ) - 1} *
          (Measure.pi fun _ : Fin (n - k n) ↦ nonnegStepLaw μ).real
            {y | ∑ j, (y j : ℤ) = (k n : ℤ) - 1} /
         ((Measure.pi fun _ : Fin (n - k n - 1) ↦ nonnegStepLaw μ).real
            {z | ∑ j, (z j : ℤ) = (k n : ℤ) - (d : ℤ) - 1}) ^ 2))
        atTop (𝓝 1) := by
      have hcomb := (tendsto_saddlepoint_second_moment_ratio hreg h2 d hb_ico heq).mul
        (((tendsto_pi_shift_asymp_norm hreg h2 d 2 hb_nat).mul
            (tendsto_pi_shift_asymp_norm hreg h2 d 0 hb_nat)).div
          ((tendsto_pi_shift_asymp_norm hreg h2 d 1 hb_nat).pow 2) (by norm_num))
      simp only [one_mul, one_pow, div_one] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [hb_nat, hreg.tendsto_atTop.eventually (eventually_ge_atTop (2 * d + 1)),
        hreg.tendsto_sub_k_atTop.eventually (eventually_ge_atTop 2)] with n hbn hk_ge hsub
      have hG_pos := nonnegGenFun_pos μ hreg.measure_real_zero_lt_one hreg.one_pos hbn.1.le
        hbn.2.1.le
      have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi * (k n : ℝ)) :=
        Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos Real.pi_pos) (Nat.cast_pos.mpr (by omega)))
      simp only [Pi.div_apply, Nat.sub_zero, Nat.cast_zero, zero_mul, sub_zero, Nat.cast_one,
        one_mul, Nat.cast_ofNat]
      field_simp [hsqrt_pos.ne', hG_pos.ne', hbn.1.ne',
        Nat.cast_ne_zero.mpr (by omega : n - k n ≠ 0)]
    have hE2_ratio : Tendsto (fun n : ℕ ↦
        (∫ ω, (treePhi (d + 1) ω : ℝ) ^ 2 ∂(condBGWMeasure μ n (k n))) / E n ^ 2)
        atTop (𝓝 1) := by
      have hsum := (tendsto_inv_atTop_zero.comp hE_atTop).add hpi_rat; rw [zero_add] at hsum
      refine hsum.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_bgwSizeLeavesEvent_pos hreg h2,
        hE_pos, hreg.tendsto_sub_k_atTop.eventually (eventually_ge_atTop 2)] with
        n hn1 hpos hEn hsub
      have hdesc2 : ((n - k n).descFactorial 2 : ℝ) =
          ((n - k n : ℕ) : ℝ) * ((n - k n - 1 : ℕ) : ℝ) := by
        rw [Nat.descFactorial_eq_prod_range, Finset.prod_range_succ, Finset.prod_range_one]
        simp [Nat.cast_mul]
      have hEn_eq := condBGWMeasure_integral_treePhi μ hn1 hpos d; change E n = _ at hEn_eq
      have hp_ne : (nonnegStepLaw μ).real {d} ≠ 0 := by
        rw [nonnegStepLaw_real_singleton]; exact (div_pos hμd_pos hreg.one_sub_zero_pos).ne'
      have hP1_ne : (Measure.pi fun _ : Fin (n - k n - 1) ↦ nonnegStepLaw μ).real
          {z | ∑ j, (z j : ℤ) = (k n : ℤ) - (d : ℤ) - 1} ≠ 0 := fun h0 ↦
        hEn.ne' (by rw [hEn_eq, h0, zero_div, mul_zero])
      have hP0_ne : (Measure.pi fun _ : Fin (n - k n) ↦ nonnegStepLaw μ).real
          {y | ∑ j, (y j : ℤ) = (k n : ℤ) - 1} ≠ 0 := fun h0 ↦
        hEn.ne' (by rw [hEn_eq, h0, div_zero, mul_zero])
      rw [condBGWMeasure_integral_treePhi_sq μ hn1 hpos d,
        show ∫ ω, (treePhi (d + 1) ω : ℝ) ∂(condBGWMeasure μ n (k n)) = E n from rfl,
        add_div, show E n / E n ^ 2 = (E n)⁻¹ by field_simp [hEn.ne']]
      congr 1; rw [hdesc2, hEn_eq]
      field_simp [Nat.cast_ne_zero.mpr (by omega : n - k n ≠ 0), hp_ne, hP1_ne, hP0_ne]
    let δ : ℝ := ε / (2 * (L + 1))
    have hδ : 0 < δ := div_pos hε (by positivity)
    have hvar : Tendsto (fun n : ℕ ↦
        ∫ ω, ((treePhi (d + 1) ω : ℝ) / E n - 1) ^ 2 ∂(condBGWMeasure μ n (k n)))
        atTop (𝓝 0) := by
      refine ((hE2_ratio.sub_const (1 : ℝ)).congr' ?_).trans (by rw [sub_self])
      filter_upwards [eventually_condBGWMeasure_isProbabilityMeasure hreg h2, hE_pos] with
        n hprob hEn
      have : IsProbabilityMeasure (condBGWMeasure μ n (k n)) := hprob
      let ν := condBGWMeasure μ n (k n)
      have hint1 := integrable_comp_treePhi_condBGWMeasure μ n (k n) d Nat.cast
      have hint2 := integrable_comp_treePhi_condBGWMeasure μ n (k n) d (fun m ↦ (m : ℝ) ^ 2)
      have hexp : (fun ω ↦ ((treePhi (d + 1) ω : ℝ) / E n - 1) ^ 2) =
          (fun ω ↦ (E n ^ 2)⁻¹ * (treePhi (d + 1) ω : ℝ) ^ 2 -
            2 * (E n)⁻¹ * (treePhi (d + 1) ω : ℝ) + 1) := by ext ω; ring
      have hadd := integral_add (f := fun ω ↦ (E n ^ 2)⁻¹ * (treePhi (d + 1) ω : ℝ) ^ 2 -
        2 * (E n)⁻¹ * (treePhi (d + 1) ω : ℝ)) (g := fun _ ↦ (1 : ℝ))
        ((hint2.const_mul _).sub (hint1.const_mul _)) (integrable_const 1)
      have hsub := integral_sub (hint2.const_mul ((E n ^ 2)⁻¹)) (hint1.const_mul (2 * (E n)⁻¹))
      rw [hexp, hadd, hsub, integral_const_mul, integral_const_mul, integral_const, smul_eq_mul]
      simp only [Measure.real, measure_univ, ENNReal.toReal_one, mul_one]
      change (∫ ω, (treePhi (d + 1) ω : ℝ) ^ 2 ∂ν) / E n ^ 2 - 1 =
        (E n ^ 2)⁻¹ * (∫ ω, (treePhi (d + 1) ω : ℝ) ^ 2 ∂ν) - 2 * (E n)⁻¹ * E n + 1
      field_simp [hEn.ne']; ring
    have hcheb : Tendsto (fun n : ℕ ↦
        (condBGWMeasure μ n (k n)).real {ω | δ ≤ |(treePhi (d + 1) ω : ℝ) / E n - 1|})
        atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using hvar.div_const (δ ^ 2)) (Eventually.of_forall fun _ ↦ measureReal_nonneg)
        (Eventually.of_forall fun n ↦ ?_)
      have : IsFiniteMeasure (condBGWMeasure μ n (k n)) := isFiniteMeasure_condBGWMeasure μ n (k n)
      have hmk := mul_meas_ge_le_integral_of_nonneg (μ := condBGWMeasure μ n (k n))
        (f := fun ω ↦ ((treePhi (d + 1) ω : ℝ) / E n - 1) ^ 2)
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (integrable_comp_treePhi_condBGWMeasure μ n (k n) d (fun m ↦ ((m : ℝ) / E n - 1) ^ 2))
        (δ ^ 2)
      have hset_eq : {ω | δ ^ 2 ≤ ((treePhi (d + 1) ω : ℝ) / E n - 1) ^ 2} =
          {ω | δ ≤ |(treePhi (d + 1) ω : ℝ) / E n - 1|} := by
        ext ω; simp only [Set.mem_ofPred_eq, ← sq_abs ((treePhi (d + 1) ω : ℝ) / E n - 1)]
        exact ⟨fun h ↦ le_of_sq_le_sq h (abs_nonneg _), fun h ↦ pow_le_pow_left₀ hδ.le h 2⟩
      rw [hset_eq] at hmk; exact (le_div_iff₀' (sq_pos_of_pos hδ)).mpr hmk
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcheb
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [hE_scale.eventually (Metric.ball_mem_nhds L (half_pos hε)),
      hE_scale.eventually (Iio_mem_nhds (lt_add_one L)), hE_pos] with n hball hlt hEn
    have : IsFiniteMeasure (condBGWMeasure μ n (k n)) := isFiniteMeasure_condBGWMeasure μ n (k n)
    have hsub_le : |scale n * E n - L| < ε / 2 := by simpa [Real.dist_eq] using hball
    have hnonneg : 0 ≤ scale n * E n := mul_nonneg (by dsimp [scale]; positivity) hEn.le
    refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top (condBGWMeasure μ n (k n)) _)
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hsplit : scale n * (treePhi (d + 1) ω : ℝ) - L =
        (scale n * E n) * ((treePhi (d + 1) ω : ℝ) / E n - 1) + (scale n * E n - L) := by
      field_simp [hEn.ne']; ring
    have htri := abs_add_le ((scale n * E n) * ((treePhi (d + 1) ω : ℝ) / E n - 1))
      (scale n * E n - L)
    rw [← hsplit, abs_mul, abs_of_nonneg hnonneg] at htri
    have hmul_le : (scale n * E n) * |(treePhi (d + 1) ω : ℝ) / E n - 1| ≤
        (L + 1) * |(treePhi (d + 1) ω : ℝ) / E n - 1| :=
      mul_le_mul_of_nonneg_right hlt.le (abs_nonneg _)
    dsimp only [δ]; rw [div_le_iff₀' (by positivity : 0 < 2 * (L + 1))]; linarith

/-! ### 3. Lemma 4.2: $p$-th moment limit and uniform bound -/

private lemma tendsto_finset_sum_seq {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_fun {ι : Type*} (s : Finset ι) {ν : Measure BGWSpace}
    {f : ι → BGWSpace → ℝ} (hf : ∀ i ∈ s, Integrable (f i) ν) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) ν ∧
      ∫ ω, ∑ i ∈ s, f i ω ∂ν = ∑ i ∈ s, ∫ ω, f i ω ∂ν := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨integrable_zero _ _ _, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨hs_int, hs_eq⟩ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hi_int := hf i (Finset.mem_insert_self i s)
    have hsum : (fun ω ↦ ∑ j ∈ insert i s, f j ω) = f i + fun ω ↦ ∑ j ∈ s, f j ω := by
      ext ω; simp [Finset.sum_insert hi]
    refine ⟨by rw [hsum]; exact hi_int.add hs_int, ?_⟩
    simp only [Finset.sum_insert hi]; rw [integral_add hi_int hs_int, hs_eq]

/-- **Lemma 4.2, exact $p$-th moment limit**: for every integer $p \ge 1$ in
the supercritical regime $k_n^d / n^{d-1} \to \infty$, the $p$-th moment of
$(n^{d-1}/k_n^d)\phi_{d+1}(T_n^{k_n})$ converges to $(\mu(1)^{d-1}\mu(d+1)/\mu(2)^d)^p$. -/
theorem tendsto_condBGWMeasure_integral_treePhi_pow {μ : Measure ℕ} {k : ℕ → ℕ}
    (hreg : SublinearLeafRegime μ k) (h2 : HasPosBinaryOffspring μ)
    {d : ℕ} (hd : 2 ≤ d)
    (hk_sup : Tendsto (fun n : ℕ ↦ (k n : ℝ) ^ d / (n : ℝ) ^ (d - 1)) atTop atTop)
    {p : ℕ} (hp : 1 ≤ p) :
    Tendsto (fun n : ℕ ↦ ∫ ω,
        (((n : ℝ) ^ (d - 1) / (k n : ℝ) ^ d) * (treePhi (d + 1) ω : ℝ)) ^ p
        ∂(condBGWMeasure μ n (k n)))
      atTop (𝓝 ((μ.real {1} ^ (d - 1) * μ.real {d + 1} / μ.real {2} ^ d) ^ p)) := by
  have := hreg.isProb
  let L : ℝ := μ.real {1} ^ (d - 1) * μ.real {d + 1} / μ.real {2} ^ d
  let scale : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (d - 1) / (k n : ℝ) ^ d
  have hscale_zero : Tendsto scale atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp hk_sup).congr'
      (Eventually.of_forall fun n ↦ by simp [scale, inv_div])
  have hterm : ∀ r : ℕ, r ≤ p →
      Tendsto (fun n ↦ (Nat.stirlingSecond p r : ℝ) * scale n ^ (p - r) *
          (scale n ^ r *
            ∫ ω, ((treePhi (d + 1) ω).descFactorial r : ℝ) ∂(condBGWMeasure μ n (k n))))
        atTop (𝓝 (if r = p then L ^ p else 0)) := by
    intro r hrp
    have hdesc := tendsto_condBGWMeasure_descFactorial_treePhi hreg h2 hd r
    by_cases hr0 : r = 0
    · subst hr0
      have hst0 : Nat.stirlingSecond p 0 = 0 := by
        rw [← Nat.sub_add_cancel hp, Nat.stirlingSecond_succ_zero]
      simp [hst0, show (0 : ℕ) ≠ p by omega]
    · by_cases hr : r = p
      · subst hr; simpa [Nat.stirlingSecond_self] using hdesc
      · have hlt : r < p := lt_of_le_of_ne hrp hr
        have hpow0 : Tendsto (fun n ↦ scale n ^ (p - r)) atTop (𝓝 0) := by
          simpa [zero_pow (by omega : p - r ≠ 0)] using hscale_zero.pow (p - r)
        simpa [hr] using ((tendsto_const_nhds (x := (Nat.stirlingSecond p r : ℝ))).mul hpow0).mul
          hdesc
  have hsum_tendsto : Tendsto (fun n ↦
      ∑ r ∈ Finset.range (p + 1), (Nat.stirlingSecond p r : ℝ) * scale n ^ (p - r) *
        (scale n ^ r *
          ∫ ω, ((treePhi (d + 1) ω).descFactorial r : ℝ) ∂(condBGWMeasure μ n (k n))))
      atTop (𝓝 (L ^ p)) := by
    have hfin := tendsto_finset_sum_seq (Finset.range p) fun r hr ↦
      hterm r (Finset.mem_range.mp hr).le
    rw [Finset.sum_eq_zero fun r hr ↦ ite_eq_right (Finset.mem_range.mp hr).ne] at hfin
    have htot := hfin.add (hterm p le_rfl)
    rw [ite_eq_left rfl, zero_add] at htot
    exact htot.congr' (Eventually.of_forall fun n ↦ by dsimp only; rw [Finset.sum_range_succ])
  refine hsum_tendsto.congr' (Eventually.of_forall fun n ↦ ?_); dsimp only
  have hint_fn : ∀ r ∈ Finset.range (p + 1),
      Integrable (fun ω ↦ (Nat.stirlingSecond p r : ℝ) * scale n ^ p *
        ((treePhi (d + 1) ω).descFactorial r : ℝ)) (condBGWMeasure μ n (k n)) := fun r _ ↦
    (integrable_comp_treePhi_condBGWMeasure μ n (k n) d
      (fun m ↦ (m.descFactorial r : ℝ))).const_mul _
  have hpow_eq : (fun ω ↦ (scale n * (treePhi (d + 1) ω : ℝ)) ^ p) =
      (fun ω ↦ ∑ r ∈ Finset.range (p + 1), (Nat.stirlingSecond p r : ℝ) * scale n ^ p *
        ((treePhi (d + 1) ω).descFactorial r : ℝ)) := by
    ext ω
    have hnat : ((treePhi (d + 1) ω : ℝ)) ^ p = ∑ r ∈ Finset.range (p + 1),
        (Nat.stirlingSecond p r : ℝ) * ((treePhi (d + 1) ω).descFactorial r : ℝ) := by
      exact_mod_cast Nat.pow_eq_sum_stirlingSecond_mul_descFactorial (treePhi (d + 1) ω) p
    rw [mul_pow, hnat, Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hpow_eq, (integral_finset_sum_fun (Finset.range (p + 1)) hint_fn).2]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrp : r ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [integral_const_mul, mul_assoc (Nat.stirlingSecond p r : ℝ),
    mul_assoc (Nat.stirlingSecond p r : ℝ), ← mul_assoc (scale n ^ (p - r)),
    ← pow_add, show (p - r) + r = p by omega]

/-- **Lemma 4.2, uniform constant bound**: for every integer $p \ge 1$ in the
supercritical regime $k_n^d / n^{d-1} \to \infty$, the $p$-th moments of
$|(n^{d-1}/k_n^d)\phi_{d+1}(T_n^{k_n})|$ are uniformly bounded over all $n \in \mathbb{N}$. -/
theorem exists_condBGWMeasure_integral_treePhi_pow_le {μ : Measure ℕ} {k : ℕ → ℕ}
    (hreg : SublinearLeafRegime μ k) (h2 : HasPosBinaryOffspring μ)
    {d : ℕ} (hd : 2 ≤ d)
    (hk_sup : Tendsto (fun n : ℕ ↦ (k n : ℝ) ^ d / (n : ℝ) ^ (d - 1)) atTop atTop)
    {p : ℕ} (hp : 1 ≤ p) :
    ∃ C > 0, ∀ n : ℕ,
      ∫ ω, |((n : ℝ) ^ (d - 1) / (k n : ℝ) ^ d) * (treePhi (d + 1) ω : ℝ)| ^ p
        ∂(condBGWMeasure μ n (k n)) ≤ C := by
  let L : ℝ := μ.real {1} ^ (d - 1) * μ.real {d + 1} / μ.real {2} ^ d
  let f : ℕ → ℝ := fun n ↦
    ∫ ω, |((n : ℝ) ^ (d - 1) / (k n : ℝ) ^ d) * (treePhi (d + 1) ω : ℝ)| ^ p
      ∂(condBGWMeasure μ n (k n))
  have hlim : Tendsto f atTop (𝓝 (L ^ p)) :=
    (tendsto_condBGWMeasure_integral_treePhi_pow hreg h2 hd hk_sup hp).congr'
      (Eventually.of_forall fun n ↦ integral_congr_ae (Eventually.of_forall fun ω ↦ by
        dsimp only; rw [abs_of_nonneg (by positivity)]))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds (lt_add_one (L ^ p))))
  refine ⟨max (L ^ p + 1) (∑ m ∈ Finset.range N, |f m|) + 1, by positivity, fun n ↦ ?_⟩
  by_cases hn : n < N
  · exact (le_abs_self _).trans ((Finset.single_le_sum (f := fun m ↦ |f m|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr hn)).trans
      (by linarith [le_max_right (L ^ p + 1) (∑ m ∈ Finset.range N, |f m|)]))
  · exact (hN n (Nat.not_lt.mp hn)).le.trans
      (by linarith [le_max_left (L ^ p + 1) (∑ m ∈ Finset.range N, |f m|)])

/-- **Lemma 4.2, `BddAbove` uniform bound**: for every integer $p \ge 1$ in the
supercritical regime $k_n^d / n^{d-1} \to \infty$, the sequence of $p$-th moments of
$|(n^{d-1}/k_n^d)\phi_{d+1}(T_n^{k_n})|$ is bounded above. -/
theorem bddAbove_condBGWMeasure_integral_treePhi_pow {μ : Measure ℕ} {k : ℕ → ℕ}
    (hreg : SublinearLeafRegime μ k) (h2 : HasPosBinaryOffspring μ)
    {d : ℕ} (hd : 2 ≤ d)
    (hk_sup : Tendsto (fun n : ℕ ↦ (k n : ℝ) ^ d / (n : ℝ) ^ (d - 1)) atTop atTop)
    {p : ℕ} (hp : 1 ≤ p) :
    BddAbove (Set.range fun n : ℕ ↦
      ∫ ω, |((n : ℝ) ^ (d - 1) / (k n : ℝ) ^ d) * (treePhi (d + 1) ω : ℝ)| ^ p
        ∂(condBGWMeasure μ n (k n))) := by
  obtain ⟨C, _, hC⟩ := exists_condBGWMeasure_integral_treePhi_pow_le hreg h2 hd hk_sup hp
  exact ⟨C, Set.forall_mem_range.mpr hC⟩

/-! ### 4. Theorem 1.2(3): $L^p$ convergence for every $p \ge 1$ -/

private lemma pow_add_le_two_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (q : ℕ) :
    (a + b) ^ q ≤ 2 ^ q * (a ^ q + b ^ q) := by
  have hmax : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  have hpow : max a b ^ q ≤ a ^ q + b ^ q := by
    rcases le_total a b with hle | hle
    · rw [max_eq_right hle]; exact le_add_of_nonneg_left (pow_nonneg ha q)
    · rw [max_eq_left hle]; exact le_add_of_nonneg_right (pow_nonneg hb q)
  calc (a + b) ^ q ≤ (2 * max a b) ^ q := pow_le_pow_left₀ (add_nonneg ha hb) hmax q
    _ = 2 ^ q * max a b ^ q := mul_pow 2 (max a b) q
    _ ≤ 2 ^ q * (a ^ q + b ^ q) := mul_le_mul_of_nonneg_left hpow (by positivity)

/-- **Theorem 1.2(3) (`\label{Th_degrees}` item 3), real-integral $L^p$ convergence**: for every
real $p \ge 1$ in the supercritical regime $k_n^d / n^{d-1} \to \infty$,
$\mathbb{E}\bigl[|(n^{d-1}/k_n^d)\phi_{d+1}(T_n^{k_n}) - L|^p\bigr] \to 0$. -/
theorem tendsto_condBGWMeasure_treePhi_Lp_integral {μ : Measure ℕ} {k : ℕ → ℕ}
    (hreg : SublinearLeafRegime μ k) (h2 : HasPosBinaryOffspring μ)
    {d : ℕ} (hd : 2 ≤ d)
    (hk_sup : Tendsto (fun n : ℕ ↦ (k n : ℝ) ^ d / (n : ℝ) ^ (d - 1)) atTop atTop)
    {p : ℝ} (hp : 1 ≤ p) :
    Tendsto (fun n : ℕ ↦ ∫ ω,
        |((n : ℝ) ^ (d - 1) / (k n : ℝ) ^ d) * (treePhi (d + 1) ω : ℝ) -
          (μ.real {1} ^ (d - 1) * μ.real {d + 1} / μ.real {2} ^ d)| ^ p
        ∂(condBGWMeasure μ n (k n)))
      atTop (𝓝 0) := by
  have := hreg.isProb
  let L : ℝ := μ.real {1} ^ (d - 1) * μ.real {d + 1} / μ.real {2} ^ d
  let scale : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (d - 1) / (k n : ℝ) ^ d
  let Y : ℕ → BGWSpace → ℝ := fun n ω ↦ |scale n * (treePhi (d + 1) ω : ℝ) - L|
  let q : ℕ := ⌊p⌋₊ + 1
  have hp_lt_q : p < (q : ℝ) := by dsimp [q]; push_cast; exact Nat.lt_floor_add_one p
  have hqp_pos : 0 < (q : ℝ) - p := sub_pos.mpr hp_lt_q
  obtain ⟨C₀, _, hC₀⟩ :=
    exists_condBGWMeasure_integral_treePhi_pow_le hreg h2 hd hk_sup (Nat.succ_pos _)
  let K : ℝ := 2 ^ q * (C₀ + L ^ q) + 1
  have hK_pos : 0 < K := by positivity
  have hYq_bound : ∀ᶠ n in atTop, ∫ ω, Y n ω ^ q ∂(condBGWMeasure μ n (k n)) ≤ K := by
    filter_upwards [eventually_condBGWMeasure_isProbabilityMeasure hreg h2] with n hprob
    have : IsProbabilityMeasure (condBGWMeasure μ n (k n)) := hprob
    let ν := condBGWMeasure μ n (k n)
    have hint_Xq := integrable_comp_treePhi_condBGWMeasure μ n (k n) d
      (fun m ↦ |scale n * (m : ℝ)| ^ q)
    have hint_Yq := integrable_comp_treePhi_condBGWMeasure μ n (k n) d
      (fun m ↦ |scale n * (m : ℝ) - L| ^ q)
    have hint_rhs : Integrable (fun ω ↦ 2 ^ q * (|scale n * (treePhi (d + 1) ω : ℝ)| ^ q + L ^ q))
        ν := (hint_Xq.add (integrable_const (L ^ q))).const_mul _
    have hpt : ∀ ω, Y n ω ^ q ≤ 2 ^ q * (|scale n * (treePhi (d + 1) ω : ℝ)| ^ q + L ^ q) := by
      intro ω
      have htri : Y n ω ≤ |scale n * (treePhi (d + 1) ω : ℝ)| + L := by
        simpa [Y, abs_of_nonneg (by positivity : 0 ≤ L)] using
          abs_sub (scale n * (treePhi (d + 1) ω : ℝ)) L
      exact (pow_le_pow_left₀ (abs_nonneg _) htri q).trans
        (pow_add_le_two_pow (abs_nonneg _) (by positivity) q)
    have hle := integral_mono hint_Yq hint_rhs hpt
    rw [integral_const_mul, integral_add (f := fun ω ↦ |scale n * (treePhi (d + 1) ω : ℝ)| ^ q)
        (g := fun _ ↦ L ^ q) hint_Xq (integrable_const (L ^ q)), integral_const, smul_eq_mul] at hle
    simp only [Measure.real, measure_univ, ENNReal.toReal_one] at hle
    have hle1 : 2 ^ q * ((∫ ω, |scale n * (treePhi (d + 1) ω : ℝ)| ^ q ∂ν) + L ^ q) ≤
        2 ^ q * (C₀ + L ^ q) :=
      mul_le_mul_of_nonneg_left (add_le_add_left (hC₀ n) _) (by positivity)
    linarith [hle, hle1]
  rw [Metric.tendsto_atTop]; intro δ hδ
  let ε : ℝ := min 1 (δ / 4)
  have hε_pos : 0 < ε := lt_min one_pos (by positivity)
  have hε_pow : ε ^ p ≤ δ / 4 := by
    have h1 := Real.rpow_le_rpow_of_exponent_ge hε_pos (min_le_left _ _) hp
    rw [Real.rpow_one] at h1; exact h1.trans (min_le_right _ _)
  obtain ⟨M₀, hM₀⟩ := tendsto_atTop_atTop.mp (tendsto_rpow_atTop hqp_pos) (4 * K / δ)
  let M : ℝ := max 1 M₀
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hMK : (M ^ ((q : ℝ) - p))⁻¹ * K ≤ δ / 4 := by
    rw [inv_mul_eq_div, div_le_iff₀ (Real.rpow_pos_of_pos hM_pos _)]
    have hmul : 4 * K ≤ M ^ ((q : ℝ) - p) * δ := (div_le_iff₀ hδ).mp (hM₀ M (le_max_right _ _))
    linarith
  have hMpow_pos : 0 < M ^ p := Real.rpow_pos_of_pos hM_pos p
  have hprob_ev : ∀ᶠ n in atTop,
      M ^ p * (condBGWMeasure μ n (k n)).real {ω | ε ≤ Y n ω} ≤ δ / 4 := by
    have hprob_tend := tendsto_condBGWMeasure_treePhi_in_prob hreg h2 hd hk_sup hε_pos
    filter_upwards [hprob_tend.eventually (Iio_mem_nhds (by positivity : 0 < δ / (4 * M ^ p)))]
      with n hn
    calc M ^ p * (condBGWMeasure μ n (k n)).real {ω | ε ≤ Y n ω}
        ≤ M ^ p * (δ / (4 * M ^ p)) := mul_le_mul_of_nonneg_left hn.le hMpow_pos.le
      _ = δ / 4 := by field_simp [hMpow_pos.ne']
  have hev : ∀ᶠ n in atTop, ∫ ω, Y n ω ^ p ∂(condBGWMeasure μ n (k n)) < δ := by
    filter_upwards [eventually_condBGWMeasure_isProbabilityMeasure hreg h2,
      hYq_bound, hprob_ev] with n hprob hYq hmp
    have : IsProbabilityMeasure (condBGWMeasure μ n (k n)) := hprob
    let ν := condBGWMeasure μ n (k n)
    let A : Set BGWSpace := {ω | ε ≤ Y n ω}
    have hmeasA : MeasurableSet A := ((measurable_from_top
      (f := fun m : ℕ ↦ |scale n * (m : ℝ) - L|)).comp (measurable_treePhi (d + 1)))
      measurableSet_Ici
    have hint_Yp := integrable_comp_treePhi_condBGWMeasure μ n (k n) d
      (fun m ↦ |scale n * (m : ℝ) - L| ^ p)
    have hint_Yq := integrable_comp_treePhi_condBGWMeasure μ n (k n) d
      (fun m ↦ |scale n * (m : ℝ) - L| ^ q)
    have hint_ind : Integrable (fun ω ↦ M ^ p * A.indicator (fun _ ↦ (1 : ℝ)) ω) ν :=
      ((integrable_const (1 : ℝ)).indicator hmeasA).const_mul (M ^ p)
    have hint_12 : Integrable (fun ω ↦ ε ^ p + M ^ p * A.indicator (fun _ ↦ (1 : ℝ)) ω) ν :=
      (integrable_const (ε ^ p)).add hint_ind
    have hint_rhs : Integrable (fun ω ↦
        (ε ^ p + M ^ p * A.indicator (fun _ ↦ (1 : ℝ)) ω) +
          (M ^ ((q : ℝ) - p))⁻¹ * Y n ω ^ q) ν := hint_12.add (hint_Yq.const_mul _)
    have hpt : ∀ ω, Y n ω ^ p ≤ (ε ^ p + M ^ p * A.indicator (fun _ ↦ (1 : ℝ)) ω) +
          (M ^ ((q : ℝ) - p))⁻¹ * Y n ω ^ q := by
      intro ω
      have h1_nn : 0 ≤ ε ^ p := Real.rpow_nonneg hε_pos.le p
      have h2_nn : 0 ≤ M ^ p * A.indicator (fun _ ↦ (1 : ℝ)) ω :=
        mul_nonneg hMpow_pos.le (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
      have h3_nn : 0 ≤ (M ^ ((q : ℝ) - p))⁻¹ * Y n ω ^ q :=
        mul_nonneg (inv_nonneg.mpr (Real.rpow_nonneg hM_pos.le _)) (pow_nonneg (abs_nonneg _) q)
      by_cases h1 : Y n ω ≤ ε
      · have hle : Y n ω ^ p ≤ ε ^ p := Real.rpow_le_rpow (abs_nonneg _) h1 (by linarith); linarith
      · have hmem : ω ∈ A := by dsimp only [A]; exact (not_le.mp h1).le
        by_cases h2 : Y n ω ≤ M
        · have hle : Y n ω ^ p ≤ M ^ p := Real.rpow_le_rpow (abs_nonneg _) h2 (by linarith)
          rw [Set.indicator_of_mem hmem, mul_one]; linarith
        · have hM_le : M ≤ Y n ω := (not_le.mp h2).le
          have hmul : M ^ ((q : ℝ) - p) * Y n ω ^ p ≤ Y n ω ^ ((q : ℝ) - p) * Y n ω ^ p :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow hM_pos.le hM_le hqp_pos.le) (Real.rpow_nonneg (abs_nonneg _) p)
          have hpow_add : Y n ω ^ ((q : ℝ) - p) * Y n ω ^ p = Y n ω ^ q := by
            rw [← Real.rpow_add (lt_of_lt_of_le hM_pos hM_le), sub_add_cancel, Real.rpow_natCast]
          rw [hpow_add] at hmul
          have hle : Y n ω ^ p ≤ (M ^ ((q : ℝ) - p))⁻¹ * Y n ω ^ q := by
            rwa [inv_mul_eq_div, le_div_iff₀' (Real.rpow_pos_of_pos hM_pos _)]
          linarith
    have hint_le := integral_mono hint_Yp hint_rhs hpt
    rw [integral_add hint_12 (hint_Yq.const_mul _),
      integral_add (integrable_const (ε ^ p)) hint_ind, integral_const, smul_eq_mul,
      integral_const_mul, integral_indicator_const (1 : ℝ) hmeasA, smul_eq_mul, mul_one,
      integral_const_mul] at hint_le
    have hμ1 : ν.real Set.univ = 1 := by simp
    rw [hμ1, one_mul] at hint_le
    have hthird : (M ^ ((q : ℝ) - p))⁻¹ * ∫ ω, Y n ω ^ q ∂ν ≤ (M ^ ((q : ℝ) - p))⁻¹ * K :=
      mul_le_mul_of_nonneg_left hYq (inv_nonneg.mpr (Real.rpow_nonneg hM_pos.le _))
    linarith [hε_pow, hmp, hthird, hMK]
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, fun n hn ↦ ?_⟩
  have hnn : 0 ≤ ∫ ω, Y n ω ^ p ∂(condBGWMeasure μ n (k n)) :=
    integral_nonneg fun ω ↦ Real.rpow_nonneg (abs_nonneg _) p
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]; exact hN n hn

/-- **Theorem 1.2(3) (`\label{Th_degrees}` item 3), `eLpNorm` convergence**: for every real
$p \ge 1$ in the supercritical regime $k_n^d / n^{d-1} \to \infty$, the conditioned $L^p$ seminorm
of $(n^{d-1}/k_n^d)\phi_{d+1}(T_n^{k_n}) - \mu(1)^{d-1}\mu(d+1)/\mu(2)^d$ converges to $0$. -/
theorem tendsto_condBGWMeasure_treePhi_eLpNorm {μ : Measure ℕ} {k : ℕ → ℕ}
    (hreg : SublinearLeafRegime μ k) (h2 : HasPosBinaryOffspring μ)
    {d : ℕ} (hd : 2 ≤ d)
    (hk_sup : Tendsto (fun n : ℕ ↦ (k n : ℝ) ^ d / (n : ℝ) ^ (d - 1)) atTop atTop)
    {p : ℝ} (hp : 1 ≤ p) :
    Tendsto (fun n : ℕ ↦ eLpNorm
        (fun ω ↦ ((n : ℝ) ^ (d - 1) / (k n : ℝ) ^ d) * (treePhi (d + 1) ω : ℝ) -
          (μ.real {1} ^ (d - 1) * μ.real {d + 1} / μ.real {2} ^ d))
        (ENNReal.ofReal p) (condBGWMeasure μ n (k n)))
      atTop (𝓝 0) := by
  have := hreg.isProb
  have hp_pos : 0 < p := lt_of_lt_of_le one_pos hp
  let L : ℝ := μ.real {1} ^ (d - 1) * μ.real {d + 1} / μ.real {2} ^ d
  let scale : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (d - 1) / (k n : ℝ) ^ d
  have hint_tend := tendsto_condBGWMeasure_treePhi_Lp_integral hreg h2 hd hk_sup hp
  have hpow_tend : Tendsto (fun n : ℕ ↦ (∫ ω, |scale n * (treePhi (d + 1) ω : ℝ) - L| ^ p
        ∂(condBGWMeasure μ n (k n))) ^ (1 / p)) atTop (𝓝 0) := by
    have hcont := (Real.continuous_rpow_const
      (by positivity : 0 ≤ 1 / p)).continuousAt.tendsto.comp hint_tend
    simpa [Function.comp_def, Real.zero_rpow (inv_ne_zero hp_pos.ne')] using hcont
  have henn_tend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((∫ ω,
        |scale n * (treePhi (d + 1) ω : ℝ) - L| ^ p ∂(condBGWMeasure μ n (k n))) ^ (1 / p)))
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hpow_tend
  refine henn_tend.congr' (Eventually.of_forall fun n ↦ ?_); dsimp only
  let ν := condBGWMeasure μ n (k n)
  have hmeas : AEStronglyMeasurable (fun ω ↦ scale n * (treePhi (d + 1) ω : ℝ) - L) ν :=
    ((measurable_from_top (f := fun m : ℕ ↦ scale n * (m : ℝ) - L)).comp
      (measurable_treePhi (d + 1))).aestronglyMeasurable
  have hint := integrable_comp_treePhi_condBGWMeasure μ n (k n) d
    (fun m ↦ |scale n * (m : ℝ) - L| ^ p)
  have hlint : ∫⁻ ω, ‖scale n * (treePhi (d + 1) ω : ℝ) - L‖ₑ ^ p ∂ν =
      ENNReal.ofReal (∫ ω, |scale n * (treePhi (d + 1) ω : ℝ) - L| ^ p ∂ν) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)]
    refine lintegral_congr fun ω ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne'
      ENNReal.ofReal_ne_top hmeas, ENNReal.toReal_ofReal hp_pos.le, hlint,
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
      (by positivity)]

end Papers.arxiv_2607_14792
