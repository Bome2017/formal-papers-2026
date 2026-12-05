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
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Maximum Outdegree Bound and Poisson Convergence for Large-Leaf BGW Trees

Formalizes Theorem 1.2(1)–(2) of `arXiv:2607.14792v1` (Sections 4.1.3
and 4.2): the subcritical maximum outdegree bound $\mathbb{P}(\Delta^+(T_n^{k_n}) \le d) \to 1$
for $k_n = o(n^{(d-1)/d})$, and critical Poisson convergence $\phi_{d+1}(T_n^{k_n}) \to
\mathrm{Poi}(\lambda)$ when $k_n / n^{(d-1)/d} \to c$ with
$\lambda = c^d \mu(d+1)\mu(1)^{d-1}/\mu(2)^d$. All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_14792.tendsto_condBGWMeasure_treeDegMax_le`: Theorem 1.2(1),
  $\mathbb{P}(\Delta^+(T_n^{k_n}) \le d) \to 1$ when $k_n = o(n^{(d-1)/d})$.
- `Papers.arxiv_2607_14792.tendsto_o_succ_of_critical`:
  $k_n = o(n^{d/(d+1)})$ from $k_n / n^{(d-1)/d} \to c$.
- `Papers.arxiv_2607_14792.tendsto_condBGWMeasure_treePhi_eq_and_treeDegMax_le`:
  joint limit $\mathbb{P}(\phi_{d+1}(T_n^{k_n}) = m, \Delta^+(T_n^{k_n}) \le d+1) \to
  e^{-\lambda}\lambda^m / m!$.
- `Papers.arxiv_2607_14792.tendsto_condBGWMeasure_treePhi_eq`: pointwise PMF convergence to
  `ProbabilityTheory.poissonMeasure`.
- `Papers.arxiv_2607_14792.condBGWProbMeasure`,
  `Papers.arxiv_2607_14792.tendsto_map_treePhi_poissonMeasure_of_eventuallyEq`,
  `Papers.arxiv_2607_14792.tendsto_condBGWMeasure_map_treePhi_poissonMeasure`: weak
  convergence in `MeasureTheory.ProbabilityMeasure ℕ` to `ProbabilityTheory.poissonMeasure`.

## Source correspondence

- `main.tex` (`arXiv:2607.14792v1`): Theorem 1.2(1)–(2), Sections 4.1.3 and 4.2
  (`\eqref{eqdegmaxR}`, `\eqref{eqdegRm}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_14792

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Nat NNReal

/-! ### 1. Normalization identity and Theorem 1.2(1) -/

section SubcriticalMaxDegree

private lemma tendsto_finset_prod {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n ↦ ∏ i ∈ s, f i n) atTop (𝓝 (∏ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma nonnegStepLaw_real_Iio_mul_div (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : μ.real {0} < 1) (h1 : 0 < μ.real {1}) {d : ℕ} (hd : 1 ≤ d) :
    (nonnegStepLaw μ).real (Set.Iio d) *
        ((truncStepLaw μ d).real {0} / (nonnegStepLaw μ).real {0}) = 1 := by
  have hS : 0 < ∑ j ∈ Finset.range d, μ.real {j + 1} := trunc_sum_pos h1 d hd
  have h1sub : 0 < 1 - μ.real {0} := sub_pos.mpr h0
  rw [nonnegStepLaw_real_Iio, truncStepLaw_real_singleton, nonnegStepLaw_real_singleton,
    ite_eq_left_iff.mpr fun hnot ↦ absurd (by omega : 0 < d) hnot]
  simp only [zero_add]
  field_simp [hS.ne', h1sub.ne', h1.ne']

private lemma eventually_pi_nonnegStepLaw_pos {μ : Measure ℕ} {k : ℕ → ℕ}
    (hreg : SublinearLeafRegime μ k) {b : ℕ → ℝ} (hb : ∀ᶠ n in atTop, 0 < b n ∧ b n < 1)
    (hlim_den : Tendsto (fun n ↦
        (Measure.pi fun _ : Fin (n - k n - 0) ↦ nonnegStepLaw μ).real
          {y | ∑ j, (y j : ℤ) = (k n : ℤ) - 1} /
        ((1 / Real.sqrt (2 * Real.pi * (k n : ℝ))) *
          (natGenFun (nonnegStepLaw μ) (b n) ^ (n - k n - 0) /
            b n ^ ((k n : ℤ) - 1).toNat))) atTop (𝓝 1)) :
    ∀ᶠ n in atTop,
      0 < (Measure.pi fun _ : Fin (n - k n) ↦ nonnegStepLaw μ).real
        {y | ∑ j, (y j : ℤ) = (k n : ℤ) - 1} := by
  have := hreg.isProb
  have h0 := hreg.measure_real_zero_lt_one
  have h1 := hreg.one_pos
  have := isProbabilityMeasure_nonnegStepLaw μ h0
  have hgt := hlim_den.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  filter_upwards [hgt, hb, hreg.eventually_one_le_k] with n hgn hbn hk1
  have hA_pos : 0 < (1 / Real.sqrt (2 * Real.pi * (k n : ℝ))) *
      (natGenFun (nonnegStepLaw μ) (b n) ^ (n - k n - 0) /
        b n ^ ((k n : ℤ) - 1).toNat) := by
    rw [← nonnegGenFun_eq_natGenFun]
    have hkpos : (0 : ℝ) < (k n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hGpos := nonnegGenFun_pos μ h0 h1 hbn.1.le hbn.2.le
    have hsq : 0 < Real.sqrt (2 * Real.pi * (k n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    exact mul_pos (one_div_pos.mpr hsq) (div_pos (pow_pos hGpos _) (pow_pos hbn.1 _))
  have hq_pos : 0 < (Measure.pi fun _ : Fin (n - k n - 0) ↦ nonnegStepLaw μ).real
      {y | ∑ j, (y j : ℤ) = (k n : ℤ) - 1} :=
    (div_pos_iff_of_pos_right hA_pos).mp (lt_trans (by norm_num) hgn)
  simpa [Nat.sub_zero] using hq_pos

/-- **Theorem 1.2(1) (`\label{Th_degrees}` item 1, Section 4.1.3)**:
if $d \ge 2$ and $k_n = o(n^{(d-1)/d})$ in the sublinear-leaf regime with $\mu(\{2\}) > 0$, then
$\mathbb{P}(\Delta^+(T_n^{k_n}) \le d) \to 1$ as $n \to \infty$. -/
theorem tendsto_condBGWMeasure_treeDegMax_le {μ : Measure ℕ} {k : ℕ → ℕ}
    (hreg : SublinearLeafRegime μ k) (h2 : HasPosBinaryOffspring μ)
    {d : ℕ} (hd : 2 ≤ d)
    (hk_sub : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ)))
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ (condBGWMeasure μ n (k n)).real {ω | treeDegMax ω ≤ d}) atTop (𝓝 1) := by
  have := hreg.isProb
  have h0 := hreg.measure_real_zero_lt_one
  have h1 := hreg.one_pos
  have h2' : 0 < μ.real {2} := (hasPosBinaryOffspring_iff μ).mp h2
  have := isProbabilityMeasure_nonnegStepLaw μ h0
  have := isProbabilityMeasure_truncStepLaw μ hd h1 h2'
  obtain ⟨b, b_d, hb, hbd⟩ := exists_nonneg_and_trunc_saddlepoint hreg h2 hd
  have htrunc01 := truncStepLaw_real_zero_and_one_pos μ hd h1 h2'
  have hlim_num := tendsto_pi_prob_shift_asymp (truncStepLaw μ d) htrunc01.1 htrunc01.2
    hreg.sublinear hreg.tendsto_atTop 0 1 (hbd.mono fun _ h ↦ ⟨h.1, h.2.1, h.2.2.1⟩)
  have hlim_den := tendsto_pi_prob_shift_asymp (nonnegStepLaw μ)
    (nonnegStepLaw_pos_of_pos h0 h1) (nonnegStepLaw_pos_of_pos h0 h2')
    hreg.sublinear hreg.tendsto_atTop 0 1 (hb.mono fun _ h ↦ ⟨h.1, h.2.1, h.2.2.1⟩)
  have hlim_sat := tendsto_saddlepoint_ratio_subcritical hreg h2 hd hk_sub
    (hb.mono fun _ h ↦ h.2.2.2.1) (hbd.mono fun _ h ↦ h.2.2.2.1)
    (hb.mono fun _ h ↦ h.2.2.2.2) (hbd.mono fun _ h ↦ h.2.2.2.2)
  have hprod : Tendsto (fun n ↦
      ((Measure.pi fun _ : Fin (n - k n - 0) ↦ truncStepLaw μ d).real
          {y | ∑ j, (y j : ℤ) = (k n : ℤ) - 1} /
        ((1 / Real.sqrt (2 * Real.pi * (k n : ℝ))) *
          (natGenFun (truncStepLaw μ d) (b_d n) ^ (n - k n - 0) /
            b_d n ^ ((k n : ℤ) - 1).toNat))) /
      ((Measure.pi fun _ : Fin (n - k n - 0) ↦ nonnegStepLaw μ).real
          {y | ∑ j, (y j : ℤ) = (k n : ℤ) - 1} /
        ((1 / Real.sqrt (2 * Real.pi * (k n : ℝ))) *
          (natGenFun (nonnegStepLaw μ) (b n) ^ (n - k n - 0) /
            b n ^ ((k n : ℤ) - 1).toNat))) *
      (((truncGenFun μ d (b_d n) / (truncStepLaw μ d).real {0}) ^ (n - k n) /
        (nonnegGenFun μ (b n) / (nonnegStepLaw μ).real {0}) ^ (n - k n)) *
        (b n ^ (k n - 1) / b_d n ^ (k n - 1)))) atTop (𝓝 1) := by
    simpa only [Pi.div_apply, div_one, one_mul] using
      (hlim_num.div hlim_den one_ne_zero).mul hlim_sat
  have hden_pos := eventually_pi_nonnegStepLaw_pos hreg (hb.mono fun _ h ↦ ⟨h.1, h.2.1⟩) hlim_den
  have hnorm : (nonnegStepLaw μ).real (Set.Iio d) *
      ((truncStepLaw μ d).real {0} / (nonnegStepLaw μ).real {0}) = 1 :=
    nonnegStepLaw_real_Iio_mul_div μ h0 h1 (by omega)
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1, eventually_bgwSizeLeavesEvent_pos hreg h2,
    hreg.eventually_one_le_k, hb, hbd, hden_pos] with n hn1 hpos hk1 hbn hbdn hden
  rw [condBGWMeasure_treeDegMax_le_eq μ hn1 hpos d]
  have hk_nat : ((k n : ℤ) - 1).toNat = k n - 1 := by omega
  have hpd0_ne : (truncStepLaw μ d).real {0} ≠ 0 := htrunc01.1.ne'
  have hp0_ne : (nonnegStepLaw μ).real {0} ≠ 0 := (nonnegStepLaw_pos_of_pos h0 h1).ne'
  have hG_ne : nonnegGenFun μ (b n) ≠ 0 := (nonnegGenFun_pos μ h0 h1 hbn.1.le hbn.2.1.le).ne'
  have hGd_ne : truncGenFun μ d (b_d n) ≠ 0 :=
    (truncGenFun_pos μ (by omega) h1 hbdn.1.le).ne'
  have hkpos : (0 : ℝ) < (k n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_ne : Real.sqrt (2 * Real.pi * (k n : ℝ)) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  have hI_eq : (nonnegStepLaw μ).real (Set.Iio d) =
      (nonnegStepLaw μ).real {0} / (truncStepLaw μ d).real {0} := by
    field_simp [hpd0_ne, hp0_ne] at hnorm ⊢
    linarith
  simp only [Nat.sub_zero, hk_nat, ← truncGenFun_eq_natGenFun, ← nonnegGenFun_eq_natGenFun]
  rw [hI_eq, div_pow, div_pow, div_pow]
  field_simp [hden.ne', hpd0_ne, hp0_ne, hG_ne, hGd_ne, hsqrt_ne, hbn.1.ne', hbdn.1.ne']

end SubcriticalMaxDegree

/-! ### 2. Critical regime: pointwise PMF and weak Poisson convergence (Theorem 1.2(2)) -/

section CriticalPoisson

/-- In the critical regime $k_n / n^{(d-1)/d} \to c$ ($d \ge 1$), one has
$k_n = o(n^{d/(d+1)})$. -/
theorem tendsto_o_succ_of_critical {k : ℕ → ℕ} {d : ℕ} (hd : 1 ≤ d) {c : ℝ}
    (hk_crit : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ)))
      atTop (𝓝 c)) :
    Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ) ^ ((((d + 1 : ℕ) : ℝ) - 1) / ((d + 1 : ℕ) : ℝ)))
      atTop (𝓝 0) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hdecay : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / ((d : ℝ) * ((d : ℝ) + 1)))))
      atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < 1 / ((d : ℝ) * ((d : ℝ) + 1)))).comp
      tendsto_natCast_atTop_atTop
  have hprod : Tendsto (fun n ↦
      ((k n : ℝ) / (n : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ))) *
        (n : ℝ) ^ (-(1 / ((d : ℝ) * ((d : ℝ) + 1))))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hk_crit.mul hdecay
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hexp : (((d + 1 : ℕ) : ℝ) - 1) / ((d + 1 : ℕ) : ℝ) =
      ((d : ℝ) - 1) / (d : ℝ) + 1 / ((d : ℝ) * ((d : ℝ) + 1)) := by
    push_cast
    field_simp [hd_pos.ne', (show (d : ℝ) + 1 ≠ 0 by positivity)]
    ring
  rw [hexp, Real.rpow_add hnpos, Real.rpow_neg hnpos.le]
  field_simp [Real.rpow_pos_of_pos hnpos _ |>.ne']

private lemma critical_rate_nonneg (μ : Measure ℕ) {k : ℕ → ℕ} {d : ℕ} {c : ℝ}
    (hk_crit : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ)))
      atTop (𝓝 c)) :
    0 ≤ c ^ d * (μ.real {d + 1} * μ.real {1} ^ (d - 1) / μ.real {2} ^ d) := by
  have hc : 0 ≤ c := ge_of_tendsto hk_crit (Eventually.of_forall fun _ ↦ by positivity)
  exact mul_nonneg (pow_nonneg hc d)
    (div_nonneg (mul_nonneg measureReal_nonneg (pow_nonneg measureReal_nonneg _))
      (pow_nonneg measureReal_nonneg _))

/-- Joint critical limit (`main.tex` Section 4.2, `\eqref{eqdegRm}`): for any fixed
$m \in \mathbb{N}$ and $d \ge 2$ with $k_n / n^{(d-1)/d} \to c$,
$\mathbb{P}(\phi_{d+1}(T_n^{k_n}) = m, \Delta^+(T_n^{k_n}) \le d+1) \to
e^{-\lambda} \lambda^m / m!$ where $\lambda = c^d \mu(d+1)\mu(1)^{d-1}/\mu(2)^d$. -/
theorem tendsto_condBGWMeasure_treePhi_eq_and_treeDegMax_le
    {μ : Measure ℕ} {k : ℕ → ℕ} (hreg : SublinearLeafRegime μ k)
    (h2 : HasPosBinaryOffspring μ) {d : ℕ} (hd : 2 ≤ d) (m : ℕ) {c : ℝ}
    (hk_crit : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ)))
      atTop (𝓝 c)) :
    Tendsto
      (fun n ↦
        (condBGWMeasure μ n (k n)).real {ω | treePhi (d + 1) ω = m ∧ treeDegMax ω ≤ d + 1})
      atTop
      (𝓝 (Real.exp (-(c ^ d * (μ.real {d + 1} * μ.real {1} ^ (d - 1) / μ.real {2} ^ d))) *
        (c ^ d * (μ.real {d + 1} * μ.real {1} ^ (d - 1) / μ.real {2} ^ d)) ^ m /
          (m ! : ℝ))) := by
  have := hreg.isProb
  have h0 := hreg.measure_real_zero_lt_one
  have h1 := hreg.one_pos
  have h2' : 0 < μ.real {2} := (hasPosBinaryOffspring_iff μ).mp h2
  have := isProbabilityMeasure_nonnegStepLaw μ h0
  have := isProbabilityMeasure_truncStepLaw μ hd h1 h2'
  obtain ⟨b, b_d, hb, hbd⟩ := exists_nonneg_and_trunc_saddlepoint hreg h2 hd
  have htrunc01 := truncStepLaw_real_zero_and_one_pos μ hd h1 h2'
  have hlim_num := tendsto_pi_prob_shift_asymp (truncStepLaw μ d) htrunc01.1 htrunc01.2
    hreg.sublinear hreg.tendsto_atTop m (1 + (m : ℤ) * (d : ℤ))
    (hbd.mono fun _ h ↦ ⟨h.1, h.2.1, h.2.2.1⟩)
  have hlim_den := tendsto_pi_prob_shift_asymp (nonnegStepLaw μ)
    (nonnegStepLaw_pos_of_pos h0 h1) (nonnegStepLaw_pos_of_pos h0 h2')
    hreg.sublinear hreg.tendsto_atTop 0 1 (hb.mono fun _ h ↦ ⟨h.1, h.2.1, h.2.2.1⟩)
  have hlim_crit := tendsto_saddlepoint_ratio_critical hreg h2 hd m hk_crit
    (hb.mono fun _ h ↦ h.2.2.2.1) (hbd.mono fun _ h ↦ h.2.2.2.1)
    (hb.mono fun _ h ↦ h.2.2.2.2) (hbd.mono fun _ h ↦ h.2.2.2.2)
  let q : ℕ → ℝ := fun n ↦ (k n : ℝ) / ((n - k n : ℕ) : ℝ)
  have hkq_lim : Tendsto (fun n ↦ (k n : ℝ) * q n ^ (d - 1)) atTop (𝓝 (c ^ d)) := by
    have hfrac : Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n - k n : ℕ) : ℝ)) ^ (d - 1))
        atTop (𝓝 1) := by
      have hsub1 : Tendsto (fun n ↦ (1 - (k n : ℝ) / (n : ℝ))⁻¹) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds.sub hreg.sublinear).inv₀ (by norm_num : (1 - (0 : ℝ)) ≠ 0)
      simpa using (hsub1.congr' (by
        filter_upwards [hreg.eventually_two_mul_k_le_n, eventually_ge_atTop 1] with n hk2 hn1
        rw [Nat.cast_sub (by omega)]
        field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0),
          Nat.cast_ne_zero.mpr (by omega : n - k n ≠ 0)])).pow (d - 1)
    have hprod := (hk_crit.pow d).mul hfrac
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [hreg.eventually_two_mul_k_le_n, eventually_ge_atTop 1] with n hk2 hn1
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hrpow : ((n : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ))) ^ d = (n : ℝ) ^ (d - 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnpos.le,
        div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega)),
        show (d : ℝ) - 1 = ((d - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega), Nat.cast_one],
        Real.rpow_natCast]
    have hkd : (k n : ℝ) ^ d = (k n : ℝ) * (k n : ℝ) ^ (d - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ d)]
    dsimp [q]; rw [div_pow, div_pow, hrpow, div_mul_div_cancel₀ (pow_ne_zero _ hnpos.ne'),
      hkd, div_pow]; ring
  have hfall : Tendsto (fun n ↦
      ((n - k n).descFactorial m : ℝ) / ((n - k n : ℕ) : ℝ) ^ m) atTop (𝓝 1) := by
    have hprod_eq : ∀ᶠ n in atTop,
        ((n - k n).descFactorial m : ℝ) / ((n - k n : ℕ) : ℝ) ^ m =
          ∏ j ∈ Finset.range m, (((n - k n - j : ℕ) : ℝ) / ((n - k n : ℕ) : ℝ)) := by
      filter_upwards [hreg.tendsto_sub_k_atTop.eventually (eventually_ge_atTop m)] with n hm
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range,
        Nat.descFactorial_eq_prod_range]
      push_cast
      refine congrArg (· / _) (Finset.prod_congr rfl fun j hj ↦ ?_)
      have hjlt := Finset.mem_range.mp hj
      rw [Nat.cast_sub (by omega)]
    have hterm : ∀ j ∈ Finset.range m,
        Tendsto (fun n ↦ ((n - k n - j : ℕ) : ℝ) / ((n - k n : ℕ) : ℝ)) atTop (𝓝 1) :=
      fun j _ ↦ by
        have hj : Tendsto (fun n ↦ (j : ℝ) / ((n - k n : ℕ) : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.comp hreg.tendsto_sub_k_atTop)
        have hsub : Tendsto (fun n ↦ (1 : ℝ) - (j : ℝ) / ((n - k n : ℕ) : ℝ)) atTop (𝓝 1) := by
          simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hj
        refine hsub.congr' ?_
        filter_upwards [hreg.tendsto_sub_k_atTop.eventually (eventually_ge_atTop (j + 1))] with
          n hn
        rw [Nat.cast_sub (by omega : j ≤ n - k n)]
        field_simp [Nat.cast_ne_zero.mpr (by omega : n - k n ≠ 0)]
    have hprod_lim : Tendsto (fun n ↦
        ∏ j ∈ Finset.range m, (((n - k n - j : ℕ) : ℝ) / ((n - k n : ℕ) : ℝ))) atTop (𝓝 1) := by
      simpa only [Finset.prod_const_one] using tendsto_finset_prod (Finset.range m) hterm
    exact hprod_lim.congr' (hprod_eq.mono fun _ h ↦ h.symm)
  have hrate_eq : (nonnegStepLaw μ).real {0} ^ (d - 1) * (nonnegStepLaw μ).real {d} /
      ((nonnegStepLaw μ).real {1}) ^ d =
      μ.real {d + 1} * μ.real {1} ^ (d - 1) / μ.real {2} ^ d := by
    simp only [nonnegStepLaw_real_singleton, div_pow]
    have hpow : (1 - μ.real {0}) ^ d = (1 - μ.real {0}) ^ (d - 1) * (1 - μ.real {0}) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [hpow]
    field_simp [(sub_pos.mpr h0).ne', h2'.ne']
  let R_const : ℝ := (μ.real {d + 1} * μ.real {1} ^ (d - 1) / μ.real {2} ^ d) ^ m / (m ! : ℝ)
  have htot : Tendsto (fun n ↦
      R_const * (((n - k n).descFactorial m : ℝ) / ((n - k n : ℕ) : ℝ) ^ m) *
        ((k n : ℝ) * q n ^ (d - 1)) ^ m *
        (((Measure.pi fun _ : Fin (n - k n - m) ↦ truncStepLaw μ d).real
            {y | ∑ j, (y j : ℤ) = (k n : ℤ) - (1 + (m : ℤ) * (d : ℤ))} /
          ((1 / Real.sqrt (2 * Real.pi * (k n : ℝ))) *
            (natGenFun (truncStepLaw μ d) (b_d n) ^ (n - k n - m) /
              b_d n ^ ((k n : ℤ) - (1 + (m : ℤ) * (d : ℤ))).toNat))) /
        ((Measure.pi fun _ : Fin (n - k n - 0) ↦ nonnegStepLaw μ).real
            {y | ∑ j, (y j : ℤ) = (k n : ℤ) - 1} /
          ((1 / Real.sqrt (2 * Real.pi * (k n : ℝ))) *
            (natGenFun (nonnegStepLaw μ) (b n) ^ (n - k n - 0) /
              b n ^ ((k n : ℤ) - 1).toNat)))) *
        (((truncGenFun μ d (b_d n) / (truncStepLaw μ d).real {0}) ^ (n - k n - m) /
          (nonnegGenFun μ (b n) / (nonnegStepLaw μ).real {0}) ^ (n - k n)) *
          (b n ^ (k n - 1) / b_d n ^ (k n - 1 - m * d)) /
          (((nonnegStepLaw μ).real {0} / (nonnegStepLaw μ).real {1}) *
            ((k n : ℝ) / ((n - k n : ℕ) : ℝ))) ^ (m * d))) atTop
      (𝓝 (Real.exp (-(c ^ d * (μ.real {d + 1} * μ.real {1} ^ (d - 1) / μ.real {2} ^ d))) *
        (c ^ d * (μ.real {d + 1} * μ.real {1} ^ (d - 1) / μ.real {2} ^ d)) ^ m /
          (m ! : ℝ))) := by
    have hlim_raw :=
      ((((tendsto_const_nhds (x := R_const)).mul hfall).mul (hkq_lim.pow m)).mul
        (hlim_num.div hlim_den one_ne_zero)).mul hlim_crit
    have hlim_val :
        R_const * 1 * (c ^ d) ^ m * (1 / 1) *
          Real.exp (-c ^ d * ((nonnegStepLaw μ).real {0} ^ (d - 1) * (nonnegStepLaw μ).real {d} /
            ((nonnegStepLaw μ).real {1}) ^ d)) =
        Real.exp (-(c ^ d * (μ.real {d + 1} * μ.real {1} ^ (d - 1) / μ.real {2} ^ d))) *
          (c ^ d * (μ.real {d + 1} * μ.real {1} ^ (d - 1) / μ.real {2} ^ d)) ^ m /
            (m ! : ℝ) := by
      rw [hrate_eq]
      dsimp only [R_const]
      rw [← neg_mul, mul_pow]
      ring
    rw [hlim_val] at hlim_raw
    exact hlim_raw
  have hden_pos := eventually_pi_nonnegStepLaw_pos hreg (hb.mono fun _ h ↦ ⟨h.1, h.2.1⟩) hlim_den
  have hnorm : (nonnegStepLaw μ).real (Set.Iio d) *
      ((truncStepLaw μ d).real {0} / (nonnegStepLaw μ).real {0}) = 1 :=
    nonnegStepLaw_real_Iio_mul_div μ h0 h1 (by omega)
  refine htot.congr' ?_
  filter_upwards [eventually_ge_atTop 1, eventually_bgwSizeLeavesEvent_pos hreg h2,
    hreg.tendsto_atTop.eventually (eventually_ge_atTop (1 + m * d)),
    hreg.tendsto_sub_k_atTop.eventually (eventually_ge_atTop (m + 1)),
    hb, hbd, hden_pos] with n hn1 hpos hk_ge hsub_ge hbn hbdn hden
  rw [condBGWMeasure_treePhi_eq_and_treeDegMax_le_eq μ hn1 hpos d m]
  have hk_nat1 : ((k n : ℤ) - 1).toNat = k n - 1 := by omega
  have hk_natm : ((k n : ℤ) - (1 + (m : ℤ) * (d : ℤ))).toNat = k n - 1 - m * d := by omega
  have hpd0_ne : (truncStepLaw μ d).real {0} ≠ 0 := htrunc01.1.ne'
  have hp0_ne : (nonnegStepLaw μ).real {0} ≠ 0 := (nonnegStepLaw_pos_of_pos h0 h1).ne'
  have hp1_ne : (nonnegStepLaw μ).real {1} ≠ 0 := (nonnegStepLaw_pos_of_pos h0 h2').ne'
  have hG_ne : nonnegGenFun μ (b n) ≠ 0 := (nonnegGenFun_pos μ h0 h1 hbn.1.le hbn.2.1.le).ne'
  have hGd_ne : truncGenFun μ d (b_d n) ≠ 0 :=
    (truncGenFun_pos μ (by omega) h1 hbdn.1.le).ne'
  have hkpos : (0 : ℝ) < (k n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_ne : Real.sqrt (2 * Real.pi * (k n : ℝ)) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsub_ne : ((n - k n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hkn_ne : (k n : ℝ) ≠ 0 := hkpos.ne'
  have hfac_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have h1sub_ne : 1 - μ.real {0} ≠ 0 := (sub_pos.mpr h0).ne'
  have hI_eq : (nonnegStepLaw μ).real (Set.Iio d) =
      (nonnegStepLaw μ).real {0} / (truncStepLaw μ d).real {0} := by
    field_simp [hpd0_ne, hp0_ne] at hnorm ⊢
    linarith
  have hchoose : ((n - k n).choose m : ℝ) = ((n - k n).descFactorial m : ℝ) / (m ! : ℝ) := by
    have hchR : ((n - k n).descFactorial m : ℝ) = (m ! : ℝ) * ((n - k n).choose m : ℝ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (n - k n) m
    exact (eq_div_iff hfac_ne).mpr (by linarith)
  have hp0_split : (nonnegStepLaw μ).real {0} ^ (n - k n) =
      (nonnegStepLaw μ).real {0} ^ (n - k n - m) * (nonnegStepLaw μ).real {0} ^ m := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hpd_ratio : ((nonnegStepLaw μ).real {d} / (nonnegStepLaw μ).real {0}) *
      ((nonnegStepLaw μ).real {0} / (nonnegStepLaw μ).real {1}) ^ d =
      μ.real {d + 1} * μ.real {1} ^ (d - 1) / μ.real {2} ^ d := by
    simp only [nonnegStepLaw_real_singleton, div_pow]
    rw [show μ.real {1} ^ d = μ.real {1} ^ (d - 1) * μ.real {1} by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)],
      show (1 - μ.real {0}) ^ d = (1 - μ.real {0}) ^ (d - 1) * (1 - μ.real {0}) by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
    field_simp [h1sub_ne, h1.ne', h2'.ne']
  have hk_pow_split : (((n - k n).descFactorial m : ℝ) / ((n - k n : ℕ) : ℝ) ^ m) *
      ((k n : ℝ) * q n ^ (d - 1)) ^ m =
      ((n - k n).descFactorial m : ℝ) * q n ^ (m * d) := by
    have hqpow : (q n * q n ^ (d - 1)) ^ m = q n ^ (m * d) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega), ← pow_mul, mul_comm d m]
    dsimp [q] at hqpow ⊢
    rw [div_mul_eq_mul_div, mul_div_assoc, ← div_pow, mul_div_right_comm, hqpow]
  have hset_eq : {z : Fin (n - k n - m) → ℕ |
      ∑ j : Fin (n - k n - m), (z j : ℤ) = (k n : ℤ) - (m : ℤ) * (d : ℤ) - 1} =
      {z : Fin (n - k n - m) → ℕ |
        ∑ j : Fin (n - k n - m), (z j : ℤ) = (k n : ℤ) - (1 + (m : ℤ) * (d : ℤ))} := by
    ext z; simp only [Set.mem_ofPred_eq]; constructor <;> intro hz <;> linarith
  simp only [Nat.sub_zero, hk_nat1, hk_natm, ← truncGenFun_eq_natGenFun,
    ← nonnegGenFun_eq_natGenFun, hset_eq]
  rw [hI_eq, hchoose]
  dsimp only [R_const]
  rw [← hpd_ratio, mul_assoc (_ ^ m / (m ! : ℝ)) (_ / _ ^ m) (_ ^ m), hk_pow_split, mul_pow,
    ← pow_mul, mul_comm d m]
  dsimp only [q]
  simp only [div_pow, mul_pow]
  rw [hp0_split]
  field_simp [hden.ne', hpd0_ne, hp0_ne, hp1_ne, hG_ne, hGd_ne, hsqrt_ne,
    hbn.1.ne', hbdn.1.ne', hkn_ne, hsub_ne, hfac_ne]

/-- **Theorem 1.2(2), pointwise PMF convergence (`\label{Th_degrees}` item 2, Section 4.2)**:
if $d \ge 2$ and $k_n / n^{(d-1)/d} \to c$, then for every $m \in \mathbb{N}$,
$\mathbb{P}(\phi_{d+1}(T_n^{k_n}) = m) \to \mathrm{Poi}(\lambda)(\{m\})$ with
$\lambda = c^d \mu(d+1)\mu(1)^{d-1}/\mu(2)^d$. -/
theorem tendsto_condBGWMeasure_treePhi_eq
    {μ : Measure ℕ} {k : ℕ → ℕ} (hreg : SublinearLeafRegime μ k)
    (h2 : HasPosBinaryOffspring μ) {d : ℕ} (hd : 2 ≤ d) (m : ℕ) {c : ℝ}
    (hk_crit : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ)))
      atTop (𝓝 c)) :
    Tendsto (fun n ↦ (condBGWMeasure μ n (k n)).real {ω | treePhi (d + 1) ω = m}) atTop
      (𝓝 ((poissonMeasure
        (Real.toNNReal (c ^ d * (μ.real {d + 1} * μ.real {1} ^ (d - 1) / μ.real {2} ^ d)))).real
        {m})) := by
  have hk_succ : Tendsto
      (fun n ↦ (k n : ℝ) / (n : ℝ) ^ ((((d + 1 : ℕ) : ℝ) - 1) / ((d + 1 : ℕ) : ℝ)))
      atTop (𝓝 0) :=
    tendsto_o_succ_of_critical (by omega) hk_crit
  have hmax : Tendsto
      (fun n ↦ (condBGWMeasure μ n (k n)).real {ω | treeDegMax ω ≤ d + 1}) atTop (𝓝 1) :=
    tendsto_condBGWMeasure_treeDegMax_le hreg h2 (by omega) hk_succ
  have hjoint := tendsto_condBGWMeasure_treePhi_eq_and_treeDegMax_le hreg h2 hd m hk_crit
  have hnn := critical_rate_nonneg μ hk_crit
  have hpoi : (poissonMeasure
      (Real.toNNReal (c ^ d * (μ.real {d + 1} * μ.real {1} ^ (d - 1) / μ.real {2} ^ d)))).real
      {m} =
      Real.exp (-(c ^ d * (μ.real {d + 1} * μ.real {1} ^ (d - 1) / μ.real {2} ^ d))) *
        (c ^ d * (μ.real {d + 1} * μ.real {1} ^ (d - 1) / μ.real {2} ^ d)) ^ m /
          (m ! : ℝ) := by
    rw [poissonMeasure_real_singleton, Real.coe_toNNReal _ hnn]
  rw [hpoi]
  let A : Set BGWSpace := {ω | treePhi (d + 1) ω = m}
  let B : Set BGWSpace := {ω | treeDegMax ω ≤ d + 1}
  have hAB : A ∩ B = {ω | treePhi (d + 1) ω = m ∧ treeDegMax ω ≤ d + 1} := rfl
  have hmeasB : MeasurableSet B := measurable_treeDegMax measurableSet_Iic
  have hupper_lim : Tendsto (fun n ↦
      (condBGWMeasure μ n (k n)).real (A ∩ B) +
        (1 - (condBGWMeasure μ n (k n)).real B)) atTop
      (𝓝 (Real.exp (-(c ^ d * (μ.real {d + 1} * μ.real {1} ^ (d - 1) / μ.real {2} ^ d))) *
        (c ^ d * (μ.real {d + 1} * μ.real {1} ^ (d - 1) / μ.real {2} ^ d)) ^ m /
          (m ! : ℝ))) := by
    rw [hAB]
    dsimp only [B]
    simpa only [sub_self, add_zero] using
      hjoint.add ((tendsto_const_nhds (x := (1 : ℝ))).sub hmax)
  rw [← hAB] at hjoint
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hjoint hupper_lim
    ((eventually_condBGWMeasure_isProbabilityMeasure hreg h2).mono fun n _ ↦
      measureReal_mono Set.inter_subset_left (measure_ne_top _ _))
    ((eventually_condBGWMeasure_isProbabilityMeasure hreg h2).mono fun n hn ↦ ?_)
  have := hn
  have hsub : A ⊆ (A ∩ B) ∪ Bᶜ := fun ω hω ↦
    if hb : ω ∈ B then Or.inl ⟨hω, hb⟩ else Or.inr hb
  have hle : (condBGWMeasure μ n (k n)).real A ≤
      (condBGWMeasure μ n (k n)).real (A ∩ B) + (condBGWMeasure μ n (k n)).real Bᶜ :=
    (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_union_le (A ∩ B) Bᶜ)
  have hcompl : (condBGWMeasure μ n (k n)).real Bᶜ = 1 - (condBGWMeasure μ n (k n)).real B := by
    have huniv : (condBGWMeasure μ n (k n)).real Set.univ = 1 := by simp [Measure.real]
    rw [measureReal_compl (μ := condBGWMeasure μ n (k n)) hmeasB, huniv]
  linarith

/-- Canonical `ProbabilityMeasure` view of `Papers.arxiv_2607_14792.condBGWMeasure`, falling
back to a Dirac measure at the zero configuration on the finitely many indices where the
conditioning event has zero measure. -/
noncomputable def condBGWProbMeasure (μ : Measure ℕ) (n k : ℕ) :
    ProbabilityMeasure BGWSpace := by
  classical
  exact if _h : IsProbabilityMeasure (condBGWMeasure μ n k) then
    (condBGWMeasure μ n k).toProbabilityMeasure
  else
    (Measure.dirac (fun _ ↦ 0)).toProbabilityMeasure

/-- Definitional unfolding of `Papers.arxiv_2607_14792.condBGWProbMeasure`. -/
theorem condBGWProbMeasure_def (μ : Measure ℕ) (n k : ℕ) :
    condBGWProbMeasure μ n k =
      let _inst := Classical.propDecidable
      if _h : IsProbabilityMeasure (condBGWMeasure μ n k) then
        (condBGWMeasure μ n k).toProbabilityMeasure
      else
        (Measure.dirac (fun _ ↦ 0)).toProbabilityMeasure := by
  classical
  rfl

/-- When `condBGWMeasure μ n k` is a probability measure, `condBGWProbMeasure μ n k` coerces to
`condBGWMeasure μ n k`. -/
theorem condBGWProbMeasure_toMeasure_eq {μ : Measure ℕ} {n k : ℕ}
    (hprob : IsProbabilityMeasure (condBGWMeasure μ n k)) :
    (condBGWProbMeasure μ n k : Measure BGWSpace) = condBGWMeasure μ n k := by
  rw [condBGWProbMeasure_def]
  split_ifs
  rw [Measure.coe_toProbabilityMeasure]

/-- Under `SublinearLeafRegime μ k` and `HasPosBinaryOffspring μ`, `condBGWProbMeasure μ n (k n)`
eventually coerces to `condBGWMeasure μ n (k n)`. -/
theorem eventually_condBGWProbMeasure_toMeasure_eq {μ : Measure ℕ} {k : ℕ → ℕ}
    (hreg : SublinearLeafRegime μ k) (hbin : HasPosBinaryOffspring μ) :
    ∀ᶠ n in atTop,
      (condBGWProbMeasure μ n (k n) : Measure BGWSpace) = condBGWMeasure μ n (k n) :=
  (eventually_condBGWMeasure_isProbabilityMeasure hreg hbin).mono fun _ h ↦
    condBGWProbMeasure_toMeasure_eq h

/-- **Theorem 1.2(2), weak convergence in `ProbabilityMeasure ℕ` (`\label{Th_degrees}` item 2,
Section 4.2)**: for any sequence `P : ℕ → ProbabilityMeasure ℕ` eventually agreeing with the
law of $\phi_{d+1}$ under `condBGWMeasure μ n (k n)`, $P_n \to \mathrm{Poi}(\lambda)$ weakly in
`MeasureTheory.ProbabilityMeasure ℕ`. -/
theorem tendsto_map_treePhi_poissonMeasure_of_eventuallyEq
    {μ : Measure ℕ} {k : ℕ → ℕ} (hreg : SublinearLeafRegime μ k)
    (h2 : HasPosBinaryOffspring μ) {d : ℕ} (hd : 2 ≤ d) {c : ℝ}
    (hk_crit : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ)))
      atTop (𝓝 c))
    {P : ℕ → ProbabilityMeasure ℕ}
    (hP : ∀ᶠ n in atTop, (P n : Measure ℕ) = (condBGWMeasure μ n (k n)).map (treePhi (d + 1))) :
    Tendsto P atTop (𝓝 ((poissonMeasure
      (Real.toNNReal (c ^ d * (μ.real {d + 1} * μ.real {1} ^ (d - 1) / μ.real {2} ^ d)))
      ).toProbabilityMeasure)) := by
  let lam_nn : ℝ≥0 :=
    Real.toNNReal (c ^ d * (μ.real {d + 1} * μ.real {1} ^ (d - 1) / μ.real {2} ^ d))
  let ν : ProbabilityMeasure ℕ := (poissonMeasure lam_nn).toProbabilityMeasure
  let S : Set (Set ℕ) := {s : Set ℕ | s = ∅ ∨ ∃ m : ℕ, s = {m}}
  have hS : IsPiSystem S := by
    rintro _ (rfl | ⟨m₁, rfl⟩) _ (rfl | ⟨m₂, rfl⟩) ⟨x, hx1, hx2⟩
    · simp at hx1
    · simp at hx1
    · simp at hx2
    · simp only [Set.mem_singleton_iff] at hx1 hx2
      subst hx1; subst hx2; exact Or.inr ⟨x, by simp⟩
  have hmeas : ∀ s ∈ S, MeasurableSet s := by
    rintro _ (rfl | ⟨m, rfl⟩); exacts [MeasurableSet.empty, measurableSet_singleton m]
  have hnhds : ∀ (u : Set ℕ), IsOpen u → ∀ x ∈ u, ∃ s ∈ S, s ∈ 𝓝 x ∧ s ⊆ u := fun u _ x hx ↦
    ⟨{x}, Or.inr ⟨x, rfl⟩, (isOpen_discrete {x}).mem_nhds rfl, Set.singleton_subset_iff.mpr hx⟩
  refine hS.tendsto_probabilityMeasure_of_tendsto_of_mem hmeas hnhds fun s hs ↦ ?_
  rcases hs with rfl | ⟨m, rfl⟩
  · simp [ProbabilityMeasure.coeFn_empty]
  · have hpmf := tendsto_condBGWMeasure_treePhi_eq hreg h2 hd m hk_crit
    have hreal : Tendsto (fun n ↦ (P n : Measure ℕ).real {m}) atTop
        (𝓝 ((ν : Measure ℕ).real {m})) := by
      refine hpmf.congr' ?_
      filter_upwards [hP] with n hn
      rw [hn, Measure.real_def, Measure.real_def,
        Measure.map_apply (measurable_treePhi (d + 1)) (measurableSet_singleton m)]
      rfl
    simp only [ProbabilityMeasure.measureReal_eq_coe_coeFn] at hreal
    exact NNReal.tendsto_coe.mp hreal

/-- **Theorem 1.2(2), weak convergence of `(condBGWProbMeasure μ n (k n)).map (treePhi (d + 1))`
in `ProbabilityMeasure ℕ` (`\label{Th_degrees}` item 2, Section 4.2)**:
under $k_n / n^{(d-1)/d} \to c$, the pushforward law of $\phi_{d+1}(T_n^{k_n})$ converges weakly
in `MeasureTheory.ProbabilityMeasure ℕ` to $\mathrm{Poi}(c^d \mu(d+1)\mu(1)^{d-1}/\mu(2)^d)$. -/
theorem tendsto_condBGWMeasure_map_treePhi_poissonMeasure
    {μ : Measure ℕ} {k : ℕ → ℕ} (hreg : SublinearLeafRegime μ k)
    (h2 : HasPosBinaryOffspring μ) {d : ℕ} (hd : 2 ≤ d) {c : ℝ}
    (hk_crit : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ)))
      atTop (𝓝 c)) :
    Tendsto (fun n ↦ (condBGWProbMeasure μ n (k n)).map (treePhi (d + 1))) atTop
      (𝓝 ((poissonMeasure
        (Real.toNNReal (c ^ d * (μ.real {d + 1} * μ.real {1} ^ (d - 1) / μ.real {2} ^ d)))
        ).toProbabilityMeasure)) :=
  tendsto_map_treePhi_poissonMeasure_of_eventuallyEq hreg h2 hd hk_crit
    ((eventually_condBGWProbMeasure_toMeasure_eq hreg h2).mono fun n hn ↦ by
      rw [ProbabilityMeasure.toMeasure_map, hn])

end CriticalPoisson

end Papers.arxiv_2607_14792
