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

public import Papers.arxiv_2607_14792.SaddleLogCoeffs

/-!
# Critical, Subcritical, and Moment Saddlepoint Ratio Asymptotics

Formalizes the final saddlepoint ratio asymptotics used in Sections 4.1.3, 4.2, and 4.3 of
`arXiv:2607.14792v1`: the critical ratio limit (`\eqref{eqWd-W-Gd-G}`, `\eqref{eqdegRm}`), the
subcritical ratio limit, the first-order equivalent $b_n \sim \frac{p(0)}{p(1)} \frac{k_n}{n}$,
and the factorial and second-moment saddlepoint prefactor limits (`\eqref{eqesp_r}`,
`\eqref{espcarré}`).

## Main declarations

- `Papers.arxiv_2607_14792.tendsto_saddlepoint_ratio_critical`,
  `Papers.arxiv_2607_14792.tendsto_saddlepoint_ratio_subcritical`: critical and subcritical
  limits of $(G_d(b_{d,n})/p_d(0))^{n-k_n-m}/(G(b_n)/p(0))^{n-k_n} \cdot
  (b_n^{k_n-1}/b_{d,n}^{k_n-1-md}) / (c_1 q_n)^{md}$.
- `Papers.arxiv_2607_14792.tendsto_saddlepoint_div_q_mul_ratio`,
  `Papers.arxiv_2607_14792.tendsto_saddlepoint_div_k_div_n_ratio`: first-order asymptotic
  $b_n \sim \frac{p(0)}{p(1)} \frac{k_n}{n}$ (`\eqref{eqb_n1}`).
- `Papers.arxiv_2607_14792.tendsto_saddlepoint_shift_factor`,
  `Papers.arxiv_2607_14792.tendsto_saddlepoint_moment_factor`,
  `Papers.arxiv_2607_14792.tendsto_saddlepoint_second_moment_ratio`: moment and variance
  saddlepoint limits for Sections 4.2 and 4.3.

## Source correspondence

- `main.tex` (`arXiv:2607.14792v1`): Sections 4.1.3, 4.2, 4.3
  (`\eqref{eqWd-W-Gd-G}`, `\eqref{eqb_n1}`, `\eqref{eqdegRm}`, `\eqref{eqesp_r}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_14792

open MeasureTheory ProbabilityTheory Filter Topology Finset Asymptotics
open scoped Nat

/-! ### 1. Critical, subcritical, and moment saddlepoint asymptotics -/

section SaddlepointRatioLimits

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

/-- Critical and subcritical ratio limit (`\eqref{eqWd-W-Gd-G}` and `\eqref{eqdegRm}`,
`main.tex` lines 616, 626, 676) for general fixed $m \in \mathbb{N}$ when
$k_n / n^{(d-1)/d} \to c$ ($c \ge 0$, including $c = 0$ when $k_n = o(n^{(d-1)/d})$). -/
theorem tendsto_saddlepoint_ratio_critical {μ : Measure ℕ} {k : ℕ → ℕ}
    (hreg : SublinearLeafRegime μ k) (h2 : HasPosBinaryOffspring μ)
    {d : ℕ} (hd : 2 ≤ d) (m : ℕ) {c : ℝ}
    (hk_crit : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ))) atTop (𝓝 c))
    {b b_d : ℕ → ℝ}
    (hb : ∀ᶠ n in atTop, b n ∈ Set.Ico 0 1)
    (hbd : ∀ᶠ n in atTop, b_d n ∈ Set.Icc 0 1)
    (heq : ∀ᶠ n in atTop, nonnegTiltRatio μ (b n) = (k n : ℝ) / ((n - k n : ℕ) : ℝ))
    (heqd : ∀ᶠ n in atTop, truncTiltRatio μ d (b_d n) = (k n : ℝ) / ((n - k n : ℕ) : ℝ)) :
    Tendsto (fun n ↦ ((truncGenFun μ d (b_d n) / (truncStepLaw μ d).real {0}) ^ (n - k n - m) /
        (nonnegGenFun μ (b n) / (nonnegStepLaw μ).real {0}) ^ (n - k n)) *
      (b n ^ (k n - 1) / b_d n ^ (k n - 1 - m * d)) /
      (((nonnegStepLaw μ).real {0} / (nonnegStepLaw μ).real {1}) *
        ((k n : ℝ) / ((n - k n : ℕ) : ℝ))) ^ (m * d))
      atTop
      (𝓝 (Real.exp (-c ^ d * ((nonnegStepLaw μ).real {0} ^ (d - 1) * (nonnegStepLaw μ).real {d} /
          ((nonnegStepLaw μ).real {1}) ^ d)))) := by
  have := hreg.isProb
  have h0 := hreg.measure_real_zero_lt_one
  have h1' := hreg.one_pos
  have h2' : 0 < μ.real {2} := by simpa using h2
  let q : ℕ → ℝ := fun n ↦ (k n : ℝ) / ((n - k n : ℕ) : ℝ)
  have hq : Tendsto q atTop (𝓝 0) := hreg.tendsto_k_div_sub_k
  have hb0 := tendsto_of_nonnegTiltRatio_eq μ h0 h1' h2' hb heq hq
  have hq_pos : ∀ᶠ n in atTop, 0 < q n := by
    filter_upwards [hreg.eventually_one_le_k, hreg.eventually_two_mul_k_le_n] with n hk1 hk2
    dsimp [q]; exact div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
  have hlog := exists_log_genFun_polyExpansion_comparison μ h0 h1' h2' hd hb hbd heq heqd hq
  have hsad := exists_log_saddlepoint_div_polyExpansion_comparison μ h0 h1' h2' hd hb hbd heq
    heqd hq (hq_pos.mono fun _ h ↦ h.ne')
  let p := fun i : ℕ ↦ (nonnegStepLaw μ).real {i}
  let pd0 := (truncStepLaw μ d).real {0}
  let c1 := nonnegSaddleCoeff μ 1
  have hp0_pos : 0 < p 0 := by
    dsimp [p]; rw [nonnegStepLaw_real_singleton]; exact div_pos h1' (sub_pos.mpr h0)
  have hpd0_pos : 0 < pd0 := by
    dsimp [pd0]; simp only [truncStepLaw_real_singleton, show 0 < d by omega, ↓reduceIte, zero_add]
    exact div_pos h1' (trunc_sum_pos h1' d (by omega))
  have hc1_pos : 0 < c1 := by
    dsimp [c1]; rw [nonnegSaddleCoeff_one_eq μ h0 h2', nonnegStepLaw_real_singleton,
      nonnegStepLaw_real_singleton]
    exact div_pos (div_pos h1' (sub_pos.mpr h0)) (div_pos h2' (sub_pos.mpr h0))
  have hkq_lim : Tendsto (fun n ↦ (k n : ℝ) * q n ^ (d - 1)) atTop (𝓝 (c ^ d)) := by
    have hfrac : Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n - k n : ℕ) : ℝ)) ^ (d - 1)) atTop (𝓝 1) := by
      have hsub1 : Tendsto (fun n ↦ (1 - (k n : ℝ) / (n : ℝ))⁻¹) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds.sub hreg.sublinear).inv₀ (by norm_num : (1 - (0 : ℝ)) ≠ 0)
      simpa using (hsub1.congr' (by
        filter_upwards [hreg.eventually_two_mul_k_le_n, eventually_ge_atTop 1] with n hk2 hn1
        rw [Nat.cast_sub (by omega)]; field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0),
          Nat.cast_ne_zero.mpr (by omega : n - k n ≠ 0)])).pow (d - 1)
    have hprod := (hk_crit.pow d).mul hfrac
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [hreg.eventually_two_mul_k_le_n, eventually_ge_atTop 1] with n hk2 hn1
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrpow : ((n : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ))) ^ d = (n : ℝ) ^ (d - 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnpos.le,
        div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega)),
        show (d : ℝ) - 1 = ((d - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega), Nat.cast_one],
        Real.rpow_natCast]
    calc ((k n : ℝ) / (n : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ))) ^ d *
          ((n : ℝ) / ((n - k n : ℕ) : ℝ)) ^ (d - 1)
        = ((k n : ℝ) ^ d / (n : ℝ) ^ (d - 1)) *
            ((n : ℝ) ^ (d - 1) / ((n - k n : ℕ) : ℝ) ^ (d - 1)) := by rw [div_pow, hrpow, div_pow]
      _ = (k n : ℝ) ^ d / ((n - k n : ℕ) : ℝ) ^ (d - 1) :=
          div_mul_div_cancel₀ (pow_ne_zero _ hnpos.ne')
      _ = (k n : ℝ) * q n ^ (d - 1) := by
          have hkd : (k n : ℝ) ^ d = (k n : ℝ) * (k n : ℝ) ^ (d - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ d)]
          dsimp [q]; rw [div_pow, hkd]; ring
  have hkq_isBigO := hkq_lim.isBigO_one ℝ
  let remL : ℕ → ℝ := fun n ↦ (Real.log (truncGenFun μ d (b_d n) / pd0) -
      ∑ i ∈ Finset.range (d + 1), truncLogGenCoeff μ d i * q n ^ i) -
    (Real.log (nonnegGenFun μ (b n) / p 0) -
      ∑ i ∈ Finset.range (d + 1), nonnegLogGenCoeff μ i * q n ^ i)
  let remB : ℕ → ℝ := fun n ↦ (Real.log (b_d n / (c1 * q n)) -
      ∑ i ∈ Finset.range d, truncLogSaddleCoeff μ d i * q n ^ i) - (Real.log (b n / (c1 * q n)) -
      ∑ i ∈ Finset.range d, nonnegLogSaddleCoeff μ i * q n ^ i)
  have hremL_tendsto : Tendsto (fun n ↦ ((n - k n - m : ℕ) : ℝ) * remL n) atTop (𝓝 0) := by
    have hremL_o : remL =o[atTop] fun n ↦ q n ^ d := by
      refine ((hasPolyExpansion_iff _ _ _ _).mp (hlog.2.2.2.1.sub hlog.2.2.1)).congr'
        (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
      dsimp only [remL]; simp only [sub_mul, Finset.sum_sub_distrib]; ring
    have hcoeff_O : (fun n ↦ ((n - k n - m : ℕ) : ℝ) * q n ^ d) =O[atTop] (1 : ℕ → ℝ) := by
      refine IsBigO.trans ?_ hkq_isBigO
      rw [isBigO_iff]; refine ⟨1, ?_⟩
      filter_upwards [hq_pos,
        hreg.tendsto_sub_k_atTop.eventually (eventually_ge_atTop (m + 1))] with n hqn hsub
      have hsub_ne : ((n - k n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have heq_kq : ((n - k n : ℕ) : ℝ) * q n ^ d = (k n : ℝ) * q n ^ (d - 1) := by
        rw [show q n ^ d = q n * q n ^ (d - 1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)]]
        dsimp only [q]; field_simp [hsub_ne]
      simp only [Real.norm_eq_abs, abs_mul, one_mul,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n - k n - m)),
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n - k n)),
        abs_of_nonneg (pow_nonneg hqn.le _), ← heq_kq]
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le (α := ℝ).mpr (Nat.sub_le _ _)) (pow_nonneg hqn.le d)
    have ho1 : (fun n ↦ ((n - k n - m : ℕ) : ℝ) * remL n) =o[atTop] (1 : ℕ → ℝ) :=
      ((hcoeff_O.mul_isLittleO hremL_o).mul_isBigO
        (isBigO_refl (fun n ↦ (q n ^ d)⁻¹) atTop)).congr'
        (hq_pos.mono fun _ hqn ↦ by field_simp [pow_ne_zero d hqn.ne'])
        (hq_pos.mono fun _ hqn ↦ by field_simp [pow_ne_zero d hqn.ne'])
    simpa using (isLittleO_iff_tendsto fun _ h1 ↦ absurd h1 one_ne_zero).mp ho1
  have hremB_tendsto : Tendsto (fun n ↦ ((k n - 1 - m * d : ℕ) : ℝ) * remB n) atTop (𝓝 0) := by
    have hremB_o : remB =o[atTop] fun n ↦ q n ^ (d - 1) := by
      refine ((hasPolyExpansion_iff _ _ _ _).mp (hsad.2.2.2.1.sub hsad.2.2.1)).congr'
        (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
      dsimp only [remB]; rw [show d - 1 + 1 = d by omega]
      simp only [sub_mul, Finset.sum_sub_distrib]
      have halg : ∀ a b c' d' : ℝ, (a - b) - (c' - d') = (a - c') - (b - d') :=
        fun _ _ _ _ ↦ by ring
      exact halg _ _ _ _
    have hcoeff_O :
        (fun n ↦ ((k n - 1 - m * d : ℕ) : ℝ) * q n ^ (d - 1)) =O[atTop] (1 : ℕ → ℝ) := by
      refine IsBigO.trans ?_ hkq_isBigO
      rw [isBigO_iff]; refine ⟨1, ?_⟩
      filter_upwards [hq_pos] with n hqn
      simp only [Real.norm_eq_abs, abs_mul, one_mul,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (k n - 1 - m * d)),
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (k n)),
        abs_of_nonneg (pow_nonneg hqn.le (d - 1))]
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le (α := ℝ).mpr (by omega : k n - 1 - m * d ≤ k n)) (pow_nonneg hqn.le (d - 1))
    have ho1 : (fun n ↦ ((k n - 1 - m * d : ℕ) : ℝ) * remB n) =o[atTop] (1 : ℕ → ℝ) :=
      ((hcoeff_O.mul_isLittleO hremB_o).mul_isBigO
        (isBigO_refl (fun n ↦ (q n ^ (d - 1))⁻¹) atTop)).congr'
        (hq_pos.mono fun _ hqn ↦ by field_simp [pow_ne_zero (d - 1) hqn.ne'])
        (hq_pos.mono fun _ hqn ↦ by field_simp [pow_ne_zero (d - 1) hqn.ne'])
    simpa using (isLittleO_iff_tendsto fun _ h1 ↦ absurd h1 one_ne_zero).mp ho1
  let C0 : ℝ := p 0 ^ (d - 1) * p d / p 1 ^ d
  have hcancel_tendsto : Tendsto (fun n ↦ C0 * (((d : ℝ) - 1) * ((n - k n - m : ℕ) : ℝ) * q n -
        (d : ℝ) * ((k n - 1 - m * d : ℕ) : ℝ)) * q n ^ (d - 1))
      atTop (𝓝 (-c ^ d * C0)) := by
    have hqd0 : Tendsto (fun n ↦ q n ^ (d - 1)) atTop (𝓝 0) := by
      simpa [zero_pow (by omega : d - 1 ≠ 0)] using hq.pow (d - 1)
    have hconst_err : Tendsto (fun n ↦
        ((d : ℝ) * (1 + ((m * d : ℕ) : ℝ)) - ((d : ℝ) - 1) * (m : ℝ) * q n) * q n ^ (d - 1))
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.sub (tendsto_const_nhds.mul hq)).mul hqd0
    have hlim0 : Tendsto (fun n ↦ -((k n : ℝ) * q n ^ (d - 1)) +
          ((d : ℝ) * (1 + ((m * d : ℕ) : ℝ)) - ((d : ℝ) - 1) * (m : ℝ) * q n) * q n ^ (d - 1))
        atTop (𝓝 (-c ^ d)) := by
      rw [← add_zero (-c ^ d)]; exact hkq_lim.neg.add hconst_err
    have hbrack : Tendsto (fun n ↦ (((d : ℝ) - 1) * ((n - k n - m : ℕ) : ℝ) * q n -
          (d : ℝ) * ((k n - 1 - m * d : ℕ) : ℝ)) * q n ^ (d - 1))
        atTop (𝓝 (-c ^ d)) := by
      refine hlim0.congr' ?_
      filter_upwards [hreg.tendsto_sub_k_atTop.eventually (eventually_ge_atTop (m + 1)),
        hreg.tendsto_atTop.eventually (eventually_ge_atTop (m * d + 1))] with n hsub hk_ge
      have hsub_ne : ((n - k n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      generalize q n ^ (d - 1) = Q
      dsimp only [q]; field_simp [hsub_ne]
      simp only [Nat.cast_sub (by omega : m ≤ n - k n), Nat.cast_sub (by omega : m * d ≤ k n - 1)]
      simp only [Nat.cast_sub (by omega : k n ≤ n),
        Nat.cast_sub (by omega : 1 ≤ k n), Nat.cast_one]
      ring
    simpa [mul_assoc, mul_comm C0] using hbrack.const_mul C0
  have hm1_tendsto : Tendsto (fun n ↦ (m : ℝ) * Real.log (nonnegGenFun μ (b n) / p 0))
      atTop (𝓝 0) := by
    have hcont : ContinuousAt (fun x ↦ nonnegGenFun μ x / p 0) 0 :=
      (analyticOnNhd_nonnegGenFun μ h0 0 (by simp)).continuousAt.div_const (p 0)
    have hG0 : nonnegGenFun μ 0 / p 0 = 1 := by
      dsimp [p]; rw [nonnegGenFun_zero, nonnegStepLaw_real_singleton]
      exact div_self (div_pos h1' (sub_pos.mpr h0)).ne'
    have hlim : Tendsto (fun n ↦ nonnegGenFun μ (b n) / p 0) atTop (𝓝 1) := by
      simpa [Function.comp_def, hG0] using hcont.tendsto.comp hb0
    simpa using (hlim.log one_ne_zero).const_mul (m : ℝ)
  have hm2_tendsto : Tendsto (fun n ↦ ((m * d : ℕ) : ℝ) * Real.log (b n / (c1 * q n)))
      atTop (𝓝 0) := by
    simpa using (hsad.2.2.1.tendsto_zero hq hsad.1).const_mul ((m * d : ℕ) : ℝ)
  let E : ℕ → ℝ := fun n ↦ ((truncGenFun μ d (b_d n) / pd0) ^ (n - k n - m) /
      (nonnegGenFun μ (b n) / p 0) ^ (n - k n)) *
    (b n ^ (k n - 1) / b_d n ^ (k n - 1 - m * d)) / (c1 * q n) ^ (m * d)
  have hlogE_tendsto : Tendsto (fun n ↦ Real.log (E n)) atTop (𝓝 (-c ^ d * C0)) := by
    have hsum := (((hcancel_tendsto.add hremL_tendsto).sub hremB_tendsto).sub hm1_tendsto).add
      hm2_tendsto
    simp only [add_zero, sub_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [hb, hbd, heq, heqd, hq_pos,
      hreg.tendsto_sub_k_atTop.eventually (eventually_ge_atTop (m + 1)),
      hreg.tendsto_atTop.eventually (eventually_ge_atTop (m * d + 1))] with
      n hbn hbdn heqn heqdn hqn hsub hk_ge
    have hb_pos : 0 < b n := by
      rw [eq_mul_nonnegInvTilt_of_nonnegTiltRatio_eq μ h0 h1' h2' hbn.1 hbn.2 heqn]
      exact mul_pos hqn (nonnegInvTilt_pos μ h0 h1' h2' hbn.1 hbn.2)
    have hbd_pos : 0 < b_d n := by
      rw [eq_mul_truncInvTilt_of_truncTiltRatio_eq μ hd h1' h2' hbdn.1 heqdn]
      exact mul_pos hqn (truncInvTilt_pos μ hd h1' h2' hbdn.1)
    have hF_pos : 0 < nonnegGenFun μ (b n) / p 0 :=
      div_pos (nonnegGenFun_pos μ h0 h1' hbn.1 hbn.2.le) hp0_pos
    have hFd_pos : 0 < truncGenFun μ d (b_d n) / pd0 :=
      div_pos (truncGenFun_pos μ (by omega) h1' hbdn.1) hpd0_pos
    have hcq_pos : 0 < c1 * q n := mul_pos hc1_pos hqn
    have hcastN : ((n - k n : ℕ) : ℝ) = ((n - k n - m : ℕ) : ℝ) + (m : ℝ) := by
      exact_mod_cast (show n - k n = (n - k n - m) + m by omega)
    have hcastK : ((k n - 1 : ℕ) : ℝ) = ((k n - 1 - m * d : ℕ) : ℝ) + ((m * d : ℕ) : ℝ) := by
      exact_mod_cast (show k n - 1 = (k n - 1 - m * d) + m * d by omega)
    have hpow_split : (b n ^ (k n - 1) / b_d n ^ (k n - 1 - m * d)) / (c1 * q n) ^ (m * d) =
        (b n / (c1 * q n)) ^ (k n - 1) / (b_d n / (c1 * q n)) ^ (k n - 1 - m * d) := by
      have hcq_pow : (c1 * q n) ^ (k n - 1) =
          (c1 * q n) ^ (k n - 1 - m * d) * (c1 * q n) ^ (m * d) := by
        rw [← pow_add, show (k n - 1 - m * d) + m * d = k n - 1 by omega]
      rw [div_pow, div_pow, div_div_div_eq, hcq_pow]
      field_simp [pow_ne_zero _ hbd_pos.ne', pow_ne_zero _ hcq_pos.ne']
    have hE_eq : E n = ((truncGenFun μ d (b_d n) / pd0) ^ (n - k n - m) /
        (nonnegGenFun μ (b n) / p 0) ^ (n - k n)) *
        ((b n / (c1 * q n)) ^ (k n - 1) / (b_d n / (c1 * q n)) ^ (k n - 1 - m * d)) := by
      dsimp only [E]; rw [mul_div_assoc, hpow_split]
    have hcancel := log_saddlepoint_cancellation μ h0 h1' h2' hd
      ((n - k n - m : ℕ) : ℝ) ((k n - 1 - m * d : ℕ) : ℝ) (q n)
    have hsub_ne : ((n - k n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hE_eq, Real.log_mul (div_pos (pow_pos hFd_pos _) (pow_pos hF_pos _)).ne'
        (div_pos (pow_pos (div_pos hb_pos hcq_pos) _) (pow_pos (div_pos hbd_pos hcq_pos) _)).ne',
      Real.log_div (pow_pos hFd_pos _).ne' (pow_pos hF_pos _).ne',
      Real.log_div (pow_pos (div_pos hb_pos hcq_pos) _).ne'
        (pow_pos (div_pos hbd_pos hcq_pos) _).ne',
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, hcastN, hcastK]
    dsimp only [remL, remB, C0, q, p] at hcancel ⊢
    rw [div_eq_mul_inv, mul_pow] at hcancel
    field_simp [hsub_ne] at hcancel ⊢
    simp only [one_div] at hcancel
    linear_combination -hcancel
  refine ((Real.continuous_exp.tendsto (-c ^ d * C0)).comp hlogE_tendsto).congr' ?_
  filter_upwards [hb, hbd, heq, heqd, hq_pos] with n hbn hbdn heqn heqdn hqn
  have hb_pos : 0 < b n := by
    rw [eq_mul_nonnegInvTilt_of_nonnegTiltRatio_eq μ h0 h1' h2' hbn.1 hbn.2 heqn]
    exact mul_pos hqn (nonnegInvTilt_pos μ h0 h1' h2' hbn.1 hbn.2)
  have hbd_pos : 0 < b_d n := by
    rw [eq_mul_truncInvTilt_of_truncTiltRatio_eq μ hd h1' h2' hbdn.1 heqdn]
    exact mul_pos hqn (truncInvTilt_pos μ hd h1' h2' hbdn.1)
  have hE_pos : 0 < E n := div_pos (mul_pos
    (div_pos (pow_pos (div_pos (truncGenFun_pos μ (by omega) h1' hbdn.1) hpd0_pos) _)
      (pow_pos (div_pos (nonnegGenFun_pos μ h0 h1' hbn.1 hbn.2.le) hp0_pos) _))
    (div_pos (pow_pos hb_pos _) (pow_pos hbd_pos _))) (pow_pos (mul_pos hc1_pos hqn) _)
  have hlog_eq := Real.exp_log hE_pos
  dsimp only [Function.comp_def, E, pd0, p, c1, q] at hlog_eq ⊢
  rw [nonnegSaddleCoeff_one_eq μ h0 h2'] at hlog_eq ⊢
  exact hlog_eq

/-- Subcritical saddlepoint ratio limit (`\eqref{eqWd-W-Gd-G}`, `main.tex` line 626) when
$k_n = o(n^{(d-1)/d})$. -/
theorem tendsto_saddlepoint_ratio_subcritical {μ : Measure ℕ} {k : ℕ → ℕ}
    (hreg : SublinearLeafRegime μ k) (h2 : HasPosBinaryOffspring μ)
    {d : ℕ} (hd : 2 ≤ d)
    (hk_sub : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ))) atTop (𝓝 0))
    {b b_d : ℕ → ℝ}
    (hb : ∀ᶠ n in atTop, b n ∈ Set.Ico 0 1)
    (hbd : ∀ᶠ n in atTop, b_d n ∈ Set.Icc 0 1)
    (heq : ∀ᶠ n in atTop, nonnegTiltRatio μ (b n) = (k n : ℝ) / ((n - k n : ℕ) : ℝ))
    (heqd : ∀ᶠ n in atTop, truncTiltRatio μ d (b_d n) = (k n : ℝ) / ((n - k n : ℕ) : ℝ)) :
    Tendsto (fun n ↦ ((truncGenFun μ d (b_d n) / (truncStepLaw μ d).real {0}) ^ (n - k n) /
        (nonnegGenFun μ (b n) / (nonnegStepLaw μ).real {0}) ^ (n - k n)) *
      (b n ^ (k n - 1) / b_d n ^ (k n - 1)))
      atTop (𝓝 1) := by
  have hcrit := tendsto_saddlepoint_ratio_critical hreg h2 hd 0 hk_sub hb hbd heq heqd
  simpa [zero_pow (by omega : d ≠ 0)] using hcrit

/-- First-order saddlepoint equivalent $b_n / (c_1 q_n) \to 1$ (`\eqref{eqb_n1}`). -/
theorem tendsto_saddlepoint_div_q_mul_ratio {μ : Measure ℕ} {k : ℕ → ℕ}
    (hreg : SublinearLeafRegime μ k) (h2 : HasPosBinaryOffspring μ)
    {b : ℕ → ℝ} (hb : ∀ᶠ n in atTop, b n ∈ Set.Ico 0 1)
    (heq : ∀ᶠ n in atTop, nonnegTiltRatio μ (b n) = (k n : ℝ) / ((n - k n : ℕ) : ℝ)) :
    Tendsto (fun n ↦ b n / (((nonnegStepLaw μ).real {0} / (nonnegStepLaw μ).real {1}) *
        ((k n : ℝ) / ((n - k n : ℕ) : ℝ)))) atTop (𝓝 1) := by
  have := hreg.isProb
  have h0 := hreg.measure_real_zero_lt_one
  have h1 := hreg.one_pos
  have h2' : 0 < μ.real {2} := by simpa using h2
  let q : ℕ → ℝ := fun n ↦ (k n : ℝ) / ((n - k n : ℕ) : ℝ)
  have hb0 := tendsto_of_nonnegTiltRatio_eq μ h0 h1 h2' hb heq hreg.tendsto_k_div_sub_k
  let c1 := (nonnegStepLaw μ).real {0} / (nonnegStepLaw μ).real {1}
  have hc1_pos : 0 < c1 := by
    dsimp [c1]; simp only [nonnegStepLaw_real_singleton]
    exact div_pos (div_pos h1 (sub_pos.mpr h0)) (div_pos h2' (sub_pos.mpr h0))
  have hinv0 : nonnegInvTilt μ 0 = c1 := by
    dsimp [c1]; rw [nonnegInvTilt_zero μ h0 h2'.ne', nonnegStepLaw_real_singleton,
      nonnegStepLaw_real_singleton]; field_simp [(sub_pos.mpr h0).ne']
  have hlim : Tendsto (fun n ↦ nonnegInvTilt μ (b n) / c1) atTop (𝓝 1) := by
    simpa [Function.comp_def, hinv0, div_self hc1_pos.ne'] using
      ((analyticAt_nonnegInvTilt_zero μ h0 h2').continuousAt.tendsto.comp hb0).div_const c1
  refine hlim.congr' ?_
  filter_upwards [hb, heq, hreg.eventually_one_le_k, hreg.eventually_two_mul_k_le_n] with
    n hbn hqn hk1 hk2
  have hq_pos : 0 < q n := by
    dsimp [q]; exact div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
  have hsub_ne : ((n - k n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  nth_rw 2 [eq_mul_nonnegInvTilt_of_nonnegTiltRatio_eq μ h0 h1 h2' hbn.1 hbn.2 hqn]
  dsimp only [c1, q]; field_simp [hq_pos.ne', hc1_pos.ne', hsub_ne]

/-- First-order saddlepoint equivalent $b_n / ((k_n / n)(p(0)/p(1))) \to 1$ (`\eqref{eqb_n1}`). -/
theorem tendsto_saddlepoint_div_k_div_n_ratio {μ : Measure ℕ} {k : ℕ → ℕ}
    (hreg : SublinearLeafRegime μ k) (h2 : HasPosBinaryOffspring μ)
    {b : ℕ → ℝ} (hb : ∀ᶠ n in atTop, b n ∈ Set.Ico 0 1)
    (heq : ∀ᶠ n in atTop, nonnegTiltRatio μ (b n) = (k n : ℝ) / ((n - k n : ℕ) : ℝ)) :
    Tendsto (fun n ↦ b n / (((nonnegStepLaw μ).real {0} / (nonnegStepLaw μ).real {1}) *
        ((k n : ℝ) / (n : ℝ)))) atTop (𝓝 1) := by
  have hq_lim := tendsto_saddlepoint_div_q_mul_ratio hreg h2 hb heq
  have hfrac : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n - k n : ℕ) : ℝ)) atTop (𝓝 1) := by
    have hsub1 : Tendsto (fun n : ℕ ↦ (1 - (k n : ℝ) / (n : ℝ))⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds.sub hreg.sublinear).inv₀ (by norm_num : (1 - (0 : ℝ)) ≠ 0)
    refine hsub1.congr' ?_
    filter_upwards [hreg.eventually_two_mul_k_le_n, eventually_ge_atTop 1] with n hk2 hn1
    rw [Nat.cast_sub (by omega)]; field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0),
      Nat.cast_ne_zero.mpr (by omega : n - k n ≠ 0)]
  simpa using (hq_lim.mul hfrac).congr' (by
    filter_upwards [hreg.eventually_one_le_k, hreg.eventually_two_mul_k_le_n] with n hk1 hk2
    field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0),
      Nat.cast_ne_zero.mpr (by omega : k n ≠ 0),
      Nat.cast_ne_zero.mpr (by omega : n - k n ≠ 0)])

/-- Saddlepoint shift-factor asymptotic $(b_n^{rd} / G(b_n)^r) (n / k_n)^{rd} \to
(p(0)^{d-1} / p(1)^d)^r$ used in Sections 4.2 and 4.3 (`\eqref{eqesp_r}`). -/
theorem tendsto_saddlepoint_shift_factor {μ : Measure ℕ} {k : ℕ → ℕ}
    (hreg : SublinearLeafRegime μ k) (h2 : HasPosBinaryOffspring μ)
    {d : ℕ} (hd : 1 ≤ d) (r : ℕ) {b : ℕ → ℝ}
    (hb : ∀ᶠ n in atTop, b n ∈ Set.Ico 0 1)
    (heq : ∀ᶠ n in atTop, nonnegTiltRatio μ (b n) = (k n : ℝ) / ((n - k n : ℕ) : ℝ)) :
    Tendsto (fun n ↦ (b n ^ (r * d) / nonnegGenFun μ (b n) ^ r) * ((n : ℝ) / (k n : ℝ)) ^ (r * d))
      atTop
      (𝓝 (((nonnegStepLaw μ).real {0} ^ (d - 1) / (nonnegStepLaw μ).real {1} ^ d) ^ r)) := by
  have := hreg.isProb
  have h0 := hreg.measure_real_zero_lt_one
  have h1 := hreg.one_pos
  have h2' : 0 < μ.real {2} := by simpa using h2
  have hb0 := tendsto_of_nonnegTiltRatio_eq μ h0 h1 h2' hb heq hreg.tendsto_k_div_sub_k
  let p0 := (nonnegStepLaw μ).real {0}; let p1 := (nonnegStepLaw μ).real {1}
  have hp0_pos : 0 < p0 := by
    dsimp [p0]; rw [nonnegStepLaw_real_singleton]; exact div_pos h1 (sub_pos.mpr h0)
  have hp1_pos : 0 < p1 := by
    dsimp [p1]; rw [nonnegStepLaw_real_singleton]; exact div_pos h2' (sub_pos.mpr h0)
  have hG_lim : Tendsto (fun n ↦ p0 / nonnegGenFun μ (b n)) atTop (𝓝 1) := by
    have hG0 : nonnegGenFun μ 0 = p0 := by
      dsimp [p0]; rw [nonnegGenFun_zero, nonnegStepLaw_real_singleton]
    have hlim : Tendsto (fun n ↦ nonnegGenFun μ (b n)) atTop (𝓝 p0) := by
      simpa [Function.comp_def, hG0] using
        ((analyticOnNhd_nonnegGenFun μ h0 0 (by simp)).continuousAt.tendsto).comp hb0
    have hdiv : Tendsto (fun n ↦ p0 / nonnegGenFun μ (b n)) atTop (𝓝 (p0 / p0)) :=
      Tendsto.div tendsto_const_nhds hlim hp0_pos.ne'
    rwa [div_self hp0_pos.ne'] at hdiv
  have hprod := (((tendsto_saddlepoint_div_k_div_n_ratio hreg h2 hb heq).pow (r * d)).mul
    (hG_lim.pow r)).mul_const ((p0 ^ (d - 1) / p1 ^ d) ^ r)
  simp only [one_pow, one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [hb, hreg.eventually_one_le_k, hreg.eventually_two_mul_k_le_n] with n hbn hk1 hk2
  dsimp only [p0, p1]
  rw [div_pow, div_pow, div_pow, mul_pow, div_pow, div_pow, div_pow, ← pow_mul, ← pow_mul,
    mul_comm d r]
  field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0),
    Nat.cast_ne_zero.mpr (by omega : k n ≠ 0),
    (nonnegGenFun_pos μ h0 h1 hbn.1 hbn.2.le).ne', hp0_pos.ne', hp1_pos.ne']
  have hp0_eq : (nonnegStepLaw μ).real {0} ^ r * (nonnegStepLaw μ).real {0} ^ ((d - 1) * r) =
      (nonnegStepLaw μ).real {0} ^ (r * d) := by
    rw [← pow_add, show r + (d - 1) * r = r * d by
      calc r + (d - 1) * r = (1 + (d - 1)) * r := by ring
        _ = d * r := by rw [Nat.add_sub_cancel' hd]
        _ = r * d := mul_comm d r]
  calc b n ^ (r * d) * (nonnegStepLaw μ).real {0} ^ r * (nonnegStepLaw μ).real {0} ^ ((d - 1) * r)
      = b n ^ (r * d) *
          ((nonnegStepLaw μ).real {0} ^ r * (nonnegStepLaw μ).real {0} ^ ((d - 1) * r)) := by ring
    _ = b n ^ (r * d) * (nonnegStepLaw μ).real {0} ^ (r * d) := by rw [hp0_eq]
    _ = _ := by ring

/-- Factorial moment prefactor asymptotic (`\eqref{eqesp_r}`, `main.tex` line 794) for
$r$-tuples of degree-$(d+1)$ vertices. -/
theorem tendsto_saddlepoint_moment_factor {μ : Measure ℕ} {k : ℕ → ℕ}
    (hreg : SublinearLeafRegime μ k) (h2 : HasPosBinaryOffspring μ)
    {d : ℕ} (hd : 1 ≤ d) (r : ℕ) {b : ℕ → ℝ}
    (hb : ∀ᶠ n in atTop, b n ∈ Set.Ico 0 1)
    (heq : ∀ᶠ n in atTop, nonnegTiltRatio μ (b n) = (k n : ℝ) / ((n - k n : ℕ) : ℝ)) :
    Tendsto (fun n ↦ (∏ j ∈ Finset.range r, ((n - k n - j : ℕ) : ℝ)) *
        (μ.real {d + 1} / (1 - μ.real {0})) ^ r * (b n ^ (r * d) / nonnegGenFun μ (b n) ^ r) *
        ((n : ℝ) ^ (r * (d - 1)) / (k n : ℝ) ^ (r * d)))
      atTop
      (𝓝 (((μ.real {1} ^ (d - 1) * μ.real {d + 1}) / μ.real {2} ^ d) ^ r)) := by
  have := hreg.isProb
  have h0 := hreg.measure_real_zero_lt_one
  have h2' : 0 < μ.real {2} := by simpa using h2
  have hfall : Tendsto (fun n ↦
      (∏ j ∈ Finset.range r, ((n - k n - j : ℕ) : ℝ)) / (n : ℝ) ^ r) atTop (𝓝 1) := by
    have hterm : ∀ j ∈ Finset.range r,
        Tendsto (fun n ↦ ((n - k n - j : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := fun j _ ↦ by
      have hj : Tendsto (fun n : ℕ ↦ (j : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
      have hlim1 : Tendsto (fun n : ℕ ↦ 1 - (k n : ℝ) / (n : ℝ) - (j : ℝ) / (n : ℝ))
          atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds.sub hreg.sublinear).sub hj
      refine hlim1.congr' ?_
      filter_upwards [hreg.tendsto_sub_k_atTop.eventually (eventually_ge_atTop (j + 1)),
        hreg.eventually_two_mul_k_le_n] with n hsub hk2
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]
    simpa [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range] using
      tendsto_finset_prod (Finset.range r) hterm
  have hconst_eq : (μ.real {d + 1} / (1 - μ.real {0})) ^ r *
      ((nonnegStepLaw μ).real {0} ^ (d - 1) / (nonnegStepLaw μ).real {1} ^ d) ^ r =
      ((μ.real {1} ^ (d - 1) * μ.real {d + 1}) / μ.real {2} ^ d) ^ r := by
    rw [← mul_pow]; congr 1
    simp only [nonnegStepLaw_real_singleton, div_pow]
    have hpow_sub : (1 - μ.real {0}) ^ d = (1 - μ.real {0}) ^ (d - 1) * (1 - μ.real {0}) := by
      rw [← pow_succ, Nat.sub_add_cancel hd]
    rw [hpow_sub]; field_simp [(sub_pos.mpr h0).ne', h2'.ne']
  have htot := (hfall.mul (tendsto_saddlepoint_shift_factor hreg h2 hd r hb heq)).mul_const
    ((μ.real {d + 1} / (1 - μ.real {0})) ^ r)
  rw [one_mul, mul_comm _ ((μ.real {d + 1} / (1 - μ.real {0})) ^ r), hconst_eq] at htot
  refine htot.congr' ?_
  filter_upwards [hreg.eventually_one_le_k, hreg.eventually_two_mul_k_le_n] with n hk1 hk2
  have hnpow : (n : ℝ) ^ (r * d) = (n : ℝ) ^ r * (n : ℝ) ^ (r * (d - 1)) := by
    rw [← pow_add, show r + r * (d - 1) = r * d by
      calc r + r * (d - 1) = r * (1 + (d - 1)) := by ring
        _ = r * d := by rw [Nat.add_sub_cancel' hd]]
  rw [div_pow, hnpow]
  field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0),
    Nat.cast_ne_zero.mpr (by omega : k n ≠ 0)]

/-- Second-moment saddlepoint cancellation ratio tending to $1$ (`main.tex` line 755). -/
theorem tendsto_saddlepoint_second_moment_ratio {μ : Measure ℕ} {k : ℕ → ℕ}
    (hreg : SublinearLeafRegime μ k) (h2 : HasPosBinaryOffspring μ)
    (d : ℕ) {b : ℕ → ℝ} (hb : ∀ᶠ n in atTop, b n ∈ Set.Ico 0 1)
    (heq : ∀ᶠ n in atTop, nonnegTiltRatio μ (b n) = (k n : ℝ) / ((n - k n : ℕ) : ℝ)) :
    Tendsto (fun n ↦ (((n - k n - 1 : ℕ) : ℝ) / ((n - k n : ℕ) : ℝ)) *
        ((nonnegGenFun μ (b n) ^ (n - k n - 2) / b n ^ (k n - 2 * d - 1)) *
          (nonnegGenFun μ (b n) ^ (n - k n) / b n ^ (k n - 1)) /
          (nonnegGenFun μ (b n) ^ (n - k n - 1) / b n ^ (k n - d - 1)) ^ 2))
      atTop (𝓝 1) := by
  have := hreg.isProb
  have h0 := hreg.measure_real_zero_lt_one
  have h1 := hreg.one_pos
  have h2' : 0 < μ.real {2} := by simpa using h2
  have hsub_lim : Tendsto (fun n ↦ ((n - k n - 1 : ℕ) : ℝ) / ((n - k n : ℕ) : ℝ)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ ↦ 1 - (((n - k n : ℕ) : ℝ))⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hreg.tendsto_sub_k_atTop))
    refine hinv.congr' ?_
    filter_upwards [hreg.tendsto_sub_k_atTop.eventually (eventually_ge_atTop 2)] with n hsub
    have hne : (n : ℝ) - (k n : ℝ) ≠ 0 := by
      rw [← Nat.cast_sub (by omega : k n ≤ n)]
      exact Nat.cast_ne_zero.mpr (by omega : n - k n ≠ 0)
    simp only [Nat.cast_sub (by omega : 1 ≤ n - k n), Nat.cast_sub (by omega : k n ≤ n),
      Nat.cast_one]
    field_simp [hne]
  refine hsub_lim.congr' ?_
  filter_upwards [hb, heq, hreg.tendsto_sub_k_atTop.eventually (eventually_ge_atTop 2),
    hreg.tendsto_atTop.eventually (eventually_ge_atTop (2 * d + 1))] with n hbn hqn hsub hk_ge
  have hq_pos : 0 < (k n : ℝ) / ((n - k n : ℕ) : ℝ) :=
    div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
  have hb_pos : 0 < b n := by
    rw [eq_mul_nonnegInvTilt_of_nonnegTiltRatio_eq μ h0 h1 h2' hbn.1 hbn.2 hqn]
    exact mul_pos hq_pos (nonnegInvTilt_pos μ h0 h1 h2' hbn.1 hbn.2)
  have hG_ne : nonnegGenFun μ (b n) ≠ 0 := (nonnegGenFun_pos μ h0 h1 hbn.1 hbn.2.le).ne'
  have hG_pow : nonnegGenFun μ (b n) ^ (n - k n - 2) * nonnegGenFun μ (b n) ^ (n - k n) =
      (nonnegGenFun μ (b n) ^ (n - k n - 1)) ^ 2 := by
    rw [← pow_add, ← pow_mul, show (n - k n - 2) + (n - k n) = (n - k n - 1) * 2 by omega]
  have hb_pow : b n ^ (k n - 2 * d - 1) * b n ^ (k n - 1) = (b n ^ (k n - d - 1)) ^ 2 := by
    rw [← pow_add, ← pow_mul, show (k n - 2 * d - 1) + (k n - 1) = (k n - d - 1) * 2 by omega]
  rw [div_pow, div_div_eq_mul_div, div_mul_div_comm, ← hG_pow, ← hb_pow]
  field_simp [pow_ne_zero _ hG_ne, pow_ne_zero _ hb_pos.ne']

end SaddlepointRatioLimits

end Papers.arxiv_2607_14792
