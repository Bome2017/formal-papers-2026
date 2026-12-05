module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Grieshop, "On the Failure of
   Step-Response Tests to Certify Admissibility of Spectral Averaging Operators",
   arXiv:2602.20185 (v1), https://arxiv.org/abs/2602.20185. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_20185.Characterization

/-!
# Near-Nyquist Blind Spot and Witness Counterexample (`arXiv:2602.20185v1`)

Closed-form impulse responses and exact negative masses at the near-Nyquist cutoff $K = N / 2 - 1$
on even grids $\mathbb{Z}_N$, certified binary violations for even $N \ge 4$, Hilbert-space
projector/reflection decompositions $T_{\mathrm{sharp}} = I - \Pi_{\mathrm{Nyq}}$ and
$T_{\mathrm{signed}} = I - 2\Pi_{\mathrm{Nyq}}$, step-test cloaking when $4 \mid N$, the flagship
$N = 2048, K = 1023$ benchmark, and the $\mathbb{Z}_4$ single-witness counterexample.

## Main declarations

* `Papers.arxiv_2602_20185.sharpKernel_nyquist_sub_one`,
  `Papers.arxiv_2602_20185.signedKernel_nyquist_sub_one`,
  `Papers.arxiv_2602_20185.worstLB_sharpKernel_nyquist_sub_one`,
  `Papers.arxiv_2602_20185.worstLB_signedKernel_nyquist_sub_one`: closed-form kernels and exact
  excursion lower bounds $1 / 2 - 1 / N$ and $1 - 2 / N$ at $K = N / 2 - 1$.
* `Papers.arxiv_2602_20185.not_isAdmissible_sharpOp_nyquist_sub_one`,
  `Papers.arxiv_2602_20185.not_isAdmissible_signedOp_nyquist_sub_one`,
  `Papers.arxiv_2602_20185.certified_violation_sharpOp_nyquist_sub_one`,
  `Papers.arxiv_2602_20185.certified_violation_signedOp_nyquist_sub_one`: non-admissibility and
  constructive binary violation witnesses for even $N \ge 4$.
* `Papers.arxiv_2602_20185.nyquistProj_apply`,
  `Papers.arxiv_2602_20185.sharpOp_nyquist_sub_one_toLp`,
  `Papers.arxiv_2602_20185.signedOp_nyquist_sub_one_toLp`,
  `Papers.arxiv_2602_20185.nyquist_blind_spot_separation`: Hilbert-space Nyquist decomposition,
  midpoint-step preservation for $4 \mid N$, and blind-spot separation.
* `Papers.arxiv_2602_20185.flagship_2048_1023_certificate`,
  `Papers.arxiv_2602_20185.no_single_witness_sharpOp_four`,
  `Papers.arxiv_2602_20185.no_single_binary_witness_sharpOp_four`: $N = 2048, K = 1023$
  certificate and $\mathbb{Z}_4$ single-witness counterexample.

## Source correspondence

* `Paper_1_StepResponse.tex`, `\label{prop:closed-form}` (L410–464) & `\label{sec:nyquist-closed}`
  (L1071–1156): `natAbs_valMinAbs_le_nyquist_sub_one_iff`, `sharpMultiplier_nyquist_sub_one`,
  `signedMultiplier_nyquist_sub_one`, `stdAddChar_nyquistFreq_mul`, `invDFT_single_nyquistFreq`,
  `sharpKernel_nyquist_sub_one`, `signedKernel_nyquist_sub_one`, `sum_sharpKernel_nyquist_sub_one`,
  `sum_signedKernel_nyquist_sub_one`, `negMass_sharpKernel_nyquist_sub_one`,
  `negMass_sharpKernel_nyquist_sub_one'`, `worstLB_sharpKernel_nyquist_sub_one`,
  `negMass_signedKernel_nyquist_sub_one`, `negMass_signedKernel_nyquist_sub_one'`,
  `worstLB_signedKernel_nyquist_sub_one`.
* `Paper_1_StepResponse.tex`, `\label{cor:nyquist}` (L467–494):
  `not_isAdmissible_sharpOp_nyquist_sub_one`, `not_isAdmissible_signedOp_nyquist_sub_one`,
  `certified_violation_sharpOp_nyquist_sub_one`, `certified_violation_signedOp_nyquist_sub_one`.
* `Paper_1_StepResponse.tex`, `\label{sec:blind-spot}` (L497–540), `\label{sec:nyquist-closed}`
  (L1085–1165), & `\label{app:blind-spot}` (L1636–1716): `norm_nyquistMode_sq`,
  `nyquistProj_apply`, `sharpOp_nyquist_sub_one_toLp`,
  `sharpOp_nyquist_sub_one_eq_starProjection_orthogonal`, `signedOp_nyquist_sub_one_toLp`,
  `signedOp_nyquist_sub_one_eq_reflection_orthogonal`, `inner_nyquistMode_halfStepLower`,
  `inner_nyquistMode_halfStepLower_eq_zero_iff`, `inner_nyquistMode_halfStepUpper`,
  `nyquistProj_halfStepUpper`, `nyquistProj_halfStepLower`,
  `sharpOp_nyquist_sub_one_halfStepUpper`, `sharpOp_nyquist_sub_one_halfStepLower`,
  `signedOp_nyquist_sub_one_halfStepUpper`, `signedOp_nyquist_sub_one_halfStepLower`,
  `stepOut_sharpOp_nyquist_sub_one`, `stepOutLower_sharpOp_nyquist_sub_one`,
  `stepOut_signedOp_nyquist_sub_one`, `stepOutLower_signedOp_nyquist_sub_one`,
  `nyquist_blind_spot_separation`.
* `Paper_1_StepResponse.tex`, `\label{sec:quantitative}` (L589–595), `\label{sec:cutoff-sweep}`
  (L830–839), & `\label{sec:nyquist-closed}` (L1107, L1154): `flagship_2048_1023_certificate`.
* `Paper_1_StepResponse.tex`, `\label{cor:violation}` (L310–317) vs. `\label{app:violation-bound}`
  (L1612–1627): `no_single_witness_sharpOp_four`, `no_single_binary_witness_sharpOp_four`.

## Formalization notes

* `Paper_1_StepResponse.tex`, `\label{cor:violation}` (L310–315) and `\label{cor:nyquist}`
  (L483–492): the displayed equations quantify a single $x \in \{0, 1\}^N$ attaining both bounds,
  whereas L316–317, L470–480, and `\label{app:violation-bound}` (L1614–1627) use the two witnesses
  $x_{\mathrm{neg}}$ and $x_{\mathrm{pos}}$. Theorems `no_single_witness_sharpOp_four` and
  `no_single_binary_witness_sharpOp_four` verify on `sharpKernel 4 1` that no single
  $x \in [0, 1]^4$ achieves both bounds simultaneously; see `## Formalization Notes` in
  `Papers/arxiv_2602_20185/README.md`.
-/

public section

open scoped BigOperators InnerProductSpace Matrix ZMod

namespace Papers.arxiv_2602_20185

/-! ### Closed-Form Multipliers, Kernels, and Negative Masses at $K = N / 2 - 1$ -/

section ClosedFormNyquist

private lemma two_le_of_even {N : ℕ} [NeZero N] (hEven : Even N) : 2 ≤ N := by
  obtain ⟨m, rfl⟩ := hEven; have := NeZero.ne (m + m); omega

private lemma two_mul_div_two_of_even {N : ℕ} (hEven : Even N) : 2 * (N / 2) = N := by
  obtain ⟨m, rfl⟩ := hEven; omega

private lemma one_le_div_two_of_even {N : ℕ} [NeZero N] (hEven : Even N) : 1 ≤ N / 2 := by
  have := two_le_of_even hEven; omega

private lemma val_nyquistFreq {N : ℕ} [NeZero N] (hEven : Even N) :
    (nyquistFreq N).val = N / 2 := by
  have := two_le_of_even hEven; rw [nyquistFreq_def]; exact ZMod.val_natCast_of_lt (by omega)

private lemma sum_zmod_eq_sum_range {N : ℕ} [NeZero N] (f : ℕ → ℝ) :
    ∑ n : ZMod N, f n.val = ∑ m ∈ Finset.range N, f m := by
  refine Finset.sum_bij (fun (n : ZMod N) _ ↦ n.val) (fun n _ ↦ Finset.mem_range.mpr n.val_lt)
    (fun _ _ _ _ h ↦ ZMod.val_injective N h)
    (fun m hm ↦ ⟨(m : ZMod N), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hm)⟩)
    (fun _ _ ↦ rfl)

private lemma sum_range_two_mul_neg_one_pow (k : ℕ) :
    ∑ m ∈ Finset.range (2 * k), (-1 : ℝ) ^ m = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    rw [hstep, Finset.sum_range_succ, Finset.sum_range_succ, ih, pow_succ]; ring

private lemma sum_neg_one_pow_val {N : ℕ} [NeZero N] (hEven : Even N) :
    ∑ n : ZMod N, (-1 : ℝ) ^ n.val = 0 := by
  rw [sum_zmod_eq_sum_range, ← two_mul_div_two_of_even hEven]
  exact sum_range_two_mul_neg_one_pow (N / 2)

private lemma invDFT_const_one {N : ℕ} [NeZero N] :
    𝓕⁻ (fun _ : ZMod N ↦ (1 : ℂ)) = Pi.single 0 (1 : ℂ) := by
  have hdft : 𝓕 (Pi.single (0 : ZMod N) (1 : ℂ)) = fun _ ↦ (1 : ℂ) := by
    ext k; rw [ZMod.dft_delta, zero_mul, neg_zero, AddChar.map_zero_eq_one]
  rw [← hdft, ZMod.dft.symm_apply_apply]

private lemma re_piSingle_zero_one {N : ℕ} (n : ZMod N) :
    ((Pi.single 0 (1 : ℂ) : ZMod N → ℂ) n).re = (Pi.single 0 (1 : ℝ) : ZMod N → ℝ) n := by
  by_cases hn : n = 0
  · subst hn; simp
  · simp [Pi.single_eq_of_ne hn]

/-- On an even nonempty cyclic grid $\mathbb{Z}_N$, $|k| \le N / 2 - 1$ holds if and only if
$k \ne N / 2$. -/
theorem natAbs_valMinAbs_le_nyquist_sub_one_iff {N : ℕ} [NeZero N] (hEven : Even N) (k : ZMod N) :
    k.valMinAbs.natAbs ≤ N / 2 - 1 ↔ k ≠ nyquistFreq N := by
  have h2N := two_mul_div_two_of_even hEven
  have h1 := one_le_div_two_of_even hEven
  have hk_lt := k.val_lt
  have heq : k = nyquistFreq N ↔ k.val = N / 2 := by
    rw [← (ZMod.val_injective N).eq_iff, val_nyquistFreq hEven]
  rw [ne_eq, heq, ZMod.valMinAbs_natAbs_eq_min]
  omega

/-- At $K = N / 2 - 1$ on an even nonempty grid, `sharpMultiplier` vanishes at $N / 2$ and equals
$1$ elsewhere. -/
theorem sharpMultiplier_nyquist_sub_one {N : ℕ} [NeZero N] (hEven : Even N) (k : ZMod N) :
    sharpMultiplier N (N / 2 - 1) k = if k = nyquistFreq N then 0 else 1 := by
  rw [sharpMultiplier_apply]
  by_cases hk : k = nyquistFreq N
  · rw [ite_eq_left hk, ite_eq_right]
    rw [natAbs_valMinAbs_le_nyquist_sub_one_iff hEven]; exact not_not.mpr hk
  · rw [ite_eq_right hk, ite_eq_left ((natAbs_valMinAbs_le_nyquist_sub_one_iff hEven k).mpr hk)]

/-- At $K = N / 2 - 1$ on an even nonempty grid, `signedMultiplier` equals $-1$ at $N / 2$ and $+1$
elsewhere. -/
theorem signedMultiplier_nyquist_sub_one {N : ℕ} [NeZero N] (hEven : Even N) (k : ZMod N) :
    signedMultiplier N (N / 2 - 1) k = if k = nyquistFreq N then -1 else 1 := by
  rw [signedMultiplier_apply]
  by_cases hk : k = nyquistFreq N
  · rw [ite_eq_left hk, ite_eq_right]
    rw [natAbs_valMinAbs_le_nyquist_sub_one_iff hEven]; exact not_not.mpr hk
  · rw [ite_eq_right hk, ite_eq_left ((natAbs_valMinAbs_le_nyquist_sub_one_iff hEven k).mpr hk)]

/-- Evaluating `ZMod.stdAddChar` at $(N / 2) \cdot n$ on an even nonempty grid gives $(-1)^n$. -/
theorem stdAddChar_nyquistFreq_mul {N : ℕ} [NeZero N] (hEven : Even N) (n : ZMod N) :
    ZMod.stdAddChar (nyquistFreq N * n) = (-1 : ℂ) ^ n.val := by
  have hn : nyquistFreq N * n = n.val • nyquistFreq N := by
    rw [mul_comm, nsmul_eq_mul, ZMod.natCast_zmod_val]
  rw [hn, AddChar.map_nsmul_eq_pow, nyquistFreq_def,
    ZMod.stdAddChar_half_period (two_mul_div_two_of_even hEven)]

/-- The inverse DFT of a unit impulse at the Nyquist bin $N / 2$ is $n \mapsto (-1)^n / N$. -/
theorem invDFT_single_nyquistFreq {N : ℕ} [NeZero N] (hEven : Even N) (n : ZMod N) :
    𝓕⁻ (Pi.single (nyquistFreq N) (1 : ℂ)) n = (-1 : ℂ) ^ n.val / (N : ℂ) := by
  rw [ZMod.invDFT_apply, Finset.sum_eq_single (nyquistFreq N)]
  · rw [Pi.single_eq_same, smul_eq_mul, smul_eq_mul, mul_one, stdAddChar_nyquistFreq_mul hEven n]
    ring
  · intro k _ hk; rw [Pi.single_eq_of_ne hk, smul_zero]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Closed-form sharp truncation kernel $h_{\mathrm{sharp}}(n) = \delta(n) - (-1)^n / N$ at
$K = N / 2 - 1$ on an even nonempty grid. -/
theorem sharpKernel_nyquist_sub_one {N : ℕ} [NeZero N] (hEven : Even N) (n : ZMod N) :
    sharpKernel N (N / 2 - 1) n =
      (Pi.single 0 (1 : ℝ) : ZMod N → ℝ) n - (-1 : ℝ) ^ n.val / (N : ℝ) := by
  have hmult : (fun k : ZMod N ↦ (sharpMultiplier N (N / 2 - 1) k : ℂ)) =
      (fun _ ↦ (1 : ℂ)) - Pi.single (nyquistFreq N) (1 : ℂ) := by
    ext k; rw [sharpMultiplier_nyquist_sub_one hEven k, Pi.sub_apply]
    by_cases hk : k = nyquistFreq N
    · rw [ite_eq_left hk, hk, Pi.single_eq_same]; norm_num
    · rw [ite_eq_right hk, Pi.single_eq_of_ne hk]; norm_num
  rw [sharpKernel_def, spectralKernel_apply, hmult, map_sub, Pi.sub_apply, invDFT_const_one,
    invDFT_single_nyquistFreq hEven n, Complex.sub_re, re_piSingle_zero_one]
  congr 1
  have hcast : ((-1 : ℂ) ^ n.val / (N : ℂ)) = (((-1 : ℝ) ^ n.val / (N : ℝ) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, Complex.ofReal_re]

/-- Closed-form signed control kernel $h_{\mathrm{signed}}(n) = \delta(n) - 2(-1)^n / N$ at
$K = N / 2 - 1$ on an even nonempty grid. -/
theorem signedKernel_nyquist_sub_one {N : ℕ} [NeZero N] (hEven : Even N) (n : ZMod N) :
    signedKernel N (N / 2 - 1) n =
      (Pi.single 0 (1 : ℝ) : ZMod N → ℝ) n - 2 * (-1 : ℝ) ^ n.val / (N : ℝ) := by
  have hmult : (fun k : ZMod N ↦ (signedMultiplier N (N / 2 - 1) k : ℂ)) =
      (fun _ ↦ (1 : ℂ)) - (2 : ℂ) • Pi.single (nyquistFreq N) (1 : ℂ) := by
    ext k; rw [signedMultiplier_nyquist_sub_one hEven k, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hk : k = nyquistFreq N
    · rw [ite_eq_left hk, hk, Pi.single_eq_same]; norm_num
    · rw [ite_eq_right hk, Pi.single_eq_of_ne hk]; norm_num
  rw [signedKernel_def, spectralKernel_apply, hmult, map_sub, map_smul, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, invDFT_const_one, invDFT_single_nyquistFreq hEven n,
    Complex.sub_re, re_piSingle_zero_one]
  congr 1
  have hcast : (2 : ℂ) * ((-1 : ℂ) ^ n.val / (N : ℂ)) =
      ((2 * (-1 : ℝ) ^ n.val / (N : ℝ) : ℝ) : ℂ) := by push_cast; ring
  rw [hcast, Complex.ofReal_re]

/-- Unit-mass identity $\sum_n h_{\mathrm{sharp}}(n) = 1$ at $K = N / 2 - 1$ on an even grid. -/
theorem sum_sharpKernel_nyquist_sub_one {N : ℕ} [NeZero N] (hEven : Even N) :
    ∑ n : ZMod N, sharpKernel N (N / 2 - 1) n = 1 := by
  simp_rw [sharpKernel_nyquist_sub_one hEven, Finset.sum_sub_distrib, div_eq_mul_inv,
    ← Finset.sum_mul, sum_neg_one_pow_val hEven, zero_mul, sub_zero]
  simp

/-- Unit-mass identity $\sum_n h_{\mathrm{signed}}(n) = 1$ at $K = N / 2 - 1$ on an even grid. -/
theorem sum_signedKernel_nyquist_sub_one {N : ℕ} [NeZero N] (hEven : Even N) :
    ∑ n : ZMod N, signedKernel N (N / 2 - 1) n = 1 := by
  have hrew (n : ZMod N) : 2 * (-1 : ℝ) ^ n.val / (N : ℝ) = (-1 : ℝ) ^ n.val * (2 / (N : ℝ)) := by
    ring
  simp_rw [signedKernel_nyquist_sub_one hEven, hrew, Finset.sum_sub_distrib, ← Finset.sum_mul,
    sum_neg_one_pow_val hEven, zero_mul, sub_zero]
  simp

private lemma card_nonzero_even_val {N : ℕ} [NeZero N] (hEven : Even N) :
    (Finset.univ.filter (fun n : ZMod N ↦ n ≠ 0 ∧ Even n.val)).card = N / 2 - 1 := by
  have h2N := two_mul_div_two_of_even hEven
  have h1 := one_le_div_two_of_even hEven
  have hbij : ((Finset.range (N / 2)).erase 0).card =
      (Finset.univ.filter (fun n : ZMod N ↦ n ≠ 0 ∧ Even n.val)).card := by
    refine Finset.card_bij (fun (m : ℕ) _ ↦ ((2 * m : ℕ) : ZMod N)) (fun m hm ↦ ?_)
      (fun m₁ hm₁ m₂ hm₂ heq ↦ ?_) (fun n hn ↦ ?_)
    · have hm0 := (Finset.mem_erase.mp hm).1
      have hmlt := Finset.mem_range.mp (Finset.mem_erase.mp hm).2
      have hval : (((2 * m : ℕ) : ZMod N)).val = 2 * m := ZMod.val_natCast_of_lt (by omega)
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun h0 ↦ ?_, by rw [hval]; exact ⟨m, by omega⟩⟩
      have hv0 : (((2 * m : ℕ) : ZMod N)).val = 0 := by simp [h0]
      omega
    · have hm₁lt := Finset.mem_range.mp (Finset.mem_erase.mp hm₁).2
      have hm₂lt := Finset.mem_range.mp (Finset.mem_erase.mp hm₂).2
      have hv₁ : (((2 * m₁ : ℕ) : ZMod N)).val = 2 * m₁ := ZMod.val_natCast_of_lt (by omega)
      have hv₂ : (((2 * m₂ : ℕ) : ZMod N)).val = 2 * m₂ := ZMod.val_natCast_of_lt (by omega)
      have hveq := congr_arg ZMod.val heq
      omega
    · obtain ⟨hn0, m, hm⟩ := (Finset.mem_filter.mp hn).2
      have hval0 : n.val ≠ 0 := (ZMod.val_eq_zero n).not.mpr hn0
      have hvallt := n.val_lt
      refine ⟨m, Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩, ?_⟩
      have h2m : 2 * m = n.val := by omega
      rw [h2m, ZMod.natCast_zmod_val]
  rw [← hbij, Finset.card_erase_of_mem (Finset.mem_range.mpr h1), Finset.card_range]

private lemma negMass_delta_sub_nyquist {N : ℕ} [NeZero N] (hEven : Even N) {c : ℝ}
    (hc0 : 0 < c) (hcN : c ≤ (N : ℝ)) :
    negMass (fun n : ZMod N ↦
      (Pi.single 0 (1 : ℝ) : ZMod N → ℝ) n - c * (-1 : ℝ) ^ n.val / (N : ℝ)) =
      -(c * (((N / 2 : ℕ) : ℝ) - 1) / (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le hc0 hcN
  have hcdiv : 0 < c / (N : ℝ) := div_pos hc0 hNpos
  have hlt (n : ZMod N) :
      (Pi.single 0 (1 : ℝ) : ZMod N → ℝ) n - c * (-1 : ℝ) ^ n.val / (N : ℝ) < 0 ↔
        n ≠ 0 ∧ Even n.val := by
    by_cases hn0 : n = 0
    · subst hn0
      have hle1 : c / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr hcN
      simp only [Pi.single_eq_same, ZMod.val_zero, pow_zero, mul_one, ne_eq, not_true_eq_false,
        false_and, iff_false, not_lt]; linarith
    · rw [Pi.single_eq_of_ne hn0]
      by_cases hev : Even n.val
      · rw [hev.neg_one_pow]
        simp only [mul_one, ne_eq, hn0, not_false_eq_true, hev, and_self, iff_true]; linarith
      · rw [(Nat.not_even_iff_odd.mp hev).neg_one_pow]
        simp only [ne_eq, hn0, not_false_eq_true, hev, and_false, iff_false, not_lt]
        have hneg : c * (-1 : ℝ) / (N : ℝ) = -(c / (N : ℝ)) := by ring
        linarith
  rw [negMass_def]
  have hfilter : Finset.univ.filter (fun m : ZMod N ↦
      (Pi.single 0 (1 : ℝ) : ZMod N → ℝ) m - c * (-1 : ℝ) ^ m.val / (N : ℝ) < 0) =
      Finset.univ.filter (fun m : ZMod N ↦ m ≠ 0 ∧ Even m.val) := by ext m; simp [hlt]
  rw [hfilter]
  have hconst : ∑ m ∈ Finset.univ.filter (fun m : ZMod N ↦ m ≠ 0 ∧ Even m.val),
      ((Pi.single 0 (1 : ℝ) : ZMod N → ℝ) m - c * (-1 : ℝ) ^ m.val / (N : ℝ)) =
      ∑ _m ∈ Finset.univ.filter (fun m : ZMod N ↦ m ≠ 0 ∧ Even m.val), -(c / (N : ℝ)) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    obtain ⟨hm0, hmev⟩ := (Finset.mem_filter.mp hm).2
    rw [Pi.single_eq_of_ne hm0, hmev.neg_one_pow, mul_one, zero_sub]
  rw [hconst, Finset.sum_const, card_nonzero_even_val hEven, nsmul_eq_mul,
    Nat.cast_sub (one_le_div_two_of_even hEven), Nat.cast_one]; ring

/-- Exact negative coefficient sum $S_-(h_{\mathrm{sharp}}) = -((N / 2 - 1) / N)$ at
$K = N / 2 - 1$ on an even nonempty grid. -/
theorem negMass_sharpKernel_nyquist_sub_one {N : ℕ} [NeZero N] (hEven : Even N) :
    negMass (sharpKernel N (N / 2 - 1)) = -((((N / 2 : ℕ) : ℝ) - 1) / (N : ℝ)) := by
  have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast two_le_of_even hEven
  have hker : sharpKernel N (N / 2 - 1) = fun n ↦
      (Pi.single 0 (1 : ℝ) : ZMod N → ℝ) n - 1 * (-1 : ℝ) ^ n.val / (N : ℝ) := by
    ext n; rw [sharpKernel_nyquist_sub_one hEven, one_mul]
  rw [hker, negMass_delta_sub_nyquist hEven one_pos (by linarith), one_mul]

/-- Simplified negative mass $S_-(h_{\mathrm{sharp}}) = -(1 / 2 - 1 / N)$ at $K = N / 2 - 1$. -/
theorem negMass_sharpKernel_nyquist_sub_one' {N : ℕ} [NeZero N] (hEven : Even N) :
    negMass (sharpKernel N (N / 2 - 1)) = -(1 / 2 - 1 / (N : ℝ)) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h2N : 2 * ((N / 2 : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast two_mul_div_two_of_even hEven
  rw [negMass_sharpKernel_nyquist_sub_one hEven]; field_simp; linarith

/-- Certified worst-case excursion lower bound $\mathrm{LB}(h_{\mathrm{sharp}}) = 1 / 2 - 1 / N$
at $K = N / 2 - 1$ on an even nonempty grid. -/
theorem worstLB_sharpKernel_nyquist_sub_one {N : ℕ} [NeZero N] (hEven : Even N) :
    worstLB (sharpKernel N (N / 2 - 1)) = 1 / 2 - 1 / (N : ℝ) := by
  rw [worstLB_eq_neg_negMass, negMass_sharpKernel_nyquist_sub_one' hEven, neg_neg]

/-- Exact negative coefficient sum $S_-(h_{\mathrm{signed}}) = -(2 (N / 2 - 1) / N)$ at
$K = N / 2 - 1$ on an even nonempty grid. -/
theorem negMass_signedKernel_nyquist_sub_one {N : ℕ} [NeZero N] (hEven : Even N) :
    negMass (signedKernel N (N / 2 - 1)) = -(2 * (((N / 2 : ℕ) : ℝ) - 1) / (N : ℝ)) := by
  have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast two_le_of_even hEven
  rw [funext (signedKernel_nyquist_sub_one hEven), negMass_delta_sub_nyquist hEven zero_lt_two h2]

/-- Simplified negative mass $S_-(h_{\mathrm{signed}}) = -(1 - 2 / N)$ at $K = N / 2 - 1$. -/
theorem negMass_signedKernel_nyquist_sub_one' {N : ℕ} [NeZero N] (hEven : Even N) :
    negMass (signedKernel N (N / 2 - 1)) = -(1 - 2 / (N : ℝ)) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h2N : 2 * ((N / 2 : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast two_mul_div_two_of_even hEven
  rw [negMass_signedKernel_nyquist_sub_one hEven]; field_simp; linarith

/-- Certified worst-case excursion lower bound $\mathrm{LB}(h_{\mathrm{signed}}) = 1 - 2 / N$ at
$K = N / 2 - 1$ on an even nonempty grid. -/
theorem worstLB_signedKernel_nyquist_sub_one {N : ℕ} [NeZero N] (hEven : Even N) :
    worstLB (signedKernel N (N / 2 - 1)) = 1 - 2 / (N : ℝ) := by
  rw [worstLB_eq_neg_negMass, negMass_signedKernel_nyquist_sub_one' hEven, neg_neg]

end ClosedFormNyquist

/-! ### Guaranteed Admissibility Violation Magnitude at $K = N / 2 - 1$ -/

section GuaranteedViolation

private lemma negMass_sharpKernel_lt_zero {N : ℕ} [NeZero N] (hEven : Even N) (hN4 : 4 ≤ N) :
    negMass (sharpKernel N (N / 2 - 1)) < 0 := by
  have h4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
  have hdiv : 1 / (N : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
  rw [negMass_sharpKernel_nyquist_sub_one' hEven]; linarith

private lemma negMass_signedKernel_lt_zero {N : ℕ} [NeZero N] (hEven : Even N) (hN4 : 4 ≤ N) :
    negMass (signedKernel N (N / 2 - 1)) < 0 := by
  have h4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hdiv : 2 / (N : ℝ) ≤ 1 / 2 := (div_le_div_iff₀ hNpos zero_lt_two).mpr (by linarith)
  rw [negMass_signedKernel_nyquist_sub_one' hEven]; linarith

/-- Sharp spectral truncation at $K = N / 2 - 1$ is non-admissible for every even $N \ge 4$. -/
theorem not_isAdmissible_sharpOp_nyquist_sub_one {N : ℕ} [NeZero N] (hEven : Even N)
    (hN4 : 4 ≤ N) : ¬ IsAdmissible (sharpOp N (N / 2 - 1)) := by
  rw [sharpOp_def, convOp_isAdmissible_iff_negMass_eq_zero (sum_sharpKernel_nyquist_sub_one hEven)]
  exact ne_of_lt (negMass_sharpKernel_lt_zero hEven hN4)

/-- The signed spectral control at $K = N / 2 - 1$ is non-admissible for every even $N \ge 4$. -/
theorem not_isAdmissible_signedOp_nyquist_sub_one {N : ℕ} [NeZero N] (hEven : Even N)
    (hN4 : 4 ≤ N) : ¬ IsAdmissible (signedOp N (N / 2 - 1)) := by
  rw [signedOp_def,
    convOp_isAdmissible_iff_negMass_eq_zero (sum_signedKernel_nyquist_sub_one hEven)]
  exact ne_of_lt (negMass_signedKernel_lt_zero hEven hN4)

/-- Constructive binary violation bounds for `sharpOp N (N / 2 - 1)` on any even grid $N \ge 4$:
$\min_n (T_{\mathrm{sharp}} x_{\mathrm{neg}})(n) \le -(1 / 2 - 1 / N)$ and
$\max_n (T_{\mathrm{sharp}} x_{\mathrm{pos}})(n) \ge 1 + (1 / 2 - 1 / N)$. -/
theorem certified_violation_sharpOp_nyquist_sub_one {N : ℕ} [NeZero N] (hEven : Even N)
    (hN4 : 4 ≤ N) :
    ∃ xneg xpos : ZMod N → ℝ,
      IsBinarySignal xneg ∧ IsBinarySignal xpos ∧
      sharpOp N (N / 2 - 1) xneg 0 < 0 ∧ 1 < sharpOp N (N / 2 - 1) xpos 0 ∧
      signalMin (sharpOp N (N / 2 - 1) xneg) ≤ -(1 / 2 - 1 / (N : ℝ)) ∧
      1 + (1 / 2 - 1 / (N : ℝ)) ≤ signalMax (sharpOp N (N / 2 - 1) xpos) := by
  obtain ⟨xneg, xpos, hxneg, hxpos, _, hmin, _, hmax, hlt0, hgt1⟩ :=
    certified_violation_of_negMass_lt_zero (sum_sharpKernel_nyquist_sub_one hEven)
      (negMass_sharpKernel_lt_zero hEven hN4)
  rw [negMass_sharpKernel_nyquist_sub_one' hEven] at hmin
  rw [worstLB_sharpKernel_nyquist_sub_one hEven] at hmax
  exact ⟨xneg, xpos, hxneg, hxpos, sharpOp_def N (N / 2 - 1) ▸ hlt0,
    sharpOp_def N (N / 2 - 1) ▸ hgt1, sharpOp_def N (N / 2 - 1) ▸ hmin,
    sharpOp_def N (N / 2 - 1) ▸ hmax⟩

/-- Constructive binary violation bounds for `signedOp N (N / 2 - 1)` on any even grid $N \ge 4$:
$\min_n (T_{\mathrm{signed}} x_{\mathrm{neg}})(n) \le -(1 - 2 / N)$ and
$\max_n (T_{\mathrm{signed}} x_{\mathrm{pos}})(n) \ge 2 - 2 / N$. -/
theorem certified_violation_signedOp_nyquist_sub_one {N : ℕ} [NeZero N] (hEven : Even N)
    (hN4 : 4 ≤ N) :
    ∃ xneg xpos : ZMod N → ℝ,
      IsBinarySignal xneg ∧ IsBinarySignal xpos ∧
      signedOp N (N / 2 - 1) xneg 0 < 0 ∧ 1 < signedOp N (N / 2 - 1) xpos 0 ∧
      signalMin (signedOp N (N / 2 - 1) xneg) ≤ -(1 - 2 / (N : ℝ)) ∧
      2 - 2 / (N : ℝ) ≤ signalMax (signedOp N (N / 2 - 1) xpos) := by
  obtain ⟨xneg, xpos, hxneg, hxpos, _, hmin, _, hmax, hlt0, hgt1⟩ :=
    certified_violation_of_negMass_lt_zero (sum_signedKernel_nyquist_sub_one hEven)
      (negMass_signedKernel_lt_zero hEven hN4)
  rw [negMass_signedKernel_nyquist_sub_one' hEven] at hmin
  rw [worstLB_signedKernel_nyquist_sub_one hEven] at hmax
  refine ⟨xneg, xpos, hxneg, hxpos, signedOp_def N (N / 2 - 1) ▸ hlt0,
    signedOp_def N (N / 2 - 1) ▸ hgt1, signedOp_def N (N / 2 - 1) ▸ hmin, ?_⟩
  rw [signedOp_def]; linarith

end GuaranteedViolation

/-! ### Orthogonal Projection Decomposition and the Step-Response Blind Spot -/

section BlindSpot

/-- Squared Euclidean norm $\|v\|_2^2 = N$ of the alternating Nyquist mode $v(n) = (-1)^n$. -/
theorem norm_nyquistMode_sq (N : ℕ) [NeZero N] : ‖nyquistMode N‖ ^ 2 = (N : ℝ) := by
  rw [PiLp.norm_sq_eq_of_L2]; simp

/-- Pointwise formula $(\Pi_{\mathrm{Nyq}} x)(n) = N^{-1} \langle v, x \rangle (-1)^n$ for the
orthogonal projection onto `nyquistSubspace N`. -/
theorem nyquistProj_apply (N : ℕ) [NeZero N] (x : EuclideanSpace ℝ (ZMod N)) (n : ZMod N) :
    nyquistProj N x n = ((N : ℝ)⁻¹ * ⟪nyquistMode N, x⟫_ℝ) * (-1 : ℝ) ^ n.val := by
  rw [nyquistProj_def, nyquistSubspace_def, Submodule.starProjection_singleton ℝ x,
    norm_nyquistMode_sq N, PiLp.smul_apply, smul_eq_mul, nyquistMode_apply, div_eq_inv_mul]
  rfl

private lemma neg_one_pow_val_sub {N : ℕ} [NeZero N] (hEven : Even N) (n m : ZMod N) :
    (-1 : ℝ) ^ (n - m).val = (-1 : ℝ) ^ n.val * (-1 : ℝ) ^ m.val := by
  have hchar : ZMod.stdAddChar (nyquistFreq N * (n - m) + nyquistFreq N * m) =
      ZMod.stdAddChar (nyquistFreq N * n) := by congr 1; ring
  rw [AddChar.map_add_eq_mul, stdAddChar_nyquistFreq_mul hEven, stdAddChar_nyquistFreq_mul hEven,
    stdAddChar_nyquistFreq_mul hEven] at hchar
  have hreal : (-1 : ℝ) ^ (n - m).val * (-1 : ℝ) ^ m.val = (-1 : ℝ) ^ n.val := by
    exact_mod_cast hchar
  have hsq : (-1 : ℝ) ^ m.val * (-1 : ℝ) ^ m.val = 1 := by rw [← mul_pow]; norm_num
  calc
    (-1 : ℝ) ^ (n - m).val
      = ((-1 : ℝ) ^ (n - m).val * (-1 : ℝ) ^ m.val) * (-1 : ℝ) ^ m.val := by
        rw [mul_assoc, hsq, mul_one]
    _ = (-1 : ℝ) ^ n.val * (-1 : ℝ) ^ m.val := by rw [hreal]

private lemma convOp_neg_one_pow_apply {N : ℕ} [NeZero N] (hEven : Even N)
    (x : EuclideanSpace ℝ (ZMod N)) (n : ZMod N) :
    convOp (fun m : ZMod N ↦ (-1 : ℝ) ^ m.val) (WithLp.ofLp x) n =
      ⟪nyquistMode N, x⟫_ℝ * (-1 : ℝ) ^ n.val := by
  rw [convOp_apply_sub, PiLp.inner_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [neg_one_pow_val_sub hEven n j, nyquistMode_apply, RCLike.inner_apply, conj_trivial]
  change ((-1 : ℝ) ^ n.val * (-1 : ℝ) ^ j.val) * x.ofLp j =
    (x.ofLp j * (-1 : ℝ) ^ j.val) * (-1 : ℝ) ^ n.val
  ring

/-- On an even nonempty grid, `sharpOp N (N / 2 - 1)` acts on `EuclideanSpace ℝ (ZMod N)` as
$I - \Pi_{\mathrm{Nyq}}$. -/
theorem sharpOp_nyquist_sub_one_toLp {N : ℕ} [NeZero N] (hEven : Even N)
    (x : EuclideanSpace ℝ (ZMod N)) :
    WithLp.toLp 2 (sharpOp N (N / 2 - 1) (WithLp.ofLp x)) =
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (ZMod N)) - nyquistProj N) x := by
  have hker : sharpKernel N (N / 2 - 1) =
      (Pi.single 0 (1 : ℝ) : ZMod N → ℝ) - (N : ℝ)⁻¹ • (fun m : ZMod N ↦ (-1 : ℝ) ^ m.val) := by
    ext m; rw [sharpKernel_nyquist_sub_one hEven m, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      div_eq_inv_mul]
  ext n
  rw [PiLp.toLp_apply, sharpOp_def, hker, convOp_sub, convOp_single_zero_one, convOp_smul,
    LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, convOp_neg_one_pow_apply hEven x n, FunLike.coe_sub, Pi.sub_apply,
    ContinuousLinearMap.id_apply, PiLp.sub_apply, nyquistProj_apply]
  change x.ofLp n - (N : ℝ)⁻¹ * (⟪nyquistMode N, x⟫_ℝ * (-1 : ℝ) ^ n.val) =
    x.ofLp n - (N : ℝ)⁻¹ * ⟪nyquistMode N, x⟫_ℝ * (-1 : ℝ) ^ n.val
  ring

/-- Sharp spectral truncation at $K = N / 2 - 1$ equals the orthogonal projection onto
`(nyquistSubspace N)ᗮ`. -/
theorem sharpOp_nyquist_sub_one_eq_starProjection_orthogonal {N : ℕ} [NeZero N] (hEven : Even N)
    (x : EuclideanSpace ℝ (ZMod N)) :
    WithLp.toLp 2 (sharpOp N (N / 2 - 1) (WithLp.ofLp x)) =
      (nyquistSubspace N)ᗮ.starProjection x := by
  rw [sharpOp_nyquist_sub_one_toLp hEven, FunLike.coe_sub, Pi.sub_apply,
    ContinuousLinearMap.id_apply, nyquistProj_def]
  exact (eq_sub_of_add_eq'
    ((nyquistSubspace N).starProjection_add_starProjection_orthogonal x)).symm

/-- On an even nonempty grid, `signedOp N (N / 2 - 1)` acts on `EuclideanSpace ℝ (ZMod N)` as
$I - 2\Pi_{\mathrm{Nyq}}$. -/
theorem signedOp_nyquist_sub_one_toLp {N : ℕ} [NeZero N] (hEven : Even N)
    (x : EuclideanSpace ℝ (ZMod N)) :
    WithLp.toLp 2 (signedOp N (N / 2 - 1) (WithLp.ofLp x)) =
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (ZMod N)) - (2 : ℝ) • nyquistProj N) x := by
  have hker : signedKernel N (N / 2 - 1) =
      (Pi.single 0 (1 : ℝ) : ZMod N → ℝ) -
        (2 * (N : ℝ)⁻¹) • (fun m : ZMod N ↦ (-1 : ℝ) ^ m.val) := by
    ext m; rw [signedKernel_nyquist_sub_one hEven m, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  ext n
  rw [PiLp.toLp_apply, signedOp_def, hker, convOp_sub, convOp_single_zero_one, convOp_smul,
    LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, convOp_neg_one_pow_apply hEven x n, FunLike.coe_sub, Pi.sub_apply,
    ContinuousLinearMap.id_apply, FunLike.coe_smul, Pi.smul_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul, nyquistProj_apply]
  change x.ofLp n - 2 * (N : ℝ)⁻¹ * (⟪nyquistMode N, x⟫_ℝ * (-1 : ℝ) ^ n.val) =
    x.ofLp n - 2 * ((N : ℝ)⁻¹ * ⟪nyquistMode N, x⟫_ℝ * (-1 : ℝ) ^ n.val)
  ring

/-- The signed spectral control at $K = N / 2 - 1$ equals the isometric hyperplane reflection
`(nyquistSubspace N)ᗮ.reflection`. -/
theorem signedOp_nyquist_sub_one_eq_reflection_orthogonal {N : ℕ} [NeZero N] (hEven : Even N)
    (x : EuclideanSpace ℝ (ZMod N)) :
    WithLp.toLp 2 (signedOp N (N / 2 - 1) (WithLp.ofLp x)) =
      (nyquistSubspace N)ᗮ.reflection x := by
  rw [signedOp_nyquist_sub_one_toLp hEven, FunLike.coe_sub, Pi.sub_apply,
    ContinuousLinearMap.id_apply, FunLike.coe_smul, Pi.smul_apply, nyquistProj_def,
    Submodule.reflection_orthogonal_apply, Submodule.reflection_apply]
  ext n; simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring

private lemma even_of_four_dvd {N : ℕ} (h4 : 4 ∣ N) : Even N := by
  obtain ⟨q, rfl⟩ := h4; exact ⟨2 * q, by omega⟩

private lemma inner_nyquistMode_halfStepLower_eq_sum_range {N : ℕ} [NeZero N] :
    ⟪nyquistMode N, WithLp.toLp 2 (halfStepLower N)⟫_ℝ =
      ∑ m ∈ Finset.range (N / 2), (-1 : ℝ) ^ m := by
  rw [PiLp.inner_apply]
  have hterm : ∑ n : ZMod N, ⟪nyquistMode N n, (WithLp.toLp 2 (halfStepLower N)) n⟫_ℝ =
      ∑ n : ZMod N, (if n.val < N / 2 then (-1 : ℝ) ^ n.val else 0) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [nyquistMode_apply, PiLp.toLp_apply, halfStepLower_apply, RCLike.inner_apply, conj_trivial]
    by_cases hn : n.val < N / 2 <;> simp [hn]
  rw [hterm, sum_zmod_eq_sum_range (fun m ↦ if m < N / 2 then (-1 : ℝ) ^ m else 0)]
  have hsub : Finset.range (N / 2) ⊆ Finset.range N := fun m hm ↦
    Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hm) (Nat.div_le_self N 2))
  symm
  refine (Finset.sum_congr rfl fun m hm ↦ ?_).trans (Finset.sum_subset hsub fun m _ hnot ↦ ?_)
  · rw [ite_eq_left (Finset.mem_range.mp hm)]
  · rw [ite_eq_right (Finset.mem_range.not.mp hnot)]

/-- When $4 \mid N$, `halfStepLower N` is orthogonal to `nyquistMode N`. -/
theorem inner_nyquistMode_halfStepLower {N : ℕ} [NeZero N] (h4 : 4 ∣ N) :
    ⟪nyquistMode N, WithLp.toLp 2 (halfStepLower N)⟫_ℝ = 0 := by
  rw [inner_nyquistMode_halfStepLower_eq_sum_range]
  obtain ⟨q, rfl⟩ := h4
  have hdiv : 4 * q / 2 = 2 * q := by omega
  rw [hdiv]; exact sum_range_two_mul_neg_one_pow q

/-- On an even nonempty grid, `halfStepLower N` is orthogonal to `nyquistMode N` iff $4 \mid N$. -/
theorem inner_nyquistMode_halfStepLower_eq_zero_iff {N : ℕ} [NeZero N] (hEven : Even N) :
    ⟪nyquistMode N, WithLp.toLp 2 (halfStepLower N)⟫_ℝ = 0 ↔ 4 ∣ N := by
  refine ⟨fun h0 ↦ ?_, inner_nyquistMode_halfStepLower⟩
  by_contra hnot4
  have h2N := two_mul_div_two_of_even hEven
  have hnot2 : ¬ Even (N / 2) := fun ⟨q, hq⟩ ↦ hnot4 ⟨q, by omega⟩
  obtain ⟨q, hq⟩ := Nat.not_even_iff_odd.mp hnot2
  rw [inner_nyquistMode_halfStepLower_eq_sum_range, hq, Finset.sum_range_succ,
    sum_range_two_mul_neg_one_pow, zero_add, Even.neg_one_pow (even_two_mul q)] at h0
  linarith

/-- When $4 \mid N$, `halfStepUpper N` is orthogonal to `nyquistMode N`. -/
theorem inner_nyquistMode_halfStepUpper {N : ℕ} [NeZero N] (h4 : 4 ∣ N) :
    ⟪nyquistMode N, WithLp.toLp 2 (halfStepUpper N)⟫_ℝ = 0 := by
  have hEven := even_of_four_dvd h4
  have h1 : ⟪nyquistMode N, WithLp.toLp 2 (1 : ZMod N → ℝ)⟫_ℝ = 0 := by
    rw [PiLp.inner_apply]
    have hsum : ∑ n : ZMod N, ⟪nyquistMode N n, (WithLp.toLp 2 (1 : ZMod N → ℝ)) n⟫_ℝ =
        ∑ n : ZMod N, (-1 : ℝ) ^ n.val :=
      Finset.sum_congr rfl fun n _ ↦ by
        rw [nyquistMode_apply, PiLp.toLp_apply, Pi.one_apply, RCLike.inner_apply, conj_trivial,
          one_mul]
    rw [hsum, sum_neg_one_pow_val hEven]
  have hrel : WithLp.toLp 2 (halfStepUpper N) =
      WithLp.toLp 2 (1 : ZMod N → ℝ) - WithLp.toLp 2 (halfStepLower N) := by
    ext n; simp [halfStepLower_eq_one_sub_halfStepUpper]
  rw [hrel, inner_sub_right, h1, inner_nyquistMode_halfStepLower h4, sub_zero]

/-- When $4 \mid N$, the Nyquist orthogonal projection annihilates `halfStepUpper N`. -/
theorem nyquistProj_halfStepUpper {N : ℕ} [NeZero N] (h4 : 4 ∣ N) :
    nyquistProj N (WithLp.toLp 2 (halfStepUpper N)) = 0 := by
  ext n; rw [nyquistProj_apply, inner_nyquistMode_halfStepUpper h4, mul_zero, zero_mul]; rfl

/-- When $4 \mid N$, the Nyquist orthogonal projection annihilates `halfStepLower N`. -/
theorem nyquistProj_halfStepLower {N : ℕ} [NeZero N] (h4 : 4 ∣ N) :
    nyquistProj N (WithLp.toLp 2 (halfStepLower N)) = 0 := by
  ext n; rw [nyquistProj_apply, inner_nyquistMode_halfStepLower h4, mul_zero, zero_mul]; rfl

/-- When $4 \mid N$, `sharpOp N (N / 2 - 1)` fixes `halfStepUpper N` pointwise. -/
theorem sharpOp_nyquist_sub_one_halfStepUpper {N : ℕ} [NeZero N] (h4 : 4 ∣ N) :
    sharpOp N (N / 2 - 1) (halfStepUpper N) = halfStepUpper N := by
  have h := congr_arg WithLp.ofLp
    (sharpOp_nyquist_sub_one_toLp (even_of_four_dvd h4) (WithLp.toLp 2 (halfStepUpper N)))
  simpa [nyquistProj_halfStepUpper h4] using h

/-- When $4 \mid N$, `sharpOp N (N / 2 - 1)` fixes `halfStepLower N` pointwise. -/
theorem sharpOp_nyquist_sub_one_halfStepLower {N : ℕ} [NeZero N] (h4 : 4 ∣ N) :
    sharpOp N (N / 2 - 1) (halfStepLower N) = halfStepLower N := by
  have h := congr_arg WithLp.ofLp
    (sharpOp_nyquist_sub_one_toLp (even_of_four_dvd h4) (WithLp.toLp 2 (halfStepLower N)))
  simpa [nyquistProj_halfStepLower h4] using h

/-- When $4 \mid N$, `signedOp N (N / 2 - 1)` fixes `halfStepUpper N` pointwise. -/
theorem signedOp_nyquist_sub_one_halfStepUpper {N : ℕ} [NeZero N] (h4 : 4 ∣ N) :
    signedOp N (N / 2 - 1) (halfStepUpper N) = halfStepUpper N := by
  have h := congr_arg WithLp.ofLp
    (signedOp_nyquist_sub_one_toLp (even_of_four_dvd h4) (WithLp.toLp 2 (halfStepUpper N)))
  simpa [nyquistProj_halfStepUpper h4] using h

/-- When $4 \mid N$, `signedOp N (N / 2 - 1)` fixes `halfStepLower N` pointwise. -/
theorem signedOp_nyquist_sub_one_halfStepLower {N : ℕ} [NeZero N] (h4 : 4 ∣ N) :
    signedOp N (N / 2 - 1) (halfStepLower N) = halfStepLower N := by
  have h := congr_arg WithLp.ofLp
    (signedOp_nyquist_sub_one_toLp (even_of_four_dvd h4) (WithLp.toLp 2 (halfStepLower N)))
  simpa [nyquistProj_halfStepLower h4] using h

/-- Zero step overshoot `stepOut (sharpOp N (N / 2 - 1)) = 0` whenever $4 \mid N$. -/
theorem stepOut_sharpOp_nyquist_sub_one {N : ℕ} [NeZero N] (h4 : 4 ∣ N) :
    stepOut (sharpOp N (N / 2 - 1)) = 0 := by
  rw [stepOut_def, sharpOp_nyquist_sub_one_halfStepUpper h4, excursion_eq_zero_iff]
  exact (isBinarySignal_halfStepUpper N).mem_Icc

/-- Zero lower-step overshoot `stepOutLower (sharpOp N (N / 2 - 1)) = 0` whenever $4 \mid N$. -/
theorem stepOutLower_sharpOp_nyquist_sub_one {N : ℕ} [NeZero N] (h4 : 4 ∣ N) :
    stepOutLower (sharpOp N (N / 2 - 1)) = 0 := by
  rw [stepOutLower_def, sharpOp_nyquist_sub_one_halfStepLower h4, excursion_eq_zero_iff]
  exact (isBinarySignal_halfStepLower N).mem_Icc

/-- Zero step overshoot `stepOut (signedOp N (N / 2 - 1)) = 0` whenever $4 \mid N$. -/
theorem stepOut_signedOp_nyquist_sub_one {N : ℕ} [NeZero N] (h4 : 4 ∣ N) :
    stepOut (signedOp N (N / 2 - 1)) = 0 := by
  rw [stepOut_def, signedOp_nyquist_sub_one_halfStepUpper h4, excursion_eq_zero_iff]
  exact (isBinarySignal_halfStepUpper N).mem_Icc

/-- Zero lower-step overshoot `stepOutLower (signedOp N (N / 2 - 1)) = 0` whenever $4 \mid N$. -/
theorem stepOutLower_signedOp_nyquist_sub_one {N : ℕ} [NeZero N] (h4 : 4 ∣ N) :
    stepOutLower (signedOp N (N / 2 - 1)) = 0 := by
  rw [stepOutLower_def, signedOp_nyquist_sub_one_halfStepLower h4, excursion_eq_zero_iff]
  exact (isBinarySignal_halfStepLower N).mem_Icc

/-- Near-Nyquist blind-spot separation when $4 \mid N$: both operators have zero step overshoot,
yet their worst-case `[0, 1]` excursions equal $1 / 2 - 1 / N \ge 1 / 4$ and $1 - 2 / N \ge 1 / 2$,
and neither operator is admissible. -/
theorem nyquist_blind_spot_separation {N : ℕ} [NeZero N] (h4 : 4 ∣ N) :
    stepOut (sharpOp N (N / 2 - 1)) = 0 ∧
    stepOut (signedOp N (N / 2 - 1)) = 0 ∧
    worstLB (sharpKernel N (N / 2 - 1)) = 1 / 2 - 1 / (N : ℝ) ∧
    1 / 4 ≤ worstLB (sharpKernel N (N / 2 - 1)) ∧
    worstLB (signedKernel N (N / 2 - 1)) = 1 - 2 / (N : ℝ) ∧
    1 / 2 ≤ worstLB (signedKernel N (N / 2 - 1)) ∧
    ¬ IsAdmissible (sharpOp N (N / 2 - 1)) ∧
    ¬ IsAdmissible (signedOp N (N / 2 - 1)) := by
  have hEven := even_of_four_dvd h4
  have hN4 : 4 ≤ N := Nat.le_of_dvd (NeZero.pos N) h4
  have h4R : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have h1div : 1 / (N : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4R
  have h2div : 2 / (N : ℝ) ≤ 1 / 2 := (div_le_div_iff₀ hNpos zero_lt_two).mpr (by linarith)
  refine ⟨stepOut_sharpOp_nyquist_sub_one h4, stepOut_signedOp_nyquist_sub_one h4,
    worstLB_sharpKernel_nyquist_sub_one hEven, ?_, worstLB_signedKernel_nyquist_sub_one hEven,
    ?_, not_isAdmissible_sharpOp_nyquist_sub_one hEven hN4,
    not_isAdmissible_signedOp_nyquist_sub_one hEven hN4⟩
  · rw [worstLB_sharpKernel_nyquist_sub_one hEven]; linarith
  · rw [worstLB_signedKernel_nyquist_sub_one hEven]; linarith

end BlindSpot

/-! ### Flagship $N = 2048, K = 1023$ Benchmark and $\mathbb{Z}_4$ Single-Witness Counterexample -/

section BenchmarkAndCounterexample

/-- Exact symbolic verification of the flagship $N = 2048, K = 1023$ near-Nyquist benchmark:
both operators have zero step overshoot while attaining exact worst-case violation bounds
$1023 / 2048 = 0.49951171875$ and $1023 / 1024 = 0.9990234375$. -/
theorem flagship_2048_1023_certificate :
    stepOut (sharpOp 2048 1023) = 0 ∧
    stepOut (signedOp 2048 1023) = 0 ∧
    worstLB (sharpKernel 2048 1023) = 1023 / 2048 ∧
    worstLB (signedKernel 2048 1023) = 1023 / 1024 ∧
    ¬ IsAdmissible (sharpOp 2048 1023) ∧
    ¬ IsAdmissible (signedOp 2048 1023) := by
  have hK : 2048 / 2 - 1 = 1023 := by omega
  obtain ⟨hs1, hs2, hw1, _, hw2, _, hna1, hna2⟩ :=
    nyquist_blind_spot_separation (N := 2048) ⟨512, rfl⟩
  rw [hK] at hs1 hs2 hw1 hw2 hna1 hna2
  refine ⟨hs1, hs2, ?_, ?_, hna1, hna2⟩
  · rw [hw1]; norm_num
  · rw [hw2]; norm_num

private lemma sum_zmod_four_eq (f : ZMod 4 → ℝ) :
    ∑ m : ZMod 4, f m = f 0 + f 1 + f 2 + f 3 := by
  have hm : ∑ m : ZMod 4, f m = ∑ m : ZMod 4, f (m.val : ZMod 4) :=
    Finset.sum_congr rfl fun m _ ↦ by rw [ZMod.natCast_zmod_val]
  rw [hm, sum_zmod_eq_sum_range (fun k ↦ f (k : ZMod 4))]
  simp [Finset.sum_range_succ, add_assoc]

private lemma sharpOp_four_one_apply (x : ZMod 4 → ℝ) (n : ZMod 4) :
    sharpOp 4 1 x n = (3 * x n + x (n - 1) - x (n - 2) + x (n - 3)) / 4 := by
  have hEven : Even 4 := ⟨2, rfl⟩
  have hker (m : ZMod 4) : sharpKernel 4 1 m =
      (Pi.single 0 (1 : ℝ) : ZMod 4 → ℝ) m - (-1 : ℝ) ^ m.val / 4 := by
    simpa using sharpKernel_nyquist_sub_one hEven m
  have h10 : (1 : ZMod 4) ≠ 0 := by decide
  have h20 : (2 : ZMod 4) ≠ 0 := by decide
  have h30 : (3 : ZMod 4) ≠ 0 := by decide
  have hv1 : (1 : ZMod 4).val = 1 := rfl
  have hv2 : (2 : ZMod 4).val = 2 := rfl
  have hv3 : (3 : ZMod 4).val = 3 := rfl
  rw [sharpOp_def, convOp_apply, sum_zmod_four_eq, hker 0, hker 1, hker 2, hker 3,
    Pi.single_eq_same, Pi.single_eq_of_ne h10, Pi.single_eq_of_ne h20, Pi.single_eq_of_ne h30,
    ZMod.val_zero, hv1, hv2, hv3, sub_zero]
  ring

/-- Counterexample on $\mathbb{Z}_4$ at $K = 1$: `sharpKernel 4 1` has unit mass and negative mass
$S_- = -1 / 4 < 0$, yet no single input $x \in [0, 1]^4$ simultaneously achieves
$\min_n (T_h x)(n) \le S_-$ and $\max_n (T_h x)(n) \ge 1 - S_-$. -/
theorem no_single_witness_sharpOp_four :
    (∑ m : ZMod 4, sharpKernel 4 1 m = 1) ∧
    negMass (sharpKernel 4 1) = -1 / 4 ∧
    ¬ ∃ x ∈ Set.Icc (0 : ZMod 4 → ℝ) 1,
        signalMin (sharpOp 4 1 x) ≤ negMass (sharpKernel 4 1) ∧
        1 - negMass (sharpKernel 4 1) ≤ signalMax (sharpOp 4 1 x) := by
  have hEven : Even 4 := ⟨2, rfl⟩
  have hneg : negMass (sharpKernel 4 1) = -1 / 4 := by
    have h := negMass_sharpKernel_nyquist_sub_one' hEven; linarith
  refine ⟨sum_sharpKernel_nyquist_sub_one hEven, hneg, ?_⟩
  rintro ⟨x, hx, hmin, hmax⟩
  have hx0 (i : ZMod 4) : 0 ≤ x i := hx.1 i
  have hx1 (i : ZMod 4) : x i ≤ 1 := hx.2 i
  rw [hneg, signalMin_le_iff] at hmin
  rw [hneg, le_signalMax_iff] at hmax
  obtain ⟨n₁, hn₁⟩ := hmin
  obtain ⟨n₂, hn₂⟩ := hmax
  rw [sharpOp_four_one_apply] at hn₁ hn₂
  have hshift (n : ZMod 4) :
      ∑ i : ZMod 4, x i = x n + x (n - 1) + x (n - 2) + x (n - 3) := by
    rw [← Equiv.sum_comp (Equiv.subLeft n) x, sum_zmod_four_eq]
    simp only [Equiv.subLeft_apply, sub_zero]
  have hsum1 : ∑ i : ZMod 4, x i ≤ 1 := by rw [hshift n₁]; linarith [hx0 n₁, hx1 (n₁ - 2)]
  have hsum2 : 3 ≤ ∑ i : ZMod 4, x i := by rw [hshift n₂]; linarith [hx1 n₂, hx0 (n₂ - 2)]
  linarith

/-- Binary-cube specialization on $\mathbb{Z}_4$ at $K = 1$: no single binary signal
$x \in \{0, 1\}^4$ simultaneously achieves $\min_n (T_h x)(n) \le S_-$ and
$\max_n (T_h x)(n) \ge 1 - S_-$ for $h = h_{\mathrm{sharp}}$. -/
theorem no_single_binary_witness_sharpOp_four :
    ¬ ∃ x : ZMod 4 → ℝ,
        IsBinarySignal x ∧
        signalMin (sharpOp 4 1 x) ≤ negMass (sharpKernel 4 1) ∧
        1 - negMass (sharpKernel 4 1) ≤ signalMax (sharpOp 4 1 x) := by
  rintro ⟨x, hxbin, hmin, hmax⟩
  exact no_single_witness_sharpOp_four.2.2 ⟨x, hxbin.mem_Icc, hmin, hmax⟩

end BenchmarkAndCounterexample

end Papers.arxiv_2602_20185
