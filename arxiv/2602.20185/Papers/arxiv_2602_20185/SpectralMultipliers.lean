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

import TauCeti.Data.ZMod.ValMinAbs

/-!
# Spectral Multipliers, Fejér Positivity, and Cutoff Sweep (`arXiv:2602.20185v1`)

This module develops the discrete Fourier multiplier theory for periodic spectral averaging
operators on `ZMod N`, establishes symmetry, DC normalization, and linear identities for the three
canonical cutoff families (sharp Dirichlet truncation, Fejér/Cesàro averaging, and signed spectral
control), proves pointwise nonnegativity and unit-interval admissibility of Fejér averaging across
the cutoff sweep via its squared exponential-sum representation, and proves first-mode positivity
rigidity together with non-admissibility and certified negative-mass bounds for sharp and signed
truncations across every nontrivial cutoff `1 ≤ K < N / 2`.

## Main declarations

* `Papers.arxiv_2602_20185.im_invDFT_of_even`,
  `Papers.arxiv_2602_20185.dft_spectralKernel_of_even`,
  `Papers.arxiv_2602_20185.dft_spectralOp_of_even`,
  `Papers.arxiv_2602_20185.unitaryDFT_symm_mul_unitaryDFT_of_even`: Fourier inversion, DC sum,
  convolution diagonalization, and unitary DFT representation for even real multipliers.
* `Papers.arxiv_2602_20185.signedKernel_eq_two_smul_sharpKernel_sub_single`,
  `Papers.arxiv_2602_20185.signedOp_eq_two_smul_sharpOp_sub_id`: symmetry, unit-mass
  normalization, and exact linear relations among the canonical cutoff families.
* `Papers.arxiv_2602_20185.fejerKernel_eq_norm_sum_sq`,
  `Papers.arxiv_2602_20185.fejerKernel_nonneg`,
  `Papers.arxiv_2602_20185.isAdmissible_fejerOp`,
  `Papers.arxiv_2602_20185.kernelMin_fejerKernel_eq_zero_of_even_odd`: squared-norm kernel
  identity, pointwise positivity, admissibility, and vanishing diagnostics for Fejér averaging.
* `Papers.arxiv_2602_20185.spectralKernel_eq_single_of_nonneg_of_dft_one`,
  `Papers.arxiv_2602_20185.not_isAdmissible_sharpOp`,
  `Papers.arxiv_2602_20185.not_isAdmissible_signedOp`,
  `Papers.arxiv_2602_20185.isAdmissible_sharpOp_iff_of_one_le`,
  `Papers.arxiv_2602_20185.cutoff_sweep_dichotomy`: first-mode rigidity, exact Nyquist threshold,
  and full-sweep non-admissibility of sharp and signed spectral truncations.

## Source correspondence

* `Paper_1_StepResponse.tex`, `\label{sec:spectral}` (L352–385) & `\label{sec:ops-diag}`
  (L933–978): `im_invDFT_of_even`, `ofReal_spectralKernel_of_even`, `dft_spectralKernel_of_even`,
  `sum_spectralKernel_of_even`, `preservesConstants_spectralOp_iff_of_even`,
  `dft_spectralOp_of_even`, `spectralOp_eq_re_invDFT_of_even`,
  `unitaryDFT_symm_mul_unitaryDFT_of_even`, `fejerMultiplier_eq_ite`, `sum_sharpKernel`,
  `sum_fejerKernel`, `sum_signedKernel`, `signedOp_eq_two_smul_sharpOp_sub_id`.
* `Paper_1_StepResponse.tex`, `\label{sec:quantitative}` (L582–585), `\label{sec:certified-sweep}`
  (L795–799), & `\label{sec:full-sweep}` (L1036–1040): `fejerKernel_eq_norm_sum_sq`,
  `fejerKernel_nonneg`, `isAdmissible_fejerOp`, `kernelMin_fejerKernel_nonneg`,
  `kernelMin_fejerKernel_eq_zero_of_even_odd`, `negMass_fejerKernel`, `worstLB_fejerKernel`,
  `stepOut_fejerOp`, `stepOutLower_fejerOp`.
* `Paper_1_StepResponse.tex`, `\label{sec:contributions}` (L164–166), `\label{sec:spectral}`
  (L381–384), `\label{sec:certified-sweep}` (L800–809), & `\label{sec:full-sweep}` (L1041–1047):
  `spectralKernel_eq_single_of_nonneg_of_dft_one`, `exists_sharpKernel_lt_zero`,
  `not_isAdmissible_sharpOp`, `not_isAdmissible_signedOp`,
  `two_mul_worstLB_sharpKernel_le_worstLB_signedKernel`, `cutoff_sweep_dichotomy`.

## Formalization notes

None.
-/

public section

open scoped BigOperators InnerProductSpace Matrix ZMod

namespace Papers.arxiv_2602_20185

/-! ### Linearity and Fourier Multiplier Theory for Even Real Multipliers -/

section FourierMultipliers

variable {N : ℕ} [NeZero N]

private lemma star_stdAddChar (x : ZMod N) :
    star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  have hnorm : ‖(ZMod.stdAddChar x : ℂ)‖ = 1 := ZMod.stdAddChar.norm_apply x
  have hne : (ZMod.stdAddChar x : ℂ) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hnorm; norm_num at hnorm
  apply mul_left_cancel₀ hne
  have h1 : ZMod.stdAddChar x * star (ZMod.stdAddChar x) = 1 := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; norm_num
  have h2 : ZMod.stdAddChar x * ZMod.stdAddChar (-x) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  exact h1.trans h2.symm

/-- Linearity of `spectralKernel` under pointwise addition of real multipliers. -/
theorem spectralKernel_add (H₁ H₂ : ZMod N → ℝ) :
    spectralKernel (H₁ + H₂) = spectralKernel H₁ + spectralKernel H₂ := by
  ext n
  rw [spectralKernel_apply, Pi.add_apply, spectralKernel_apply, spectralKernel_apply]
  have hcast : (fun k : ZMod N ↦ ((H₁ + H₂) k : ℂ)) =
      (fun k : ZMod N ↦ (H₁ k : ℂ)) + fun k : ZMod N ↦ (H₂ k : ℂ) := by ext k; simp
  rw [hcast, ZMod.dft.symm.map_add, Pi.add_apply, Complex.add_re]

/-- Real scalar homogeneity of `spectralKernel`. -/
theorem spectralKernel_smul (c : ℝ) (H : ZMod N → ℝ) :
    spectralKernel (c • H) = c • spectralKernel H := by
  ext n
  rw [spectralKernel_apply, Pi.smul_apply, spectralKernel_apply, smul_eq_mul]
  have hcast : (fun k : ZMod N ↦ ((c • H) k : ℂ)) = (c : ℂ) • fun k : ZMod N ↦ (H k : ℂ) := by
    ext k; simp
  rw [hcast, ZMod.dft.symm.map_smul, Pi.smul_apply, smul_eq_mul, Complex.mul_re]; simp

/-- Linearity of `spectralKernel` under pointwise subtraction of real multipliers. -/
theorem spectralKernel_sub (H₁ H₂ : ZMod N → ℝ) :
    spectralKernel (H₁ - H₂) = spectralKernel H₁ - spectralKernel H₂ := by
  have hsub : H₁ - H₂ = H₁ + (-1 : ℝ) • H₂ := by ext k; simp [sub_eq_add_neg]
  rw [hsub, spectralKernel_add, spectralKernel_smul]; ext n; simp [sub_eq_add_neg]

/-- The all-ones frequency multiplier synthesizes the unit impulse kernel $\delta_0$ on `ZMod N`. -/
theorem spectralKernel_const_one : spectralKernel (1 : ZMod N → ℝ) = Pi.single 0 1 := by
  have hdft : 𝓕 (Pi.single (0 : ZMod N) (1 : ℂ)) = fun k : ZMod N ↦ ((1 : ZMod N → ℝ) k : ℂ) := by
    ext k; rw [ZMod.dft_delta]; simp
  ext n; rw [spectralKernel_apply, ← hdft, ZMod.dft.symm_apply_apply]
  by_cases hn : n = 0 <;> simp [hn]

/-- For an even real frequency multiplier $H(-k) = H(k)$ on `ZMod N`, the inverse discrete Fourier
transform $\mathcal{F}^{-1}(H)$ has vanishing imaginary part at every grid point. -/
theorem im_invDFT_of_even {H : ZMod N → ℝ} (hH : ∀ k : ZMod N, H (-k) = H k) (n : ZMod N) :
    (𝓕⁻ (fun k : ZMod N ↦ (H k : ℂ)) n).im = 0 := by
  set z : ℂ := 𝓕⁻ (fun k : ZMod N ↦ (H k : ℂ)) n
  have hstar : star z = z := by
    simp only [z, ZMod.invDFT_apply, smul_eq_mul, Complex.star_def, map_mul, map_inv₀,
      map_natCast, map_sum, Complex.conj_ofReal]
    congr 1
    have hterm : ∑ k : ZMod N, (starRingEnd ℂ) (ZMod.stdAddChar (k * n)) * (H k : ℂ) =
        ∑ k : ZMod N, ZMod.stdAddChar ((-k) * n) * (H k : ℂ) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [← RCLike.star_def, star_stdAddChar, neg_mul]
    rw [hterm]
    exact Fintype.sum_equiv (Equiv.neg (ZMod N)) _ _ fun k ↦ by simp [hH k]
  have him : (star z).im = z.im := congrArg Complex.im hstar
  simp only [Complex.star_def, Complex.conj_im] at him; linarith

/-- For an even real multiplier $H$, `spectralKernel H` coincides pointwise with the full complex
inverse DFT $\mathcal{F}^{-1}(H)$. -/
theorem ofReal_spectralKernel_of_even {H : ZMod N → ℝ}
    (hH : ∀ k : ZMod N, H (-k) = H k) (n : ZMod N) :
    (spectralKernel H n : ℂ) = 𝓕⁻ (fun k : ZMod N ↦ (H k : ℂ)) n := by
  rw [spectralKernel_apply]
  exact Complex.ext (by simp) (by simp [im_invDFT_of_even hH n])

/-- Fourier inversion for `spectralKernel H`: when $H$ is real and even, the discrete Fourier
transform of `spectralKernel H` recovers $H$ at every frequency $k \in \mathbb{Z}_N$. -/
theorem dft_spectralKernel_of_even {H : ZMod N → ℝ}
    (hH : ∀ k : ZMod N, H (-k) = H k) (k : ZMod N) :
    𝓕 (fun n : ZMod N ↦ (spectralKernel H n : ℂ)) k = (H k : ℂ) := by
  rw [funext (ofReal_spectralKernel_of_even hH), ZMod.dft.apply_symm_apply]

/-- For an even real multiplier $H$, the sum of its real-space kernel coefficients equals the
zero-frequency gain $H(0)$. -/
theorem sum_spectralKernel_of_even {H : ZMod N → ℝ} (hH : ∀ k : ZMod N, H (-k) = H k) :
    ∑ n : ZMod N, spectralKernel H n = H 0 := by
  apply Complex.ofReal_injective
  have h0 := dft_spectralKernel_of_even hH 0
  rw [ZMod.dft_apply_zero] at h0; simpa using h0

/-- For an even real multiplier $H$, constant preservation of `spectralOp H` is equivalent to the
DC normalization $H(0) = 1$. -/
theorem preservesConstants_spectralOp_iff_of_even {H : ZMod N → ℝ}
    (hH : ∀ k : ZMod N, H (-k) = H k) :
    PreservesConstants (spectralOp H) ↔ H 0 = 1 := by
  rw [spectralOp_def, preservesConstants_convOp_iff, sum_spectralKernel_of_even hH]

/-- Frequency-domain diagonalization of `spectralOp H`: for an even real multiplier $H$,
$\mathcal{F}(T_H x)(k) = H(k)\,(\mathcal{F} x)(k)$. -/
theorem dft_spectralOp_of_even {H : ZMod N → ℝ}
    (hH : ∀ k : ZMod N, H (-k) = H k) (x : ZMod N → ℝ) (k : ZMod N) :
    𝓕 (fun n : ZMod N ↦ (spectralOp H x n : ℂ)) k =
      (H k : ℂ) * 𝓕 (fun n : ZMod N ↦ (x n : ℂ)) k := by
  have hconv : (fun n : ZMod N ↦ (spectralOp H x n : ℂ)) =
      ZMod.cyclicConv (fun m : ZMod N ↦ (spectralKernel H m : ℂ)) (fun m : ZMod N ↦ (x m : ℂ)) := by
    ext n; rw [spectralOp_def, convOp_apply, ZMod.cyclicConv_apply]; push_cast; rfl
  rw [hconv, ZMod.dft_cyclicConv_apply, dft_spectralKernel_of_even hH]

private lemma ofReal_spectralOp_eq_invDFT_of_even {H : ZMod N → ℝ}
    (hH : ∀ k : ZMod N, H (-k) = H k) (x : ZMod N → ℝ) (n : ZMod N) :
    (spectralOp H x n : ℂ) =
      𝓕⁻ (fun k : ZMod N ↦ (H k : ℂ) * 𝓕 (fun m : ZMod N ↦ (x m : ℂ)) k) n := by
  rw [funext fun k ↦ (dft_spectralOp_of_even hH x k).symm, ZMod.dft.symm_apply_apply]

/-- Inverse-DFT synthesis formula for `spectralOp H` when $H$ is real and even. -/
theorem spectralOp_eq_re_invDFT_of_even {H : ZMod N → ℝ}
    (hH : ∀ k : ZMod N, H (-k) = H k) (x : ZMod N → ℝ) (n : ZMod N) :
    spectralOp H x n =
      (𝓕⁻ (fun k : ZMod N ↦ (H k : ℂ) * 𝓕 (fun m : ZMod N ↦ (x m : ℂ)) k) n).re := by
  simpa using congrArg Complex.re (ofReal_spectralOp_eq_invDFT_of_even hH x n)

/-- Equivalence between the unnormalized circular-convolution operator `spectralOp H` and Fourier
multiplication under the unitary discrete Fourier transform `ZMod.unitaryDFT N`. -/
theorem unitaryDFT_symm_mul_unitaryDFT_of_even {H : ZMod N → ℝ}
    (hH : ∀ k : ZMod N, H (-k) = H k) (x : ZMod N → ℝ) (n : ZMod N) :
    ((ZMod.unitaryDFT N).symm
      (WithLp.toLp 2 fun k : ZMod N ↦
        (H k : ℂ) * ZMod.unitaryDFT N (WithLp.toLp 2 fun m : ZMod N ↦ (x m : ℂ)) k)) n =
      (spectralOp H x n : ℂ) := by
  have hsqrt : (Real.sqrt N : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))).ne'
  rw [ZMod.unitaryDFT_symm_apply, WithLp.ofLp_toLp]
  have hsmul :
      (fun k : ZMod N ↦
        (H k : ℂ) * ZMod.unitaryDFT N (WithLp.toLp 2 fun m : ZMod N ↦ (x m : ℂ)) k) =
        (Real.sqrt N : ℂ)⁻¹ •
          fun k : ZMod N ↦ (H k : ℂ) * 𝓕 (fun m : ZMod N ↦ (x m : ℂ)) k := by
    ext k; rw [ZMod.unitaryDFT_apply, WithLp.ofLp_toLp, Pi.smul_apply, smul_eq_mul]; ring
  rw [hsmul, ZMod.dft.symm.map_smul, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hsqrt,
    ← ofReal_spectralOp_eq_invDFT_of_even hH x n]

end FourierMultipliers

/-! ### Symmetry, DC Normalization, and Linear Identities of Canonical Multipliers -/

section CanonicalMultipliers

/-- Even symmetry of the sharp spectral truncation multiplier. -/
theorem sharpMultiplier_neg (N K : ℕ) (k : ZMod N) :
    sharpMultiplier N K (-k) = sharpMultiplier N K k := by
  rw [sharpMultiplier_apply, sharpMultiplier_apply, ZMod.natAbs_valMinAbs_neg]

/-- Unit DC gain of the sharp spectral truncation multiplier. -/
theorem sharpMultiplier_zero (N K : ℕ) : sharpMultiplier N K 0 = 1 := by
  rw [sharpMultiplier_apply, ZMod.valMinAbs_zero]; simp

/-- Unit-mass identity $\sum_n h_{\mathrm{sharp}}(n) = 1$ for sharp spectral truncation. -/
theorem sum_sharpKernel (N : ℕ) [NeZero N] (K : ℕ) : ∑ n : ZMod N, sharpKernel N K n = 1 := by
  rw [sharpKernel_def, sum_spectralKernel_of_even (sharpMultiplier_neg N K), sharpMultiplier_zero]

/-- Sharp spectral truncation preserves constant signals for every cutoff $K$. -/
theorem preservesConstants_sharpOp (N : ℕ) [NeZero N] (K : ℕ) :
    PreservesConstants (sharpOp N K) := by
  rw [sharpOp_def, preservesConstants_convOp_iff, sum_sharpKernel]

/-- Even symmetry of the Fejér (Cesàro) spectral multiplier. -/
theorem fejerMultiplier_neg (N K : ℕ) (k : ZMod N) :
    fejerMultiplier N K (-k) = fejerMultiplier N K k := by
  rw [fejerMultiplier_apply, fejerMultiplier_apply, ZMod.natAbs_valMinAbs_neg]

/-- Unit DC gain of the Fejér (Cesàro) spectral multiplier. -/
theorem fejerMultiplier_zero (N K : ℕ) : fejerMultiplier N K 0 = 1 := by
  rw [fejerMultiplier_apply, ZMod.valMinAbs_zero]; simp

/-- Equivalence between the positive-part formula $\max\{0, 1 - |k| / (K + 1)\}$ and the piecewise
cutoff formula for `fejerMultiplier`. -/
theorem fejerMultiplier_eq_ite (N K : ℕ) (k : ZMod N) :
    fejerMultiplier N K k =
      if k.valMinAbs.natAbs ≤ K then 1 - (k.valMinAbs.natAbs : ℝ) / ((K : ℝ) + 1) else 0 := by
  rw [fejerMultiplier_apply]
  have hKpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  by_cases hk : k.valMinAbs.natAbs ≤ K
  · simp only [hk, ↓reduceIte, max_eq_right_iff]
    have hkR : (k.valMinAbs.natAbs : ℝ) ≤ (K : ℝ) + 1 := by
      linarith [show (k.valMinAbs.natAbs : ℝ) ≤ (K : ℝ) from Nat.cast_le.mpr hk]
    linarith [(div_le_one hKpos).mpr hkR]
  · simp only [hk, ↓reduceIte, max_eq_left_iff]
    have hgeR : (K : ℝ) + 1 ≤ (k.valMinAbs.natAbs : ℝ) := by
      exact_mod_cast (show K + 1 ≤ k.valMinAbs.natAbs by omega)
    linarith [(one_le_div hKpos).mpr hgeR]

/-- Unit-mass identity $\sum_n h_{\mathrm{fejer}}(n) = 1$ for Fejér spectral averaging. -/
theorem sum_fejerKernel (N : ℕ) [NeZero N] (K : ℕ) : ∑ n : ZMod N, fejerKernel N K n = 1 := by
  rw [fejerKernel_def, sum_spectralKernel_of_even (fejerMultiplier_neg N K), fejerMultiplier_zero]

/-- Fejér spectral averaging preserves constant signals for every cutoff $K$. -/
theorem preservesConstants_fejerOp (N : ℕ) [NeZero N] (K : ℕ) :
    PreservesConstants (fejerOp N K) := by
  rw [fejerOp_def, preservesConstants_convOp_iff, sum_fejerKernel]

/-- Even symmetry of the signed spectral control multiplier. -/
theorem signedMultiplier_neg (N K : ℕ) (k : ZMod N) :
    signedMultiplier N K (-k) = signedMultiplier N K k := by
  rw [signedMultiplier_apply, signedMultiplier_apply, ZMod.natAbs_valMinAbs_neg]

/-- Unit DC gain of the signed spectral control multiplier. -/
theorem signedMultiplier_zero (N K : ℕ) : signedMultiplier N K 0 = 1 := by
  rw [signedMultiplier_apply, ZMod.valMinAbs_zero]; simp

/-- Unit-mass identity $\sum_n h_{\mathrm{signed}}(n) = 1$ for the signed spectral control. -/
theorem sum_signedKernel (N : ℕ) [NeZero N] (K : ℕ) : ∑ n : ZMod N, signedKernel N K n = 1 := by
  rw [signedKernel_def, sum_spectralKernel_of_even (signedMultiplier_neg N K),
    signedMultiplier_zero]

/-- The signed spectral control operator preserves constant signals for every cutoff $K$. -/
theorem preservesConstants_signedOp (N : ℕ) [NeZero N] (K : ℕ) :
    PreservesConstants (signedOp N K) := by
  rw [signedOp_def, preservesConstants_convOp_iff, sum_signedKernel]

/-- Exact multiplier relation $H_{\mathrm{signed}}(k) = 2 H_{\mathrm{sharp}}(k) - 1$. -/
theorem signedMultiplier_eq_two_mul_sharp_sub_one (N K : ℕ) (k : ZMod N) :
    signedMultiplier N K k = 2 * sharpMultiplier N K k - 1 := by
  rw [signedMultiplier_apply, sharpMultiplier_apply]
  by_cases hk : k.valMinAbs.natAbs ≤ K <;> simp only [hk, ↓reduceIte] <;> norm_num

/-- Exact impulse-response relation $h_{\mathrm{signed}} = 2 h_{\mathrm{sharp}} - \delta_0$. -/
theorem signedKernel_eq_two_smul_sharpKernel_sub_single (N : ℕ) [NeZero N] (K : ℕ) :
    signedKernel N K = (2 : ℝ) • sharpKernel N K - Pi.single 0 1 := by
  have hmult : signedMultiplier N K = (2 : ℝ) • sharpMultiplier N K - (1 : ZMod N → ℝ) := by
    ext k; simpa [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using
      signedMultiplier_eq_two_mul_sharp_sub_one N K k
  rw [signedKernel_def, sharpKernel_def, hmult, spectralKernel_sub, spectralKernel_smul,
    spectralKernel_const_one]

/-- Exact operator relation $T_{\mathrm{signed}} = 2 T_{\mathrm{sharp}} - I$. -/
theorem signedOp_eq_two_smul_sharpOp_sub_id (N : ℕ) [NeZero N] (K : ℕ) :
    signedOp N K = (2 : ℝ) • sharpOp N K - LinearMap.id := by
  rw [signedOp_def, sharpOp_def, signedKernel_eq_two_smul_sharpKernel_sub_single, convOp_sub,
    convOp_smul, convOp_single_zero_one]

end CanonicalMultipliers

/-! ### Fejér Kernel Positivity and Admissibility Across the Cutoff Sweep -/

section FejerPositivity

private lemma valMinAbs_intCast_of_mem_Icc {N K : ℕ} (hK : 2 * K < N) {j : ℤ}
    (hj : j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ)) : ((j : ZMod N)).valMinAbs = j := by
  rw [Finset.mem_Icc] at hj
  exact TauCeti.ZMod.valMinAbs_intCast_of_two_mul_natAbs_lt (by omega)

private lemma sum_zmod_eq_sum_Icc_of_two_mul_lt {M : Type*} [AddCommMonoid M]
    {N K : ℕ} [NeZero N] (hK : 2 * K < N) (g : ZMod N → M)
    (hg : ∀ k : ZMod N, K < k.valMinAbs.natAbs → g k = 0) :
    ∑ k : ZMod N, g k = ∑ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), g (j : ZMod N) := by
  let s : Finset ℤ := Finset.Icc (-(K : ℤ)) (K : ℤ)
  have hsub : ∑ k : ZMod N, g k = ∑ k ∈ s.image Int.cast, g k := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ hg k ?_
    by_contra hle; push Not at hle
    exact hk (Finset.mem_image.mpr ⟨k.valMinAbs, Finset.mem_Icc.mpr (by omega),
      ZMod.coe_valMinAbs k⟩)
  rw [hsub, Finset.sum_image]
  intro j₁ hj₁ j₂ hj₂ heq
  have hval := congrArg ZMod.valMinAbs heq
  rwa [valMinAbs_intCast_of_mem_Icc hK hj₁, valMinAbs_intCast_of_mem_Icc hK hj₂] at hval

private lemma sum_range_product_sub {M : Type*} [AddCommMonoid M] (K : ℕ) (f : ℤ → M) :
    ∑ a ∈ Finset.range (K + 1), ∑ b ∈ Finset.range (K + 1), f ((a : ℤ) - (b : ℤ)) =
      ∑ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), (K + 1 - j.natAbs) • f j := by
  induction K with
  | zero => simp
  | succ K ih =>
      rw [Finset.sum_range_succ]
      have hinner :
          ∑ x ∈ Finset.range (K + 1), ∑ y ∈ Finset.range (K + 2), f ((x : ℤ) - (y : ℤ)) =
            (∑ x ∈ Finset.range (K + 1), ∑ y ∈ Finset.range (K + 1), f ((x : ℤ) - (y : ℤ))) +
              ∑ x ∈ Finset.range (K + 1), f ((x : ℤ) - ((K + 1 : ℕ) : ℤ)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_range_succ _ (K + 1)
      rw [hinner, ih, add_assoc]
      have hneg : ∑ x ∈ Finset.range (K + 1), f ((x : ℤ) - ((K + 1 : ℕ) : ℤ)) =
          ∑ j ∈ Finset.Icc (-((K + 1 : ℕ) : ℤ)) (-1), f j := by
        refine Finset.sum_nbij (fun x : ℕ ↦ (x : ℤ) - ((K + 1 : ℕ) : ℤ)) ?_ ?_ ?_ fun _ _ ↦ rfl
        · intro x hx; rw [Finset.mem_range] at hx; rw [Finset.mem_Icc]; omega
        · intro x₁ _ x₂ _ heq; dsimp only at heq; omega
        · intro j hj; simp only [Finset.mem_coe, Finset.mem_Icc, Set.mem_image, Finset.mem_range]
            at hj ⊢; refine ⟨(j + (K + 1 : ℕ)).toNat, ?_, ?_⟩ <;> omega
      have hpos : ∑ y ∈ Finset.range (K + 2), f (((K + 1 : ℕ) : ℤ) - (y : ℤ)) =
          ∑ j ∈ Finset.Icc 0 ((K + 1 : ℕ) : ℤ), f j := by
        refine Finset.sum_nbij (fun y : ℕ ↦ ((K + 1 : ℕ) : ℤ) - (y : ℤ)) ?_ ?_ ?_ fun _ _ ↦ rfl
        · intro y hy; rw [Finset.mem_range] at hy; rw [Finset.mem_Icc]; omega
        · intro y₁ _ y₂ _ heq; dsimp only at heq; omega
        · intro j hj; simp only [Finset.mem_coe, Finset.mem_Icc, Set.mem_image, Finset.mem_range]
            at hj ⊢; refine ⟨(((K + 1 : ℕ) : ℤ) - j).toNat, ?_, ?_⟩ <;> omega
      have hborder : (∑ j ∈ Finset.Icc (-((K + 1 : ℕ) : ℤ)) (-1), f j) +
            ∑ j ∈ Finset.Icc 0 ((K + 1 : ℕ) : ℤ), f j =
          ∑ j ∈ Finset.Icc (-((K + 1 : ℕ) : ℤ)) ((K + 1 : ℕ) : ℤ), f j := by
        have hdisj : Disjoint (Finset.Icc (-((K + 1 : ℕ) : ℤ)) (-1))
            (Finset.Icc 0 ((K + 1 : ℕ) : ℤ)) := Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ by
          rw [Finset.mem_Icc] at hj₁ hj₂; omega
        have hunion : Finset.Icc (-((K + 1 : ℕ) : ℤ)) (-1) ∪ Finset.Icc 0 ((K + 1 : ℕ) : ℤ) =
            Finset.Icc (-((K + 1 : ℕ) : ℤ)) ((K + 1 : ℕ) : ℤ) := by
          ext j; simp only [Finset.mem_union, Finset.mem_Icc]; omega
        rw [← Finset.sum_union hdisj, hunion]
      have hext : ∑ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), (K + 1 - j.natAbs) • f j =
          ∑ j ∈ Finset.Icc (-((K + 1 : ℕ) : ℤ)) ((K + 1 : ℕ) : ℤ), (K + 1 - j.natAbs) • f j := by
        refine Finset.sum_subset (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
          fun j hj hnot ↦ ?_
        rw [Finset.mem_Icc] at hj hnot; rw [show K + 1 - j.natAbs = 0 by omega, zero_smul]
      rw [hneg, hpos, hborder, hext, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      rw [← succ_nsmul, show K + 1 - j.natAbs + 1 = K + 1 + 1 - j.natAbs by omega]

variable {N : ℕ} [NeZero N] {K : ℕ}

/-- Exact squared-norm representation of the Fejér impulse response for $2K < N$:
$$h_{\mathrm{fejer}}(n) = \frac{1}{N(K + 1)} \left|\sum_{m=0}^K e^{2\pi i m n / N}\right|^2.$$ -/
theorem fejerKernel_eq_norm_sum_sq (hK : 2 * K < N) (n : ZMod N) :
    fejerKernel N K n =
      ((N : ℝ) * ((K : ℝ) + 1))⁻¹ *
        ‖∑ m ∈ Finset.range (K + 1), ZMod.stdAddChar ((m : ZMod N) * n)‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [fejerKernel_def, ofReal_spectralKernel_of_even (fejerMultiplier_neg N K) n,
    ZMod.invDFT_apply]; simp only [smul_eq_mul]
  set S : ℂ := ∑ m ∈ Finset.range (K + 1), ZMod.stdAddChar ((m : ZMod N) * n)
  have hnorm : ((‖S‖ ^ 2 : ℝ) : ℂ) = S * star S := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, RCLike.star_def]
  have hS_expand : S * star S = ∑ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
      ((K + 1 - j.natAbs : ℕ) : ℂ) * ZMod.stdAddChar ((j : ZMod N) * n) := by
    have hprod : S * star S = ∑ a ∈ Finset.range (K + 1), ∑ b ∈ Finset.range (K + 1),
        ZMod.stdAddChar ((((a : ℤ) - (b : ℤ) : ℤ) : ZMod N) * n) := by
      simp only [S, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [star_stdAddChar, ← AddChar.map_add_eq_mul]; congr 1; push_cast; ring
    rw [hprod, sum_range_product_sub K (fun j : ℤ ↦ ZMod.stdAddChar ((j : ZMod N) * n))]
    exact Finset.sum_congr rfl fun j _ ↦ nsmul_eq_mul _ _
  have hzmod : ∑ k : ZMod N, ZMod.stdAddChar (k * n) * (fejerMultiplier N K k : ℂ) =
      ((K : ℂ) + 1)⁻¹ * (S * star S) := by
    rw [sum_zmod_eq_sum_Icc_of_two_mul_lt hK _ (fun k hk ↦ by
      rw [fejerMultiplier_eq_ite]; simp [not_le.mpr hk]), hS_expand, Finset.mul_sum]
    have hK1 : ((K : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero K
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjval : ((j : ZMod N)).valMinAbs = j := valMinAbs_intCast_of_mem_Icc hK hj
    rw [Finset.mem_Icc] at hj
    have hjle : j.natAbs ≤ K := by omega
    rw [fejerMultiplier_eq_ite, hjval]; simp only [hjle, ↓reduceIte]
    have hsub : ((K + 1 - j.natAbs : ℕ) : ℂ) = ((K : ℂ) + 1) - (j.natAbs : ℂ) := by
      have hcast : ((K + 1 - j.natAbs : ℕ) : ℝ) = (K : ℝ) + 1 - (j.natAbs : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; rfl
      exact_mod_cast hcast
    rw [hsub]; push_cast; field_simp [hK1]
  rw [hzmod, mul_inv, Complex.ofReal_mul, ← hnorm]; push_cast; ring

/-- Pointwise nonnegativity of the Fejér impulse response across the cutoff sweep $2K < N$. -/
theorem fejerKernel_nonneg (hK : 2 * K < N) (n : ZMod N) : 0 ≤ fejerKernel N K n := by
  rw [fejerKernel_eq_norm_sum_sq hK n]; positivity

/-- Unit-interval admissibility of Fejér spectral averaging across the cutoff sweep $2K < N$. -/
theorem isAdmissible_fejerOp (hK : 2 * K < N) : IsAdmissible (fejerOp N K) := by
  rw [fejerOp_def, convOp_isAdmissible_iff]; exact ⟨sum_fejerKernel N K, fejerKernel_nonneg hK⟩

/-- Nonnegativity of the minimum kernel entry $k_{\min}(h_{\mathrm{fejer}})$ for $2K < N$. -/
theorem kernelMin_fejerKernel_nonneg (hK : 2 * K < N) : 0 ≤ kernelMin (fejerKernel N K) :=
  kernelMin_nonneg_iff.mpr (fejerKernel_nonneg hK)

private lemma sum_neg_one_pow_two_mul (t : ℕ) :
    ∑ m ∈ Finset.range (2 * t), (-1 : ℂ) ^ m = 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [show 2 * (t + 1) = 2 * t + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        ih, zero_add, pow_succ]; ring

/-- When $N$ is even, $K$ is odd, and $2K < N$, the Fejér impulse response vanishes at the
half-period grid index `nyquistFreq N`. -/
theorem fejerKernel_nyquistFreq_eq_zero_of_even_odd
    (hEven : Even N) (hOdd : Odd K) (hK : 2 * K < N) :
    fejerKernel N K (nyquistFreq N) = 0 := by
  rw [fejerKernel_eq_norm_sum_sq hK (nyquistFreq N)]
  have h2 : 2 * (N / 2) = N := by obtain ⟨m, rfl⟩ := hEven; omega
  have hhalf : ZMod.stdAddChar (nyquistFreq N) = -1 := by
    rw [nyquistFreq_def]; exact ZMod.stdAddChar_half_period h2
  have hterm (m : ℕ) : ZMod.stdAddChar ((m : ZMod N) * nyquistFreq N) = (-1 : ℂ) ^ m := by
    induction m with
    | zero => simp
    | succ m ih => push_cast; rw [add_mul, one_mul, AddChar.map_add_eq_mul, ih, hhalf, pow_succ]
  have hsum : ∑ m ∈ Finset.range (K + 1), ZMod.stdAddChar ((m : ZMod N) * nyquistFreq N) = 0 := by
    simp_rw [hterm]; obtain ⟨q, rfl⟩ := hOdd
    rw [show 2 * q + 1 + 1 = 2 * (q + 1) by omega]; exact sum_neg_one_pow_two_mul (q + 1)
  rw [hsum, norm_zero]; norm_num

/-- When $N$ is even, $K$ is odd, and $2K < N$, the minimum Fejér kernel entry equals zero
($k_{\min}(h_{\mathrm{fejer}}) = 0$). -/
theorem kernelMin_fejerKernel_eq_zero_of_even_odd
    (hEven : Even N) (hOdd : Odd K) (hK : 2 * K < N) :
    kernelMin (fejerKernel N K) = 0 := by
  apply le_antisymm _ (kernelMin_fejerKernel_nonneg hK)
  rw [kernelMin_def, ← fejerKernel_nyquistFreq_eq_zero_of_even_odd hEven hOdd hK]
  exact signalMin_le (fejerKernel N K) (nyquistFreq N)

/-- Vanishing negative kernel mass $S_-(h_{\mathrm{fejer}}) = 0$ across the sweep $2K < N$. -/
theorem negMass_fejerKernel (hK : 2 * K < N) : negMass (fejerKernel N K) = 0 :=
  negMass_eq_zero_iff.mpr (fejerKernel_nonneg hK)

/-- Vanishing worst-case violation bound $\mathrm{LB}(h_{\mathrm{fejer}}) = 0$ for $2K < N$. -/
theorem worstLB_fejerKernel (hK : 2 * K < N) : worstLB (fejerKernel N K) = 0 :=
  worstLB_eq_zero_iff.mpr (fejerKernel_nonneg hK)

/-- Vanishing upper-step overshoot $\mathrm{step\_out}(T_{\mathrm{fejer}}) = 0$ for $2K < N$. -/
theorem stepOut_fejerOp (hK : 2 * K < N) : stepOut (fejerOp N K) = 0 :=
  (isAdmissible_fejerOp hK).stepOut_eq_zero

/-- Vanishing lower-step overshoot for Fejér spectral averaging across $2K < N$. -/
theorem stepOutLower_fejerOp (hK : 2 * K < N) : stepOutLower (fejerOp N K) = 0 :=
  (isAdmissible_fejerOp hK).stepOutLower_eq_zero

end FejerPositivity

/-! ### First-Mode Rigidity and Sharp/Signed Non-Admissibility Across the Cutoff Sweep -/

section SharpSignedSweep

/-- First-mode positivity rigidity on `ZMod N`: if an even real multiplier $H$ satisfies
$H(0) = 1$, $H(1) = 1$, and its impulse response `spectralKernel H` is entrywise nonnegative, then
`spectralKernel H` is the unit point mass $\delta_0$ and $H(k) = 1$ for every $k \in \mathbb{Z}_N$.
-/
theorem spectralKernel_eq_single_of_nonneg_of_dft_one {N : ℕ} [NeZero N] {H : ZMod N → ℝ}
    (hH : ∀ k : ZMod N, H (-k) = H k) (hH0 : H 0 = 1) (hH1 : H 1 = 1)
    (hnonneg : ∀ n : ZMod N, 0 ≤ spectralKernel H n) :
    spectralKernel H = Pi.single 0 1 ∧ ∀ k : ZMod N, H k = 1 := by
  have hsum : ∑ n : ZMod N, spectralKernel H n = 1 := by
    rw [sum_spectralKernel_of_even hH, hH0]
  have hdft1 : ∑ n : ZMod N, (ZMod.stdAddChar (-n)).re * spectralKernel H n = 1 := by
    have h1 := congrArg Complex.re (dft_spectralKernel_of_even hH 1)
    rw [ZMod.dft_apply, hH1, Complex.ofReal_one, Complex.one_re, Complex.re_sum] at h1
    refine (Finset.sum_congr rfl fun n _ ↦ ?_).trans h1
    rw [mul_one, smul_eq_mul, Complex.mul_re]; simp
  have hdiff : ∑ n : ZMod N, (1 - (ZMod.stdAddChar (-n)).re) * spectralKernel H n = 0 := by
    have hexpand : ∑ n : ZMod N, (1 - (ZMod.stdAddChar (-n)).re) * spectralKernel H n =
        (∑ n : ZMod N, spectralKernel H n) -
          ∑ n : ZMod N, (ZMod.stdAddChar (-n)).re * spectralKernel H n := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun n _ ↦ by ring
    rw [hexpand, hsum, hdft1, sub_self]
  have hterm_zero : ∀ n : ZMod N, (1 - (ZMod.stdAddChar (-n)).re) * spectralKernel H n = 0 := by
    intro n
    refine (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ ?_).mp hdiff n (Finset.mem_univ n)
    have hre : (ZMod.stdAddChar (-m)).re ≤ 1 :=
      (Complex.re_le_norm _).trans_eq (ZMod.stdAddChar.norm_apply (-m))
    exact mul_nonneg (by linarith) (hnonneg m)
  have hvanish : ∀ n : ZMod N, n ≠ 0 → spectralKernel H n = 0 := by
    intro n hn
    rcases mul_eq_zero.mp (hterm_zero n) with hre1 | hkn
    · exfalso
      have hre : (ZMod.stdAddChar (-n)).re = 1 := by linarith
      have hnsq : Complex.normSq (ZMod.stdAddChar (-n)) = 1 := by
        rw [Complex.normSq_eq_norm_sq, ZMod.stdAddChar.norm_apply (-n)]; norm_num
      rw [Complex.normSq_apply, hre] at hnsq
      have him : (ZMod.stdAddChar (-n)).im = 0 :=
        mul_self_eq_zero.mp (by linarith : (ZMod.stdAddChar (-n)).im * _ = 0)
      have hchar1 : ZMod.stdAddChar (-n) = ZMod.stdAddChar (0 : ZMod N) := by
        rw [AddChar.map_zero_eq_one]; exact Complex.ext hre him
      exact hn (neg_eq_zero.mp (ZMod.injective_stdAddChar hchar1))
    · exact hkn
  have hker : spectralKernel H = Pi.single 0 1 := by
    have h0 : spectralKernel H 0 = 1 := by
      rw [← hsum, Finset.sum_eq_single 0]
      · exact fun n _ hn ↦ hvanish n hn
      · exact fun hmem ↦ absurd (Finset.mem_univ 0) hmem
    ext n; by_cases hn : n = 0
    · subst hn; rw [h0]; simp
    · rw [hvanish n hn, Pi.single_eq_of_ne hn]
  refine ⟨hker, fun k ↦ ?_⟩
  apply Complex.ofReal_injective
  rw [← dft_spectralKernel_of_even hH k, hker]
  have hcast : (fun n : ZMod N ↦ ((Pi.single 0 (1 : ℝ) : ZMod N → ℝ) n : ℂ)) =
      Pi.single (0 : ZMod N) (1 : ℂ) := by ext n; by_cases hn : n = 0 <;> simp [hn]
  rw [hcast, ZMod.dft_delta]; simp

/-- Closed-form peak value $h_{\mathrm{sharp}}(0) = (2K + 1) / N$ whenever $2K < N$. -/
theorem sharpKernel_zero {N : ℕ} [NeZero N] {K : ℕ} (hK : 2 * K < N) :
    sharpKernel N K 0 = (2 * (K : ℝ) + 1) / (N : ℝ) := by
  apply Complex.ofReal_injective
  rw [sharpKernel_def, ofReal_spectralKernel_of_even (sharpMultiplier_neg N K) 0,
    ZMod.invDFT_apply]; simp only [smul_eq_mul]
  have hsum :
      ∑ k : ZMod N, ZMod.stdAddChar (k * 0) * (sharpMultiplier N K k : ℂ) = 2 * (K : ℂ) + 1 := by
    have hsimp : ∑ k : ZMod N, ZMod.stdAddChar (k * 0) * (sharpMultiplier N K k : ℂ) =
        ∑ k : ZMod N, (sharpMultiplier N K k : ℂ) := Finset.sum_congr rfl fun k _ ↦ by simp
    rw [hsimp, sum_zmod_eq_sum_Icc_of_two_mul_lt hK _ (fun k hk ↦ by
      simp [sharpMultiplier_apply, not_le.mpr hk])]
    have hones : ∑ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), (sharpMultiplier N K (j : ZMod N) : ℂ) =
        ∑ _j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), (1 : ℂ) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjval := valMinAbs_intCast_of_mem_Icc hK hj
      rw [Finset.mem_Icc] at hj
      simp [sharpMultiplier_apply, hjval, show j.natAbs ≤ K by omega]
    rw [hones, Finset.sum_const, Int.card_Icc,
      show ((K : ℤ) + 1 - -(K : ℤ)).toNat = 2 * K + 1 by omega, nsmul_one]
    push_cast; ring
  rw [hsum]; push_cast; ring

/-- Strict positivity of the origin impulse response $h_{\mathrm{sharp}}(0) > 0$ for every cutoff
$K$. -/
theorem sharpKernel_zero_pos (N : ℕ) [NeZero N] (K : ℕ) : 0 < sharpKernel N K 0 := by
  have heq : sharpKernel N K 0 = (N : ℝ)⁻¹ * ∑ k : ZMod N, sharpMultiplier N K k := by
    have h0 := congrArg Complex.re (ofReal_spectralKernel_of_even (sharpMultiplier_neg N K) 0)
    rw [← sharpKernel_def] at h0
    simp only [Complex.ofReal_re, ZMod.invDFT_apply, mul_zero, AddChar.map_zero_eq_one,
      smul_eq_mul, one_mul] at h0
    rw [h0]
    have hcast : (∑ j : ZMod N, (sharpMultiplier N K j : ℂ)) =
        ((∑ j : ZMod N, sharpMultiplier N K j : ℝ) : ℂ) := by push_cast; rfl
    have hN : ((N : ℂ)⁻¹) = (((N : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, hN, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [heq]
  have hNpos : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))
  have hsum_ge : (1 : ℝ) ≤ ∑ k : ZMod N, sharpMultiplier N K k :=
    (sharpMultiplier_zero N K).symm.trans_le
      (Finset.single_le_sum (fun k _ ↦ by rw [sharpMultiplier_apply]; split_ifs <;> norm_num)
        (Finset.mem_univ 0))
  nlinarith

/-- Amplification of negative kernel mass by the signed spectral control:
$S_-(h_{\mathrm{signed}}) \le 2 S_-(h_{\mathrm{sharp}})$. -/
theorem negMass_signedKernel_le_two_mul_negMass_sharpKernel (N : ℕ) [NeZero N] (K : ℕ) :
    negMass (signedKernel N K) ≤ 2 * negMass (sharpKernel N K) := by
  rw [negMass_def, negMass_def, Finset.sum_filter, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  by_cases hm0 : m = 0
  · subst hm0
    have hnot : ¬ sharpKernel N K 0 < 0 := not_lt.mpr (sharpKernel_zero_pos N K).le
    simp only [hnot, ↓reduceIte, mul_zero]
    split_ifs with hs
    · exact hs.le
    · exact le_rfl
  · have hrel : signedKernel N K m = 2 * sharpKernel N K m := by
      simpa [hm0] using congr_fun (signedKernel_eq_two_smul_sharpKernel_sub_single N K) m
    rw [hrel]
    by_cases hlt : sharpKernel N K m < 0
    · have hlt2 : 2 * sharpKernel N K m < 0 := by linarith
      simp only [hlt2, hlt, ↓reduceIte, le_rfl]
    · have hnot2 : ¬ 2 * sharpKernel N K m < 0 := by linarith
      simp only [hnot2, hlt, ↓reduceIte, mul_zero, le_rfl]

/-- Amplification of certified worst-case violation bounds:
$2\,\mathrm{LB}(h_{\mathrm{sharp}}) \le \mathrm{LB}(h_{\mathrm{signed}})$. -/
theorem two_mul_worstLB_sharpKernel_le_worstLB_signedKernel (N : ℕ) [NeZero N] (K : ℕ) :
    2 * worstLB (sharpKernel N K) ≤ worstLB (signedKernel N K) := by
  rw [worstLB_eq_neg_negMass, worstLB_eq_neg_negMass]
  linarith [negMass_signedKernel_le_two_mul_negMass_sharpKernel N K]

/-- The symmetric modular frequency magnitude of `nyquistFreq N` equals `N / 2`. -/
theorem natAbs_valMinAbs_nyquistFreq (N : ℕ) : (nyquistFreq N).valMinAbs.natAbs = N / 2 := by
  rw [nyquistFreq_def, ZMod.valMinAbs_natCast_of_le_half le_rfl, Int.natAbs_natCast]

section CutoffBounds

variable {N : ℕ} [NeZero N] {K : ℕ}

/-- For every nontrivial cutoff $1 \le K < N / 2$, the sharp spectral truncation kernel assumes a
strictly negative value on `ZMod N`. -/
theorem exists_sharpKernel_lt_zero (hK1 : 1 ≤ K) (hKN : K < N / 2) :
    ∃ n : ZMod N, sharpKernel N K n < 0 := by
  by_contra hno; push Not at hno
  have h1 : sharpMultiplier N K 1 = 1 := by
    have hval : ((1 : ℕ) : ZMod N).valMinAbs = 1 :=
      ZMod.valMinAbs_natCast_of_le_half (n := N) (a := 1) (by omega)
    rw [Nat.cast_one] at hval; rw [sharpMultiplier_apply, hval]; simp [hK1]
  have hall := (spectralKernel_eq_single_of_nonneg_of_dft_one (sharpMultiplier_neg N K)
    (sharpMultiplier_zero N K) h1 (by simpa [sharpKernel_def] using hno)).2
  have hnyq := hall (nyquistFreq N)
  have hnot : ¬ N / 2 ≤ K := not_le.mpr hKN
  rw [sharpMultiplier_apply, natAbs_valMinAbs_nyquistFreq] at hnyq
  simp only [hnot, ↓reduceIte] at hnyq; norm_num at hnyq

/-- Strictly negative minimum kernel entry $k_{\min}(h_{\mathrm{sharp}}) < 0$ for
$1 \le K < N / 2$. -/
theorem kernelMin_sharpKernel_lt_zero (hK1 : 1 ≤ K) (hKN : K < N / 2) :
    kernelMin (sharpKernel N K) < 0 :=
  kernelMin_lt_zero_iff.mpr (exists_sharpKernel_lt_zero hK1 hKN)

/-- Strictly negative kernel mass $S_-(h_{\mathrm{sharp}}) < 0$ for $1 \le K < N / 2$. -/
theorem negMass_sharpKernel_lt_zero (hK1 : 1 ≤ K) (hKN : K < N / 2) :
    negMass (sharpKernel N K) < 0 :=
  negMass_lt_zero_iff.mpr (exists_sharpKernel_lt_zero hK1 hKN)

/-- Strictly positive violation bound $\mathrm{LB}(h_{\mathrm{sharp}}) > 0$ for
$1 \le K < N / 2$. -/
theorem worstLB_sharpKernel_pos (hK1 : 1 ≤ K) (hKN : K < N / 2) :
    0 < worstLB (sharpKernel N K) :=
  worstLB_pos_iff.mpr (exists_sharpKernel_lt_zero hK1 hKN)

/-- Non-admissibility of sharp spectral truncation across every cutoff $1 \le K < N / 2$. -/
theorem not_isAdmissible_sharpOp (hK1 : 1 ≤ K) (hKN : K < N / 2) :
    ¬ IsAdmissible (sharpOp N K) := by
  rw [sharpOp_def, convOp_isAdmissible_iff_negMass_eq_zero (sum_sharpKernel N K)]
  exact (negMass_sharpKernel_lt_zero hK1 hKN).ne

/-- Strictly positive violation bound $\mathrm{LB}(h_{\mathrm{signed}}) > 0$ for
$1 \le K < N / 2$. -/
theorem worstLB_signedKernel_pos (hK1 : 1 ≤ K) (hKN : K < N / 2) :
    0 < worstLB (signedKernel N K) := by
  linarith [worstLB_sharpKernel_pos hK1 hKN,
    two_mul_worstLB_sharpKernel_le_worstLB_signedKernel N K]

/-- For every nontrivial cutoff $1 \le K < N / 2$, the signed spectral control kernel assumes a
strictly negative value on `ZMod N`. -/
theorem exists_signedKernel_lt_zero (hK1 : 1 ≤ K) (hKN : K < N / 2) :
    ∃ n : ZMod N, signedKernel N K n < 0 :=
  worstLB_pos_iff.mp (worstLB_signedKernel_pos hK1 hKN)

/-- Strictly negative minimum kernel entry $k_{\min}(h_{\mathrm{signed}}) < 0$ for
$1 \le K < N / 2$. -/
theorem kernelMin_signedKernel_lt_zero (hK1 : 1 ≤ K) (hKN : K < N / 2) :
    kernelMin (signedKernel N K) < 0 :=
  kernelMin_lt_zero_iff.mpr (exists_signedKernel_lt_zero hK1 hKN)

/-- Strictly negative kernel mass $S_-(h_{\mathrm{signed}}) < 0$ for $1 \le K < N / 2$. -/
theorem negMass_signedKernel_lt_zero (hK1 : 1 ≤ K) (hKN : K < N / 2) :
    negMass (signedKernel N K) < 0 :=
  negMass_lt_zero_iff.mpr (exists_signedKernel_lt_zero hK1 hKN)

/-- Non-admissibility of the signed spectral control across every cutoff $1 \le K < N / 2$. -/
theorem not_isAdmissible_signedOp (hK1 : 1 ≤ K) (hKN : K < N / 2) :
    ¬ IsAdmissible (signedOp N K) := by
  rw [signedOp_def, convOp_isAdmissible_iff_negMass_eq_zero (sum_signedKernel N K)]
  exact (negMass_signedKernel_lt_zero hK1 hKN).ne

/-- Above the Nyquist threshold ($N / 2 \le K$), sharp spectral truncation retains every modular
frequency and reduces to the identity operator. -/
theorem sharpOp_eq_id_of_half_le (hK : N / 2 ≤ K) : sharpOp N K = LinearMap.id := by
  have hmult : sharpMultiplier N K = (1 : ZMod N → ℝ) := by
    ext k; simp [sharpMultiplier_apply, le_trans (ZMod.natAbs_valMinAbs_le k) hK]
  rw [sharpOp_def, sharpKernel_def, hmult, spectralKernel_const_one, convOp_single_zero_one]

/-- Above the Nyquist threshold ($N / 2 \le K$), the signed spectral control flips no frequency and
reduces to the identity operator. -/
theorem signedOp_eq_id_of_half_le (hK : N / 2 ≤ K) : signedOp N K = LinearMap.id := by
  rw [signedOp_eq_two_smul_sharpOp_sub_id, sharpOp_eq_id_of_half_le hK]; ext x n; simp [two_mul]

/-- Sharp cutoff threshold characterization: for $1 \le K$, `sharpOp N K` is admissible if and only
if $N / 2 \le K$. -/
theorem isAdmissible_sharpOp_iff_of_one_le (hK1 : 1 ≤ K) :
    IsAdmissible (sharpOp N K) ↔ N / 2 ≤ K := by
  refine ⟨fun hadm ↦ ?_, fun hge ↦ ?_⟩
  · by_contra hlt; exact not_isAdmissible_sharpOp hK1 (not_le.mp hlt) hadm
  · rw [sharpOp_eq_id_of_half_le hge]; exact isAdmissible_id (ZMod N)

/-- Signed cutoff threshold characterization: for $1 \le K$, `signedOp N K` is admissible if and
only if $N / 2 \le K$. -/
theorem isAdmissible_signedOp_iff_of_one_le (hK1 : 1 ≤ K) :
    IsAdmissible (signedOp N K) ↔ N / 2 ≤ K := by
  refine ⟨fun hadm ↦ ?_, fun hge ↦ ?_⟩
  · by_contra hlt; exact not_isAdmissible_signedOp hK1 (not_le.mp hlt) hadm
  · rw [signedOp_eq_id_of_half_le hge]; exact isAdmissible_id (ZMod N)

/-- Full cutoff-sweep dichotomy across every nontrivial spectral cutoff $1 \le K < N / 2$:
Fejér averaging is admissible with zero negative mass and zero step overshoot, whereas both sharp
truncation and signed spectral control are non-admissible with strictly positive certified
violation lower bounds satisfying $2\,\mathrm{LB}(h_{\mathrm{sharp}}) \le
\mathrm{LB}(h_{\mathrm{signed}})$. -/
theorem cutoff_sweep_dichotomy (hK1 : 1 ≤ K) (hKN : K < N / 2) :
    IsAdmissible (fejerOp N K) ∧
    worstLB (fejerKernel N K) = 0 ∧
    stepOut (fejerOp N K) = 0 ∧
    ¬ IsAdmissible (sharpOp N K) ∧
    ¬ IsAdmissible (signedOp N K) ∧
    0 < worstLB (sharpKernel N K) ∧
    2 * worstLB (sharpKernel N K) ≤ worstLB (signedKernel N K) := by
  have h2K : 2 * K < N := by omega
  exact ⟨isAdmissible_fejerOp h2K, worstLB_fejerKernel h2K, stepOut_fejerOp h2K,
    not_isAdmissible_sharpOp hK1 hKN, not_isAdmissible_signedOp hK1 hKN,
    worstLB_sharpKernel_pos hK1 hKN,
    two_mul_worstLB_sharpKernel_le_worstLB_signedKernel N K⟩

end CutoffBounds

end SharpSignedSweep

end Papers.arxiv_2602_20185
