module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manfred Marvin Marchione, Enzo Orsingher,
   "Dirichlet problems and exit distributions for the telegraph process and its planar
   extensions", arXiv:2605.05430, https://arxiv.org/abs/2605.05430. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_05430.PlanarStripSingularKernels

/-!
# Dirichlet Improper Fourier Inversion (`\label{smville}`, `\label{ustarift}`)

Establishes two-sided and one-sided Dirichlet improper-integral Fourier inversion (`\label{smville}`
at `L552, L561` and `\label{ustarift}` at `L575`) for `ũ₁`, `ũ₃*`, `ũ₀`, and `ũ₂` in Section 4 of
`arXiv:2605.05430`, including exact convergence to the jump midpoint at `z = x` for `j = 0, 2`.

## Main declarations

* `tendsto_stripFourierU1_inversion_atTop`, `tendsto_stripFourierU1_inversion_Ioo_atTop`,
  `tendsto_stripFourierU1_inversion_Ioc_atTop`.
* `tendsto_stripFourierU3Cont_inversion_atTop`, `tendsto_stripFourierU3Cont_inversion_Ioo_atTop`,
  `tendsto_stripFourierU3Cont_inversion_Ioc_atTop`.
* `tendsto_stripFourierU0_inversion_atTop`, `tendsto_stripFourierU0_inversion_Ioo_atTop`,
  `tendsto_stripFourierU0_inversion_Ioc_atTop`, `tendsto_stripFourierU0_inversion_at_jump`,
  `tendsto_stripFourierU0_inversion_Ioo_at_jump`.
* `tendsto_stripFourierU2_inversion_atTop`, `tendsto_stripFourierU2_inversion_Ioo_atTop`,
  `tendsto_stripFourierU2_inversion_Ioc_atTop`, `tendsto_stripFourierU2_inversion_at_jump`,
  `tendsto_stripFourierU2_inversion_Ioo_at_jump`.

## Source correspondence

Formalizes Section 4 (`L552, L561, L575`) of `arXiv:2605.05430`:
* `\label{smville}` (`j = 1`) and `\label{ustarift}` (`j = 3*`):
  `tendsto_stripFourierU1_inversion_{atTop,Ioo_atTop,Ioc_atTop}`,
  `tendsto_stripFourierU3Cont_inversion_{atTop,Ioo_atTop,Ioc_atTop}`.
* `\label{smville}` via Dirichlet's test (`j = 0, 2`, on `z ≠ x` and jump midpoint `z = x`):
  `tendsto_stripFourierU{0,2}_inversion_{atTop,Ioo_atTop,Ioc_atTop,at_jump,Ioo_at_jump}`.

-/

public section

noncomputable section

namespace Papers.arxiv_2605_05430

open Filter MeasureTheory Set Topology

section StripFourierDirichletInversion

private lemma integral_neg_self_eq_Ioo_of_conj_even {f : ℝ → ℂ} (hf : Continuous f)
    (heven : ∀ α : ℝ, f (-α) = star (f α)) {R : ℝ} (hR : 0 ≤ R) :
    ((2 * Real.pi : ℂ)⁻¹ * ∫ α in -R..R, f α) =
      ((Real.pi⁻¹ * ∫ α in Set.Ioo (0 : ℝ) R, (f α).re : ℝ) : ℂ) := by
  have him_odd : ∀ α : ℝ, (f (-α)).im = -(f α).im := fun α ↦ by
    rw [heven α, Complex.star_def, Complex.conj_im]
  have hre_even : ∀ α : ℝ, (f (-α)).re = (f α).re := fun α ↦ by
    rw [heven α, Complex.star_def, Complex.conj_re]
  have hre_split : ∫ α in -R..R, (f α).re = 2 * ∫ α in Set.Ioo (0 : ℝ) R, (f α).re := by
    have hint1 : IntervalIntegrable (fun α ↦ (f α).re) volume (-R) 0 :=
      (Complex.continuous_re.comp hf).intervalIntegrable (-R) 0
    have hint2 : IntervalIntegrable (fun α ↦ (f α).re) volume 0 R :=
      (Complex.continuous_re.comp hf).intervalIntegrable 0 R
    have hcomp : ∫ α in (-R)..0, (f α).re = ∫ α in (0 : ℝ)..R, (f α).re := by
      have hneg := intervalIntegral.integral_comp_neg (f := fun α ↦ (f α).re) (a := -R) (b := 0)
      simp only [neg_zero, neg_neg] at hneg
      rw [← hneg]
      exact intervalIntegral.integral_congr fun α _ ↦ (hre_even α).symm
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hcomp, ← two_mul,
      intervalIntegral.integral_of_le hR, integral_Ioc_eq_integral_Ioo]
  have him_zero : ∫ α in -R..R, (f α).im = 0 := by
    have hcomp := intervalIntegral.integral_comp_neg (f := fun α ↦ (f α).im) (a := -R) (b := R)
    simp only [neg_neg] at hcomp
    have hneg_eq : ∫ α in -R..R, (f (-α)).im = - ∫ α in -R..R, (f α).im := by
      simp_rw [him_odd, intervalIntegral.integral_neg]
    linarith [hcomp, hneg_eq]
  have hre_c : (∫ α in -R..R, f α).re = ∫ α in -R..R, (f α).re :=
    (Complex.reCLM.intervalIntegral_comp_comm (hf.intervalIntegrable (-R) R)).symm
  have him_c : (∫ α in -R..R, f α).im = ∫ α in -R..R, (f α).im :=
    (Complex.imCLM.intervalIntegral_comp_comm (hf.intervalIntegrable (-R) R)).symm
  have hc_eq : ∫ α in -R..R, f α =
      ((2 * ∫ α in Set.Ioo (0 : ℝ) R, (f α).re : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [hre_c, hre_split, Complex.ofReal_re]
    · rw [him_c, him_zero, Complex.ofReal_im]
  rw [hc_eq]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast; field_simp [hpi]

private lemma re_eq_real_mul_Ioo_of_conj_even {f : ℝ → ℂ} (hf : Continuous f)
    (heven : ∀ α : ℝ, f (-α) = star (f α)) {R : ℝ} (hR : 0 ≤ R) :
    (2 * Real.pi)⁻¹ * ∫ α in -R..R, (f α).re =
      Real.pi⁻¹ * ∫ α in Set.Ioo (0 : ℝ) R, (f α).re := by
  have hre := congrArg Complex.re (integral_neg_self_eq_Ioo_of_conj_even hf heven hR)
  have hre_c : (∫ α in -R..R, f α).re = ∫ α in -R..R, (f α).re :=
    (Complex.reCLM.intervalIntegral_comp_comm (hf.intervalIntegrable (-R) R)).symm
  have hmul : ((2 * Real.pi : ℂ)⁻¹ * ∫ α in -R..R, f α).re =
      (2 * Real.pi)⁻¹ * (∫ α in -R..R, f α).re := by
    rw [show (2 * Real.pi : ℂ)⁻¹ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul]
  rw [hmul, hre_c, Complex.ofReal_re] at hre
  exact hre

private lemma cexp_mul_conj_even (g : ℝ → ℂ) (hg : ∀ α : ℝ, g (-α) = star (g α)) (x α : ℝ) :
    Complex.exp (-Complex.I * (-α : ℝ) * x) * g (-α) =
      star (Complex.exp (-Complex.I * α * x) * g α) := by
  rw [star_mul, ← hg α, mul_comm]
  congr 1; rw [Complex.star_def, ← Complex.exp_conj]; congr 1
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]; ring

private lemma tendsto_complex_inversion_of_integrable_conj_even {f : ℝ → ℂ} {d : ℝ}
    (hf_int : Integrable f volume) (hf_cont : Continuous f)
    (heven : ∀ α : ℝ, f (-α) = star (f α))
    (hd : (2 * Real.pi)⁻¹ * (∫ α : ℝ, f α).re = d) :
    Tendsto (fun R : ℝ ↦ (2 * Real.pi : ℂ)⁻¹ * ∫ α in -R..R, f α) atTop (𝓝 (d : ℂ)) := by
  have hlim : Tendsto (fun R : ℝ ↦ (2 * Real.pi : ℂ)⁻¹ * ∫ α in -R..R, f α)
      atTop (𝓝 ((2 * Real.pi : ℂ)⁻¹ * ∫ α : ℝ, f α)) :=
    (intervalIntegral_tendsto_integral hf_int tendsto_neg_atTop_atBot tendsto_id).const_mul _
  have him_zero : ((2 * Real.pi : ℂ)⁻¹ * ∫ α : ℝ, f α).im = 0 := by
    have him_lim : Tendsto (fun R : ℝ ↦ ((2 * Real.pi : ℂ)⁻¹ * ∫ α in -R..R, f α).im)
        atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
      rw [integral_neg_self_eq_Ioo_of_conj_even hf_cont heven hR, Complex.ofReal_im]
    exact tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp hlim) him_lim
  have hreal : (2 * Real.pi : ℂ)⁻¹ * ∫ α : ℝ, f α = (d : ℂ) := by
    apply Complex.ext
    · rw [← hd, show (2 * Real.pi : ℂ)⁻¹ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
        Complex.re_ofReal_mul, Complex.ofReal_re]
    · rw [him_zero, Complex.ofReal_im]
  rwa [← hreal]

private lemma tendsto_Ioo_inversion_of_complex_inversion {f : ℝ → ℂ} {d : ℝ}
    (hf_cont : Continuous f) (heven : ∀ α : ℝ, f (-α) = star (f α))
    (hlim : Tendsto (fun R : ℝ ↦ (2 * Real.pi : ℂ)⁻¹ * ∫ α in -R..R, f α)
      atTop (𝓝 (d : ℂ))) :
    Tendsto (fun R : ℝ ↦ Real.pi⁻¹ * ∫ α in Set.Ioo (0 : ℝ) R, (f α).re) atTop (𝓝 d) := by
  have hre_lim := Complex.continuous_re.continuousAt.tendsto.comp hlim
  simp only [Function.comp_def, Complex.ofReal_re] at hre_lim
  refine hre_lim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  rw [integral_neg_self_eq_Ioo_of_conj_even hf_cont heven hR, Complex.ofReal_re]

private lemma tendsto_complex_inversion_of_re_inversion {f : ℝ → ℂ} {d : ℝ}
    (hf_cont : Continuous f) (heven : ∀ α : ℝ, f (-α) = star (f α))
    (hlim : Tendsto (fun R : ℝ ↦ (2 * Real.pi)⁻¹ * ∫ α in -R..R, (f α).re) atTop (𝓝 d)) :
    Tendsto (fun R : ℝ ↦ (2 * Real.pi : ℂ)⁻¹ * ∫ α in -R..R, f α) atTop (𝓝 (d : ℂ)) := by
  have hlim_c := Complex.continuous_ofReal.continuousAt.tendsto.comp hlim
  refine hlim_c.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  rw [integral_neg_self_eq_Ioo_of_conj_even hf_cont heven hR,
    ← re_eq_real_mul_Ioo_of_conj_even hf_cont heven hR]
  rfl

private lemma tendsto_Ioo_inversion_of_re_inversion {f : ℝ → ℂ} {d : ℝ}
    (hf_cont : Continuous f) (heven : ∀ α : ℝ, f (-α) = star (f α))
    (hlim : Tendsto (fun R : ℝ ↦ (2 * Real.pi)⁻¹ * ∫ α in -R..R, (f α).re) atTop (𝓝 d)) :
    Tendsto (fun R : ℝ ↦ Real.pi⁻¹ * ∫ α in Set.Ioo (0 : ℝ) R, (f α).re) atTop (𝓝 d) := by
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  exact re_eq_real_mul_Ioo_of_conj_even hf_cont heven hR

/-- Truncated complex Fourier inversion for `j = 1` (`\label{smville}`, `L552`). -/
theorem tendsto_stripFourierU1_inversion_atTop {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (x : ℝ) {y : ℝ} (hy : y ∈ Set.Icc 0 L) (z : ℝ) :
    Tendsto (fun R : ℝ ↦ (2 * Real.pi : ℂ)⁻¹ *
        ∫ α in -R..R, Complex.exp (-Complex.I * α * x) * stripFourierU1 L c lam α y z)
      atTop (𝓝 (stripLowerDensity1 L c lam x y z : ℂ)) :=
  tendsto_complex_inversion_of_integrable_conj_even
    (integrable_cexp_mul_stripFourierU1 hL hc hlam x hy z)
    ((by fun_prop : Continuous fun α : ℝ ↦ Complex.exp (-Complex.I * α * x)).mul
      (continuous_stripFourierU1_alpha hL hc hlam hy z))
    (cexp_mul_conj_even (stripFourierU1 L c lam · y z) (stripFourierU1_neg L c lam · y z) x)
    (stripLowerDensity1_def L c lam x y z).symm

/-- One-sided `(0, R)` improper Fourier inversion for `j = 1` (`\label{smville}`). -/
theorem tendsto_stripFourierU1_inversion_Ioo_atTop {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (x : ℝ) {y : ℝ} (hy : y ∈ Set.Icc 0 L) (z : ℝ) :
    Tendsto (fun R : ℝ ↦ Real.pi⁻¹ * ∫ α in Set.Ioo (0 : ℝ) R,
        (Complex.exp (-Complex.I * α * x) * stripFourierU1 L c lam α y z).re)
      atTop (𝓝 (stripLowerDensity1 L c lam x y z)) :=
  tendsto_Ioo_inversion_of_complex_inversion
    ((by fun_prop : Continuous fun α : ℝ ↦ Complex.exp (-Complex.I * α * x)).mul
      (continuous_stripFourierU1_alpha hL hc hlam hy z))
    (cexp_mul_conj_even (stripFourierU1 L c lam · y z) (stripFourierU1_neg L c lam · y z) x)
    (tendsto_stripFourierU1_inversion_atTop hL hc hlam x hy z)

/-- One-sided `(0, R]` improper Fourier inversion for `j = 1`. -/
theorem tendsto_stripFourierU1_inversion_Ioc_atTop {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (x : ℝ) {y : ℝ} (hy : y ∈ Set.Icc 0 L) (z : ℝ) :
    Tendsto (fun R : ℝ ↦ Real.pi⁻¹ * ∫ α in Set.Ioc (0 : ℝ) R,
        (Complex.exp (-Complex.I * α * x) * stripFourierU1 L c lam α y z).re)
      atTop (𝓝 (stripLowerDensity1 L c lam x y z)) := by
  simpa only [integral_Ioc_eq_integral_Ioo] using
    tendsto_stripFourierU1_inversion_Ioo_atTop hL hc hlam x hy z

/-- Truncated complex Fourier inversion for `j = 3*` (`\label{ustarift}`, `L575`). -/
theorem tendsto_stripFourierU3Cont_inversion_atTop {L c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    (x : ℝ) {y : ℝ} (hy0 : 0 < y) (hyL : y ≤ L) (z : ℝ) :
    Tendsto (fun R : ℝ ↦ (2 * Real.pi : ℂ)⁻¹ *
        ∫ α in -R..R, Complex.exp (-Complex.I * α * x) * stripFourierU3Cont L c lam α y z)
      atTop (𝓝 (stripLowerDensity3Cont L c lam x y z : ℂ)) :=
  have hL : 0 < L := hy0.trans_le hyL
  tendsto_complex_inversion_of_integrable_conj_even
    (integrable_cexp_mul_stripFourierU3Cont hc hlam x hy0 hyL z)
    ((by fun_prop : Continuous fun α : ℝ ↦ Complex.exp (-Complex.I * α * x)).mul
      (continuous_stripFourierU3Cont_alpha hL hc hlam ⟨hy0.le, hyL⟩ z))
    (cexp_mul_conj_even (stripFourierU3Cont L c lam · y z)
      (stripFourierU3Cont_neg L c lam · y z) x)
    (stripLowerDensity3Cont_def L c lam x y z).symm

/-- One-sided `(0, R)` improper Fourier inversion for `j = 3*` (`\label{ustarift}`). -/
theorem tendsto_stripFourierU3Cont_inversion_Ioo_atTop {L c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    (x : ℝ) {y : ℝ} (hy0 : 0 < y) (hyL : y ≤ L) (z : ℝ) :
    Tendsto (fun R : ℝ ↦ Real.pi⁻¹ * ∫ α in Set.Ioo (0 : ℝ) R,
        (Complex.exp (-Complex.I * α * x) * stripFourierU3Cont L c lam α y z).re)
      atTop (𝓝 (stripLowerDensity3Cont L c lam x y z)) :=
  have hL : 0 < L := hy0.trans_le hyL
  tendsto_Ioo_inversion_of_complex_inversion
    ((by fun_prop : Continuous fun α : ℝ ↦ Complex.exp (-Complex.I * α * x)).mul
      (continuous_stripFourierU3Cont_alpha hL hc hlam ⟨hy0.le, hyL⟩ z))
    (cexp_mul_conj_even (stripFourierU3Cont L c lam · y z)
      (stripFourierU3Cont_neg L c lam · y z) x)
    (tendsto_stripFourierU3Cont_inversion_atTop hc hlam x hy0 hyL z)

/-- One-sided `(0, R]` improper Fourier inversion for `j = 3*`. -/
theorem tendsto_stripFourierU3Cont_inversion_Ioc_atTop {L c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    (x : ℝ) {y : ℝ} (hy0 : 0 < y) (hyL : y ≤ L) (z : ℝ) :
    Tendsto (fun R : ℝ ↦ Real.pi⁻¹ * ∫ α in Set.Ioc (0 : ℝ) R,
        (Complex.exp (-Complex.I * α * x) * stripFourierU3Cont L c lam α y z).re)
      atTop (𝓝 (stripLowerDensity3Cont L c lam x y z)) := by
  simpa only [integral_Ioc_eq_integral_Ioo] using
    tendsto_stripFourierU3Cont_inversion_Ioo_atTop hc hlam x hy0 hyL z

private lemma stripFourierU0_singular_term_eq {c lam : ℝ} (hc : 0 < c) (x y z α : ℝ) :
    Complex.exp (-Complex.I * α * x) *
        ((lam : ℂ) / (2 * ((lam : ℂ) + Complex.I * c * α)) *
          Complex.exp (((-(lam * y) / c : ℝ) : ℂ) + Complex.I * α * z)) =
      (((Real.exp (-(lam * y) / c) / 2 : ℝ) : ℂ) *
        singularPlusKer (lam / c) (z - x) α) := by
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  rw [singularPlusKer_def, Complex.exp_add]
  have hexp : Complex.exp (-Complex.I * (α : ℂ) * (x : ℂ)) *
      Complex.exp (Complex.I * (α : ℂ) * (z : ℂ)) =
      Complex.exp (Complex.I * (α : ℂ) * ((z - x : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hfac : (lam : ℂ) / (2 * ((lam : ℂ) + Complex.I * c * α)) =
      (2 : ℂ)⁻¹ * (((lam / c : ℝ) : ℂ) / (((lam / c : ℝ) : ℂ) + Complex.I * α)) := by
    push_cast
    by_cases hd : (lam : ℂ) + Complex.I * c * α = 0
    · have h0 : (lam : ℂ) / (c : ℂ) + Complex.I * α = 0 := by
        have hmul : ((lam : ℂ) / (c : ℂ) + Complex.I * α) * (c : ℂ) = 0 := by
          calc ((lam : ℂ) / (c : ℂ) + Complex.I * α) * (c : ℂ)
              = (lam : ℂ) + Complex.I * c * α := by field_simp [hc']
            _ = 0 := hd
        exact (mul_eq_zero.mp hmul).resolve_right hc'
      simp [hd, h0]
    · have h0 : (lam : ℂ) / (c : ℂ) + Complex.I * α ≠ 0 := by
        intro h; apply hd
        calc (lam : ℂ) + Complex.I * c * α
            = ((lam : ℂ) / (c : ℂ) + Complex.I * α) * (c : ℂ) := by field_simp [hc']
          _ = 0 := by rw [h, zero_mul]
      field_simp [hc', hd, h0]
  calc Complex.exp (-Complex.I * α * x) *
        ((lam : ℂ) / (2 * ((lam : ℂ) + Complex.I * c * α)) *
          (Complex.exp (((-(lam * y) / c : ℝ) : ℂ)) * Complex.exp (Complex.I * α * z)))
      = (Complex.exp (((-(lam * y) / c : ℝ) : ℂ)) *
          ((lam : ℂ) / (2 * ((lam : ℂ) + Complex.I * c * α)))) *
          (Complex.exp (-Complex.I * α * x) * Complex.exp (Complex.I * α * z)) := by ring
    _ = (((Real.exp (-(lam * y) / c) : ℝ) : ℂ) *
          ((2 : ℂ)⁻¹ * (((lam / c : ℝ) : ℂ) / (((lam / c : ℝ) : ℂ) + Complex.I * α)))) *
          Complex.exp (Complex.I * (α : ℂ) * ((z - x : ℝ) : ℂ)) := by
        rw [hfac, hexp, Complex.ofReal_exp]
    _ = (((Real.exp (-(lam * y) / c) / 2 : ℝ) : ℂ) *
          (((lam / c : ℝ) : ℂ) / (((lam / c : ℝ) : ℂ) + Complex.I * α) *
            Complex.exp (Complex.I * (α : ℂ) * ((z - x : ℝ) : ℂ)))) := by
        push_cast; ring

private lemma stripFourierU2_singular_term_eq {c lam : ℝ} (hc : 0 < c) (x y z α : ℝ) :
    Complex.exp (-Complex.I * α * x) *
        ((lam : ℂ) / (2 * ((lam : ℂ) - Complex.I * c * α)) *
          Complex.exp (((-(lam * y) / c : ℝ) : ℂ) + Complex.I * α * z)) =
      (((Real.exp (-(lam * y) / c) / 2 : ℝ) : ℂ) *
        singularMinusKer (lam / c) (z - x) α) := by
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  rw [singularMinusKer_def, Complex.exp_add]
  have hexp : Complex.exp (-Complex.I * (α : ℂ) * (x : ℂ)) *
      Complex.exp (Complex.I * (α : ℂ) * (z : ℂ)) =
      Complex.exp (Complex.I * (α : ℂ) * ((z - x : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hfac : (lam : ℂ) / (2 * ((lam : ℂ) - Complex.I * c * α)) =
      (2 : ℂ)⁻¹ * (((lam / c : ℝ) : ℂ) / (((lam / c : ℝ) : ℂ) - Complex.I * α)) := by
    push_cast
    by_cases hd : (lam : ℂ) - Complex.I * c * α = 0
    · have h0 : (lam : ℂ) / (c : ℂ) - Complex.I * α = 0 := by
        have hmul : ((lam : ℂ) / (c : ℂ) - Complex.I * α) * (c : ℂ) = 0 := by
          calc ((lam : ℂ) / (c : ℂ) - Complex.I * α) * (c : ℂ)
              = (lam : ℂ) - Complex.I * c * α := by field_simp [hc']
            _ = 0 := hd
        exact (mul_eq_zero.mp hmul).resolve_right hc'
      simp [hd, h0]
    · have h0 : (lam : ℂ) / (c : ℂ) - Complex.I * α ≠ 0 := by
        intro h; apply hd
        calc (lam : ℂ) - Complex.I * c * α
            = ((lam : ℂ) / (c : ℂ) - Complex.I * α) * (c : ℂ) := by field_simp [hc']
          _ = 0 := by rw [h, zero_mul]
      field_simp [hc', hd, h0]
  calc Complex.exp (-Complex.I * α * x) *
        ((lam : ℂ) / (2 * ((lam : ℂ) - Complex.I * c * α)) *
          (Complex.exp (((-(lam * y) / c : ℝ) : ℂ)) * Complex.exp (Complex.I * α * z)))
      = (Complex.exp (((-(lam * y) / c : ℝ) : ℂ)) *
          ((lam : ℂ) / (2 * ((lam : ℂ) - Complex.I * c * α)))) *
          (Complex.exp (-Complex.I * α * x) * Complex.exp (Complex.I * α * z)) := by ring
    _ = (((Real.exp (-(lam * y) / c) : ℝ) : ℂ) *
          ((2 : ℂ)⁻¹ * (((lam / c : ℝ) : ℂ) / (((lam / c : ℝ) : ℂ) - Complex.I * α)))) *
          Complex.exp (Complex.I * (α : ℂ) * ((z - x : ℝ) : ℂ)) := by
        rw [hfac, hexp, Complex.ofReal_exp]
    _ = (((Real.exp (-(lam * y) / c) / 2 : ℝ) : ℂ) *
          (((lam / c : ℝ) : ℂ) / (((lam / c : ℝ) : ℂ) - Complex.I * α) *
            Complex.exp (Complex.I * (α : ℂ) * ((z - x : ℝ) : ℂ)))) := by
        push_cast; ring

private lemma tendsto_smooth_add_singular_re_inversion {c lam x y : ℝ}
    {u uSmooth sg : ℝ → ℂ} {dSm dSg : ℝ}
    (hsm_int : Integrable (fun α : ℝ ↦ Complex.exp (-Complex.I * α * x) * uSmooth α) volume)
    (hsm_cont : Continuous uSmooth)
    (hsg_cont : Continuous sg)
    (hsplit_pt : ∀ α : ℝ,
      Complex.exp (-Complex.I * α * x) * u α =
        Complex.exp (-Complex.I * α * x) * uSmooth α +
          ((Real.exp (-(lam * y) / c) / 2 : ℝ) : ℂ) * sg α)
    (hdSm : (2 * Real.pi)⁻¹ * (∫ α : ℝ, Complex.exp (-Complex.I * α * x) * uSmooth α).re = dSm)
    (hsg_lim : Tendsto (fun R : ℝ ↦ (2 * Real.pi)⁻¹ * ∫ α in -R..R, (sg α).re) atTop (𝓝 dSg)) :
    Tendsto (fun R : ℝ ↦ (2 * Real.pi)⁻¹ * ∫ α in -R..R,
        (Complex.exp (-Complex.I * α * x) * u α).re)
      atTop (𝓝 (dSm + (Real.exp (-(lam * y) / c) / 2) * dSg)) := by
  have hcont_sm : Continuous fun α : ℝ ↦ Complex.exp (-Complex.I * α * x) * uSmooth α :=
    (by fun_prop : Continuous fun α : ℝ ↦ Complex.exp (-Complex.I * α * x)).mul hsm_cont
  have hlim_sm : Tendsto (fun R : ℝ ↦ (2 * Real.pi)⁻¹ * ∫ α in -R..R,
      (Complex.exp (-Complex.I * α * x) * uSmooth α).re) atTop (𝓝 dSm) := by
    rw [← hdSm,
      show (∫ α : ℝ, Complex.exp (-Complex.I * α * x) * uSmooth α).re =
        Complex.reCLM (∫ α : ℝ, Complex.exp (-Complex.I * α * x) * uSmooth α) from rfl,
      ← Complex.reCLM.integral_comp_comm hsm_int]
    exact (intervalIntegral_tendsto_integral (Complex.reCLM.integrable_comp hsm_int)
      tendsto_neg_atTop_atBot tendsto_id).const_mul (2 * Real.pi)⁻¹
  have hlim_sg := hsg_lim.const_mul (Real.exp (-(lam * y) / c) / 2)
  refine (hlim_sm.add hlim_sg).congr fun R ↦ ?_
  have hpt : (fun α : ℝ ↦ (Complex.exp (-Complex.I * α * x) * u α).re) =
      fun α : ℝ ↦ (Complex.exp (-Complex.I * α * x) * uSmooth α).re +
        (Real.exp (-(lam * y) / c) / 2) * (sg α).re := by
    ext α
    rw [hsplit_pt α, Complex.add_re, Complex.re_ofReal_mul]
  have hi1 : IntervalIntegrable (fun α : ℝ ↦ (Complex.exp (-Complex.I * α * x) * uSmooth α).re)
      volume (-R) R :=
    (Complex.continuous_re.comp hcont_sm).intervalIntegrable (-R) R
  have hi2 : IntervalIntegrable (fun α : ℝ ↦ (Real.exp (-(lam * y) / c) / 2) * (sg α).re)
      volume (-R) R :=
    ((Complex.continuous_re.comp hsg_cont).const_mul _).intervalIntegrable (-R) R
  rw [hpt, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul]
  ring

private lemma tendsto_stripFourierU0_inversion_real_all {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (x : ℝ) {y : ℝ} (hy : y ∈ Set.Ioo 0 L) (z : ℝ) :
    Tendsto (fun R : ℝ ↦ (2 * Real.pi)⁻¹ * ∫ α in -R..R,
        (Complex.exp (-Complex.I * α * x) * stripFourierU0 L c lam α y z).re)
      atTop
      (𝓝 (stripLowerSmoothDensity0 L c lam x y z +
        if x < z then (lam / (2 * c)) * Real.exp (-(lam * y / c) - (lam / c) * (z - x))
        else if z = x then (lam / (4 * c)) * Real.exp (-(lam * y) / c)
        else 0)) := by
  have ha : 0 < lam / c := div_pos hlam hc
  have hcont_sg : Continuous fun α : ℝ ↦ singularPlusKer (lam / c) (z - x) α := by
    refine (continuous_const.div (continuous_const.add (by fun_prop)) fun α h ↦ ?_).mul
      (by fun_prop)
    have hre := congrArg Complex.re h; simp at hre; exact hre.elim hlam.ne' hc.ne'
  have hlim := tendsto_smooth_add_singular_re_inversion (c := c) (lam := lam) (x := x) (y := y)
    (u := fun α ↦ stripFourierU0 L c lam α y z)
    (uSmooth := fun α ↦ stripFourierU0Smooth L c lam α y z)
    (sg := singularPlusKer (lam / c) (z - x))
    (integrable_cexp_mul_stripFourierU0Smooth hc hlam x hy.1 hy.2.le z)
    (continuous_stripFourierU0Smooth_alpha hL hc hlam (Set.Ioo_subset_Icc_self hy) z)
    hcont_sg
    (fun α ↦ by
      rw [stripFourierU0_eq_smooth_add_singular hc hlam L α hy.1 z, mul_add,
        stripFourierU0_singular_term_eq hc x y z α])
    (stripLowerSmoothDensity0_def L c lam x y z).symm
    (tendsto_singularPlusKer_re_atTop ha (z - x))
  have hval : stripLowerSmoothDensity0 L c lam x y z +
      (Real.exp (-(lam * y) / c) / 2) *
        (if 0 < z - x then (lam / c) * Real.exp (-(lam / c) * (z - x))
          else if z - x < 0 then 0 else (lam / c) / 2) =
      stripLowerSmoothDensity0 L c lam x y z +
        if x < z then (lam / (2 * c)) * Real.exp (-(lam * y / c) - (lam / c) * (z - x))
        else if z = x then (lam / (4 * c)) * Real.exp (-(lam * y) / c)
        else 0 := by
    congr 1
    rcases lt_trichotomy z x with hzx | hzx | hxz
    · have h1 : ¬(0 < z - x) := not_lt.mpr (sub_nonpos.mpr hzx.le)
      have h2 : z - x < 0 := sub_neg.mpr hzx
      have h3 : ¬(x < z) := not_lt.mpr hzx.le
      simp only [h1, h2, h3, hzx.ne, ↓reduceIte, mul_zero]
    · subst hzx
      simp only [sub_self, lt_irrefl, ↓reduceIte]; ring
    · have h1 : 0 < z - x := sub_pos.mpr hxz
      simp only [h1, hxz, ↓reduceIte,
        show -(lam * y / c) - (lam / c) * (z - x) =
          -(lam * y) / c + -(lam / c) * (z - x) by ring, Real.exp_add]
      ring
  exact hval ▸ hlim

private lemma tendsto_stripFourierU2_inversion_real_all {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (x : ℝ) {y : ℝ} (hy : y ∈ Set.Ioo 0 L) (z : ℝ) :
    Tendsto (fun R : ℝ ↦ (2 * Real.pi)⁻¹ * ∫ α in -R..R,
        (Complex.exp (-Complex.I * α * x) * stripFourierU2 L c lam α y z).re)
      atTop
      (𝓝 (stripLowerSmoothDensity2 L c lam x y z +
        if z < x then (lam / (2 * c)) * Real.exp (-(lam * y / c) - (lam / c) * (x - z))
        else if z = x then (lam / (4 * c)) * Real.exp (-(lam * y) / c)
        else 0)) := by
  have ha : 0 < lam / c := div_pos hlam hc
  have hcont_sg : Continuous fun α : ℝ ↦ singularMinusKer (lam / c) (z - x) α := by
    refine (continuous_const.div (continuous_const.sub (by fun_prop)) fun α h ↦ ?_).mul
      (by fun_prop)
    have hre := congrArg Complex.re h; simp at hre; exact hre.elim hlam.ne' hc.ne'
  have hlim := tendsto_smooth_add_singular_re_inversion (c := c) (lam := lam) (x := x) (y := y)
    (u := fun α ↦ stripFourierU2 L c lam α y z)
    (uSmooth := fun α ↦ stripFourierU2Smooth L c lam α y z)
    (sg := singularMinusKer (lam / c) (z - x))
    (integrable_cexp_mul_stripFourierU2Smooth hc hlam x hy.1 hy.2.le z)
    (continuous_stripFourierU2Smooth_alpha hL hc hlam (Set.Ioo_subset_Icc_self hy) z)
    hcont_sg
    (fun α ↦ by
      rw [stripFourierU2_eq_smooth_add_singular hc hlam L α hy.1 z, mul_add,
        stripFourierU2_singular_term_eq hc x y z α])
    (stripLowerSmoothDensity2_def L c lam x y z).symm
    (tendsto_singularMinusKer_re_atTop ha (z - x))
  have hval : stripLowerSmoothDensity2 L c lam x y z +
      (Real.exp (-(lam * y) / c) / 2) *
        (if 0 < z - x then 0
          else if z - x < 0 then (lam / c) * Real.exp ((lam / c) * (z - x)) else (lam / c) / 2) =
      stripLowerSmoothDensity2 L c lam x y z +
        if z < x then (lam / (2 * c)) * Real.exp (-(lam * y / c) - (lam / c) * (x - z))
        else if z = x then (lam / (4 * c)) * Real.exp (-(lam * y) / c)
        else 0 := by
    congr 1
    rcases lt_trichotomy z x with hzx | hzx | hxz
    · have h1 : ¬(0 < z - x) := not_lt.mpr (sub_nonpos.mpr hzx.le)
      have h2 : z - x < 0 := sub_neg.mpr hzx
      simp only [h1, h2, hzx, ↓reduceIte,
        show -(lam * y / c) - (lam / c) * (x - z) =
          -(lam * y) / c + (lam / c) * (z - x) by ring, Real.exp_add]
      ring
    · subst hzx
      simp only [sub_self, lt_irrefl, ↓reduceIte]; ring
    · have h1 : 0 < z - x := sub_pos.mpr hxz
      have h2 : ¬(z < x) := not_lt.mpr hxz.le
      simp only [h1, h2, hxz.ne', ↓reduceIte, mul_zero]
  exact hval ▸ hlim

/-- Dirichlet improper-integral Fourier inversion for `j = 0` (`\label{smville}`, `L552, L561`)
away from the jump `z ≠ x`:
`(2π)⁻¹ ∫_{-R}^R e^{-iαx} ũ₀(α, y; z) dα → u₀(x, y; z)`. -/
theorem tendsto_stripFourierU0_inversion_atTop {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (x : ℝ) {y : ℝ} (hy : y ∈ Set.Ioo 0 L) {z : ℝ} (hz : z ≠ x) :
    Tendsto (fun R : ℝ ↦ (2 * Real.pi : ℂ)⁻¹ *
        ∫ α in -R..R, Complex.exp (-Complex.I * α * x) * stripFourierU0 L c lam α y z)
      atTop (𝓝 (stripLowerDensity0 L c lam x y z : ℂ)) := by
  have hlim_re := tendsto_stripFourierU0_inversion_real_all hL hc hlam x hy z
  simp only [ite_eq_right hz, ← stripLowerDensity0_def] at hlim_re
  exact tendsto_complex_inversion_of_re_inversion
    ((by fun_prop : Continuous fun α : ℝ ↦ Complex.exp (-Complex.I * α * x)).mul
      (continuous_stripFourierU0_alpha hL hc hlam (Set.Ioo_subset_Icc_self hy) z))
    (cexp_mul_conj_even (stripFourierU0 L c lam · y z)
      (stripFourierU0_neg L c lam · y z) x) hlim_re

/-- One-sided `(0, R)` Dirichlet improper Fourier inversion for `j = 0` (`z ≠ x`). -/
theorem tendsto_stripFourierU0_inversion_Ioo_atTop {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (x : ℝ) {y : ℝ} (hy : y ∈ Set.Ioo 0 L) {z : ℝ} (hz : z ≠ x) :
    Tendsto (fun R : ℝ ↦ Real.pi⁻¹ * ∫ α in Set.Ioo (0 : ℝ) R,
        (Complex.exp (-Complex.I * α * x) * stripFourierU0 L c lam α y z).re)
      atTop (𝓝 (stripLowerDensity0 L c lam x y z)) := by
  have hlim := tendsto_stripFourierU0_inversion_real_all hL hc hlam x hy z
  simp only [ite_eq_right hz, ← stripLowerDensity0_def] at hlim
  exact tendsto_Ioo_inversion_of_re_inversion
    ((by fun_prop : Continuous fun α : ℝ ↦ Complex.exp (-Complex.I * α * x)).mul
      (continuous_stripFourierU0_alpha hL hc hlam (Set.Ioo_subset_Icc_self hy) z))
    (cexp_mul_conj_even (stripFourierU0 L c lam · y z)
      (stripFourierU0_neg L c lam · y z) x) hlim

/-- One-sided `(0, R]` Dirichlet improper Fourier inversion for `j = 0` (`z ≠ x`). -/
theorem tendsto_stripFourierU0_inversion_Ioc_atTop {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (x : ℝ) {y : ℝ} (hy : y ∈ Set.Ioo 0 L) {z : ℝ} (hz : z ≠ x) :
    Tendsto (fun R : ℝ ↦ Real.pi⁻¹ * ∫ α in Set.Ioc (0 : ℝ) R,
        (Complex.exp (-Complex.I * α * x) * stripFourierU0 L c lam α y z).re)
      atTop (𝓝 (stripLowerDensity0 L c lam x y z)) := by
  simpa only [integral_Ioc_eq_integral_Ioo] using
    tendsto_stripFourierU0_inversion_Ioo_atTop hL hc hlam x hy hz

/-- Dirichlet improper Fourier inversion for `j = 0` at the jump discontinuity `z = x` converges
to the midpoint `u₀,smooth(x, y; x) + (λ / (4c)) exp(-λ y / c)`. -/
theorem tendsto_stripFourierU0_inversion_at_jump {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (x : ℝ) {y : ℝ} (hy : y ∈ Set.Ioo 0 L) :
    Tendsto (fun R : ℝ ↦ (2 * Real.pi : ℂ)⁻¹ *
        ∫ α in -R..R, Complex.exp (-Complex.I * α * x) * stripFourierU0 L c lam α y x)
      atTop
      (𝓝 ((stripLowerSmoothDensity0 L c lam x y x +
        (lam / (4 * c)) * Real.exp (-(lam * y) / c) : ℝ) : ℂ)) := by
  have hlim_re := tendsto_stripFourierU0_inversion_real_all hL hc hlam x hy x
  simp only [lt_irrefl, ↓reduceIte] at hlim_re
  exact tendsto_complex_inversion_of_re_inversion
    ((by fun_prop : Continuous fun α : ℝ ↦ Complex.exp (-Complex.I * α * x)).mul
      (continuous_stripFourierU0_alpha hL hc hlam (Set.Ioo_subset_Icc_self hy) x))
    (cexp_mul_conj_even (stripFourierU0 L c lam · y x)
      (stripFourierU0_neg L c lam · y x) x) hlim_re

/-- One-sided `(0, R)` Dirichlet inversion for `j = 0` at the jump `z = x`. -/
theorem tendsto_stripFourierU0_inversion_Ioo_at_jump {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (x : ℝ) {y : ℝ} (hy : y ∈ Set.Ioo 0 L) :
    Tendsto (fun R : ℝ ↦ Real.pi⁻¹ * ∫ α in Set.Ioo (0 : ℝ) R,
        (Complex.exp (-Complex.I * α * x) * stripFourierU0 L c lam α y x).re)
      atTop
      (𝓝 (stripLowerSmoothDensity0 L c lam x y x +
        (lam / (4 * c)) * Real.exp (-(lam * y) / c))) := by
  have hlim := tendsto_stripFourierU0_inversion_real_all hL hc hlam x hy x
  simp only [lt_irrefl, ↓reduceIte] at hlim
  exact tendsto_Ioo_inversion_of_re_inversion
    ((by fun_prop : Continuous fun α : ℝ ↦ Complex.exp (-Complex.I * α * x)).mul
      (continuous_stripFourierU0_alpha hL hc hlam (Set.Ioo_subset_Icc_self hy) x))
    (cexp_mul_conj_even (stripFourierU0 L c lam · y x)
      (stripFourierU0_neg L c lam · y x) x) hlim

/-- Dirichlet improper-integral Fourier inversion for `j = 2` (`\label{smville}`, `L552, L561`)
away from the jump `z ≠ x`:
`(2π)⁻¹ ∫_{-R}^R e^{-iαx} ũ₂(α, y; z) dα → u₂(x, y; z)`. -/
theorem tendsto_stripFourierU2_inversion_atTop {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (x : ℝ) {y : ℝ} (hy : y ∈ Set.Ioo 0 L) {z : ℝ} (hz : z ≠ x) :
    Tendsto (fun R : ℝ ↦ (2 * Real.pi : ℂ)⁻¹ *
        ∫ α in -R..R, Complex.exp (-Complex.I * α * x) * stripFourierU2 L c lam α y z)
      atTop (𝓝 (stripLowerDensity2 L c lam x y z : ℂ)) := by
  have hlim_re := tendsto_stripFourierU2_inversion_real_all hL hc hlam x hy z
  simp only [ite_eq_right hz, ← stripLowerDensity2_def] at hlim_re
  exact tendsto_complex_inversion_of_re_inversion
    ((by fun_prop : Continuous fun α : ℝ ↦ Complex.exp (-Complex.I * α * x)).mul
      (continuous_stripFourierU2_alpha hL hc hlam (Set.Ioo_subset_Icc_self hy) z))
    (cexp_mul_conj_even (stripFourierU2 L c lam · y z)
      (stripFourierU2_neg L c lam · y z) x) hlim_re

/-- One-sided `(0, R)` Dirichlet improper Fourier inversion for `j = 2` (`z ≠ x`). -/
theorem tendsto_stripFourierU2_inversion_Ioo_atTop {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (x : ℝ) {y : ℝ} (hy : y ∈ Set.Ioo 0 L) {z : ℝ} (hz : z ≠ x) :
    Tendsto (fun R : ℝ ↦ Real.pi⁻¹ * ∫ α in Set.Ioo (0 : ℝ) R,
        (Complex.exp (-Complex.I * α * x) * stripFourierU2 L c lam α y z).re)
      atTop (𝓝 (stripLowerDensity2 L c lam x y z)) := by
  have hlim := tendsto_stripFourierU2_inversion_real_all hL hc hlam x hy z
  simp only [ite_eq_right hz, ← stripLowerDensity2_def] at hlim
  exact tendsto_Ioo_inversion_of_re_inversion
    ((by fun_prop : Continuous fun α : ℝ ↦ Complex.exp (-Complex.I * α * x)).mul
      (continuous_stripFourierU2_alpha hL hc hlam (Set.Ioo_subset_Icc_self hy) z))
    (cexp_mul_conj_even (stripFourierU2 L c lam · y z)
      (stripFourierU2_neg L c lam · y z) x) hlim

/-- One-sided `(0, R]` Dirichlet improper Fourier inversion for `j = 2` (`z ≠ x`). -/
theorem tendsto_stripFourierU2_inversion_Ioc_atTop {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (x : ℝ) {y : ℝ} (hy : y ∈ Set.Ioo 0 L) {z : ℝ} (hz : z ≠ x) :
    Tendsto (fun R : ℝ ↦ Real.pi⁻¹ * ∫ α in Set.Ioc (0 : ℝ) R,
        (Complex.exp (-Complex.I * α * x) * stripFourierU2 L c lam α y z).re)
      atTop (𝓝 (stripLowerDensity2 L c lam x y z)) := by
  simpa only [integral_Ioc_eq_integral_Ioo] using
    tendsto_stripFourierU2_inversion_Ioo_atTop hL hc hlam x hy hz

/-- Dirichlet improper Fourier inversion for `j = 2` at the jump discontinuity `z = x` converges
to the midpoint `u₂,smooth(x, y; x) + (λ / (4c)) exp(-λ y / c)`. -/
theorem tendsto_stripFourierU2_inversion_at_jump {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (x : ℝ) {y : ℝ} (hy : y ∈ Set.Ioo 0 L) :
    Tendsto (fun R : ℝ ↦ (2 * Real.pi : ℂ)⁻¹ *
        ∫ α in -R..R, Complex.exp (-Complex.I * α * x) * stripFourierU2 L c lam α y x)
      atTop
      (𝓝 ((stripLowerSmoothDensity2 L c lam x y x +
        (lam / (4 * c)) * Real.exp (-(lam * y) / c) : ℝ) : ℂ)) := by
  have hlim_re := tendsto_stripFourierU2_inversion_real_all hL hc hlam x hy x
  simp only [lt_irrefl, ↓reduceIte] at hlim_re
  exact tendsto_complex_inversion_of_re_inversion
    ((by fun_prop : Continuous fun α : ℝ ↦ Complex.exp (-Complex.I * α * x)).mul
      (continuous_stripFourierU2_alpha hL hc hlam (Set.Ioo_subset_Icc_self hy) x))
    (cexp_mul_conj_even (stripFourierU2 L c lam · y x)
      (stripFourierU2_neg L c lam · y x) x) hlim_re

/-- One-sided `(0, R)` Dirichlet inversion for `j = 2` at the jump `z = x`. -/
theorem tendsto_stripFourierU2_inversion_Ioo_at_jump {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (x : ℝ) {y : ℝ} (hy : y ∈ Set.Ioo 0 L) :
    Tendsto (fun R : ℝ ↦ Real.pi⁻¹ * ∫ α in Set.Ioo (0 : ℝ) R,
        (Complex.exp (-Complex.I * α * x) * stripFourierU2 L c lam α y x).re)
      atTop
      (𝓝 (stripLowerSmoothDensity2 L c lam x y x +
        (lam / (4 * c)) * Real.exp (-(lam * y) / c))) := by
  have hlim := tendsto_stripFourierU2_inversion_real_all hL hc hlam x hy x
  simp only [lt_irrefl, ↓reduceIte] at hlim
  exact tendsto_Ioo_inversion_of_re_inversion
    ((by fun_prop : Continuous fun α : ℝ ↦ Complex.exp (-Complex.I * α * x)).mul
      (continuous_stripFourierU2_alpha hL hc hlam (Set.Ioo_subset_Icc_self hy) x))
    (cexp_mul_conj_even (stripFourierU2 L c lam · y x)
      (stripFourierU2_neg L c lam · y x) x) hlim

end StripFourierDirichletInversion

end Papers.arxiv_2605_05430

end
