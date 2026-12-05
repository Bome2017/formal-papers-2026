module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Akers, Ryan P. Creedon, "Sheets of
   Spectral Data of Stokes Waves in Weakly Nonlinear Models", arXiv:2603.14090,
   https://arxiv.org/abs/2603.14090. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_14090.BenjaminFeir

/-!
# Modulational Instability of the Discontinuous Akers–Milewski Equation and Errata Proofs

Formalizes Section 4.1 (`\subsection{The Akers--Milewski Equation}`) of Akers and Creedon
(`arXiv:2603.14090`) together with rigorous counterexamples and repairs for three typographical
errors in the compiled manuscript:
1. The shifted absolute-value identity $|s + t| = |s| + \mathrm{sgn}(s)\,t$ for $|t| < |s|$
   (line 825) and the two-branch piecewise expansion `(4.16)` of
   $\omega_{\mathrm{AM}}(1; \varepsilon p_1 (1 + r(\varepsilon)) + k)$ for $k \neq 0$ and $k = 0$.
2. Non-vanishing of the $k = 0$ mode in the $\varepsilon \to 0^+$ limit:
   $\lim_{\varepsilon \to 0^+} \omega_{\mathrm{AM}}(1; \varepsilon p_1) = \mathrm{sgn}(p_1)
   \neq 0 = \omega_{\mathrm{AM}}(1; 0)$ for $p_1 \neq 0$, whereas the shifted symbols at
   $k = \pm 1$ converge to $0$, explaining why the geometric multiplicity of $\lambda_0 = 0$
   drops from three to two (Section 4.1, line 833 & footnote 2).
3. Vanishing of both the $\mathcal{O}(\varepsilon)$ and $\mathcal{O}(\varepsilon^2)$ imaginary
   parts of the Benjamin–Feir eigenvalue expansion for $\omega_{\mathrm{AM}}(1; \cdot)$ due to
   $\tilde{c}_g(1) = 0$.
4. Explicit counterexamples and sharp repairs for:
   - Eq. `(4.14b)` / line 805 (spurious factor of $\Delta_{\mathrm{BF}}$ in
     $\mathrm{Re}(\lambda) = \varepsilon^2 U \sin\theta + \mathcal{O}(\varepsilon^3)$),
   - the quartet coefficient $A$ on line 558 (missing $+ p_0$ in the denominator
     $\tilde{c}_g(k_2 + p_0) - \tilde{c}_g(k_1 + p_0)$), and
   - Eq. `(4.16)` on line 829 (missing $+ |k|$ and missing factor $\varepsilon |p_1|$ multiplying
     $(1 + r(\varepsilon))$).
-/

@[expose] public section

namespace Papers.arxiv_2603_14090

open Filter Topology

/-! ### Section 4.1: Absolute-Value Shift Identity and Piecewise Dispersion Expansion -/

/-- Shifted absolute-value identity $|s + t| = |s| + \mathrm{sgn}(s)\,t$ for $|t| < |s|$
(Section 4.1, line 825). -/
theorem abs_add_eq_of_abs_lt {s t : ℝ} (h : |t| < |s|) :
    |s + t| = |s| + Real.sign s * t := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have habs_s : |s| = -s := abs_of_neg hs
    have hlt : t < -s := (abs_lt.mp (habs_s ▸ h)).2
    have hsum : s + t < 0 := by linarith
    rw [abs_of_neg hsum, habs_s, Real.sign_of_neg hs]
    ring
  · exfalso
    rw [abs_zero] at h
    linarith [abs_nonneg t]
  · have habs_s : |s| = s := abs_of_pos hs
    have hgt : -s < t := (abs_lt.mp (habs_s ▸ h)).1
    have hsum : 0 < s + t := by linarith
    rw [abs_of_pos hsum, habs_s, Real.sign_of_pos hs]
    ring

/-- Sign preservation $\mathrm{sgn}(s + t) = \mathrm{sgn}(s)$ when $|t| < |s|$. -/
theorem sign_add_eq_of_abs_lt {s t : ℝ} (h : |t| < |s|) :
    Real.sign (s + t) = Real.sign s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have habs_s : |s| = -s := abs_of_neg hs
    have hlt : t < -s := (abs_lt.mp (habs_s ▸ h)).2
    have hsum : s + t < 0 := by linarith
    rw [Real.sign_of_neg hsum, Real.sign_of_neg hs]
  · exfalso
    rw [abs_zero] at h
    linarith [abs_nonneg t]
  · have habs_s : |s| = s := abs_of_pos hs
    have hgt : -s < t := (abs_lt.mp (habs_s ▸ h)).1
    have hsum : 0 < s + t := by linarith
    rw [Real.sign_of_pos hsum, Real.sign_of_pos hs]

/-- Piecewise expansion of the Akers–Milewski dispersion relation
$\omega_{\mathrm{AM}}(1; k + \delta) = \mathrm{sgn}(k)(1 + |k| +
\mathrm{sgn}(k)\,\delta)^2$ for $k \in \mathbb{Z} \setminus \{0\}$ and $|\delta| < |k|$
(Section 4.1, Eq. `(4.16)`, nonzero-mode branch). -/
theorem akersMilewski_omega_shift_nonzero {k : ℤ} (hk : k ≠ 0) {δ : ℝ} (hδ : |δ| < |(k : ℝ)|) :
    akersMilewskiDispersion 1 ((k : ℝ) + δ) =
      Real.sign (k : ℝ) * (1 + |(k : ℝ)| + Real.sign (k : ℝ) * δ) ^ 2 := by
  have hk_ne : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have _ := hk_ne
  rw [akersMilewskiDispersion_apply, sign_add_eq_of_abs_lt hδ, abs_add_eq_of_abs_lt hδ]
  ring

/-- Piecewise expansion of the Akers–Milewski dispersion relation at $k = 0$:
$\omega_{\mathrm{AM}}(1; \varepsilon p_1 (1 + r)) =
\mathrm{sgn}(p_1)(1 + \varepsilon |p_1| (1 + r))^2$ for $\varepsilon > 0$, $1 + r > 0$, and
$p_1 \neq 0$ (Section 4.1, Eq. `(4.16)`, zero-mode branch). -/
theorem akersMilewski_omega_shift_zero {ε p₁ r : ℝ} (hε : 0 < ε) (hr : 0 < 1 + r)
    (hp₁ : p₁ ≠ 0) :
    akersMilewskiDispersion 1 (ε * p₁ * (1 + r)) =
      Real.sign p₁ * (1 + ε * |p₁| * (1 + r)) ^ 2 := by
  have hpos : 0 < ε * (1 + r) := mul_pos hε hr
  have hsign : Real.sign (ε * p₁ * (1 + r)) = Real.sign p₁ := by
    rcases lt_trichotomy p₁ 0 with hp | rfl | hp
    · have hneg : ε * p₁ * (1 + r) < 0 := by nlinarith
      rw [Real.sign_of_neg hneg, Real.sign_of_neg hp]
    · exact False.elim (hp₁ rfl)
    · have hgt : 0 < ε * p₁ * (1 + r) := by nlinarith
      rw [Real.sign_of_pos hgt, Real.sign_of_pos hp]
  have habs : |ε * p₁ * (1 + r)| = ε * |p₁| * (1 + r) := by
    rw [abs_mul, abs_mul, abs_of_pos hε, abs_of_pos hr]
  rw [akersMilewskiDispersion_apply, hsign, habs]
  ring

/-! ### Multiplicity Drop of $\lambda_0 = 0$ and Vanishing $\mathcal{O}(\varepsilon^2)$ Im Part -/

/-- For $p_1 \neq 0$, the right-hand limit $\lim_{\varepsilon \to 0^+}
\omega_{\mathrm{AM}}(1; \varepsilon p_1) = \mathrm{sgn}(p_1)$ differs from
$\omega_{\mathrm{AM}}(1; 0) = 0$. Hence the $k = 0$ mode leaves the nullspace of $T_0$ and the
geometric multiplicity of $\lambda_0 = 0$ drops from three to two (Section 4.1, line 833). -/
theorem akersMilewski_zero_mode_not_in_kernel {p₁ : ℝ} (hp₁ : p₁ ≠ 0) :
    Tendsto (fun ε : ℝ ↦ akersMilewskiDispersion 1 (ε * p₁)) (𝓝[>] 0) (𝓝 (Real.sign p₁)) ∧
    Real.sign p₁ ≠ akersMilewskiDispersion 1 0 := by
  refine ⟨?_, ?_⟩
  · have hcont : Continuous (fun ε : ℝ ↦ Real.sign p₁ * (1 + ε * |p₁|) ^ 2) := by fun_prop
    have hlim : Tendsto (fun ε : ℝ ↦ Real.sign p₁ * (1 + ε * |p₁|) ^ 2) (𝓝[>] 0)
        (𝓝 (Real.sign p₁)) := by
      have hcw : Tendsto (fun ε : ℝ ↦ Real.sign p₁ * (1 + ε * |p₁|) ^ 2) (𝓝[>] 0)
          (𝓝 (Real.sign p₁ * (1 + (0 : ℝ) * |p₁|) ^ 2)) := hcont.continuousWithinAt
      rw [show Real.sign p₁ * (1 + (0 : ℝ) * |p₁|) ^ 2 = Real.sign p₁ by ring] at hcw
      exact hcw
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have h0 := akersMilewski_omega_shift_zero hε (r := 0) (by norm_num) hp₁
    simpa [mul_one] using h0.symm
  · rw [akersMilewskiDispersion_apply]
    simp only [abs_zero, mul_zero, add_zero, one_pow, mul_one, Real.sign_zero]
    rcases lt_trichotomy p₁ 0 with hp | rfl | hp
    · rw [Real.sign_of_neg hp]; norm_num
    · exact False.elim (hp₁ rfl)
    · rw [Real.sign_of_pos hp]; norm_num

/-- In contrast to $k = 0$, the shifted flat-state symbols
$\lambda_0(k, \varepsilon p_1) = i(\omega_{\mathrm{AM}}(1; k + \varepsilon p_1) -
c_0(k + \varepsilon p_1))$ at $k = \pm 1$ still converge to $0$ as $\varepsilon \to 0^+$ while
$\lambda_0(0, \varepsilon p_1) \to i \mathrm{sgn}(p_1) \neq 0$, confirming that the
effective kernel of $T_0$ is two-dimensional ($k \in \{-1, 1\}$). -/
theorem akersMilewski_effective_kernel_two_modes {p₁ : ℝ} (hp₁ : p₁ ≠ 0) :
    Tendsto (fun ε : ℝ ↦ flatEigenvalue (akersMilewskiDispersion 1) 1 (ε * p₁))
      (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun ε : ℝ ↦ flatEigenvalue (akersMilewskiDispersion 1) (-1) (ε * p₁))
      (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun ε : ℝ ↦ flatEigenvalue (akersMilewskiDispersion 1) 0 (ε * p₁))
      (𝓝[>] 0) (𝓝 (Complex.I * (Real.sign p₁ : ℂ))) := by
  have hcont_pos : Continuous (fun ε : ℝ ↦
      Complex.I * (((1 + (1 + ε * p₁)) ^ 2 - 4 * (1 + ε * p₁) : ℝ) : ℂ)) := by fun_prop
  have hcont_neg : Continuous (fun ε : ℝ ↦
      Complex.I * (((-(1 - (-1 + ε * p₁)) ^ 2 - 4 * (-1 + ε * p₁)) : ℝ) : ℂ)) := by fun_prop
  have hcont_zero : Continuous (fun ε : ℝ ↦
      Complex.I * (((Real.sign p₁ * (1 + ε * |p₁|) ^ 2 - 4 * (ε * p₁)) : ℝ) : ℂ)) := by
    fun_prop
  refine ⟨?_, ?_, ?_⟩
  · have hlim : Tendsto (fun ε : ℝ ↦
        Complex.I * (((1 + (1 + ε * p₁)) ^ 2 - 4 * (1 + ε * p₁) : ℝ) : ℂ))
        (𝓝[>] 0) (𝓝 0) := by
      have h0 : (0 : ℂ) =
          Complex.I * (((1 + (1 + (0 : ℝ) * p₁)) ^ 2 - 4 * (1 + (0 : ℝ) * p₁) : ℝ) : ℂ) := by
        norm_num
      rw [h0]
      exact hcont_pos.continuousWithinAt
    refine hlim.congr' ?_
    have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < 1 + ε * p₁ :=
      (continuous_const.add (continuous_id.mul continuous_const)).continuousWithinAt.eventually
        (lt_mem_nhds (by norm_num))
    filter_upwards [hev] with ε hε
    rw [flatEigenvalue_apply, akersMilewski_carrierVel, Int.cast_one,
      akersMilewskiDispersion_of_pos hε]
    norm_num
  · have hlim : Tendsto (fun ε : ℝ ↦
        Complex.I * (((-(1 - (-1 + ε * p₁)) ^ 2 - 4 * (-1 + ε * p₁)) : ℝ) : ℂ))
        (𝓝[>] 0) (𝓝 0) := by
      have h0 : (0 : ℂ) =
          Complex.I *
            (((-(1 - (-1 + (0 : ℝ) * p₁)) ^ 2 - 4 * (-1 + (0 : ℝ) * p₁)) : ℝ) : ℂ) := by
        norm_num
      rw [h0]
      exact hcont_neg.continuousWithinAt
    refine hlim.congr' ?_
    have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, -1 + ε * p₁ < 0 :=
      (continuous_const.add (continuous_id.mul continuous_const)).continuousWithinAt.eventually
        (gt_mem_nhds (by norm_num))
    filter_upwards [hev] with ε hε
    rw [flatEigenvalue_apply, akersMilewski_carrierVel, Int.cast_neg, Int.cast_one,
      akersMilewskiDispersion_of_neg hε]
    norm_num
  · have hlim : Tendsto (fun ε : ℝ ↦
        Complex.I * (((Real.sign p₁ * (1 + ε * |p₁|) ^ 2 - 4 * (ε * p₁)) : ℝ) : ℂ))
        (𝓝[>] 0) (𝓝 (Complex.I * (Real.sign p₁ : ℂ))) := by
      have h0 : Complex.I * (Real.sign p₁ : ℂ) =
          Complex.I *
            (((Real.sign p₁ * (1 + (0 : ℝ) * |p₁|) ^ 2 - 4 * ((0 : ℝ) * p₁)) : ℝ) : ℂ) := by
        norm_num
      rw [h0]
      exact hcont_zero.continuousWithinAt
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [flatEigenvalue_apply, akersMilewski_carrierVel, Int.cast_zero, zero_add]
    have hshift := akersMilewski_omega_shift_zero hε (r := 0) (by norm_num) hp₁
    simp only [add_zero, mul_one] at hshift
    rw [hshift]
    norm_num

/-- Because $\tilde{c}_g(1) = 0$ for the Akers–Milewski model with $\sigma = 1$, both the
$\mathcal{O}(\varepsilon)$ modulational eigenvalue correction $\lambda_1 = -i\tilde{c}_g(1)p_1$
and the $\mathcal{O}(\varepsilon^2)$ imaginary part $\mathrm{Im}(\lambda_2) =
-\tilde{c}_g(1) r_1 p_1$ vanish identically for all $r_1, p_1, \theta \in \mathbb{R}$
(Section 4.1, line 833). -/
theorem akersMilewski_bf_im_vanishes_at_order1_and_order2 (r₁ p₁ θ : ℝ) :
    (-Complex.I * (relGroupVel (akersMilewskiDispersion 1) 1 : ℂ) * (p₁ : ℂ)).im = 0 ∧
    (bfLambda2 (akersMilewskiDispersion 1) r₁ p₁
      (Complex.exp (Complex.I * (θ : ℂ)))).im = 0 := by
  refine ⟨?_, ?_⟩
  · rw [akersMilewski_relGroupVel_one_eq_zero]
    simp
  · rw [bf_unit_circle_bfLambda2_im, akersMilewski_relGroupVel_one_eq_zero]
    ring

/-! ### Compiled-Text Errata Counterexamples and Sharp Repairs (`README.md#formalization-notes`
Backing) -/

/-- **Erratum 1 Counterexample** (Section 4, Eq. `(4.14b)`, line 793 and line 805):
On Kawahara with $a = -3, b = 1$ at $\theta = \pi / 2$, the true $\mathcal{O}(\varepsilon^2)$
growth-rate coefficient $\mathrm{Re}(\lambda_2) = U \sin(\pi/2) = 1/3$ differs from the
manuscript's Eq. `(4.14b)` expression $U \Delta_{\mathrm{BF}} \sin(\pi/2) = 1/9$. -/
theorem erratum_bf_lemniscate_re_counterexample (r₁ p₁ : ℝ) :
    (bfLambda2 (kawaharaDispersion (-3) 1) r₁ p₁
      (Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)))).re = 1 / 3 ∧
    bfCoeffU (kawaharaDispersion (-3) 1) * bfIndex (kawaharaDispersion (-3) 1) *
      Real.sin (Real.pi / 2) = 1 / 9 ∧
    (1 / 3 : ℝ) ≠ 1 / 9 := by
  have hU : bfCoeffU (kawaharaDispersion (-3) 1) = 1 / 3 := by
    rw [bfCoeffU_def]
    simp only [kawahara_groupVel, kawahara_carrierVel, kawaharaDispersion_apply]
    norm_num
  have hBF : bfIndex (kawaharaDispersion (-3) 1) = 1 / 3 :=
    kawahara_neg3_one_bfIndex.1
  refine ⟨?_, ?_, by norm_num⟩
  · rw [bf_unit_circle_bfLambda2_re, hU, Real.sin_pi_div_two, mul_one]
  · rw [hU, hBF, Real.sin_pi_div_two]
    norm_num

/-- **Erratum 1 Sharp Repair**: the $\mathcal{O}(\varepsilon^2)$ real part of the Benjamin–Feir
eigenvalue on $\beta_{0,1} = e^{i\theta}$ is $U \sin\theta$ (without an extra factor of
$\Delta_{\mathrm{BF}}$). -/
theorem repair_bf_lemniscate_re (ω : ℝ → ℝ) (r₁ p₁ θ : ℝ) :
    (bfLambda2 ω r₁ p₁ (Complex.exp (Complex.I * (θ : ℂ)))).re = bfCoeffU ω * Real.sin θ :=
  bf_unit_circle_bfLambda2_re ω r₁ p₁ θ

/-- First-order eigenfunction coefficient $\alpha_k^-$ used in the quartet Cramer's-rule
coefficient $A$ (Section 3.1.1, line 507). -/
noncomputable def amQuartetAlphaMinus (ω : ℝ → ℝ) (k : ℤ) (p₀ : ℝ) : ℝ :=
  -(((k : ℝ) + p₀ - 1) / (flatEigenvalue ω k p₀ - flatEigenvalue ω (k - 1) p₀).im)

theorem amQuartetAlphaMinus_def (ω : ℝ → ℝ) (k : ℤ) (p₀ : ℝ) :
    amQuartetAlphaMinus ω k p₀ =
      -(((k : ℝ) + p₀ - 1) / (flatEigenvalue ω k p₀ - flatEigenvalue ω (k - 1) p₀).im) := rfl

/-- True Cramer's-rule quartet coefficient $A$ with denominator
$\tilde{c}_g(k_2 + p_0) - \tilde{c}_g(k_1 + p_0)$ (repairing line 558). -/
noncomputable def amQuartetCoeffA (ω : ℝ → ℝ) (k₁ k₂ : ℤ) (p₀ : ℝ) : ℝ :=
  -relGroupVel ω (k₂ + p₀) * ((k₁ : ℝ) + p₀) * (amQuartetAlphaMinus ω k₂ p₀ + stokesCoeffD ω) /
    (relGroupVel ω (k₂ + p₀) - relGroupVel ω (k₁ + p₀))

theorem amQuartetCoeffA_def (ω : ℝ → ℝ) (k₁ k₂ : ℤ) (p₀ : ℝ) :
    amQuartetCoeffA ω k₁ k₂ p₀ =
      -relGroupVel ω (k₂ + p₀) * ((k₁ : ℝ) + p₀) *
          (amQuartetAlphaMinus ω k₂ p₀ + stokesCoeffD ω) /
        (relGroupVel ω (k₂ + p₀) - relGroupVel ω (k₁ + p₀)) := rfl

/-- Literal expression printed on line 558 with $\tilde{c}_g(k_1)$ instead of
$\tilde{c}_g(k_1 + p_0)$ in the denominator. -/
noncomputable def amQuartetCoeffALiteral (ω : ℝ → ℝ) (k₁ k₂ : ℤ) (p₀ : ℝ) : ℝ :=
  -relGroupVel ω (k₂ + p₀) * ((k₁ : ℝ) + p₀) * (amQuartetAlphaMinus ω k₂ p₀ + stokesCoeffD ω) /
    (relGroupVel ω (k₂ + p₀) - relGroupVel ω (k₁ : ℝ))

theorem amQuartetCoeffALiteral_def (ω : ℝ → ℝ) (k₁ k₂ : ℤ) (p₀ : ℝ) :
    amQuartetCoeffALiteral ω k₁ k₂ p₀ =
      -relGroupVel ω (k₂ + p₀) * ((k₁ : ℝ) + p₀) *
          (amQuartetAlphaMinus ω k₂ p₀ + stokesCoeffD ω) /
        (relGroupVel ω (k₂ + p₀) - relGroupVel ω (k₁ : ℝ)) := rfl

/-- **Erratum 2 Counterexample** (Section 3.1.2, line 558):
On Kawahara with $a = 1, b = -1/4$ and $(k_1, k_2, p_0) = (0, 2, 1/2)$, the literal denominator
$\tilde{c}_g(k_2 + p_0) - \tilde{c}_g(k_1)$ in line 558 omits $+ p_0$ and differs from the true
Cramer's-rule denominator $\tilde{c}_g(k_2 + p_0) - \tilde{c}_g(k_1 + p_0)$, causing the literal
formula for $A$ to differ from the true value. -/
theorem erratum_quartet_coeffA_counterexample :
    amQuartetCoeffALiteral (kawaharaDispersion 1 (-1 / 4)) 0 2 (1 / 2) ≠
    amQuartetCoeffA (kawaharaDispersion 1 (-1 / 4)) 0 2 (1 / 2) := by
  rw [amQuartetCoeffALiteral_def, amQuartetCoeffA_def, amQuartetAlphaMinus_def, stokesCoeffD_def]
  simp only [Int.cast_zero, Int.cast_ofNat, Int.cast_sub, Int.cast_one, zero_add,
    Complex.sub_im, flatEigenvalue_im, relGroupVel_apply, (kawahara_hasDerivAt _ _ _).deriv,
    kawahara_carrierVel, phaseVel_apply, kawaharaDispersion_apply]
  norm_num

/-- **Erratum 2 Sharp Repair**: restoring $+ p_0$ in the denominator $\tilde{c}_g(k_2 + p_0) -
\tilde{c}_g(k_1 + p_0)$ makes $A$ solve the $\beta^2$ component of the quartet Cramer's-rule
system `(3.16)`. -/
theorem repair_quartet_coeffA {ω : ℝ → ℝ} {k₁ k₂ : ℤ} {p₀ : ℝ}
    (hcg : relGroupVel ω (k₂ + p₀) - relGroupVel ω (k₁ + p₀) ≠ 0) :
    (relGroupVel ω (k₂ + p₀) - relGroupVel ω (k₁ + p₀)) *
      amQuartetCoeffA ω k₁ k₂ p₀ =
    -relGroupVel ω (k₂ + p₀) * ((k₁ : ℝ) + p₀) *
      (amQuartetAlphaMinus ω k₂ p₀ + stokesCoeffD ω) := by
  rw [amQuartetCoeffA_def]
  exact mul_div_cancel₀ _ hcg

/-- **Erratum 3 Counterexample** (Section 4.1, Eq. `(4.16)`, line 829):
At $k = 1, p_1 = 1, r = 0, \varepsilon = 1/4$, the literal formula
$\mathrm{sgn}(k)(1 + \varepsilon|p_1| + \mathrm{sgn}(p_1)r)^2$ in Eq. `(4.16)`
evaluates to $25/16$, whereas $\omega_{\mathrm{AM}}(1; 1 + 1/4) = 81/16$. -/
theorem erratum_akersMilewski_newOmegaExp_counterexample :
    Real.sign (1 : ℝ) * (1 + (1 / 4 : ℝ) * |(1 : ℝ)| + Real.sign (1 : ℝ) * (0 : ℝ)) ^ 2 =
      25 / 16 ∧
    akersMilewskiDispersion 1 ((1 : ℝ) + 1 / 4) = 81 / 16 ∧
    (25 / 16 : ℝ) ≠ 81 / 16 := by
  refine ⟨?_, ?_, by norm_num⟩
  · rw [Real.sign_of_pos zero_lt_one, abs_of_pos zero_lt_one]
    norm_num
  · rw [akersMilewskiDispersion_of_pos (by norm_num)]
    norm_num

/-- **Erratum 3 Sharp Repair** (Section 4.1, Eq. `(4.16)`):
With $p = \varepsilon p_1 (1 + r)$, the exact two-branch expansion for $\varepsilon > 0$,
$1 + r > 0$, and $p_1 \neq 0$ retains $|k|$ in the $k \neq 0$ branch and multiplies $(1 + r)$ by
$\varepsilon |p_1|$ in both branches. -/
theorem repair_akersMilewski_newOmegaExp {ε p₁ r : ℝ} (hε : 0 < ε) (hr : 0 < 1 + r)
    (hp₁ : p₁ ≠ 0) :
    (∀ k : ℤ, k ≠ 0 → ε * |p₁| * (1 + r) < |(k : ℝ)| →
      akersMilewskiDispersion 1 ((k : ℝ) + ε * p₁ * (1 + r)) =
        Real.sign (k : ℝ) * (1 + |(k : ℝ)| + Real.sign (k : ℝ) * (ε * p₁ * (1 + r))) ^ 2) ∧
    akersMilewskiDispersion 1 (ε * p₁ * (1 + r)) =
      Real.sign p₁ * (1 + ε * |p₁| * (1 + r)) ^ 2 := by
  refine ⟨?_, akersMilewski_omega_shift_zero hε hr hp₁⟩
  intro k hk hsmall
  have habs : |ε * p₁ * (1 + r)| < |(k : ℝ)| := by
    rw [abs_mul, abs_mul, abs_of_pos hε, abs_of_pos hr]
    exact hsmall
  exact akersMilewski_omega_shift_nonzero hk habs

end Papers.arxiv_2603_14090
