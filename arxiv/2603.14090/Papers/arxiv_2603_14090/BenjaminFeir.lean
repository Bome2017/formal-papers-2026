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

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2603_14090.StokesAndFloquet

/-!
# Modulational (Benjamin–Feir) Instability of Small-Amplitude Stokes Waves

Formalizes Section 4 of Akers and Creedon (`arXiv:2603.14090`):
1. Triple-zero flat-state resonance at $p_0 = 0$ with resonant modes $k \in \{-1, 0, 1\}$.
2. First-order ($\mathcal{O}(\varepsilon)$) Fredholm solvability conditions `(4.5a)`–`(4.5c)`,
   proving that $\mathrm{Re}(\lambda_1) = 0$ for every solution (no $\mathcal{O}(\varepsilon)$
   instability) and characterizing the modulational branch $\beta_{0,0} = 0$,
   $\lambda_1 = -i \tilde{c}_g(1) p_1$ and second-harmonic corrections $v_{1,\pm 2}$.
3. Second-order ($\mathcal{O}(\varepsilon^2)$) Fredholm solvability system `(4.7a)`–`(4.7c)`,
   nonlinear coefficients $U, V$, Benjamin–Feir index $\Delta_{\mathrm{BF}} = -U/V$, and algebraic
   elimination `(4.9a)`–`(4.9b)` for $\lambda_2$ and $p_1^2$.
4. Reality locus of $(1 + \beta_{0,1})^2 / \beta_{0,1}$
   ($\beta_{0,1} \in \mathbb{R} \setminus \{0\}$ or $|\beta_{0,1}| = 1$), unit-circle
   parametrization $\beta_{0,1} = e^{i\theta}$ (`bf_unit_circle_lambda2_re`), necessary and
   sufficient instability criterion $\Delta_{\mathrm{BF}} > 0$, symmetric Floquet interval
   $|p_1| \le \sqrt{2\Delta_{\mathrm{BF}}}$, growth-rate hierarchy against triad and quartet
   high-frequency instabilities, and the Kawahara ($a = -3, b = 1$) non-vacuity witness.
-/

@[expose] public section

namespace Papers.arxiv_2603_14090

open Complex

/-! ### Section 4.1: Triple-Zero Flat-State Resonance ($p_0 = 0$, $k \in \{-1, 0, 1\}$) -/

/-- For every odd dispersion relation $\omega$, the flat-state Floquet–Bloch eigenvalue
$\lambda_0(k, 0)$ vanishes at $k \in \{-1, 0, 1\}$. -/
theorem bf_triple_zero_resonant_modes (M : DispersionModel) :
    flatEigenvalue M.ω (-1) 0 = 0 ∧
    flatEigenvalue M.ω 0 0 = 0 ∧
    flatEigenvalue M.ω 1 0 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [flatEigenvalue_apply, carrierVel_def]
    simp only [Int.cast_neg, Int.cast_one, add_zero, M.odd_apply]
    norm_num
  · rw [flatEigenvalue_apply, carrierVel_def]
    simp only [Int.cast_zero, add_zero, M.map_zero]
    norm_num
  · rw [flatEigenvalue_apply, carrierVel_def]
    simp only [Int.cast_one, add_zero]
    norm_num

/-- Under the non-degeneracy assumption $\omega(k)/k \neq \omega(1)$ for $k \notin \{-1, 0, 1\}$
(Assumption (ii) of Section 4), the zero flat-state eigenvalue $\lambda_0(k, 0) = 0$ has
precisely the three resonant modes $k \in \{-1, 0, 1\}$. -/
theorem bf_zero_eigenvalue_modes (M : DispersionModel)
    (hnd : ∀ k : ℤ, k ∉ ({-1, 0, 1} : Finset ℤ) → phaseVel M.ω (k : ℝ) ≠ carrierVel M.ω)
    (k : ℤ) :
    flatEigenvalue M.ω k 0 = 0 ↔ k ∈ ({-1, 0, 1} : Finset ℤ) := by
  constructor
  · intro h0
    by_contra hk
    have hk0 : (k : ℝ) ≠ 0 := by
      intro hzero
      apply hk
      have hkint : k = 0 := Int.cast_eq_zero.mp hzero
      simp [hkint]
    have him : M.ω (k : ℝ) - carrierVel M.ω * (k : ℝ) = 0 := by
      have h := congr_arg Complex.im h0
      rw [flatEigenvalue_im, add_zero, Complex.zero_im] at h
      exact h
    apply hnd k hk
    rw [phaseVel_apply, div_eq_iff hk0]
    linarith
  · intro hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl
    · exact (bf_triple_zero_resonant_modes M).1
    · exact (bf_triple_zero_resonant_modes M).2.1
    · exact (bf_triple_zero_resonant_modes M).2.2

/-! ### Section 4.2: $\mathcal{O}(\varepsilon)$ Fredholm Solvability System -/

/-- First-order ($\mathcal{O}(\varepsilon)$) Fredholm solvability conditions `(4.5a)`–`(4.5c)` for
the Benjamin–Feir perturbation expansion at modes $k = -1, 0, 1$. -/
def bfOrder1Solvability (ω : ℝ → ℝ) (p₁ : ℝ) (β₀₀ β₀₁ lam₁ : ℂ) : Prop :=
  lam₁ + Complex.I * (relGroupVel ω (-1) : ℂ) * (p₁ : ℂ) - Complex.I * β₀₀ = 0 ∧
  (lam₁ + Complex.I * (relGroupVel ω 0 : ℂ) * (p₁ : ℂ)) * β₀₀ = 0 ∧
  (lam₁ + Complex.I * (relGroupVel ω 1 : ℂ) * (p₁ : ℂ)) * β₀₁ + Complex.I * β₀₀ = 0

theorem bfOrder1Solvability_iff (ω : ℝ → ℝ) (p₁ : ℝ) (β₀₀ β₀₁ lam₁ : ℂ) :
    bfOrder1Solvability ω p₁ β₀₀ β₀₁ lam₁ ↔
      lam₁ + Complex.I * (relGroupVel ω (-1) : ℂ) * (p₁ : ℂ) - Complex.I * β₀₀ = 0 ∧
      (lam₁ + Complex.I * (relGroupVel ω 0 : ℂ) * (p₁ : ℂ)) * β₀₀ = 0 ∧
      (lam₁ + Complex.I * (relGroupVel ω 1 : ℂ) * (p₁ : ℂ)) * β₀₁ + Complex.I * β₀₀ = 0 :=
  Iff.rfl

/-- Every solution of the $\mathcal{O}(\varepsilon)$ solvability system `(4.5a)`–`(4.5c)` has
$\mathrm{Re}(\lambda_1) = 0$; hence no Benjamin–Feir instability appears at
$\mathcal{O}(\varepsilon)$. -/
theorem bf_order1_purely_imaginary {ω : ℝ → ℝ} {p₁ : ℝ} {β₀₀ β₀₁ lam₁ : ℂ}
    (hsolv : bfOrder1Solvability ω p₁ β₀₀ β₀₁ lam₁) :
    lam₁.re = 0 := by
  rcases hsolv with ⟨h1, h2, _⟩
  by_cases hβ : β₀₀ = 0
  · subst hβ
    have hlam : lam₁ = -(Complex.I * (relGroupVel ω (-1) : ℂ) * (p₁ : ℂ)) := by
      linear_combination h1
    rw [hlam]
    simp
  · have hfac : lam₁ + Complex.I * (relGroupVel ω 0 : ℂ) * (p₁ : ℂ) = 0 :=
      (mul_eq_zero.mp h2).resolve_right hβ
    have hlam : lam₁ = -(Complex.I * (relGroupVel ω 0 : ℂ) * (p₁ : ℂ)) := by
      linear_combination hfac
    rw [hlam]
    simp

/-- When $\tilde{c}_g(-1) = \tilde{c}_g(1)$ (which holds for every odd differentiable dispersion
relation), the modulational branch $\beta_{0,0} = 0$ and $\lambda_1 = -i \tilde{c}_g(1) p_1$
solves `(4.5a)`–`(4.5c)` for arbitrary $p_1 \in \mathbb{R}$ and $\beta_{0,1} \in \mathbb{C}$. -/
theorem bf_order1_unstable_branch {ω : ℝ → ℝ} (hodd : relGroupVel ω (-1) = relGroupVel ω 1)
    (p₁ : ℝ) (β₀₁ : ℂ) :
    bfOrder1Solvability ω p₁ 0 β₀₁ (-Complex.I * (relGroupVel ω 1 : ℂ) * (p₁ : ℂ)) := by
  rw [bfOrder1Solvability_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [hodd]
    ring
  · ring
  · ring

/-- Second-harmonic coefficient $v_{1,-2} = \frac{1}{c_0 - \omega(2)/2}$ in the first-order
eigenfunction correction $v_1$ (Eq. `(4.6)`). -/
noncomputable def bfOrder1ModeMinusTwo (ω : ℝ → ℝ) : ℝ :=
  1 / (carrierVel ω - ω 2 / 2)

@[simp]
theorem bfOrder1ModeMinusTwo_apply (ω : ℝ → ℝ) :
    bfOrder1ModeMinusTwo ω = 1 / (carrierVel ω - ω 2 / 2) := rfl

/-- Second-harmonic coefficient $v_{1,2} = \frac{\beta_{0,1}}{c_0 - \omega(2)/2}$ in the
first-order eigenfunction correction $v_1$ (Eq. `(4.6)`). -/
noncomputable def bfOrder1ModePlusTwo (ω : ℝ → ℝ) (β₀₁ : ℂ) : ℂ :=
  β₀₁ / ((carrierVel ω - ω 2 / 2 : ℝ) : ℂ)

@[simp]
theorem bfOrder1ModePlusTwo_apply (ω : ℝ → ℝ) (β₀₁ : ℂ) :
    bfOrder1ModePlusTwo ω β₀₁ = β₀₁ / ((carrierVel ω - ω 2 / 2 : ℝ) : ℂ) := rfl

theorem bfOrder1ModeMinusTwo_eq_two_mul_stokesCoeffD (ω : ℝ → ℝ) :
    bfOrder1ModeMinusTwo ω = 2 * stokesCoeffD ω := by
  rw [bfOrder1ModeMinusTwo_apply, stokesCoeffD_def, phaseVel_apply]
  have hden : carrierVel ω - ω 2 / 2 = (2 * (carrierVel ω - ω 2 / 2)) / 2 := by ring
  rw [hden, one_div_div]
  ring

/-! ### Section 4.3: $\mathcal{O}(\varepsilon^2)$ Solvability System and Elimination -/

/-- Nonlinear interaction coefficient $U = \frac{1}{\omega'(0) - \omega'(1)} +
\frac{1}{\omega(2) - 2 c_0}$ in Eq. `(4.8)`. -/
noncomputable def bfCoeffU (ω : ℝ → ℝ) : ℝ :=
  1 / (groupVel ω 0 - groupVel ω 1) + 1 / (ω 2 - 2 * carrierVel ω)

theorem bfCoeffU_def (ω : ℝ → ℝ) :
    bfCoeffU ω = 1 / (groupVel ω 0 - groupVel ω 1) + 1 / (ω 2 - 2 * carrierVel ω) := rfl

/-- Dispersive curvature coefficient $V = -\frac{1}{2} \omega''(1)$ in Eq. `(4.8)`. -/
noncomputable def bfCoeffV (ω : ℝ → ℝ) : ℝ :=
  -(1 / 2) * secondDerivDisp ω 1

theorem bfCoeffV_def (ω : ℝ → ℝ) :
    bfCoeffV ω = -(1 / 2) * secondDerivDisp ω 1 := rfl

/-- Benjamin–Feir (modulational instability) index
$\Delta_{\mathrm{BF}} = -\frac{U}{V} = 2 \frac{\frac{1}{\omega'(0)-\omega'(1)} +
\frac{1}{\omega(2)-2c_0}}{\omega''(1)}$ (Eq. `(4.12)`). -/
noncomputable def bfIndex (ω : ℝ → ℝ) : ℝ :=
  -(bfCoeffU ω / bfCoeffV ω)

theorem bfIndex_def (ω : ℝ → ℝ) :
    bfIndex ω = -(bfCoeffU ω / bfCoeffV ω) := rfl

theorem bfIndex_eq (ω : ℝ → ℝ) :
    bfIndex ω =
      2 * ((1 / (groupVel ω 0 - groupVel ω 1) + 1 / (ω 2 - 2 * carrierVel ω)) /
        secondDerivDisp ω 1) := by
  rw [bfIndex_def, bfCoeffU_def, bfCoeffV_def]
  ring

/-- Mean-mode coefficient $\beta_{1,0} = \frac{1 + \beta_{0,1}}{\omega'(1) - \omega'(0)}$ in
Eq. `(4.7a)`. -/
noncomputable def bfOrder1MeanCorrection (ω : ℝ → ℝ) (β₀₁ : ℂ) : ℂ :=
  (1 + β₀₁) / ((groupVel ω 1 - groupVel ω 0 : ℝ) : ℂ)

@[simp]
theorem bfOrder1MeanCorrection_apply (ω : ℝ → ℝ) (β₀₁ : ℂ) :
    bfOrder1MeanCorrection ω β₀₁ = (1 + β₀₁) / ((groupVel ω 1 - groupVel ω 0 : ℝ) : ℂ) := rfl

/-- Second-order ($\mathcal{O}(\varepsilon^2)$) Fredholm solvability conditions `(4.7b)`–`(4.7c)`
at modes $k = 1$ and $k = -1$. -/
def bfOrder2Solvability (ω : ℝ → ℝ) (r₁ p₁ : ℝ) (β₀₁ lam₂ : ℂ) : Prop :=
  Complex.I * lam₂ - (relGroupVel ω 1 : ℂ) * (r₁ : ℂ) * (p₁ : ℂ) -
      ((bfCoeffU ω : ℂ) + (bfCoeffV ω : ℂ) * (p₁ : ℂ) ^ 2) =
    (bfCoeffU ω : ℂ) * β₀₁ ∧
  β₀₁ * (Complex.I * lam₂ - (relGroupVel ω 1 : ℂ) * (r₁ : ℂ) * (p₁ : ℂ) +
      ((bfCoeffU ω : ℂ) + (bfCoeffV ω : ℂ) * (p₁ : ℂ) ^ 2)) =
    -(bfCoeffU ω : ℂ)

theorem bfOrder2Solvability_iff (ω : ℝ → ℝ) (r₁ p₁ : ℝ) (β₀₁ lam₂ : ℂ) :
    bfOrder2Solvability ω r₁ p₁ β₀₁ lam₂ ↔
      Complex.I * lam₂ - (relGroupVel ω 1 : ℂ) * (r₁ : ℂ) * (p₁ : ℂ) -
          ((bfCoeffU ω : ℂ) + (bfCoeffV ω : ℂ) * (p₁ : ℂ) ^ 2) =
        (bfCoeffU ω : ℂ) * β₀₁ ∧
      β₀₁ * (Complex.I * lam₂ - (relGroupVel ω 1 : ℂ) * (r₁ : ℂ) * (p₁ : ℂ) +
          ((bfCoeffU ω : ℂ) + (bfCoeffV ω : ℂ) * (p₁ : ℂ) ^ 2)) =
        -(bfCoeffU ω : ℂ) :=
  Iff.rfl

/-- Second-order eigenvalue correction $\lambda_2$ obtained by eliminating $p_1^2$ from
`(4.7b)`–`(4.7c)` (Eq. `(4.9a)`). -/
noncomputable def bfLambda2 (ω : ℝ → ℝ) (r₁ p₁ : ℝ) (β₀₁ : ℂ) : ℂ :=
  -Complex.I * (relGroupVel ω 1 : ℂ) * (r₁ : ℂ) * (p₁ : ℂ) +
    Complex.I * ((bfCoeffU ω / 2 : ℝ) : ℂ) * ((1 - β₀₁ ^ 2) / β₀₁)

@[simp]
theorem bfLambda2_apply (ω : ℝ → ℝ) (r₁ p₁ : ℝ) (β₀₁ : ℂ) :
    bfLambda2 ω r₁ p₁ β₀₁ =
      -Complex.I * (relGroupVel ω 1 : ℂ) * (r₁ : ℂ) * (p₁ : ℂ) +
        Complex.I * ((bfCoeffU ω / 2 : ℝ) : ℂ) * ((1 - β₀₁ ^ 2) / β₀₁) := rfl

/-- Algebraic elimination `(4.9a)`–`(4.9b)` from the $\mathcal{O}(\varepsilon^2)$ solvability
system `(4.7b)`–`(4.7c)` for $\beta_{0,1} \neq 0$ and $V \neq 0$. -/
theorem bf_order2_elimination {ω : ℝ → ℝ} {r₁ p₁ : ℝ} {β₀₁ lam₂ : ℂ}
    (hβ : β₀₁ ≠ 0) (hV : bfCoeffV ω ≠ 0)
    (hsolv : bfOrder2Solvability ω r₁ p₁ β₀₁ lam₂) :
    lam₂ = bfLambda2 ω r₁ p₁ β₀₁ ∧
    (p₁ : ℂ) ^ 2 =
      -(((bfCoeffU ω / (2 * bfCoeffV ω) : ℝ) : ℂ)) * ((1 + β₀₁) ^ 2 / β₀₁) := by
  rcases hsolv with ⟨hb, hc⟩
  set Z : ℂ := Complex.I * lam₂ - (relGroupVel ω 1 : ℂ) * (r₁ : ℂ) * (p₁ : ℂ)
  set W : ℂ := (bfCoeffU ω : ℂ) + (bfCoeffV ω : ℂ) * (p₁ : ℂ) ^ 2
  have hsum : 2 * β₀₁ * Z = (bfCoeffU ω : ℂ) * (β₀₁ ^ 2 - 1) := by
    linear_combination β₀₁ * hb + hc
  have hdiff : -2 * β₀₁ * W = (bfCoeffU ω : ℂ) * (β₀₁ ^ 2 + 1) := by
    linear_combination β₀₁ * hb - hc
  have hVc : (bfCoeffV ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hV
  refine ⟨?_, ?_⟩
  · rw [bfLambda2_apply]
    have hZ : Z = ((bfCoeffU ω / 2 : ℝ) : ℂ) * ((β₀₁ ^ 2 - 1) / β₀₁) := by
      rw [Complex.ofReal_div, Complex.ofReal_ofNat]
      field_simp [hβ]
      linear_combination hsum
    have hI : -Complex.I * Complex.I = (1 : ℂ) := by
      rw [neg_mul, Complex.I_mul_I, neg_neg]
    calc
      lam₂ = (-Complex.I) * (Z + (relGroupVel ω 1 : ℂ) * (r₁ : ℂ) * (p₁ : ℂ)) := by
        dsimp [Z]
        calc
          lam₂ = 1 * lam₂ := (one_mul lam₂).symm
          _ = (-Complex.I * Complex.I) * lam₂ := by rw [hI]
          _ = (-Complex.I) * (Complex.I * lam₂ - (relGroupVel ω 1 : ℂ) * (r₁ : ℂ) * (p₁ : ℂ) +
                (relGroupVel ω 1 : ℂ) * (r₁ : ℂ) * (p₁ : ℂ)) := by ring
      _ = -Complex.I * (relGroupVel ω 1 : ℂ) * (r₁ : ℂ) * (p₁ : ℂ) +
            Complex.I * ((bfCoeffU ω / 2 : ℝ) : ℂ) * ((1 - β₀₁ ^ 2) / β₀₁) := by
        rw [hZ, Complex.ofReal_div, Complex.ofReal_ofNat]
        field_simp [hβ]
        ring
  · have h2W : 2 * β₀₁ * W = -(bfCoeffU ω : ℂ) * (β₀₁ ^ 2 + 1) := by
      linear_combination -hdiff
    have h2Vp : 2 * β₀₁ * ((bfCoeffV ω : ℂ) * (p₁ : ℂ) ^ 2) =
        -(bfCoeffU ω : ℂ) * (1 + β₀₁) ^ 2 := by
      have hW' : (bfCoeffV ω : ℂ) * (p₁ : ℂ) ^ 2 = W - (bfCoeffU ω : ℂ) := by
        dsimp [W]; ring
      rw [hW']
      linear_combination h2W
    rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
    field_simp [hβ, hVc]
    linear_combination h2Vp

/-! ### Section 4.4: Unit-Circle Locus, Benjamin–Feir Index, Lemniscate & Regime Hierarchy -/

/-- Reality of $(1 + \beta_{0,1})^2 / \beta_{0,1}$ for $\beta_{0,1} \neq 0$ forces either
$\beta_{0,1} \in \mathbb{R} \setminus \{0\}$ or $|\beta_{0,1}|^2 = 1$ (Eq. `(4.10)`). -/
theorem bf_beta_real_or_unit_circle {β₀₁ : ℂ} (hβ : β₀₁ ≠ 0) :
    (((1 + β₀₁) ^ 2 / β₀₁).im = 0) ↔ β₀₁.im = 0 ∨ Complex.normSq β₀₁ = 1 := by
  have hns : Complex.normSq β₀₁ ≠ 0 := (Complex.normSq_pos.mpr hβ).ne'
  have him : ((1 + β₀₁) ^ 2 / β₀₁).im =
      β₀₁.im * (Complex.normSq β₀₁ - 1) / Complex.normSq β₀₁ := by
    simp only [Complex.div_im, sq, Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im,
      zero_add, Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
    field_simp [hns]
    ring
  rw [him, div_eq_zero_iff, mul_eq_zero, sub_eq_zero]
  simp [hns]

/-- When $\beta_{0,1} = r \in \mathbb{R} \setminus \{0\}$, the second-order eigenvalue correction
$\lambda_2$ is purely imaginary ($\mathrm{Re}(\lambda_2) = 0$), yielding no instability. -/
theorem bf_real_beta_stable (ω : ℝ → ℝ) (r₁ p₁ r : ℝ) :
    (bfLambda2 ω r₁ p₁ (r : ℂ)).re = 0 := by
  rw [bfLambda2_apply]
  have h1 : (-Complex.I * (relGroupVel ω 1 : ℂ) * (r₁ : ℂ) * (p₁ : ℂ)).re = 0 := by simp
  have h2 : (Complex.I * ((bfCoeffU ω / 2 : ℝ) : ℂ) * ((1 - (r : ℂ) ^ 2) / (r : ℂ))).re = 0 := by
    have hreal : ((1 - (r : ℂ) ^ 2) / (r : ℂ)) = (((1 - r ^ 2) / r : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hreal]
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [Complex.add_re, h1, h2, add_zero]

/-- On the unit circle $\beta_{0,1} = e^{i\theta}$,
$\frac{(1 + e^{i\theta})^2}{e^{i\theta}} = 4 \cos^2(\theta/2)$. -/
theorem bf_unit_circle_p1_sq (θ : ℝ) :
    (1 + Complex.exp (Complex.I * (θ : ℂ))) ^ 2 / Complex.exp (Complex.I * (θ : ℂ)) =
      ((4 * Real.cos (θ / 2) ^ 2 : ℝ) : ℂ) := by
  set z : ℂ := Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))
  have hz_ne : z ≠ 0 := Complex.exp_ne_zero _
  have hz_sq : z ^ 2 = Complex.exp (Complex.I * (θ : ℂ)) := by
    dsimp [z]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hz_inv : z⁻¹ = Complex.exp (Complex.I * ((-θ / 2 : ℝ) : ℂ)) := by
    dsimp [z]
    rw [← Complex.exp_neg]
    congr 1
    push_cast
    ring
  have hsum : z + z⁻¹ = ((2 * Real.cos (θ / 2) : ℝ) : ℂ) := by
    rw [hz_inv]
    dsimp [z]
    rw [mul_comm Complex.I, mul_comm Complex.I, Complex.exp_mul_I, Complex.exp_mul_I]
    have hneg : (-θ / 2 : ℝ) = -(θ / 2) := by ring
    rw [hneg, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
    push_cast
    ring
  rw [← hz_sq]
  have hfac : (1 + z ^ 2) ^ 2 / z ^ 2 = (z + z⁻¹) ^ 2 := by
    field_simp [hz_ne]
    ring
  rw [hfac, hsum]
  push_cast
  ring

/-- Unit-circle parametrization of $p_1^2 = 2\Delta_{\mathrm{BF}} \cos^2(\theta/2)$
(Eq. `(4.11b)`). -/
theorem bf_unit_circle_p1_sq_real {ω : ℝ → ℝ} {p₁ θ : ℝ} (hV : bfCoeffV ω ≠ 0)
    (hp : (p₁ : ℂ) ^ 2 =
      -(((bfCoeffU ω / (2 * bfCoeffV ω) : ℝ) : ℂ)) *
        ((1 + Complex.exp (Complex.I * (θ : ℂ))) ^ 2 / Complex.exp (Complex.I * (θ : ℂ)))) :
    p₁ ^ 2 = 2 * bfIndex ω * Real.cos (θ / 2) ^ 2 := by
  rw [bf_unit_circle_p1_sq] at hp
  have hre := congr_arg Complex.re hp
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
    Complex.ofReal_re] at hre
  rw [hre, bfIndex_def]
  field_simp [hV]
  ring

/-- Symmetric Floquet instability band $|p_1| \le \sqrt{2\Delta_{\mathrm{BF}}}$ when
$\Delta_{\mathrm{BF}} > 0$ (Eq. `(4.13)`). -/
theorem bf_floquet_interval {ω : ℝ → ℝ} {p₁ θ : ℝ} (hBF : 0 < bfIndex ω)
    (hp : p₁ ^ 2 = 2 * bfIndex ω * Real.cos (θ / 2) ^ 2) :
    |p₁| ≤ Real.sqrt (2 * bfIndex ω) := by
  have hcos : Real.cos (θ / 2) ^ 2 ≤ 1 := Real.cos_sq_le_one (θ / 2)
  have hsq : p₁ ^ 2 ≤ (Real.sqrt (2 * bfIndex ω)) ^ 2 := by
    rw [Real.sq_sqrt (by linarith), hp]
    nlinarith
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (Real.sqrt_nonneg _))

private theorem unit_circle_anti_symm_quot (θ : ℝ) :
    (1 - Complex.exp (Complex.I * (θ : ℂ)) ^ 2) / Complex.exp (Complex.I * (θ : ℂ)) =
      ((-2 * Real.sin θ : ℝ) : ℂ) * Complex.I := by
  set w : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hw_ne : w ≠ 0 := Complex.exp_ne_zero _
  have hw_inv : w⁻¹ = Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) := by
    dsimp [w]
    rw [← Complex.exp_neg]
    congr 1
    push_cast
    ring
  have hquot : (1 - w ^ 2) / w = w⁻¹ - w := by
    field_simp [hw_ne]
  rw [hquot, hw_inv]
  dsimp [w]
  rw [mul_comm Complex.I, mul_comm Complex.I, Complex.exp_mul_I, Complex.exp_mul_I,
    Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
  push_cast
  ring

private theorem unit_circle_imag_factor (U θ : ℝ) :
    Complex.I * ((U / 2 : ℝ) : ℂ) *
      ((1 - Complex.exp (Complex.I * (θ : ℂ)) ^ 2) / Complex.exp (Complex.I * (θ : ℂ))) =
      ((U * Real.sin θ : ℝ) : ℂ) := by
  rw [unit_circle_anti_symm_quot, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_mul,
    Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_mul]
  linear_combination ((U : ℂ) / 2) * ((-2 * (Real.sin θ : ℂ)) * Complex.I_mul_I)

/-- Real-part identity `(4.11a)` on the unit circle $\beta_{0,1} = e^{i\theta}$:
$\mathrm{Re}\!\left(i \frac{U}{2} \frac{1 - e^{2i\theta}}{e^{i\theta}}\right) =
U \sin\theta$. -/
theorem bf_unit_circle_lambda2_re (U θ : ℝ) :
    (Complex.I * ((U / 2 : ℝ) : ℂ) *
      ((1 - Complex.exp (Complex.I * (θ : ℂ)) ^ 2) / Complex.exp (Complex.I * (θ : ℂ)))).re =
      U * Real.sin θ := by
  rw [unit_circle_imag_factor, Complex.ofReal_re]

theorem bf_unit_circle_bfLambda2_re (ω : ℝ → ℝ) (r₁ p₁ θ : ℝ) :
    (bfLambda2 ω r₁ p₁ (Complex.exp (Complex.I * (θ : ℂ)))).re = bfCoeffU ω * Real.sin θ := by
  rw [bfLambda2_apply, Complex.add_re, unit_circle_imag_factor, Complex.ofReal_re]
  simp

theorem bf_unit_circle_bfLambda2_im (ω : ℝ → ℝ) (r₁ p₁ θ : ℝ) :
    (bfLambda2 ω r₁ p₁ (Complex.exp (Complex.I * (θ : ℂ)))).im =
      -relGroupVel ω 1 * r₁ * p₁ := by
  rw [bfLambda2_apply, Complex.add_im, unit_circle_imag_factor, Complex.ofReal_im, add_zero]
  simp only [neg_mul, Complex.neg_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Necessary and sufficient Benjamin–Feir instability criterion $\Delta_{\mathrm{BF}} > 0$
(Eq. `(4.12)`): there exist a phase $\theta \in \mathbb{R}$ and real Floquet perturbation $p_1$
satisfying $p_1^2 = 2\Delta_{\mathrm{BF}} \cos^2(\theta/2)$ with positive
$\mathcal{O}(\varepsilon^2)$ growth rate $U \sin\theta > 0$ if and only if
$\Delta_{\mathrm{BF}} > 0$. -/
theorem bf_instability_iff {ω : ℝ → ℝ} (hU : bfCoeffU ω ≠ 0) (hV : bfCoeffV ω ≠ 0) :
    0 < bfIndex ω ↔
      ∃ θ : ℝ, ∃ p₁ : ℝ,
        p₁ ^ 2 = 2 * bfIndex ω * Real.cos (θ / 2) ^ 2 ∧ 0 < bfCoeffU ω * Real.sin θ := by
  constructor
  · intro hBF
    by_cases hUpos : 0 < bfCoeffU ω
    · refine ⟨Real.pi / 2, Real.sqrt (bfIndex ω), ?_, ?_⟩
      · have hcos : Real.cos ((Real.pi / 2) / 2) = Real.sqrt 2 / 2 := by
          rw [show (Real.pi / 2) / 2 = Real.pi / 4 by ring, Real.cos_pi_div_four]
        rw [Real.sq_sqrt (le_of_lt hBF), hcos]
        ring_nf
        rw [Real.sq_sqrt (by norm_num)]
        ring
      · rw [Real.sin_pi_div_two, mul_one]
        exact hUpos
    · have hUneg : bfCoeffU ω < 0 := lt_of_le_of_ne (le_of_not_gt hUpos) hU
      refine ⟨-(Real.pi / 2), Real.sqrt (bfIndex ω), ?_, ?_⟩
      · have hcos : Real.cos (-(Real.pi / 2) / 2) = Real.sqrt 2 / 2 := by
          rw [show -(Real.pi / 2) / 2 = -(Real.pi / 4) by ring, Real.cos_neg,
            Real.cos_pi_div_four]
        rw [Real.sq_sqrt (le_of_lt hBF), hcos]
        ring_nf
        rw [Real.sq_sqrt (by norm_num)]
        ring
      · rw [Real.sin_neg, Real.sin_pi_div_two]
        linarith
  · rintro ⟨θ, p₁, hp, hgrowth⟩
    have hsin_ne : Real.sin θ ≠ 0 := by
      intro hs
      rw [hs, mul_zero] at hgrowth
      exact lt_irrefl 0 hgrowth
    have hcos_ne : Real.cos (θ / 2) ≠ 0 := by
      intro hc
      apply hsin_ne
      have h2 : θ = 2 * (θ / 2) := by ring
      rw [h2, Real.sin_two_mul, hc]
      ring
    have hcos_pos : 0 < Real.cos (θ / 2) ^ 2 := sq_pos_of_ne_zero hcos_ne
    have hBF_ne : bfIndex ω ≠ 0 := by
      rw [bfIndex_def]
      exact neg_ne_zero.mpr (div_ne_zero hU hV)
    have hBF_nonneg : 0 ≤ bfIndex ω := by
      by_contra hlt
      push Not at hlt
      have : p₁ ^ 2 < 0 := by
        rw [hp]
        nlinarith
      nlinarith [sq_nonneg p₁]
    exact lt_of_le_of_ne hBF_nonneg (Ne.symm hBF_ne)

/-! ### Growth-Rate Regime Comparison and Kawahara Non-Vacuity Witness -/

/-- Triad high-frequency instabilities ($\mathcal{O}(\varepsilon)$) always dominate the
Benjamin–Feir instability ($\mathcal{O}(\varepsilon^2)$) for sufficiently small $\varepsilon > 0$
(Section 4, p. 17). -/
theorem triad_dominates_bf_eventually {γ_T γ_BF : ℝ} (hT : 0 < γ_T) (hBF : 0 ≤ γ_BF) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀, γ_BF * ε ^ 2 < γ_T * ε := by
  by_cases h0 : γ_BF = 0
  · refine ⟨1, zero_lt_one, ?_⟩
    rintro ε ⟨hε0, _⟩
    rw [h0, zero_mul]
    exact mul_pos hT hε0
  · have hBFpos : 0 < γ_BF := lt_of_le_of_ne hBF (Ne.symm h0)
    refine ⟨γ_T / γ_BF, div_pos hT hBFpos, ?_⟩
    rintro ε ⟨hε0, hε1⟩
    have hmul : γ_BF * ε < γ_T := (lt_div_iff₀' hBFpos).mp hε1
    calc
      γ_BF * ε ^ 2 = (γ_BF * ε) * ε := by ring
      _ < γ_T * ε := mul_lt_mul_of_pos_right hmul hε0

/-- When no triad instability is present, the quartet high-frequency instability and the
Benjamin–Feir instability compete at the same order $\mathcal{O}(\varepsilon^2)$
(Section 4, Eq. `(4.15)`). -/
theorem quartet_vs_bf_comparison {γ_Q γ_BF ε : ℝ} (hε : ε ≠ 0) :
    γ_Q * ε ^ 2 < γ_BF * ε ^ 2 ↔ γ_Q < γ_BF :=
  mul_lt_mul_iff_left₀ (sq_pos_of_ne_zero hε)

/-- Non-vacuity witness (Figure 6, left panel): for the Kawahara equation
$\omega(k) = -3k^3 + k^5$ ($a = -3, b = 1$), $\Delta_{\mathrm{BF}} = 1/3 > 0$. -/
theorem kawahara_neg3_one_bfIndex :
    bfIndex (kawaharaDispersion (-3) 1) = 1 / 3 ∧
    0 < bfIndex (kawaharaDispersion (-3) 1) := by
  have hval : bfIndex (kawaharaDispersion (-3) 1) = 1 / 3 := by
    rw [bfIndex_eq]
    simp only [kawahara_groupVel, kawahara_carrierVel, kawahara_secondDerivDisp,
      kawaharaDispersion_apply]
    norm_num
  exact ⟨hval, by linarith⟩

end Papers.arxiv_2603_14090
