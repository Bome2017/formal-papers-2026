module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Germain, Joonhyun La, Angeliki
   Menegaki, "A review on the kinetic theory of oscillator chains", arXiv:2606.01358 (v1),
   https://arxiv.org/abs/2606.01358. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2606_01358.ResonantSets

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Oscillator Chain Models, Toda Integrability, and FPUTα Kernel Computation

Formalizes Section 5 of Pierre Germain, Joonhyun La, and Angeliki
Menegaki, *A review on the kinetic theory of oscillator chains* (`arXiv:2606.01358v1`), under
standard Lean axioms:

* Unpinned $\mathrm{FPUT}(\alpha + \beta)$ interaction potential (`fputAlphaBetaPotential`) and
  four-wave kinetic kernel `\eqref{formulaK}` (`fputAlphaBetaKernel`), specializations to
  $\mathrm{FPUT}\alpha$ and $\mathrm{FPUT}\beta$, and pointwise nonnegativity.
* Toda lattice potential (`todaPotential`), fourth-order Taylor matching with
  `fputAlphaBetaPotential (-1 / 2) (1 / 6)`, and vanishing of its kinetic kernel
  (`toda_kinetic_kernel_eq_zero`).
* Nonvanishing normal-form denominators (`fputAlphaResonantDenoms_ne_zero`) and the Section 5.3
  algebraic resonant identity $= -1$ (`fputAlpha_normalForm_resonant_identity`,
  `fputAlphaBeta_effective_symbol_sq_eq_kernel`) on
  $\mathscr{R}^{-,+,+}_{\mathrm{eff}}(\omega_{\mathrm{FPUT}})$.
-/

public section
noncomputable section

open Set Filter Topology PhononBoltzmann

namespace Papers.arxiv_2606_01358

private abbrev T := AddCircle (2 * Real.pi)

/-! ### Oscillator Chain Models, Toda Integrability, and FPUTα Kernel Computation -/

section ModelsAndFputAlpha

/-- Nearest-neighbor $\mathrm{FPUT}(\alpha + \beta)$ interaction potential
$V_{\alpha,\beta}(x) = \frac{1}{2}x^2 + \frac{\alpha}{3}x^3 + \frac{\beta}{4}x^4$. -/
def fputAlphaBetaPotential (α β x : ℝ) : ℝ :=
  (1 / 2) * x ^ 2 + (α / 3) * x ^ 3 + (β / 4) * x ^ 4
theorem fputAlphaBetaPotential_def (α β x : ℝ) :
    fputAlphaBetaPotential α β x = (1 / 2) * x ^ 2 + (α / 3) * x ^ 3 + (β / 4) * x ^ 4 := by rfl

/-- Four-wave kinetic kernel of the $\mathrm{FPUT}(\alpha + \beta)$ oscillator chain. -/
def fputAlphaBetaKernel (α β : ℝ) (ξ₀ ξ₁ ξ₂ ξ₃ : AddCircle (2 * Real.pi)) : ℝ :=
  (1 / (16 * Real.pi ^ 4)) * (-α ^ 2 / 3 + β / 2) ^ 2 *
    (fputDispersion ξ₀ * fputDispersion ξ₁ * fputDispersion ξ₂ * fputDispersion ξ₃)
theorem fputAlphaBetaKernel_def (α β : ℝ) (ξ₀ ξ₁ ξ₂ ξ₃ : AddCircle (2 * Real.pi)) :
    fputAlphaBetaKernel α β ξ₀ ξ₁ ξ₂ ξ₃ =
      (1 / (16 * Real.pi ^ 4)) * (-α ^ 2 / 3 + β / 2) ^ 2 *
        (fputDispersion ξ₀ * fputDispersion ξ₁ * fputDispersion ξ₂ * fputDispersion ξ₃) := by rfl

/-- Specialization of `fputAlphaBetaKernel` to $\mathrm{FPUT}\alpha$ ($\beta = 0$). -/
theorem fputAlphaBetaKernel_beta_zero (α : ℝ) (ξ₀ ξ₁ ξ₂ ξ₃ : AddCircle (2 * Real.pi)) :
    fputAlphaBetaKernel α 0 ξ₀ ξ₁ ξ₂ ξ₃ = (α ^ 4 / (144 * Real.pi ^ 4)) *
      (fputDispersion ξ₀ * fputDispersion ξ₁ * fputDispersion ξ₂ * fputDispersion ξ₃) := by
  rw [fputAlphaBetaKernel_def]; ring

/-- Specialization of `fputAlphaBetaKernel` to $\mathrm{FPUT}\beta$ ($\alpha = 0$). -/
theorem fputAlphaBetaKernel_alpha_zero (β : ℝ) (ξ₀ ξ₁ ξ₂ ξ₃ : AddCircle (2 * Real.pi)) :
    fputAlphaBetaKernel 0 β ξ₀ ξ₁ ξ₂ ξ₃ = (β ^ 2 / (64 * Real.pi ^ 4)) *
      (fputDispersion ξ₀ * fputDispersion ξ₁ * fputDispersion ξ₂ * fputDispersion ξ₃) := by
  rw [fputAlphaBetaKernel_def]; ring

/-- `fputAlphaBetaKernel` is pointwise nonnegative across $\mathbb{T}^4$. -/
theorem fputAlphaBetaKernel_nonneg (α β : ℝ) (ξ₀ ξ₁ ξ₂ ξ₃ : AddCircle (2 * Real.pi)) :
    0 ≤ fputAlphaBetaKernel α β ξ₀ ξ₁ ξ₂ ξ₃ := by
  rw [fputAlphaBetaKernel_def]
  exact mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
    (mul_nonneg (mul_nonneg (mul_nonneg (fputDispersion_nonneg ξ₀) (fputDispersion_nonneg ξ₁))
      (fputDispersion_nonneg ξ₂)) (fputDispersion_nonneg ξ₃))

/-- Toda lattice interaction potential $V_{\mathrm{Toda}}(x) = e^{-x} + x - 1$. -/
def todaPotential (x : ℝ) : ℝ := Real.exp (-x) + x - 1
theorem todaPotential_def (x : ℝ) : todaPotential x = Real.exp (-x) + x - 1 := by rfl

/-- Derivatives of `todaPotential` up to fourth order at $x = 0$. -/
theorem todaPotential_derivatives_at_zero :
    todaPotential 0 = 0 ∧ deriv todaPotential 0 = 0 ∧
      iteratedDeriv 2 todaPotential 0 = 1 ∧ iteratedDeriv 3 todaPotential 0 = -1 ∧
      iteratedDeriv 4 todaPotential 0 = 1 := by
  have hd1 : deriv todaPotential = fun x : ℝ ↦ -Real.exp (-x) + 1 := funext fun x ↦ by
    rw [show todaPotential = fun y ↦ Real.exp (-y) + y - 1 from funext todaPotential_def]
    exact ((((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id' x).neg).add (hasDerivAt_id' x)
      ).sub_const 1 |>.congr_deriv (by ring)).deriv
  have hd2 : iteratedDeriv 2 todaPotential = fun x : ℝ ↦ Real.exp (-x) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd1]; ext x
    exact ((((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id' x).neg).neg.add_const 1
      ).congr_deriv (by ring)).deriv
  have hd3 : iteratedDeriv 3 todaPotential = fun x : ℝ ↦ -Real.exp (-x) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, hd2]; ext x
    exact (((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id' x).neg).congr_deriv (by ring)).deriv
  have hd4 : iteratedDeriv 4 todaPotential = fun x : ℝ ↦ Real.exp (-x) := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, iteratedDeriv_succ, hd3]; ext x
    exact ((((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id' x).neg).neg).congr_deriv
      (by ring)).deriv
  exact ⟨by simp [todaPotential_def], by rw [hd1]; simp, by rw [hd2]; simp,
    by rw [hd3]; simp, by rw [hd4]; simp⟩

/-- `todaPotential` matches `fputAlphaBetaPotential (-1 / 2) (1 / 6)` to fourth order at $x = 0$.
-/
theorem todaPotential_iteratedDeriv_eq_fputAlphaBeta {k : ℕ} (hk : k ≤ 4) :
    iteratedDeriv k todaPotential 0 =
      iteratedDeriv k (fputAlphaBetaPotential (-1 / 2) (1 / 6)) 0 := by
  obtain ⟨_, ht1, ht2, ht3, ht4⟩ := todaPotential_derivatives_at_zero
  set P : ℝ → ℝ := fputAlphaBetaPotential (-1 / 2) (1 / 6)
  have hP1 : deriv P = fun x : ℝ ↦ x - (1 / 2) * x ^ 2 + (1 / 6) * x ^ 3 := funext fun x ↦ by
    rw [show P = fun y ↦ (1 / 2) * y ^ 2 + (-1 / 2 / 3) * y ^ 3 + (1 / 6 / 4) * y ^ 4 from
      funext (fputAlphaBetaPotential_def (-1 / 2) (1 / 6))]
    exact (((((hasDerivAt_pow 2 x).const_mul (1 / 2)).add
      ((hasDerivAt_pow 3 x).const_mul (-1 / 2 / 3))).add
      ((hasDerivAt_pow 4 x).const_mul (1 / 6 / 4))).congr_deriv (by ring)).deriv
  have hP2 : iteratedDeriv 2 P = fun x : ℝ ↦ 1 - x + (1 / 2) * x ^ 2 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hP1]; ext x
    exact (((((hasDerivAt_id' x).sub ((hasDerivAt_pow 2 x).const_mul (1 / 2))).add
      ((hasDerivAt_pow 3 x).const_mul (1 / 6)))).congr_deriv (by ring)).deriv
  have hP3 : iteratedDeriv 3 P = fun x : ℝ ↦ -1 + x := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, hP2]; ext x
    exact (((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).add
      ((hasDerivAt_pow 2 x).const_mul (1 / 2)))).congr_deriv (by ring)).deriv
  have hP4 : iteratedDeriv 4 P = fun _ : ℝ ↦ 1 := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, iteratedDeriv_succ, hP3]; ext x
    exact (((hasDerivAt_const x (-1 : ℝ)).add (hasDerivAt_id' x)).congr_deriv (by ring)).deriv
  interval_cases k
  · simp [P, fputAlphaBetaPotential_def, todaPotential_def]
  · rw [iteratedDeriv_one, iteratedDeriv_one, ht1, hP1]; norm_num
  · rw [ht2, hP2]; norm_num
  · rw [ht3, hP3]; norm_num
  · rw [ht4, hP4]

/-- At the Toda parameters $(\alpha, \beta) = (-1/2, 1/6)$, the four-wave kinetic kernel vanishes
identically. -/
theorem toda_kinetic_kernel_eq_zero (ξ₀ ξ₁ ξ₂ ξ₃ : AddCircle (2 * Real.pi)) :
    fputAlphaBetaKernel (-1 / 2) (1 / 6) ξ₀ ξ₁ ξ₂ ξ₃ = 0 := by
  rw [fputAlphaBetaKernel_def]; norm_num

private lemma sin_diff_quarter_ne_zero {u₀ u₂ : ℝ} (hu₀ : u₀ ∈ Ioo 0 (Real.pi / 2))
    (hu₂ : u₂ ∈ Ioo 0 (Real.pi / 2)) (hne : u₀ ≠ u₂) : Real.sin (u₀ - u₂) ≠ 0 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · intro h; have hp := Real.sin_pos_of_pos_of_lt_pi (x := u₂ - u₀) (by linarith)
      (by linarith [hu₀.1, hu₂.2, Real.pi_pos])
    rw [show u₂ - u₀ = -(u₀ - u₂) by ring, Real.sin_neg, h, neg_zero] at hp; exact lt_irrefl 0 hp
  · exact (Real.sin_pos_of_pos_of_lt_pi (by linarith)
      (by linarith [hu₀.2, hu₂.1, Real.pi_pos])).ne'

private lemma sin_sub_sq_sub_sin_sq (a b : ℝ) :
    (Real.sin a - Real.sin b) ^ 2 - Real.sin (a - b) ^ 2 =
      -4 * Real.sin a * Real.sin b * Real.sin ((a - b) / 2) ^ 2 := by
  simpa [sub_eq_add_neg, Real.sin_neg] using sin_add_sq_sub_sin_sq a (-b)

/-- All three normal-form denominators in the $\mathrm{FPUT}\alpha$ effective quartic Hamiltonian
are strictly nonzero on $\mathscr{R}^{-,+,+}_{\mathrm{eff}}(\omega_{\mathrm{FPUT}})$. -/
theorem fputAlphaResonantDenoms_ne_zero {ξ₀ ξ₁ ξ₂ ξ₃ : AddCircle (2 * Real.pi)}
    (heff : (ξ₀, ξ₁, ξ₂, ξ₃) ∈ effectiveCubicResonantSet fputDispersion) :
    0 < (fputDispersion ξ₀ + fputDispersion ξ₁) ^ 2 - fputDispersion (ξ₀ + ξ₁) ^ 2 ∧
      (fputDispersion ξ₀ - fputDispersion ξ₂) ^ 2 - fputDispersion (ξ₀ - ξ₂) ^ 2 < 0 ∧
      (fputDispersion ξ₀ - fputDispersion ξ₃) ^ 2 - fputDispersion (ξ₀ - ξ₃) ^ 2 < 0 := by
  obtain ⟨h0, h1, h2, h3, h02, h03, _⟩ := effective_fput_nonzero_and_distinct heff
  have hlt1 : fputDispersion (ξ₀ + ξ₁) < fputDispersion ξ₀ + fputDispersion ξ₁ :=
    lt_of_le_of_ne (fputDispersion_add_le ξ₀ ξ₁) fun heq ↦
      ((fputDispersion_add_eq_iff ξ₀ ξ₁).mp heq).elim h0 h1
  have hdiff_neg : ∀ {η : T}, η ≠ 0 → ξ₀ ≠ η →
      (fputDispersion ξ₀ - fputDispersion η) ^ 2 - fputDispersion (ξ₀ - η) ^ 2 < 0 :=
    fun {η} hη h0η ↦ by
      have hu₀ := quarter_toIco_mem h0; have huη := quarter_toIco_mem hη
      set u₀ := toIcoTwoPi ξ₀ / 4; set uη := toIcoTwoPi η / 4
      have hsub : ξ₀ - η = ((toIcoTwoPi ξ₀ - toIcoTwoPi η : ℝ) : T) := by
        rw [QuotientAddGroup.mk_sub, coe_toIcoTwoPi, coe_toIcoTwoPi]
      rw [fputDispersion_eq_sin_half ξ₀, fputDispersion_eq_sin_half η, hsub, fputDispersion_coe,
        sq_abs, show toIcoTwoPi ξ₀ / 2 = 2 * u₀ by dsimp [u₀]; ring,
        show toIcoTwoPi η / 2 = 2 * uη by dsimp [uη]; ring,
        show (toIcoTwoPi ξ₀ - toIcoTwoPi η) / 2 = 2 * u₀ - 2 * uη by dsimp [u₀, uη]; ring,
        sin_sub_sq_sub_sin_sq, show (2 * u₀ - 2 * uη) / 2 = u₀ - uη by ring]
      have hs0 := Real.sin_pos_of_pos_of_lt_pi (x := 2 * u₀)
        (by linarith [hu₀.1]) (by linarith [hu₀.2])
      have hsη := Real.sin_pos_of_pos_of_lt_pi (x := 2 * uη)
        (by linarith [huη.1]) (by linarith [huη.2])
      have hne_u : u₀ ≠ uη := fun heq ↦ h0η (by
        rw [← coe_toIcoTwoPi ξ₀, ← coe_toIcoTwoPi η, show toIcoTwoPi ξ₀ = toIcoTwoPi η by
          dsimp [u₀, uη] at heq; linarith])
      nlinarith [mul_pos hs0 hsη, sq_pos_of_ne_zero (sin_diff_quarter_ne_zero hu₀ huη hne_u)]
  exact ⟨by nlinarith [fputDispersion_nonneg (ξ₀ + ξ₁)], hdiff_neg h2 h02, hdiff_neg h3 h03⟩

private lemma fputAlpha_sum_term_tan {u₀ u₁ : ℝ} (hu₀ : u₀ ∈ Ioo 0 (Real.pi / 2))
    (hu₁ : u₁ ∈ Ioo 0 (Real.pi / 2)) :
    Real.sin (2 * u₀ + 2 * u₁) ^ 2 /
        ((Real.sin (2 * u₀) + Real.sin (2 * u₁)) ^ 2 - Real.sin (2 * u₀ + 2 * u₁) ^ 2) =
      (1 - Real.tan u₀ * Real.tan u₁) ^ 2 / (4 * Real.tan u₀ * Real.tan u₁) := by
  have hc0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith [hu₀.1, Real.pi_pos], hu₀.2⟩).ne'
  have hc1 := (Real.cos_pos_of_mem_Ioo ⟨by linarith [hu₁.1, Real.pi_pos], hu₁.2⟩).ne'
  have hs0 := (Real.sin_pos_of_pos_of_lt_pi hu₀.1 (by linarith [hu₀.2, Real.pi_pos])).ne'
  have hs1 := (Real.sin_pos_of_pos_of_lt_pi hu₁.1 (by linarith [hu₁.2, Real.pi_pos])).ne'
  have hs01 := (Real.sin_pos_of_pos_of_lt_pi (x := u₀ + u₁)
    (by linarith [hu₀.1, hu₁.1]) (by linarith [hu₀.2, hu₁.2])).ne'
  rw [sin_add_sq_sub_sin_sq, show (2 * u₀ + 2 * u₁) / 2 = u₀ + u₁ by ring,
    show 2 * u₀ + 2 * u₁ = 2 * (u₀ + u₁) by ring, Real.sin_two_mul (u₀ + u₁),
    Real.sin_two_mul u₀, Real.sin_two_mul u₁, Real.cos_add, Real.tan_eq_sin_div_cos,
    Real.tan_eq_sin_div_cos]
  field_simp [hc0, hc1, hs0, hs1, hs01]

private lemma fputAlpha_diff_term_tan {u₀ u₂ : ℝ} (hu₀ : u₀ ∈ Ioo 0 (Real.pi / 2))
    (hu₂ : u₂ ∈ Ioo 0 (Real.pi / 2)) (hne : u₀ ≠ u₂) :
    Real.sin (2 * u₀ - 2 * u₂) ^ 2 /
        ((Real.sin (2 * u₀) - Real.sin (2 * u₂)) ^ 2 - Real.sin (2 * u₀ - 2 * u₂) ^ 2) =
      -(1 + Real.tan u₀ * Real.tan u₂) ^ 2 / (4 * Real.tan u₀ * Real.tan u₂) := by
  have hc0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith [hu₀.1, Real.pi_pos], hu₀.2⟩).ne'
  have hc2 := (Real.cos_pos_of_mem_Ioo ⟨by linarith [hu₂.1, Real.pi_pos], hu₂.2⟩).ne'
  have hs0 := (Real.sin_pos_of_pos_of_lt_pi hu₀.1 (by linarith [hu₀.2, Real.pi_pos])).ne'
  have hs2 := (Real.sin_pos_of_pos_of_lt_pi hu₂.1 (by linarith [hu₂.2, Real.pi_pos])).ne'
  have hsd := sin_diff_quarter_ne_zero hu₀ hu₂ hne
  rw [sin_sub_sq_sub_sin_sq, show (2 * u₀ - 2 * u₂) / 2 = u₀ - u₂ by ring,
    show 2 * u₀ - 2 * u₂ = 2 * (u₀ - u₂) by ring, Real.sin_two_mul (u₀ - u₂),
    Real.sin_two_mul u₀, Real.sin_two_mul u₂, Real.cos_sub, Real.tan_eq_sin_div_cos,
    Real.tan_eq_sin_div_cos]
  field_simp [hc0, hc2, hs0, hs2, hsd]

/-- On $\mathscr{R}^{-,+,+}_{\mathrm{eff}}(\omega_{\mathrm{FPUT}})$, the three normal-form rational
factors in the $\mathrm{FPUT}\alpha$ effective Hamiltonian sum identically to $-1$. -/
theorem fputAlpha_normalForm_resonant_identity {ξ₀ ξ₁ ξ₂ ξ₃ : AddCircle (2 * Real.pi)}
    (heff : (ξ₀, ξ₁, ξ₂, ξ₃) ∈ effectiveCubicResonantSet fputDispersion) :
    let ω := fputDispersion
    ω (ξ₀ + ξ₁) ^ 2 / ((ω ξ₀ + ω ξ₁) ^ 2 - ω (ξ₀ + ξ₁) ^ 2) +
      ω (ξ₀ - ξ₂) ^ 2 / ((ω ξ₀ - ω ξ₂) ^ 2 - ω (ξ₀ - ξ₂) ^ 2) +
      ω (ξ₀ - ξ₃) ^ 2 / ((ω ξ₀ - ω ξ₃) ^ 2 - ω (ξ₀ - ξ₃) ^ 2) = -1 := by
  intro ω
  obtain ⟨h0, h1, h2, h3, h02, h03, _⟩ := effective_fput_nonzero_and_distinct heff
  have htwo_pi := effective_fput_sum_diff_two_pi heff
  rw [mem_effectiveCubicResonantSet, mem_cubicResonantSet] at heff
  rcases heff with ⟨⟨_, hmod⟩, _⟩
  simp only [signOfBool_false, signOfBool_true, neg_one_mul, one_mul] at hmod
  have hu₀ := quarter_toIco_mem h0; have hu₁ := quarter_toIco_mem h1
  have hu₂ := quarter_toIco_mem h2; have hu₃ := quarter_toIco_mem h3
  set u₀ := toIcoTwoPi ξ₀ / 4; set u₁ := toIcoTwoPi ξ₁ / 4
  set u₂ := toIcoTwoPi ξ₂ / 4; set u₃ := toIcoTwoPi ξ₃ / 4
  have hne02 : u₀ ≠ u₂ := fun h ↦ h02 (by
    rw [← coe_toIcoTwoPi ξ₀, ← coe_toIcoTwoPi ξ₂, show toIcoTwoPi ξ₀ = toIcoTwoPi ξ₂ by
      dsimp [u₀, u₂] at h; linarith])
  have hne03 : u₀ ≠ u₃ := fun h ↦ h03 (by
    rw [← coe_toIcoTwoPi ξ₀, ← coe_toIcoTwoPi ξ₃, show toIcoTwoPi ξ₀ = toIcoTwoPi ξ₃ by
      dsimp [u₀, u₃] at h; linarith])
  have hrew_sum : ω (ξ₀ + ξ₁) ^ 2 / ((ω ξ₀ + ω ξ₁) ^ 2 - ω (ξ₀ + ξ₁) ^ 2) =
      (1 - Real.tan u₀ * Real.tan u₁) ^ 2 / (4 * Real.tan u₀ * Real.tan u₁) := by
    have hcoe : ξ₀ + ξ₁ = ((toIcoTwoPi ξ₀ + toIcoTwoPi ξ₁ : ℝ) : T) := by
      rw [QuotientAddGroup.mk_add, coe_toIcoTwoPi, coe_toIcoTwoPi]
    dsimp only [ω]; rw [hcoe, fputDispersion_coe, sq_abs, fputDispersion_eq_sin_half ξ₀,
      fputDispersion_eq_sin_half ξ₁, show toIcoTwoPi ξ₀ / 2 = 2 * u₀ by dsimp [u₀]; ring,
      show toIcoTwoPi ξ₁ / 2 = 2 * u₁ by dsimp [u₁]; ring,
      show (toIcoTwoPi ξ₀ + toIcoTwoPi ξ₁) / 2 = 2 * u₀ + 2 * u₁ by dsimp [u₀, u₁]; ring]
    exact fputAlpha_sum_term_tan hu₀ hu₁
  have hrew_diff : ∀ {η : T} {uη : ℝ}, uη = toIcoTwoPi η / 4 →
      uη ∈ Ioo 0 (Real.pi / 2) → u₀ ≠ uη →
      ω (ξ₀ - η) ^ 2 / ((ω ξ₀ - ω η) ^ 2 - ω (ξ₀ - η) ^ 2) =
        -(1 + Real.tan u₀ * Real.tan uη) ^ 2 / (4 * Real.tan u₀ * Real.tan uη) :=
    fun {η uη} huη_def huη hne ↦ by
      have hcoe : ξ₀ - η = ((toIcoTwoPi ξ₀ - toIcoTwoPi η : ℝ) : T) := by
        rw [QuotientAddGroup.mk_sub, coe_toIcoTwoPi, coe_toIcoTwoPi]
      dsimp only [ω]; rw [hcoe, fputDispersion_coe, sq_abs, fputDispersion_eq_sin_half ξ₀,
        fputDispersion_eq_sin_half η, show toIcoTwoPi ξ₀ / 2 = 2 * u₀ by dsimp [u₀]; ring,
        show toIcoTwoPi η / 2 = 2 * uη by rw [huη_def]; ring,
        show (toIcoTwoPi ξ₀ - toIcoTwoPi η) / 2 = 2 * u₀ - 2 * uη by
          dsimp [u₀]; rw [huη_def]; ring]
      exact fputAlpha_diff_term_tan hu₀ huη hne
  rw [hrew_sum, hrew_diff rfl hu₂ hne02, hrew_diff rfl hu₃ hne03]
  set t₀ := Real.tan u₀; set t₁ := Real.tan u₁; set t₂ := Real.tan u₂; set t₃ := Real.tan u₃
  have ht₀ : 0 < t₀ := Real.tan_pos_of_pos_of_lt_pi_div_two hu₀.1 hu₀.2
  have ht₁ : 0 < t₁ := Real.tan_pos_of_pos_of_lt_pi_div_two hu₁.1 hu₁.2
  have ht₂ : 0 < t₂ := Real.tan_pos_of_pos_of_lt_pi_div_two hu₂.1 hu₂.2
  have hsin_tan : ∀ {u : ℝ}, u ∈ Ioo 0 (Real.pi / 2) →
      Real.sin (2 * u) = 2 * Real.tan u / (1 + Real.tan u ^ 2) := fun {u} hu ↦ by
    have hc := (Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1, Real.pi_pos], hu.2⟩).ne'
    have hd : 1 + (Real.sin u / Real.cos u) ^ 2 ≠ 0 := by positivity
    rw [Real.sin_two_mul, Real.tan_eq_sin_div_cos]; field_simp [hc, hd]
    linear_combination Real.sin u * Real.sin_sq_add_cos_sq u
  have henergy : 2 * t₀ / (1 + t₀ ^ 2) + 2 * t₁ / (1 + t₁ ^ 2) -
      2 * t₂ / (1 + t₂ ^ 2) - 2 * t₃ / (1 + t₃ ^ 2) = 0 := by
    have hm : Real.sin (2 * u₀) + Real.sin (2 * u₁) - Real.sin (2 * u₂) -
        Real.sin (2 * u₃) = 0 := by
      rw [show 2 * u₀ = toIcoTwoPi ξ₀ / 2 by dsimp [u₀]; ring,
        show 2 * u₁ = toIcoTwoPi ξ₁ / 2 by dsimp [u₁]; ring,
        show 2 * u₂ = toIcoTwoPi ξ₂ / 2 by dsimp [u₂]; ring,
        show 2 * u₃ = toIcoTwoPi ξ₃ / 2 by dsimp [u₃]; ring,
        ← fputDispersion_eq_sin_half, ← fputDispersion_eq_sin_half,
        ← fputDispersion_eq_sin_half, ← fputDispersion_eq_sin_half]
      linarith
    rwa [hsin_tan hu₀, hsin_tan hu₁, hsin_tan hu₂, hsin_tan hu₃] at hm
  set a := t₀ + t₁ - t₂ + t₀ * t₁ * t₂
  set b := 1 - t₀ * t₁ + t₀ * t₂ + t₁ * t₂
  have hc0 := Real.cos_pos_of_mem_Ioo ⟨by linarith [hu₀.1, Real.pi_pos], hu₀.2⟩
  have hc1 := Real.cos_pos_of_mem_Ioo ⟨by linarith [hu₁.1, Real.pi_pos], hu₁.2⟩
  have hc2 := Real.cos_pos_of_mem_Ioo ⟨by linarith [hu₂.1, Real.pi_pos], hu₂.2⟩
  have hc3 := Real.cos_pos_of_mem_Ioo ⟨by linarith [hu₃.1, Real.pi_pos], hu₃.2⟩
  have hs3 := Real.sin_pos_of_pos_of_lt_pi hu₃.1 (by linarith [hu₃.2, Real.pi_pos])
  set θ := u₀ + u₁ - u₂
  have hsinθ : Real.sin θ = Real.cos u₀ * Real.cos u₁ * Real.cos u₂ * a := by
    dsimp only [θ, a, t₀, t₁, t₂]
    rw [Real.sin_sub, Real.sin_add, Real.cos_add, Real.tan_eq_sin_div_cos,
      Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
    field_simp [hc0.ne', hc1.ne', hc2.ne']; ring
  have hcosθ : Real.cos θ = Real.cos u₀ * Real.cos u₁ * Real.cos u₂ * b := by
    dsimp only [θ, b, t₀, t₁, t₂]
    rw [Real.cos_sub, Real.sin_add, Real.cos_add, Real.tan_eq_sin_div_cos,
      Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
    field_simp [hc0.ne', hc1.ne', hc2.ne']; ring
  have hcos_orth : Real.cos (θ - u₃) = 0 := by
    rcases htwo_pi with hneg | hpos
    · rw [show θ - u₃ = -(Real.pi / 2) by dsimp [θ, u₀, u₁, u₂, u₃]; linarith,
        Real.cos_neg, Real.cos_pi_div_two]
    · rw [show θ - u₃ = Real.pi / 2 by dsimp [θ, u₀, u₁, u₂, u₃]; linarith, Real.cos_pi_div_two]
  have hab_rel : b * Real.cos u₃ + a * Real.sin u₃ = 0 := by
    rw [Real.cos_sub, hcosθ, hsinθ] at hcos_orth
    exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hc0.ne' hc1.ne') hc2.ne')
      (by linear_combination hcos_orth)
  have hab_sq : a ^ 2 + b ^ 2 = (1 + t₀ ^ 2) * (1 + t₁ ^ 2) * (1 + t₂ ^ 2) := by
    dsimp [a, b]; ring
  have ha_ne : a ≠ 0 := fun ha0 ↦ by
    have hb0 : b = 0 := mul_right_cancel₀ hc3.ne' (by rw [ha0] at hab_rel; linarith)
    have hpos_rhs : 0 < (1 + t₀ ^ 2) * (1 + t₁ ^ 2) * (1 + t₂ ^ 2) := by positivity
    rw [ha0, hb0] at hab_sq; linarith
  have hb_ne : b ≠ 0 := fun hb0 ↦
    ha_ne (mul_right_cancel₀ hs3.ne' (by rw [hb0] at hab_rel; linarith))
  have ht3_eq : t₃ = -b / a := by
    dsimp [t₃]; rw [Real.tan_eq_sin_div_cos]; field_simp [hc3.ne', ha_ne]
    linear_combination hab_rel
  have ht3_term : 2 * t₃ / (1 + t₃ ^ 2) =
      -2 * a * b / ((1 + t₀ ^ 2) * (1 + t₁ ^ 2) * (1 + t₂ ^ 2)) := by
    rw [ht3_eq, ← hab_sq]
    have hab_ne : a ^ 2 + b ^ 2 ≠ 0 := by rw [hab_sq]; positivity
    have h1ba : 1 + (-b / a) ^ 2 ≠ 0 := by positivity
    field_simp [ha_ne, hab_ne, h1ba]
  rw [ht3_term] at henergy
  have hd0 : 1 + t₀ ^ 2 ≠ 0 := by positivity
  have hd1 : 1 + t₁ ^ 2 ≠ 0 := by positivity
  have hd2 : 1 + t₂ ^ 2 ≠ 0 := by positivity
  have hF : t₀ ^ 2 * t₁ ^ 2 * t₂ - t₀ ^ 2 * t₁ * t₂ ^ 2 - t₀ * t₁ ^ 2 * t₂ ^ 2 -
      2 * t₀ * t₁ * t₂ - t₀ - t₁ + t₂ = 0 := by
    have h := henergy; field_simp [hd0, hd1, hd2] at h
    dsimp only [a, b] at h; linear_combination -h / 4
  have hpoly : (1 - t₀ * t₁) ^ 2 * t₂ * b * a - (1 + t₀ * t₂) ^ 2 * t₁ * b * a +
      (a - t₀ * b) ^ 2 * t₁ * t₂ + 4 * t₀ * t₁ * t₂ * b * a = 0 := by
    dsimp only [a, b]; linear_combination -(t₁ - t₂) * (t₀ * t₁ - 1) * (t₀ * t₂ + 1) * hF
  rw [ht3_eq, ← sub_eq_zero]
  have hfrac : (1 - t₀ * t₁) ^ 2 / (4 * t₀ * t₁) + -(1 + t₀ * t₂) ^ 2 / (4 * t₀ * t₂) +
      -(1 + t₀ * (-b / a)) ^ 2 / (4 * t₀ * (-b / a)) - (-1) =
      ((1 - t₀ * t₁) ^ 2 * t₂ * b * a - (1 + t₀ * t₂) ^ 2 * t₁ * b * a +
        (a - t₀ * b) ^ 2 * t₁ * t₂ + 4 * t₀ * t₁ * t₂ * b * a) /
        (4 * t₀ * t₁ * t₂ * b * a) := by
    field_simp [ht₀.ne', ht₁.ne', ht₂.ne', ha_ne, hb_ne]; ring
  rw [hfrac, hpoly, zero_div]

/-- Algebraic bridge from the $\mathrm{FPUT}\alpha$ normal-form identity and the
$\mathrm{FPUT}\beta$ quartic symbol to `fputAlphaBetaKernel`. -/
theorem fputAlphaBeta_effective_symbol_sq_eq_kernel (α β : ℝ)
    {ξ₀ ξ₁ ξ₂ ξ₃ : AddCircle (2 * Real.pi)}
    (heff : (ξ₀, ξ₁, ξ₂, ξ₃) ∈ effectiveCubicResonantSet fputDispersion) :
    let ω := fputDispersion
    let R := ω (ξ₀ + ξ₁) ^ 2 / ((ω ξ₀ + ω ξ₁) ^ 2 - ω (ξ₀ + ξ₁) ^ 2) +
      ω (ξ₀ - ξ₂) ^ 2 / ((ω ξ₀ - ω ξ₂) ^ 2 - ω (ξ₀ - ξ₂) ^ 2) +
      ω (ξ₀ - ξ₃) ^ 2 / ((ω ξ₀ - ω ξ₃) ^ 2 - ω (ξ₀ - ξ₃) ^ 2)
    ((α ^ 2 / (12 * Real.pi ^ 2)) * R + β / (8 * Real.pi ^ 2)) ^ 2 *
        (ω ξ₀ * ω ξ₁ * ω ξ₂ * ω ξ₃) =
      fputAlphaBetaKernel α β ξ₀ ξ₁ ξ₂ ξ₃ := by
  intro ω R; rw [show R = -1 from fputAlpha_normalForm_resonant_identity heff,
    fputAlphaBetaKernel_def]; dsimp only [ω]; ring

end ModelsAndFputAlpha

end Papers.arxiv_2606_01358

end
end
