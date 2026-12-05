module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Treschev \\ Steklov Mathematical
   Institute of Russian Academy of Sciences, "Combinatorics of Hamiltonian Normal Forms",
   arXiv:2605.02839 (v2), https://arxiv.org/abs/2605.02839, DOI:
   https://doi.org/10.1134/s1560354726050035. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2605_02839.ThreeOperators
public import Papers.arxiv_2605_02839.OneDegreeOfFreedom
public import Papers.arxiv_2605_02839.OneDofNormalForm
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# One-Degree-of-Freedom Periodic Time Average (Lemma 2.1)

This module formalizes **Lemma 2.1** (`\label{lem:aver0}`, equation (2.2) `\label{time_aver0}`,
`hamcomb05.tex:240-247`) of D. Treschev, *Combinatorics of Hamiltonian Normal Forms*
(`arXiv:2605.02839` v2):

- For purely imaginary $\lambda \in i\mathbb{R} \setminus \{0\}$ and any
  $G : \mathrm{FormalSeries}\ 1$ (in particular $G \in \mathcal{F}$), the one-period time average
  of $G \circ \phi^t$ over the real period $[0, 2\pi / \mathrm{Im}(\lambda)]$ equals
  $\mathcal{A} G = \langle G \rangle|_{w = xy}$ (`lem_aver0_opA`, `lem_aver0_coeff`,
  `coeff_monom1_timeAveragedSeries_1dof`, `lem_aver0_coeff_aver1dof`, `lem_aver0`).
- Case 1 discrepancy witness (`lem_aver0_literal_period_discrepancy`) for the omitted
  $\lambda \ne 0$ hypothesis and missing factor of $i$ in the literal upper limit $2\pi/\lambda$.
-/

namespace Papers.arxiv_2605_02839

open scoped BigOperators
open MvPowerSeries

public section

private theorem complex_eq_I_mul_im {lam : ℂ} (hre : lam.re = 0) :
    lam = Complex.I * (lam.im : ℂ) := by
  apply Complex.ext
  · simp [hre]
  · simp

private theorem im_ne_zero_of_re_eq_zero {lam : ℂ} (hre : lam.re = 0) (hne : lam ≠ 0) :
    lam.im ≠ 0 := by
  intro him
  apply hne
  rw [complex_eq_I_mul_im hre, him, Complex.ofReal_zero, mul_zero]

private theorem div_two_pi_I_eq_inv_period {lam : ℂ} (hre : lam.re = 0) :
    lam / (2 * (Real.pi : ℂ) * Complex.I) = ((2 * Real.pi / lam.im : ℝ) : ℂ)⁻¹ := by
  conv_lhs => rw [complex_eq_I_mul_im hre, mul_comm Complex.I]
  rw [mul_div_mul_right _ _ Complex.I_ne_zero, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_ofNat, inv_div]

private theorem hasDerivAt_cexp_freq_mul_1dof {z c : ℂ} (hz : z ≠ 0) (t : ℝ) :
    HasDerivAt (fun x : ℝ => (Complex.exp (z * (x : ℂ)) / z) * c)
      (Complex.exp (z * (t : ℂ)) * c) t := by
  have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := by
    simpa using (hasDerivAt_id t).ofReal_comp
  have h2 : HasDerivAt (fun x : ℝ => z * (x : ℂ)) z t := by
    simpa using h1.const_mul z
  have h3 : HasDerivAt (fun x : ℝ => Complex.exp (z * (x : ℂ)))
      (Complex.exp (z * (t : ℂ)) * z) t := h2.cexp
  have h4 : HasDerivAt (fun x : ℝ => Complex.exp (z * (x : ℂ)) / z)
      (Complex.exp (z * (t : ℂ))) t := by
    simpa [mul_div_cancel_right₀ _ hz] using h3.div_const z
  exact h4.mul_const c

private theorem intervalIntegral_cexp_freq_mul_1dof {z c : ℂ} (hz : z ≠ 0) (T : ℝ) :
    (∫ t in (0 : ℝ)..T, Complex.exp (z * (t : ℂ)) * c) =
      ((Complex.exp (z * (T : ℂ)) - 1) / z) * c := by
  have hcont : Continuous (fun t : ℝ => Complex.exp (z * (t : ℂ)) * c) := by
    fun_prop
  have hint : IntervalIntegrable (fun t : ℝ => Complex.exp (z * (t : ℂ)) * c)
      MeasureTheory.volume 0 T :=
    hcont.intervalIntegrable 0 T
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hasDerivAt_cexp_freq_mul_1dof hz t) hint]
  simp [sub_div, sub_mul]

/-- **Lemma 2.1** (1-DOF time average over one period, equation (2.2)
`\label{time_aver0}`, `hamcomb05.tex:240-247`):
For purely imaginary $\lambda \in i\mathbb{R} \setminus \{0\}$ and any
$G : \mathrm{FormalSeries}\ 1$ (in particular $G \in \mathcal{F}$), the time average of
$G \circ \phi^t$ over the real period $[0, 2\pi / \mathrm{Im}(\lambda)]$ equals $\mathcal{A} G$. -/
theorem lem_aver0_opA {lam : ℂ} (hre : lam.re = 0) (hne : lam ≠ 0) (G : FormalSeries 1) :
    timeAveragedSeries (lam1 lam) (2 * Real.pi / lam.im) G = opA (lam1 lam) G := by
  ext d
  rw [coeff_timeAveragedSeries, coeff_opA]
  simp only [coeff_linearFlowAction]
  set T : ℝ := 2 * Real.pi / lam.im
  have him : lam.im ≠ 0 := im_ne_zero_of_re_eq_zero hre hne
  have hT0 : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (div_ne_zero (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) Real.pi_ne_zero) him)
  set p := d (Sum.inl 0)
  set q := d (Sum.inr 0)
  have hd : d = monom1 p q := eq_monom1 d
  have hfreq : freqPairing (lam1 lam) d = ((p : ℂ) - (q : ℂ)) * lam := by
    rw [hd, freqPairing_monom1]
  by_cases hpq : p = q
  · have hz : freqPairing (lam1 lam) d = 0 := by
      rw [hfreq, hpq, sub_self, zero_mul]
    simp only [hz, ↓reduceIte, zero_mul, Complex.exp_zero, one_mul,
      intervalIntegral.integral_const, sub_zero, Complex.real_smul, inv_mul_cancel_left₀ hT0]
  · have hsub : (p : ℂ) - (q : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (Nat.cast_injective.ne hpq)
    have hz : freqPairing (lam1 lam) d ≠ 0 := by
      rw [hfreq]
      exact mul_ne_zero hsub hne
    simp only [hz, ↓reduceIte]
    rw [intervalIntegral_cexp_freq_mul_1dof hz T]
    have hexp_arg : freqPairing (lam1 lam) d * (T : ℂ) =
        (((p : ℤ) - (q : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      rw [hfreq, complex_eq_I_mul_im hre]
      dsimp [T]
      rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
        Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
      have himC : (lam.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr him
      rw [show ((p : ℂ) - (q : ℂ)) * (Complex.I * (lam.im : ℂ)) *
          (2 * (Real.pi : ℂ) / (lam.im : ℂ)) =
          ((p : ℂ) - (q : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I) *
            ((lam.im : ℂ) / (lam.im : ℂ)) by ring,
        div_self himC, mul_one]
    rw [hexp_arg, Complex.exp_int_mul_two_pi_mul_I, sub_self, zero_div, zero_mul, mul_zero]

/-- **Lemma 2.1** (coefficientwise display, equation (2.2)
`\label{time_aver0}`, `hamcomb05.tex:240-247`):
For purely imaginary $\lambda \in i\mathbb{R} \setminus \{0\}$, any $G : \mathrm{FormalSeries}\ 1$,
and any multi-index $d$,
$$\frac{\lambda}{2\pi i} \int_0^{2\pi / \mathrm{Im}(\lambda)}
  \mathrm{coeff}_d(G \circ \phi^t)\,dt = \mathrm{coeff}_d(\mathcal{A} G).$$ -/
theorem lem_aver0_coeff {lam : ℂ} (hre : lam.re = 0) (hne : lam ≠ 0) (G : FormalSeries 1)
    (d : PhaseVar 1 →₀ ℕ) :
    (lam / (2 * (Real.pi : ℂ) * Complex.I)) *
        ∫ t in (0 : ℝ)..(2 * Real.pi / lam.im),
          coeff d (linearFlowAction (lam1 lam) t G) =
      coeff d (opA (lam1 lam) G) := by
  rw [div_two_pi_I_eq_inv_period hre, ← coeff_timeAveragedSeries, lem_aver0_opA hre hne G]

/-- **Lemma 2.1** in monomial coordinates $(p, q)$: for $\lambda \in i\mathbb{R} \setminus \{0\}$,
the $(p, q)$-coefficient of the one-period time average equals $\langle G \rangle_p$ when
$p = q$ and $0$ otherwise. -/
theorem coeff_monom1_timeAveragedSeries_1dof {lam : ℂ} (hre : lam.re = 0) (hne : lam ≠ 0)
    (G : FormalSeries 1) (p q : ℕ) :
    coeff (monom1 p q) (timeAveragedSeries (lam1 lam) (2 * Real.pi / lam.im) G) =
      if p = q then PowerSeries.coeff p (aver1dof G) else 0 := by
  rw [lem_aver0_opA hre hne G, coeff_opA_monom1 hne G p q]

/-- **Lemma 2.1** (coefficientwise version expressed via $\langle G \rangle$):
for $\lambda \in i\mathbb{R} \setminus \{0\}$,
$$\frac{\lambda}{2\pi i} \int_0^{2\pi / \mathrm{Im}(\lambda)}
  \mathrm{coeff}_d(G \circ \phi^t)\,dt =
  \begin{cases} \langle G \rangle_{d(x_0)} & \text{if } d(x_0) = d(y_0), \\ 0 & \text{otherwise.}
  \end{cases}$$ -/
theorem lem_aver0_coeff_aver1dof {lam : ℂ} (hre : lam.re = 0) (hne : lam ≠ 0)
    (G : FormalSeries 1) (d : PhaseVar 1 →₀ ℕ) :
    (lam / (2 * (Real.pi : ℂ) * Complex.I)) *
        ∫ t in (0 : ℝ)..(2 * Real.pi / lam.im),
          coeff d (linearFlowAction (lam1 lam) t G) =
      if d (Sum.inl 0) = d (Sum.inr 0) then PowerSeries.coeff (d (Sum.inl 0)) (aver1dof G)
      else 0 := by
  rw [lem_aver0_coeff hre hne G d]
  conv_lhs => rw [eq_monom1 d, coeff_opA_monom1 hne G]

/-- **Lemma 2.1** (`\label{lem:aver0}`, equation (2.2) `\label{time_aver0}`,
`hamcomb05.tex:240-247`):
For purely imaginary $\lambda \in i\mathbb{R} \setminus \{0\}$ and any
$G : \mathrm{FormalSeries}\ 1$ (in particular $G \in \mathcal{F}$), the time average of
$G \circ \phi^t$ over one real period $[0, 2\pi / \mathrm{Im}(\lambda)]$ equals
$\langle G \rangle|_{w = xy} = \mathrm{liftXY}(\langle G \rangle)$. -/
theorem lem_aver0 {lam : ℂ} (hre : lam.re = 0) (hne : lam ≠ 0) (G : FormalSeries 1) :
    timeAveragedSeries (lam1 lam) (2 * Real.pi / lam.im) G = liftXY (aver1dof G) := by
  rw [lem_aver0_opA hre hne G, opA_eq_liftXY_aver1dof hne G]

/-- **Case 1 Discrepancy for Lemma 2.1 (`\label{lem:aver0}`, eq. (2.2), `hamcomb05.tex:240-247`)**:
Equation (2.2) writes $\frac{\lambda}{2\pi}\int_0^{2\pi/\lambda} G\circ\phi^t\,dt$ without the
missing factor of $i$ in the upper integration limit $2\pi i / \lambda$. At $\lambda = i$,
$G = x^3 \in \mathcal{F}$, and $d = (3, 0)$, integrating along the literal straight-line
complex segment $s \mapsto (2\pi / \lambda) s$ ($s \in [0, 1]$) yields
$\frac{e^{6\pi} - 1}{6\pi} \ne 0 = \mathrm{coeff}_d(\mathcal{A} G)$. -/
theorem lem_aver0_literal_period_discrepancy :
    let lam : ℂ := Complex.I
    let G : FormalSeries 1 := varX 0 ^ 3
    let d : PhaseVar 1 →₀ ℕ := phaseMultiIndex (fun _ => 3) (fun _ => 0)
    lam.re = 0 ∧ lam ≠ 0 ∧ G ∈ HigherOrderSeries 1 ∧
    (lam / (2 * (Real.pi : ℂ))) *
        ∫ s in (0 : ℝ)..1,
          Complex.exp (freqPairing (lam1 lam) d * ((2 * (Real.pi : ℂ) / lam) * (s : ℂ))) *
            coeff d G * (2 * (Real.pi : ℂ) / lam) =
      (((Real.exp (6 * Real.pi) - 1) / (6 * Real.pi) : ℝ) : ℂ) ∧
    (lam / (2 * (Real.pi : ℂ))) *
        ∫ s in (0 : ℝ)..1,
          Complex.exp (freqPairing (lam1 lam) d * ((2 * (Real.pi : ℂ) / lam) * (s : ℂ))) *
            coeff d G * (2 * (Real.pi : ℂ) / lam) ≠
      coeff d (opA (lam1 lam) G) := by
  intro lam G d
  have hG_eq : G = MvPowerSeries.monomial (monom1 3 0) (1 : ℂ) := by
    rw [show G = varX (0 : Fin 1) ^ 3 from rfl, varX_def, MvPowerSeries.X_def,
      pow_succ, pow_succ, pow_one, MvPowerSeries.monomial_mul_monomial,
      MvPowerSeries.monomial_mul_monomial, one_mul, one_mul, single_inl_eq_monom1,
      ← monom1_add, ← monom1_add]
  have hd_eq : d = monom1 3 0 := by
    ext v
    rcases v with j | j <;> simp [d]
  have hG_mem : G ∈ HigherOrderSeries 1 := by
    rw [mem_higherOrderSeries_iff]
    intro e he
    rw [hG_eq, MvPowerSeries.coeff_monomial]
    split_ifs with h
    · subst h
      simp at he
    · rfl
  have hc : coeff d G = 1 := by
    simp [hG_eq, hd_eq]
  have hfreq : freqPairing (lam1 lam) d = 3 * Complex.I := by
    rw [hd_eq, freqPairing_monom1]
    norm_num [lam]
  have hfreq_ne : freqPairing (lam1 lam) d ≠ 0 := by
    rw [hfreq]
    exact mul_ne_zero (by norm_num) Complex.I_ne_zero
  have hopA : coeff d (opA (lam1 lam) G) = 0 := by
    simp [coeff_opA, hfreq_ne]
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h6piC : (6 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) hpiC
  have harg : ∀ s : ℝ,
      freqPairing (lam1 lam) d * ((2 * (Real.pi : ℂ) / lam) * (s : ℂ)) =
        (6 * (Real.pi : ℂ)) * (s : ℂ) := fun s => by
    rw [hfreq]
    dsimp [lam]
    rw [show (3 * Complex.I) * ((2 * (Real.pi : ℂ) / Complex.I) * (s : ℂ)) =
        (6 * (Real.pi : ℂ)) * (s : ℂ) * (Complex.I / Complex.I) by ring,
      div_self Complex.I_ne_zero, mul_one]
  have hint :
      (lam / (2 * (Real.pi : ℂ))) *
          ∫ s in (0 : ℝ)..1,
            Complex.exp (freqPairing (lam1 lam) d * ((2 * (Real.pi : ℂ) / lam) * (s : ℂ))) *
              coeff d G * (2 * (Real.pi : ℂ) / lam) =
        (((Real.exp (6 * Real.pi) - 1) / (6 * Real.pi) : ℝ) : ℂ) := by
    have hfun : (fun s : ℝ =>
        Complex.exp (freqPairing (lam1 lam) d * ((2 * (Real.pi : ℂ) / lam) * (s : ℂ))) *
          coeff d G * (2 * (Real.pi : ℂ) / lam)) =
        fun s : ℝ => Complex.exp ((6 * (Real.pi : ℂ)) * (s : ℂ)) *
          (2 * (Real.pi : ℂ) / lam) := by
      funext s
      rw [harg s, hc, mul_one]
    rw [hfun, intervalIntegral_cexp_freq_mul_1dof h6piC 1]
    simp only [Complex.ofReal_one, mul_one]
    have houter : (lam / (2 * (Real.pi : ℂ))) * (2 * (Real.pi : ℂ) / lam) = 1 := by
      dsimp [lam]
      rw [show (Complex.I / (2 * (Real.pi : ℂ))) * (2 * (Real.pi : ℂ) / Complex.I) =
          (Complex.I / Complex.I) * ((2 * (Real.pi : ℂ)) / (2 * (Real.pi : ℂ))) by ring,
        div_self Complex.I_ne_zero, div_self (mul_ne_zero (by norm_num) hpiC), one_mul]
    rw [show (lam / (2 * (Real.pi : ℂ))) *
        (((Complex.exp (6 * (Real.pi : ℂ)) - 1) / (6 * (Real.pi : ℂ))) *
          (2 * (Real.pi : ℂ) / lam)) =
        ((lam / (2 * (Real.pi : ℂ))) * (2 * (Real.pi : ℂ) / lam)) *
          ((Complex.exp (6 * (Real.pi : ℂ)) - 1) / (6 * (Real.pi : ℂ))) by ring,
      houter, one_mul]
    symm
    simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_exp]
  have hreal_pos : 0 < (Real.exp (6 * Real.pi) - 1) / (6 * Real.pi) := by
    have h6pi_pos : 0 < 6 * Real.pi := mul_pos (by norm_num) Real.pi_pos
    exact div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr h6pi_pos)) h6pi_pos
  have hne_val : (((Real.exp (6 * Real.pi) - 1) / (6 * Real.pi) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt hreal_pos)
  refine ⟨Complex.I_re, Complex.I_ne_zero, hG_mem, hint, ?_⟩
  rw [hint, hopA]
  exact hne_val

end

end Papers.arxiv_2605_02839
