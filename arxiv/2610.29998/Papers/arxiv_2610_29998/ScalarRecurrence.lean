module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parameshwar R. Pasnoori, "Generalized
   Coordinate Bethe Ansatz and Quantum Integrability of the Time-Dependent Massive Thirring
   Model", arXiv:2610.29998 (v1), https://arxiv.org/abs/2610.29998v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_29998.Defs
public import PaperLib.Analysis.QCalculus.QGamma

/-!
# Scalar Analytic Difference Equation, q-Gamma Form, and Periodic Multipliers

Formalization of Section 4.1 and Appendix A of Parameshwar R. Pasnoori, *Generalized Coordinate
Bethe Ansatz and Quantum Integrability of the Time-Dependent Massive Thirring Model*
(`arXiv:2610.29998v1`), under standard Lean axioms: the first-order scalar analytic difference
equation $\Phi_p(\theta - p) = S_\mu(\theta)\Phi_p(\theta)$, its $q$-gamma and coupling $r_g$
product formulas, the inverse recurrence for $p < 0$, normalization at $\theta = 0$, and the
periodic-multiplier ambiguity along fixed one- and $N$-particle rapidity lattices.

## Main declarations

* `Papers.arxiv_2610_29998.phiP_recurrence`, `Papers.arxiv_2610_29998.phiP_add_step`:
  backward and forward scalar analytic difference equations for $\Phi_p(\theta)$.
* `Papers.arxiv_2610_29998.qGamma_add_one_qParam`, `Papers.arxiv_2610_29998.phiP_eq_qGamma`,
  `Papers.arxiv_2610_29998.phiP_eq_rGParam`: Jackson $q$-gamma step law and explicit
  $q$-gamma and $r_g$ product formulas.
* `Papers.arxiv_2610_29998.phiP_normalized_recurrence`,
  `Papers.arxiv_2610_29998.phiP_neg_inv_recurrence`: normalized solution at $\theta = 0$ and the
  inverse-product solution for $p < 0$ in base $q^{-1} = e^p$.
* `Papers.arxiv_2610_29998.mul_periodic_solves_phiRecurrence`,
  `Papers.arxiv_2610_29998.periodic_ratio_of_recurrence`,
  `Papers.arxiv_2610_29998.periodic_eq_on_lattice`,
  `Papers.arxiv_2610_29998.periodic_multi_eq_on_lattice`: periodic multiplier ambiguity and
  constancy along fixed one- and $N$-particle rapidity lattices.

## Source correspondence

Formalizes lines 977--1047 and lines 1575--1596 of
`NewversionMT_JHEP.tex` (`arXiv:2610.29998v1`):
* `\label{eq:phirecurrence}`, `\label{eq:phigamma}`:
  `phiP_recurrence`, `phiP_add_step`, `phiP_eq_qGamma`, `phiP_normalized_recurrence`,
  `phiP_neg_inv_recurrence`.
* Lines 1020--1047: `mul_periodic_solves_phiRecurrence`, `periodic_ratio_of_recurrence`,
  `periodic_eq_on_lattice`, `periodic_multi_eq_on_lattice`.
* `\label{app:special}`, `\label{eq:gproduct}`: `qGamma_add_one_qParam`, `phiP_eq_rGParam`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_29998

/-- Scalar analytic difference equation $\Phi_p(\theta - p) = S_\mu(\theta)\,\Phi_p(\theta)$
for $0 < \mu < \pi$, $p > 0$, and $\theta \in \mathbb{R}$. -/
theorem phiP_recurrence {μ p : ℝ} (hμ₀ : 0 < μ) (hμπ : μ < Real.pi) (hp : 0 < p) (θ : ℝ) :
    phiP μ p (θ - p) = scalarSMatrix μ (θ : ℂ) * phiP μ p θ := by
  have hq : ‖(qParam p : ℂ)‖ < 1 := norm_ofReal_qParam_lt_one hp
  have hpC : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have hr : rParam μ ≠ 0 := rParam_ne_zero μ
  have hexpShift :
      Complex.exp (θ : ℂ) * (qParam p : ℂ) = Complex.exp ((θ - p : ℝ) : ℂ) := by
    rw [qParam_def, ← Complex.ofReal_exp, ← Complex.ofReal_exp, ← Complex.ofReal_mul,
      ← Real.exp_add]
    congr 2
  have hnumShift :
      TauCeti.qPochhammerInf (-(rParam μ)⁻¹ * Complex.exp (θ : ℂ)) (qParam p : ℂ) =
        (1 + (rParam μ)⁻¹ * Complex.exp (θ : ℂ)) *
          TauCeti.qPochhammerInf (-(rParam μ)⁻¹ * Complex.exp ((θ - p : ℝ) : ℂ))
            (qParam p : ℂ) := by
    simpa [neg_mul, sub_neg_eq_add, mul_assoc, hexpShift] using
      TauCeti.qPochhammerInf_eq_mul_shift hq (-(rParam μ)⁻¹ * Complex.exp (θ : ℂ))
  have hdenShift :
      TauCeti.qPochhammerInf (-(rParam μ) * Complex.exp (θ : ℂ)) (qParam p : ℂ) =
        (1 + rParam μ * Complex.exp (θ : ℂ)) *
          TauCeti.qPochhammerInf (-(rParam μ) * Complex.exp ((θ - p : ℝ) : ℂ))
            (qParam p : ℂ) := by
    simpa [neg_mul, sub_neg_eq_add, mul_assoc, hexpShift] using
      TauCeti.qPochhammerInf_eq_mul_shift hq (-(rParam μ) * Complex.exp (θ : ℂ))
  have h1 : 1 + (rParam μ)⁻¹ * Complex.exp (θ : ℂ) ≠ 0 := by
    have hne := phiP_numer_ne_zero hμ₀ hμπ hp θ
    rw [hnumShift] at hne
    exact left_ne_zero_of_mul hne
  have hden1 :
      TauCeti.qPochhammerInf (-(rParam μ) * Complex.exp (θ : ℂ)) (qParam p : ℂ) ≠ 0 :=
    phiP_denom_ne_zero hμ₀ hμπ hp θ
  have hden2 :
      TauCeti.qPochhammerInf (-(rParam μ) * Complex.exp ((θ - p : ℝ) : ℂ)) (qParam p : ℂ) ≠ 0 :=
    phiP_denom_ne_zero hμ₀ hμπ hp (θ - p)
  have hexpFac :
      Complex.exp (Complex.log (rParam μ) * ((θ - p : ℝ) : ℂ) / (p : ℂ)) =
        (rParam μ)⁻¹ * Complex.exp (Complex.log (rParam μ) * (θ : ℂ) / (p : ℂ)) := by
    have harg : Complex.log (rParam μ) * ((θ - p : ℝ) : ℂ) / (p : ℂ) =
        -Complex.log (rParam μ) + Complex.log (rParam μ) * (θ : ℂ) / (p : ℂ) := by
      push_cast; field_simp [hpC]; ring
    rw [harg, Complex.exp_add, Complex.exp_neg, Complex.exp_log hr]
  rw [phiP_def, phiP_def, scalarSMatrix_eq_rParam_real hμ₀ hμπ θ, hexpFac, hnumShift, hdenShift]
  set fD := 1 + rParam μ * Complex.exp (θ : ℂ)
  have h2 : fD ≠ 0 := left_ne_zero_of_mul (hdenShift ▸ hden1)
  have hrp : rParam μ + Complex.exp (θ : ℂ) ≠ 0 := by
    have hm : rParam μ * (1 + (rParam μ)⁻¹ * Complex.exp (θ : ℂ)) =
        rParam μ + Complex.exp (θ : ℂ) := by field_simp [hr]
    exact hm ▸ mul_ne_zero hr h1
  field_simp [h1, h2, hden2, hr, hrp]

/-- Forward-step analytic difference equation
$\Phi_p(\theta + p) = S_\mu(\theta + p)^{-1} \Phi_p(\theta)$ for $0 < \mu < \pi$, $p > 0$,
and $\theta \in \mathbb{R}$. -/
theorem phiP_add_step {μ p : ℝ} (hμ₀ : 0 < μ) (hμπ : μ < Real.pi) (hp : 0 < p) (θ : ℝ) :
    phiP μ p (θ + p) = (scalarSMatrix μ ((θ + p : ℝ) : ℂ))⁻¹ * phiP μ p θ := by
  have hrec := phiP_recurrence hμ₀ hμπ hp (θ + p)
  rw [add_sub_cancel_right] at hrec
  have hS : scalarSMatrix μ ((θ + p : ℝ) : ℂ) ≠ 0 :=
    scalarSMatrix_ne_zero_real hμ₀ hμπ (θ + p)
  have hmul := congrArg ((scalarSMatrix μ ((θ + p : ℝ) : ℂ))⁻¹ * ·) hrec
  rw [← mul_assoc, inv_mul_cancel₀ hS, one_mul] at hmul
  exact hmul.symm

/-- Appendix A functional equation $\Gamma_q(z + 1) = \frac{1 - q^z}{1 - q}\Gamma_q(z)$ at
$q = e^{-p}$ ($p > 0$, $\mathrm{Re}\, z > 0$). -/
theorem qGamma_add_one_qParam {p : ℝ} (hp : 0 < p) {z : ℂ} (hz : 0 < z.re) :
    QCalculus.qGamma (qParam p) (z + 1) =
      ((1 - (qParam p : ℂ) ^ z) / (1 - (qParam p : ℂ))) * QCalculus.qGamma (qParam p) z :=
  QCalculus.qGamma_add_one (qParam_pos p) ((qParam_lt_one_iff p).mpr hp) hz

/-- Representation of $\Phi_p(\theta)$ as a ratio of Jackson $q$-gamma functions
$\Phi_p(\theta) = e^{-\eta_q \theta} (1 - q)^{2\eta_q}
\frac{\Gamma_q(\zeta + \eta_q)}{\Gamma_q(\zeta - \eta_q)}$ for all $\theta \in \mathbb{R}$,
$0 < \mu < \pi$, and $p > 0$. -/
theorem phiP_eq_qGamma {μ p : ℝ} (hμ₀ : 0 < μ) (hμπ : μ < Real.pi) (hp : 0 < p) (θ : ℝ) :
    phiP μ p θ =
      Complex.exp (-etaQ μ p * (θ : ℂ)) * ((1 - qParam p : ℝ) : ℂ) ^ (2 * etaQ μ p) *
        (QCalculus.qGamma (qParam p) (zetaQ p (θ : ℂ) + etaQ μ p) /
          QCalculus.qGamma (qParam p) (zetaQ p (θ : ℂ) - etaQ μ p)) := by
  have hq : ‖(qParam p : ℂ)‖ < 1 := norm_ofReal_qParam_lt_one hp
  have hq_ne : (qParam p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (qParam_ne_zero p)
  have h1q_ne : ((1 - qParam p : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sub_pos.mpr ((qParam_lt_one_iff p).mpr hp)).ne'
  have hpC : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have hqz1 :
      (qParam p : ℂ) ^ (zetaQ p (θ : ℂ) + etaQ μ p) = -(rParam μ) * Complex.exp (θ : ℂ) := by
    rw [Complex.cpow_add _ _ hq_ne, qParam_cpow_zetaQ hp.ne' (θ : ℂ), qParam_cpow_etaQ hp.ne']
    ring
  have hqz2 :
      (qParam p : ℂ) ^ (zetaQ p (θ : ℂ) - etaQ μ p) = -(rParam μ)⁻¹ * Complex.exp (θ : ℂ) := by
    rw [Complex.cpow_sub _ _ hq_ne, qParam_cpow_zetaQ hp.ne' (θ : ℂ), qParam_cpow_etaQ hp.ne']
    ring
  have hqq : TauCeti.qPochhammerInf (qParam p : ℂ) (qParam p : ℂ) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hden :
      TauCeti.qPochhammerInf (-(rParam μ) * Complex.exp (θ : ℂ)) (qParam p : ℂ) ≠ 0 :=
    phiP_denom_ne_zero hμ₀ hμπ hp θ
  have hnum :
      TauCeti.qPochhammerInf (-(rParam μ)⁻¹ * Complex.exp (θ : ℂ)) (qParam p : ℂ) ≠ 0 :=
    phiP_numer_ne_zero hμ₀ hμπ hp θ
  have hpow2 :
      ((1 - qParam p : ℝ) : ℂ) ^ (2 * etaQ μ p) *
          ((1 - qParam p : ℝ) : ℂ) ^ (1 - (zetaQ p (θ : ℂ) + etaQ μ p)) =
        ((1 - qParam p : ℝ) : ℂ) ^ (1 - (zetaQ p (θ : ℂ) - etaQ μ p)) := by
    rw [← Complex.cpow_add _ _ h1q_ne]; congr 1; ring
  have hpow_ne : ((1 - qParam p : ℝ) : ℂ) ^ (1 - (zetaQ p (θ : ℂ) - etaQ μ p)) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero h1q_ne]; exact Complex.exp_ne_zero _
  have hexp :
      Complex.exp (-etaQ μ p * (θ : ℂ)) =
        Complex.exp (Complex.log (rParam μ) * (θ : ℂ) / (p : ℂ)) := by
    congr 1; rw [etaQ_def, log_ofReal_qParam]; field_simp [hpC]
  rw [phiP_def, QCalculus.qGamma_def, QCalculus.qGamma_def, hqz1, hqz2, hexp]
  field_simp [hqq, hden, hnum, hpow_ne]
  rw [← hpow2]
  ring

/-- Appendix A coupling-parameter representation
$\Phi_p(\theta) = e^{\eta_g \theta}
\frac{(-r_g e^\theta; q)_\infty}{(-r_g^{-1} e^\theta; q)_\infty}$ in terms of
$r_g = \frac{1 + \mathrm{i} g_0 / 2}{1 - \mathrm{i} g_0 / 2}$ and
$\eta_g = \log r_g / \log q$. -/
theorem phiP_eq_rGParam (g₀ : ℝ) {p : ℝ} (hp : 0 < p) (θ : ℝ) :
    phiP (muOfG0 g₀) p θ =
      Complex.exp (etaG g₀ p * (θ : ℂ)) *
        (TauCeti.qPochhammerInf (-(rGParam g₀) * Complex.exp (θ : ℂ)) (qParam p : ℂ) /
          TauCeti.qPochhammerInf (-(rGParam g₀)⁻¹ * Complex.exp (θ : ℂ)) (qParam p : ℂ)) := by
  have hpC : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have hr : rParam (muOfG0 g₀) = (rGParam g₀)⁻¹ := rParam_muOfG0_eq_inv_rGParam g₀
  have hexp :
      etaG g₀ p * (θ : ℂ) = Complex.log (rParam (muOfG0 g₀)) * (θ : ℂ) / (p : ℂ) := by
    rw [etaG_def, log_ofReal_qParam, log_rGParam_eq_neg_log_rParam]
    field_simp [hpC]
  rw [phiP_def, hexp, hr, inv_inv]

/-- Normalized solution $\Phi_p(\theta) / \Phi_p(0)$ anchored to $1$ at $\theta = 0$ while solving
the scalar analytic difference equation. -/
theorem phiP_normalized_recurrence {μ p : ℝ} (hμ₀ : 0 < μ) (hμπ : μ < Real.pi) (hp : 0 < p) :
    phiP μ p 0 / phiP μ p 0 = 1 ∧
      ∀ θ : ℝ, phiP μ p (θ - p) / phiP μ p 0 =
        scalarSMatrix μ (θ : ℂ) * (phiP μ p θ / phiP μ p 0) := by
  refine ⟨div_self (phiP_ne_zero hμ₀ hμπ hp 0), fun θ ↦ ?_⟩
  rw [phiP_recurrence hμ₀ hμπ hp θ, mul_div_assoc]

/-- Inverse-product solution for negative step $p < 0$ in base $q^{-1} = e^p$: the reciprocal
reflected function $\Psi(\theta) = \Phi_{-p}(-\theta)^{-1}$ equals
$e^{-(\log r)\theta/p} \frac{(-r e^{-\theta}; q^{-1})_\infty}{(-r^{-1} e^{-\theta}; q^{-1})_\infty}$
and solves $\Psi(\theta - p) = S_\mu(\theta)\Psi(\theta)$. -/
theorem phiP_neg_inv_recurrence {μ p : ℝ} (hμ₀ : 0 < μ) (hμπ : μ < Real.pi) (hp : p < 0)
    (θ : ℝ) :
    let Ψ : ℝ → ℂ := fun t ↦ (phiP μ (-p) (-t))⁻¹
    Ψ θ = Complex.exp (-Complex.log (rParam μ) * (θ : ℂ) / (p : ℂ)) *
        (TauCeti.qPochhammerInf (-(rParam μ) * Complex.exp (-θ : ℂ)) ((qParam p)⁻¹ : ℂ) /
          TauCeti.qPochhammerInf (-(rParam μ)⁻¹ * Complex.exp (-θ : ℂ)) ((qParam p)⁻¹ : ℂ)) ∧
      Ψ (θ - p) = scalarSMatrix μ (θ : ℂ) * Ψ θ := by
  have hp_pos : 0 < -p := neg_pos.mpr hp
  have hpC : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne
  have hq : (qParam (-p) : ℂ) = ((qParam p)⁻¹ : ℂ) := by
    rw [qParam_def, qParam_def, neg_neg, Real.exp_neg, Complex.ofReal_inv, inv_inv]
  refine ⟨?_, ?_⟩
  · dsimp only
    rw [phiP_def, mul_inv, ← Complex.exp_neg, inv_div, hq, Complex.ofReal_neg, Complex.ofReal_neg]
    congr 1
    field_simp [hpC]
  · dsimp only
    have hrec := phiP_recurrence hμ₀ hμπ hp_pos (-θ)
    rw [show -θ - -p = -(θ - p) by ring] at hrec
    have hinv := congrArg Inv.inv hrec
    rw [mul_inv, scalarSMatrix_inv_real hμ₀ hμπ, ← Complex.ofReal_neg, neg_neg] at hinv
    exact hinv

/-- Periodic-multiplier ambiguity: if $h(\theta - p) = h(\theta)$, then $h(\theta)\Phi_p(\theta)$
solves the scalar analytic difference equation. -/
theorem mul_periodic_solves_phiRecurrence {μ p : ℝ} (hμ₀ : 0 < μ) (hμπ : μ < Real.pi)
    (hp : 0 < p) {h : ℝ → ℂ} (hh : ∀ θ : ℝ, h (θ - p) = h θ) (θ : ℝ) :
    h (θ - p) * phiP μ p (θ - p) = scalarSMatrix μ (θ : ℂ) * (h θ * phiP μ p θ) := by
  rw [hh θ, phiP_recurrence hμ₀ hμπ hp θ]
  ring

/-- Quotient uniqueness up to a $p$-periodic multiplier: the ratio $\Psi(\theta)/\Phi_p(\theta)$
of any solution $\Psi$ of Eq.~\eqref{eq:phirecurrence} to $\Phi_p$ is $p$-periodic. -/
theorem periodic_ratio_of_recurrence {μ p : ℝ} (hμ₀ : 0 < μ) (hμπ : μ < Real.pi)
    (hp : 0 < p) {Ψ : ℝ → ℂ}
    (hΨ : ∀ θ : ℝ, Ψ (θ - p) = scalarSMatrix μ (θ : ℂ) * Ψ θ) (θ : ℝ) :
    Ψ (θ - p) / phiP μ p (θ - p) = Ψ θ / phiP μ p θ := by
  have hS : scalarSMatrix μ (θ : ℂ) ≠ 0 := scalarSMatrix_ne_zero_real hμ₀ hμπ θ
  rw [hΨ θ, phiP_recurrence hμ₀ hμπ hp θ, mul_div_mul_left _ _ hS]

/-- Constancy on a fixed rapidity lattice: any $p$-periodic function satisfies
$h(\theta_0 + n p) = h(\theta_0)$ for all $n \in \mathbb{Z}$. -/
theorem periodic_eq_on_lattice {α : Type*} {p : ℝ} {h : ℝ → α}
    (hh : ∀ θ : ℝ, h (θ - p) = h θ) (θ₀ : ℝ) (n : ℤ) :
    h (θ₀ + (n : ℝ) * p) = h θ₀ := by
  have hadd : ∀ θ : ℝ, h (θ + p) = h θ := fun θ ↦ by
    have h0 := hh (θ + p)
    rw [add_sub_cancel_right] at h0
    exact h0.symm
  refine Int.induction_on n (by simp) (fun i ih ↦ ?_) (fun i ih ↦ ?_)
  · have heq : θ₀ + (((i : ℤ) + 1 : ℤ) : ℝ) * p = (θ₀ + ((i : ℤ) : ℝ) * p) + p := by
      push_cast; ring
    rw [heq, hadd, ih]
  · simp only [Int.cast_neg, Int.cast_natCast] at ih
    have heq : θ₀ + ((-(i : ℤ) - 1 : ℤ) : ℝ) * p = (θ₀ + -(i : ℝ) * p) - p := by
      push_cast; ring
    rw [heq, hh, ih]

/-- Multi-particle periodic-multiplier constancy: any $N$-variable multiplier periodic in every
rapidity shift $\beta_j \mapsto \beta_j - p$ depends only on the continuous lattice origins
$\boldsymbol{\beta}_0$, not on the discrete lattice labels $\boldsymbol{n} \in \mathbb{Z}^N$. -/
theorem periodic_multi_eq_on_lattice {N : ℕ} {α : Type*} {p : ℝ} {h : (Fin N → ℝ) → α}
    (hh : ∀ (j : Fin N) (β : Fin N → ℝ), h (Function.update β j (β j - p)) = h β)
    (β₀ : Fin N → ℝ) (n : Fin N → ℤ) :
    h (fun j ↦ β₀ j + (n j : ℝ) * p) = h β₀ := by
  have step : ∀ k : ℕ, k ≤ N →
      h (fun j ↦ if j.1 < k then β₀ j + (n j : ℝ) * p else β₀ j) = h β₀ := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hkN : k < N := hk
      let j₀ : Fin N := ⟨k, hkN⟩
      let g : ℝ → α := fun θ ↦
        h (Function.update (fun j ↦ if j.1 < k then β₀ j + (n j : ℝ) * p else β₀ j) j₀ θ)
      have hg_per : ∀ θ : ℝ, g (θ - p) = g θ := fun θ ↦ by
        dsimp only [g]
        have hupd : Function.update
            (Function.update (fun j ↦ if j.1 < k then β₀ j + (n j : ℝ) * p else β₀ j) j₀ θ)
            j₀ (Function.update
              (fun j ↦ if j.1 < k then β₀ j + (n j : ℝ) * p else β₀ j) j₀ θ j₀ - p) =
            Function.update (fun j ↦ if j.1 < k then β₀ j + (n j : ℝ) * p else β₀ j)
              j₀ (θ - p) := by
          ext i
          by_cases hi : i = j₀
          · subst hi; simp
          · simp [Function.update_of_ne hi]
        rw [← hupd]
        exact hh j₀ _
      have hlat := periodic_eq_on_lattice hg_per (β₀ j₀) (n j₀)
      have heq_s : (fun j : Fin N ↦ if j.1 < k + 1 then β₀ j + (n j : ℝ) * p else β₀ j) =
          Function.update (fun j ↦ if j.1 < k then β₀ j + (n j : ℝ) * p else β₀ j) j₀
            (β₀ j₀ + (n j₀ : ℝ) * p) := by
        ext i
        by_cases hi : i = j₀
        · subst hi; simp [j₀]
        · have hne : i.1 ≠ k := fun h ↦ hi (Fin.ext h)
          rw [Function.update_of_ne hi]
          by_cases hik : i.1 < k
          · simp [hik, Nat.lt_succ_of_lt hik]
          · have hnk : ¬ i.1 < k + 1 := by omega
            simp [hik, hnk]
      have heq_0 : Function.update (fun j ↦ if j.1 < k then β₀ j + (n j : ℝ) * p else β₀ j)
          j₀ (β₀ j₀) = fun j ↦ if j.1 < k then β₀ j + (n j : ℝ) * p else β₀ j := by
        ext i
        by_cases hi : i = j₀
        · subst hi; simp [j₀]
        · rw [Function.update_of_ne hi]
      rw [heq_s]
      change g (β₀ j₀ + (n j₀ : ℝ) * p) = _
      rw [hlat]
      dsimp only [g]
      rw [heq_0]
      exact ih (Nat.le_of_lt hkN)
  have hfinal : (fun j : Fin N ↦ β₀ j + (n j : ℝ) * p) =
      fun j : Fin N ↦ if j.1 < N then β₀ j + (n j : ℝ) * p else β₀ j := by
    ext j; simp [j.isLt]
  rw [hfinal]
  exact step N le_rfl

end Papers.arxiv_2610_29998
