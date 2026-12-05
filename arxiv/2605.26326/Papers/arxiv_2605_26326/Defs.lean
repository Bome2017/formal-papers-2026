module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jehad Alzabut, "Dynamic-memory fractional
   calculus via generator-based memory construction: operational theory, semigroup structure,
   and applications", arXiv:2605.26326v1, https://arxiv.org/abs/2605.26326v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntegralEquation.HalfLineVolterra
public import PaperLib.Analysis.LaplaceTransform.AbateWhitt.DiniFourier
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Dynamic-Memory Fractional Calculus: Definitions and Benchmark Kernels

Formalizes the foundational definitions of dynamic-memory fractional calculus in Lean with
standard axioms: dynamic memory generators ($\mathcal{DMG}$), dynamic-memory kernels
($\mathcal{DMK}$) via the unilateral real Laplace transform, admissibility conditions (A1)–(A4),
left- and right-sided dynamic-memory fractional integrals ($\mathcal{DMFI}$) and Riemann–Liouville
and Caputo dynamic-memory fractional derivatives ($\mathcal{RL\;DMFD}$, $\mathcal{C\;DMFD}$) over
real normed spaces, together with complete admissibility and consistency proofs for the classical
Riemann–Liouville power-law kernel and exponentially tempered power-law kernel.

## Main declarations

- `IsDMG`, `IsParamDMG`, `IsDMK`, `IsAdmissibleDMG`: dynamic memory generator positivity, Laplace
  kernel generation, Lerch uniqueness on $(0, \infty)$, and admissibility conditions (A1)–(A4).
- `dmfi`, `dmfiLeft`, `dmfiRight`: dynamic-memory fractional integrals on $(0, t)$, $(a, t)$, and
  $(t, b)$.
- `rlDmfd`, `rlDmfdLeft`, `rlDmfdRight`, `caputoDmfd`, `caputoDmfdLeft`, `caputoDmfdRight`:
  Riemann–Liouville and Caputo dynamic-memory fractional derivatives.
- `rlKernel`, `temperedKernel`: classical power-law and exponentially tempered kernels, their
  exact consistency with `MeasureTheory.riemannLiouvilleIntegral`, `riemannLiouvilleDeriv`, and
  `caputoDeriv`, and full proofs of `isDMK_rlKernel`, `isAdmissibleDMG_rlKernel`,
  `isDMK_temperedKernel`, and `isAdmissibleDMG_temperedKernel`.

## Source correspondence

`dynamic_memory_fractional_derivative.tex`:
- Section 2 (`\label{23}`, `\label{25}`, `\label{26}`, `\label{27}`, Examples): `IsDMG`,
  `IsParamDMG`, `IsDMK`, `dmfi`, `rlDmfd`, `caputoDmfd`, `rlKernel`, `temperedKernel`.
- Section 3.1 (Admissibility): `IsAdmissibleDMG`.
- Section 3.2 (Left/Right Operators & Consistency): `dmfiLeft`, `dmfiRight`, `rlDmfdLeft`,
  `rlDmfdRight`, `caputoDmfdLeft`, `caputoDmfdRight`, `dmfi_rlKernel_eq_riemannLiouvilleIntegral`,
  `rlDmfd_rlKernel_eq_riemannLiouvilleDeriv`, `caputoDmfd_rlKernel_eq_caputoDeriv`.
-/

@[expose] public section

open Filter MeasureTheory Set

namespace Papers.arxiv_2605_26326

noncomputable section

/-! ### Dynamic Memory Generators, Kernels, and Admissibility -/

/-- A dynamic memory generator ($\mathcal{DMG}$) is a real function $\Phi : \mathbb{R} \to
\mathbb{R}$ that is strictly positive on $(0, \infty)$. -/
def IsDMG (Φ : ℝ → ℝ) : Prop := ∀ p > 0, 0 < Φ p

/-- Characterization of `IsDMG`. -/
@[simp, grind =] theorem isDMG_iff {Φ : ℝ → ℝ} : IsDMG Φ ↔ ∀ p > 0, 0 < Φ p := Iff.rfl

/-- Parameterized dynamic memory generator $\Phi(p, \theta)$ viewed at a fixed parameter $\theta \in
\Theta$. -/
def IsParamDMG {Θ : Type*} (Φ : ℝ → Θ → ℝ) (θ : Θ) : Prop := IsDMG (Φ · θ)

/-- Characterization of `IsParamDMG`. -/
@[simp, grind =] theorem isParamDMG_iff {Θ : Type*} {Φ : ℝ → Θ → ℝ} {θ : Θ} :
    IsParamDMG Φ θ ↔ ∀ p > 0, 0 < Φ p θ := Iff.rfl

/-- A kernel family $\Psi : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ is a dynamic-memory kernel
($\mathcal{DMK}$) associated with generator $\Phi$ and abscissa $p_0 \ge 0$ if for every $\alpha >
0$ and $p > p_0$, $t \mapsto e^{-p t} \Psi_\alpha(t)$ is integrable on $(0, \infty)$ and its
unilateral real Laplace transform equals $\Phi(p)^{-\alpha}$. -/
def IsDMK (Φ : ℝ → ℝ) (Ψ : ℝ → ℝ → ℝ) (p₀ : ℝ) : Prop :=
  0 ≤ p₀ ∧ ∀ α > 0, ∀ p > p₀,
    IntegrableOn (fun t ↦ Real.exp (-p * t) * Ψ α t) (Ioi 0) ∧
      LaplaceTransform.realLaplaceTransform (Ψ α) p = (Φ p) ^ (-α)

/-- Characterization of `IsDMK`. -/
@[simp, grind =] theorem isDMK_iff {Φ : ℝ → ℝ} {Ψ : ℝ → ℝ → ℝ} {p₀ : ℝ} :
    IsDMK Φ Ψ p₀ ↔
      0 ≤ p₀ ∧ ∀ α > 0, ∀ p > p₀,
        IntegrableOn (fun t ↦ Real.exp (-p * t) * Ψ α t) (Ioi 0) ∧
          LaplaceTransform.realLaplaceTransform (Ψ α) p = (Φ p) ^ (-α) := Iff.rfl

/-- Nonnegativity of the abscissa $p_0$ in `IsDMK`. -/
theorem IsDMK.nonneg {Φ : ℝ → ℝ} {Ψ : ℝ → ℝ → ℝ} {p₀ : ℝ} (h : IsDMK Φ Ψ p₀) : 0 ≤ p₀ := h.1

/-- Laplace integrability on $(0, \infty)$ for $p > p_0$ from `IsDMK`. -/
theorem IsDMK.integrableOn {Φ : ℝ → ℝ} {Ψ : ℝ → ℝ → ℝ} {p₀ : ℝ} (h : IsDMK Φ Ψ p₀)
    {α p : ℝ} (hα : 0 < α) (hp : p₀ < p) :
    IntegrableOn (fun t ↦ Real.exp (-p * t) * Ψ α t) (Ioi 0) := (h.2 α hα p hp).1

/-- Laplace transform identity $\mathcal{L}_{\mathbb{R}}\{\Psi_\alpha\}(p) = \Phi(p)^{-\alpha}$
for $p > p_0$ from `IsDMK`. -/
theorem IsDMK.laplace_eq {Φ : ℝ → ℝ} {Ψ : ℝ → ℝ → ℝ} {p₀ : ℝ} (h : IsDMK Φ Ψ p₀)
    {α p : ℝ} (hα : 0 < α) (hp : p₀ < p) :
    LaplaceTransform.realLaplaceTransform (Ψ α) p = (Φ p) ^ (-α) := (h.2 α hα p hp).2

/-- Uniqueness of continuous dynamic-memory kernels sharing the same generator via Lerch's
theorem. -/
theorem isDMK_eq_of_continuousOn {Φ : ℝ → ℝ} {Ψ₁ Ψ₂ : ℝ → ℝ → ℝ} {p₁ p₂ α : ℝ}
    (h₁ : IsDMK Φ Ψ₁ p₁) (h₂ : IsDMK Φ Ψ₂ p₂) (hα : 0 < α)
    (hc₁ : ContinuousOn (Ψ₁ α) (Ioi 0)) (hc₂ : ContinuousOn (Ψ₂ α) (Ioi 0)) :
    EqOn (Ψ₁ α) (Ψ₂ α) (Ioi 0) := by
  let s₀ : ℝ := max p₁ p₂ + 1
  have hs₁ : p₁ < s₀ := by dsimp [s₀]; linarith [le_max_left p₁ p₂]
  have hs₂ : p₂ < s₀ := by dsimp [s₀]; linarith [le_max_right p₁ p₂]
  have hint₁ : IntegrableOn (fun t ↦ Real.exp (-(s₀ * t)) * Ψ₁ α t) (Ioi 0) := by
    simpa [neg_mul] using h₁.integrableOn hα hs₁
  have hint₂ : IntegrableOn (fun t ↦ Real.exp (-(s₀ * t)) * Ψ₂ α t) (Ioi 0) := by
    simpa [neg_mul] using h₂.integrableOn hα hs₂
  refine eq_of_laplace_eq_of_continuousOn hc₁ hc₂ hint₁ hint₂ fun s hs ↦ ?_
  have hs₁' : p₁ < s := hs₁.trans_le hs
  have hs₂' : p₂ < s := hs₂.trans_le hs
  have hL₁ := h₁.laplace_eq hα hs₁'
  have hL₂ := h₂.laplace_eq hα hs₂'
  rw [LaplaceTransform.realLaplaceTransform_def] at hL₁ hL₂
  simpa [neg_mul] using hL₁.trans hL₂.symm

/-- Admissibility of a dynamic memory generator $\Phi$ with kernel family $\Psi$ and abscissa
$p_0$:
(A1) $\Phi(p) > 0$ for all $p > 0$;
(A2) $\Psi$ is a dynamic-memory kernel for $(\Phi, p_0)$;
(A3) $\Psi_\alpha \in L^1_{\mathrm{loc}}(0, \infty)$ for all $\alpha > 0$;
(A4) $\Psi_\alpha * \Psi_\beta = \Psi_{\alpha + \beta}$ pointwise on $(0, \infty)$ for all
$\alpha, \beta > 0$. -/
def IsAdmissibleDMG (Φ : ℝ → ℝ) (Ψ : ℝ → ℝ → ℝ) (p₀ : ℝ) : Prop :=
  IsDMG Φ ∧ IsDMK Φ Ψ p₀ ∧
    (∀ α > 0, ∀ a > 0, IntegrableOn (Ψ α) (Ioo 0 a)) ∧
    (∀ α > 0, ∀ β > 0, ∀ t > 0, halfLineConv (Ψ α) (Ψ β) t = Ψ (α + β) t)

/-- Characterization of `IsAdmissibleDMG`. -/
@[simp, grind =] theorem isAdmissibleDMG_iff {Φ : ℝ → ℝ} {Ψ : ℝ → ℝ → ℝ} {p₀ : ℝ} :
    IsAdmissibleDMG Φ Ψ p₀ ↔
      IsDMG Φ ∧ IsDMK Φ Ψ p₀ ∧
        (∀ α > 0, ∀ a > 0, IntegrableOn (Ψ α) (Ioo 0 a)) ∧
        (∀ α > 0, ∀ β > 0, ∀ t > 0, halfLineConv (Ψ α) (Ψ β) t = Ψ (α + β) t) := Iff.rfl

/-- Condition (A1) from `IsAdmissibleDMG`. -/
theorem IsAdmissibleDMG.isDMG {Φ : ℝ → ℝ} {Ψ : ℝ → ℝ → ℝ} {p₀ : ℝ}
    (h : IsAdmissibleDMG Φ Ψ p₀) : IsDMG Φ := h.1

/-- Condition (A2) from `IsAdmissibleDMG`. -/
theorem IsAdmissibleDMG.isDMK {Φ : ℝ → ℝ} {Ψ : ℝ → ℝ → ℝ} {p₀ : ℝ}
    (h : IsAdmissibleDMG Φ Ψ p₀) : IsDMK Φ Ψ p₀ := h.2.1

/-- Condition (A3), local integrability on $(0, a)$ for $a > 0$, from `IsAdmissibleDMG`. -/
theorem IsAdmissibleDMG.integrableOn {Φ : ℝ → ℝ} {Ψ : ℝ → ℝ → ℝ} {p₀ : ℝ}
    (h : IsAdmissibleDMG Φ Ψ p₀) {α a : ℝ} (hα : 0 < α) (ha : 0 < a) :
    IntegrableOn (Ψ α) (Ioo 0 a) := h.2.2.1 α hα a ha

/-- Condition (A4), kernel convolution semigroup identity on $(0, \infty)$, from
`IsAdmissibleDMG`. -/
theorem IsAdmissibleDMG.semigroup {Φ : ℝ → ℝ} {Ψ : ℝ → ℝ → ℝ} {p₀ : ℝ}
    (h : IsAdmissibleDMG Φ Ψ p₀) {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β) (ht : 0 < t) :
    halfLineConv (Ψ α) (Ψ β) t = Ψ (α + β) t := h.2.2.2 α hα β hβ t ht

/-! ### Dynamic-Memory Fractional Integrals and Derivatives -/

section Operators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma deriv_const_smul_fun (c : ℝ) (f : ℝ → E) (t : ℝ) :
    deriv (fun y ↦ c • f y) t = c • deriv f t := by
  by_cases hc : c = 0
  · subst hc; simp
  · by_cases hd : DifferentiableAt ℝ f t
    · exact (hd.hasDerivAt.const_smul c).deriv
    · have hnd : ¬ DifferentiableAt ℝ (fun y ↦ c • f y) t := by
        intro hcd
        apply hd
        have heq : f = fun y ↦ c⁻¹ • (c • f y) := by ext y; simp [hc]
        rw [heq]
        exact hcd.const_smul c⁻¹
      rw [deriv_zero_of_not_differentiableAt hnd, deriv_zero_of_not_differentiableAt hd, smul_zero]

private lemma deriv_eq_zero_of_eq_zero_on_Iic {f : ℝ → E} {a t : ℝ}
    (hf : ∀ y ≤ a, f y = 0) (ht : t ≤ a) : deriv f t = 0 := by
  rcases lt_or_eq_of_le ht with hlt | rfl
  · have hev : f =ᶠ[nhds t] 0 := by
      filter_upwards [Iio_mem_nhds hlt] with y hy
      exact hf y (mem_Iio.mp hy).le
    rw [hev.deriv_eq, deriv_zero, Pi.zero_apply]
  · by_cases hd : DifferentiableAt ℝ f t
    · have h1 : HasDerivWithinAt f (deriv f t) (Iic t) t := hd.hasDerivAt.hasDerivWithinAt
      have h2 : HasDerivWithinAt f 0 (Iic t) t :=
        (hasDerivWithinAt_const t (Iic t) 0).congr (fun y hy ↦ hf y hy) (hf t le_rfl)
      simpa using congrArg (· (1 : ℝ)) ((uniqueDiffWithinAt_Iic t).eq h1 h2)
    · exact deriv_zero_of_not_differentiableAt hd

private lemma deriv_eq_zero_of_eq_zero_on_Ici {f : ℝ → E} {b t : ℝ}
    (hf : ∀ y, b ≤ y → f y = 0) (ht : b ≤ t) : deriv f t = 0 := by
  rcases lt_or_eq_of_le ht with hlt | hEq
  · have hev : f =ᶠ[nhds t] 0 := by
      filter_upwards [Ioi_mem_nhds hlt] with y hy
      exact hf y (mem_Ioi.mp hy).le
    rw [hev.deriv_eq, deriv_zero, Pi.zero_apply]
  · subst hEq
    by_cases hd : DifferentiableAt ℝ f b
    · have h1 : HasDerivWithinAt f (deriv f b) (Ici b) b := hd.hasDerivAt.hasDerivWithinAt
      have h2 : HasDerivWithinAt f 0 (Ici b) b :=
        (hasDerivWithinAt_const b (Ici b) 0).congr (fun y hy ↦ hf y hy) (hf b le_rfl)
      simpa using congrArg (· (1 : ℝ)) ((uniqueDiffWithinAt_Ici b).eq h1 h2)
    · exact deriv_zero_of_not_differentiableAt hd

private lemma eqOn_deriv_of_eqOn_Ioo {x₁ x₂ : ℝ → E} {a b : ℝ} (h : EqOn x₁ x₂ (Ioo a b)) :
    EqOn (deriv x₁) (deriv x₂) (Ioo a b) := fun _ hs ↦
  EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hs.1 hs.2) h)

/-- Dynamic-memory fractional integral ($\mathcal{DMFI}$) anchored at $0$:
$\int_{(0, t)} \Psi(t - s)\,x(s)\,\mathrm{d}s$. -/
def dmfi (Ψ : ℝ → ℝ) (x : ℝ → E) (t : ℝ) : E :=
  ∫ s in Ioo 0 t, Ψ (t - s) • x s

/-- Unfolding lemma for `dmfi`. -/
lemma dmfi_def (Ψ : ℝ → ℝ) (x : ℝ → E) (t : ℝ) :
    dmfi Ψ x t = ∫ s in Ioo 0 t, Ψ (t - s) • x s := rfl

/-- For $t \le 0$, `dmfi Ψ x t = 0`. -/
@[grind =] theorem dmfi_of_le (Ψ : ℝ → ℝ) (x : ℝ → E) {t : ℝ} (h : t ≤ 0) :
    dmfi Ψ x t = 0 := by
  rw [dmfi_def, Ioo_eq_empty_of_le h, setIntegral_empty]

/-- At the basepoint $t = 0$, `dmfi Ψ x 0 = 0`. -/
@[simp, grind =] theorem dmfi_same (Ψ : ℝ → ℝ) (x : ℝ → E) : dmfi Ψ x 0 = 0 :=
  dmfi_of_le Ψ x le_rfl

/-- `dmfi` vanishes on the zero function. -/
@[simp, grind =] theorem dmfi_zero (Ψ : ℝ → ℝ) (t : ℝ) :
    dmfi Ψ (0 : ℝ → E) t = 0 := by simp [dmfi_def]

/-- `dmfi` commutes with negation. -/
@[simp, grind =] theorem dmfi_neg (Ψ : ℝ → ℝ) (x : ℝ → E) (t : ℝ) :
    dmfi Ψ (-x) t = -dmfi Ψ x t := by
  simp [dmfi_def, integral_neg]

/-- `dmfi` commutes with real scalar multiplication. -/
@[simp, grind =] theorem dmfi_const_smul (Ψ : ℝ → ℝ) (c : ℝ) (x : ℝ → E) (t : ℝ) :
    dmfi Ψ (c • x) t = c • dmfi Ψ x t := by
  rw [dmfi_def, dmfi_def, ← integral_smul]
  exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ smul_comm _ c (x s)

/-- `dmfi Ψ x t` depends only on the values of `x` on `(0, t)`. -/
theorem dmfi_congr (Ψ : ℝ → ℝ) {x₁ x₂ : ℝ → E} {t : ℝ} (h : EqOn x₁ x₂ (Ioo 0 t)) :
    dmfi Ψ x₁ t = dmfi Ψ x₂ t :=
  setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by rw [h hs]

/-- Left-sided dynamic-memory fractional integral anchored at $a$:
$\int_{(a, t)} \Psi(t - s)\,x(s)\,\mathrm{d}s$. -/
def dmfiLeft (Ψ : ℝ → ℝ) (a : ℝ) (x : ℝ → E) (t : ℝ) : E :=
  ∫ s in Ioo a t, Ψ (t - s) • x s

/-- Unfolding lemma for `dmfiLeft`. -/
lemma dmfiLeft_def (Ψ : ℝ → ℝ) (a : ℝ) (x : ℝ → E) (t : ℝ) :
    dmfiLeft Ψ a x t = ∫ s in Ioo a t, Ψ (t - s) • x s := rfl

/-- For $t \le a$, `dmfiLeft Ψ a x t = 0`. -/
@[grind =] theorem dmfiLeft_of_le (Ψ : ℝ → ℝ) {a t : ℝ} (h : t ≤ a) (x : ℝ → E) :
    dmfiLeft Ψ a x t = 0 := by
  rw [dmfiLeft_def, Ioo_eq_empty_of_le h, setIntegral_empty]

/-- At the basepoint $t = a$, `dmfiLeft Ψ a x a = 0`. -/
@[simp, grind =] theorem dmfiLeft_same (Ψ : ℝ → ℝ) (a : ℝ) (x : ℝ → E) :
    dmfiLeft Ψ a x a = 0 := dmfiLeft_of_le Ψ le_rfl x

/-- `dmfiLeft` vanishes on the zero function. -/
@[simp, grind =] theorem dmfiLeft_zero (Ψ : ℝ → ℝ) (a t : ℝ) :
    dmfiLeft Ψ a (0 : ℝ → E) t = 0 := by simp [dmfiLeft_def]

/-- `dmfiLeft` commutes with negation. -/
@[simp, grind =] theorem dmfiLeft_neg (Ψ : ℝ → ℝ) (a : ℝ) (x : ℝ → E) (t : ℝ) :
    dmfiLeft Ψ a (-x) t = -dmfiLeft Ψ a x t := by
  simp [dmfiLeft_def, integral_neg]

/-- `dmfiLeft` commutes with real scalar multiplication. -/
@[simp, grind =] theorem dmfiLeft_const_smul (Ψ : ℝ → ℝ) (a c : ℝ) (x : ℝ → E) (t : ℝ) :
    dmfiLeft Ψ a (c • x) t = c • dmfiLeft Ψ a x t := by
  rw [dmfiLeft_def, dmfiLeft_def, ← integral_smul]
  exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ smul_comm _ c (x s)

/-- `dmfiLeft Ψ a x t` depends only on the values of `x` on `(a, t)`. -/
theorem dmfiLeft_congr (Ψ : ℝ → ℝ) {a t : ℝ} {x₁ x₂ : ℝ → E} (h : EqOn x₁ x₂ (Ioo a t)) :
    dmfiLeft Ψ a x₁ t = dmfiLeft Ψ a x₂ t :=
  setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by rw [h hs]

/-- `dmfi` coincides with `dmfiLeft` anchored at $0$. -/
theorem dmfi_eq_dmfiLeft_zero (Ψ : ℝ → ℝ) (x : ℝ → E) (t : ℝ) :
    dmfi Ψ x t = dmfiLeft Ψ 0 x t := rfl

/-- Right-sided dynamic-memory fractional integral anchored at $b$:
$\int_{(t, b)} \Psi(s - t)\,x(s)\,\mathrm{d}s$. -/
def dmfiRight (Ψ : ℝ → ℝ) (b : ℝ) (x : ℝ → E) (t : ℝ) : E :=
  ∫ s in Ioo t b, Ψ (s - t) • x s

/-- Unfolding lemma for `dmfiRight`. -/
lemma dmfiRight_def (Ψ : ℝ → ℝ) (b : ℝ) (x : ℝ → E) (t : ℝ) :
    dmfiRight Ψ b x t = ∫ s in Ioo t b, Ψ (s - t) • x s := rfl

/-- For $b \le t$, `dmfiRight Ψ b x t = 0`. -/
@[grind =] theorem dmfiRight_of_le (Ψ : ℝ → ℝ) {b t : ℝ} (h : b ≤ t) (x : ℝ → E) :
    dmfiRight Ψ b x t = 0 := by
  rw [dmfiRight_def, Ioo_eq_empty_of_le h, setIntegral_empty]

/-- At the endpoint $t = b$, `dmfiRight Ψ b x b = 0`. -/
@[simp, grind =] theorem dmfiRight_same (Ψ : ℝ → ℝ) (b : ℝ) (x : ℝ → E) :
    dmfiRight Ψ b x b = 0 := dmfiRight_of_le Ψ le_rfl x

/-- `dmfiRight` vanishes on the zero function. -/
@[simp, grind =] theorem dmfiRight_zero (Ψ : ℝ → ℝ) (b t : ℝ) :
    dmfiRight Ψ b (0 : ℝ → E) t = 0 := by simp [dmfiRight_def]

/-- `dmfiRight` commutes with negation. -/
@[simp, grind =] theorem dmfiRight_neg (Ψ : ℝ → ℝ) (b : ℝ) (x : ℝ → E) (t : ℝ) :
    dmfiRight Ψ b (-x) t = -dmfiRight Ψ b x t := by
  simp [dmfiRight_def, integral_neg]

/-- `dmfiRight` commutes with real scalar multiplication. -/
@[simp, grind =] theorem dmfiRight_const_smul (Ψ : ℝ → ℝ) (b c : ℝ) (x : ℝ → E) (t : ℝ) :
    dmfiRight Ψ b (c • x) t = c • dmfiRight Ψ b x t := by
  rw [dmfiRight_def, dmfiRight_def, ← integral_smul]
  exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ smul_comm _ c (x s)

/-- `dmfiRight Ψ b x t` depends only on the values of `x` on `(t, b)`. -/
theorem dmfiRight_congr (Ψ : ℝ → ℝ) {b t : ℝ} {x₁ x₂ : ℝ → E} (h : EqOn x₁ x₂ (Ioo t b)) :
    dmfiRight Ψ b x₁ t = dmfiRight Ψ b x₂ t :=
  setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by rw [h hs]

/-- Riemann–Liouville dynamic-memory fractional derivative ($\mathcal{RL\;DMFD}$) anchored at
$0$: $\frac{\mathrm{d}}{\mathrm{d}t} (\mathrm{dmfi}\;\Psi_{1-\alpha}\;x)(t)$. -/
def rlDmfd (Ψ_1mα : ℝ → ℝ) (x : ℝ → E) (t : ℝ) : E :=
  deriv (dmfi Ψ_1mα x) t

/-- Unfolding lemma for `rlDmfd`. -/
lemma rlDmfd_def (Ψ_1mα : ℝ → ℝ) (x : ℝ → E) (t : ℝ) :
    rlDmfd Ψ_1mα x t = deriv (dmfi Ψ_1mα x) t := rfl

/-- For $t \le 0$, `rlDmfd Ψ_1mα x t = 0`. -/
@[grind =] theorem rlDmfd_of_le (Ψ_1mα : ℝ → ℝ) (x : ℝ → E) {t : ℝ} (h : t ≤ 0) :
    rlDmfd Ψ_1mα x t = 0 :=
  deriv_eq_zero_of_eq_zero_on_Iic (fun _ hy ↦ dmfi_of_le Ψ_1mα x hy) h

/-- At $t = 0$, `rlDmfd Ψ_1mα x 0 = 0`. -/
@[simp, grind =] theorem rlDmfd_same (Ψ_1mα : ℝ → ℝ) (x : ℝ → E) :
    rlDmfd Ψ_1mα x 0 = 0 := rlDmfd_of_le Ψ_1mα x le_rfl

/-- `rlDmfd` vanishes on the zero function. -/
@[simp, grind =] theorem rlDmfd_zero (Ψ_1mα : ℝ → ℝ) (t : ℝ) :
    rlDmfd Ψ_1mα (0 : ℝ → E) t = 0 := by
  simp [rlDmfd_def, funext (dmfi_zero Ψ_1mα)]

/-- `rlDmfd` commutes with negation. -/
@[simp, grind =] theorem rlDmfd_neg (Ψ_1mα : ℝ → ℝ) (x : ℝ → E) (t : ℝ) :
    rlDmfd Ψ_1mα (-x) t = -rlDmfd Ψ_1mα x t := by
  rw [rlDmfd_def, rlDmfd_def, show dmfi Ψ_1mα (-x) = -dmfi Ψ_1mα x from
    funext (dmfi_neg Ψ_1mα x), deriv.neg]

/-- `rlDmfd` commutes with real scalar multiplication. -/
@[simp, grind =] theorem rlDmfd_const_smul (Ψ_1mα : ℝ → ℝ) (c : ℝ) (x : ℝ → E) (t : ℝ) :
    rlDmfd Ψ_1mα (c • x) t = c • rlDmfd Ψ_1mα x t := by
  rw [rlDmfd_def, rlDmfd_def, show dmfi Ψ_1mα (c • x) = fun y ↦ c • dmfi Ψ_1mα x y from
    funext (dmfi_const_smul Ψ_1mα c x), deriv_const_smul_fun]

/-- `rlDmfd Ψ_1mα x t` depends only on the values of `x` on `(0, b)` when `t < b`. -/
theorem rlDmfd_congr (Ψ_1mα : ℝ → ℝ) {x₁ x₂ : ℝ → E} {t b : ℝ} (htb : t < b)
    (h : EqOn x₁ x₂ (Ioo 0 b)) : rlDmfd Ψ_1mα x₁ t = rlDmfd Ψ_1mα x₂ t := by
  refine EventuallyEq.deriv_eq ?_
  filter_upwards [Iio_mem_nhds htb] with y hy
  exact dmfi_congr Ψ_1mα (h.mono (Ioo_subset_Ioo_right (mem_Iio.mp hy).le))

/-- Left-sided Riemann–Liouville dynamic-memory fractional derivative anchored at $a$. -/
def rlDmfdLeft (Ψ_1mα : ℝ → ℝ) (a : ℝ) (x : ℝ → E) (t : ℝ) : E :=
  deriv (dmfiLeft Ψ_1mα a x) t

/-- Unfolding lemma for `rlDmfdLeft`. -/
lemma rlDmfdLeft_def (Ψ_1mα : ℝ → ℝ) (a : ℝ) (x : ℝ → E) (t : ℝ) :
    rlDmfdLeft Ψ_1mα a x t = deriv (dmfiLeft Ψ_1mα a x) t := rfl

/-- For $t \le a$, `rlDmfdLeft Ψ_1mα a x t = 0`. -/
@[grind =] theorem rlDmfdLeft_of_le (Ψ_1mα : ℝ → ℝ) {a t : ℝ} (h : t ≤ a) (x : ℝ → E) :
    rlDmfdLeft Ψ_1mα a x t = 0 :=
  deriv_eq_zero_of_eq_zero_on_Iic (fun _ hy ↦ dmfiLeft_of_le Ψ_1mα hy x) h

/-- At $t = a$, `rlDmfdLeft Ψ_1mα a x a = 0`. -/
@[simp, grind =] theorem rlDmfdLeft_same (Ψ_1mα : ℝ → ℝ) (a : ℝ) (x : ℝ → E) :
    rlDmfdLeft Ψ_1mα a x a = 0 := rlDmfdLeft_of_le Ψ_1mα le_rfl x

/-- `rlDmfdLeft` vanishes on the zero function. -/
@[simp, grind =] theorem rlDmfdLeft_zero (Ψ_1mα : ℝ → ℝ) (a t : ℝ) :
    rlDmfdLeft Ψ_1mα a (0 : ℝ → E) t = 0 := by
  simp [rlDmfdLeft_def, funext (dmfiLeft_zero Ψ_1mα a)]

/-- `rlDmfdLeft` commutes with negation. -/
@[simp, grind =] theorem rlDmfdLeft_neg (Ψ_1mα : ℝ → ℝ) (a : ℝ) (x : ℝ → E) (t : ℝ) :
    rlDmfdLeft Ψ_1mα a (-x) t = -rlDmfdLeft Ψ_1mα a x t := by
  rw [rlDmfdLeft_def, rlDmfdLeft_def, show dmfiLeft Ψ_1mα a (-x) = -dmfiLeft Ψ_1mα a x from
    funext (dmfiLeft_neg Ψ_1mα a x), deriv.neg]

/-- `rlDmfdLeft` commutes with real scalar multiplication. -/
@[simp, grind =] theorem rlDmfdLeft_const_smul (Ψ_1mα : ℝ → ℝ) (a c : ℝ) (x : ℝ → E)
    (t : ℝ) : rlDmfdLeft Ψ_1mα a (c • x) t = c • rlDmfdLeft Ψ_1mα a x t := by
  rw [rlDmfdLeft_def, rlDmfdLeft_def,
    show dmfiLeft Ψ_1mα a (c • x) = fun y ↦ c • dmfiLeft Ψ_1mα a x y from
      funext (dmfiLeft_const_smul Ψ_1mα a c x), deriv_const_smul_fun]

/-- `rlDmfdLeft Ψ_1mα a x t` depends only on the values of `x` on `(a, b)` when `t < b`. -/
theorem rlDmfdLeft_congr (Ψ_1mα : ℝ → ℝ) {a t b : ℝ} {x₁ x₂ : ℝ → E} (htb : t < b)
    (h : EqOn x₁ x₂ (Ioo a b)) : rlDmfdLeft Ψ_1mα a x₁ t = rlDmfdLeft Ψ_1mα a x₂ t := by
  refine EventuallyEq.deriv_eq ?_
  filter_upwards [Iio_mem_nhds htb] with y hy
  exact dmfiLeft_congr Ψ_1mα (h.mono (Ioo_subset_Ioo_right (mem_Iio.mp hy).le))

/-- `rlDmfd` coincides with `rlDmfdLeft` anchored at $0$. -/
theorem rlDmfd_eq_rlDmfdLeft_zero (Ψ_1mα : ℝ → ℝ) (x : ℝ → E) (t : ℝ) :
    rlDmfd Ψ_1mα x t = rlDmfdLeft Ψ_1mα 0 x t := rfl

/-- Right-sided Riemann–Liouville dynamic-memory fractional derivative anchored at $b$:
$-\frac{\mathrm{d}}{\mathrm{d}t} (\mathrm{dmfiRight}\;\Psi_{1-\alpha}\;b\;x)(t)$. -/
def rlDmfdRight (Ψ_1mα : ℝ → ℝ) (b : ℝ) (x : ℝ → E) (t : ℝ) : E :=
  -deriv (dmfiRight Ψ_1mα b x) t

/-- Unfolding lemma for `rlDmfdRight`. -/
lemma rlDmfdRight_def (Ψ_1mα : ℝ → ℝ) (b : ℝ) (x : ℝ → E) (t : ℝ) :
    rlDmfdRight Ψ_1mα b x t = -deriv (dmfiRight Ψ_1mα b x) t := rfl

/-- For $b \le t$, `rlDmfdRight Ψ_1mα b x t = 0`. -/
@[grind =] theorem rlDmfdRight_of_le (Ψ_1mα : ℝ → ℝ) {b t : ℝ} (h : b ≤ t) (x : ℝ → E) :
    rlDmfdRight Ψ_1mα b x t = 0 := by
  rw [rlDmfdRight_def, deriv_eq_zero_of_eq_zero_on_Ici (fun _ hy ↦ dmfiRight_of_le Ψ_1mα hy x) h,
    neg_zero]

/-- At $t = b$, `rlDmfdRight Ψ_1mα b x b = 0`. -/
@[simp, grind =] theorem rlDmfdRight_same (Ψ_1mα : ℝ → ℝ) (b : ℝ) (x : ℝ → E) :
    rlDmfdRight Ψ_1mα b x b = 0 := rlDmfdRight_of_le Ψ_1mα le_rfl x

/-- `rlDmfdRight` vanishes on the zero function. -/
@[simp, grind =] theorem rlDmfdRight_zero (Ψ_1mα : ℝ → ℝ) (b t : ℝ) :
    rlDmfdRight Ψ_1mα b (0 : ℝ → E) t = 0 := by
  simp [rlDmfdRight_def, funext (dmfiRight_zero Ψ_1mα b)]

/-- `rlDmfdRight` commutes with negation. -/
@[simp, grind =] theorem rlDmfdRight_neg (Ψ_1mα : ℝ → ℝ) (b : ℝ) (x : ℝ → E) (t : ℝ) :
    rlDmfdRight Ψ_1mα b (-x) t = -rlDmfdRight Ψ_1mα b x t := by
  rw [rlDmfdRight_def, rlDmfdRight_def, show dmfiRight Ψ_1mα b (-x) = -dmfiRight Ψ_1mα b x from
    funext (dmfiRight_neg Ψ_1mα b x), deriv.neg]

/-- `rlDmfdRight` commutes with real scalar multiplication. -/
@[simp, grind =] theorem rlDmfdRight_const_smul (Ψ_1mα : ℝ → ℝ) (b c : ℝ) (x : ℝ → E)
    (t : ℝ) : rlDmfdRight Ψ_1mα b (c • x) t = c • rlDmfdRight Ψ_1mα b x t := by
  rw [rlDmfdRight_def, rlDmfdRight_def,
    show dmfiRight Ψ_1mα b (c • x) = fun y ↦ c • dmfiRight Ψ_1mα b x y from
      funext (dmfiRight_const_smul Ψ_1mα b c x), deriv_const_smul_fun, smul_neg]

/-- `rlDmfdRight Ψ_1mα b x t` depends only on the values of `x` on `(a, b)` when `a < t`. -/
theorem rlDmfdRight_congr (Ψ_1mα : ℝ → ℝ) {a b t : ℝ} {x₁ x₂ : ℝ → E} (hat : a < t)
    (h : EqOn x₁ x₂ (Ioo a b)) : rlDmfdRight Ψ_1mα b x₁ t = rlDmfdRight Ψ_1mα b x₂ t := by
  rw [rlDmfdRight_def, rlDmfdRight_def]
  congr 1
  refine EventuallyEq.deriv_eq ?_
  filter_upwards [Ioi_mem_nhds hat] with y hy
  exact dmfiRight_congr Ψ_1mα (h.mono (Ioo_subset_Ioo_left (mem_Ioi.mp hy).le))

/-- Caputo dynamic-memory fractional derivative ($\mathcal{C\;DMFD}$) anchored at $0$:
$(\mathrm{dmfi}\;\Psi_{1-\alpha}\;x')(t)$. -/
def caputoDmfd (Ψ_1mα : ℝ → ℝ) (x : ℝ → E) (t : ℝ) : E :=
  dmfi Ψ_1mα (deriv x) t

/-- Unfolding lemma for `caputoDmfd`. -/
lemma caputoDmfd_def (Ψ_1mα : ℝ → ℝ) (x : ℝ → E) (t : ℝ) :
    caputoDmfd Ψ_1mα x t = dmfi Ψ_1mα (deriv x) t := rfl

/-- For $t \le 0$, `caputoDmfd Ψ_1mα x t = 0`. -/
@[grind =] theorem caputoDmfd_of_le (Ψ_1mα : ℝ → ℝ) (x : ℝ → E) {t : ℝ} (h : t ≤ 0) :
    caputoDmfd Ψ_1mα x t = 0 := dmfi_of_le Ψ_1mα (deriv x) h

/-- At $t = 0$, `caputoDmfd Ψ_1mα x 0 = 0`. -/
@[simp, grind =] theorem caputoDmfd_same (Ψ_1mα : ℝ → ℝ) (x : ℝ → E) :
    caputoDmfd Ψ_1mα x 0 = 0 := dmfi_same Ψ_1mα (deriv x)

/-- `caputoDmfd` vanishes on the zero function. -/
@[simp, grind =] theorem caputoDmfd_zero (Ψ_1mα : ℝ → ℝ) (t : ℝ) :
    caputoDmfd Ψ_1mα (0 : ℝ → E) t = 0 := by
  rw [caputoDmfd_def, deriv_zero, dmfi_zero]

/-- `caputoDmfd` commutes with negation. -/
@[simp, grind =] theorem caputoDmfd_neg (Ψ_1mα : ℝ → ℝ) (x : ℝ → E) (t : ℝ) :
    caputoDmfd Ψ_1mα (-x) t = -caputoDmfd Ψ_1mα x t := by
  rw [caputoDmfd_def, caputoDmfd_def, show deriv (-x) = -deriv x from funext fun s ↦ deriv.neg,
    dmfi_neg]

/-- `caputoDmfd` commutes with real scalar multiplication. -/
@[simp, grind =] theorem caputoDmfd_const_smul (Ψ_1mα : ℝ → ℝ) (c : ℝ) (x : ℝ → E) (t : ℝ) :
    caputoDmfd Ψ_1mα (c • x) t = c • caputoDmfd Ψ_1mα x t := by
  rw [caputoDmfd_def, caputoDmfd_def, show deriv (c • x) = c • deriv x from
    funext fun s ↦ deriv_const_smul_fun c x s, dmfi_const_smul]

/-- `caputoDmfd Ψ_1mα x t` depends only on the values of `x` on `(0, t)`. -/
theorem caputoDmfd_congr (Ψ_1mα : ℝ → ℝ) {x₁ x₂ : ℝ → E} {t : ℝ} (h : EqOn x₁ x₂ (Ioo 0 t)) :
    caputoDmfd Ψ_1mα x₁ t = caputoDmfd Ψ_1mα x₂ t :=
  dmfi_congr Ψ_1mα (eqOn_deriv_of_eqOn_Ioo h)

/-- Left-sided Caputo dynamic-memory fractional derivative anchored at $a$. -/
def caputoDmfdLeft (Ψ_1mα : ℝ → ℝ) (a : ℝ) (x : ℝ → E) (t : ℝ) : E :=
  dmfiLeft Ψ_1mα a (deriv x) t

/-- Unfolding lemma for `caputoDmfdLeft`. -/
lemma caputoDmfdLeft_def (Ψ_1mα : ℝ → ℝ) (a : ℝ) (x : ℝ → E) (t : ℝ) :
    caputoDmfdLeft Ψ_1mα a x t = dmfiLeft Ψ_1mα a (deriv x) t := rfl

/-- For $t \le a$, `caputoDmfdLeft Ψ_1mα a x t = 0`. -/
@[grind =] theorem caputoDmfdLeft_of_le (Ψ_1mα : ℝ → ℝ) {a t : ℝ} (h : t ≤ a) (x : ℝ → E) :
    caputoDmfdLeft Ψ_1mα a x t = 0 := dmfiLeft_of_le Ψ_1mα h (deriv x)

/-- At $t = a$, `caputoDmfdLeft Ψ_1mα a x a = 0`. -/
@[simp, grind =] theorem caputoDmfdLeft_same (Ψ_1mα : ℝ → ℝ) (a : ℝ) (x : ℝ → E) :
    caputoDmfdLeft Ψ_1mα a x a = 0 := dmfiLeft_same Ψ_1mα a (deriv x)

/-- `caputoDmfdLeft` vanishes on the zero function. -/
@[simp, grind =] theorem caputoDmfdLeft_zero (Ψ_1mα : ℝ → ℝ) (a t : ℝ) :
    caputoDmfdLeft Ψ_1mα a (0 : ℝ → E) t = 0 := by
  rw [caputoDmfdLeft_def, deriv_zero, dmfiLeft_zero]

/-- `caputoDmfdLeft` commutes with negation. -/
@[simp, grind =] theorem caputoDmfdLeft_neg (Ψ_1mα : ℝ → ℝ) (a : ℝ) (x : ℝ → E) (t : ℝ) :
    caputoDmfdLeft Ψ_1mα a (-x) t = -caputoDmfdLeft Ψ_1mα a x t := by
  rw [caputoDmfdLeft_def, caputoDmfdLeft_def,
    show deriv (-x) = -deriv x from funext fun s ↦ deriv.neg, dmfiLeft_neg]

/-- `caputoDmfdLeft` commutes with real scalar multiplication. -/
@[simp, grind =] theorem caputoDmfdLeft_const_smul (Ψ_1mα : ℝ → ℝ) (a c : ℝ) (x : ℝ → E)
    (t : ℝ) : caputoDmfdLeft Ψ_1mα a (c • x) t = c • caputoDmfdLeft Ψ_1mα a x t := by
  rw [caputoDmfdLeft_def, caputoDmfdLeft_def, show deriv (c • x) = c • deriv x from
    funext fun s ↦ deriv_const_smul_fun c x s, dmfiLeft_const_smul]

/-- `caputoDmfdLeft Ψ_1mα a x t` depends only on the values of `x` on `(a, t)`. -/
theorem caputoDmfdLeft_congr (Ψ_1mα : ℝ → ℝ) {a t : ℝ} {x₁ x₂ : ℝ → E}
    (h : EqOn x₁ x₂ (Ioo a t)) : caputoDmfdLeft Ψ_1mα a x₁ t = caputoDmfdLeft Ψ_1mα a x₂ t :=
  dmfiLeft_congr Ψ_1mα (eqOn_deriv_of_eqOn_Ioo h)

/-- `caputoDmfd` coincides with `caputoDmfdLeft` anchored at $0$. -/
theorem caputoDmfd_eq_caputoDmfdLeft_zero (Ψ_1mα : ℝ → ℝ) (x : ℝ → E) (t : ℝ) :
    caputoDmfd Ψ_1mα x t = caputoDmfdLeft Ψ_1mα 0 x t := rfl

/-- Right-sided Caputo dynamic-memory fractional derivative anchored at $b$:
$-(\mathrm{dmfiRight}\;\Psi_{1-\alpha}\;b\;x')(t)$. -/
def caputoDmfdRight (Ψ_1mα : ℝ → ℝ) (b : ℝ) (x : ℝ → E) (t : ℝ) : E :=
  -dmfiRight Ψ_1mα b (deriv x) t

/-- Unfolding lemma for `caputoDmfdRight`. -/
lemma caputoDmfdRight_def (Ψ_1mα : ℝ → ℝ) (b : ℝ) (x : ℝ → E) (t : ℝ) :
    caputoDmfdRight Ψ_1mα b x t = -dmfiRight Ψ_1mα b (deriv x) t := rfl

/-- For $b \le t$, `caputoDmfdRight Ψ_1mα b x t = 0`. -/
@[grind =] theorem caputoDmfdRight_of_le (Ψ_1mα : ℝ → ℝ) {b t : ℝ} (h : b ≤ t) (x : ℝ → E) :
    caputoDmfdRight Ψ_1mα b x t = 0 := by
  rw [caputoDmfdRight_def, dmfiRight_of_le Ψ_1mα h (deriv x), neg_zero]

/-- At $t = b$, `caputoDmfdRight Ψ_1mα b x b = 0`. -/
@[simp, grind =] theorem caputoDmfdRight_same (Ψ_1mα : ℝ → ℝ) (b : ℝ) (x : ℝ → E) :
    caputoDmfdRight Ψ_1mα b x b = 0 := caputoDmfdRight_of_le Ψ_1mα le_rfl x

/-- `caputoDmfdRight` vanishes on the zero function. -/
@[simp, grind =] theorem caputoDmfdRight_zero (Ψ_1mα : ℝ → ℝ) (b t : ℝ) :
    caputoDmfdRight Ψ_1mα b (0 : ℝ → E) t = 0 := by
  rw [caputoDmfdRight_def, deriv_zero, dmfiRight_zero, neg_zero]

/-- `caputoDmfdRight` commutes with negation. -/
@[simp, grind =] theorem caputoDmfdRight_neg (Ψ_1mα : ℝ → ℝ) (b : ℝ) (x : ℝ → E) (t : ℝ) :
    caputoDmfdRight Ψ_1mα b (-x) t = -caputoDmfdRight Ψ_1mα b x t := by
  rw [caputoDmfdRight_def, caputoDmfdRight_def,
    show deriv (-x) = -deriv x from funext fun s ↦ deriv.neg, dmfiRight_neg]

/-- `caputoDmfdRight` commutes with real scalar multiplication. -/
@[simp, grind =] theorem caputoDmfdRight_const_smul (Ψ_1mα : ℝ → ℝ) (b c : ℝ) (x : ℝ → E)
    (t : ℝ) : caputoDmfdRight Ψ_1mα b (c • x) t = c • caputoDmfdRight Ψ_1mα b x t := by
  rw [caputoDmfdRight_def, caputoDmfdRight_def, show deriv (c • x) = c • deriv x from
    funext fun s ↦ deriv_const_smul_fun c x s, dmfiRight_const_smul, smul_neg]

/-- `caputoDmfdRight Ψ_1mα b x t` depends only on the values of `x` on `(t, b)`. -/
theorem caputoDmfdRight_congr (Ψ_1mα : ℝ → ℝ) {b t : ℝ} {x₁ x₂ : ℝ → E}
    (h : EqOn x₁ x₂ (Ioo t b)) :
    caputoDmfdRight Ψ_1mα b x₁ t = caputoDmfdRight Ψ_1mα b x₂ t := by
  rw [caputoDmfdRight_def, caputoDmfdRight_def, dmfiRight_congr Ψ_1mα (eqOn_deriv_of_eqOn_Ioo h)]

end Operators

/-- For $a = 0$, $E = \mathbb{R}$, and $t \ge 0$, `dmfiLeft Ψ 0 x t` coincides with the half-line
convolution `halfLineConv Ψ x t`. -/
theorem dmfiLeft_eq_halfLineConv (Ψ x : ℝ → ℝ) {t : ℝ} (_ht : 0 ≤ t) :
    dmfiLeft Ψ 0 x t = halfLineConv Ψ x t := by
  rw [dmfiLeft_def, halfLineConv_comm, halfLineConv_apply,
    Measure.restrict_congr_set Ioo_ae_eq_Icc]
  exact setIntegral_congr_fun measurableSet_Icc fun s _ ↦ by rw [smul_eq_mul, mul_comm]

/-! ### Classical Power-Law and Exponentially Tempered Benchmark Kernels -/

/-- Classical Riemann–Liouville power-law memory kernel
$\Psi_\alpha(t) = t^{\alpha - 1} / \Gamma(\alpha)$. -/
def rlKernel (α t : ℝ) : ℝ := t ^ (α - 1) / Real.Gamma α

/-- Unfolding lemma for `rlKernel`. -/
lemma rlKernel_def (α t : ℝ) : rlKernel α t = t ^ (α - 1) / Real.Gamma α := rfl

/-- Exponentially tempered power-law memory kernel
$\Psi_\alpha^{(\lambda)}(t) = e^{-\lambda t} t^{\alpha - 1} / \Gamma(\alpha)$. -/
def temperedKernel (lam α t : ℝ) : ℝ := Real.exp (-lam * t) * rlKernel α t

/-- Unfolding lemma for `temperedKernel`. -/
lemma temperedKernel_def (lam α t : ℝ) :
    temperedKernel lam α t = Real.exp (-lam * t) * rlKernel α t := rfl

section Consistency

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `dmfi` with `rlKernel α` coincides with `MeasureTheory.riemannLiouvilleIntegral α 0`. -/
theorem dmfi_rlKernel_eq_riemannLiouvilleIntegral (α : ℝ) (x : ℝ → E) (t : ℝ) :
    dmfi (rlKernel α) x t = riemannLiouvilleIntegral α 0 x t := rfl

/-- `dmfiLeft` with `rlKernel α` coincides with `MeasureTheory.riemannLiouvilleIntegral`. -/
theorem dmfiLeft_rlKernel_eq_riemannLiouvilleIntegral (α a : ℝ) (x : ℝ → E) (t : ℝ) :
    dmfiLeft (rlKernel α) a x t = riemannLiouvilleIntegral α a x t := rfl

/-- `rlDmfd` with `rlKernel (1 - α)` coincides with `MeasureTheory.riemannLiouvilleDeriv α 0`. -/
theorem rlDmfd_rlKernel_eq_riemannLiouvilleDeriv (α : ℝ) (x : ℝ → E) (t : ℝ) :
    rlDmfd (rlKernel (1 - α)) x t = riemannLiouvilleDeriv α 0 x t := rfl

/-- `rlDmfdLeft` with `rlKernel (1 - α)` coincides with
`MeasureTheory.riemannLiouvilleDeriv`. -/
theorem rlDmfdLeft_rlKernel_eq_riemannLiouvilleDeriv (α a : ℝ) (x : ℝ → E) (t : ℝ) :
    rlDmfdLeft (rlKernel (1 - α)) a x t = riemannLiouvilleDeriv α a x t := rfl

/-- `caputoDmfd` with `rlKernel (1 - α)` coincides with `MeasureTheory.caputoDeriv α 0`. -/
theorem caputoDmfd_rlKernel_eq_caputoDeriv (α : ℝ) (x : ℝ → E) (t : ℝ) :
    caputoDmfd (rlKernel (1 - α)) x t = caputoDeriv α 0 x t := rfl

/-- `caputoDmfdLeft` with `rlKernel (1 - α)` coincides with `MeasureTheory.caputoDeriv`. -/
theorem caputoDmfdLeft_rlKernel_eq_caputoDeriv (α a : ℝ) (x : ℝ → E) (t : ℝ) :
    caputoDmfdLeft (rlKernel (1 - α)) a x t = caputoDeriv α a x t := rfl

end Consistency

/-- The power-law kernel `rlKernel` is a dynamic-memory kernel for $\Phi(p) = p$ with abscissa
$p_0 = 0$. -/
theorem isDMK_rlKernel : IsDMK (fun p ↦ p) rlKernel 0 := by
  refine ⟨le_rfl, fun α hα p hp ↦ ⟨?_, ?_⟩⟩
  · have h_euler := TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hα hp
    have heq : (fun t : ℝ ↦ Real.exp (-p * t) * rlKernel α t) =
        fun t : ℝ ↦ (Real.Gamma α)⁻¹ * (t ^ (α - 1) * Real.exp (-(p * t))) := by
      ext t; simp only [rlKernel_def, neg_mul]; ring
    rw [heq]
    exact h_euler.const_mul _
  · rw [LaplaceTransform.realLaplaceTransform_def]
    have heq : (fun t : ℝ ↦ Real.exp (-p * t) * rlKernel α t) =
        fun t : ℝ ↦ (Real.Gamma α)⁻¹ * (t ^ (α - 1) * Real.exp (-(p * t))) := by
      ext t; simp only [rlKernel_def, neg_mul]; ring
    rw [heq, integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hα hp]
    have hG : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
    rw [one_div, Real.inv_rpow hp.le, ← Real.rpow_neg hp.le]
    field_simp [hG]

/-- The classical Riemann–Liouville generator $\Phi(p) = p$ with kernel `rlKernel` is admissible
with abscissa $p_0 = 0$. -/
theorem isAdmissibleDMG_rlKernel : IsAdmissibleDMG (fun p ↦ p) rlKernel 0 := by
  refine ⟨fun p hp ↦ hp, isDMK_rlKernel, ?_, ?_⟩
  · intro α hα a ha
    have hi : IntervalIntegrable (fun t : ℝ ↦ t ^ (α - 1)) volume 0 a :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le ha.le).mp hi).div_const _
  · intro α hα β hβ t ht
    rw [halfLineConv_comm, halfLineConv_apply, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    have hpull : (∫ s in Ioo 0 t, rlKernel β s * rlKernel α (t - s)) =
        (Real.Gamma β)⁻¹ * riemannLiouvilleIntegral α 0 (fun s ↦ (s - 0) ^ (β - 1)) t := by
      rw [riemannLiouvilleIntegral_def, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      simp only [rlKernel_def, sub_zero, smul_eq_mul]; ring
    rw [hpull, riemannLiouvilleIntegral_sub_rpow hα (by linarith : -1 < β - 1) ht,
      show β - 1 + 1 = β by ring, show α + (β - 1) + 1 = α + β by ring,
      show α + (β - 1) = α + β - 1 by ring, sub_zero, rlKernel_def]
    have hGβ : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
    field_simp [hGβ]

/-- For $\lambda > 0$, the exponentially tempered kernel `temperedKernel lam` is a dynamic-memory
kernel for $\Phi(p) = p + \lambda$ with abscissa $p_0 = 0$. -/
theorem isDMK_temperedKernel {lam : ℝ} (hlam : 0 < lam) :
    IsDMK (fun p ↦ p + lam) (temperedKernel lam) 0 := by
  refine ⟨le_rfl, fun α hα p hp ↦ ⟨?_, ?_⟩⟩
  · have heq : (fun t : ℝ ↦ Real.exp (-p * t) * temperedKernel lam α t) =
        fun t : ℝ ↦ Real.exp (-(p + lam) * t) * rlKernel α t := by
      ext t
      simp only [temperedKernel_def, ← mul_assoc, ← Real.exp_add]
      congr 2; ring
    rw [heq]
    exact isDMK_rlKernel.integrableOn hα (by linarith)
  · rw [LaplaceTransform.realLaplaceTransform_def]
    have heq : (fun t : ℝ ↦ Real.exp (-p * t) * temperedKernel lam α t) =
        fun t : ℝ ↦ Real.exp (-(p + lam) * t) * rlKernel α t := by
      ext t
      simp only [temperedKernel_def, ← mul_assoc, ← Real.exp_add]
      congr 2; ring
    rw [heq]
    have hrl := isDMK_rlKernel.laplace_eq hα (by linarith : (0 : ℝ) < p + lam)
    rw [LaplaceTransform.realLaplaceTransform_def] at hrl
    exact hrl

/-- For $\lambda > 0$, the tempered generator $\Phi(p) = p + \lambda$ with kernel
`temperedKernel lam` is admissible with abscissa $p_0 = 0$. -/
theorem isAdmissibleDMG_temperedKernel {lam : ℝ} (hlam : 0 < lam) :
    IsAdmissibleDMG (fun p ↦ p + lam) (temperedKernel lam) 0 := by
  refine ⟨fun p hp ↦ by linarith, isDMK_temperedKernel hlam, ?_, ?_⟩
  · intro α hα a ha
    have hrl : IntervalIntegrable (rlKernel α) volume 0 a :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le ha.le).mpr
        (isAdmissibleDMG_rlKernel.integrableOn hα ha)
    have hcont : ContinuousOn (fun t : ℝ ↦ Real.exp (-lam * t)) (uIcc 0 a) :=
      (Continuous.continuousOn (by fun_prop))
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le ha.le).mp
      (IntervalIntegrable.continuousOn_mul hrl hcont)
  · intro α hα β hβ t ht
    rw [halfLineConv_apply]
    have heq : (fun s : ℝ ↦ temperedKernel lam α s * temperedKernel lam β (t - s)) =
        fun s : ℝ ↦ Real.exp (-lam * t) * (rlKernel α s * rlKernel β (t - s)) := by
      ext s
      simp only [temperedKernel_def]
      calc Real.exp (-lam * s) * rlKernel α s * (Real.exp (-lam * (t - s)) * rlKernel β (t - s))
          = (Real.exp (-lam * s) * Real.exp (-lam * (t - s))) *
              (rlKernel α s * rlKernel β (t - s)) := by ring
        _ = Real.exp (-lam * t) * (rlKernel α s * rlKernel β (t - s)) := by
            rw [← Real.exp_add, show -lam * s + -lam * (t - s) = -lam * t by ring]
    rw [setIntegral_congr_fun measurableSet_Icc fun s _ ↦ congrFun heq s, integral_const_mul,
      ← halfLineConv_apply, isAdmissibleDMG_rlKernel.semigroup hα hβ ht, temperedKernel_def]

end

end Papers.arxiv_2605_26326
