module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Wu, Tomás Arias, "Vacuum Wannier
   Functions for First-Principles Scattering and Photoemission", arXiv:2603.14105 (v1),
   https://arxiv.org/abs/2603.14105v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2603_14105.Disentanglement1D
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Momentum-Space Representation and Exact Fourier Inversion in 1D

Formalizes the compactly supported momentum-space representation $\widetilde{W}(q)$ and exact
Fourier inversion for the 1D disentangled vacuum Wannier functions from Wu and Arias
(`arXiv:2603.14105v1`, End Matter):

1. **Compactly supported piecewise-smooth momentum representation $\widetilde{W}(q)$**:
   Defines $\widetilde{W}(q)$ (Eq. (15)) with flat plateau on $|q| \le Q_0 - k_0$
   ($Q_0 = N\pi / a$), sine/cosine transition shoulders on $|q \pm Q_0| < k_0$, and lattice
   translates $\widetilde{W}_\ell(q) = e^{-i q \ell \Delta}\widetilde{W}(q)$ (Eq. (16)), with
   real-space spacing $\Delta = a / N$. Proves global continuity of $\widetilde{W}$ and
   $\widetilde{W}_\ell$, interior differentiability with explicit $\partial_q \widetilde{W}(q)$,
   and compact support.
2. **Exact Fourier inversion and forward transform**: Proves
   $\frac{1}{\sqrt{2\pi}} \int_{\mathbb{R}} e^{i q x} \widetilde{W}(q)\,dq = (W(x) : \mathbb{C})$
   (Eq. (13)) for every $x \in \mathbb{R}$, matching `disentangledWannier1D` from
   `Disentanglement1D.lean` across both regular points $x \notin \{0, \pm \frac{\pi}{4k_0}\}$ and
   the three removable singularities; deduces $W \in L^1(\mathbb{R})$ and the exact forward
   Fourier transform (Eq. (14))
   $\frac{1}{\sqrt{2\pi}} \int_{\mathbb{R}} e^{-i q x} W(x)\,dx = \widetilde{W}(q)$, as well as
   the derivative Fourier inversion identity for $\partial_q \widetilde{W}_\ell$.

## Main declarations

- `reducedSpacing1D`: reduced real-space Wannier spacing $\Delta = a / N$.
- `momentumDisentangledWannier1D`: compactly supported $\widetilde{W}(q)$ (Eq. (15)).
- `momentumDisentangledWannier1DDeriv`: piecewise derivative $\partial_q \widetilde{W}(q)$.
- `translatedMomentumWannier1D`: lattice-translated momentum Wannier function
  $\widetilde{W}_\ell(q)$ (Eq. (16)).
- `momentumDisentangledWannier1D_continuous`, `momentumDisentangledWannier1D_support`, and
  `momentumDisentangledWannier1D_even`: continuity, compact support, and even parity of
  $\widetilde{W}$.
- `fourier_inv_momentumDisentangledWannier1D`: exact Fourier inversion (Eq. (13)) for all
  $x \in \mathbb{R}$.
- `disentangledWannier1D_integrable`: $L^1(\mathbb{R})$ integrability of $W$.
- `fourier_fwd_momentumDisentangledWannier1D`: exact forward Fourier transform (Eq. (14)) for
  all $q \in \mathbb{R}$.
- `translatedMomentumWannier1D_continuous` and `fourier_inv_translatedMomentumWannier1DDeriv`:
  continuity of $\widetilde{W}_\ell$ and exact Fourier inversion of
  $\partial_q \widetilde{W}_\ell$.

## Source correspondence

- `submission.tex:241-263` (Eq. (13) inverse Fourier representation, Eq. (14) forward Fourier
  transform, Eq. (15) compactly supported $\widetilde{W}(q)$, and Eq. (16) translates
  $\widetilde{W}_\ell(q)$).
- `submission.tex:302` (`Regularity note`, continuity and compact support of $\widetilde{W}$, and
  piecewise shoulder derivative $\partial_q \widetilde{W}$).
-/

public section

namespace Papers.arxiv_2603_14105

open scoped BigOperators FourierTransform
open MeasureTheory intervalIntegral

section MomentumSpaceWannier

/-- Reduced real-space Wannier lattice spacing $\Delta = a / N$ for supercell lattice constant
$a > 0$ and $N$ disentangled bands. -/
noncomputable def reducedSpacing1D (a : ℝ) (N : ℕ) : ℝ :=
  a / (N : ℝ)

/-- Definitional unfolding of `reducedSpacing1D`. -/
theorem reducedSpacing1D_def (a : ℝ) (N : ℕ) :
    reducedSpacing1D a N = a / (N : ℝ) := by
  unfold reducedSpacing1D
  rfl

/-- Compactly supported momentum-space disentangled vacuum Wannier function $\widetilde{W}(q)$
centered at the origin (Eq. (15)), assuming $a > 0$, $N \ge 1$, and $0 < k_0 \le Q_0$ with
$Q_0 = N\pi / a$. -/
noncomputable def momentumDisentangledWannier1D (a k₀ : ℝ) (N : ℕ) (q : ℝ) : ℝ :=
  let Q₀ := (N : ℝ) * Real.pi / a
  let α := Real.pi / (4 * k₀)
  let amp := Real.sqrt (a / (2 * Real.pi * (N : ℝ)))
  if |q| ≤ Q₀ - k₀ then
    amp
  else if q ∈ Set.Ioo (-Q₀ - k₀) (-Q₀ + k₀) then
    amp * Real.sin (α * (q + Q₀ + k₀))
  else if q ∈ Set.Ioo (Q₀ - k₀) (Q₀ + k₀) then
    amp * Real.cos (α * (q - Q₀ + k₀))
  else
    0

/-- Piecewise derivative $\partial_q \widetilde{W}(q)$ of the momentum-space Wannier function
(`Regularity note`), vanishing outside $(-Q_0 - k_0, -Q_0 + k_0) \cup (Q_0 - k_0, Q_0 + k_0)$. -/
noncomputable def momentumDisentangledWannier1DDeriv (a k₀ : ℝ) (N : ℕ) (q : ℝ) : ℝ :=
  let Q₀ := (N : ℝ) * Real.pi / a
  let α := Real.pi / (4 * k₀)
  let amp := Real.sqrt (a / (2 * Real.pi * (N : ℝ)))
  if q ∈ Set.Ioo (-Q₀ - k₀) (-Q₀ + k₀) then
    amp * α * Real.cos (α * (q + Q₀ + k₀))
  else if q ∈ Set.Ioo (Q₀ - k₀) (Q₀ + k₀) then
    -(amp * α * Real.sin (α * (q - Q₀ + k₀)))
  else
    0

/-- Momentum-space Wannier function translated by $\ell \Delta$ in real space (Eq. (16)):
$\widetilde{W}_\ell(q) = e^{-i q \ell \Delta} \widetilde{W}(q)$. -/
noncomputable def translatedMomentumWannier1D (a k₀ : ℝ) (N : ℕ) (ℓ : ℤ) (q : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (q : ℂ) * (ℓ : ℂ) * (reducedSpacing1D a N : ℂ)) *
    (momentumDisentangledWannier1D a k₀ N q : ℂ)

/-- Definitional unfolding of `translatedMomentumWannier1D`. -/
theorem translatedMomentumWannier1D_def (a k₀ : ℝ) (N : ℕ) (ℓ : ℤ) (q : ℝ) :
    translatedMomentumWannier1D a k₀ N ℓ q =
      Complex.exp (-Complex.I * (q : ℂ) * (ℓ : ℂ) * (reducedSpacing1D a N : ℂ)) *
        (momentumDisentangledWannier1D a k₀ N q : ℂ) := by
  unfold translatedMomentumWannier1D
  rfl

/-- Compact support vanishing: $\widetilde{W}(q) = 0$ outside $[-(Q_0 + k_0), Q_0 + k_0]$. -/
theorem momentumDisentangledWannier1D_support (a k₀ : ℝ) (N : ℕ) (ha : 0 < a) (hk₀ : 0 < k₀)
    {q : ℝ} (hq : (N : ℝ) * Real.pi / a + k₀ ≤ |q|) :
    momentumDisentangledWannier1D a k₀ N q = 0 := by
  let Q₀ := (N : ℝ) * Real.pi / a
  have hQ₀ : 0 ≤ Q₀ := by positivity
  have hq' : Q₀ + k₀ ≤ |q| := hq
  have h1 : ¬ |q| ≤ Q₀ - k₀ := not_le.mpr (by linarith)
  have h2 : ¬ q ∈ Set.Ioo (-Q₀ - k₀) (-Q₀ + k₀) := by
    intro hmem
    rcases le_total 0 q with hqp | hqn
    · rw [abs_of_nonneg hqp] at hq'
      linarith [hmem.2]
    · rw [abs_of_nonpos hqn] at hq'
      linarith [hmem.1]
  have h3 : ¬ q ∈ Set.Ioo (Q₀ - k₀) (Q₀ + k₀) := by
    intro hmem
    rcases le_total 0 q with hqp | hqn
    · rw [abs_of_nonneg hqp] at hq'
      linarith [hmem.2]
    · rw [abs_of_nonpos hqn] at hq'
      linarith [hmem.1]
  unfold momentumDisentangledWannier1D
  dsimp only
  rw [ite_eq_right (fun h ↦ absurd h h1), ite_eq_right (fun h ↦ absurd h h2),
    ite_eq_right (fun h ↦ absurd h h3)]

/-- Derivative compact support: $\partial_q \widetilde{W}(q) = 0$ when $|q| \ge Q_0 + k_0$. -/
theorem momentumDisentangledWannier1DDeriv_support (a k₀ : ℝ) (N : ℕ) (ha : 0 < a)
    {q : ℝ} (hq : (N : ℝ) * Real.pi / a + k₀ ≤ |q|) :
    momentumDisentangledWannier1DDeriv a k₀ N q = 0 := by
  let Q₀ := (N : ℝ) * Real.pi / a
  have hQ₀ : 0 ≤ Q₀ := by positivity
  have hq' : Q₀ + k₀ ≤ |q| := hq
  have h2 : ¬ q ∈ Set.Ioo (-Q₀ - k₀) (-Q₀ + k₀) := by
    intro hmem
    rcases le_total 0 q with hqp | hqn
    · rw [abs_of_nonneg hqp] at hq'
      linarith [hmem.2]
    · rw [abs_of_nonpos hqn] at hq'
      linarith [hmem.1]
  have h3 : ¬ q ∈ Set.Ioo (Q₀ - k₀) (Q₀ + k₀) := by
    intro hmem
    rcases le_total 0 q with hqp | hqn
    · rw [abs_of_nonneg hqp] at hq'
      linarith [hmem.2]
    · rw [abs_of_nonpos hqn] at hq'
      linarith [hmem.1]
  unfold momentumDisentangledWannier1DDeriv
  dsimp only
  rw [ite_eq_right (fun h ↦ absurd h h2), ite_eq_right (fun h ↦ absurd h h3)]

/-- Uniform bound $|\widetilde{W}(q)| \le \sqrt{a / (2\pi N)}$ for all $q \in \mathbb{R}$. -/
theorem momentumDisentangledWannier1D_abs_le (a k₀ : ℝ) (N : ℕ) (q : ℝ) :
    |momentumDisentangledWannier1D a k₀ N q| ≤ Real.sqrt (a / (2 * Real.pi * (N : ℝ))) := by
  unfold momentumDisentangledWannier1D
  dsimp only
  split_ifs
  · exact le_of_eq (abs_of_nonneg (Real.sqrt_nonneg _))
  · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one _)
  · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_cos_le_one _)
  · rw [abs_zero]
    exact Real.sqrt_nonneg _

/-- Uniform bound $|\partial_q \widetilde{W}(q)| \le \frac{\pi}{4k_0}\sqrt{a / (2\pi N)}$. -/
theorem momentumDisentangledWannier1DDeriv_abs_le {a k₀ : ℝ} (hk₀ : 0 < k₀) (N : ℕ) (q : ℝ) :
    |momentumDisentangledWannier1DDeriv a k₀ N q| ≤
      Real.sqrt (a / (2 * Real.pi * (N : ℝ))) * (Real.pi / (4 * k₀)) := by
  unfold momentumDisentangledWannier1DDeriv
  dsimp only
  split_ifs
  · rw [abs_mul, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by positivity))]
    exact mul_le_of_le_one_right (mul_nonneg (Real.sqrt_nonneg _) (by positivity))
      (Real.abs_cos_le_one _)
  · rw [abs_neg, abs_mul, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by positivity))]
    exact mul_le_of_le_one_right (mul_nonneg (Real.sqrt_nonneg _) (by positivity))
      (Real.abs_sin_le_one _)
  · rw [abs_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (by positivity)

/-- Odd parity $\partial_q \widetilde{W}(-q) = -\partial_q \widetilde{W}(q)$ on $\mathbb{R}$. -/
theorem momentumDisentangledWannier1DDeriv_odd (a k₀ : ℝ) (N : ℕ) (hk₀ : 0 < k₀)
    (hQ : k₀ ≤ (N : ℝ) * Real.pi / a) (q : ℝ) :
    momentumDisentangledWannier1DDeriv a k₀ N (-q) =
      -(momentumDisentangledWannier1DDeriv a k₀ N q) := by
  let Q₀ := (N : ℝ) * Real.pi / a
  let α := Real.pi / (4 * k₀)
  unfold momentumDisentangledWannier1DDeriv
  dsimp only
  by_cases hl : q ∈ Set.Ioo (-Q₀ - k₀) (-Q₀ + k₀)
  · have hr : -q ∈ Set.Ioo (Q₀ - k₀) (Q₀ + k₀) := ⟨by linarith [hl.2], by linarith [hl.1]⟩
    have hnl : ¬ -q ∈ Set.Ioo (-Q₀ - k₀) (-Q₀ + k₀) := fun hm ↦ by linarith [hr.1, hm.2]
    rw [ite_eq_right (fun h ↦ absurd h hnl), ite_eq_left hr, ite_eq_left hl]
    have harg : α * (-q - Q₀ + k₀) = Real.pi / 2 - α * (q + Q₀ + k₀) := by
      dsimp only [α]; field_simp [hk₀.ne']; ring
    rw [harg, Real.sin_pi_div_two_sub]
  · by_cases hr : q ∈ Set.Ioo (Q₀ - k₀) (Q₀ + k₀)
    · have hl' : -q ∈ Set.Ioo (-Q₀ - k₀) (-Q₀ + k₀) := ⟨by linarith [hr.2], by linarith [hr.1]⟩
      rw [ite_eq_left hl', ite_eq_right (fun h ↦ absurd h hl), ite_eq_left hr]
      have harg : α * (-q + Q₀ + k₀) = Real.pi / 2 - α * (q - Q₀ + k₀) := by
        dsimp only [α]; field_simp [hk₀.ne']; ring
      rw [harg, Real.cos_pi_div_two_sub]
      ring
    · have hnl' : ¬ -q ∈ Set.Ioo (-Q₀ - k₀) (-Q₀ + k₀) := fun hm ↦
        hr ⟨by linarith [hm.2], by linarith [hm.1]⟩
      have hnr' : ¬ -q ∈ Set.Ioo (Q₀ - k₀) (Q₀ + k₀) := fun hm ↦
        hl ⟨by linarith [hm.2], by linarith [hm.1]⟩
      rw [ite_eq_right (fun h ↦ absurd h hnl'), ite_eq_right (fun h ↦ absurd h hnr'),
        ite_eq_right (fun h ↦ absurd h hl), ite_eq_right (fun h ↦ absurd h hr), neg_zero]

/-- Measurability of the piecewise shoulder derivative $\partial_q \widetilde{W}$. -/
theorem momentumDisentangledWannier1DDeriv_measurable (a k₀ : ℝ) (N : ℕ) :
    Measurable (momentumDisentangledWannier1DDeriv a k₀ N) := by
  unfold momentumDisentangledWannier1DDeriv
  refine Measurable.ite measurableSet_Ioo (by fun_prop)
    (Measurable.ite measurableSet_Ioo (by fun_prop) measurable_const)

/-- Explicit evaluation of $\widetilde{W}(q)$ on the central plateau $|q| \le Q_0 - k_0$. -/
theorem momentumDisentangledWannier1D_eq_plateau {a k₀ : ℝ} {N : ℕ} {q : ℝ}
    (hq : |q| ≤ (N : ℝ) * Real.pi / a - k₀) :
    momentumDisentangledWannier1D a k₀ N q = Real.sqrt (a / (2 * Real.pi * (N : ℝ))) := by
  unfold momentumDisentangledWannier1D
  dsimp only
  exact ite_eq_left hq

/-- Vanishing of $\partial_q \widetilde{W}(q)$ outside the open shoulders. -/
theorem momentumDisentangledWannier1DDeriv_eq_zero_of_not_mem {a k₀ : ℝ} {N : ℕ} {q : ℝ}
    (hl : ¬ q ∈ Set.Ioo (-((N : ℝ) * Real.pi / a) - k₀) (-((N : ℝ) * Real.pi / a) + k₀))
    (hr : ¬ q ∈ Set.Ioo ((N : ℝ) * Real.pi / a - k₀) ((N : ℝ) * Real.pi / a + k₀)) :
    momentumDisentangledWannier1DDeriv a k₀ N q = 0 := by
  unfold momentumDisentangledWannier1DDeriv
  dsimp only
  rw [ite_eq_right (fun h ↦ absurd h hl), ite_eq_right (fun h ↦ absurd h hr)]

/-- Explicit evaluation of $\widetilde{W}(q)$ on the left shoulder $[-Q_0 - k_0, -Q_0 + k_0]$
when $a > 0$ and $0 < k_0 \le Q_0$. -/
theorem momentumDisentangledWannier1D_eq_left_shoulder {a k₀ : ℝ} {N : ℕ} (ha : 0 < a)
    (hk₀ : 0 < k₀) (hQ : k₀ ≤ (N : ℝ) * Real.pi / a) {q : ℝ}
    (hq1 : -((N : ℝ) * Real.pi / a) - k₀ ≤ q) (hq2 : q ≤ -((N : ℝ) * Real.pi / a) + k₀) :
    momentumDisentangledWannier1D a k₀ N q =
      Real.sqrt (a / (2 * Real.pi * (N : ℝ))) *
        Real.sin ((Real.pi / (4 * k₀)) * (q + (N : ℝ) * Real.pi / a + k₀)) := by
  let Q₀ := (N : ℝ) * Real.pi / a
  let α := Real.pi / (4 * k₀)
  by_cases hleft : q = -Q₀ - k₀
  · subst hleft
    have hnq : Q₀ + k₀ ≤ |-Q₀ - k₀| := by
      rw [abs_of_nonpos (by linarith)]
      linarith
    rw [momentumDisentangledWannier1D_support a k₀ N ha hk₀ hnq]
    have harg : α * (-Q₀ - k₀ + Q₀ + k₀) = 0 := by ring
    rw [harg, Real.sin_zero, mul_zero]
  · by_cases hright : q = -Q₀ + k₀
    · subst hright
      have hpl : |-Q₀ + k₀| ≤ Q₀ - k₀ := by
        rw [abs_of_nonpos (by linarith)]
        linarith
      rw [momentumDisentangledWannier1D_eq_plateau hpl]
      have harg : α * (-Q₀ + k₀ + Q₀ + k₀) = Real.pi / 2 := by
        dsimp only [α]
        field_simp [hk₀.ne']
        ring
      rw [harg, Real.sin_pi_div_two, mul_one]
    · have hmem : q ∈ Set.Ioo (-Q₀ - k₀) (-Q₀ + k₀) :=
        ⟨lt_of_le_of_ne hq1 (Ne.symm hleft), lt_of_le_of_ne hq2 hright⟩
      have hnot_pl : ¬ |q| ≤ Q₀ - k₀ := by
        intro hle
        have hq_ge : -(Q₀ - k₀) ≤ q := (abs_le.mp hle).1
        linarith [hmem.2]
      unfold momentumDisentangledWannier1D
      dsimp only
      rw [ite_eq_right (fun h ↦ absurd h hnot_pl), ite_eq_left hmem]

/-- Explicit evaluation of $\widetilde{W}(q)$ on the right shoulder $[Q_0 - k_0, Q_0 + k_0]$
when $a > 0$ and $0 < k_0 \le Q_0$. -/
theorem momentumDisentangledWannier1D_eq_right_shoulder {a k₀ : ℝ} {N : ℕ} (ha : 0 < a)
    (hk₀ : 0 < k₀) (hQ : k₀ ≤ (N : ℝ) * Real.pi / a) {q : ℝ}
    (hq1 : (N : ℝ) * Real.pi / a - k₀ ≤ q) (hq2 : q ≤ (N : ℝ) * Real.pi / a + k₀) :
    momentumDisentangledWannier1D a k₀ N q =
      Real.sqrt (a / (2 * Real.pi * (N : ℝ))) *
        Real.cos ((Real.pi / (4 * k₀)) * (q - (N : ℝ) * Real.pi / a + k₀)) := by
  let Q₀ := (N : ℝ) * Real.pi / a
  let α := Real.pi / (4 * k₀)
  by_cases hleft : q = Q₀ - k₀
  · subst hleft
    have hpl : |Q₀ - k₀| ≤ Q₀ - k₀ := by
      rw [abs_of_nonneg (by linarith)]
    rw [momentumDisentangledWannier1D_eq_plateau hpl]
    have harg : α * (Q₀ - k₀ - Q₀ + k₀) = 0 := by ring
    rw [harg, Real.cos_zero, mul_one]
  · by_cases hright : q = Q₀ + k₀
    · subst hright
      have hnq : Q₀ + k₀ ≤ |Q₀ + k₀| := by
        rw [abs_of_nonneg (by linarith)]
      rw [momentumDisentangledWannier1D_support a k₀ N ha hk₀ hnq]
      have harg : α * (Q₀ + k₀ - Q₀ + k₀) = Real.pi / 2 := by
        dsimp only [α]
        field_simp [hk₀.ne']
        ring
      rw [harg, Real.cos_pi_div_two, mul_zero]
    · have hmem : q ∈ Set.Ioo (Q₀ - k₀) (Q₀ + k₀) :=
        ⟨lt_of_le_of_ne hq1 (Ne.symm hleft), lt_of_le_of_ne hq2 hright⟩
      have hnot_pl : ¬ |q| ≤ Q₀ - k₀ := by
        intro hle
        have hq_le : q ≤ Q₀ - k₀ := (abs_le.mp hle).2
        linarith [hmem.1]
      have hnot_left : ¬ q ∈ Set.Ioo (-Q₀ - k₀) (-Q₀ + k₀) := by
        intro hml
        linarith [hmem.1, hml.2]
      unfold momentumDisentangledWannier1D
      dsimp only
      rw [ite_eq_right (fun h ↦ absurd h hnot_pl), ite_eq_right (fun h ↦ absurd h hnot_left),
        ite_eq_left hmem]

/-- Exact evaluation of $\partial_q \widetilde{W}(q)$ on the interior of the left shoulder. -/
theorem momentumDisentangledWannier1DDeriv_eq_left {a k₀ : ℝ} {N : ℕ} {q : ℝ}
    (hq : q ∈ Set.Ioo (-((N : ℝ) * Real.pi / a) - k₀) (-((N : ℝ) * Real.pi / a) + k₀)) :
    momentumDisentangledWannier1DDeriv a k₀ N q =
      Real.sqrt (a / (2 * Real.pi * (N : ℝ))) * (Real.pi / (4 * k₀)) *
        Real.cos ((Real.pi / (4 * k₀)) * (q + (N : ℝ) * Real.pi / a + k₀)) := by
  unfold momentumDisentangledWannier1DDeriv
  dsimp only
  exact ite_eq_left hq

/-- Exact evaluation of $\partial_q \widetilde{W}(q)$ on the interior of the right shoulder. -/
theorem momentumDisentangledWannier1DDeriv_eq_right {a k₀ : ℝ} {N : ℕ}
    (hQ : k₀ ≤ (N : ℝ) * Real.pi / a) {q : ℝ}
    (hq : q ∈ Set.Ioo ((N : ℝ) * Real.pi / a - k₀) ((N : ℝ) * Real.pi / a + k₀)) :
    momentumDisentangledWannier1DDeriv a k₀ N q =
      -(Real.sqrt (a / (2 * Real.pi * (N : ℝ))) * (Real.pi / (4 * k₀)) *
        Real.sin ((Real.pi / (4 * k₀)) * (q - (N : ℝ) * Real.pi / a + k₀))) := by
  let Q₀ := (N : ℝ) * Real.pi / a
  have hQ' : k₀ ≤ Q₀ := hQ
  have hnot_left : ¬ q ∈ Set.Ioo (-Q₀ - k₀) (-Q₀ + k₀) := by
    intro hml
    linarith [hq.1, hml.2]
  unfold momentumDisentangledWannier1DDeriv
  dsimp only
  rw [ite_eq_right (fun h ↦ absurd h hnot_left), ite_eq_left hq]

/-- Even parity $\widetilde{W}(-q) = \widetilde{W}(q)$ on $\mathbb{R}$. -/
theorem momentumDisentangledWannier1D_even (a k₀ : ℝ) (N : ℕ) (ha : 0 < a) (hk₀ : 0 < k₀)
    (hQ : k₀ ≤ (N : ℝ) * Real.pi / a) (q : ℝ) :
    momentumDisentangledWannier1D a k₀ N (-q) = momentumDisentangledWannier1D a k₀ N q := by
  let Q₀ := (N : ℝ) * Real.pi / a
  let α := Real.pi / (4 * k₀)
  rcases le_total |q| (Q₀ - k₀) with hpl | hnot_pl
  · have hpl_neg : |-q| ≤ Q₀ - k₀ := by simpa [abs_neg] using hpl
    rw [momentumDisentangledWannier1D_eq_plateau hpl,
      momentumDisentangledWannier1D_eq_plateau hpl_neg]
  · rcases le_total (Q₀ + k₀) |q| with hout | hin
    · have hout_neg : Q₀ + k₀ ≤ |-q| := by simpa [abs_neg] using hout
      rw [momentumDisentangledWannier1D_support a k₀ N ha hk₀ hout,
        momentumDisentangledWannier1D_support a k₀ N ha hk₀ hout_neg]
    · rcases le_total 0 q with hqp | hqn
      · rw [abs_of_nonneg hqp] at hnot_pl hin
        rw [momentumDisentangledWannier1D_eq_right_shoulder ha hk₀ hQ hnot_pl hin,
          momentumDisentangledWannier1D_eq_left_shoulder ha hk₀ hQ (by linarith) (by linarith)]
        congr 1
        have harg : α * (-q + Q₀ + k₀) = Real.pi / 2 - α * (q - Q₀ + k₀) := by
          dsimp only [α]
          field_simp [hk₀.ne']
          ring
        rw [harg, Real.sin_pi_div_two_sub]
      · rw [abs_of_nonpos hqn] at hnot_pl hin
        have hql1 : -Q₀ - k₀ ≤ q := by linarith
        have hql2 : q ≤ -Q₀ + k₀ := by linarith
        have hqr1 : Q₀ - k₀ ≤ -q := by linarith
        have hqr2 : -q ≤ Q₀ + k₀ := by linarith
        rw [momentumDisentangledWannier1D_eq_left_shoulder ha hk₀ hQ hql1 hql2,
          momentumDisentangledWannier1D_eq_right_shoulder ha hk₀ hQ hqr1 hqr2]
        congr 1
        have harg : α * (-q - Q₀ + k₀) = Real.pi / 2 - α * (q + Q₀ + k₀) := by
          dsimp only [α]
          field_simp [hk₀.ne']
          ring
        rw [harg, Real.cos_pi_div_two_sub]

/-- Global continuity of the momentum-space disentangled Wannier function $\widetilde{W}$
across the plateau and shoulder junctions (`Regularity note`). -/
theorem momentumDisentangledWannier1D_continuous {a k₀ : ℝ} {N : ℕ}
    (ha : 0 < a) (hk₀ : 0 < k₀) (hQ : k₀ ≤ (N : ℝ) * Real.pi / a) :
    Continuous (momentumDisentangledWannier1D a k₀ N) := by
  let Q₀ := (N : ℝ) * Real.pi / a
  let α := Real.pi / (4 * k₀)
  let amp := Real.sqrt (a / (2 * Real.pi * (N : ℝ)))
  let s1 : Set ℝ := Set.Iic (-Q₀ - k₀)
  let s2 : Set ℝ := Set.Icc (-Q₀ - k₀) (-Q₀ + k₀)
  let s3 : Set ℝ := Set.Icc (-Q₀ + k₀) (Q₀ - k₀)
  let s4 : Set ℝ := Set.Icc (Q₀ - k₀) (Q₀ + k₀)
  let s5 : Set ℝ := Set.Ici (Q₀ + k₀)
  have hc1 : IsClosed s1 := isClosed_Iic
  have hc2 : IsClosed s2 := isClosed_Icc
  have hc3 : IsClosed s3 := isClosed_Icc
  have hc4 : IsClosed s4 := isClosed_Icc
  have hc5 : IsClosed s5 := isClosed_Ici
  have huniv : s1 ∪ s2 ∪ s3 ∪ s4 ∪ s5 = Set.univ := by
    ext q
    simp only [s1, s2, s3, s4, s5, Set.mem_union, Set.mem_Iic, Set.mem_Icc, Set.mem_Ici,
      Set.mem_univ, iff_true]
    rcases le_or_gt q (-Q₀ - k₀) with h1 | h1
    · exact Or.inl (Or.inl (Or.inl (Or.inl h1)))
    · rcases le_or_gt q (-Q₀ + k₀) with h2 | h2
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨h1.le, h2⟩)))
      · rcases le_or_gt q (Q₀ - k₀) with h3 | h3
        · exact Or.inl (Or.inl (Or.inr ⟨h2.le, h3⟩))
        · rcases le_or_gt q (Q₀ + k₀) with h4 | h4
          · exact Or.inl (Or.inr ⟨h3.le, h4⟩)
          · exact Or.inr h4.le
  have h1 : ContinuousOn (momentumDisentangledWannier1D a k₀ N) s1 := by
    refine (continuousOn_const (c := (0 : ℝ))).congr fun q hq ↦ ?_
    have hq_le : q ≤ -Q₀ - k₀ := hq
    have hnq : Q₀ + k₀ ≤ |q| := by
      rw [abs_of_nonpos (by linarith)]
      linarith
    exact momentumDisentangledWannier1D_support a k₀ N ha hk₀ hnq
  have h2 : ContinuousOn (momentumDisentangledWannier1D a k₀ N) s2 := by
    have hcont : Continuous (fun q : ℝ ↦ amp * Real.sin (α * (q + Q₀ + k₀))) := by fun_prop
    refine hcont.continuousOn.congr fun q hq ↦ ?_
    exact momentumDisentangledWannier1D_eq_left_shoulder ha hk₀ hQ hq.1 hq.2
  have h3 : ContinuousOn (momentumDisentangledWannier1D a k₀ N) s3 := by
    refine (continuousOn_const (c := amp)).congr fun q hq ↦ ?_
    have hq_abs : |q| ≤ (N : ℝ) * Real.pi / a - k₀ := abs_le.mpr ⟨by linarith [hq.1], hq.2⟩
    exact momentumDisentangledWannier1D_eq_plateau hq_abs
  have h4 : ContinuousOn (momentumDisentangledWannier1D a k₀ N) s4 := by
    have hcont : Continuous (fun q : ℝ ↦ amp * Real.cos (α * (q - Q₀ + k₀))) := by fun_prop
    refine hcont.continuousOn.congr fun q hq ↦ ?_
    exact momentumDisentangledWannier1D_eq_right_shoulder ha hk₀ hQ hq.1 hq.2
  have h5 : ContinuousOn (momentumDisentangledWannier1D a k₀ N) s5 := by
    refine (continuousOn_const (c := (0 : ℝ))).congr fun q hq ↦ ?_
    have hq_ge : Q₀ + k₀ ≤ q := hq
    have hnq : Q₀ + k₀ ≤ |q| := by
      rw [abs_of_nonneg (by linarith)]
      exact hq_ge
    exact momentumDisentangledWannier1D_support a k₀ N ha hk₀ hnq
  rw [← continuousOn_univ, ← huniv]
  exact (((h1.union_of_isClosed h2 hc1 hc2).union_of_isClosed h3 (hc1.union hc2)
    hc3).union_of_isClosed h4 ((hc1.union hc2).union hc3) hc4).union_of_isClosed h5
    (((hc1.union hc2).union hc3).union hc4) hc5

/-- Interior left-shoulder derivative of $\widetilde{W}$. -/
theorem hasDerivAt_momentumW_left_shoulder {a k₀ : ℝ} {N : ℕ} (ha : 0 < a) (hk₀ : 0 < k₀)
    (hQ : k₀ ≤ (N : ℝ) * Real.pi / a) {q : ℝ}
    (hq : q ∈ Set.Ioo (-((N : ℝ) * Real.pi / a) - k₀) (-((N : ℝ) * Real.pi / a) + k₀)) :
    HasDerivAt (momentumDisentangledWannier1D a k₀ N)
      (momentumDisentangledWannier1DDeriv a k₀ N q) q := by
  let Q₀ := (N : ℝ) * Real.pi / a
  let α := Real.pi / (4 * k₀)
  let amp := Real.sqrt (a / (2 * Real.pi * (N : ℝ)))
  have hlin : HasDerivAt (fun t : ℝ ↦ α * (t + Q₀ + k₀)) α q := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t + Q₀ + k₀) 1 q := by
      simpa using ((hasDerivAt_id q).add_const Q₀).add_const k₀
    simpa using h1.const_mul α
  have hsin : HasDerivAt (fun t : ℝ ↦ amp * Real.sin (α * (t + Q₀ + k₀)))
      (amp * (Real.cos (α * (q + Q₀ + k₀)) * α)) q := by
    exact ((Real.hasDerivAt_sin (α * (q + Q₀ + k₀))).comp q hlin).const_mul amp
  have heq : ∀ᶠ t in nhds q, momentumDisentangledWannier1D a k₀ N t =
      amp * Real.sin (α * (t + Q₀ + k₀)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hq] with t ht
    exact momentumDisentangledWannier1D_eq_left_shoulder ha hk₀ hQ ht.1.le ht.2.le
  rw [momentumDisentangledWannier1DDeriv_eq_left hq]
  exact (hsin.congr_of_eventuallyEq heq).congr_deriv (by ring)

/-- Interior right-shoulder derivative of $\widetilde{W}$. -/
theorem hasDerivAt_momentumW_right_shoulder {a k₀ : ℝ} {N : ℕ} (ha : 0 < a) (hk₀ : 0 < k₀)
    (hQ : k₀ ≤ (N : ℝ) * Real.pi / a) {q : ℝ}
    (hq : q ∈ Set.Ioo ((N : ℝ) * Real.pi / a - k₀) ((N : ℝ) * Real.pi / a + k₀)) :
    HasDerivAt (momentumDisentangledWannier1D a k₀ N)
      (momentumDisentangledWannier1DDeriv a k₀ N q) q := by
  let Q₀ := (N : ℝ) * Real.pi / a
  let α := Real.pi / (4 * k₀)
  let amp := Real.sqrt (a / (2 * Real.pi * (N : ℝ)))
  have hlin : HasDerivAt (fun t : ℝ ↦ α * (t - Q₀ + k₀)) α q := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t - Q₀ + k₀) 1 q := by
      simpa using ((hasDerivAt_id q).sub_const Q₀).add_const k₀
    simpa using h1.const_mul α
  have hcos : HasDerivAt (fun t : ℝ ↦ amp * Real.cos (α * (t - Q₀ + k₀)))
      (amp * (-(Real.sin (α * (q - Q₀ + k₀))) * α)) q := by
    exact ((Real.hasDerivAt_cos (α * (q - Q₀ + k₀))).comp q hlin).const_mul amp
  have heq : ∀ᶠ t in nhds q, momentumDisentangledWannier1D a k₀ N t =
      amp * Real.cos (α * (t - Q₀ + k₀)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hq] with t ht
    exact momentumDisentangledWannier1D_eq_right_shoulder ha hk₀ hQ ht.1.le ht.2.le
  rw [momentumDisentangledWannier1DDeriv_eq_right hQ hq]
  exact (hcos.congr_of_eventuallyEq heq).congr_deriv (by ring)

end MomentumSpaceWannier

section FourierInversion

/-- Closed-form complex exponential integral of a real cosine over $[a_1, b_1]$. -/
private lemma integral_exp_mul_cos {x α c a₁ b₁ : ℝ} (hx_pos : x ^ 2 - α ^ 2 ≠ 0) :
    (∫ t in a₁..b₁, Complex.exp (Complex.I * (x : ℂ) * (t : ℂ)) *
        (Real.cos (α * (t - c)) : ℂ)) =
      (Complex.exp (Complex.I * (x : ℂ) * (b₁ : ℂ)) *
          ((Complex.I * (x : ℂ) * (Real.cos (α * (b₁ - c)) : ℂ) +
              (α : ℂ) * (Real.sin (α * (b₁ - c)) : ℂ))) -
        Complex.exp (Complex.I * (x : ℂ) * (a₁ : ℂ)) *
          ((Complex.I * (x : ℂ) * (Real.cos (α * (a₁ - c)) : ℂ) +
              (α : ℂ) * (Real.sin (α * (a₁ - c)) : ℂ)))) /
        (((α : ℂ) ^ 2 - (x : ℂ) ^ 2)) := by
  let D : ℝ → ℂ := fun t ↦
    Complex.exp (Complex.I * (x : ℂ) * (t : ℂ)) *
      (Complex.I * (x : ℂ) * (Real.cos (α * (t - c)) : ℂ) +
        (α : ℂ) * (Real.sin (α * (t - c)) : ℂ)) / ((α : ℂ) ^ 2 - (x : ℂ) ^ 2)
  have hden : ((α : ℂ) ^ 2 - (x : ℂ) ^ 2) ≠ 0 := by
    intro h0
    apply hx_pos
    have h0' : ((-(x ^ 2 - α ^ 2) : ℝ) : ℂ) = 0 := by push_cast; linear_combination h0
    linarith [Complex.ofReal_eq_zero.mp h0']
  have hderiv : ∀ t ∈ Set.uIcc a₁ b₁,
      HasDerivAt D (Complex.exp (Complex.I * (x : ℂ) * (t : ℂ)) *
        (Real.cos (α * (t - c)) : ℂ)) t := by
    intro t _
    have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * (s : ℂ)))
        (Complex.exp (Complex.I * (x : ℂ) * (t : ℂ)) * (Complex.I * (x : ℂ))) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * (x : ℂ) * (s : ℂ))
          (Complex.I * (x : ℂ)) t := by
        simpa using ((hasDerivAt_id (t : ℂ)).comp_ofReal).const_mul (Complex.I * (x : ℂ))
      exact (Complex.hasDerivAt_exp _).comp t hlin
    have harg : HasDerivAt (fun s : ℝ ↦ α * (s - c)) α t := by
      simpa using ((hasDerivAt_id t).sub_const c).const_mul α
    have hcos_c : HasDerivAt (fun s : ℝ ↦ (Real.cos (α * (s - c)) : ℂ))
        ((-(Real.sin (α * (t - c)) * α) : ℝ) : ℂ) t :=
      (((Real.hasDerivAt_cos _).comp t harg).congr_deriv (by ring)).ofReal_comp
    have hsin_c : HasDerivAt (fun s : ℝ ↦ (Real.sin (α * (s - c)) : ℂ))
        ((Real.cos (α * (t - c)) * α : ℝ) : ℂ) t :=
      ((Real.hasDerivAt_sin _).comp t harg).ofReal_comp
    have hcomb : HasDerivAt
        (fun s : ℝ ↦ Complex.I * (x : ℂ) * (Real.cos (α * (s - c)) : ℂ) +
          (α : ℂ) * (Real.sin (α * (s - c)) : ℂ))
        (Complex.I * (x : ℂ) * (-(Real.sin (α * (t - c)) : ℂ) * (α : ℂ)) +
          (α : ℂ) * ((Real.cos (α * (t - c)) : ℂ) * (α : ℂ))) t := by
      have h1 := hcos_c.const_mul (Complex.I * (x : ℂ))
      have h2 := hsin_c.const_mul (α : ℂ)
      convert h1.add h2 using 1
      push_cast; ring
    have hprod := (hexp.mul hcomb).div_const ((α : ℂ) ^ 2 - (x : ℂ) ^ 2)
    refine hprod.congr_deriv ?_
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    field_simp [hden]
    calc
      (Complex.I * ↑x *
            (Complex.I * ↑x * ↑(Real.cos (α * (t - c))) + ↑α * ↑(Real.sin (α * (t - c)))) +
          ↑α * (-(Complex.I * ↑x * ↑(Real.sin (α * (t - c)))) +
            ↑(Real.cos (α * (t - c))) * ↑α))
        = ↑(Real.cos (α * (t - c))) * (↑α ^ 2 + Complex.I ^ 2 * ↑x ^ 2) := by ring
      _ = ↑(Real.cos (α * (t - c))) * (↑α ^ 2 - ↑x ^ 2) := by rw [hI2]; ring
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * (t : ℂ)) * (Real.cos (α * (t - c)) : ℂ))
      volume a₁ b₁ :=
    Continuous.intervalIntegrable (by fun_prop) a₁ b₁
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [D]
  ring

/-- Closed-form complex exponential integral of a real sine over $[a_1, b_1]$. -/
private lemma integral_exp_mul_sin {x α c a₁ b₁ : ℝ} (hx_pos : x ^ 2 - α ^ 2 ≠ 0) :
    (∫ t in a₁..b₁, Complex.exp (Complex.I * (x : ℂ) * (t : ℂ)) *
        (Real.sin (α * (t - c)) : ℂ)) =
      (Complex.exp (Complex.I * (x : ℂ) * (b₁ : ℂ)) *
          ((Complex.I * (x : ℂ) * (Real.sin (α * (b₁ - c)) : ℂ) -
              (α : ℂ) * (Real.cos (α * (b₁ - c)) : ℂ))) -
        Complex.exp (Complex.I * (x : ℂ) * (a₁ : ℂ)) *
          ((Complex.I * (x : ℂ) * (Real.sin (α * (a₁ - c)) : ℂ) -
              (α : ℂ) * (Real.cos (α * (a₁ - c)) : ℂ)))) /
        (((α : ℂ) ^ 2 - (x : ℂ) ^ 2)) := by
  let D : ℝ → ℂ := fun t ↦
    Complex.exp (Complex.I * (x : ℂ) * (t : ℂ)) *
      (Complex.I * (x : ℂ) * (Real.sin (α * (t - c)) : ℂ) -
        (α : ℂ) * (Real.cos (α * (t - c)) : ℂ)) / ((α : ℂ) ^ 2 - (x : ℂ) ^ 2)
  have hden : ((α : ℂ) ^ 2 - (x : ℂ) ^ 2) ≠ 0 := by
    intro h0
    apply hx_pos
    have h0' : ((-(x ^ 2 - α ^ 2) : ℝ) : ℂ) = 0 := by push_cast; linear_combination h0
    linarith [Complex.ofReal_eq_zero.mp h0']
  have hderiv : ∀ t ∈ Set.uIcc a₁ b₁,
      HasDerivAt D (Complex.exp (Complex.I * (x : ℂ) * (t : ℂ)) *
        (Real.sin (α * (t - c)) : ℂ)) t := by
    intro t _
    have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * (s : ℂ)))
        (Complex.exp (Complex.I * (x : ℂ) * (t : ℂ)) * (Complex.I * (x : ℂ))) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * (x : ℂ) * (s : ℂ))
          (Complex.I * (x : ℂ)) t := by
        simpa using ((hasDerivAt_id (t : ℂ)).comp_ofReal).const_mul (Complex.I * (x : ℂ))
      exact (Complex.hasDerivAt_exp _).comp t hlin
    have harg : HasDerivAt (fun s : ℝ ↦ α * (s - c)) α t := by
      simpa using ((hasDerivAt_id t).sub_const c).const_mul α
    have hsin_c : HasDerivAt (fun s : ℝ ↦ (Real.sin (α * (s - c)) : ℂ))
        ((Real.cos (α * (t - c)) * α : ℝ) : ℂ) t :=
      ((Real.hasDerivAt_sin _).comp t harg).ofReal_comp
    have hcos_c : HasDerivAt (fun s : ℝ ↦ (Real.cos (α * (s - c)) : ℂ))
        ((-(Real.sin (α * (t - c)) * α) : ℝ) : ℂ) t :=
      (((Real.hasDerivAt_cos _).comp t harg).congr_deriv (by ring)).ofReal_comp
    have hcomb : HasDerivAt
        (fun s : ℝ ↦ Complex.I * (x : ℂ) * (Real.sin (α * (s - c)) : ℂ) -
          (α : ℂ) * (Real.cos (α * (s - c)) : ℂ))
        (Complex.I * (x : ℂ) * ((Real.cos (α * (t - c)) : ℂ) * (α : ℂ)) -
          (α : ℂ) * (-(Real.sin (α * (t - c)) : ℂ) * (α : ℂ))) t := by
      have h1 := hsin_c.const_mul (Complex.I * (x : ℂ))
      have h2 := hcos_c.const_mul (α : ℂ)
      convert h1.sub h2 using 1
      push_cast; ring
    have hprod := (hexp.mul hcomb).div_const ((α : ℂ) ^ 2 - (x : ℂ) ^ 2)
    refine hprod.congr_deriv ?_
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    field_simp [hden]
    calc
      (Complex.I * ↑x *
            (Complex.I * ↑x * ↑(Real.sin (α * (t - c))) - ↑α * ↑(Real.cos (α * (t - c)))) +
          ↑α * (Complex.I * ↑x * ↑(Real.cos (α * (t - c))) -
            -(↑(Real.sin (α * (t - c))) * ↑α)))
        = ↑(Real.sin (α * (t - c))) * (↑α ^ 2 + Complex.I ^ 2 * ↑x ^ 2) := by ring
      _ = ↑(Real.sin (α * (t - c))) * (↑α ^ 2 - ↑x ^ 2) := by rw [hI2]; ring
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * (t : ℂ)) * (Real.sin (α * (t - c)) : ℂ))
      volume a₁ b₁ :=
    Continuous.intervalIntegrable (by fun_prop) a₁ b₁
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [D]
  ring

/-- Helper: $e^{i u} - e^{-i u} = 2 i \sin u$ and $e^{i u} + e^{-i u} = 2 \cos u$. -/
private lemma exp_sub_neg_mul_I (u : ℝ) :
    Complex.exp ((u : ℂ) * Complex.I) - Complex.exp (((-u : ℝ) : ℂ) * Complex.I) =
      2 * Complex.I * (Real.sin u : ℂ) := by
  rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
  push_cast
  ring

private lemma exp_add_neg_mul_I (u : ℝ) :
    Complex.exp ((u : ℂ) * Complex.I) + Complex.exp (((-u : ℝ) : ℂ) * Complex.I) =
      2 * (Real.cos u : ℂ) := by
  rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
  push_cast
  ring

/-- Exact Fourier inversion (Eq. (13)) away from the removable singularities
$x = 0, \pm \frac{\pi}{4k_0}$. -/
private lemma fourier_inv_momentumW_regular {a k₀ : ℝ} {N : ℕ} (ha : 0 < a) (hk₀ : 0 < k₀)
    (hQ : k₀ ≤ (N : ℝ) * Real.pi / a) {x : ℝ} (hx0 : x ≠ 0)
    (hx_pos : x ≠ Real.pi / (4 * k₀)) (hx_neg : x ≠ -(Real.pi / (4 * k₀))) :
    (1 / Real.sqrt (2 * Real.pi) : ℂ) *
        ∫ q : ℝ, Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) *
          (momentumDisentangledWannier1D a k₀ N q : ℂ) =
      (disentangledWannier1D a k₀ N x : ℂ) := by
  let Q₀ := (N : ℝ) * Real.pi / a
  let α := Real.pi / (4 * k₀)
  let amp := Real.sqrt (a / (2 * Real.pi * (N : ℝ)))
  have hx2_ne : x ^ 2 - α ^ 2 ≠ 0 := by
    intro h0
    have hfac : (x - α) * (x + α) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact hx_pos (sub_eq_zero.mp h1)
    · exact hx_neg (eq_neg_of_add_eq_zero_left h2)
  have hcontW : Continuous (momentumDisentangledWannier1D a k₀ N) :=
    momentumDisentangledWannier1D_continuous ha hk₀ hQ
  let f : ℝ → ℂ := fun q ↦
    Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) * (momentumDisentangledWannier1D a k₀ N q : ℂ)
  have hf_cont : Continuous f := by fun_prop
  have hsupp : ∀ q : ℝ, q ∉ Set.Icc (-(Q₀ + k₀)) (Q₀ + k₀) → f q = 0 := by
    intro q hq
    have hq_abs : Q₀ + k₀ ≤ |q| := by
      by_contra hlt
      push Not at hlt
      exact hq ⟨(abs_lt.mp hlt).1.le, (abs_lt.mp hlt).2.le⟩
    simp only [f, momentumDisentangledWannier1D_support a k₀ N ha hk₀ hq_abs,
      Complex.ofReal_zero, mul_zero]
  rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -(Q₀ + k₀) ≤ Q₀ + k₀)]
  have hint_all : ∀ u v : ℝ, IntervalIntegrable f volume u v := fun u v ↦
    hf_cont.intervalIntegrable u v
  have hsplit : ∫ q in (-(Q₀ + k₀))..(Q₀ + k₀), f q =
      (∫ q in (-Q₀ - k₀)..(-Q₀ + k₀), f q) +
        (∫ q in (-Q₀ + k₀)..(Q₀ - k₀), f q) +
        (∫ q in (Q₀ - k₀)..(Q₀ + k₀), f q) := by
    have h1 := (intervalIntegral.integral_add_adjacent_intervals
      (hint_all (-Q₀ - k₀) (-Q₀ + k₀)) (hint_all (-Q₀ + k₀) (Q₀ - k₀))).symm
    have h2 := (intervalIntegral.integral_add_adjacent_intervals
      (hint_all (-Q₀ - k₀) (Q₀ - k₀)) (hint_all (Q₀ - k₀) (Q₀ + k₀))).symm
    have hlim : -(Q₀ + k₀) = -Q₀ - k₀ := by ring
    rw [hlim, h2, h1]
  rw [hsplit]
  have hplat : ∫ q in (-Q₀ + k₀)..(Q₀ - k₀), f q =
      (amp : ℂ) * ((2 * Real.sin ((Q₀ - k₀) * x) / x : ℝ) : ℂ) := by
    have heq : Set.EqOn f
        (fun q : ℝ ↦ (amp : ℂ) * Complex.exp ((Complex.I * (x : ℂ)) * (q : ℂ)))
        (Set.uIcc (-Q₀ + k₀) (Q₀ - k₀)) := by
      intro q hq
      rw [Set.uIcc_of_le (by linarith)] at hq
      have hpl : |q| ≤ Q₀ - k₀ := abs_le.mpr ⟨by linarith [hq.1], hq.2⟩
      simp only [f]
      change Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) *
          (momentumDisentangledWannier1D a k₀ N q : ℂ) =
        (amp : ℂ) * Complex.exp ((Complex.I * (x : ℂ)) * (q : ℂ))
      rw [momentumDisentangledWannier1D_eq_plateau hpl]
      dsimp only [amp]
      ring_nf
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul,
      integral_exp_mul_complex (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hx0))]
    have hexp_diff :
        (Complex.exp (Complex.I * (x : ℂ) * ((Q₀ - k₀ : ℝ) : ℂ)) -
            Complex.exp (Complex.I * (x : ℂ) * ((-Q₀ + k₀ : ℝ) : ℂ))) /
          (Complex.I * (x : ℂ)) =
        ((2 * Real.sin ((Q₀ - k₀) * x) / x : ℝ) : ℂ) := by
      have h1 : Complex.exp (Complex.I * (x : ℂ) * ((Q₀ - k₀ : ℝ) : ℂ)) =
          Complex.exp (((((Q₀ - k₀) * x : ℝ) : ℂ)) * Complex.I) := by push_cast; ring_nf
      have h2 : Complex.exp (Complex.I * (x : ℂ) * ((-Q₀ + k₀ : ℝ) : ℂ)) =
          Complex.exp (((-((Q₀ - k₀) * x) : ℝ) : ℂ) * Complex.I) := by push_cast; ring_nf
      rw [h1, h2, exp_sub_neg_mul_I]
      have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      push_cast
      field_simp [hx', hI]
    rw [hexp_diff]
  have hleft_int : ∫ q in (-Q₀ - k₀)..(-Q₀ + k₀), f q =
      (amp : ℂ) * ∫ q in (-Q₀ - k₀)..(-Q₀ + k₀),
        Complex.exp (Complex.I * (x : ℂ) * (q : ℂ)) * (Real.sin (α * (q + Q₀ + k₀)) : ℂ) := by
    have heq : Set.EqOn f (fun q : ℝ ↦ (amp : ℂ) *
          (Complex.exp (Complex.I * (x : ℂ) * (q : ℂ)) * (Real.sin (α * (q + Q₀ + k₀)) : ℂ)))
        (Set.uIcc (-Q₀ - k₀) (-Q₀ + k₀)) := by
      intro q hq
      rw [Set.uIcc_of_le (by linarith)] at hq
      simp only [f]
      rw [momentumDisentangledWannier1D_eq_left_shoulder ha hk₀ hQ hq.1 hq.2]
      dsimp only [amp, Q₀, α]
      push_cast; ring_nf
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul]
  have hright_int : ∫ q in (Q₀ - k₀)..(Q₀ + k₀), f q =
      (amp : ℂ) * ∫ q in (Q₀ - k₀)..(Q₀ + k₀),
        Complex.exp (Complex.I * (x : ℂ) * (q : ℂ)) * (Real.cos (α * (q - Q₀ + k₀)) : ℂ) := by
    have heq : Set.EqOn f (fun q : ℝ ↦ (amp : ℂ) *
          (Complex.exp (Complex.I * (x : ℂ) * (q : ℂ)) * (Real.cos (α * (q - Q₀ + k₀)) : ℂ)))
        (Set.uIcc (Q₀ - k₀) (Q₀ + k₀)) := by
      intro q hq
      rw [Set.uIcc_of_le (by linarith)] at hq
      simp only [f]
      rw [momentumDisentangledWannier1D_eq_right_shoulder ha hk₀ hQ hq.1 hq.2]
      dsimp only [amp, Q₀, α]
      push_cast; ring_nf
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul]
  have hleft_eval :
      (∫ q in (-Q₀ - k₀)..(-Q₀ + k₀),
        Complex.exp (Complex.I * (x : ℂ) * (q : ℂ)) * (Real.sin (α * (q + Q₀ + k₀)) : ℂ)) =
      (Complex.exp (Complex.I * (x : ℂ) * ((-Q₀ + k₀ : ℝ) : ℂ)) * (Complex.I * (x : ℂ)) +
          Complex.exp (Complex.I * (x : ℂ) * ((-Q₀ - k₀ : ℝ) : ℂ)) * (α : ℂ)) /
        ((α : ℂ) ^ 2 - (x : ℂ) ^ 2) := by
    have hrewrite : (fun q : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * (q : ℂ)) *
          (Real.sin (α * (q + Q₀ + k₀)) : ℂ)) =
        fun q : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * (q : ℂ)) *
          (Real.sin (α * (q - (-Q₀ - k₀))) : ℂ) := by
      ext q; ring_nf
    rw [hrewrite, integral_exp_mul_sin hx2_ne]
    have ha1 : α * (-Q₀ + k₀ - (-Q₀ - k₀)) = Real.pi / 2 := by
      dsimp only [α]; field_simp [hk₀.ne']; ring
    have ha2 : α * (-Q₀ - k₀ - (-Q₀ - k₀)) = 0 := by ring
    rw [ha1, ha2, Real.sin_pi_div_two, Real.cos_pi_div_two, Real.sin_zero, Real.cos_zero]
    push_cast; ring_nf
  have hright_eval :
      (∫ q in (Q₀ - k₀)..(Q₀ + k₀),
        Complex.exp (Complex.I * (x : ℂ) * (q : ℂ)) * (Real.cos (α * (q - Q₀ + k₀)) : ℂ)) =
      (Complex.exp (Complex.I * (x : ℂ) * ((Q₀ + k₀ : ℝ) : ℂ)) * (α : ℂ) -
          Complex.exp (Complex.I * (x : ℂ) * ((Q₀ - k₀ : ℝ) : ℂ)) * (Complex.I * (x : ℂ))) /
        ((α : ℂ) ^ 2 - (x : ℂ) ^ 2) := by
    have hrewrite : (fun q : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * (q : ℂ)) *
          (Real.cos (α * (q - Q₀ + k₀)) : ℂ)) =
        fun q : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * (q : ℂ)) *
          (Real.cos (α * (q - (Q₀ - k₀))) : ℂ) := by
      ext q; ring_nf
    rw [hrewrite, integral_exp_mul_cos hx2_ne]
    have ha1 : α * (Q₀ + k₀ - (Q₀ - k₀)) = Real.pi / 2 := by
      dsimp only [α]; field_simp [hk₀.ne']; ring
    have ha2 : α * (Q₀ - k₀ - (Q₀ - k₀)) = 0 := by ring
    rw [ha1, ha2, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_zero, Real.sin_zero]
    push_cast; ring_nf
  have hsum_sh :
      (∫ q in (-Q₀ - k₀)..(-Q₀ + k₀),
          Complex.exp (Complex.I * (x : ℂ) * (q : ℂ)) * (Real.sin (α * (q + Q₀ + k₀)) : ℂ)) +
        (∫ q in (Q₀ - k₀)..(Q₀ + k₀),
          Complex.exp (Complex.I * (x : ℂ) * (q : ℂ)) * (Real.cos (α * (q - Q₀ + k₀)) : ℂ)) =
      ((-2 * x * Real.sin ((Q₀ - k₀) * x) - 2 * α * Real.cos ((Q₀ + k₀) * x)) /
          (x ^ 2 - α ^ 2) : ℝ) := by
    rw [hleft_eval, hright_eval]
    have hexp_sin :
        Complex.exp (Complex.I * (x : ℂ) * ((Q₀ - k₀ : ℝ) : ℂ)) -
          Complex.exp (Complex.I * (x : ℂ) * ((-Q₀ + k₀ : ℝ) : ℂ)) =
        2 * Complex.I * (Real.sin ((Q₀ - k₀) * x) : ℂ) := by
      have h1 : Complex.exp (Complex.I * (x : ℂ) * ((Q₀ - k₀ : ℝ) : ℂ)) =
          Complex.exp (((((Q₀ - k₀) * x : ℝ) : ℂ)) * Complex.I) := by push_cast; ring_nf
      have h2 : Complex.exp (Complex.I * (x : ℂ) * ((-Q₀ + k₀ : ℝ) : ℂ)) =
          Complex.exp (((-((Q₀ - k₀) * x) : ℝ) : ℂ) * Complex.I) := by push_cast; ring_nf
      rw [h1, h2, exp_sub_neg_mul_I]
    have hexp_cos :
        Complex.exp (Complex.I * (x : ℂ) * ((Q₀ + k₀ : ℝ) : ℂ)) +
          Complex.exp (Complex.I * (x : ℂ) * ((-Q₀ - k₀ : ℝ) : ℂ)) =
        2 * (Real.cos ((Q₀ + k₀) * x) : ℂ) := by
      have h1 : Complex.exp (Complex.I * (x : ℂ) * ((Q₀ + k₀ : ℝ) : ℂ)) =
          Complex.exp (((((Q₀ + k₀) * x : ℝ) : ℂ)) * Complex.I) := by push_cast; ring_nf
      have h2 : Complex.exp (Complex.I * (x : ℂ) * ((-Q₀ - k₀ : ℝ) : ℂ)) =
          Complex.exp (((-((Q₀ + k₀) * x) : ℝ) : ℂ) * Complex.I) := by push_cast; ring_nf
      rw [h1, h2, exp_add_neg_mul_I]
    have hden1 : ((α : ℂ) ^ 2 - (x : ℂ) ^ 2) ≠ 0 := by
      intro h0
      apply hx2_ne
      have h0' : ((-(x ^ 2 - α ^ 2) : ℝ) : ℂ) = 0 := by push_cast; linear_combination h0
      linarith [Complex.ofReal_eq_zero.mp h0']
    have hden2 : ((x : ℂ) ^ 2 - (α : ℂ) ^ 2) ≠ 0 := by
      intro h0
      apply hx2_ne
      have h0' : ((x ^ 2 - α ^ 2 : ℝ) : ℂ) = 0 := by push_cast; linear_combination h0
      exact Complex.ofReal_eq_zero.mp h0'
    calc
      (Complex.exp (Complex.I * ↑x * ↑(-Q₀ + k₀)) * (Complex.I * ↑x) +
            Complex.exp (Complex.I * ↑x * ↑(-Q₀ - k₀)) * ↑α) / (↑α ^ 2 - ↑x ^ 2) +
          (Complex.exp (Complex.I * ↑x * ↑(Q₀ + k₀)) * ↑α -
            Complex.exp (Complex.I * ↑x * ↑(Q₀ - k₀)) * (Complex.I * ↑x)) / (↑α ^ 2 - ↑x ^ 2)
        = (-(Complex.I * ↑x) * (Complex.exp (Complex.I * ↑x * ↑(Q₀ - k₀)) -
              Complex.exp (Complex.I * ↑x * ↑(-Q₀ + k₀))) +
            ↑α * (Complex.exp (Complex.I * ↑x * ↑(Q₀ + k₀)) +
              Complex.exp (Complex.I * ↑x * ↑(-Q₀ - k₀)))) / (↑α ^ 2 - ↑x ^ 2) := by
          ring
      _ = (-(Complex.I * ↑x) * (2 * Complex.I * ↑(Real.sin ((Q₀ - k₀) * x))) +
            ↑α * (2 * ↑(Real.cos ((Q₀ + k₀) * x)))) / (↑α ^ 2 - ↑x ^ 2) := by
          rw [hexp_sin, hexp_cos]
      _ = (2 * ↑x * ↑(Real.sin ((Q₀ - k₀) * x)) + 2 * ↑α * ↑(Real.cos ((Q₀ + k₀) * x))) /
            (↑α ^ 2 - ↑x ^ 2) := by
          have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
          calc
            (-(Complex.I * ↑x) * (2 * Complex.I * ↑(Real.sin ((Q₀ - k₀) * x))) +
                  ↑α * (2 * ↑(Real.cos ((Q₀ + k₀) * x)))) / (↑α ^ 2 - ↑x ^ 2)
              = (-2 * Complex.I ^ 2 * ↑x * ↑(Real.sin ((Q₀ - k₀) * x)) +
                  2 * ↑α * ↑(Real.cos ((Q₀ + k₀) * x))) / (↑α ^ 2 - ↑x ^ 2) := by ring
            _ = _ := by rw [hI2]; ring
      _ = (((-2 * x * Real.sin ((Q₀ - k₀) * x) - 2 * α * Real.cos ((Q₀ + k₀) * x)) /
            (x ^ 2 - α ^ 2) : ℝ) : ℂ) := by
          push_cast
          field_simp [hden1, hden2]
          ring
  have hcombine :
      ((amp : ℂ) * ∫ q in (-Q₀ - k₀)..(-Q₀ + k₀),
          Complex.exp (Complex.I * (x : ℂ) * (q : ℂ)) * (Real.sin (α * (q + Q₀ + k₀)) : ℂ)) +
        (amp : ℂ) * ((2 * Real.sin ((Q₀ - k₀) * x) / x : ℝ) : ℂ) +
        (amp : ℂ) * ∫ q in (Q₀ - k₀)..(Q₀ + k₀),
          Complex.exp (Complex.I * (x : ℂ) * (q : ℂ)) * (Real.cos (α * (q - Q₀ + k₀)) : ℂ) =
      (amp : ℂ) * (((2 * Real.sin ((Q₀ - k₀) * x) / x : ℝ) : ℂ) +
        (((-2 * x * Real.sin ((Q₀ - k₀) * x) - 2 * α * Real.cos ((Q₀ + k₀) * x)) /
          (x ^ 2 - α ^ 2) : ℝ) : ℂ)) := by
    rw [add_right_comm, ← mul_add, hsum_sh, ← mul_add, add_comm]
  rw [hleft_int, hright_int, hplat, hcombine,
    disentangledWannier1D_eq_formula a k₀ N hx0 hx_pos hx_neg]
  have hpref :
      (1 / Real.sqrt (2 * Real.pi)) * amp = (1 / (2 * Real.pi)) * Real.sqrt (a / (N : ℝ)) := by
    dsimp only [amp]
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    have hsq2pi : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt h2pi_pos.le
    have hsplit_sqrt : Real.sqrt (a / (2 * Real.pi * (N : ℝ))) =
        Real.sqrt (a / (N : ℝ)) / Real.sqrt (2 * Real.pi) := by
      have haN : 0 ≤ a / (N : ℝ) := by positivity
      have heq_div : a / (2 * Real.pi * (N : ℝ)) = (a / (N : ℝ)) / (2 * Real.pi) := by ring
      rw [heq_div, Real.sqrt_div haN]
    rw [hsplit_sqrt]
    field_simp [h2pi_pos.ne', (Real.sqrt_pos.mpr h2pi_pos).ne']
    rw [hsq2pi]
  have hQ₀_eq : Q₀ = (N : ℝ) * (2 * Real.pi / a) / 2 := by
    dsimp only [Q₀]; field_simp [ha.ne']
  have h2α : Real.pi / (2 * k₀) = 2 * α := by
    dsimp only [α]; field_simp [hk₀.ne']; ring
  have hpref_c : (1 / (Real.sqrt (2 * Real.pi) : ℂ)) * (amp : ℂ) =
      ((1 / (2 * Real.pi) * Real.sqrt (a / (N : ℝ)) : ℝ) : ℂ) := by
    have : ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * (amp : ℂ) =
        ((1 / (2 * Real.pi) * Real.sqrt (a / (N : ℝ)) : ℝ) : ℂ) := by exact_mod_cast hpref
    simpa using this
  have hx_c : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0
  have hx2_c : ((x : ℂ) ^ 2 - (α : ℂ) ^ 2) ≠ 0 := by
    intro h0
    apply hx2_ne
    exact Complex.ofReal_eq_zero.mp (by push_cast; exact h0)
  have halg :
      ((2 * Real.sin ((Q₀ - k₀) * x) / x : ℝ) : ℂ) +
        (((-2 * x * Real.sin ((Q₀ - k₀) * x) - 2 * α * Real.cos ((Q₀ + k₀) * x)) /
          (x ^ 2 - α ^ 2) : ℝ) : ℂ) =
      ((Real.sin (((N : ℝ) * (2 * Real.pi / a) / 2 - k₀) * x) *
          (2 / x - 2 * x / (x ^ 2 - α ^ 2)) -
        Real.cos (((N : ℝ) * (2 * Real.pi / a) / 2 + k₀) * x) *
          ((Real.pi / (2 * k₀)) / (x ^ 2 - α ^ 2)) : ℝ) : ℂ) := by
    rw [← hQ₀_eq, h2α]
    push_cast
    field_simp [hx_c, hx2_c]
    ring
  rw [← mul_assoc, hpref_c, halg]
  push_cast
  dsimp only [α]
  push_cast
  rfl

/-- Exact Fourier inversion (Eq. (13)) for all $x \in \mathbb{R}$, including the three
removable singularities $x \in \{0, \pm \frac{\pi}{4k_0}\}$ by dominated convergence. -/
theorem fourier_inv_momentumDisentangledWannier1D {a k₀ : ℝ} {N : ℕ}
    (ha : 0 < a) (hk₀ : 0 < k₀) (hQ : k₀ ≤ (N : ℝ) * Real.pi / a) (x : ℝ) :
    (1 / Real.sqrt (2 * Real.pi) : ℂ) *
        ∫ q : ℝ, Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) *
          (momentumDisentangledWannier1D a k₀ N q : ℂ) =
      (disentangledWannier1D a k₀ N x : ℂ) := by
  let Q₀ := (N : ℝ) * Real.pi / a
  let α := Real.pi / (4 * k₀)
  let F : ℝ → ℂ := fun t ↦ (1 / Real.sqrt (2 * Real.pi) : ℂ) *
    ∫ q : ℝ, Complex.exp (Complex.I * (q : ℂ) * (t : ℂ)) *
      (momentumDisentangledWannier1D a k₀ N q : ℂ)
  have hcontW : Continuous (momentumDisentangledWannier1D a k₀ N) :=
    momentumDisentangledWannier1D_continuous ha hk₀ hQ
  have hbound : ∃ C : ℝ, ∀ q : ℝ, ‖momentumDisentangledWannier1D a k₀ N q‖ ≤ C := by
    have hcomp : IsCompact (Set.Icc (-(Q₀ + k₀)) (Q₀ + k₀)) := isCompact_Icc
    obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hcontW.continuousOn
    refine ⟨max C 0, fun q ↦ ?_⟩
    by_cases hmem : q ∈ Set.Icc (-(Q₀ + k₀)) (Q₀ + k₀)
    · exact (hC q hmem).trans (le_max_left C 0)
    · have hq_abs : Q₀ + k₀ ≤ |q| := by
        by_contra hlt
        push Not at hlt
        exact hmem ⟨(abs_lt.mp hlt).1.le, (abs_lt.mp hlt).2.le⟩
      rw [momentumDisentangledWannier1D_support a k₀ N ha hk₀ hq_abs, norm_zero]
      exact le_max_right C 0
  obtain ⟨C, hC⟩ := hbound
  let boundFn : ℝ → ℝ := (Set.Icc (-(Q₀ + k₀)) (Q₀ + k₀)).indicator (fun _ ↦ C)
  have hbound_int : Integrable boundFn volume :=
    integrableOn_const (hs := measure_Icc_lt_top.ne) |>.integrable_indicator measurableSet_Icc
  have hF_cont : Continuous F := by
    have hint_cont : Continuous (fun t : ℝ ↦
        ∫ q : ℝ, Complex.exp (Complex.I * (q : ℂ) * (t : ℂ)) *
          (momentumDisentangledWannier1D a k₀ N q : ℂ)) := by
      refine MeasureTheory.continuous_of_dominated
        (bound := boundFn) (F := fun (t q : ℝ) ↦
          Complex.exp (Complex.I * (q : ℂ) * (t : ℂ)) *
            (momentumDisentangledWannier1D a k₀ N q : ℂ)) ?_ ?_ hbound_int ?_
      · intro t
        exact (Continuous.mul (by fun_prop)
          (Complex.continuous_ofReal.comp hcontW)).aestronglyMeasurable
      · intro t
        refine Filter.Eventually.of_forall fun q ↦ ?_
        have hnorm_exp : ‖Complex.exp (Complex.I * (q : ℂ) * (t : ℂ))‖ = 1 := by
          have heq : Complex.I * (q : ℂ) * (t : ℂ) = ((q * t : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [heq, Complex.norm_exp_ofReal_mul_I]
        rw [norm_mul, hnorm_exp, one_mul, Complex.norm_real]
        by_cases hmem : q ∈ Set.Icc (-(Q₀ + k₀)) (Q₀ + k₀)
        · simpa only [boundFn, Set.indicator_of_mem hmem] using hC q
        · have hq_abs : Q₀ + k₀ ≤ |q| := by
            by_contra hlt
            push Not at hlt
            exact hmem ⟨(abs_lt.mp hlt).1.le, (abs_lt.mp hlt).2.le⟩
          rw [momentumDisentangledWannier1D_support a k₀ N ha hk₀ hq_abs, norm_zero]
          simp only [boundFn, Set.indicator_of_notMem hmem, le_refl]
      · refine Filter.Eventually.of_forall fun q ↦ ?_
        fun_prop
    exact continuous_const.mul hint_cont
  have hW_cont : Continuous (fun t : ℝ ↦ (disentangledWannier1D a k₀ N t : ℂ)) :=
    Complex.continuous_ofReal.comp (disentangledWannier1D_continuous ha hk₀ N)
  have hdense : Dense ({0, α, -α} : Set ℝ)ᶜ := by
    rw [dense_iff_closure_eq]
    refine Set.eq_univ_of_forall fun y ↦ ?_
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hfinite : Set.Finite ({0, α, -α} : Set ℝ) :=
      (Set.finite_singleton (-α)).insert α |>.insert 0
    obtain ⟨z, hz1, hz2⟩ :=
      (Set.Ioo_infinite (show y - ε < y + ε by linarith)).sdiff hfinite |>.nonempty
    refine ⟨z, hz2, ?_⟩
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hz1.1, hz1.2], by linarith [hz1.1, hz1.2]⟩
  have hEqOn : Set.EqOn F (fun t : ℝ ↦ (disentangledWannier1D a k₀ N t : ℂ))
      ({0, α, -α} : Set ℝ)ᶜ := by
    intro t ht
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ht
    exact fourier_inv_momentumW_regular ha hk₀ hQ ht.1 ht.2.1 ht.2.2
  have hEqUniv : F = fun t : ℝ ↦ (disentangledWannier1D a k₀ N t : ℂ) :=
    Continuous.ext_on hdense hF_cont hW_cont hEqOn
  exact congr_fun hEqUniv x

/-- Exact Eq. (16) Fourier inversion for lattice-translated momentum Wannier functions
$\widetilde{W}_\ell(q) = e^{-i q \ell \Delta} \widetilde{W}(q)$:
$\frac{1}{\sqrt{2\pi}} \int_{\mathbb{R}} e^{i q x} \widetilde{W}_\ell(q)\,dq =
W(x - \ell\Delta)$ for all $x \in \mathbb{R}$ and $\ell \in \mathbb{Z}$. -/
theorem fourier_inv_translatedMomentumWannier1D {a k₀ : ℝ} {N : ℕ}
    (ha : 0 < a) (hk₀ : 0 < k₀) (hQ : k₀ ≤ (N : ℝ) * Real.pi / a) (ℓ : ℤ) (x : ℝ) :
    (1 / Real.sqrt (2 * Real.pi) : ℂ) *
        ∫ q : ℝ, Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) *
          translatedMomentumWannier1D a k₀ N ℓ q =
      (disentangledWannier1D a k₀ N (x - (ℓ : ℝ) * reducedSpacing1D a N) : ℂ) := by
  have hfn :
      (fun q : ℝ ↦ Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) *
          translatedMomentumWannier1D a k₀ N ℓ q) =
        fun q : ℝ ↦
          Complex.exp (Complex.I * (q : ℂ) * ((x - (ℓ : ℝ) * reducedSpacing1D a N : ℝ) : ℂ)) *
            (momentumDisentangledWannier1D a k₀ N q : ℂ) := by
    ext q
    rw [translatedMomentumWannier1D_def, ← mul_assoc, ← Complex.exp_add]
    congr 1
    congr 1
    push_cast
    ring
  rw [hfn]
  exact fourier_inv_momentumDisentangledWannier1D ha hk₀ hQ (x - (ℓ : ℝ) * reducedSpacing1D a N)

/-- Exact $L^1(\mathbb{R})$ integrability of the 1D disentangled vacuum Wannier function $W$
for $a > 0$, $k_0 > 0$, and $N \ge 1$. -/
theorem disentangledWannier1D_integrable {a k₀ : ℝ} (ha : 0 < a) (hk₀ : 0 < k₀)
    {N : ℕ} (hN : 1 ≤ N) :
    Integrable (disentangledWannier1D a k₀ N) volume := by
  let α : ℝ := Real.pi / (4 * k₀)
  let R : ℝ := max 1 (2 * α)
  let C : ℝ := ((1 / (2 * Real.pi)) * Real.sqrt (a / (N : ℝ))) * (4 * α)
  have hR_ge_2α : 2 * α ≤ R := le_max_right 1 (2 * α)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left 1 (2 * α))
  have hcont : Continuous (disentangledWannier1D a k₀ N) :=
    disentangledWannier1D_continuous ha hk₀ N
  have htail_Ioi : IntegrableOn (disentangledWannier1D a k₀ N) (Set.Ioi R) volume := by
    refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hR_pos).const_mul C).mono'
      hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx_pos : 0 < x := lt_trans hR_pos hx
    have hx_abs : 2 * α ≤ |x| := by rw [abs_of_pos hx_pos]; linarith [show R < x from hx]
    rw [Real.norm_eq_abs]
    refine (disentangledWannier1D_decay_bound ha hk₀ hN hx_abs).trans_eq ?_
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx_pos.le, Real.rpow_natCast]
    dsimp only [C, α]
    field_simp [hx_pos.ne', hk₀.ne', Real.pi_ne_zero]
  have htail_Iic : IntegrableOn (disentangledWannier1D a k₀ N) (Set.Iic (-R)) volume := by
    have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding (f := disentangledWannier1D a k₀ N) (s := Set.Ioi R)
    rw [show (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioi R = Set.Iio (-R) by ext x; simp [lt_neg]] at hcomp
    exact ((hcomp.mpr htail_Ioi).congr_fun (fun x _ ↦ disentangledWannier1D_even a k₀ N x)
      measurableSet_Iio).congr_set_ae Iio_ae_eq_Iic.symm
  have hunion1 : IntegrableOn (disentangledWannier1D a k₀ N) (Set.Iic R) volume := by
    rw [← Set.Iic_union_Ioc_eq_Iic (by linarith : -R ≤ R)]
    exact htail_Iic.union hcont.integrableOn_Ioc
  refine integrableOn_univ.mp ?_
  rw [← Set.Iic_union_Ioi]
  exact hunion1.union htail_Ioi

private lemma integrable_of_bounded_Icc {f : ℝ → ℂ} {R C : ℝ}
    (hm : AEStronglyMeasurable f volume) (hbd : ∀ q ∈ Set.Icc (-R) R, ‖f q‖ ≤ C)
    (hsupp : ∀ q, q ∉ Set.Icc (-R) R → f q = 0) : Integrable f volume := by
  let boundFn : ℝ → ℝ := (Set.Icc (-R) R).indicator (fun _ ↦ max C 0)
  have hint : Integrable boundFn volume :=
    integrableOn_const (hs := measure_Icc_lt_top.ne) |>.integrable_indicator measurableSet_Icc
  refine hint.mono' hm (Filter.Eventually.of_forall fun q ↦ ?_)
  by_cases hmem : q ∈ Set.Icc (-R) R
  · dsimp only [boundFn]
    simpa only [Set.indicator_of_mem hmem] using (hbd q hmem).trans (le_max_left C 0)
  · dsimp only [boundFn]
    rw [hsupp q hmem, norm_zero, Set.indicator_of_notMem hmem]

private lemma integrable_of_continuous_Icc {f : ℝ → ℂ} {R : ℝ} (hc : Continuous f)
    (hsupp : ∀ q, q ∉ Set.Icc (-R) R → f q = 0) : Integrable f volume := by
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Set.Icc (-R) R)).exists_bound_of_continuousOn
    hc.continuousOn
  exact integrable_of_bounded_Icc hc.aestronglyMeasurable hC hsupp

/-- Exact forward Fourier transform (Eq. (14)):
$\frac{1}{\sqrt{2\pi}} \int_{\mathbb{R}} e^{-i q x} W(x)\,dx = \widetilde{W}(q)$ for every
$q \in \mathbb{R}$, deduced from Eq. (13) and $W \in L^1(\mathbb{R})$ via Mathlib Fourier
inversion (`Continuous.fourierInv_fourier_eq`). -/
theorem fourier_fwd_momentumDisentangledWannier1D {a k₀ : ℝ} {N : ℕ}
    (ha : 0 < a) (hk₀ : 0 < k₀) (hQ : k₀ ≤ (N : ℝ) * Real.pi / a) (q : ℝ) :
    (1 / Real.sqrt (2 * Real.pi) : ℂ) *
        ∫ x : ℝ, Complex.exp (-Complex.I * (q : ℂ) * (x : ℂ)) *
          (disentangledWannier1D a k₀ N x : ℂ) =
      (momentumDisentangledWannier1D a k₀ N q : ℂ) := by
  have hN : 1 ≤ N := by
    by_contra hlt
    have hN0 : N = 0 := by omega
    rw [hN0, Nat.cast_zero, zero_mul, zero_div] at hQ
    linarith
  let Q₀ : ℝ := (N : ℝ) * Real.pi / a
  let R : ℝ := (Q₀ + k₀) / (2 * Real.pi)
  let g : ℝ → ℂ := fun v ↦ (Real.sqrt (2 * Real.pi) : ℂ) *
    (momentumDisentangledWannier1D a k₀ N (-2 * Real.pi * v) : ℂ)
  have hcontW : Continuous (momentumDisentangledWannier1D a k₀ N) :=
    momentumDisentangledWannier1D_continuous ha hk₀ hQ
  have hg_cont : Continuous g := by dsimp only [g]; fun_prop
  have hg_supp : ∀ v : ℝ, v ∉ Set.Icc (-R) R → g v = 0 := fun v hv ↦ by
    have hv_abs : R ≤ |v| := not_lt.mp fun hlt ↦ hv ⟨(abs_lt.mp hlt).1.le, (abs_lt.mp hlt).2.le⟩
    have harg : Q₀ + k₀ ≤ |-2 * Real.pi * v| := by
      rw [show (-2 * Real.pi * v : ℝ) = -(2 * Real.pi) * v by ring, abs_mul, abs_neg,
        abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      calc
        Q₀ + k₀ = (2 * Real.pi) * R := by dsimp only [R]; field_simp [Real.pi_ne_zero]
        _ ≤ (2 * Real.pi) * |v| := mul_le_mul_of_nonneg_left hv_abs (by positivity)
    simp only [g, momentumDisentangledWannier1D_support a k₀ N ha hk₀ harg,
      Complex.ofReal_zero, mul_zero]
  have hg_int : Integrable g volume := integrable_of_continuous_Icc hg_cont hg_supp
  have hFg : 𝓕 g = fun x : ℝ ↦ (disentangledWannier1D a k₀ N x : ℂ) := by
    ext x
    rw [Real.fourier_real_eq_integral_exp_smul]
    have hfn :
        (fun v : ℝ ↦ Complex.exp (↑(-2 * Real.pi * v * x) * Complex.I) • g v) =
          fun v : ℝ ↦ (Real.sqrt (2 * Real.pi) : ℂ) *
            (Complex.exp (Complex.I * ((-2 * Real.pi * v : ℝ) : ℂ) * (x : ℂ)) *
              (momentumDisentangledWannier1D a k₀ N (-2 * Real.pi * v) : ℂ)) := by
      ext v; dsimp only [g]; rw [smul_eq_mul]
      rw [show Complex.exp (↑(-2 * Real.pi * v * x) * Complex.I) =
        Complex.exp (Complex.I * ((-2 * Real.pi * v : ℝ) : ℂ) * (x : ℂ)) by
          congr 1; push_cast; ring]
      ring
    rw [hfn, MeasureTheory.integral_const_mul]
    have hcomp := MeasureTheory.Measure.integral_comp_mul_left
      (fun u : ℝ ↦ Complex.exp (Complex.I * (u : ℂ) * (x : ℂ)) *
        (momentumDisentangledWannier1D a k₀ N u : ℂ)) (-2 * Real.pi)
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    have habs : |(-2 * Real.pi)⁻¹| = 1 / (2 * Real.pi) := by
      rw [show (-2 * Real.pi : ℝ) = -(2 * Real.pi) by ring, abs_inv, abs_neg,
        abs_of_pos h2pi_pos, one_div]
    rw [hcomp, habs, Complex.real_smul, ← mul_assoc]
    have hpref : (Real.sqrt (2 * Real.pi) : ℂ) * ((1 / (2 * Real.pi) : ℝ) : ℂ) =
        (1 / Real.sqrt (2 * Real.pi) : ℂ) := by
      have hsq : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt h2pi_pos.le
      have hr : Real.sqrt (2 * Real.pi) * (1 / (2 * Real.pi)) = 1 / Real.sqrt (2 * Real.pi) := by
        field_simp [h2pi_pos.ne', (Real.sqrt_pos.mpr h2pi_pos).ne']; rw [hsq]
      exact_mod_cast hr
    rw [hpref]
    exact fourier_inv_momentumDisentangledWannier1D ha hk₀ hQ x
  have hFg_int : Integrable (𝓕 g) volume := by
    rw [hFg]
    refine (disentangledWannier1D_integrable ha hk₀ hN).mono
      (Complex.continuous_ofReal.comp
        (disentangledWannier1D_continuous ha hk₀ N)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by simp)
  have hev := congr_fun (hg_cont.fourierInv_fourier_eq hg_int hFg_int) (-q / (2 * Real.pi))
  rw [hFg, Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at hev
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hlhs :
      (∫ x : ℝ, Complex.exp (↑(-2 * Real.pi * x * -(-q / (2 * Real.pi))) * Complex.I) •
          (disentangledWannier1D a k₀ N x : ℂ)) =
        ∫ x : ℝ, Complex.exp (-Complex.I * (q : ℂ) * (x : ℂ)) *
          (disentangledWannier1D a k₀ N x : ℂ) := by
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [smul_eq_mul]
    congr 2
    have hreal : -2 * Real.pi * x * -(-q / (2 * Real.pi)) = -(q * x) := by
      field_simp [h2pi_ne]
    rw [hreal]
    push_cast
    ring
  have hrhs : g (-q / (2 * Real.pi)) =
      (Real.sqrt (2 * Real.pi) : ℂ) * (momentumDisentangledWannier1D a k₀ N q : ℂ) := by
    dsimp only [g]
    rw [show -2 * Real.pi * (-q / (2 * Real.pi)) = q by field_simp [h2pi_ne]]
  rw [hlhs, hrhs] at hev
  rw [hev, ← mul_assoc]
  have hrt_ne : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hrt_ne]

end FourierInversion

section MixingAndTranslatedDerivative

/-- Explicit link (`submission.tex:205, 218, 250-258`) between the momentum-space shoulders of
$\widetilde{W}(q)$ and the analytic optimal mixing profile `optimalMixingAngle` from
`Disentanglement1D.lean`. -/
theorem momentumDisentangledWannier1D_eq_optimalMixingAngle {a k₀ : ℝ} {N : ℕ}
    (ha : 0 < a) (hk₀ : 0 < k₀) (hQ : k₀ ≤ (N : ℝ) * Real.pi / a) (q : ℝ) :
    (-((N : ℝ) * Real.pi / a) - k₀ ≤ q → q ≤ -((N : ℝ) * Real.pi / a) + k₀ →
      momentumDisentangledWannier1D a k₀ N q =
        Real.sqrt (a / (2 * Real.pi * (N : ℝ))) *
          Real.sin (optimalMixingAngle k₀ (q + (N : ℝ) * Real.pi / a))) ∧
    ((N : ℝ) * Real.pi / a - k₀ ≤ q → q ≤ (N : ℝ) * Real.pi / a + k₀ →
      momentumDisentangledWannier1D a k₀ N q =
        Real.sqrt (a / (2 * Real.pi * (N : ℝ))) *
          Real.cos (optimalMixingAngle k₀ (q - (N : ℝ) * Real.pi / a))) := by
  constructor
  · intro h1 h2
    rw [momentumDisentangledWannier1D_eq_left_shoulder ha hk₀ hQ h1 h2, optimalMixingAngle_def]
  · intro h1 h2
    rw [momentumDisentangledWannier1D_eq_right_shoulder ha hk₀ hQ h1 h2, optimalMixingAngle_def]

/-- Piecewise derivative $\partial_q \widetilde{W}_\ell(q)$ of the lattice-translated
momentum-space Wannier function $\widetilde{W}_\ell(q) = e^{-i q \ell \Delta} \widetilde{W}(q)$
(Eqs. (16) and (19)--(20)). -/
noncomputable def translatedMomentumWannier1DDeriv (a k₀ : ℝ) (N : ℕ) (ℓ : ℤ) (q : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (q : ℂ) * (ℓ : ℂ) * (reducedSpacing1D a N : ℂ)) *
    ((-Complex.I * (ℓ : ℂ) * (reducedSpacing1D a N : ℂ)) *
        (momentumDisentangledWannier1D a k₀ N q : ℂ) +
      (momentumDisentangledWannier1DDeriv a k₀ N q : ℂ))

/-- Definitional unfolding of `translatedMomentumWannier1DDeriv`. -/
theorem translatedMomentumWannier1DDeriv_def (a k₀ : ℝ) (N : ℕ) (ℓ : ℤ) (q : ℝ) :
    translatedMomentumWannier1DDeriv a k₀ N ℓ q =
      Complex.exp (-Complex.I * (q : ℂ) * (ℓ : ℂ) * (reducedSpacing1D a N : ℂ)) *
        ((-Complex.I * (ℓ : ℂ) * (reducedSpacing1D a N : ℂ)) *
            (momentumDisentangledWannier1D a k₀ N q : ℂ) +
          (momentumDisentangledWannier1DDeriv a k₀ N q : ℂ)) := by
  unfold translatedMomentumWannier1DDeriv
  rfl

/-- Exact pointwise differentiability of $\widetilde{W}(q)$ away from the four plateau/shoulder
junction points $\pm (Q_0 \pm k_0)$. -/
theorem hasDerivAt_momentumDisentangledWannier1D {a k₀ : ℝ} {N : ℕ}
    (ha : 0 < a) (hk₀ : 0 < k₀) (hQ : k₀ ≤ (N : ℝ) * Real.pi / a) {q : ℝ}
    (hq1 : q ≠ -((N : ℝ) * Real.pi / a) - k₀) (hq2 : q ≠ -((N : ℝ) * Real.pi / a) + k₀)
    (hq3 : q ≠ (N : ℝ) * Real.pi / a - k₀) (hq4 : q ≠ (N : ℝ) * Real.pi / a + k₀) :
    HasDerivAt (momentumDisentangledWannier1D a k₀ N)
      (momentumDisentangledWannier1DDeriv a k₀ N q) q := by
  let Q₀ := (N : ℝ) * Real.pi / a
  have hQ₀ : 0 ≤ Q₀ := by positivity
  rcases lt_or_gt_of_ne hq1 with hlt1 | hgt1
  · have hev : ∀ᶠ t in nhds q, momentumDisentangledWannier1D a k₀ N t = 0 := by
      filter_upwards [isOpen_Iio.mem_nhds hlt1] with t ht
      have ht_lt : t < -Q₀ - k₀ := ht
      have hnt : Q₀ + k₀ ≤ |t| := by
        rw [abs_of_nonpos (by linarith)]
        linarith
      exact momentumDisentangledWannier1D_support a k₀ N ha hk₀ hnt
    have hnl : ¬ q ∈ Set.Ioo (-Q₀ - k₀) (-Q₀ + k₀) := fun h ↦ by linarith [h.1]
    have hnr : ¬ q ∈ Set.Ioo (Q₀ - k₀) (Q₀ + k₀) := fun h ↦ by linarith [h.1]
    rw [momentumDisentangledWannier1DDeriv_eq_zero_of_not_mem hnl hnr]
    exact (hasDerivAt_const q (0 : ℝ)).congr_of_eventuallyEq hev
  · rcases lt_or_gt_of_ne hq2 with hlt2 | hgt2
    · exact hasDerivAt_momentumW_left_shoulder ha hk₀ hQ ⟨hgt1, hlt2⟩
    · rcases lt_or_gt_of_ne hq3 with hlt3 | hgt3
      · have hev : ∀ᶠ t in nhds q, momentumDisentangledWannier1D a k₀ N t =
            Real.sqrt (a / (2 * Real.pi * (N : ℝ))) := by
          filter_upwards [(isOpen_Ioo : IsOpen (Set.Ioo (-Q₀ + k₀) (Q₀ - k₀))).mem_nhds
            ⟨hgt2, hlt3⟩] with t ht
          exact momentumDisentangledWannier1D_eq_plateau (abs_le.mpr ⟨by linarith [ht.1], ht.2.le⟩)
        have hnl : ¬ q ∈ Set.Ioo (-Q₀ - k₀) (-Q₀ + k₀) := fun h ↦ by linarith [h.2]
        have hnr : ¬ q ∈ Set.Ioo (Q₀ - k₀) (Q₀ + k₀) := fun h ↦ by linarith [h.1]
        rw [momentumDisentangledWannier1DDeriv_eq_zero_of_not_mem hnl hnr]
        exact (hasDerivAt_const q _).congr_of_eventuallyEq hev
      · rcases lt_or_gt_of_ne hq4 with hlt4 | hgt4
        · exact hasDerivAt_momentumW_right_shoulder ha hk₀ hQ ⟨hgt3, hlt4⟩
        · have hev : ∀ᶠ t in nhds q, momentumDisentangledWannier1D a k₀ N t = 0 := by
            filter_upwards [isOpen_Ioi.mem_nhds hgt4] with t ht
            have ht_gt : Q₀ + k₀ < t := ht
            have hnt : Q₀ + k₀ ≤ |t| := by
              rw [abs_of_nonneg (by linarith)]
              linarith
            exact momentumDisentangledWannier1D_support a k₀ N ha hk₀ hnt
          have hnl : ¬ q ∈ Set.Ioo (-Q₀ - k₀) (-Q₀ + k₀) := fun h ↦ by linarith [h.2]
          have hnr : ¬ q ∈ Set.Ioo (Q₀ - k₀) (Q₀ + k₀) := fun h ↦ by linarith [h.2]
          rw [momentumDisentangledWannier1DDeriv_eq_zero_of_not_mem hnl hnr]
          exact (hasDerivAt_const q (0 : ℝ)).congr_of_eventuallyEq hev

/-- Exact pointwise differentiability of the translated momentum-space Wannier function
$\widetilde{W}_\ell(q) = e^{-i q \ell \Delta}\widetilde{W}(q)$ away from the four junction
points $\pm (Q_0 \pm k_0)$, proving $\partial_q \widetilde{W}_\ell(q) =
\mathrm{translatedMomentumWannier1DDeriv}\,a\,k_0\,N\,\ell\,q$. -/
theorem hasDerivAt_translatedMomentumWannier1D {a k₀ : ℝ} {N : ℕ}
    (ha : 0 < a) (hk₀ : 0 < k₀) (hQ : k₀ ≤ (N : ℝ) * Real.pi / a) (ℓ : ℤ) {q : ℝ}
    (hq1 : q ≠ -((N : ℝ) * Real.pi / a) - k₀) (hq2 : q ≠ -((N : ℝ) * Real.pi / a) + k₀)
    (hq3 : q ≠ (N : ℝ) * Real.pi / a - k₀) (hq4 : q ≠ (N : ℝ) * Real.pi / a + k₀) :
    HasDerivAt (translatedMomentumWannier1D a k₀ N ℓ)
      (translatedMomentumWannier1DDeriv a k₀ N ℓ q) q := by
  have hexp : HasDerivAt
      (fun t : ℝ ↦ Complex.exp (-Complex.I * (t : ℂ) * (ℓ : ℂ) * (reducedSpacing1D a N : ℂ)))
      (Complex.exp (-Complex.I * (q : ℂ) * (ℓ : ℂ) * (reducedSpacing1D a N : ℂ)) *
        (-Complex.I * (ℓ : ℂ) * (reducedSpacing1D a N : ℂ))) q := by
    have hlin : HasDerivAt
        (fun t : ℝ ↦ -Complex.I * (t : ℂ) * (ℓ : ℂ) * (reducedSpacing1D a N : ℂ))
        (-Complex.I * (ℓ : ℂ) * (reducedSpacing1D a N : ℂ)) q := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 q := (hasDerivAt_id (q : ℂ)).comp_ofReal
      have h2 := ((h1.const_mul (-Complex.I)).mul_const (ℓ : ℂ)).mul_const
        (reducedSpacing1D a N : ℂ)
      refine h2.congr_deriv ?_
      ring
    exact (Complex.hasDerivAt_exp _).comp q hlin
  have hW := (hasDerivAt_momentumDisentangledWannier1D ha hk₀ hQ hq1 hq2 hq3 hq4).ofReal_comp
  have hprod := (hexp.mul hW).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ (translatedMomentumWannier1D_def a k₀ N ℓ t).symm)
  refine hprod.congr_deriv ?_
  unfold translatedMomentumWannier1DDeriv
  ring

/-- Global continuity of the lattice-translated momentum-space Wannier function
$\widetilde{W}_\ell(q) = e^{-i q \ell \Delta} \widetilde{W}(q)$ (Eq. (16)). -/
theorem translatedMomentumWannier1D_continuous {a k₀ : ℝ} {N : ℕ}
    (ha : 0 < a) (hk₀ : 0 < k₀) (hQ : k₀ ≤ (N : ℝ) * Real.pi / a) (ℓ : ℤ) :
    Continuous (translatedMomentumWannier1D a k₀ N ℓ) := by
  have hfn : translatedMomentumWannier1D a k₀ N ℓ = fun q : ℝ ↦
      Complex.exp (-Complex.I * (q : ℂ) * (ℓ : ℂ) * (reducedSpacing1D a N : ℂ)) *
        (momentumDisentangledWannier1D a k₀ N q : ℂ) :=
    funext (translatedMomentumWannier1D_def a k₀ N ℓ)
  rw [hfn]
  have hcontW : Continuous (momentumDisentangledWannier1D a k₀ N) :=
    momentumDisentangledWannier1D_continuous ha hk₀ hQ
  fun_prop

/-- Derivative Fourier inversion identity for $\partial_q \widetilde{W}_\ell$:
$\frac{i}{\sqrt{2\pi}} \int_{\mathbb{R}} e^{i q x} \partial_q \widetilde{W}_\ell(q)\,dq =
x\,W(x - \ell\Delta)$ for all $x \in \mathbb{R}$ and $\ell \in \mathbb{Z}$. -/
theorem fourier_inv_translatedMomentumWannier1DDeriv {a k₀ : ℝ} {N : ℕ}
    (ha : 0 < a) (hk₀ : 0 < k₀) (hQ : k₀ ≤ (N : ℝ) * Real.pi / a) (ℓ : ℤ) (x : ℝ) :
    (Complex.I / Real.sqrt (2 * Real.pi)) *
        ∫ q : ℝ, Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) *
          translatedMomentumWannier1DDeriv a k₀ N ℓ q =
      (x : ℂ) * (disentangledWannier1D a k₀ N (x - (ℓ : ℝ) * reducedSpacing1D a N) : ℂ) := by
  let Q₀ : ℝ := (N : ℝ) * Real.pi / a
  let F : ℝ → ℂ := fun q ↦
    Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) * translatedMomentumWannier1D a k₀ N ℓ q
  let G : ℝ → ℂ := fun q ↦
    Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) * translatedMomentumWannier1DDeriv a k₀ N ℓ q
  let F' : ℝ → ℂ := fun q ↦ Complex.I * (x : ℂ) * F q + G q
  have hF_cont : Continuous F := by
    have hcontT := translatedMomentumWannier1D_continuous ha hk₀ hQ ℓ
    dsimp only [F]; fun_prop
  have hF_supp : ∀ q : ℝ, Q₀ + k₀ ≤ |q| → F q = 0 := fun q hq ↦ by
    simp only [F, translatedMomentumWannier1D_def,
      momentumDisentangledWannier1D_support a k₀ N ha hk₀ hq, Complex.ofReal_zero, mul_zero]
  have hG_supp : ∀ q : ℝ, Q₀ + k₀ ≤ |q| → G q = 0 := fun q hq ↦ by
    simp only [G, translatedMomentumWannier1DDeriv_def,
      momentumDisentangledWannier1D_support a k₀ N ha hk₀ hq,
      momentumDisentangledWannier1DDeriv_support a k₀ N ha hq,
      Complex.ofReal_zero, mul_zero, add_zero]
  have hnot_mem : ∀ q : ℝ, q ∉ Set.Icc (-(Q₀ + k₀)) (Q₀ + k₀) → Q₀ + k₀ ≤ |q| := fun q hq ↦
    not_lt.mp fun hlt ↦ hq ⟨(abs_lt.mp hlt).1.le, (abs_lt.mp hlt).2.le⟩
  have hF'_supp : ∀ q : ℝ, q ∉ Set.Icc (-(Q₀ + k₀)) (Q₀ + k₀) → F' q = 0 := fun q hq ↦ by
    have hq_abs := hnot_mem q hq
    simp only [F', hF_supp q hq_abs, hG_supp q hq_abs, mul_zero, add_zero]
  have hF_int : Integrable F volume :=
    integrable_of_continuous_Icc hF_cont fun q hq ↦ hF_supp q (hnot_mem q hq)
  have hG_meas : Measurable G := by
    have hmW := (momentumDisentangledWannier1D_continuous ha hk₀ hQ).measurable
    have hmD := momentumDisentangledWannier1DDeriv_measurable a k₀ N
    have hfn : translatedMomentumWannier1DDeriv a k₀ N ℓ = fun q : ℝ ↦
        Complex.exp (-Complex.I * (q : ℂ) * (ℓ : ℂ) * (reducedSpacing1D a N : ℂ)) *
          ((-Complex.I * (ℓ : ℂ) * (reducedSpacing1D a N : ℂ)) *
              (momentumDisentangledWannier1D a k₀ N q : ℂ) +
            (momentumDisentangledWannier1DDeriv a k₀ N q : ℂ)) :=
      funext (translatedMomentumWannier1DDeriv_def a k₀ N ℓ)
    have hmT : Measurable (translatedMomentumWannier1DDeriv a k₀ N ℓ) := by
      rw [hfn]
      exact (Continuous.measurable (by fun_prop)).mul
        ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp hmW)).add
          (Complex.continuous_ofReal.measurable.comp hmD))
    exact (Continuous.measurable (by fun_prop)).mul hmT
  have hG_int : Integrable G volume := by
    let amp : ℝ := Real.sqrt (a / (2 * Real.pi * (N : ℝ)))
    let Cg : ℝ := |(ℓ : ℝ) * reducedSpacing1D a N| * amp + amp * (Real.pi / (4 * k₀))
    refine integrable_of_bounded_Icc (C := Cg) hG_meas.aestronglyMeasurable ?_
      fun q hq ↦ hG_supp q (hnot_mem q hq)
    intro q _
    have he1 : ‖Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))‖ = 1 := by
      rw [show Complex.I * (q : ℂ) * (x : ℂ) = ((q * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    have he2 : ‖Complex.exp (-Complex.I * (q : ℂ) * (ℓ : ℂ) *
        (reducedSpacing1D a N : ℂ))‖ = 1 := by
      rw [show -Complex.I * (q : ℂ) * (ℓ : ℂ) * (reducedSpacing1D a N : ℂ) =
          ((-(q * (ℓ : ℝ) * reducedSpacing1D a N) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    dsimp only [G]
    rw [translatedMomentumWannier1DDeriv_def, norm_mul, he1, one_mul, norm_mul, he2, one_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [show -Complex.I * (ℓ : ℂ) * (reducedSpacing1D a N : ℂ) =
          (-Complex.I) * (((ℓ : ℝ) * reducedSpacing1D a N : ℝ) : ℂ) by push_cast; ring,
        norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (momentumDisentangledWannier1D_abs_le a k₀ N q)
        (abs_nonneg _)
    · rw [Complex.norm_real, Real.norm_eq_abs]
      exact momentumDisentangledWannier1DDeriv_abs_le hk₀ N q
  have hF'_int : Integrable F' volume := (hF_int.const_mul (Complex.I * (x : ℂ))).add hG_int
  have hderiv : ∀ q : ℝ, q ≠ -Q₀ - k₀ → q ≠ -Q₀ + k₀ → q ≠ Q₀ - k₀ → q ≠ Q₀ + k₀ →
      HasDerivAt F (F' q) q := fun q hq1 hq2 hq3 hq4 ↦ by
    have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)))
        (Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) * (Complex.I * (x : ℂ))) q :=
      (Complex.hasDerivAt_exp _).comp q
        (((((hasDerivAt_id (q : ℂ)).comp_ofReal).const_mul Complex.I).mul_const (x : ℂ)).congr_deriv
          (by ring))
    have hT := hasDerivAt_translatedMomentumWannier1D ha hk₀ hQ ℓ hq1 hq2 hq3 hq4
    refine (hexp.mul hT).congr_deriv ?_; dsimp only [F', F, G]; ring
  have hFTC : ∀ {u v : ℝ}, u ≤ v →
      (∀ q ∈ Set.Ioo u v, q ≠ -Q₀ - k₀ ∧ q ≠ -Q₀ + k₀ ∧ q ≠ Q₀ - k₀ ∧ q ≠ Q₀ + k₀) →
      ∫ q in u..v, F' q = F v - F u := fun huv hne ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv hF_cont.continuousOn
      (fun q hq ↦ let ⟨h1, h2, h3, h4⟩ := hne q hq; hderiv q h1 h2 h3 h4)
      hF'_int.intervalIntegrable
  have hInt_F' : ∫ q : ℝ, F' q = 0 := by
    rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hF'_supp,
      MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -(Q₀ + k₀) ≤ Q₀ + k₀)]
    have h1 := hFTC (by linarith : -Q₀ - k₀ ≤ -Q₀ + k₀) fun q hq ↦
      ⟨by linarith [hq.1], by linarith [hq.2], by linarith [hq.2], by linarith [hq.2]⟩
    have h2 := hFTC (by linarith : -Q₀ + k₀ ≤ Q₀ - k₀) fun q hq ↦
      ⟨by linarith [hq.1], by linarith [hq.1], by linarith [hq.2], by linarith [hq.2]⟩
    have h3 := hFTC (by linarith : Q₀ - k₀ ≤ Q₀ + k₀) fun q hq ↦
      ⟨by linarith [hq.1], by linarith [hq.1], by linarith [hq.1], by linarith [hq.2]⟩
    have hs1 := (intervalIntegral.integral_add_adjacent_intervals
      (hF'_int.intervalIntegrable (a := -Q₀ - k₀) (b := -Q₀ + k₀))
      (hF'_int.intervalIntegrable (a := -Q₀ + k₀) (b := Q₀ - k₀))).symm
    have hs2 := (intervalIntegral.integral_add_adjacent_intervals
      (hF'_int.intervalIntegrable (a := -Q₀ - k₀) (b := Q₀ - k₀))
      (hF'_int.intervalIntegrable (a := Q₀ - k₀) (b := Q₀ + k₀))).symm
    rw [show -(Q₀ + k₀) = -Q₀ - k₀ by ring, hs2, hs1, h1, h2, h3,
      hF_supp (-Q₀ - k₀) (by rw [abs_of_nonpos (by linarith)]; linarith),
      hF_supp (Q₀ + k₀) (by rw [abs_of_nonneg (by linarith)])]
    ring
  have hsum_eq : Complex.I * (x : ℂ) * (∫ q : ℝ, F q) + ∫ q : ℝ, G q = 0 := by
    have hadd := MeasureTheory.integral_add (hF_int.const_mul (Complex.I * (x : ℂ))) hG_int
    change ∫ q : ℝ, F' q = (∫ q : ℝ, Complex.I * (x : ℂ) * F q) + ∫ q : ℝ, G q at hadd
    rw [hInt_F', MeasureTheory.integral_const_mul] at hadd
    exact hadd.symm
  have hG_eq : ∫ q : ℝ, G q = -(Complex.I * (x : ℂ) * ∫ q : ℝ, F q) :=
    eq_neg_of_add_eq_zero_right hsum_eq
  change (Complex.I / Real.sqrt (2 * Real.pi)) * ∫ q : ℝ, G q =
    (x : ℂ) * (disentangledWannier1D a k₀ N (x - (ℓ : ℝ) * reducedSpacing1D a N) : ℂ)
  rw [hG_eq, show (Complex.I / (Real.sqrt (2 * Real.pi) : ℂ)) *
        (-(Complex.I * (x : ℂ) * ∫ q : ℝ, F q)) =
      -(Complex.I ^ 2) * (x : ℂ) * ((1 / Real.sqrt (2 * Real.pi) : ℂ) * ∫ q : ℝ, F q) by ring,
    Complex.I_sq]
  simpa only [neg_neg, one_mul] using
    congrArg ((x : ℂ) * ·) (fourier_inv_translatedMomentumWannier1D ha hk₀ hQ ℓ x)

end MixingAndTranslatedDerivative

end Papers.arxiv_2603_14105
