module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Gadjev, "On the Constant and Extremal
   Function for Weighted Hardy Inequality in $L_p$", arXiv:2606.09067,
   https://arxiv.org/abs/2606.09067. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Order.IntermediateValue

/-!
# Definitions and Parameters for Weighted Hardy Inequalities on Finite Intervals

Core definitions, parameters, extremal functions, and eigenfrequency existence/uniqueness for
Ivan Gadjev, *On the Constant and Extremal Function for Weighted Hardy Inequality in $L_p$*
(`arXiv:2606.09067`).

## Main declarations

- `Papers.arxiv_2606_09067.hardyAvg`: the Hardy averaging operator
  $x \mapsto \frac{1}{x} \int_a^x f(t)\,dt$.
- `Papers.arxiv_2606_09067.hardyLHS`, `Papers.arxiv_2606_09067.hardyRHS`: the weighted $L^p$
  integrals $\int_a^b (\frac{1}{x}\int_a^x f(t)\,dt)^p x^\epsilon\,dx$ and
  $\int_a^b f(x)^p x^\epsilon\,dx$.
- `Papers.arxiv_2606_09067.IsAdmissibleHardy`: admissibility predicate for nonnegative
  measurable functions with finite weighted $L^p$ norm on $(a, b)$.
- `Papers.arxiv_2606_09067.hardyBestConst`: the sharp constant $d(a, b, p, \epsilon)$.
- `Papers.arxiv_2606_09067.betaParam`, `Papers.arxiv_2606_09067.thresholdRatio`:
  $\beta = \frac{p}{p - 1 - \epsilon}$ and $b_0 = \exp(\sqrt{2}\pi\beta(p - 1))$.
- `Papers.arxiv_2606_09067.IsEigenFreq`, `Papers.arxiv_2606_09067.eigenFreq`: the unique
  solution $\alpha \in (\frac{\pi}{2\ln(b/a)}, \frac{\pi}{\ln(b/a)})$ of
  $\tan(\alpha\ln(b/a)) + \alpha\beta = 0$.
- `Papers.arxiv_2606_09067.extremalFun`, `Papers.arxiv_2606_09067.extremalFunL2`: the almost
  extremal function $f^*(x)$ and exact $L^2$ extremal function $f_{a,b}(x)$.
- `Papers.arxiv_2606_09067.lowerRateConst`, `Papers.arxiv_2606_09067.upperRateConst`,
  `Papers.arxiv_2606_09067.corLowerConst`, `Papers.arxiv_2606_09067.corUpperConst`: the
  explicit rate constants $c_1, c_2, C_1, C_2$.
- `Papers.arxiv_2606_09067.etaParam`, `Papers.arxiv_2606_09067.upperTestFun`: the parameter
  $\eta$ and auxiliary weight $g(x)$ used for the upper bound.

## Source correspondence

- `\eqref{wLp}`, abstract: `hardyAvg`, `hardyLHS`, `hardyRHS`, `IsAdmissibleHardy`,
  `hardyBestConst`.
- Theorem 1.1: `extremalFunL2`.
- Theorem 1.2: `betaParam`, `thresholdRatio`,
  `IsEigenFreq`, `eigenFreq`, `extremalFun`.
- Remark 1.3: `lowerRateConst`, `upperRateConst`.
- Corollary 1.4: `corLowerConst`, `corUpperConst`.
- Section 2: `etaParam`, `upperTestFun`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2606_09067

open MeasureTheory Set Real

@[expose] public section

/-- The Hardy averaging operator $x \mapsto \frac{1}{x} \int_a^x f(t)\,dt$ on $(a, x)$. -/
noncomputable def hardyAvg (a x : ℝ) (f : ℝ → ℝ) : ℝ :=
  (1 / x) * ∫ t in Ioo a x, f t

theorem hardyAvg_def (a x : ℝ) (f : ℝ → ℝ) :
    hardyAvg a x f = (1 / x) * ∫ t in Ioo a x, f t := rfl

/-- Left-hand side $\int_a^b (\frac{1}{x} \int_a^x f(t)\,dt)^p x^\epsilon\,dx$ of the weighted
Hardy inequality on $(a, b)$. -/
noncomputable def hardyLHS (a b p ε : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ x in Ioo a b, (hardyAvg a x f) ^ p * x ^ ε

theorem hardyLHS_def (a b p ε : ℝ) (f : ℝ → ℝ) :
    hardyLHS a b p ε f = ∫ x in Ioo a b, (hardyAvg a x f) ^ p * x ^ ε := rfl

/-- Right-hand side weighted $L^p$ integral $\int_a^b f(x)^p x^\epsilon\,dx$ on $(a, b)$. -/
noncomputable def hardyRHS (a b p ε : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ x in Ioo a b, f x ^ p * x ^ ε

theorem hardyRHS_def (a b p ε : ℝ) (f : ℝ → ℝ) :
    hardyRHS a b p ε f = ∫ x in Ioo a b, f x ^ p * x ^ ε := rfl

/-- Admissibility condition for test functions in the weighted Hardy inequality on $(a, b)$:
`f` is a.e. strongly measurable on $(a, b)$, nonnegative on $(a, b)$, and $f(x)^p x^\epsilon$ is
Lebesgue integrable on $(a, b)$. -/
def IsAdmissibleHardy (a b p ε : ℝ) (f : ℝ → ℝ) : Prop :=
  AEStronglyMeasurable f (volume.restrict (Ioo a b)) ∧
    (∀ x ∈ Ioo a b, 0 ≤ f x) ∧
    IntegrableOn (fun x => f x ^ p * x ^ ε) (Ioo a b)

theorem isAdmissibleHardy_iff (a b p ε : ℝ) (f : ℝ → ℝ) :
    IsAdmissibleHardy a b p ε f ↔
      AEStronglyMeasurable f (volume.restrict (Ioo a b)) ∧
        (∀ x ∈ Ioo a b, 0 ≤ f x) ∧
        IntegrableOn (fun x => f x ^ p * x ^ ε) (Ioo a b) := Iff.rfl

/-- The sharp (smallest nonnegative) constant $d(a, b, p, \epsilon)$ such that
$\int_a^b (\frac{1}{x} \int_a^x f(t)\,dt)^p x^\epsilon\,dx \le
d(a, b, p, \epsilon) \int_a^b f(x)^p x^\epsilon\,dx$ holds for all admissible functions $f$. -/
noncomputable def hardyBestConst (a b p ε : ℝ) : ℝ :=
  sInf {C : ℝ | 0 ≤ C ∧ ∀ f : ℝ → ℝ, IsAdmissibleHardy a b p ε f →
    hardyLHS a b p ε f ≤ C * hardyRHS a b p ε f}

theorem hardyBestConst_def (a b p ε : ℝ) :
    hardyBestConst a b p ε =
      sInf {C : ℝ | 0 ≤ C ∧ ∀ f : ℝ → ℝ, IsAdmissibleHardy a b p ε f →
        hardyLHS a b p ε f ≤ C * hardyRHS a b p ε f} := rfl

/-- Exponent ratio parameter $\beta = \frac{p}{p - 1 - \epsilon}$. -/
noncomputable def betaParam (p ε : ℝ) : ℝ :=
  p / (p - 1 - ε)

theorem betaParam_def (p ε : ℝ) : betaParam p ε = p / (p - 1 - ε) := rfl

lemma betaParam_pos {p ε : ℝ} (hp : 1 < p) (hε : ε < p - 1) : 0 < betaParam p ε := by
  rw [betaParam_def]
  exact div_pos (by linarith) (by linarith)

lemma inv_betaParam {p ε : ℝ} (hp : p ≠ 0) : (betaParam p ε)⁻¹ = 1 - (1 + ε) / p := by
  rw [betaParam_def, inv_div]
  field_simp
  ring

/-- Threshold ratio $b_0 = \exp(\sqrt{2}\,\pi\,\beta\,(p - 1))$. -/
noncomputable def thresholdRatio (p ε : ℝ) : ℝ :=
  Real.exp (Real.sqrt 2 * Real.pi * betaParam p ε * (p - 1))

theorem thresholdRatio_def (p ε : ℝ) :
    thresholdRatio p ε = Real.exp (Real.sqrt 2 * Real.pi * betaParam p ε * (p - 1)) := rfl

lemma thresholdRatio_pos (p ε : ℝ) : 0 < thresholdRatio p ε := by
  rw [thresholdRatio_def]
  exact Real.exp_pos _

/-- Predicate specifying that $\alpha$ lies in $(\frac{\pi}{2\ln(b/a)}, \frac{\pi}{\ln(b/a)})$
and solves $\tan(\alpha\ln(b/a)) + \frac{\alpha p}{p - 1 - \epsilon} = 0$. -/
def IsEigenFreq (a b p ε α : ℝ) : Prop :=
  α ∈ Ioo (Real.pi / (2 * Real.log (b / a))) (Real.pi / Real.log (b / a)) ∧
    Real.tan (α * Real.log (b / a)) + α * betaParam p ε = 0

theorem isEigenFreq_iff (a b p ε α : ℝ) :
    IsEigenFreq a b p ε α ↔
      α ∈ Ioo (Real.pi / (2 * Real.log (b / a))) (Real.pi / Real.log (b / a)) ∧
        Real.tan (α * Real.log (b / a)) + α * betaParam p ε = 0 := Iff.rfl

private lemma exists_unique_theta {L β : ℝ} (hL : 0 < L) (hβ : 0 < β) :
    ∃! θ ∈ Ioo (Real.pi / 2) Real.pi, Real.tan θ + (β / L) * θ = 0 := by
  let φ : ℝ → ℝ := fun θ => Real.sin θ + (β / L) * θ * Real.cos θ
  have hcont : Continuous φ :=
    Real.continuous_sin.add ((continuous_const.mul continuous_id).mul Real.continuous_cos)
  have hpi2 : φ (Real.pi / 2) = 1 := by
    simp [φ, Real.sin_pi_div_two, Real.cos_pi_div_two]
  have hpi : φ Real.pi = -(β / L) * Real.pi := by
    simp [φ, Real.sin_pi, Real.cos_pi]
  have hpi_neg : φ Real.pi < 0 := by
    rw [hpi]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (div_pos hβ hL)) Real.pi_pos
  have hex : ∃ θ ∈ Ioo (Real.pi / 2) Real.pi, φ θ = 0 := by
    have hmem : (0 : ℝ) ∈ Ioo (φ Real.pi) (φ (Real.pi / 2)) := ⟨hpi_neg, by linarith⟩
    have hsub := intermediate_value_Ioo' (by linarith [Real.pi_pos]) hcont.continuousOn hmem
    rcases hsub with ⟨θ, hθ, hφθ⟩
    exact ⟨θ, hθ, hφθ⟩
  have hstrict : StrictAntiOn φ (Icc (Real.pi / 2) Real.pi) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont.continuousOn fun θ hθ => ?_
    rw [interior_Icc] at hθ
    have hderiv : HasDerivAt φ
        (Real.cos θ + ((β / L) * 1 * Real.cos θ + (β / L) * θ * (-Real.sin θ))) θ := by
      have h1 : HasDerivAt (fun y : ℝ => (β / L) * y) ((β / L) * 1) θ :=
        (hasDerivAt_id θ).const_mul (β / L)
      have h2 := (Real.hasDerivAt_sin θ).add (h1.mul (Real.hasDerivAt_cos θ))
      exact h2
    rw [hderiv.deriv]
    have hlt3pi2 : θ < Real.pi + Real.pi / 2 := by linarith [Real.pi_pos, hθ.2]
    have hcos_neg : Real.cos θ < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hθ.1 hlt3pi2
    have hθ_pos : 0 < θ := lt_trans (half_pos Real.pi_pos) hθ.1
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ.2
    have h1 : (β / L) * 1 * Real.cos θ < 0 := by
      rw [mul_one]
      exact mul_neg_of_pos_of_neg (div_pos hβ hL) hcos_neg
    have h2 : (β / L) * θ * (-Real.sin θ) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos (div_pos hβ hL) hθ_pos) (neg_lt_zero.mpr hsin_pos)
    linarith
  rcases hex with ⟨θ₀, hθ₀, hφ₀⟩
  have hcos_ne : ∀ θ ∈ Ioo (Real.pi / 2) Real.pi, Real.cos θ ≠ 0 := fun θ hθ =>
    ne_of_lt (Real.cos_neg_of_pi_div_two_lt_of_lt hθ.1 (by linarith [Real.pi_pos, hθ.2]))
  have heq_iff : ∀ θ ∈ Ioo (Real.pi / 2) Real.pi,
      Real.tan θ + (β / L) * θ = 0 ↔ φ θ = 0 := by
    intro θ hθ
    rw [Real.tan_eq_sin_div_cos]
    have hc := hcos_ne θ hθ
    constructor
    · intro h
      have hmul : (Real.sin θ / Real.cos θ + (β / L) * θ) * Real.cos θ = 0 * Real.cos θ :=
        congrArg (· * Real.cos θ) h
      rw [zero_mul, add_mul, div_mul_cancel₀ _ hc] at hmul
      exact hmul
    · intro h
      have hdiv : (Real.sin θ + (β / L) * θ * Real.cos θ) / Real.cos θ = 0 / Real.cos θ :=
        congrArg (· / Real.cos θ) h
      rw [zero_div, add_div, mul_div_assoc, div_self hc, mul_one] at hdiv
      exact hdiv
  refine ⟨θ₀, ⟨hθ₀, (heq_iff θ₀ hθ₀).mpr hφ₀⟩, ?_⟩
  intro θ ⟨hθ, htan⟩
  have hφ : φ θ = 0 := (heq_iff θ hθ).mp htan
  exact hstrict.injOn (Ioo_subset_Icc_self hθ) (Ioo_subset_Icc_self hθ₀) (hφ.trans hφ₀.symm)

theorem exists_unique_eigenFreq {a b p ε : ℝ} (ha : 0 < a) (hab : a < b)
    (hp : 1 < p) (hε : ε < p - 1) : ∃! α, IsEigenFreq a b p ε α := by
  have hba : 1 < b / a := (one_lt_div ha).mpr hab
  have hL : 0 < Real.log (b / a) := Real.log_pos hba
  have hβ : 0 < betaParam p ε := betaParam_pos hp hε
  rcases exists_unique_theta hL hβ with ⟨θ₀, ⟨hθ₀, htan₀⟩, huniq⟩
  set L := Real.log (b / a)
  have hL_ne : L ≠ 0 := hL.ne'
  refine ⟨θ₀ / L, ?_, ?_⟩
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [div_lt_div_iff₀ (by positivity) hL]
      nlinarith [hθ₀.1]
    · exact div_lt_div_of_pos_right hθ₀.2 hL
    · have h1 : θ₀ / L * L = θ₀ := div_mul_cancel₀ θ₀ hL_ne
      have h2 : θ₀ / L * betaParam p ε = (betaParam p ε / L) * θ₀ := by ring
      rw [h1, h2]
      exact htan₀
  · intro α ⟨hα, htan⟩
    have hθ : α * L ∈ Ioo (Real.pi / 2) Real.pi := by
      refine ⟨?_, ?_⟩
      · have := (div_lt_iff₀ (by positivity : 0 < 2 * L)).mp hα.1
        linarith
      · exact (lt_div_iff₀ hL).mp hα.2
    have htan' : Real.tan (α * L) + (betaParam p ε / L) * (α * L) = 0 := by
      have : (betaParam p ε / L) * (α * L) = α * betaParam p ε := by
        rw [div_mul_eq_mul_div, mul_comm (betaParam p ε) (α * L), mul_right_comm,
          mul_div_cancel_right₀ _ hL_ne]
      rw [this]
      exact htan
    have heq := huniq (α * L) ⟨hθ, htan'⟩
    exact (eq_div_iff hL_ne).mpr heq

/-- The unique solution $\alpha \in (\frac{\pi}{2\ln(b/a)}, \frac{\pi}{\ln(b/a)})$ of
$\tan(\alpha\ln(b/a)) + \frac{\alpha p}{p - 1 - \epsilon} = 0$. -/
noncomputable def eigenFreq (a b p ε : ℝ) : ℝ :=
  if h : 0 < a ∧ a < b ∧ 1 < p ∧ ε < p - 1 then
    Classical.choose (exists_unique_eigenFreq h.1 h.2.1 h.2.2.1 h.2.2.2)
  else 0

lemma eigenFreq_spec {a b p ε : ℝ} (ha : 0 < a) (hab : a < b) (hp : 1 < p) (hε : ε < p - 1) :
    IsEigenFreq a b p ε (eigenFreq a b p ε) := by
  have h : 0 < a ∧ a < b ∧ 1 < p ∧ ε < p - 1 := ⟨ha, hab, hp, hε⟩
  rw [eigenFreq, dite_eq_left]
  · exact (Classical.choose_spec (exists_unique_eigenFreq ha hab hp hε)).1
  · exact h

lemma eigenFreq_eq_of_isEigenFreq {a b p ε α : ℝ} (ha : 0 < a) (hab : a < b)
    (hp : 1 < p) (hε : ε < p - 1) (hα : IsEigenFreq a b p ε α) :
    eigenFreq a b p ε = α := by
  have h : 0 < a ∧ a < b ∧ 1 < p ∧ ε < p - 1 := ⟨ha, hab, hp, hε⟩
  rw [eigenFreq, dite_eq_left]
  · exact ((Classical.choose_spec (exists_unique_eigenFreq ha hab hp hε)).2 α hα).symm
  · exact h

lemma eigenFreq_pos {a b p ε : ℝ} (ha : 0 < a) (hab : a < b) (hp : 1 < p) (hε : ε < p - 1) :
    0 < eigenFreq a b p ε := by
  have hspec := eigenFreq_spec ha hab hp hε
  have hL : 0 < Real.log (b / a) := Real.log_pos ((one_lt_div ha).mpr hab)
  exact lt_trans (div_pos Real.pi_pos (by positivity)) hspec.1.1

lemma eigenFreq_one_div {a b p ε : ℝ} (ha : 0 < a) (hab : a < b) (hp : 1 < p) (hε : ε < p - 1) :
    eigenFreq 1 (b / a) p ε = eigenFreq a b p ε := by
  apply eigenFreq_eq_of_isEigenFreq zero_lt_one ((one_lt_div ha).mpr hab) hp hε
  have hspec := eigenFreq_spec ha hab hp hε
  simpa [IsEigenFreq, div_one] using hspec

/-- The almost extremal function
$f^*(x) = x^{-(1+\epsilon)/p} \left(\frac{\alpha p}{p-1-\epsilon}\cos(\alpha\ln\frac{x}{a}) +
\sin(\alpha\ln\frac{x}{a})\right)$ from `\eqref{fun}`. -/
noncomputable def extremalFun (a b p ε x : ℝ) : ℝ :=
  x ^ (-(1 + ε) / p) *
    (eigenFreq a b p ε * betaParam p ε * Real.cos (eigenFreq a b p ε * Real.log (x / a)) +
      Real.sin (eigenFreq a b p ε * Real.log (x / a)))

theorem extremalFun_def (a b p ε x : ℝ) :
    extremalFun a b p ε x =
      x ^ (-(1 + ε) / p) *
        (eigenFreq a b p ε * betaParam p ε * Real.cos (eigenFreq a b p ε * Real.log (x / a)) +
          Real.sin (eigenFreq a b p ε * Real.log (x / a))) := rfl

/-- The exact $L^2$ extremal function
$f_{a,b}(x) = x^{-1/2}\left(2\alpha\cos(\alpha\ln\frac{x}{a}) + \sin(\alpha\ln\frac{x}{a})\right)$
from Theorem 1.1. -/
noncomputable def extremalFunL2 (a b x : ℝ) : ℝ :=
  x ^ (-(1 / 2 : ℝ)) *
    (2 * eigenFreq a b 2 0 * Real.cos (eigenFreq a b 2 0 * Real.log (x / a)) +
      Real.sin (eigenFreq a b 2 0 * Real.log (x / a)))

theorem extremalFunL2_def (a b x : ℝ) :
    extremalFunL2 a b x =
      x ^ (-(1 / 2 : ℝ)) *
        (2 * eigenFreq a b 2 0 * Real.cos (eigenFreq a b 2 0 * Real.log (x / a)) +
          Real.sin (eigenFreq a b 2 0 * Real.log (x / a))) := rfl

lemma extremalFun_two_zero (a b x : ℝ) : extremalFun a b 2 0 x = extremalFunL2 a b x := by
  rw [extremalFun_def, extremalFunL2_def, betaParam_def]
  norm_num [mul_comm]

/-- Lower-bound convergence-rate constant $c_1(p, \epsilon)$ from Remark 1.3. -/
noncomputable def lowerRateConst (p ε : ℝ) : ℝ :=
  if p ≤ 3 then
    Real.pi ^ 2 * betaParam p ε ^ 2 * (p - 7 / 8)
  else
    Real.pi ^ 2 * betaParam p ε ^ 2 * (2 * p ^ 2 - 4 * p + 1)

theorem lowerRateConst_def (p ε : ℝ) :
    lowerRateConst p ε =
      if p ≤ 3 then
        Real.pi ^ 2 * betaParam p ε ^ 2 * (p - 7 / 8)
      else
        Real.pi ^ 2 * betaParam p ε ^ 2 * (2 * p ^ 2 - 4 * p + 1) := rfl

lemma lowerRateConst_pos {p ε : ℝ} (hp : 2 ≤ p) (hε : ε < p - 1) : 0 < lowerRateConst p ε := by
  rw [lowerRateConst_def]
  have hβ : 0 < betaParam p ε := betaParam_pos (by linarith) hε
  split_ifs with hp3
  · have : 0 < p - 7 / 8 := by linarith
    positivity
  · have : 0 < 2 * p ^ 2 - 4 * p + 1 := by nlinarith
    positivity

/-- Auxiliary angle $\arctan\frac{1}{\sqrt{2(p-2)}}$ for $p > 2$, extended continuously by its
limit $\pi / 2$ at $p = 2$. -/
noncomputable def upperAngle (p : ℝ) : ℝ :=
  if p ≤ 2 then Real.pi / 2 else Real.arctan (1 / Real.sqrt (2 * (p - 2)))

theorem upperAngle_def (p : ℝ) :
    upperAngle p =
      if p ≤ 2 then Real.pi / 2 else Real.arctan (1 / Real.sqrt (2 * (p - 2))) := rfl

lemma upperAngle_of_two_lt {p : ℝ} (hp : 2 < p) :
    upperAngle p = Real.arctan (1 / Real.sqrt (2 * (p - 2))) := by
  rw [upperAngle_def, ite_eq_right_iff]
  intro hle
  linarith

lemma upperAngle_pos {p : ℝ} (hp : 2 ≤ p) : 0 < upperAngle p := by
  rw [upperAngle_def]
  split_ifs with hp2
  · exact half_pos Real.pi_pos
  · have hp' : 2 < p := lt_of_le_of_ne hp (fun h => hp2 (le_of_eq h.symm))
    rw [Real.arctan_pos]
    positivity

lemma upperAngle_le_pi_div_two (p : ℝ) : upperAngle p ≤ Real.pi / 2 := by
  rw [upperAngle_def]
  split_ifs
  · exact le_rfl
  · exact le_of_lt (Real.arctan_lt_pi_div_two _)

/-- Upper-bound convergence-rate constant $c_2(p, \epsilon)$ from Remark 1.3. -/
noncomputable def upperRateConst (p ε : ℝ) : ℝ :=
  ((p - 1) / 2) * (betaParam p ε * upperAngle p) ^ 2

theorem upperRateConst_def (p ε : ℝ) :
    upperRateConst p ε = ((p - 1) / 2) * (betaParam p ε * upperAngle p) ^ 2 := rfl

lemma upperRateConst_of_two_lt {p : ℝ} (hp : 2 < p) (ε : ℝ) :
    upperRateConst p ε =
      ((p - 1) / 2) * (betaParam p ε * Real.arctan (1 / Real.sqrt (2 * (p - 2)))) ^ 2 := by
  rw [upperRateConst_def, upperAngle_of_two_lt hp]

lemma upperRateConst_pos {p ε : ℝ} (hp : 2 ≤ p) (hε : ε < p - 1) : 0 < upperRateConst p ε := by
  rw [upperRateConst_def]
  have hβ : 0 < betaParam p ε := betaParam_pos (by linarith) hε
  have hang : 0 < upperAngle p := upperAngle_pos hp
  have hp1 : 0 < (p - 1) / 2 := by linarith
  positivity

/-- Lower-bound asymptotic constant $C_1(p, \epsilon)$ from Corollary 1.4. -/
noncomputable def corLowerConst (p ε : ℝ) : ℝ :=
  betaParam p ε ^ p * lowerRateConst p ε

theorem corLowerConst_def (p ε : ℝ) :
    corLowerConst p ε = betaParam p ε ^ p * lowerRateConst p ε := rfl

/-- Upper-bound asymptotic constant $C_2(p, \epsilon)$ from Corollary 1.4. -/
noncomputable def corUpperConst (p ε : ℝ) : ℝ :=
  (2 * Real.pi ^ 2 * (p - 1) ^ 2 * betaParam p ε ^ (p + 2) * upperAngle p ^ 2) /
    (4 * Real.pi ^ 2 * (p - 1) + upperAngle p ^ 2)

theorem corUpperConst_def (p ε : ℝ) :
    corUpperConst p ε =
      (2 * Real.pi ^ 2 * (p - 1) ^ 2 * betaParam p ε ^ (p + 2) * upperAngle p ^ 2) /
        (4 * Real.pi ^ 2 * (p - 1) + upperAngle p ^ 2) := rfl

lemma corUpperConst_of_two_lt {p : ℝ} (hp : 2 < p) (ε : ℝ) :
    corUpperConst p ε =
      (2 * Real.pi ^ 2 * (p - 1) ^ 2 * betaParam p ε ^ (p + 2) *
        (Real.arctan (1 / Real.sqrt (2 * (p - 2)))) ^ 2) /
        (4 * Real.pi ^ 2 * (p - 1) + (Real.arctan (1 / Real.sqrt (2 * (p - 2)))) ^ 2) := by
  rw [corUpperConst_def, upperAngle_of_two_lt hp]

/-- Frequency parameter $\eta = \frac{1}{\ln b} \arctan\frac{1}{\sqrt{2(p-2)}}$ from Section 2
and Lemma 2.1. -/
noncomputable def etaParam (b p : ℝ) : ℝ :=
  upperAngle p / Real.log b

theorem etaParam_def (b p : ℝ) : etaParam b p = upperAngle p / Real.log b := rfl

/-- Auxiliary weight function $g(x) = x^{-(1+\epsilon)/(pq)} (\cos(\eta \ln x))^{1/q}$ from
Section 2 and Lemma 2.1. -/
noncomputable def upperTestFun (b p ε x : ℝ) : ℝ :=
  x ^ (-(1 + ε) / (p * (p / (p - 1)))) *
    (Real.cos (etaParam b p * Real.log x)) ^ ((p - 1) / p)

theorem upperTestFun_def (b p ε x : ℝ) :
    upperTestFun b p ε x =
      x ^ (-(1 + ε) / (p * (p / (p - 1)))) *
        (Real.cos (etaParam b p * Real.log x)) ^ ((p - 1) / p) := rfl

end

end Papers.arxiv_2606_09067
