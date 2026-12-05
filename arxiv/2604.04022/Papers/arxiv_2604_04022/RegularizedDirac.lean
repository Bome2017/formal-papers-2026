module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashkan Javaherian, "A
   Reciprocity-Law-Compliant Photoacoustic Forward-Adjoint Operator", arXiv:2604.04022,
   https://arxiv.org/abs/2604.04022. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Regularized Spatial and Temporal Dirac Distributions (`arXiv:2604.04022`)

Formalizes the regularized spatial Dirac distribution $\delta_b(\bx - \bx')$ and the regularized
temporal Dirac pulse $\delta_q(t)$ used in Ashkan Javaherian,
*A Reciprocity-Law-Compliant Photoacoustic Forward-Adjoint Operator* (`arXiv:2604.04022v1`),
together with the thresholded discrete spatial Dirac kernel $\bar{\delta}_{b,\varepsilon}$.

## Main declarations

- `Papers.arxiv_2604_04022.regDiracSpace`: band-limited separable $\mathrm{sinc}$ spatial
  Dirac approximation
  $\delta_b(\bx - \bx') = \prod_{\zeta=1}^d \frac{1}{b}\mathrm{sinc}(\pi(x^\zeta - x'^\zeta)/b)$.
- `Papers.arxiv_2604_04022.regDiracSpace_symm`, `regDiracSpace_self`, `regDiracSpace_pos`,
  `abs_regDiracSpace_le`, `regDiracSpace_eq_zero_of_coord_mul`: symmetry, peak normalization,
  main-lobe positivity, uniform bound, and grid-node zeros.
- `Papers.arxiv_2604_04022.threshRegDiracSpace`, `threshRegDiracSpace_symm`: thresholded
  discrete spatial kernel setting values $\le \varepsilon$ to zero while preserving symmetry.
- `Papers.arxiv_2604_04022.regDiracTime`: boxcar temporal Dirac approximation
  $\delta_q(t) = (2q)^{-1} \mathbf{1}_{[-q,q]}(t)$.
- `Papers.arxiv_2604_04022.integral_regDiracTime`, `integral_regDiracTime_mul_deriv`:
  unit-mass normalization and exact pairing with derivatives via the Fundamental Theorem of
  Calculus.

## Source correspondence

- `main.tex`, Section 3 (`\label{eq:delta-regularized}`,
  lines 211–222): `regDiracSpace`.
- `main.tex`, Section 3.1 (`\label{eq:dirac-t}`, lines 286–293):
  `regDiracTime`.
- `main.tex`, Section 3.5 & Section 4
  (`\label{eq:forward-reception-dis}`,
  lines 518–536, 582, 611, 622): `threshRegDiracSpace`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_04022

/-! ### Regularized Spatial Dirac Distribution -/

/-- Band-limited separable spatial Dirac approximation on $\mathbb{R}^d$ with bandwidth $b > 0$:
$$\delta_b(\bx - \bx') = \prod_{\zeta=1}^d \frac{1}{b}
\mathrm{sinc}\!\left(\frac{\pi (x^\zeta - x'^\zeta)}{b}\right).$$
Uses `Real.sinc` (`\mathrm{sinc}(z) = \sin(z)/z` for `z ≠ 0` and `\mathrm{sinc}(0) = 1`). -/
noncomputable def regDiracSpace {d : ℕ} (b : ℝ) (x x' : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ ζ : Fin d, (1 / b) * Real.sinc (Real.pi * (x ζ - x' ζ) / b)

/-- Unfolding lemma for `regDiracSpace`. -/
theorem regDiracSpace_def {d : ℕ} (b : ℝ) (x x' : EuclideanSpace ℝ (Fin d)) :
    regDiracSpace b x x' = ∏ ζ : Fin d, (1 / b) * Real.sinc (Real.pi * (x ζ - x' ζ) / b) :=
  rfl

/-- Symmetry of the regularized spatial Dirac distribution:
$\delta_b(\bx - \bx') = \delta_b(\bx' - \bx)$. -/
theorem regDiracSpace_symm {d : ℕ} (b : ℝ) (x x' : EuclideanSpace ℝ (Fin d)) :
    regDiracSpace b x x' = regDiracSpace b x' x := by
  simp only [regDiracSpace_def]
  refine Finset.prod_congr rfl fun ζ _ ↦ ?_
  have harg : Real.pi * (x ζ - x' ζ) / b = -(Real.pi * (x' ζ - x ζ) / b) := by ring
  rw [harg, Real.sinc_neg]

/-- Peak value at coinciding points: $\delta_b(\bx - \bx) = b^{-d}$ for $b \neq 0$. -/
@[simp]
theorem regDiracSpace_self {d : ℕ} (b : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    regDiracSpace b x x = (1 / b) ^ d := by
  simp [regDiracSpace_def]

/-- Positivity of $\delta_b(\bx - \bx')$ inside the main lobe $|x^\zeta - x'^\zeta| < b$ for
$b > 0$. -/
theorem regDiracSpace_pos {d : ℕ} {b : ℝ} (hb : 0 < b) {x x' : EuclideanSpace ℝ (Fin d)}
    (hcoord : ∀ ζ : Fin d, |x ζ - x' ζ| < b) :
    0 < regDiracSpace b x x' := by
  rw [regDiracSpace_def]
  refine Finset.prod_pos fun ζ _ ↦ mul_pos (one_div_pos.mpr hb) (Real.sinc_pos ?_)
  have h1 : |Real.pi * (x ζ - x' ζ) / b| = Real.pi * |x ζ - x' ζ| / b := by
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hb]
  rw [h1, div_lt_iff₀ hb]
  exact mul_lt_mul_of_pos_left (hcoord ζ) Real.pi_pos

/-- Uniform upper bound $|\delta_b(\bx - \bx')| \le b^{-d}$ for $b > 0$. -/
theorem abs_regDiracSpace_le {d : ℕ} {b : ℝ} (hb : 0 < b) (x x' : EuclideanSpace ℝ (Fin d)) :
    |regDiracSpace b x x'| ≤ (1 / b) ^ d := by
  rw [regDiracSpace_def, Finset.abs_prod]
  have hterm : ∀ ζ : Fin d,
      |(1 / b) * Real.sinc (Real.pi * (x ζ - x' ζ) / b)| ≤ 1 / b := by
    intro ζ
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hb)]
    have hsinc : |Real.sinc (Real.pi * (x ζ - x' ζ) / b)| ≤ 1 := by
      rw [abs_le]
      refine ⟨?_, Real.sinc_le_one _⟩
      have h := Real.neg_one_le_sinc (Real.pi * (x ζ - x' ζ) / b)
      linarith
    nlinarith [one_div_pos.mpr hb]
  calc
    ∏ ζ : Fin d, |(1 / b) * Real.sinc (Real.pi * (x ζ - x' ζ) / b)|
      ≤ ∏ _ζ : Fin d, (1 / b) := by
        induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact mul_le_mul (hterm a) ih (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
            (le_of_lt (one_div_pos.mpr hb))
    _ = (1 / b) ^ d := by simp

/-- Vanishing of $\delta_b(\bx - \bx')$ whenever some coordinate difference is a nonzero integer
multiple of the bandwidth $b > 0$. -/
theorem regDiracSpace_eq_zero_of_coord_mul {d : ℕ} {b : ℝ} (hb : 0 < b)
    {x x' : EuclideanSpace ℝ (Fin d)} (ζ : Fin d) {k : ℤ} (hk : k ≠ 0)
    (hcoord : x ζ - x' ζ = k * b) :
    regDiracSpace b x x' = 0 := by
  rw [regDiracSpace_def]
  refine Finset.prod_eq_zero (Finset.mem_univ ζ) ?_
  have hbne : b ≠ 0 := hb.ne'
  have harg : Real.pi * (x ζ - x' ζ) / b = (k : ℝ) * Real.pi := by
    rw [hcoord]
    field_simp [hbne]
  have harg_ne : (k : ℝ) * Real.pi ≠ 0 :=
    mul_ne_zero (Int.cast_ne_zero.mpr hk) Real.pi_ne_zero
  rw [harg, Real.sinc_of_ne_zero harg_ne, Real.sin_int_mul_pi, zero_div, mul_zero]

/-! ### Thresholded Discrete Spatial Dirac Kernel -/

/-- Thresholded spatial Dirac kernel $\bar{\delta}_{b,\varepsilon}(\bx - \bx')$ obtained by
zeroing entries with $\delta_b(\bx - \bx') \le \varepsilon$ to confine support to the effective
neighborhood around receiver nodes. -/
noncomputable def threshRegDiracSpace {d : ℕ} (b ε : ℝ)
    (x x' : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if ε < regDiracSpace b x x' then regDiracSpace b x x' else 0

/-- Unfolding lemma for `threshRegDiracSpace`. -/
theorem threshRegDiracSpace_def {d : ℕ} (b ε : ℝ) (x x' : EuclideanSpace ℝ (Fin d)) :
    threshRegDiracSpace b ε x x' =
      if ε < regDiracSpace b x x' then regDiracSpace b x x' else 0 :=
  rfl

/-- Symmetry of the thresholded spatial Dirac kernel:
$\bar{\delta}_{b,\varepsilon}(\bx - \bx') = \bar{\delta}_{b,\varepsilon}(\bx' - \bx)$.
This ensures exact transpose symmetry between discrete reception and discrete emission. -/
theorem threshRegDiracSpace_symm {d : ℕ} (b ε : ℝ) (x x' : EuclideanSpace ℝ (Fin d)) :
    threshRegDiracSpace b ε x x' = threshRegDiracSpace b ε x' x := by
  simp only [threshRegDiracSpace_def, regDiracSpace_symm b x x']

/-- Nonnegativity of `threshRegDiracSpace` whenever the cutoff threshold $\varepsilon \ge 0$. -/
theorem threshRegDiracSpace_nonneg {d : ℕ} (b : ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (x x' : EuclideanSpace ℝ (Fin d)) :
    0 ≤ threshRegDiracSpace b ε x x' := by
  rw [threshRegDiracSpace_def]
  split_ifs with h
  · linarith
  · exact le_rfl

/-- Values at or below $\varepsilon$ are nulled by `threshRegDiracSpace`. -/
theorem threshRegDiracSpace_eq_zero_of_le {d : ℕ} (b ε : ℝ)
    {x x' : EuclideanSpace ℝ (Fin d)} (hle : regDiracSpace b x x' ≤ ε) :
    threshRegDiracSpace b ε x x' = 0 := by
  rw [threshRegDiracSpace_def, ite_eq_right_iff]
  intro hlt
  linarith

/-! ### Regularized Temporal Dirac Distribution -/

/-- Boxcar regularized temporal Dirac distribution $\delta_q(t)$ of half-width $q > 0$:
$$\delta_q(t) = \begin{cases} \dfrac{1}{2q}, & |t| \le q, \\ 0, & \text{otherwise.} \end{cases}$$ -/
noncomputable def regDiracTime (q t : ℝ) : ℝ :=
  if |t| ≤ q then 1 / (2 * q) else 0

/-- Unfolding lemma for `regDiracTime`. -/
theorem regDiracTime_def (q t : ℝ) :
    regDiracTime q t = if |t| ≤ q then 1 / (2 * q) else 0 :=
  rfl

/-- Even symmetry of the temporal Dirac pulse: $\delta_q(-t) = \delta_q(t)$. -/
@[simp]
theorem regDiracTime_neg (q t : ℝ) : regDiracTime q (-t) = regDiracTime q t := by
  simp [regDiracTime_def, abs_neg]

/-- Evaluation of $\delta_q(t)$ inside $[-q, q]$. -/
theorem regDiracTime_eq_of_abs_le {q t : ℝ} (ht : |t| ≤ q) :
    regDiracTime q t = 1 / (2 * q) := by
  rw [regDiracTime_def, ite_eq_left_iff]
  intro hnot
  exact False.elim (hnot ht)

/-- Vanishing of $\delta_q(t)$ outside $[-q, q]$. -/
theorem regDiracTime_eq_zero_of_gt {q t : ℝ} (ht : q < |t|) :
    regDiracTime q t = 0 := by
  rw [regDiracTime_def, ite_eq_right_iff]
  intro hle
  linarith

/-- Nonnegativity of $\delta_q(t)$ for $q > 0$. -/
theorem regDiracTime_nonneg {q : ℝ} (hq : 0 < q) (t : ℝ) : 0 ≤ regDiracTime q t := by
  rw [regDiracTime_def]
  split_ifs
  · positivity
  · exact le_rfl

/-- Pointwise upper bound $\delta_q(t) \le \frac{1}{2q}$ for $q > 0$. -/
theorem regDiracTime_le {q : ℝ} (hq : 0 < q) (t : ℝ) : regDiracTime q t ≤ 1 / (2 * q) := by
  rw [regDiracTime_def]
  split_ifs
  · exact le_rfl
  · positivity

/-- Unit-mass normalization of the regularized temporal Dirac distribution on $[-q, q]$ for $q > 0$:
$$\int_{-q}^q \delta_q(t)\,dt = 1.$$ -/
theorem integral_regDiracTime {q : ℝ} (hq : 0 < q) :
    ∫ t in (-q)..q, regDiracTime q t = 1 := by
  have hcongr : Set.EqOn (regDiracTime q) (fun _ ↦ 1 / (2 * q)) (Set.uIcc (-q) q) := by
    intro t ht
    rw [Set.uIcc_of_le (by linarith)] at ht
    exact regDiracTime_eq_of_abs_le (abs_le.mpr ht)
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]
  have hqne : q ≠ 0 := hq.ne'
  field_simp [hqne]
  ring

/-- Exact pairing of $\delta_q(t)$ with the derivative $g'(t)$ of any $C^1$ function $g$ on
$[-q, q]$:
$$\int_{-q}^q \delta_q(t)\,g'(t)\,dt = \frac{g(q) - g(-q)}{2q}.$$ -/
theorem integral_regDiracTime_mul_deriv {q : ℝ} (hq : 0 < q) {g g' : ℝ → ℝ}
    (hderiv : ∀ t ∈ Set.uIcc (-q) q, HasDerivAt g (g' t) t)
    (hint : IntervalIntegrable g' MeasureTheory.volume (-q) q) :
    ∫ t in (-q)..q, regDiracTime q t * g' t = (g q - g (-q)) / (2 * q) := by
  have hcongr : Set.EqOn (fun t ↦ regDiracTime q t * g' t)
      (fun t ↦ (1 / (2 * q)) * g' t) (Set.uIcc (-q) q) := by
    intro t ht
    dsimp only
    rw [Set.uIcc_of_le (by linarith)] at ht
    rw [regDiracTime_eq_of_abs_le (abs_le.mpr ht)]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- When $g(-q) = 0$ and $g(q) = 0$, the integral $\int_{-q}^q \delta_q(t)\,g'(t)\,dt$ vanishes. -/
theorem integral_regDiracTime_mul_deriv_compact {q : ℝ} (hq : 0 < q) {g g' : ℝ → ℝ}
    (hderiv : ∀ t ∈ Set.uIcc (-q) q, HasDerivAt g (g' t) t)
    (hint : IntervalIntegrable g' MeasureTheory.volume (-q) q)
    (hneg : g (-q) = 0) (hpos : g q = 0) :
    ∫ t in (-q)..q, regDiracTime q t * g' t = 0 := by
  rw [integral_regDiracTime_mul_deriv hq hderiv hint, hpos, hneg]
  ring

end Papers.arxiv_2604_04022
