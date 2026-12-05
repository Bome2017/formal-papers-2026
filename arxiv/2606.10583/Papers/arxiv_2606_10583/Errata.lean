module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ishak Abassi, Nassim Ali Bouazzouni, Farah
   Ibelaiden, Nadir Farhi, "NOVA: Symbolic Regression Discovery of Interpretable Car-Following
   and Lane-Change Models with Driver Heterogeneity", arXiv:2606.10583 (v1),
   https://arxiv.org/abs/2606.10583v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_10583.Stability

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Linearization of the Rank-4 Law and Counterexample to the Period-39s Cutoff

Formalizes the discrepancy in the proof sketch of Proposition 1 (`\label{sec:wave}`, lines
1243–1269) of Abassi, Bouazzouni, Ibelaiden, and Farhi (`arXiv:2606.10583v1`).

In the Rank-4 law $a = \beta_0 + \beta_1 \tanh(\Delta v) + \beta_2 (\mathrm{gap} / v)$,
differentiating $\mathrm{THW} = \mathrm{gap} / v$ at equilibrium $(v^*, g^*)$ with
$g^* = v^* \mathrm{THW}^*$ yields both a spacing term
$\frac{\beta_2}{v^*} \delta g_n = c_2 \, \delta g_n$
and an ego-velocity damping term $-\frac{\beta_2 g^*}{(v^*)^2} \delta v_n = -d \, \delta v_n$
where $d = c_2 \mathrm{THW}^* = -\beta_0 / v^*$ (verified in `hasDerivAt_rank4Accel_egoVel`).
Omitting $-d \, \delta v_n$ in Eq. produces the simplified transfer
function $H(s) = (c_1 s + c_2) / (s^2 + c_1 s + c_2)$ with string-instability threshold
$T > T_c \approx 39$ s.
Including the exact velocity-headway derivative shifts the transfer function to
$$H_{\mathrm{exact}}(s) = \frac{c_1 s + c_2}{s^2 + (c_1 + d) s + c_2},$$
which is string-stable at frequency $\omega \in \mathbb{R}$ if and only if
$\omega^2 + d(2 c_1 + d) \ge 2 c_2$. At the paper's fitted parameters
$(\beta_0, \beta_1, \beta_2, v^*) = (-0.468, 1.266, 0.194, 15)$, we have
$d = 0.0312$ and $d(2 c_1 + d) = 0.07997184 > 2 c_2 \approx 0.02587$, so
$\|H_{\mathrm{exact}}(i\omega)\| \le 1$ holds unconditionally for every frequency
$\omega \in \mathbb{R}$ and every perturbation period $T > 0$ (including $T = 90$ s).

## Main declarations

- `velocityHeadwayDamping`: ego-velocity damping coefficient $d = -\beta_0 / v^*$ arising from
  $\partial(\mathrm{gap}/v)/\partial v$ at equilibrium.
- `exactRank4StateMatrix`, `exactLinearizedTransfer`: exact linearized planar state matrix and
  Newell–Bando transfer function.
- `exactLinearized_locally_asymptotically_stable`: local asymptotic stability of the exact
  linearization for all $c_1 > 0, c_2 > 0, d \ge 0$.
- `norm_exactLinearizedTransfer_le_one_iff`: sharp frequency threshold
  $\|H_{\mathrm{exact}}(i\omega)\| \le 1 \iff 2 c_2 \le \omega^2 + d(2 c_1 + d)$.
- `erratum_exact_linearization_unconditionally_string_stable`: compiling counterexample at the
  paper's parameters $(\beta_0, \beta_1, \beta_2, v^*) = (-0.468, 1.266, 0.194, 15)$ showing
  unconditional string stability across all frequencies and periods (in particular $T = 90$ s).

## Source correspondence

- `main.tex` (v1), Section 4.10, Proposition 1
  (lines 1236–1269) and Eq. (`\label{eq:rank4}`, line 463).

## Formalization Notes

Documents and resolves the omitted $\partial(\mathrm{gap}/v)/\partial v$ linearization term in
Proposition 1 (`README.md#formalization-notes` Item 1).
-/

public section

noncomputable section

namespace Papers.arxiv_2606_10583

/-- Ego-velocity headway damping coefficient $d = -\beta_0 / v^*$ arising from
$-\frac{\partial}{\partial v}\left(\beta_2 \frac{g}{v}\right)\big|_{g = v^* \mathrm{THW}^*}$
at equilibrium, guarded by $v^* \ne 0$. -/
def velocityHeadwayDamping (β₀ vStar : ℝ) : ℝ := -β₀ / vStar

/-- Evaluation formula for `velocityHeadwayDamping`. -/
@[simp] lemma velocityHeadwayDamping_apply (β₀ vStar : ℝ) :
    velocityHeadwayDamping β₀ vStar = -β₀ / vStar := by
  unfold velocityHeadwayDamping; rfl

/-- At equilibrium $g^* = v^* \mathrm{THW}^*$ with $\beta_2 \ne 0$ and $v^* \ne 0$, the extra
ego-velocity term $\beta_2 g^* / (v^*)^2$ equals `velocityHeadwayDamping β₀ vStar`. -/
theorem beta2_mul_eqGap_div_sq_eq {β₀ β₂ vStar : ℝ} (hβ₂ : β₂ ≠ 0) (hv : vStar ≠ 0) :
    β₂ * (vStar * equilibriumTHW β₀ β₂) / vStar ^ 2 = velocityHeadwayDamping β₀ vStar := by
  rw [equilibriumTHW_apply, velocityHeadwayDamping_apply]
  field_simp [hβ₂, hv]

/-- Exact linearized planar state matrix `[[0, -1], [c₂, -(c₁ + d)]]` including the
ego-velocity headway damping $d$. -/
def exactRank4StateMatrix (c₁ c₂ d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => -1
    | 1, 0 => c₂
    | 1, 1 => -(c₁ + d)

/-- Local asymptotic stability still holds for the exact linearization whenever
$c_1 > 0$, $c_2 > 0$, and $d \ge 0$. -/
theorem exactLinearized_locally_asymptotically_stable {c₁ c₂ d : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hd : 0 ≤ d) :
    (∀ μ : ℂ, μ ^ 2 + ((c₁ + d : ℝ) : ℂ) * μ + (c₂ : ℂ) = 0 → μ.re < 0) ∧
      (∀ μ : ℂ, ((exactRank4StateMatrix c₁ c₂ d).map Complex.ofReal).charpoly.eval μ = 0 →
        μ.re < 0) := by
  have hcd : 0 < c₁ + d := by linarith
  refine ⟨(ODE.forall_re_neg_of_quadratic_iff (c₁ + d) c₂).mpr ⟨hcd, hc₂⟩, ?_⟩
  rw [ODE.forall_re_neg_of_charpoly_finTwo_iff]
  have htr : (exactRank4StateMatrix c₁ c₂ d).trace = -(c₁ + d) := by
    simp [Matrix.trace_fin_two, exactRank4StateMatrix]
  have hdet : (exactRank4StateMatrix c₁ c₂ d).det = c₂ := by
    simp [Matrix.det_fin_two, exactRank4StateMatrix]
  rw [htr, hdet]
  exact ⟨neg_lt_zero.mpr hcd, hc₂⟩

/-- Exact Newell–Bando transfer function including ego-velocity headway damping $d$:
$H_{\mathrm{exact}}(s) = (c_1 s + c_2) / (s^2 + (c_1 + d) s + c_2)$. -/
def exactLinearizedTransfer (c₁ c₂ d : ℝ) (s : ℂ) : ℂ :=
  ((c₁ : ℂ) * s + (c₂ : ℂ)) / (s ^ 2 + ((c₁ + d : ℝ) : ℂ) * s + (c₂ : ℂ))

/-- Evaluation formula for `exactLinearizedTransfer`. -/
lemma exactLinearizedTransfer_apply (c₁ c₂ d : ℝ) (s : ℂ) :
    exactLinearizedTransfer c₁ c₂ d s =
      ((c₁ : ℂ) * s + (c₂ : ℂ)) / (s ^ 2 + ((c₁ + d : ℝ) : ℂ) * s + (c₂ : ℂ)) := by
  unfold exactLinearizedTransfer; rfl

/-- Exact squared-modulus identity along $s = i\omega$ for `exactLinearizedTransfer`:
$\|H_{\mathrm{exact}}(i\omega)\|^2 =
(c_2^2 + c_1^2 \omega^2) / ((c_2 - \omega^2)^2 + (c_1 + d)^2 \omega^2)$. -/
theorem normSq_exactLinearizedTransfer_I_mul (c₁ c₂ d ω : ℝ) :
    ‖exactLinearizedTransfer c₁ c₂ d (Complex.I * (ω : ℂ))‖ ^ 2 =
      (c₂ ^ 2 + c₁ ^ 2 * ω ^ 2) / ((c₂ - ω ^ 2) ^ 2 + (c₁ + d) ^ 2 * ω ^ 2) := by
  rw [exactLinearizedTransfer_apply, norm_div, div_pow, Complex.sq_norm, Complex.sq_norm]
  have hnum : Complex.normSq ((c₁ : ℂ) * (Complex.I * (ω : ℂ)) + (c₂ : ℂ)) =
      c₂ ^ 2 + c₁ ^ 2 * ω ^ 2 := by
    simp [Complex.normSq_apply]
    ring
  have hden : Complex.normSq ((Complex.I * (ω : ℂ)) ^ 2 +
      ((c₁ + d : ℝ) : ℂ) * (Complex.I * (ω : ℂ)) + (c₂ : ℂ)) =
      (c₂ - ω ^ 2) ^ 2 + (c₁ + d) ^ 2 * ω ^ 2 := by
    simp [sq, Complex.normSq_apply]
    ring
  rw [hnum, hden]

/-- Sufficient condition for string stability of `exactLinearizedTransfer` at every real
frequency $\omega \in \mathbb{R}$ (including $\omega = 0$):
if $2 c_2 \le \omega^2 + d(2 c_1 + d)$, then $\|H_{\mathrm{exact}}(i\omega)\| \le 1$. -/
theorem norm_exactLinearizedTransfer_le_one_of_le {c₁ c₂ d : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hd : 0 ≤ d) (ω : ℝ)
    (h : 2 * c₂ ≤ ω ^ 2 + d * (2 * c₁ + d)) :
    ‖exactLinearizedTransfer c₁ c₂ d (Complex.I * (ω : ℂ))‖ ≤ 1 := by
  have hcd : 0 < c₁ + d := by linarith
  have hnorm_nn : 0 ≤ ‖exactLinearizedTransfer c₁ c₂ d (Complex.I * (ω : ℂ))‖ := norm_nonneg _
  have hden_pos : 0 < (c₂ - ω ^ 2) ^ 2 + (c₁ + d) ^ 2 * ω ^ 2 :=
    newellBandoTransfer_denom_pos hcd hc₂ ω
  suffices hsq : ‖exactLinearizedTransfer c₁ c₂ d (Complex.I * (ω : ℂ))‖ ^ 2 ≤ 1 by nlinarith
  rw [normSq_exactLinearizedTransfer_I_mul, div_le_one hden_pos]
  have hid : ((c₂ - ω ^ 2) ^ 2 + (c₁ + d) ^ 2 * ω ^ 2) - (c₂ ^ 2 + c₁ ^ 2 * ω ^ 2) =
      ω ^ 2 * (ω ^ 2 + d * (2 * c₁ + d) - 2 * c₂) := by ring
  have hprod : 0 ≤ ω ^ 2 * (ω ^ 2 + d * (2 * c₁ + d) - 2 * c₂) :=
    mul_nonneg (sq_nonneg ω) (sub_nonneg.mpr h)
  linarith

/-- Sharp string-stability frequency threshold for `exactLinearizedTransfer` at any nonzero
frequency $\omega \ne 0$:
$\|H_{\mathrm{exact}}(i\omega)\| \le 1 \iff 2 c_2 \le \omega^2 + d(2 c_1 + d)$. -/
theorem norm_exactLinearizedTransfer_le_one_iff {c₁ c₂ d ω : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hd : 0 ≤ d) (hω : ω ≠ 0) :
    ‖exactLinearizedTransfer c₁ c₂ d (Complex.I * (ω : ℂ))‖ ≤ 1 ↔
      2 * c₂ ≤ ω ^ 2 + d * (2 * c₁ + d) := by
  refine ⟨?_, norm_exactLinearizedTransfer_le_one_of_le hc₁ hc₂ hd ω⟩
  intro h
  have hcd : 0 < c₁ + d := by linarith
  have hnorm_nn : 0 ≤ ‖exactLinearizedTransfer c₁ c₂ d (Complex.I * (ω : ℂ))‖ := norm_nonneg _
  have hden_pos : 0 < (c₂ - ω ^ 2) ^ 2 + (c₁ + d) ^ 2 * ω ^ 2 :=
    newellBandoTransfer_denom_pos hcd hc₂ ω
  have hsq : ‖exactLinearizedTransfer c₁ c₂ d (Complex.I * (ω : ℂ))‖ ^ 2 ≤ 1 := by nlinarith
  rw [normSq_exactLinearizedTransfer_I_mul, div_le_one hden_pos] at hsq
  have hid : ((c₂ - ω ^ 2) ^ 2 + (c₁ + d) ^ 2 * ω ^ 2) - (c₂ ^ 2 + c₁ ^ 2 * ω ^ 2) =
      ω ^ 2 * (ω ^ 2 + d * (2 * c₁ + d) - 2 * c₂) := by ring
  have hprod : 0 ≤ ω ^ 2 * (ω ^ 2 + d * (2 * c₁ + d) - 2 * c₂) := by linarith
  have hdiff : 0 ≤ ω ^ 2 + d * (2 * c₁ + d) - 2 * c₂ :=
    nonneg_of_mul_nonneg_right hprod (sq_pos_of_ne_zero hω)
  linarith

/-- **Counterexample to the period-$39$ s string-instability claim for the exact linearization
of the Rank-4 law (`README.md#formalization-notes` Item 1)**:
At the paper's fitted parameters $(\beta_0, \beta_1, \beta_2, v^*) = (-0.468, 1.266, 0.194, 15)$,
including the exact ego-velocity headway derivative $d = -\beta_0 / v^* = 0.0312$ yields
$2 c_2 < d(2 c_1 + d)$. Consequently:
1. $\|H_{\mathrm{exact}}(i\omega)\| \le 1$ holds for **every** frequency $\omega \in \mathbb{R}$,
2. At the phantom-jam period $T = 90$ s ($> 39$ s),
   $\|H_{\mathrm{exact}}(i \cdot 2\pi / 90)\| \le 1$ (no string amplification). -/
theorem erratum_exact_linearization_unconditionally_string_stable :
    let β₀ : ℝ := -0.468
    let β₁ : ℝ := 1.266
    let β₂ : ℝ := 0.194
    let vStar : ℝ := 15
    let c₁ := β₁
    let c₂ := β₂ / vStar
    let d := velocityHeadwayDamping β₀ vStar
    d = 0.0312 ∧
      2 * c₂ < d * (2 * c₁ + d) ∧
      (∀ ω : ℝ, ‖exactLinearizedTransfer c₁ c₂ d (Complex.I * (ω : ℂ))‖ ≤ 1) ∧
      ‖exactLinearizedTransfer c₁ c₂ d (Complex.I * ((2 * Real.pi / 90 : ℝ) : ℂ))‖ ≤ 1 := by
  dsimp only
  have hd_val : velocityHeadwayDamping (-0.468) 15 = 0.0312 := by
    rw [velocityHeadwayDamping_apply]; norm_num
  have hmargin : 2 * ((0.194 : ℝ) / 15) <
      velocityHeadwayDamping (-0.468) 15 * (2 * 1.266 + velocityHeadwayDamping (-0.468) 15) := by
    rw [hd_val]; norm_num
  have hall : ∀ ω : ℝ, ‖exactLinearizedTransfer 1.266 ((0.194 : ℝ) / 15)
      (velocityHeadwayDamping (-0.468) 15) (Complex.I * (ω : ℂ))‖ ≤ 1 := by
    intro ω
    apply norm_exactLinearizedTransfer_le_one_of_le (by norm_num) (by norm_num)
      (by rw [hd_val]; norm_num) ω
    have hω_sq : 0 ≤ ω ^ 2 := sq_nonneg ω
    linarith
  exact ⟨hd_val, hmargin, hall, hall (2 * Real.pi / 90)⟩

end Papers.arxiv_2606_10583
