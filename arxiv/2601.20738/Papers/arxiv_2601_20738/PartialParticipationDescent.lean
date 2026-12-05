module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dawit Kiros Redie, Reza Arablouei, Stefan
   Werner, "SA-PEF: Step-Ahead Partial Error Feedback for Efficient Federated Learning",
   arXiv:2601.20738 (v1), https://arxiv.org/abs/2601.20738. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_20738.PartialParticipationMoments
public import Papers.arxiv_2601_20738.Descent

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# One-Round Virtual-Iterate Descent Under Partial Participation for SA-PEF

Formalization of the partial-participation (PP) descent coefficients (`ppDescentGradCoeff`,
`ppScaledResidCoeff`, `ppDescentVarCoeff`, `ppDescentHetCoeff`), sufficient stepsize conditions
guaranteeing negative gradient-norm descent coefficients, and one-round expected virtual-iterate
descent bounds for both the $1/K$-normalized update (`ppNormNextGlobalModel`) and the rescaled
virtual iterate (`ppScaledVirtualIterate`) from `arXiv:2601.20738v1` (Appendix A.3) under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2601_20738.ppDescentGradCoeff`,
  `Papers.arxiv_2601_20738.ppScaledResidCoeff`,
  `Papers.arxiv_2601_20738.ppDescentVarCoeff`,
  `Papers.arxiv_2601_20738.ppDescentHetCoeff`: per-round PP descent coefficients and their
  nonnegativity/evaluation API.
* `Papers.arxiv_2601_20738.ppDescentGradCoeff_le`,
  `Papers.arxiv_2601_20738.ppDescentGradCoeff_le_of_c1`: sufficient stepsize conditions ensuring
  negative squared-gradient coefficient.
* `Papers.arxiv_2601_20738.one_round_ppNorm_virtualIterate_descent_le`,
  `Papers.arxiv_2601_20738.exists_pos_one_round_ppNorm_descent_of_c1`: one-round virtual-iterate
  descent under $1/K$-normalized partial participation.
* `Papers.arxiv_2601_20738.one_round_ppScaledVirtualIterate_descent_le`: one-round descent for
  the rescaled virtual iterate $x_r^{\mathrm{PP}} = w_r - (\eta/p)\tilde{e}_r$ under unmodified
  partial participation.

## Source correspondence

From `iclr2026_conference.tex` (`arXiv:2601.20738v1`):
* Appendix A.3, `\label{eq:pp-per-round}` (lines 1498–1519):
  repaired one-round PP descent bounds via `ppNormNextGlobalModel` and `ppScaledVirtualIterate`.

## Formalization Notes

With unmodified server step $w_{r+1} = w_r - \eta \bar{C}_{r+1}$ and unrescaled virtual iterate
$x_r = w_r - \eta \tilde{e}_r$, `\label{eq:pp-per-round}` can fail in one round (see
`Papers/arxiv_2601_20738/Errata.lean` and `README.md#formalization-notes`). Both
`one_round_ppNorm_virtualIterate_descent_le` and `one_round_ppScaledVirtualIterate_descent_le`
establish valid one-round PP descent bounds.
-/

public section
noncomputable section
open Filter Finset MeasureTheory Metric Set Topology
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2601_20738

section OneRoundPPDescent

/-- Per-round squared-gradient descent coefficient under partial participation:
$\eta_{\mathrm{eff}}\eta_r\left(-\frac{T}{4} + 18\eta_r^2 L^2 \beta^2 T^3\right) +
L\eta_{\mathrm{eff}}^2\left(8\eta_r^2 T^2 \beta^2 (1 + 36 L^2 \eta_r^2 T^2)\right)$. -/
def ppDescentGradCoeff (L β η_eff η_r : ℝ) (T : ℕ) : ℝ :=
  η_eff * η_r * (-(T : ℝ) / 4 + 18 * η_r ^ 2 * L ^ 2 * β ^ 2 * (T : ℝ) ^ 3) +
    L * η_eff ^ 2 * (8 * η_r ^ 2 * (T : ℝ) ^ 2 * β ^ 2 * (1 + 36 * L ^ 2 * η_r ^ 2 * (T : ℝ) ^ 2))

/-- Defining equation for `ppDescentGradCoeff`. -/
theorem ppDescentGradCoeff_def :
    ppDescentGradCoeff = fun (L β η_eff η_r : ℝ) (T : ℕ) ↦
      η_eff * η_r * (-(T : ℝ) / 4 + 18 * η_r ^ 2 * L ^ 2 * β ^ 2 * (T : ℝ) ^ 3) +
        L * η_eff ^ 2 *
          (8 * η_r ^ 2 * (T : ℝ) ^ 2 * β ^ 2 * (1 + 36 * L ^ 2 * η_r ^ 2 * (T : ℝ) ^ 2)) := by rfl

/-- Pointwise evaluation of `ppDescentGradCoeff`. -/
@[simp, grind =] theorem ppDescentGradCoeff_apply (L β η_eff η_r : ℝ) (T : ℕ) :
    ppDescentGradCoeff L β η_eff η_r T =
      η_eff * η_r * (-(T : ℝ) / 4 + 18 * η_r ^ 2 * L ^ 2 * β ^ 2 * (T : ℝ) ^ 3) +
        L * η_eff ^ 2 *
          (8 * η_r ^ 2 * (T : ℝ) ^ 2 * β ^ 2 * (1 + 36 * L ^ 2 * η_r ^ 2 * (T : ℝ) ^ 2)) := by
  rfl

/-- Per-round average-residual energy coefficient under unnormalized partial participation:
$\eta\alpha_r^2\left(\frac{1}{\eta_r T} + \frac{3}{2}\eta_r L^2 T\right) +
L\eta^2(2\alpha_r^2 + 24\alpha_r^2 \eta_r^2 L^2 T^2) + \frac{L\eta^2}{2 p^2}$. -/
def ppScaledResidCoeff (L η p α_r η_r : ℝ) (T : ℕ) : ℝ :=
  η * α_r ^ 2 * (1 / (η_r * (T : ℝ)) + (3 / 2) * η_r * L ^ 2 * (T : ℝ)) +
    L * η ^ 2 * (2 * α_r ^ 2 + 24 * α_r ^ 2 * η_r ^ 2 * L ^ 2 * (T : ℝ) ^ 2) +
    L * η ^ 2 / (2 * p ^ 2)

/-- Defining equation for `ppScaledResidCoeff`. -/
theorem ppScaledResidCoeff_def :
    ppScaledResidCoeff = fun (L η p α_r η_r : ℝ) (T : ℕ) ↦
      η * α_r ^ 2 * (1 / (η_r * (T : ℝ)) + (3 / 2) * η_r * L ^ 2 * (T : ℝ)) +
        L * η ^ 2 * (2 * α_r ^ 2 + 24 * α_r ^ 2 * η_r ^ 2 * L ^ 2 * (T : ℝ) ^ 2) +
        L * η ^ 2 / (2 * p ^ 2) := by rfl

/-- Pointwise evaluation of `ppScaledResidCoeff`. -/
@[simp, grind =] theorem ppScaledResidCoeff_apply (L η p α_r η_r : ℝ) (T : ℕ) :
    ppScaledResidCoeff L η p α_r η_r T =
      η * α_r ^ 2 * (1 / (η_r * (T : ℝ)) + (3 / 2) * η_r * L ^ 2 * (T : ℝ)) +
        L * η ^ 2 * (2 * α_r ^ 2 + 24 * α_r ^ 2 * η_r ^ 2 * L ^ 2 * (T : ℝ) ^ 2) +
        L * η ^ 2 / (2 * p ^ 2) := by rfl

/-- Nonnegativity of `ppScaledResidCoeff` for $L \ge 0$, $\eta \ge 0$, $p \ne 0$, $\eta_r > 0$,
and $T \ge 1$. -/
theorem ppScaledResidCoeff_nonneg {L η p : ℝ} (α_r : ℝ) {η_r : ℝ} {T : ℕ}
    (hL : 0 ≤ L) (hη : 0 ≤ η) (hp : p ≠ 0) (hη_r : 0 < η_r) (hT : 1 ≤ T) :
    0 ≤ ppScaledResidCoeff L η p α_r η_r T := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hp2 : 0 < 2 * p ^ 2 := mul_pos two_pos (sq_pos_of_ne_zero hp)
  have hden : 0 ≤ 1 / (η_r * (T : ℝ)) := div_nonneg zero_le_one (mul_pos hη_r hTpos).le
  rw [ppScaledResidCoeff_apply]; positivity

/-- Per-round stochastic-variance coefficient under partial participation:
$6\eta_{\mathrm{eff}}\eta_r^3 L^2 T^2 + \frac{4 L \eta_{\mathrm{eff}}^2 \eta_r^2 T}{m} +
96 L^3 \eta_{\mathrm{eff}}^2 \eta_r^4 T^3$. -/
def ppDescentVarCoeff (m : ℕ) (L η_eff η_r : ℝ) (T : ℕ) : ℝ :=
  descentVarCoeff m L η_eff η_r T

/-- Defining equation for `ppDescentVarCoeff`. -/
theorem ppDescentVarCoeff_def : ppDescentVarCoeff = descentVarCoeff := by rfl

/-- Pointwise evaluation of `ppDescentVarCoeff`. -/
@[simp, grind =] theorem ppDescentVarCoeff_apply (m : ℕ) (L η_eff η_r : ℝ) (T : ℕ) :
    ppDescentVarCoeff m L η_eff η_r T = 6 * η_eff * η_r ^ 3 * L ^ 2 * (T : ℝ) ^ 2 +
      4 * L * η_eff ^ 2 * η_r ^ 2 * (T : ℝ) / (m : ℝ) +
      96 * L ^ 3 * η_eff ^ 2 * η_r ^ 4 * (T : ℝ) ^ 3 := by
  rw [ppDescentVarCoeff_def, descentVarCoeff_def]

/-- Nonnegativity of `ppDescentVarCoeff` for $m > 0$, $L \ge 0$, $\eta_{\mathrm{eff}} \ge 0$,
and $\eta_r \ge 0$. -/
theorem ppDescentVarCoeff_nonneg {m : ℕ} (hm : 0 < m) {L η_eff η_r : ℝ} (T : ℕ)
    (hL : 0 ≤ L) (hη : 0 ≤ η_eff) (hη_r : 0 ≤ η_r) : 0 ≤ ppDescentVarCoeff m L η_eff η_r T :=
  descentVarCoeff_nonneg hm T hL hη hη_r

/-- Per-round heterogeneity coefficient under partial participation:
$84\eta_{\mathrm{eff}}\eta_r^3 L^2 T^3 + 8 L \eta_{\mathrm{eff}}^2 \eta_r^2 T^2 +
1344 L^3 \eta_{\mathrm{eff}}^2 \eta_r^4 T^4$. -/
def ppDescentHetCoeff (L η_eff η_r : ℝ) (T : ℕ) : ℝ :=
  84 * η_eff * η_r ^ 3 * L ^ 2 * (T : ℝ) ^ 3 + 8 * L * η_eff ^ 2 * η_r ^ 2 * (T : ℝ) ^ 2 +
    1344 * L ^ 3 * η_eff ^ 2 * η_r ^ 4 * (T : ℝ) ^ 4

/-- Defining equation for `ppDescentHetCoeff`. -/
theorem ppDescentHetCoeff_def :
    ppDescentHetCoeff = fun (L η_eff η_r : ℝ) (T : ℕ) ↦
      84 * η_eff * η_r ^ 3 * L ^ 2 * (T : ℝ) ^ 3 + 8 * L * η_eff ^ 2 * η_r ^ 2 * (T : ℝ) ^ 2 +
        1344 * L ^ 3 * η_eff ^ 2 * η_r ^ 4 * (T : ℝ) ^ 4 := by rfl

/-- Pointwise evaluation of `ppDescentHetCoeff`. -/
@[simp, grind =] theorem ppDescentHetCoeff_apply (L η_eff η_r : ℝ) (T : ℕ) :
    ppDescentHetCoeff L η_eff η_r T = 84 * η_eff * η_r ^ 3 * L ^ 2 * (T : ℝ) ^ 3 +
      8 * L * η_eff ^ 2 * η_r ^ 2 * (T : ℝ) ^ 2 +
      1344 * L ^ 3 * η_eff ^ 2 * η_r ^ 4 * (T : ℝ) ^ 4 := by rfl

/-- Nonnegativity of `ppDescentHetCoeff`. -/
theorem ppDescentHetCoeff_nonneg {L η_eff η_r : ℝ} (T : ℕ)
    (hL : 0 ≤ L) (hη : 0 ≤ η_eff) (hη_r : 0 ≤ η_r) : 0 ≤ ppDescentHetCoeff L η_eff η_r T := by
  rw [ppDescentHetCoeff_apply]; positivity

private lemma ppDescentGradCoeff_le_aux {L β η_eff η_r s₀ c₁ c₂ rhs : ℝ} {T : ℕ}
    (hL : 0 ≤ L) (hη : 0 ≤ η_eff) (hη_r : 0 ≤ η_r)
    (hs₀ : 18 * β ^ 2 * (η_r * L * (T : ℝ)) ^ 2 ≤ s₀)
    (hinner : 1 + 36 * L ^ 2 * η_r ^ 2 * (T : ℝ) ^ 2 ≤ c₁)
    (hcond2 : 8 * c₁ * β ^ 2 * L * η_eff * η_r * (T : ℝ) ≤ c₂)
    (hrhs : -(1 / 4 : ℝ) + s₀ + c₂ ≤ rhs) :
    ppDescentGradCoeff L β η_eff η_r T ≤ rhs * η_eff * η_r * (T : ℝ) := by
  set q : ℝ := η_eff * η_r * (T : ℝ); have hq : 0 ≤ q := by dsimp only [q]; positivity
  have h1 : 18 * η_eff * η_r ^ 3 * L ^ 2 * β ^ 2 * (T : ℝ) ^ 3 ≤ s₀ * q :=
    (mul_le_mul_of_nonneg_left hs₀ hq).trans' (by dsimp only [q]; ring_nf; rfl) |>.trans_eq
      (mul_comm _ _)
  have h2 : L * η_eff ^ 2 * (8 * η_r ^ 2 * (T : ℝ) ^ 2 * β ^ 2 *
      (1 + 36 * L ^ 2 * η_r ^ 2 * (T : ℝ) ^ 2)) ≤ c₂ * q := by
    calc _ = (L * η_eff ^ 2 * (8 * η_r ^ 2 * (T : ℝ) ^ 2 * β ^ 2)) *
            (1 + 36 * L ^ 2 * η_r ^ 2 * (T : ℝ) ^ 2) := by ring
      _ ≤ (L * η_eff ^ 2 * (8 * η_r ^ 2 * (T : ℝ) ^ 2 * β ^ 2)) * c₁ :=
          mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = q * (8 * c₁ * β ^ 2 * L * η_eff * η_r * (T : ℝ)) := by dsimp only [q]; ring
      _ ≤ c₂ * q := (mul_le_mul_of_nonneg_left hcond2 hq).trans_eq (mul_comm _ _)
  rw [ppDescentGradCoeff_apply]
  have hexp : η_eff * η_r * (-(T : ℝ) / 4 + 18 * η_r ^ 2 * L ^ 2 * β ^ 2 * (T : ℝ) ^ 3) =
      -(1 / 4) * q + 18 * η_eff * η_r ^ 3 * L ^ 2 * β ^ 2 * (T : ℝ) ^ 3 := by dsimp only [q]; ring
  have hr : rhs * η_eff * η_r * (T : ℝ) = rhs * q := by dsimp only [q]; ring
  nlinarith [mul_le_mul_of_nonneg_right hrhs hq]

/-- Sufficient descent condition for `ppDescentGradCoeff` under $18\beta^2(\eta_r L T)^2 \le 1/8$
and $\eta_{\mathrm{eff}} \le \frac{1}{256\beta^2 L \eta_r T}$. -/
theorem ppDescentGradCoeff_le {L β η_eff η_r : ℝ} {T : ℕ}
    (hL : 0 < L) (hη0 : 0 ≤ η_eff) (hη_r : 0 < η_r) (hT : 1 ≤ T) (hβ : 1 ≤ β ^ 2)
    (hcond1 : 18 * β ^ 2 * (η_r * L * (T : ℝ)) ^ 2 ≤ 1 / 8)
    (hη_le : η_eff ≤ 1 / (256 * β ^ 2 * L * η_r * (T : ℝ))) :
    ppDescentGradCoeff L β η_eff η_r T ≤ -(1 / 16) * η_eff * η_r * (T : ℝ) := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hmul : η_eff * (256 * β ^ 2 * L * η_r * (T : ℝ)) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp hη_le
  have hs : 36 * L ^ 2 * η_r ^ 2 * (T : ℝ) ^ 2 ≤ 1 / 4 := by
    nlinarith [sq_nonneg (η_r * L * (T : ℝ))]
  exact ppDescentGradCoeff_le_aux (s₀ := 1 / 8) (c₁ := 5 / 4) (c₂ := 10 / 256)
    hL.le hη0 hη_r.le hcond1 (by linarith) (by linarith) (by norm_num)

/-- Sufficient descent condition for `ppDescentGradCoeff` directly under the paper's inner/outer
stepsize coupling $\eta_r^2 L^2 \beta^2 (6T^2 + 12T^3) \le T/8$ and
$\eta_{\mathrm{eff}} \le \frac{1}{256\beta^2 L \eta_r T}$, giving coefficient $\le -5/256$. -/
theorem ppDescentGradCoeff_le_of_c1 {L β η_eff η_r : ℝ} {T : ℕ}
    (hL : 0 < L) (hη0 : 0 ≤ η_eff) (hη_r : 0 < η_r) (hT : 1 ≤ T) (hβ : 1 ≤ β ^ 2)
    (hC1 : η_r ^ 2 * L ^ 2 * β ^ 2 * (6 * (T : ℝ) ^ 2 + 12 * (T : ℝ) ^ 3) ≤ (T : ℝ) / 8)
    (hη_le : η_eff ≤ 1 / (256 * β ^ 2 * L * η_r * (T : ℝ))) :
    ppDescentGradCoeff L β η_eff η_r T ≤ -(5 / 256) * η_eff * η_r * (T : ℝ) := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hdiv : η_r ^ 2 * L ^ 2 * β ^ 2 * (6 * (T : ℝ) + 12 * (T : ℝ) ^ 2) ≤ 1 / 8 :=
    le_of_mul_le_mul_right ((by ring : _ = η_r ^ 2 * L ^ 2 * β ^ 2 * (6 * (T : ℝ) ^ 2 +
      12 * (T : ℝ) ^ 3)).trans_le (hC1.trans_eq (by ring))) hTpos
  have h12 : 12 * β ^ 2 * (η_r * L * (T : ℝ)) ^ 2 ≤ 1 / 8 := by
    have : 0 ≤ 6 * η_r ^ 2 * L ^ 2 * β ^ 2 * (T : ℝ) := by positivity
    linarith [show η_r ^ 2 * L ^ 2 * β ^ 2 * (6 * (T : ℝ) + 12 * (T : ℝ) ^ 2) =
      6 * η_r ^ 2 * L ^ 2 * β ^ 2 * (T : ℝ) + 12 * β ^ 2 * (η_r * L * (T : ℝ)) ^ 2 by ring]
  have hs : 36 * L ^ 2 * η_r ^ 2 * (T : ℝ) ^ 2 ≤ 3 / 8 := by
    nlinarith [sq_nonneg (η_r * L * (T : ℝ))]
  have hmul : η_eff * (256 * β ^ 2 * L * η_r * (T : ℝ)) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp hη_le
  exact ppDescentGradCoeff_le_aux (s₀ := 3 / 16) (c₁ := 11 / 8) (c₂ := 11 / 256)
    hL.le hη0 hη_r.le (by linarith) (by linarith) (by linarith) (by norm_num)

section OneRoundPPTheorems
variable {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : ℕ}

private lemma integrable_inner_of_memLp_ppr [MeasurableSpace Ω] {μ : Measure Ω}
    {u v : Ω → E} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) : Integrable (fun ω ↦ ⟪u ω, v ω⟫) μ := by
  rw [show (fun ω ↦ ⟪u ω, v ω⟫) = fun ω ↦ (1 / 2 : ℝ) *
      ((‖u ω + v ω‖ ^ 2 - ‖u ω‖ ^ 2) - ‖v ω‖ ^ 2) by ext ω; rw [norm_add_sq_real]; ring]
  exact ((((hu.add hv).integrable_norm_pow (by norm_num)).sub
    (hu.integrable_norm_pow (by norm_num))).sub
    (hv.integrable_norm_pow (by norm_num))).const_mul (1 / 2)

private lemma pp_one_round_descent_core_le [CompleteSpace E] {m_next : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m T : ℕ} {L σ β ν : ℝ} {f : Fin K → E → ℝ} {g : Fin K → E → E} {ξ : Fin K → ℕ → Ω → E}
    {M : Ω → Finset (Fin K)} (hM : IsUniformClientSample m (ℱ T) m_next μ M)
    (hm_next : m_next ≤ mΩ) (hT : 1 ≤ T) {η_step η_virt c_E c_d c₂ : ℝ} (hηs : 0 ≤ η_step)
    (hηv : 0 ≤ η_virt) (hcE : 0 ≤ c_E) (hcd : 0 ≤ c_d) (hc2 : L * η_step ^ 2 / 2 + c_d ≤ c₂)
    (hyoung : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      L * η_step * η_virt * (a * b) ≤ c_E * a ^ 2 + c_d * b ^ 2)
    {η_r : ℝ} (hη_r : 0 < η_r) (hηLT : η_r * L * (T : ℝ) ≤ 1 / 8)
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (g k))
    (hξ : IsLocalStochasticNoise ℱ μ σ ξ) (hHet : IsGradientDissimilar g β ν)
    {w x₀ x₁ : Ω → E} {e : Fin K → Ω → E} (hw_m : StronglyMeasurable[ℱ 0] w) (hw_L2 : MemLp w 2 μ)
    (he_m : ∀ k : Fin K, StronglyMeasurable[ℱ 0] (e k)) (he_L2 : ∀ k : Fin K, MemLp (e k) 2 μ)
    (α_r : ℝ) (hx₀ : x₀ = fun ω ↦ w ω - η_virt • avgResidual e ω)
    (hx₁ : ∀ ω : Ω, x₁ ω - x₀ ω =
      η_step • (α_r • ppActiveAvgResidual M e ω - ppActiveAvgUpdate M g ξ w e α_r η_r T ω)) :
    (∫ ω, globalObj f (x₁ ω) ∂μ) - (∫ ω, globalObj f (x₀ ω) ∂μ) ≤
      (η_step * η_r * (-(T : ℝ) / 4 + 18 * η_r ^ 2 * L ^ 2 * β ^ 2 * (T : ℝ) ^ 3) +
        c₂ * (8 * η_r ^ 2 * (T : ℝ) ^ 2 * β ^ 2 * (1 + 36 * L ^ 2 * η_r ^ 2 * (T : ℝ) ^ 2))) *
        (∫ ω, ‖globalGrad g (w ω)‖ ^ 2 ∂μ) +
      (η_step * α_r ^ 2 * (1 / (η_r * (T : ℝ)) + (3 / 2) * η_r * L ^ 2 * (T : ℝ)) +
        c₂ * (2 * α_r ^ 2 + 24 * α_r ^ 2 * η_r ^ 2 * L ^ 2 * (T : ℝ) ^ 2) + c_E) *
        (∫ ω, avgResidualEnergy e ω ∂μ) +
      (6 * η_step * η_r ^ 3 * L ^ 2 * (T : ℝ) ^ 2 +
        c₂ * (4 * η_r ^ 2 * (T : ℝ) / (m : ℝ) + 96 * L ^ 2 * η_r ^ 4 * (T : ℝ) ^ 3)) * σ ^ 2 +
      (84 * η_step * η_r ^ 3 * L ^ 2 * (T : ℝ) ^ 3 +
        c₂ * (8 * η_r ^ 2 * (T : ℝ) ^ 2 + 1344 * L ^ 2 * η_r ^ 4 * (T : ℝ) ^ 4)) * ν ^ 2 := by
  have hK : 0 < K := hM.total_pos; have hL : 0 ≤ L := (hf ⟨0, hK⟩).nonneg
  have hc2_0 : 0 ≤ c₂ := (by positivity : 0 ≤ L * η_step ^ 2 / 2 + c_d).trans hc2
  let d : Ω → E :=
    fun ω ↦ α_r • ppActiveAvgResidual M e ω - ppActiveAvgUpdate M g ξ w e α_r η_r T ω
  have hx₀_L2 : MemLp x₀ 2 μ := by
    rw [hx₀]; exact hw_L2.sub ((memLp_avgResidual he_L2).const_smul _)
  have he_act_L2 := memLp_ppActiveAvgResidual hM hm_next he_L2
  have hg_act_L2 := memLp_ppActiveAvgUpdate hM hm_next hf hξ hw_m hw_L2 he_m he_L2 α_r η_r
  have hd_L2 : MemLp d 2 μ := (he_act_L2.const_smul α_r).sub hg_act_L2
  have hx₁_L2 : MemLp x₁ 2 μ := by
    rw [show x₁ = fun ω ↦ x₀ ω + η_step • d ω by ext ω; rw [← hx₁ ω]; abel]
    exact hx₀_L2.add (hd_L2.const_smul η_step)
  have hint_fx₀ := integrable_globalObj_comp hK hf hx₀_L2
  have hint_fx₁ := integrable_globalObj_comp hK hf hx₁_L2
  have hG_m := stronglyMeasurable_globalGrad hf hw_m
  have hGw_L2 := memLp_globalGrad (ℱ.le 0) hf hw_m hw_L2
  have hint_T1 := (integrable_inner_of_memLp_ppr hGw_L2 hd_L2).const_mul η_step
  have hint_d := hd_L2.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hmono := integral_mono (hint_fx₁.sub hint_fx₀)
    ((hint_T1.add (hint_d.const_mul c₂)).add ((integrable_avgResidualEnergy he_L2).const_mul c_E))
    fun ω ↦ by
      have hsm := (hasLipschitzGrad_globalObj hK hf).apply_le_add_inner_add_div_norm_sq
        (x₀ ω) (x₁ ω)
      rw [hx₁ ω, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hηs, mul_pow,
        show ⟪globalGrad g (x₀ ω), d ω⟫ = ⟪globalGrad g (w ω), d ω⟫ +
          ⟪globalGrad g (x₀ ω) - globalGrad g (w ω), d ω⟫ by
          rw [← inner_add_left, add_sub_cancel]] at hsm
      have hlip := norm_globalGrad_sub_le hK hf (x₀ ω) (w ω)
      rw [show x₀ ω - w ω = -(η_virt • avgResidual e ω) by rw [hx₀]; simp [sub_sub_cancel_left],
        norm_neg, norm_smul, Real.norm_of_nonneg hηv, ← mul_assoc] at hlip
      have hcs := mul_le_mul_of_nonneg_left ((real_inner_le_norm _ (d ω)).trans
        (mul_le_mul_of_nonneg_right hlip (norm_nonneg (d ω)))) hηs
      have hy := hyoung ‖avgResidual e ω‖ ‖d ω‖ (norm_nonneg _) (norm_nonneg _)
      have hres := mul_le_mul_of_nonneg_left (norm_avgResidual_sq_le_avgResidualEnergy e ω) hcE
      have hquad := mul_le_mul_of_nonneg_right hc2 (sq_nonneg ‖d ω‖)
      dsimp only [d] at hsm hcs hy hquad ⊢; simp only [Pi.sub_apply, Pi.add_apply]; linarith
  simp only [Pi.sub_apply, Pi.add_apply] at hmono
  rw [integral_sub hint_fx₁ hint_fx₀,
    integral_add (f := fun ω ↦ η_step * ⟪globalGrad g (w ω), d ω⟫ + c₂ * ‖d ω‖ ^ 2)
      (g := fun ω ↦ c_E * avgResidualEnergy e ω) (hint_T1.add (hint_d.const_mul _))
      ((integrable_avgResidualEnergy he_L2).const_mul _),
    integral_add hint_T1 (hint_d.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul] at hmono
  have heq_int : ∫ ω, ⟪globalGrad g (w ω), d ω⟫ ∂μ = ∫ ω, ⟪globalGrad g (w ω),
      α_r • avgResidual e ω - avgLocalUpdate g ξ w e α_r η_r T ω⟫ ∂μ := by
    rw [show (fun ω ↦ ⟪globalGrad g (w ω), d ω⟫) = fun ω ↦
        α_r * ⟪globalGrad g (w ω), ppActiveAvgResidual M e ω⟫ -
          ⟪globalGrad g (w ω), ppActiveAvgUpdate M g ξ w e α_r η_r T ω⟫ from
        funext fun ω ↦ by simp only [d, inner_sub_right, real_inner_smul_right],
      show (fun ω ↦ ⟪globalGrad g (w ω), α_r • avgResidual e ω -
          avgLocalUpdate g ξ w e α_r η_r T ω⟫) = fun ω ↦
        α_r * ⟪globalGrad g (w ω), avgResidual e ω⟫ -
          ⟪globalGrad g (w ω), avgLocalUpdate g ξ w e α_r η_r T ω⟫ from
        funext fun ω ↦ by rw [inner_sub_right, real_inner_smul_right],
      integral_sub ((integrable_inner_of_memLp_ppr hGw_L2 he_act_L2).const_mul _)
        (integrable_inner_of_memLp_ppr hGw_L2 hg_act_L2),
      integral_sub ((integrable_inner_of_memLp_ppr hGw_L2 (memLp_avgResidual he_L2)).const_mul _)
        (integrable_inner_of_memLp_ppr hGw_L2
          (memLp_avgLocalUpdate hf hξ hw_m hw_L2 he_m he_L2 α_r η_r T)),
      integral_const_mul, integral_const_mul,
      integral_inner_ppActiveAvgResidual_eq (hM.mono (ℱ.mono (Nat.zero_le T)) le_rfl)
        hm_next hG_m hGw_L2 he_m he_L2,
      integral_inner_ppActiveAvgUpdate_eq hf hξ hM hm_next hG_m hGw_L2
        hw_m hw_L2 he_m he_L2 α_r η_r]
  have hT1 := (congrArg (η_step * ·) heq_int).trans_le
    (first_inner_product_term_le hK hT hηs hη_r hηLT hf hξ hHet hw_m hw_L2 he_m he_L2 α_r)
  have hmom := mul_le_mul_of_nonneg_left (ppActiveShiftedUpdate_second_moment_le hM hm_next hT hf
    hξ hHet hw_m hw_L2 he_m he_L2 α_r hη_r.le hηLT) hc2_0
  exact (hmono.trans (add_le_add (add_le_add hT1 hmom) le_rfl)).trans_eq (by ring)

/-- **One-round expected virtual-iterate descent under normalized partial participation**:
under `ppNormNextGlobalModel`, the virtual iterate $x_r = w_r - \eta\tilde{e}_r$ moves by
$(\eta p)\Delta_r^{\mathrm{act}}$ where $p = m/K \in (0, 1]$, yielding full-participation-style
coefficients scaled by $p$ with mini-batch $1/m$ stochastic noise variance reduction. -/
theorem one_round_ppNorm_virtualIterate_descent_le [CompleteSpace E]
    {m_next : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℕ mΩ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m T : ℕ} {L σ β ν : ℝ}
    {f : Fin K → E → ℝ} {g : Fin K → E → E} {ξ : Fin K → ℕ → Ω → E}
    (C : Fin K → Ω → E → E) {M : Ω → Finset (Fin K)}
    (hM : IsUniformClientSample m (ℱ T) m_next μ M) (hm_next : m_next ≤ mΩ) (hT : 1 ≤ T)
    {η : ℝ} (hη : 0 ≤ η) {η_r : ℝ} (hη_r : 0 < η_r) (hηLT : η_r * L * (T : ℝ) ≤ 1 / 8)
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (g k))
    (hξ : IsLocalStochasticNoise ℱ μ σ ξ) (hHet : IsGradientDissimilar g β ν)
    {w : Ω → E} {e : Fin K → Ω → E}
    (hw_m : StronglyMeasurable[ℱ 0] w) (hw_L2 : MemLp w 2 μ)
    (he_m : ∀ k : Fin K, StronglyMeasurable[ℱ 0] (e k)) (he_L2 : ∀ k : Fin K, MemLp (e k) 2 μ)
    (α_r : ℝ) :
    (∫ ω, globalObj f
        (virtualIterate (ppNormNextGlobalModel M g ξ w e α_r η_r T C η m)
          (ppNextResidual M g ξ w e α_r η_r T C) η ω) ∂μ) -
      (∫ ω, globalObj f (virtualIterate w e η ω) ∂μ) ≤
      participationRate K m * ppDescentGradCoeff L β η η_r T *
        (∫ ω, ‖globalGrad g (w ω)‖ ^ 2 ∂μ) +
      participationRate K m * descentResidCoeff L η α_r η_r T *
        (∫ ω, avgResidualEnergy e ω ∂μ) +
      participationRate K m * ppDescentVarCoeff m L η η_r T * σ ^ 2 +
      participationRate K m * ppDescentHetCoeff L η η_r T * ν ^ 2 := by
  obtain ⟨hm1, hmK, hcardM, _⟩ := isUniformClientSample_iff.mp hM
  have hL : 0 ≤ L := (hf ⟨0, hM.total_pos⟩).nonneg
  set p : ℝ := participationRate K m
  have hp0 : 0 ≤ p := participationRate_nonneg K m
  have hp1 : p ≤ 1 := participationRate_le_one hM.total_pos hmK
  refine (pp_one_round_descent_core_le hM hm_next hT (mul_nonneg hη hp0) hη
    (by positivity : 0 ≤ L * η ^ 2 * p / 2) (by positivity : 0 ≤ L * η ^ 2 * p / 2)
    (c₂ := L * η ^ 2 * p)
    (by
      have hp2 : p ^ 2 ≤ p := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hp2 (by positivity : 0 ≤ L * η ^ 2 / 2)])
    (fun a b _ _ ↦ by
      have hsq : 0 ≤ (L * η ^ 2 * p / 2) * (a - b) ^ 2 := by positivity
      linarith [show (L * η ^ 2 * p / 2) * a ^ 2 + (L * η ^ 2 * p / 2) * b ^ 2 -
        L * (η * p) * η * (a * b) = (L * η ^ 2 * p / 2) * (a - b) ^ 2 by ring])
    hη_r hηLT hf hξ hHet hw_m hw_L2 he_m he_L2 α_r
    (x₀ := virtualIterate w e η)
    (x₁ := virtualIterate (ppNormNextGlobalModel M g ξ w e α_r η_r T C η m)
      (ppNextResidual M g ξ w e α_r η_r T C) η)
    (by ext ω; rw [virtualIterate_def])
    (fun ω ↦ virtualIterate_ppNormNextGlobalModel_sub_eq g ξ w e α_r η_r T C hm1 hmK η
      (hcardM ω))).trans_eq ?_
  rw [ppDescentGradCoeff_apply, descentResidCoeff_def, ppDescentVarCoeff_apply,
    ppDescentHetCoeff_apply]; ring

/-- Sufficient conditions `(C1)` and `(C2)` yield a positive constant $c = 5/256 > 0$ in the
normalized partial-participation one-round descent inequality. -/
theorem exists_pos_one_round_ppNorm_descent_of_c1 [CompleteSpace E]
    {m_next : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℕ mΩ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m T : ℕ} {L σ β ν : ℝ}
    {f : Fin K → E → ℝ} {g : Fin K → E → E} {ξ : Fin K → ℕ → Ω → E}
    (C : Fin K → Ω → E → E) {M : Ω → Finset (Fin K)}
    (hM : IsUniformClientSample m (ℱ T) m_next μ M) (hm_next : m_next ≤ mΩ) (hT : 1 ≤ T)
    (hL : 0 < L) {η : ℝ} (hη : 0 ≤ η) {η_r : ℝ} (hη_r : 0 < η_r)
    (hC1 : η_r ^ 2 * L ^ 2 * β ^ 2 * (6 * (T : ℝ) ^ 2 + 12 * (T : ℝ) ^ 3) ≤ (T : ℝ) / 8)
    (hC2 : η ≤ 1 / (256 * β ^ 2 * L * η_r * (T : ℝ)))
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (g k))
    (hξ : IsLocalStochasticNoise ℱ μ σ ξ) (hHet : IsGradientDissimilar g β ν)
    {w : Ω → E} {e : Fin K → Ω → E}
    (hw_m : StronglyMeasurable[ℱ 0] w) (hw_L2 : MemLp w 2 μ)
    (he_m : ∀ k : Fin K, StronglyMeasurable[ℱ 0] (e k)) (he_L2 : ∀ k : Fin K, MemLp (e k) 2 μ)
    (α_r : ℝ) :
    ∃ c : ℝ, 0 < c ∧
      (∫ ω, globalObj f
          (virtualIterate (ppNormNextGlobalModel M g ξ w e α_r η_r T C η m)
            (ppNextResidual M g ξ w e α_r η_r T C) η ω) ∂μ) -
        (∫ ω, globalObj f (virtualIterate w e η ω) ∂μ) ≤
        -c * participationRate K m * η * η_r * (T : ℝ) * (∫ ω, ‖globalGrad g (w ω)‖ ^ 2 ∂μ) +
        participationRate K m * descentResidCoeff L η α_r η_r T *
          (∫ ω, avgResidualEnergy e ω ∂μ) +
        participationRate K m * ppDescentVarCoeff m L η η_r T * σ ^ 2 +
        participationRate K m * ppDescentHetCoeff L η η_r T * ν ^ 2 := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hηLT : η_r * L * (T : ℝ) ≤ 1 / 8 := by
    by_contra! hgt
    have hdiv : η_r ^ 2 * L ^ 2 * β ^ 2 * (6 * (T : ℝ) + 12 * (T : ℝ) ^ 2) ≤ 1 / 8 :=
      le_of_mul_le_mul_right ((by ring : _ = η_r ^ 2 * L ^ 2 * β ^ 2 * (6 * (T : ℝ) ^ 2 +
        12 * (T : ℝ) ^ 3)).trans_le (hC1.trans_eq (by ring))) hTpos
    have : 0 ≤ 6 * η_r ^ 2 * L ^ 2 * β ^ 2 * (T : ℝ) := by positivity
    nlinarith [(isGradientDissimilar_iff.mp hHet).1, sq_nonneg (η_r * L * (T : ℝ))]
  have hdesc := one_round_ppNorm_virtualIterate_descent_le C hM hm_next hT hη hη_r hηLT hf hξ hHet
    hw_m hw_L2 he_m he_L2 α_r
  have hgrad := ppDescentGradCoeff_le_of_c1 hL hη hη_r hT
    (isGradientDissimilar_iff.mp hHet).1 hC1 hC2
  refine ⟨5 / 256, by norm_num, hdesc.trans ?_⟩
  have hgn := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hgrad (participationRate_nonneg K m))
    (integral_nonneg (μ := μ) fun ω ↦ sq_nonneg ‖globalGrad g (w ω)‖)
  linarith

/-- **One-round expected virtual-iterate descent under unmodified partial participation**:
for the rescaled virtual iterate $x_r^{\mathrm{PP}} = w_r - (\eta/p)\tilde{e}_r$ of
`ppNextGlobalModel`, the gradient-mismatch term scales the residual coefficient as
`ppScaledResidCoeff` (carrying the $L\eta^2/(2p^2)$ inverse-in-$p$ term). -/
theorem one_round_ppScaledVirtualIterate_descent_le [CompleteSpace E]
    {m_next : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℕ mΩ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m T : ℕ} {L σ β ν : ℝ}
    {f : Fin K → E → ℝ} {g : Fin K → E → E} {ξ : Fin K → ℕ → Ω → E}
    (C : Fin K → Ω → E → E) {M : Ω → Finset (Fin K)}
    (hM : IsUniformClientSample m (ℱ T) m_next μ M) (hm_next : m_next ≤ mΩ) (hT : 1 ≤ T)
    {η : ℝ} (hη : 0 ≤ η) {η_r : ℝ} (hη_r : 0 < η_r) (hηLT : η_r * L * (T : ℝ) ≤ 1 / 8)
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (g k))
    (hξ : IsLocalStochasticNoise ℱ μ σ ξ) (hHet : IsGradientDissimilar g β ν)
    {w : Ω → E} {e : Fin K → Ω → E}
    (hw_m : StronglyMeasurable[ℱ 0] w) (hw_L2 : MemLp w 2 μ)
    (he_m : ∀ k : Fin K, StronglyMeasurable[ℱ 0] (e k)) (he_L2 : ∀ k : Fin K, MemLp (e k) 2 μ)
    (α_r : ℝ) :
    (∫ ω, globalObj f
        (ppScaledVirtualIterate (ppNextGlobalModel M g ξ w e α_r η_r T C η)
          (ppNextResidual M g ξ w e α_r η_r T C) η (participationRate K m) ω) ∂μ) -
      (∫ ω, globalObj f (ppScaledVirtualIterate w e η (participationRate K m) ω) ∂μ) ≤
      ppDescentGradCoeff L β η η_r T * (∫ ω, ‖globalGrad g (w ω)‖ ^ 2 ∂μ) +
      ppScaledResidCoeff L η (participationRate K m) α_r η_r T *
        (∫ ω, avgResidualEnergy e ω ∂μ) +
      ppDescentVarCoeff m L η η_r T * σ ^ 2 +
      ppDescentHetCoeff L η η_r T * ν ^ 2 := by
  obtain ⟨hm1, hmK, hcardM, _⟩ := isUniformClientSample_iff.mp hM
  have hL : 0 ≤ L := (hf ⟨0, hM.total_pos⟩).nonneg
  set p : ℝ := participationRate K m; have hp_pos : 0 < p := participationRate_pos hm1 hmK
  refine (pp_one_round_descent_core_le hM hm_next hT hη (div_nonneg hη hp_pos.le)
    (by positivity : 0 ≤ L * η ^ 2 / (2 * p ^ 2)) (by positivity : 0 ≤ L * η ^ 2 / 2)
    (c₂ := L * η ^ 2) (le_of_eq (by ring))
    (fun a b _ _ ↦ by
      have hnn : 0 ≤ (L * η ^ 2 / 2) * (a / p - b) ^ 2 := by positivity
      linarith [show (L * η ^ 2 / (2 * p ^ 2)) * a ^ 2 + (L * η ^ 2 / 2) * b ^ 2 -
        L * η * (η / p) * (a * b) = (L * η ^ 2 / 2) * (a / p - b) ^ 2 by
        field_simp [hp_pos.ne']; ring])
    hη_r hηLT hf hξ hHet hw_m hw_L2 he_m he_L2 α_r
    (x₀ := ppScaledVirtualIterate w e η p)
    (x₁ := ppScaledVirtualIterate (ppNextGlobalModel M g ξ w e α_r η_r T C η)
      (ppNextResidual M g ξ w e α_r η_r T C) η p)
    (by ext ω; rw [ppScaledVirtualIterate_apply])
    (fun ω ↦ ppScaledVirtualIterate_ppNextGlobalModel_sub_eq g ξ w e α_r η_r T C hm1 hmK η
      (hcardM ω))).trans_eq ?_
  rw [ppDescentGradCoeff_apply, ppScaledResidCoeff_apply, ppDescentVarCoeff_apply,
    ppDescentHetCoeff_apply]; ring

end OneRoundPPTheorems
end OneRoundPPDescent

end Papers.arxiv_2601_20738
end
