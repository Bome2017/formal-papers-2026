module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Christophe Mourrat, Loucas
   Pillaud-Vivien, "Oscillating solutions to the mean-field Langevin descent-ascent flow",
   arXiv:2604.11134, https://arxiv.org/abs/2604.11134. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.FedererReach
public import Papers.arxiv_2604_11134.DeterministicODE

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Squared-Distance Lyapunov Function and Transverse Contraction

Normal quadratic form identities `(2.11)–(2.13)`, uniform positive Federer reach of periodic
orbits in the trapping annulus $\mathcal{A}$, and the local Lyapunov contraction estimate for
$g(z) = \mathrm{dist}(z, \mathscr{C}_\alpha)^2$ (Proposition 2.4, `(2.8)–(2.13)`) in
Jean-Christophe Mourrat and Loucas Pillaud-Vivien, *Oscillating solutions to the mean-field
Langevin descent-ascent flow* (`arXiv:2604.11134`,
`wasserstein_gda.tex`, Section 2).

## Main declarations

- `normalQuadForm`, `normalQuadForm_def`: normal quadratic form
  $(m^2 - 1) F_{\alpha, 2}(m, n)^2 + (n^2 - 1) F_{\alpha, 1}(m, n)^2$ (`(2.12)`).
- `inner_perp_driftVecFDeriv_perp`: exact identity
  $\langle w, \nabla F_\alpha(p) w \rangle = -\mathrm{normalQuadForm}(\alpha, p)$ for
  $w = (F_{\alpha, 2}(p), -F_{\alpha, 1}(p))$ (`(2.11)–(2.12)`).
- `normalQuadForm_expansion`, `normalQuadForm_lower_bound`: asymptotic $\alpha^2$-expansion
  `(2.13)` and uniform lower bound (`(2.12)`) on $\mathcal{A}$.
- `uniform_federerReach_of_periodicOrbit`: uniform positive lower bound on the Federer reach
  of any periodic orbit $C \subseteq \mathcal{A}$ over all $\alpha \ge 1$.
- `lyapunov_drift_bound_of_periodicOrbit`: Proposition 2.4 (`\label{p.lyapunov}`), establishing
  Fréchet differentiability of $z \mapsto \mathrm{dist}(z, C)^2$ (`(2.9)`), orthogonality
  `(2.8)`, and transverse contraction for $\alpha \ge \alpha_0$ and $\mathrm{dist}(z, C)^2 \le
  \delta$.

## Source correspondence

- Equations `(2.8)–(2.13)` and Proposition 2.4 (`\label{p.lyapunov}`) in
  `wasserstein_gda.tex`.

-/

open Filter MeasureTheory Set Topology
open scoped ContDiff RealInnerProductSpace

namespace Papers.arxiv_2604_11134

public section

/-! ### Normal quadratic form identities and annulus lower bound `(2.11)–(2.13)` -/

/-- Normal quadratic form
$(m^2 - 1) F_{\alpha, 2}(m, n)^2 + (n^2 - 1) F_{\alpha, 1}(m, n)^2$ controlling transverse
contraction along a periodic orbit. -/
@[expose] noncomputable def normalQuadForm (α : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (p 0 ^ 2 - 1) * driftVec α p 1 ^ 2 + (p 1 ^ 2 - 1) * driftVec α p 0 ^ 2

/-- Explicit formula unfolding `normalQuadForm`. -/
theorem normalQuadForm_def (α : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    normalQuadForm α p =
      (p 0 ^ 2 - 1) * driftVec α p 1 ^ 2 + (p 1 ^ 2 - 1) * driftVec α p 0 ^ 2 := rfl

/-- Exact quadratic-form identity: evaluating $\nabla F_\alpha(p)$ on the orthogonal vector
$w = (F_{\alpha, 2}(p), -F_{\alpha, 1}(p))$ yields `-normalQuadForm α p`. -/
theorem inner_perp_driftVecFDeriv_perp (α : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (planarPt (driftVec α p 1) (-driftVec α p 0))
      (driftVecFDeriv α p (planarPt (driftVec α p 1) (-driftVec α p 0))) =
      -normalQuadForm α p := by
  simp only [inner_eq_sum, planarPt_apply_zero, planarPt_apply_one,
    driftVecFDeriv_apply_zero, driftVecFDeriv_apply_one, normalQuadForm_def]
  ring

/-- Algebraic $\alpha$-expansion of `normalQuadForm α p`. -/
theorem normalQuadForm_expansion (α : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    normalQuadForm α p =
      α ^ 2 * (p 0 ^ 4 + p 1 ^ 4 - p 0 ^ 2 - p 1 ^ 2) +
        (4 * α / 3) * p 0 * p 1 * (p 0 ^ 2 - p 1 ^ 2) +
        (p 0 ^ 2 - 1) * (p 1 - p 1 ^ 3 / 3) ^ 2 +
        (p 1 ^ 2 - 1) * (p 0 - p 0 ^ 3 / 3) ^ 2 := by
  simp only [normalQuadForm_def, driftVec_apply_zero, driftVec_apply_one]
  ring

private lemma annulus_coord_bounds {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ annulus) :
    3 ≤ ‖p‖ ^ 2 ∧ ‖p‖ ^ 2 ≤ 6 ∧ 1 ≤ ‖p‖ ∧ ‖p‖ ≤ 3 ∧ |p 0| ≤ 3 ∧ |p 1| ≤ 3 ∧ p ≠ 0 := by
  rw [mem_annulus_iff] at hp
  have hn_nn : 0 ≤ ‖p‖ := norm_nonneg p
  have hge1 : 1 ≤ ‖p‖ := by nlinarith
  have hle3 : ‖p‖ ≤ 3 := by nlinarith
  have hp0 : |p 0| ≤ 3 := (PiLp.norm_apply_le p 0).trans hle3
  have hp1 : |p 1| ≤ 3 := (PiLp.norm_apply_le p 1).trans hle3
  have hp_ne : p ≠ 0 := norm_pos_iff.mp (by linarith)
  exact ⟨hp.1, hp.2, hge1, hle3, hp0, hp1, hp_ne⟩

private lemma annulus_cubic_sq_le {x : ℝ} (hx : |x| ≤ 3) : (x - x ^ 3 / 3) ^ 2 ≤ 144 := by
  have ha : |x - x ^ 3 / 3| ≤ 12 := by
    calc |x - x ^ 3 / 3| ≤ |x| + |x ^ 3 / 3| := abs_sub _ _
      _ = |x| + |x| ^ 3 / 3 := by
          rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      _ ≤ 3 + 3 ^ 3 / 3 := by gcongr
      _ = 12 := by norm_num
  rcases abs_le.mp ha with ⟨h1, h2⟩
  nlinarith

private lemma annulus_lead_ge {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ annulus) :
    3 / 2 ≤ p 0 ^ 4 + p 1 ^ 4 - p 0 ^ 2 - p 1 ^ 2 := by
  rw [mem_annulus_iff, norm_sq_eq_sum_sq] at hp
  have h4 : (p 0 ^ 2 + p 1 ^ 2) ^ 2 ≤ 2 * (p 0 ^ 4 + p 1 ^ 4) := by
    nlinarith [sq_nonneg (p 0 ^ 2 - p 1 ^ 2)]
  nlinarith

private lemma annulus_diff_sq_abs_le {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ annulus) :
    |p 0 ^ 2 - p 1 ^ 2| ≤ 6 := by
  obtain ⟨_, hhi, _, _, _, _, _⟩ := annulus_coord_bounds hp
  have hsum_sq : p 0 ^ 2 + p 1 ^ 2 ≤ 6 := (norm_sq_eq_sum_sq p).symm.trans_le hhi
  calc |p 0 ^ 2 - p 1 ^ 2| ≤ |p 0 ^ 2| + |p 1 ^ 2| := abs_sub _ _
    _ = p 0 ^ 2 + p 1 ^ 2 := by
        rw [abs_of_nonneg (sq_nonneg (p 0)), abs_of_nonneg (sq_nonneg (p 1))]
    _ ≤ 6 := hsum_sq

private lemma annulus_rem_le {α : ℝ} (hα : 1 ≤ α) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ annulus) :
    -2088 * α ≤ (4 * α / 3) * p 0 * p 1 * (p 0 ^ 2 - p 1 ^ 2) +
      (p 0 ^ 2 - 1) * (p 1 - p 1 ^ 3 / 3) ^ 2 +
      (p 1 ^ 2 - 1) * (p 0 - p 0 ^ 3 / 3) ^ 2 := by
  obtain ⟨_, hhi, _, _, hp0, hp1, _⟩ := annulus_coord_bounds hp
  have hsum_sq : p 0 ^ 2 + p 1 ^ 2 ≤ 6 := (norm_sq_eq_sum_sq p).symm.trans_le hhi
  have hp0_sq : p 0 ^ 2 ≤ 6 := by linarith [sq_nonneg (p 1)]
  have hp1_sq : p 1 ^ 2 ≤ 6 := by linarith [sq_nonneg (p 0)]
  have hdiff_abs : |p 0 ^ 2 - p 1 ^ 2| ≤ 6 := annulus_diff_sq_abs_le hp
  have hcross : |(4 * α / 3) * p 0 * p 1 * (p 0 ^ 2 - p 1 ^ 2)| ≤ 72 * α := by
    have habs : |(4 * α / 3) * p 0 * p 1 * (p 0 ^ 2 - p 1 ^ 2)| =
        (4 * α / 3) * (|p 0| * |p 1| * |p 0 ^ 2 - p 1 ^ 2|) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity)]
      ring
    rw [habs]
    have h1 : |p 0| * |p 1| ≤ 9 := (mul_le_mul hp0 hp1 (abs_nonneg _) (by norm_num)).trans_eq
      (by norm_num)
    have h2 : |p 0| * |p 1| * |p 0 ^ 2 - p 1 ^ 2| ≤ 54 :=
      (mul_le_mul h1 hdiff_abs (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
    nlinarith
  have hrem0 : |(p 0 ^ 2 - 1) * (p 1 - p 1 ^ 3 / 3) ^ 2| ≤ 1008 * α := by
    have ha : |p 0 ^ 2 - 1| ≤ 7 := by
      calc |p 0 ^ 2 - 1| ≤ |p 0 ^ 2| + |(1 : ℝ)| := abs_sub _ _
        _ = p 0 ^ 2 + 1 := by rw [abs_of_nonneg (sq_nonneg (p 0)), abs_one]
        _ ≤ 7 := by linarith
    have hsq_abs : |(p 1 - p 1 ^ 3 / 3) ^ 2| = (p 1 - p 1 ^ 3 / 3) ^ 2 :=
      abs_of_nonneg (sq_nonneg _)
    rw [abs_mul, hsq_abs]
    have hprod : |p 0 ^ 2 - 1| * (p 1 - p 1 ^ 3 / 3) ^ 2 ≤ 1008 :=
      (mul_le_mul ha (annulus_cubic_sq_le hp1) (sq_nonneg _) (by norm_num)).trans_eq (by norm_num)
    nlinarith
  have hrem1 : |(p 1 ^ 2 - 1) * (p 0 - p 0 ^ 3 / 3) ^ 2| ≤ 1008 * α := by
    have ha : |p 1 ^ 2 - 1| ≤ 7 := by
      calc |p 1 ^ 2 - 1| ≤ |p 1 ^ 2| + |(1 : ℝ)| := abs_sub _ _
        _ = p 1 ^ 2 + 1 := by rw [abs_of_nonneg (sq_nonneg (p 1)), abs_one]
        _ ≤ 7 := by linarith
    have hsq_abs : |(p 0 - p 0 ^ 3 / 3) ^ 2| = (p 0 - p 0 ^ 3 / 3) ^ 2 :=
      abs_of_nonneg (sq_nonneg _)
    rw [abs_mul, hsq_abs]
    have hprod : |p 1 ^ 2 - 1| * (p 0 - p 0 ^ 3 / 3) ^ 2 ≤ 1008 :=
      (mul_le_mul ha (annulus_cubic_sq_le hp0) (sq_nonneg _) (by norm_num)).trans_eq (by norm_num)
    nlinarith
  linarith [(abs_le.mp hcross).1, (abs_le.mp hrem0).1, (abs_le.mp hrem1).1]

private lemma norm_sq_driftVec_le_of_mem_annulus {α : ℝ} (hα : 9 ≤ α)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ annulus) :
    ‖driftVec α p‖ ^ 2 ≤ 20 * α ^ 2 := by
  obtain ⟨_, hhi, _, _, hp0, hp1, _⟩ := annulus_coord_bounds hp
  have hsum_sq : p 0 ^ 2 + p 1 ^ 2 ≤ 6 := (norm_sq_eq_sum_sq p).symm.trans_le hhi
  have hc0 := annulus_cubic_sq_le hp0
  have hc1 := annulus_cubic_sq_le hp1
  rw [norm_sq_eq_sum_sq, driftVec_apply_zero, driftVec_apply_one]
  have h0 : (-α * p 1 + p 0 - p 0 ^ 3 / 3) ^ 2 ≤
      2 * α ^ 2 * p 1 ^ 2 + 2 * (p 0 - p 0 ^ 3 / 3) ^ 2 := by
    nlinarith [sq_nonneg (-α * p 1 - (p 0 - p 0 ^ 3 / 3))]
  have h1 : (α * p 0 + p 1 - p 1 ^ 3 / 3) ^ 2 ≤
      2 * α ^ 2 * p 0 ^ 2 + 2 * (p 1 - p 1 ^ 3 / 3) ^ 2 := by
    nlinarith [sq_nonneg (α * p 0 - (p 1 - p 1 ^ 3 / 3))]
  have hα_sq : 72 ≤ α ^ 2 := by nlinarith
  have hmul : 2 * α ^ 2 * (p 0 ^ 2 + p 1 ^ 2) ≤ 12 * α ^ 2 := by nlinarith [sq_nonneg α]
  linarith

/-- Uniform lower bound on `normalQuadForm` and upper bound on `‖driftVec α p‖ ^ 2` over the
trapping annulus $\mathcal{A}$ for all sufficiently large $\alpha$. -/
theorem normalQuadForm_lower_bound :
    ∃ C_rem > 0, ∃ α_quad ≥ (1 : ℝ), ∀ α ≥ α_quad, ∀ p ∈ annulus,
      normalQuadForm α p ≥ 3 / 2 * α ^ 2 - C_rem * α ∧
        3 / 2 * α ^ 2 - C_rem * α ≥ α ^ 2 ∧
        ‖driftVec α p‖ ^ 2 ≤ 20 * α ^ 2 := by
  refine ⟨2088, by norm_num, 4176, by norm_num, fun α hα p hp ↦ ?_⟩
  have hlead := annulus_lead_ge hp
  have hrem := annulus_rem_le (α := α) (by linarith) hp
  have hlead_mul : 3 / 2 * α ^ 2 ≤ α ^ 2 * (p 0 ^ 4 + p 1 ^ 4 - p 0 ^ 2 - p 1 ^ 2) := by
    nlinarith [sq_nonneg α]
  have hquad_lb : normalQuadForm α p ≥ 3 / 2 * α ^ 2 - 2088 * α := by
    rw [normalQuadForm_expansion]
    linarith
  have hquad_half : 3 / 2 * α ^ 2 - 2088 * α ≥ α ^ 2 := by nlinarith
  exact ⟨hquad_lb, hquad_half, norm_sq_driftVec_le_of_mem_annulus (by linarith) hp⟩

/-! ### Uniform positive Federer reach of periodic orbits in $\mathcal{A}$ -/

private noncomputable def polarPt (r θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planarPt (r * Real.cos θ) (r * Real.sin θ)

private lemma norm_sq_polarPt_sub (r₁ r₂ θ₁ θ₂ : ℝ) :
    ‖polarPt r₂ θ₂ - polarPt r₁ θ₁‖ ^ 2 =
      (r₂ - r₁) ^ 2 + 4 * r₁ * r₂ * Real.sin ((θ₂ - θ₁) / 2) ^ 2 := by
  simp only [norm_sq_eq_sum_sq, PiLp.sub_apply, polarPt, planarPt_apply_zero, planarPt_apply_one]
  have hcos_sub : Real.cos θ₂ * Real.cos θ₁ + Real.sin θ₂ * Real.sin θ₁ =
      Real.cos (θ₂ - θ₁) := (Real.cos_sub θ₂ θ₁).symm
  have hcos_half : Real.cos (θ₂ - θ₁) = 1 - 2 * Real.sin ((θ₂ - θ₁) / 2) ^ 2 := by
    have h2 : θ₂ - θ₁ = 2 * ((θ₂ - θ₁) / 2) := by ring
    conv_lhs => rw [h2]
    rw [Real.cos_two_mul', Real.cos_sq']
    ring
  calc (r₂ * Real.cos θ₂ - r₁ * Real.cos θ₁) ^ 2 + (r₂ * Real.sin θ₂ - r₁ * Real.sin θ₁) ^ 2
    _ = r₂ ^ 2 * (Real.cos θ₂ ^ 2 + Real.sin θ₂ ^ 2) +
          r₁ ^ 2 * (Real.cos θ₁ ^ 2 + Real.sin θ₁ ^ 2) -
          2 * r₁ * r₂ * (Real.cos θ₂ * Real.cos θ₁ + Real.sin θ₂ * Real.sin θ₁) := by ring
    _ = r₂ ^ 2 * 1 + r₁ ^ 2 * 1 - 2 * r₁ * r₂ * Real.cos (θ₂ - θ₁) := by
          rw [Real.cos_sq_add_sin_sq θ₂, Real.cos_sq_add_sin_sq θ₁, hcos_sub]
    _ = (r₂ - r₁) ^ 2 + 4 * r₁ * r₂ * Real.sin ((θ₂ - θ₁) / 2) ^ 2 := by
          rw [hcos_half]; ring

private lemma chord_sq_lower_bound {r₁ r₂ θ₁ θ₂ : ℝ}
    (hr₁ : Real.sqrt 3 ≤ r₁) (hr₂ : Real.sqrt 3 ≤ r₂) (hθ : |θ₂ - θ₁| ≤ Real.pi) :
    (12 / Real.pi ^ 2) * (θ₂ - θ₁) ^ 2 ≤ ‖polarPt r₂ θ₂ - polarPt r₁ θ₁‖ ^ 2 := by
  set φ : ℝ := (θ₂ - θ₁) / 2
  have hφ_abs : |φ| ≤ Real.pi / 2 := by
    dsimp [φ]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hjordan : (2 / Real.pi) * |φ| ≤ |Real.sin φ| := by
    have hsin := Real.mul_le_sin (abs_nonneg φ) hφ_abs
    rcases le_total 0 φ with hφ | hφ
    · rw [abs_of_nonneg hφ] at hsin ⊢
      exact hsin.trans (le_abs_self _)
    · rw [abs_of_nonpos hφ, Real.sin_neg] at hsin
      rw [abs_of_nonpos hφ]
      linarith [neg_le_abs (Real.sin φ)]
  have hsin_sq : (θ₂ - θ₁) ^ 2 / Real.pi ^ 2 ≤ Real.sin φ ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hjordan 2
    rw [sq_abs] at hsq
    calc (θ₂ - θ₁) ^ 2 / Real.pi ^ 2 = (2 / Real.pi * |φ|) ^ 2 := by
          rw [mul_pow, sq_abs]; dsimp [φ]; ring
      _ ≤ Real.sin φ ^ 2 := hsq
  have hr12 : 3 ≤ r₁ * r₂ := by
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 3]
  dsimp [φ] at hsin_sq
  have h12 : (12 / Real.pi ^ 2) * (θ₂ - θ₁) ^ 2 ≤ 12 * Real.sin ((θ₂ - θ₁) / 2) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hsin_sq (by norm_num : (0 : ℝ) ≤ 12)
    linarith [show 12 * ((θ₂ - θ₁) ^ 2 / Real.pi ^ 2) =
      (12 / Real.pi ^ 2) * (θ₂ - θ₁) ^ 2 by ring]
  rw [norm_sq_polarPt_sub]
  nlinarith [sq_nonneg (r₂ - r₁), sq_nonneg (Real.sin ((θ₂ - θ₁) / 2))]

private noncomputable def angVelPt (α : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  α + (p 0 * p 1 * (p 0 ^ 2 - p 1 ^ 2)) / (3 * ‖p‖ ^ 2)

private lemma angVelPt_bounds {α : ℝ} (hα : 1 ≤ α) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ annulus) :
    1 / 4 ≤ angVelPt α p ∧ α - 3 / 4 ≤ angVelPt α p ∧ angVelPt α p ≤ α + 3 / 4 := by
  obtain ⟨hlo, hhi, _, _, _, _, _⟩ := annulus_coord_bounds hp
  have hsum_sq : p 0 ^ 2 + p 1 ^ 2 = ‖p‖ ^ 2 := (norm_sq_eq_sum_sq p).symm
  have hsq_bound : 16 * (p 0 * p 1 * (p 0 ^ 2 - p 1 ^ 2)) ^ 2 ≤ (9 * ‖p‖ ^ 2) ^ 2 := by
    have hid : (p 0 ^ 2 + p 1 ^ 2) ^ 4 - 8 * (p 0 * p 1 * (p 0 ^ 2 - p 1 ^ 2)) ^ 2 =
        (p 0 ^ 2 - p 1 ^ 2) ^ 4 + 16 * (p 0 ^ 2 * p 1 ^ 2) ^ 2 := by ring
    have hnonneg : 0 ≤ (p 0 ^ 2 - p 1 ^ 2) ^ 4 + 16 * (p 0 ^ 2 * p 1 ^ 2) ^ 2 := by positivity
    have hpow8 : (p 0 ^ 2 + p 1 ^ 2) ^ 4 = ‖p‖ ^ 4 * ‖p‖ ^ 4 := by rw [hsum_sq]; ring
    have h8 : 8 * (p 0 * p 1 * (p 0 ^ 2 - p 1 ^ 2)) ^ 2 ≤ ‖p‖ ^ 4 * ‖p‖ ^ 4 := by linarith
    have hnorm4 : ‖p‖ ^ 4 ≤ 36 := by
      have hsq4 : ‖p‖ ^ 4 = (‖p‖ ^ 2) ^ 2 := by ring
      rw [hsq4]; nlinarith [sq_nonneg (‖p‖ ^ 2)]
    have hnorm8 : ‖p‖ ^ 4 * ‖p‖ ^ 4 ≤ 36 * ‖p‖ ^ 4 :=
      mul_le_mul_of_nonneg_right hnorm4 (by positivity)
    have hsq81 : (9 * ‖p‖ ^ 2) ^ 2 = 81 * ‖p‖ ^ 4 := by ring
    linarith [sq_nonneg (‖p‖ ^ 2)]
  have hnum_le : 4 * |p 0 * p 1 * (p 0 ^ 2 - p 1 ^ 2)| ≤ 9 * ‖p‖ ^ 2 := by
    have h1 : (4 * |p 0 * p 1 * (p 0 ^ 2 - p 1 ^ 2)|) ^ 2 ≤ (9 * ‖p‖ ^ 2) ^ 2 := by
      rw [mul_pow, sq_abs]
      nlinarith [sq_nonneg (p 0 * p 1 * (p 0 ^ 2 - p 1 ^ 2))]
    nlinarith [abs_nonneg (p 0 * p 1 * (p 0 ^ 2 - p 1 ^ 2)), sq_nonneg ‖p‖]
  have hq_abs : |(p 0 * p 1 * (p 0 ^ 2 - p 1 ^ 2)) / (3 * ‖p‖ ^ 2)| ≤ 3 / 4 := by
    rw [abs_div, abs_of_pos (by linarith : 0 < 3 * ‖p‖ ^ 2), div_le_iff₀ (by linarith)]
    linarith
  rcases abs_le.mp hq_abs with ⟨hq1, hq2⟩
  dsimp [angVelPt]
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma hasDerivAt_det_coord {α : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsDetTrajectory α γ) (i : Fin 2) (t : ℝ) :
    HasDerivAt (fun u ↦ γ u i) (driftVec α (γ t) i) t :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t (hγ t)

private lemma hasDerivAt_norm_sq_of_det {α : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsDetTrajectory α γ) (t : ℝ) :
    HasDerivAt (fun u ↦ ‖γ u‖ ^ 2)
      (2 * ‖γ t‖ ^ 2 - 2 / 3 * (γ t 0 ^ 4 + γ t 1 ^ 4)) t := by
  have h0 := hasDerivAt_det_coord hγ 0 t
  have h1 := hasDerivAt_det_coord hγ 1 t
  refine (((h0.pow 2).add (h1.pow 2)).congr_of_eventuallyEq
    (.of_forall fun u ↦ norm_sq_eq_sum_sq (γ u))).congr_deriv ?_
  simp only [driftVec_apply_zero, driftVec_apply_one, norm_sq_eq_sum_sq]
  ring

private noncomputable def radVelPt (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (‖p‖ ^ 2 - (p 0 ^ 4 + p 1 ^ 4) / 3) / ‖p‖

private lemma hasDerivAt_norm_of_det {α : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsDetTrajectory α γ) {t : ℝ} (ht_ne : γ t ≠ 0) :
    HasDerivAt (fun u ↦ ‖γ u‖) (radVelPt (γ t)) t := by
  have hr_pos : 0 < ‖γ t‖ := norm_pos_iff.mpr ht_ne
  have hsq := hasDerivAt_norm_sq_of_det hγ t
  have hpow := hsq.rpow_const (p := (1 / 2 : ℝ)) (Or.inl (pow_ne_zero 2 hr_pos.ne'))
  have heq : ∀ x, (‖γ x‖ ^ 2) ^ (1 / 2 : ℝ) = ‖γ x‖ := fun x ↦
    (Real.sqrt_eq_rpow (‖γ x‖ ^ 2)).symm.trans (Real.sqrt_sq (norm_nonneg (γ x)))
  refine (hpow.congr_of_eventuallyEq (.of_forall fun x ↦ (heq x).symm)).congr_deriv ?_
  have hrpow_half : (‖γ t‖ ^ 2) ^ (1 / 2 - 1 : ℝ) = ‖γ t‖⁻¹ := by
    have h1 : (1 / 2 - 1 : ℝ) = -(1 / 2 : ℝ) := by norm_num
    rw [h1, Real.rpow_neg (sq_nonneg _), heq t]
  rw [hrpow_half]
  dsimp [radVelPt]
  field_simp [hr_pos.ne']

private noncomputable def orbitAngle (α : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  Complex.arg (γ 0 0 + γ 0 1 * Complex.I) + ∫ s in (0 : ℝ)..t, angVelPt α (γ s)

private lemma orbitAngle_zero (α : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    orbitAngle α γ 0 = Complex.arg (γ 0 0 + γ 0 1 * Complex.I) := by
  simp [orbitAngle]

private lemma continuous_angVelPt_comp {α : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsDetTrajectory α γ) (hne : ∀ t, γ t ≠ 0) :
    Continuous (fun s ↦ angVelPt α (γ s)) := by
  have hc := hγ.continuous
  have hc0 : Continuous (fun s ↦ γ s 0) := (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp hc
  have hc1 : Continuous (fun s ↦ γ s 1) := (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp hc
  refine continuous_const.add (((hc0.mul hc1).mul ((hc0.pow 2).sub (hc1.pow 2))).div
    (continuous_const.mul (hc.norm.pow 2)) fun s ↦ ?_)
  exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hne s)))

private lemma hasDerivAt_orbitAngle {α : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsDetTrajectory α γ) (hne : ∀ t, γ t ≠ 0) (t : ℝ) :
    HasDerivAt (orbitAngle α γ) (angVelPt α (γ t)) t := by
  have hcont := continuous_angVelPt_comp hγ hne
  have hderiv := intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable 0 t) (hcont.stronglyMeasurableAtFilter volume (𝓝 t))
    hcont.continuousAt
  exact hderiv.const_add _

private lemma periodic_traj_shift_eq {α : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsDetTrajectory α γ) {T : ℝ} (hT : 0 < T) (hper : Function.Periodic γ T)
    {t₁ t₂ : ℝ} (heq : γ t₁ = γ t₂) (s : ℝ) :
    γ (t₁ + s) = γ (t₂ + s) := by
  have hnat : ∀ n : ℕ, ∀ u : ℝ, γ (u + (n : ℝ) * T) = γ u := by
    intro n
    induction n with
    | zero => intro u; simp
    | succ n ih =>
      intro u
      have h1 : u + ((n + 1 : ℕ) : ℝ) * T = (u + (n : ℝ) * T) + T := by push_cast; ring
      rw [h1, hper, ih]
  obtain ⟨n, hn⟩ := exists_nat_gt ((|t₁| + |t₂| + |s|) / T)
  have hmul : |t₁| + |t₂| + |s| < (n : ℝ) * T := (div_lt_iff₀ hT).mp hn
  have h1_nn : 0 ≤ t₁ + (n : ℝ) * T := by linarith [neg_abs_le t₁, abs_nonneg t₂, abs_nonneg s]
  have h2_nn : 0 ≤ t₂ + (n : ℝ) * T := by linarith [neg_abs_le t₂, abs_nonneg t₁, abs_nonneg s]
  have hs_nn : 0 ≤ s + (n : ℝ) * T := by linarith [neg_abs_le s, abs_nonneg t₁, abs_nonneg t₂]
  have hfwd : IsForwardDetTrajectory α γ :=
    (isForwardDetTrajectory_iff α γ).mpr fun u _ ↦ (hγ u).hasDerivWithinAt
  have hdet_eq : ∀ u ≥ 0, γ u = detTrajectory α (γ 0) u := fun u hu ↦
    eqOn_detTrajectory_of_isForwardDetTrajectory rfl hfwd hu
  have hflow1 : γ (t₁ + (n : ℝ) * T + (s + (n : ℝ) * T)) =
      detTrajectory α (γ (t₁ + (n : ℝ) * T)) (s + (n : ℝ) * T) := by
    rw [hdet_eq _ (add_nonneg h1_nn hs_nn), detTrajectory_add α (γ 0) h1_nn hs_nn,
      ← hdet_eq _ h1_nn]
  have hflow2 : γ (t₂ + (n : ℝ) * T + (s + (n : ℝ) * T)) =
      detTrajectory α (γ (t₂ + (n : ℝ) * T)) (s + (n : ℝ) * T) := by
    rw [hdet_eq _ (add_nonneg h2_nn hs_nn), detTrajectory_add α (γ 0) h2_nn hs_nn,
      ← hdet_eq _ h2_nn]
  have hshift1 : γ (t₁ + s) = γ (t₁ + (n : ℝ) * T + (s + (n : ℝ) * T)) := by
    have h2n : t₁ + (n : ℝ) * T + (s + (n : ℝ) * T) = (t₁ + s) + ((2 * n : ℕ) : ℝ) * T := by
      push_cast; ring
    rw [h2n, hnat (2 * n) (t₁ + s)]
  have hshift2 : γ (t₂ + s) = γ (t₂ + (n : ℝ) * T + (s + (n : ℝ) * T)) := by
    have h2n : t₂ + (n : ℝ) * T + (s + (n : ℝ) * T) = (t₂ + s) + ((2 * n : ℕ) : ℝ) * T := by
      push_cast; ring
    rw [h2n, hnat (2 * n) (t₂ + s)]
  rw [hshift1, hshift2, hflow1, hflow2, hnat n t₁, hnat n t₂, heq]

private lemma orbitAngle_shift_const {α : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsDetTrajectory α γ) (hne : ∀ t, γ t ≠ 0) {P : ℝ} (hper : ∀ t, γ (t + P) = γ t)
    (t : ℝ) :
    orbitAngle α γ (t + P) - orbitAngle α γ t = orbitAngle α γ P - orbitAngle α γ 0 := by
  let g : ℝ → ℝ := fun s ↦ orbitAngle α γ (s + P) - orbitAngle α γ s
  have hg_deriv : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦ by
    have h1 : HasDerivAt (fun u ↦ orbitAngle α γ (u + P)) (angVelPt α (γ (s + P))) s := by
      simpa [Function.comp_def] using
        (hasDerivAt_orbitAngle hγ hne (s + P)).comp s ((hasDerivAt_id s).add_const P)
    have hsub := h1.sub (hasDerivAt_orbitAngle hγ hne s)
    rw [hper s, sub_self] at hsub
    exact hsub
  have hg_cont : Continuous g :=
    continuous_iff_continuousAt.mpr fun s ↦ (hg_deriv s).continuousAt
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg convex_univ hg_cont.continuousOn
    (fun s _ ↦ (hg_deriv s).hasDerivWithinAt) (fun _ _ ↦ le_rfl)
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos convex_univ hg_cont.continuousOn
    (fun s _ ↦ (hg_deriv s).hasDerivWithinAt) (fun _ _ ↦ le_rfl)
  rcases le_total 0 t with ht | ht
  · have h1 := hanti (mem_univ 0) (mem_univ t) ht
    have h2 := hmono (mem_univ 0) (mem_univ t) ht
    dsimp [g] at h1 h2
    rw [zero_add] at h1 h2
    exact le_antisymm h1 h2
  · have h1 := hmono (mem_univ t) (mem_univ 0) ht
    have h2 := hanti (mem_univ t) (mem_univ 0) ht
    dsimp [g] at h1 h2
    rw [zero_add] at h1 h2
    exact le_antisymm h1 h2

private lemma orbit_eq_polarPt {α : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsDetTrajectory α γ) {T : ℝ} (hT : 0 < T) (hper : Function.Periodic γ T)
    (hne : ∀ t, γ t ≠ 0) (t : ℝ) :
    γ t = polarPt ‖γ t‖ (orbitAngle α γ t) := by
  have hfwd : IsForwardDetTrajectory α γ :=
    (isForwardDetTrajectory_iff α γ).mpr fun u _ ↦ (hγ u).hasDerivWithinAt
  have hdet_eq : ∀ u ≥ 0, γ u = detTrajectory α (γ 0) u := fun u hu ↦
    eqOn_detTrajectory_of_isForwardDetTrajectory rfl hfwd hu
  have hang_eq : ∀ u ≥ 0, orbitAngle α γ u = detAngle α (γ 0) u := by
    intro u hu
    let d : ℝ → ℝ := fun s ↦ orbitAngle α γ s - detAngle α (γ 0) s
    have hd_cont : ContinuousOn d (Set.Icc 0 u) :=
      ((continuous_iff_continuousAt.mpr fun s ↦
        (hasDerivAt_orbitAngle hγ hne s).continuousAt).continuousOn).sub
        ((continuousOn_detAngle (hne 0)).mono Set.Icc_subset_Ici_self)
    have hd_deriv : ∀ s ∈ interior (Set.Icc 0 u),
        HasDerivWithinAt d 0 (interior (Set.Icc 0 u)) s := by
      intro s hs
      rw [interior_Icc] at hs
      have h1 := (hasDerivAt_orbitAngle hγ hne s).hasDerivWithinAt
        (s := interior (Set.Icc 0 u))
      have h2 := (hasDerivAt_detAngle (α := α) (hne 0) hs.1).hasDerivWithinAt
        (s := interior (Set.Icc 0 u))
      refine ((h1.sub h2).mono (fun _ hr ↦ hr)).congr_deriv ?_
      have heq_s : γ s = detTrajectory α (γ 0) s := hdet_eq s hs.1.le
      dsimp [angVelPt]
      rw [heq_s, sub_self]
    have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 u) hd_cont hd_deriv
      (fun _ _ ↦ le_rfl)
    have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 u) hd_cont hd_deriv
      (fun _ _ ↦ le_rfl)
    have hd0 : d 0 = 0 := by
      dsimp [d]
      rw [orbitAngle_zero, detAngle_zero, sub_self]
    have hdu : d u = 0 :=
      le_antisymm ((hanti ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hu).trans_eq hd0)
        (hd0.symm.trans_le (hmono ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hu))
    exact sub_eq_zero.mp hdu
  have hnonneg : ∀ u ≥ 0, γ u = polarPt ‖γ u‖ (orbitAngle α γ u) := fun u hu ↦ by
    rw [hdet_eq u hu, hang_eq u hu]
    exact detTrajectory_eq_polar (hne 0) hu
  have hγT : γ T = γ 0 := by simpa using hper 0
  have hT_polar := hnonneg T hT.le
  rw [hγT] at hT_polar
  have h0_polar := hnonneg 0 le_rfl
  have hr0_ne : ‖γ 0‖ ≠ 0 := norm_ne_zero_iff.mpr (hne 0)
  have hcos : Real.cos (orbitAngle α γ T) = Real.cos (orbitAngle α γ 0) := by
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) (hT_polar.symm.trans h0_polar)
    simp only [polarPt, planarPt_apply_zero] at h0
    exact mul_left_cancel₀ hr0_ne h0
  have hsin : Real.sin (orbitAngle α γ T) = Real.sin (orbitAngle α γ 0) := by
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) (hT_polar.symm.trans h0_polar)
    simp only [polarPt, planarPt_apply_one] at h1
    exact mul_left_cancel₀ hr0_ne h1
  have hexp : Complex.exp ((orbitAngle α γ T : ℂ) * Complex.I) =
      Complex.exp ((orbitAngle α γ 0 : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, ← Complex.ofReal_sin, hcos, hsin]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hk_real : orbitAngle α γ T - orbitAngle α γ 0 = (k : ℝ) * (2 * Real.pi) := by
    have him := congrArg Complex.im hk
    simp at him
    linarith
  have hnat_step : ∀ n : ℕ, ∀ u : ℝ,
      γ (u + (n : ℝ) * T) = γ u ∧
        orbitAngle α γ (u + (n : ℝ) * T) =
          orbitAngle α γ u + ((n : ℝ) * (k : ℝ)) * (2 * Real.pi) := by
    intro n
    induction n with
    | zero => intro u; simp
    | succ n ih =>
      intro u
      have h1 : u + ((n + 1 : ℕ) : ℝ) * T = (u + (n : ℝ) * T) + T := by push_cast; ring
      rw [h1, hper, (ih u).1]
      refine ⟨rfl, ?_⟩
      have hshift := orbitAngle_shift_const hγ hne hper (u + (n : ℝ) * T)
      have hih2 := (ih u).2
      push_cast
      linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (|t| / T)
  have htn : 0 ≤ t + (n : ℝ) * T := by
    have hmul : |t| < (n : ℝ) * T := (div_lt_iff₀ hT).mp hn
    linarith [neg_abs_le t]
  obtain ⟨hγ_per, hang_per⟩ := hnat_step n t
  have hpol := hnonneg (t + (n : ℝ) * T) htn
  rw [hγ_per, hang_per] at hpol
  have hcos_n : Real.cos (orbitAngle α γ t + ((n : ℝ) * (k : ℝ)) * (2 * Real.pi)) =
      Real.cos (orbitAngle α γ t) := by
    have hmul_int : ((n : ℝ) * (k : ℝ)) * (2 * Real.pi) = ((n * k : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast; ring
    rw [hmul_int]
    exact Real.cos_add_int_mul_two_pi _ _
  have hsin_n : Real.sin (orbitAngle α γ t + ((n : ℝ) * (k : ℝ)) * (2 * Real.pi)) =
      Real.sin (orbitAngle α γ t) := by
    have hmul_int : ((n : ℝ) * (k : ℝ)) * (2 * Real.pi) = ((n * k : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast; ring
    rw [hmul_int]
    exact Real.sin_add_int_mul_two_pi _ _
  simpa only [polarPt, hcos_n, hsin_n] using hpol

private lemma polarPt_eq_iff_norm_eq {r₁ r₂ θ₁ θ₂ : ℝ} (hθ : θ₂ = θ₁ + 2 * Real.pi) :
    polarPt r₂ θ₂ = polarPt r₁ θ₁ ↔ r₂ = r₁ := by
  have hcos : Real.cos θ₂ = Real.cos θ₁ := by rw [hθ]; exact Real.cos_add_two_pi θ₁
  have hsin : Real.sin θ₂ = Real.sin θ₁ := by rw [hθ]; exact Real.sin_add_two_pi θ₁
  simp only [polarPt, planarPt_eq_iff, hcos, hsin]
  refine ⟨fun ⟨hc, hs⟩ ↦ ?_, fun h ↦ ⟨by rw [h], by rw [h]⟩⟩
  by_cases hcz : Real.cos θ₁ = 0
  · have hsz : Real.sin θ₁ ≠ 0 := by
      intro hsz
      have h1 := Real.cos_sq_add_sin_sq θ₁
      rw [hcz, hsz] at h1
      norm_num at h1
    exact mul_right_cancel₀ hsz hs
  · exact mul_right_cancel₀ hcz hc

private noncomputable def orbitAngleOrderIsoData {α : ℝ} (hα : 1 ≤ α)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : IsDetTrajectory α γ) (hγA : ∀ t, γ t ∈ annulus) :
    { e : ℝ ≃o ℝ // ∀ t, e t = orbitAngle α γ t } := by
  have hne : ∀ t, γ t ≠ 0 := fun t ↦ (annulus_coord_bounds (hγA t)).2.2.2.2.2.2
  have hvel : ∀ t, 1 / 4 ≤ angVelPt α (γ t) := fun t ↦ (angVelPt_bounds hα (hγA t)).1
  have hmono : StrictMono (orbitAngle α γ) :=
    strictMono_of_deriv_pos fun t ↦ by
      rw [(hasDerivAt_orbitAngle hγ hne t).deriv]
      linarith [hvel t]
  have hcont : Continuous (orbitAngle α γ) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_orbitAngle hγ hne t).continuousAt
  have htop : Tendsto (orbitAngle α γ) atTop atTop := by
    have hge : ∀ s ∈ Set.Ici (0 : ℝ),
        orbitAngle α γ 0 + (1 / 4) * s ≤ orbitAngle α γ s := by
      have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (hcont.sub (continuous_const.mul continuous_id)).continuousOn
        (fun s _ ↦ ((hasDerivAt_orbitAngle hγ hne s).sub
          (((hasDerivAt_id s).const_mul (1 / 4 : ℝ)).congr_deriv (mul_one _))).hasDerivWithinAt)
        (fun s _ ↦ by linarith [hvel s])
      intro s hs
      have h0 := hm (by simp) hs hs
      simp only [Pi.sub_apply, Pi.mul_apply, id_eq] at h0
      linarith
    refine tendsto_atTop_mono' atTop (eventually_ge_atTop (0 : ℝ) |>.mono fun s hs ↦ ?_)
      ((tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 4)).atTop_add
        (tendsto_const_nhds (x := orbitAngle α γ 0)))
    simp only [id_eq]
    linarith [hge s hs]
  have hbot : Tendsto (orbitAngle α γ) atBot atBot := by
    have hle : ∀ s ∈ Set.Iic (0 : ℝ),
        orbitAngle α γ s ≤ orbitAngle α γ 0 + (1 / 4) * s := by
      have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iic 0)
        (hcont.sub (continuous_const.mul continuous_id)).continuousOn
        (fun s _ ↦ ((hasDerivAt_orbitAngle hγ hne s).sub
          (((hasDerivAt_id s).const_mul (1 / 4 : ℝ)).congr_deriv (mul_one _))).hasDerivWithinAt)
        (fun s _ ↦ by linarith [hvel s])
      intro s hs
      have h0 := hm hs (by simp) hs
      simp only [Pi.sub_apply, Pi.mul_apply, id_eq] at h0
      linarith
    refine tendsto_atBot_mono' atBot (eventually_le_atBot (0 : ℝ) |>.mono fun s hs ↦ ?_)
      ((tendsto_id.const_mul_atBot (by norm_num : (0 : ℝ) < 1 / 4)).atBot_add
        (tendsto_const_nhds (x := orbitAngle α γ 0)))
    simp only [id_eq]
    linarith [hle s hs]
  exact ⟨hmono.orderIsoOfSurjective (orbitAngle α γ) (hcont.surjective htop hbot),
    fun t ↦ congrFun (StrictMono.coe_orderIsoOfSurjective (orbitAngle α γ) _ _) t⟩

private noncomputable def orbitAngleOrderIso {α : ℝ} (hα : 1 ≤ α)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : IsDetTrajectory α γ) (hγA : ∀ t, γ t ∈ annulus) :
    ℝ ≃o ℝ :=
  (orbitAngleOrderIsoData hα hγ hγA).1

private lemma orbitAngleOrderIso_apply {α : ℝ} (hα : 1 ≤ α)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : IsDetTrajectory α γ) (hγA : ∀ t, γ t ∈ annulus)
    (t : ℝ) :
    orbitAngleOrderIso hα hγ hγA t = orbitAngle α γ t :=
  (orbitAngleOrderIsoData hα hγ hγA).2 t

private lemma hasDerivAt_orbitTime {α : ℝ} (hα : 1 ≤ α) {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsDetTrajectory α γ) (hγA : ∀ t, γ t ∈ annulus) (θ : ℝ) :
    HasDerivAt (orbitAngleOrderIso hα hγ hγA).symm
      ((angVelPt α (γ ((orbitAngleOrderIso hα hγ hγA).symm θ)))⁻¹) θ := by
  let e := orbitAngleOrderIso hα hγ hγA
  have hne : ∀ t, γ t ≠ 0 := fun t ↦ (annulus_coord_bounds (hγA t)).2.2.2.2.2.2
  have hvel : 1 / 4 ≤ angVelPt α (γ (e.symm θ)) :=
    (angVelPt_bounds hα (hγA (e.symm θ))).1
  refine (hasDerivAt_orbitAngle hγ hne (e.symm θ)).of_local_left_inverse
    e.symm.continuous.continuousAt (by linarith) (Eventually.of_forall fun y ↦ ?_)
  rw [← orbitAngleOrderIso_apply hα hγ hγA]
  exact e.apply_symm_apply y

private lemma orbit_radius_two_pi_periodic {α : ℝ} (hα : 1 ≤ α)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : IsDetTrajectory α γ) {T : ℝ} (hT : 0 < T)
    (hper : Function.Periodic γ T) (hγA : ∀ t, γ t ∈ annulus) (θ : ℝ) :
    ‖γ ((orbitAngleOrderIso hα hγ hγA).symm (θ + 2 * Real.pi))‖ =
      ‖γ ((orbitAngleOrderIso hα hγ hγA).symm θ)‖ := by
  let e := orbitAngleOrderIso hα hγ hγA
  let τ : ℝ → ℝ := e.symm
  have hne : ∀ t, γ t ≠ 0 := fun t ↦ (annulus_coord_bounds (hγA t)).2.2.2.2.2.2
  let Δ : ℝ → ℝ := fun φ ↦ ‖γ (τ (φ + 2 * Real.pi))‖ - ‖γ (τ φ)‖
  have hΔ_cont : Continuous Δ :=
    (hγ.continuous.comp (e.symm.continuous.comp (continuous_id.add continuous_const))).norm.sub
      (hγ.continuous.comp e.symm.continuous).norm
  have hprop : ∀ φ₀ : ℝ, Δ φ₀ = 0 → ∀ φ : ℝ, Δ φ = 0 := by
    intro φ₀ hφ₀ φ
    have hnorm_eq : ‖γ (τ (φ₀ + 2 * Real.pi))‖ = ‖γ (τ φ₀)‖ := sub_eq_zero.mp hφ₀
    have hpol1 := orbit_eq_polarPt hγ hT hper hne (τ (φ₀ + 2 * Real.pi))
    have hpol2 := orbit_eq_polarPt hγ hT hper hne (τ φ₀)
    have he1 : orbitAngle α γ (τ (φ₀ + 2 * Real.pi)) = φ₀ + 2 * Real.pi := by
      rw [← orbitAngleOrderIso_apply hα hγ hγA]
      exact e.apply_symm_apply (φ₀ + 2 * Real.pi)
    have he2 : orbitAngle α γ (τ φ₀) = φ₀ := by
      rw [← orbitAngleOrderIso_apply hα hγ hγA]
      exact e.apply_symm_apply φ₀
    rw [he1] at hpol1
    rw [he2] at hpol2
    have hγ_eq : γ (τ (φ₀ + 2 * Real.pi)) = γ (τ φ₀) := by
      rw [hpol1, hpol2]
      exact (polarPt_eq_iff_norm_eq rfl).mpr hnorm_eq
    let P : ℝ := τ (φ₀ + 2 * Real.pi) - τ φ₀
    have hP_per : ∀ s : ℝ, γ (s + P) = γ s := fun s ↦ by
      have hs1 : s + P = τ (φ₀ + 2 * Real.pi) + (s - τ φ₀) := by dsimp [P]; ring
      have hs2 : s = τ φ₀ + (s - τ φ₀) := by ring
      rw [hs1, periodic_traj_shift_eq hγ hT hper hγ_eq (s - τ φ₀), ← hs2]
    have hang_P : ∀ s : ℝ, orbitAngle α γ (s + P) = orbitAngle α γ s + 2 * Real.pi := by
      intro s
      have hc := orbitAngle_shift_const hγ hne hP_per s
      have hc0 := orbitAngle_shift_const hγ hne hP_per (τ φ₀)
      have hτP : τ φ₀ + P = τ (φ₀ + 2 * Real.pi) := by dsimp [P]; ring
      rw [hτP, he1, he2] at hc0
      linarith
    have hτ_shift : τ (φ + 2 * Real.pi) = τ φ + P := by
      apply e.injective
      rw [orbitAngleOrderIso_apply hα hγ hγA, orbitAngleOrderIso_apply hα hγ hγA, hang_P]
      have heφ : orbitAngle α γ (τ φ) = φ := by
        rw [← orbitAngleOrderIso_apply hα hγ hγA]
        exact e.apply_symm_apply φ
      have heφ2 : orbitAngle α γ (τ (φ + 2 * Real.pi)) = φ + 2 * Real.pi := by
        rw [← orbitAngleOrderIso_apply hα hγ hγA]
        exact e.apply_symm_apply (φ + 2 * Real.pi)
      linarith
    dsimp [Δ]
    rw [hτ_shift, hP_per, sub_self]
  have hex_zero : ∃ φ₀ : ℝ, Δ φ₀ = 0 := by
    by_contra! hne_zero
    have hγT : γ T = γ 0 := by simpa using hper 0
    have hpolT := orbit_eq_polarPt hγ hT hper hne T
    have hpol0 := orbit_eq_polarPt hγ hT hper hne 0
    rw [hγT] at hpolT
    have hr0_ne : ‖γ 0‖ ≠ 0 := norm_ne_zero_iff.mpr (hne 0)
    have hcos : Real.cos (orbitAngle α γ T) = Real.cos (orbitAngle α γ 0) := by
      have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) (hpolT.symm.trans hpol0)
      simp only [polarPt, planarPt_apply_zero] at h0
      exact mul_left_cancel₀ hr0_ne h0
    have hsin : Real.sin (orbitAngle α γ T) = Real.sin (orbitAngle α γ 0) := by
      have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) (hpolT.symm.trans hpol0)
      simp only [polarPt, planarPt_apply_one] at h1
      exact mul_left_cancel₀ hr0_ne h1
    have hexp : Complex.exp ((orbitAngle α γ T : ℂ) * Complex.I) =
        Complex.exp ((orbitAngle α γ 0 : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, ← Complex.ofReal_sin, hcos, hsin]
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    have hk_real : orbitAngle α γ T - orbitAngle α γ 0 = (k : ℝ) * (2 * Real.pi) := by
      have him := congrArg Complex.im hk
      simp at him
      linarith
    have hang_lt : orbitAngle α γ 0 < orbitAngle α γ T := by
      rw [← orbitAngleOrderIso_apply hα hγ hγA, ← orbitAngleOrderIso_apply hα hγ hγA]
      exact e.strictMono hT
    have hk_pos : (0 : ℝ) < k := by
      have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
      nlinarith
    have hk_ge1 : (1 : ℤ) ≤ k := Int.cast_pos.mp hk_pos
    let m : ℕ := k.toNat
    have hm_pos : 0 < m := by omega
    have hm_cast : (m : ℝ) = (k : ℝ) := by
      have h1 : (k.toNat : ℤ) = k := Int.toNat_of_nonneg (le_trans zero_le_one hk_ge1)
      dsimp [m]
      exact_mod_cast h1
    let f : ℕ → ℝ := fun j ↦ ‖γ (τ (orbitAngle α γ 0 + (j : ℝ) * (2 * Real.pi)))‖
    have hsum_zero : ∑ j ∈ Finset.range m, Δ (orbitAngle α γ 0 + (j : ℝ) * (2 * Real.pi)) = 0 := by
      have hterm : ∀ j : ℕ, Δ (orbitAngle α γ 0 + (j : ℝ) * (2 * Real.pi)) = f (j + 1) - f j := by
        intro j
        have harg : orbitAngle α γ 0 + ((j + 1 : ℕ) : ℝ) * (2 * Real.pi) =
            (orbitAngle α γ 0 + (j : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
        dsimp [Δ, f]
        rw [harg]
      simp_rw [hterm]
      rw [Finset.sum_range_sub f m]
      dsimp [f]
      have hfm : orbitAngle α γ 0 + (m : ℝ) * (2 * Real.pi) = orbitAngle α γ T := by
        rw [hm_cast]; linarith
      have hf0 : orbitAngle α γ 0 + ((0 : ℕ) : ℝ) * (2 * Real.pi) = orbitAngle α γ 0 := by simp
      rw [hfm, hf0]
      have hτT : τ (orbitAngle α γ T) = T := by
        rw [← orbitAngleOrderIso_apply hα hγ hγA]
        exact e.symm_apply_apply T
      have hτ0 : τ (orbitAngle α γ 0) = 0 := by
        rw [← orbitAngleOrderIso_apply hα hγ hγA]
        exact e.symm_apply_apply 0
      rw [hτT, hτ0, hγT, sub_self]
    rcases lt_or_gt_of_ne (hne_zero (orbitAngle α γ 0)) with hneg0 | hpos0
    · have hall_neg : ∀ φ : ℝ, Δ φ < 0 := by
        intro φ
        by_contra! hnonneg
        rcases le_total (orbitAngle α γ 0) φ with hle | hle
        · obtain ⟨φ₀, _, h0⟩ := intermediate_value_Icc hle hΔ_cont.continuousOn
            ⟨hneg0.le, hnonneg⟩
          exact hne_zero φ₀ h0
        · obtain ⟨φ₀, _, h0⟩ := intermediate_value_Icc' hle hΔ_cont.continuousOn
            ⟨hneg0.le, hnonneg⟩
          exact hne_zero φ₀ h0
      have hsum_neg : ∑ j ∈ Finset.range m, Δ (orbitAngle α γ 0 + (j : ℝ) * (2 * Real.pi)) < 0 :=
        Finset.sum_neg (fun j _ ↦ hall_neg _) (Finset.nonempty_range_iff.mpr hm_pos.ne')
      linarith
    · have hall_pos : ∀ φ : ℝ, 0 < Δ φ := by
        intro φ
        by_contra! hnonpos
        rcases le_total (orbitAngle α γ 0) φ with hle | hle
        · obtain ⟨φ₀, _, h0⟩ := intermediate_value_Icc' hle hΔ_cont.continuousOn
            ⟨hnonpos, hpos0.le⟩
          exact hne_zero φ₀ h0
        · obtain ⟨φ₀, _, h0⟩ := intermediate_value_Icc hle hΔ_cont.continuousOn
            ⟨hnonpos, hpos0.le⟩
          exact hne_zero φ₀ h0
      have hsum_pos : 0 < ∑ j ∈ Finset.range m, Δ (orbitAngle α γ 0 + (j : ℝ) * (2 * Real.pi)) :=
        Finset.sum_pos (fun j _ ↦ hall_pos _) (Finset.nonempty_range_iff.mpr hm_pos.ne')
      linarith
  obtain ⟨φ₀, hφ₀⟩ := hex_zero
  exact sub_eq_zero.mp (hprop φ₀ hφ₀ θ)

private lemma orbit_radius_int_two_pi_periodic {α : ℝ} (hα : 1 ≤ α)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : IsDetTrajectory α γ) {T : ℝ} (hT : 0 < T)
    (hper : Function.Periodic γ T) (hγA : ∀ t, γ t ∈ annulus) (θ : ℝ) (z : ℤ) :
    ‖γ ((orbitAngleOrderIso hα hγ hγA).symm (θ + (z : ℝ) * (2 * Real.pi)))‖ =
      ‖γ ((orbitAngleOrderIso hα hγ hγA).symm θ)‖ := by
  have hnat : ∀ n : ℕ, ∀ φ : ℝ,
      ‖γ ((orbitAngleOrderIso hα hγ hγA).symm (φ + (n : ℝ) * (2 * Real.pi)))‖ =
        ‖γ ((orbitAngleOrderIso hα hγ hγA).symm φ)‖ := by
    intro n
    induction n with
    | zero => intro φ; simp
    | succ n ih =>
      intro φ
      have h1 : φ + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) =
          (φ + (n : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
      rw [h1, orbit_radius_two_pi_periodic hα hγ hT hper hγA, ih]
  cases z with
  | ofNat n => simpa using hnat n θ
  | negSucc n =>
    have h1 : θ = (θ + (Int.negSucc n : ℝ) * (2 * Real.pi)) +
        ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
      rw [Int.cast_negSucc]
      push_cast
      ring
    conv_rhs => rw [h1]
    exact (hnat (n + 1) _).symm

private noncomputable def numRPt (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖p‖ ^ 2 - (p 0 ^ 4 + p 1 ^ 4) / 3

private noncomputable def denRPt (α : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  α * ‖p‖ + (p 0 * p 1 * (p 0 ^ 2 - p 1 ^ 2)) / (3 * ‖p‖)

private noncomputable def numRDerivPt (α : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (2 * ‖p‖ ^ 2 - 2 / 3 * (p 0 ^ 4 + p 1 ^ 4)) -
    (4 * p 0 ^ 3 * driftVec α p 0 + 4 * p 1 ^ 3 * driftVec α p 1) / 3

private noncomputable def denRDerivPt (α : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  α * radVelPt p +
    (((driftVec α p 0 * p 1 + p 0 * driftVec α p 1) * (p 0 ^ 2 - p 1 ^ 2) +
        p 0 * p 1 * (2 * p 0 * driftVec α p 0 - 2 * p 1 * driftVec α p 1)) * (3 * ‖p‖) -
      p 0 * p 1 * (p 0 ^ 2 - p 1 ^ 2) * (3 * radVelPt p)) / (3 * ‖p‖) ^ 2

private lemma denRPt_eq_norm_mul_angVelPt {α : ℝ} {p : EuclideanSpace ℝ (Fin 2)} (hp : p ≠ 0) :
    denRPt α p = ‖p‖ * angVelPt α p := by
  have hr_ne : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hp
  dsimp [denRPt, angVelPt]
  field_simp [hr_ne]

private lemma hasDerivAt_numRPt_comp {α : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsDetTrajectory α γ) (t : ℝ) :
    HasDerivAt (fun u ↦ numRPt (γ u)) (numRDerivPt α (γ t)) t := by
  have h0 := hasDerivAt_det_coord hγ 0 t
  have h1 := hasDerivAt_det_coord hγ 1 t
  have hr2 := hasDerivAt_norm_sq_of_det hγ t
  have h4 := ((h0.pow 4).add (h1.pow 4)).div_const 3
  exact (hr2.sub h4).congr_deriv (by dsimp [numRDerivPt])

private lemma hasDerivAt_denRPt_comp {α : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsDetTrajectory α γ) {t : ℝ} (ht_ne : γ t ≠ 0) :
    HasDerivAt (fun u ↦ denRPt α (γ u)) (denRDerivPt α (γ t)) t := by
  have h0 := hasDerivAt_det_coord hγ 0 t
  have h1 := hasDerivAt_det_coord hγ 1 t
  have hr := hasDerivAt_norm_of_det hγ ht_ne
  have hr_pos : 0 < ‖γ t‖ := norm_pos_iff.mpr ht_ne
  have hnum := (h0.mul h1).mul ((h0.pow 2).sub (h1.pow 2))
  have hden := hr.const_mul 3
  have hquot : HasDerivAt (fun u ↦ (γ u 0 * γ u 1 * (γ u 0 ^ 2 - γ u 1 ^ 2)) / (3 * ‖γ u‖)) _ t :=
    (hnum.div hden (mul_ne_zero (by norm_num) hr_pos.ne')).congr_of_eventuallyEq
      (.of_forall fun u ↦ rfl)
  refine ((hr.const_mul α).add hquot).congr_deriv ?_
  dsimp [denRDerivPt]
  ring

private lemma annulus_deriv_estimates {α : ℝ} (hα : 1 ≤ α) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ annulus) :
    |radVelPt p| ≤ 12 ∧ |numRPt p| ≤ 12 ∧ α / 4 ≤ denRPt α p ∧ denRPt α p ≤ 6 * α ∧
      |numRDerivPt α p| ≤ 1116 * α ∧ |denRDerivPt α p| ≤ 1164 * α := by
  obtain ⟨hlo, hhi, hge1, hle3, hp0, hp1, hp_ne⟩ := annulus_coord_bounds hp
  have hsum_sq : p 0 ^ 2 + p 1 ^ 2 ≤ 6 := (norm_sq_eq_sum_sq p).symm.trans_le hhi
  have hp0_sq : p 0 ^ 2 ≤ 6 := by linarith [sq_nonneg (p 1)]
  have hp1_sq : p 1 ^ 2 ≤ 6 := by linarith [sq_nonneg (p 0)]
  have h4_le : p 0 ^ 4 + p 1 ^ 4 ≤ 36 := by
    have h4 : p 0 ^ 4 + p 1 ^ 4 ≤ (p 0 ^ 2 + p 1 ^ 2) ^ 2 := by
      nlinarith [sq_nonneg (p 0 * p 1)]
    nlinarith
  have hnum_abs : |numRPt p| ≤ 12 := by
    dsimp [numRPt]
    rw [abs_le]
    refine ⟨?_, ?_⟩ <;> linarith [sq_nonneg (p 0 ^ 2), sq_nonneg (p 1 ^ 2)]
  have hrad_abs : |radVelPt p| ≤ 12 := by
    change |numRPt p / ‖p‖| ≤ 12
    rw [abs_div, abs_of_pos (by linarith : 0 < ‖p‖), div_le_iff₀ (by linarith)]
    linarith
  have hden_bounds : α / 4 ≤ denRPt α p ∧ denRPt α p ≤ 6 * α := by
    rw [denRPt_eq_norm_mul_angVelPt hp_ne]
    obtain ⟨_, havel_lo, havel_hi⟩ := angVelPt_bounds hα hp
    have havel_pos : 0 < angVelPt α p := by linarith
    refine ⟨?_, ?_⟩ <;> nlinarith
  have hd0 : |driftVec α p 0| ≤ 15 * α := by
    rw [driftVec_apply_zero]
    calc |-α * p 1 + p 0 - p 0 ^ 3 / 3| ≤ |-α * p 1| + |p 0| + |p 0 ^ 3 / 3| := by
          linarith [abs_sub (-α * p 1 + p 0) (p 0 ^ 3 / 3), abs_add_le (-α * p 1) (p 0)]
      _ = α * |p 1| + |p 0| + |p 0| ^ 3 / 3 := by
          rw [abs_mul, abs_neg, abs_of_nonneg (by linarith : 0 ≤ α), abs_div, abs_pow,
            abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      _ ≤ α * 3 + 3 + 3 ^ 3 / 3 := by gcongr
      _ ≤ 15 * α := by linarith
  have hd1 : |driftVec α p 1| ≤ 15 * α := by
    rw [driftVec_apply_one]
    calc |α * p 0 + p 1 - p 1 ^ 3 / 3| ≤ |α * p 0| + |p 1| + |p 1 ^ 3 / 3| := by
          linarith [abs_sub (α * p 0 + p 1) (p 1 ^ 3 / 3), abs_add_le (α * p 0) (p 1)]
      _ = α * |p 0| + |p 1| + |p 1| ^ 3 / 3 := by
          rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ α), abs_div, abs_pow,
            abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      _ ≤ α * 3 + 3 + 3 ^ 3 / 3 := by gcongr
      _ ≤ 15 * α := by linarith
  have hnumD : |numRDerivPt α p| ≤ 1116 * α := by
    have h1 : |2 * ‖p‖ ^ 2 - 2 / 3 * (p 0 ^ 4 + p 1 ^ 4)| ≤ 36 := by
      rw [abs_le]
      refine ⟨?_, ?_⟩ <;> linarith [sq_nonneg (p 0 ^ 2), sq_nonneg (p 1 ^ 2)]
    have hp0_3 : |p 0 ^ 3| ≤ 27 := by
      rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) hp0 3).trans_eq (by norm_num)
    have hp1_3 : |p 1 ^ 3| ≤ 27 := by
      rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) hp1 3).trans_eq (by norm_num)
    have h2 : |4 * p 0 ^ 3 * driftVec α p 0| ≤ 1620 * α := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have hm := mul_le_mul hp0_3 hd0 (abs_nonneg _) (by norm_num)
      nlinarith
    have h3 : |4 * p 1 ^ 3 * driftVec α p 1| ≤ 1620 * α := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have hm := mul_le_mul hp1_3 hd1 (abs_nonneg _) (by norm_num)
      nlinarith
    dsimp [numRDerivPt]
    calc |(2 * ‖p‖ ^ 2 - 2 / 3 * (p 0 ^ 4 + p 1 ^ 4)) -
            (4 * p 0 ^ 3 * driftVec α p 0 + 4 * p 1 ^ 3 * driftVec α p 1) / 3|
      _ ≤ |2 * ‖p‖ ^ 2 - 2 / 3 * (p 0 ^ 4 + p 1 ^ 4)| +
            (|4 * p 0 ^ 3 * driftVec α p 0| + |4 * p 1 ^ 3 * driftVec α p 1|) / 3 := by
          have hab := abs_sub (2 * ‖p‖ ^ 2 - 2 / 3 * (p 0 ^ 4 + p 1 ^ 4))
            ((4 * p 0 ^ 3 * driftVec α p 0 + 4 * p 1 ^ 3 * driftVec α p 1) / 3)
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at hab
          linarith [abs_add_le (4 * p 0 ^ 3 * driftVec α p 0) (4 * p 1 ^ 3 * driftVec α p 1)]
      _ ≤ 36 + (1620 * α + 1620 * α) / 3 := by linarith
      _ ≤ 1116 * α := by linarith
  have hdenD : |denRDerivPt α p| ≤ 1164 * α := by
    have hdiff_abs : |p 0 ^ 2 - p 1 ^ 2| ≤ 6 := annulus_diff_sq_abs_le hp
    have hp01 : |p 0 * p 1| ≤ 9 := by
      rw [abs_mul]; exact (mul_le_mul hp0 hp1 (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
    have hA : |p 0 * p 1 * (p 0 ^ 2 - p 1 ^ 2)| ≤ 54 := by
      rw [abs_mul]; exact (mul_le_mul hp01 hdiff_abs (abs_nonneg _) (by norm_num)).trans_eq
        (by norm_num)
    have hAd1 :
        |(driftVec α p 0 * p 1 + p 0 * driftVec α p 1) * (p 0 ^ 2 - p 1 ^ 2)| ≤ 540 * α := by
      have ht1 : |driftVec α p 0 * p 1| ≤ 45 * α := by
        rw [abs_mul]; nlinarith [mul_le_mul hd0 hp1 (abs_nonneg _) (by positivity)]
      have ht2 : |p 0 * driftVec α p 1| ≤ 45 * α := by
        rw [abs_mul]; nlinarith [mul_le_mul hp0 hd1 (abs_nonneg _) (by norm_num)]
      have hsum : |driftVec α p 0 * p 1 + p 0 * driftVec α p 1| ≤ 90 * α := by
        linarith [abs_add_le (driftVec α p 0 * p 1) (p 0 * driftVec α p 1)]
      rw [abs_mul]
      have hm := mul_le_mul hsum hdiff_abs (abs_nonneg _) (by positivity)
      linarith
    have hAd2 : |p 0 * p 1 * (2 * p 0 * driftVec α p 0 - 2 * p 1 * driftVec α p 1)| ≤
        1620 * α := by
      have ht1 : |2 * p 0 * driftVec α p 0| ≤ 90 * α := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hm := mul_le_mul hp0 hd0 (abs_nonneg _) (by norm_num)
        nlinarith
      have ht2 : |2 * p 1 * driftVec α p 1| ≤ 90 * α := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hm := mul_le_mul hp1 hd1 (abs_nonneg _) (by norm_num)
        nlinarith
      have hsub : |2 * p 0 * driftVec α p 0 - 2 * p 1 * driftVec α p 1| ≤ 180 * α := by
        linarith [abs_sub (2 * p 0 * driftVec α p 0) (2 * p 1 * driftVec α p 1)]
      rw [abs_mul]
      have hm := mul_le_mul hp01 hsub (abs_nonneg _) (by norm_num)
      linarith
    have hAd : |(driftVec α p 0 * p 1 + p 0 * driftVec α p 1) * (p 0 ^ 2 - p 1 ^ 2) +
        p 0 * p 1 * (2 * p 0 * driftVec α p 0 - 2 * p 1 * driftVec α p 1)| ≤ 2160 * α := by
      linarith [abs_add_le ((driftVec α p 0 * p 1 + p 0 * driftVec α p 1) * (p 0 ^ 2 - p 1 ^ 2))
        (p 0 * p 1 * (2 * p 0 * driftVec α p 0 - 2 * p 1 * driftVec α p 1))]
    have hq_num : |((driftVec α p 0 * p 1 + p 0 * driftVec α p 1) * (p 0 ^ 2 - p 1 ^ 2) +
          p 0 * p 1 * (2 * p 0 * driftVec α p 0 - 2 * p 1 * driftVec α p 1)) * (3 * ‖p‖) -
        p 0 * p 1 * (p 0 ^ 2 - p 1 ^ 2) * (3 * radVelPt p)| ≤ 19440 * α + 1944 := by
      have h3r : |3 * ‖p‖| ≤ 9 := by
        rw [abs_of_pos (by linarith : 0 < 3 * ‖p‖)]; linarith
      have h3rad : |3 * radVelPt p| ≤ 36 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith
      have hm1 : |((driftVec α p 0 * p 1 + p 0 * driftVec α p 1) * (p 0 ^ 2 - p 1 ^ 2) +
          p 0 * p 1 * (2 * p 0 * driftVec α p 0 - 2 * p 1 * driftVec α p 1)) * (3 * ‖p‖)| ≤
          19440 * α := by
        rw [abs_mul]
        have hm := mul_le_mul hAd h3r (abs_nonneg _) (by positivity)
        linarith
      have hm2 : |p 0 * p 1 * (p 0 ^ 2 - p 1 ^ 2) * (3 * radVelPt p)| ≤ 1944 := by
        rw [abs_mul]
        exact (mul_le_mul hA h3rad (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
      linarith [abs_sub
        (((driftVec α p 0 * p 1 + p 0 * driftVec α p 1) * (p 0 ^ 2 - p 1 ^ 2) +
          p 0 * p 1 * (2 * p 0 * driftVec α p 0 - 2 * p 1 * driftVec α p 1)) * (3 * ‖p‖))
        (p 0 * p 1 * (p 0 ^ 2 - p 1 ^ 2) * (3 * radVelPt p))]
    have hq_den : 27 ≤ (3 * ‖p‖) ^ 2 := by nlinarith
    have hq : |(((driftVec α p 0 * p 1 + p 0 * driftVec α p 1) * (p 0 ^ 2 - p 1 ^ 2) +
          p 0 * p 1 * (2 * p 0 * driftVec α p 0 - 2 * p 1 * driftVec α p 1)) * (3 * ‖p‖) -
        p 0 * p 1 * (p 0 ^ 2 - p 1 ^ 2) * (3 * radVelPt p)) / (3 * ‖p‖) ^ 2| ≤ 1152 * α := by
      rw [abs_div, abs_of_pos (by linarith : 0 < (3 * ‖p‖) ^ 2), div_le_iff₀ (by linarith)]
      nlinarith
    have hα_rad : |α * radVelPt p| ≤ 12 * α := by
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ α)]
      nlinarith
    have hdef : denRDerivPt α p = α * radVelPt p +
        (((driftVec α p 0 * p 1 + p 0 * driftVec α p 1) * (p 0 ^ 2 - p 1 ^ 2) +
            p 0 * p 1 * (2 * p 0 * driftVec α p 0 - 2 * p 1 * driftVec α p 1)) * (3 * ‖p‖) -
          p 0 * p 1 * (p 0 ^ 2 - p 1 ^ 2) * (3 * radVelPt p)) / (3 * ‖p‖) ^ 2 := rfl
    rw [hdef]
    linarith [abs_add_le (α * radVelPt p)
      ((((driftVec α p 0 * p 1 + p 0 * driftVec α p 1) * (p 0 ^ 2 - p 1 ^ 2) +
          p 0 * p 1 * (2 * p 0 * driftVec α p 0 - 2 * p 1 * driftVec α p 1)) * (3 * ‖p‖) -
        p 0 * p 1 * (p 0 ^ 2 - p 1 ^ 2) * (3 * radVelPt p)) / (3 * ‖p‖) ^ 2)]
  exact ⟨hrad_abs, hnum_abs, hden_bounds.1, hden_bounds.2, hnumD, hdenD⟩

private lemma orbit_polar_second_deriv_bound {α : ℝ} (hα : 1 ≤ α)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : IsDetTrajectory α γ) (hγA : ∀ t, γ t ∈ annulus) :
    let τ := (orbitAngleOrderIso hα hγ hγA).symm
    let ρ : ℝ → ℝ := fun θ ↦ ‖γ (τ θ)‖
    let ρ' : ℝ → ℝ := fun θ ↦ numRPt (γ (τ θ)) / denRPt α (γ (τ θ))
    let pCurve : ℝ → EuclideanSpace ℝ (Fin 2) := fun θ ↦ polarPt (ρ θ) θ
    let pCurve' : ℝ → EuclideanSpace ℝ (Fin 2) := fun θ ↦
      planarPt (ρ' θ * Real.cos θ - ρ θ * Real.sin θ)
        (ρ' θ * Real.sin θ + ρ θ * Real.cos θ)
    ∃ pCurve'' : ℝ → EuclideanSpace ℝ (Fin 2),
      (∀ θ : ℝ, HasDerivAt pCurve (pCurve' θ) θ) ∧
      (∀ θ : ℝ, HasDerivAt pCurve' (pCurve'' θ) θ) ∧
      (∀ θ : ℝ, ‖pCurve'' θ‖ ≤ 2000000) := by
  intro τ ρ ρ' pCurve pCurve'
  let ρ'' : ℝ → ℝ := fun θ ↦
    ((numRDerivPt α (γ (τ θ)) * denRPt α (γ (τ θ)) -
        numRPt (γ (τ θ)) * denRDerivPt α (γ (τ θ))) / denRPt α (γ (τ θ)) ^ 2) *
      (angVelPt α (γ (τ θ)))⁻¹
  let pCurve'' : ℝ → EuclideanSpace ℝ (Fin 2) := fun θ ↦
    planarPt ((ρ'' θ - ρ θ) * Real.cos θ - 2 * ρ' θ * Real.sin θ)
      ((ρ'' θ - ρ θ) * Real.sin θ + 2 * ρ' θ * Real.cos θ)
  have hρ_deriv : ∀ θ : ℝ, HasDerivAt ρ (ρ' θ) θ := by
    intro θ
    have hp := hγA (τ θ)
    obtain ⟨_, _, _, _, _, _, hp_ne⟩ := annulus_coord_bounds hp
    have hτ := hasDerivAt_orbitTime hα hγ hγA θ
    have hcomp := (hasDerivAt_norm_of_det hγ hp_ne).comp θ hτ
    refine hcomp.congr_deriv ?_
    dsimp [ρ', radVelPt, numRPt, τ]
    rw [denRPt_eq_norm_mul_angVelPt hp_ne]
    have hr_ne : ‖γ ((orbitAngleOrderIso hα hγ hγA).symm θ)‖ ≠ 0 :=
      norm_ne_zero_iff.mpr hp_ne
    have havel_ne : angVelPt α (γ ((orbitAngleOrderIso hα hγ hγA).symm θ)) ≠ 0 := by
      linarith [(angVelPt_bounds hα hp).1]
    field_simp [hr_ne, havel_ne]
    rw [mul_div_cancel_right₀ _ havel_ne]
    ring
  have hρ'_deriv : ∀ θ : ℝ, HasDerivAt ρ' (ρ'' θ) θ := by
    intro θ
    have hp := hγA (τ θ)
    obtain ⟨_, _, hden_lo, _, _, _⟩ := annulus_deriv_estimates hα hp
    have hden_ne : denRPt α (γ (τ θ)) ≠ 0 := by linarith
    have hτ := hasDerivAt_orbitTime hα hγ hγA θ
    have hnum_c := (hasDerivAt_numRPt_comp hγ (τ θ)).comp θ hτ
    have hden_c := (hasDerivAt_denRPt_comp hγ
      (annulus_coord_bounds hp).2.2.2.2.2.2 (t := τ θ)).comp θ hτ
    exact (hnum_c.div hden_c hden_ne).congr_deriv (by dsimp [ρ'']; ring)
  have hp_deriv : ∀ θ : ℝ, HasDerivAt pCurve (pCurve' θ) θ := by
    intro θ
    have hc0 : HasDerivAt (fun u ↦ ρ u * Real.cos u)
        (ρ' θ * Real.cos θ - ρ θ * Real.sin θ) θ :=
      ((hρ_deriv θ).mul (Real.hasDerivAt_cos θ)).congr_deriv (by ring)
    have hc1 : HasDerivAt (fun u ↦ ρ u * Real.sin u)
        (ρ' θ * Real.sin θ + ρ θ * Real.cos θ) θ :=
      (hρ_deriv θ).mul (Real.hasDerivAt_sin θ)
    refine (((hc0.smul_const (planarPt 1 0)).add (hc1.smul_const (planarPt 0 1)))
      |>.congr_of_eventuallyEq (.of_forall fun u ↦ ?_)).congr_deriv ?_
    · ext i; fin_cases i <;> simp [pCurve, polarPt]
    · ext i; fin_cases i <;> simp [pCurve']
  have hp'_deriv : ∀ θ : ℝ, HasDerivAt pCurve' (pCurve'' θ) θ := by
    intro θ
    have hc0 : HasDerivAt (fun u ↦ ρ' u * Real.cos u - ρ u * Real.sin u)
        ((ρ'' θ - ρ θ) * Real.cos θ - 2 * ρ' θ * Real.sin θ) θ :=
      (((hρ'_deriv θ).mul (Real.hasDerivAt_cos θ)).sub
        ((hρ_deriv θ).mul (Real.hasDerivAt_sin θ))).congr_deriv (by ring)
    have hc1 : HasDerivAt (fun u ↦ ρ' u * Real.sin u + ρ u * Real.cos u)
        ((ρ'' θ - ρ θ) * Real.sin θ + 2 * ρ' θ * Real.cos θ) θ :=
      (((hρ'_deriv θ).mul (Real.hasDerivAt_sin θ)).add
        ((hρ_deriv θ).mul (Real.hasDerivAt_cos θ))).congr_deriv (by ring)
    refine (((hc0.smul_const (planarPt 1 0)).add (hc1.smul_const (planarPt 0 1)))
      |>.congr_of_eventuallyEq (.of_forall fun u ↦ ?_)).congr_deriv ?_
    · ext i; fin_cases i <;> simp [pCurve']
    · ext i; fin_cases i <;> simp [pCurve'']
  refine ⟨pCurve'', hp_deriv, hp'_deriv, fun θ ↦ ?_⟩
  have hp := hγA (τ θ)
  obtain ⟨_, _, _, hle3, _, _, _⟩ := annulus_coord_bounds hp
  obtain ⟨_, hnum_abs, hden_lo, hden_hi, hnumD, hdenD⟩ := annulus_deriv_estimates hα hp
  obtain ⟨havel_lo, _, _⟩ := angVelPt_bounds hα hp
  have hρ_abs : |ρ θ| ≤ 3 := by dsimp [ρ]; rw [abs_of_nonneg (norm_nonneg _)]; exact hle3
  have hden_pos : 0 < denRPt α (γ (τ θ)) := by linarith
  have hden_abs : |denRPt α (γ (τ θ))| = denRPt α (γ (τ θ)) := abs_of_pos hden_pos
  have hρ'_abs : |ρ' θ| ≤ 48 := by
    dsimp [ρ']; rw [abs_div, hden_abs, div_le_iff₀ hden_pos]; nlinarith
  have hρ''_abs : |ρ'' θ| ≤ 1500000 := by
    have hnum_q : |numRDerivPt α (γ (τ θ)) * denRPt α (γ (τ θ)) -
        numRPt (γ (τ θ)) * denRDerivPt α (γ (τ θ))| ≤ 20664 * α ^ 2 := by
      have hm1 : |numRDerivPt α (γ (τ θ)) * denRPt α (γ (τ θ))| ≤ 6696 * α ^ 2 := by
        rw [abs_mul, hden_abs]
        have hm := mul_le_mul hnumD hden_hi (by positivity) (by positivity)
        linarith
      have hm2 : |numRPt (γ (τ θ)) * denRDerivPt α (γ (τ θ))| ≤ 13968 * α ^ 2 := by
        rw [abs_mul]
        have hm := mul_le_mul hnum_abs hdenD (abs_nonneg _) (by norm_num)
        nlinarith
      linarith [abs_sub (numRDerivPt α (γ (τ θ)) * denRPt α (γ (τ θ)))
        (numRPt (γ (τ θ)) * denRDerivPt α (γ (τ θ)))]
    have hden_sq_pos : 0 < denRPt α (γ (τ θ)) ^ 2 := sq_pos_of_pos hden_pos
    have hden_sq_abs : |denRPt α (γ (τ θ)) ^ 2| = denRPt α (γ (τ θ)) ^ 2 :=
      abs_of_pos hden_sq_pos
    have hden_sq : α ^ 2 / 16 ≤ denRPt α (γ (τ θ)) ^ 2 := by nlinarith
    have hq_le : |(numRDerivPt α (γ (τ θ)) * denRPt α (γ (τ θ)) -
        numRPt (γ (τ θ)) * denRDerivPt α (γ (τ θ))) / denRPt α (γ (τ θ)) ^ 2| ≤ 330624 := by
      rw [abs_div, hden_sq_abs, div_le_iff₀ hden_sq_pos]
      nlinarith
    dsimp [ρ'']
    rw [abs_mul, abs_inv, abs_of_pos (by linarith : 0 < angVelPt α (γ (τ θ)))]
    have hinv_le : (angVelPt α (γ (τ θ)))⁻¹ ≤ 4 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    nlinarith [abs_nonneg ((numRDerivPt α (γ (τ θ)) * denRPt α (γ (τ θ)) -
      numRPt (γ (τ θ)) * denRDerivPt α (γ (τ θ))) / denRPt α (γ (τ θ)) ^ 2)]
  have hnorm_sq : ‖pCurve'' θ‖ ^ 2 ≤ 2000000 ^ 2 := by
    rw [norm_sq_eq_sum_sq]
    simp only [pCurve'', planarPt_apply_zero, planarPt_apply_one]
    have hid : ((ρ'' θ - ρ θ) * Real.cos θ - 2 * ρ' θ * Real.sin θ) ^ 2 +
        ((ρ'' θ - ρ θ) * Real.sin θ + 2 * ρ' θ * Real.cos θ) ^ 2 =
        (ρ'' θ - ρ θ) ^ 2 + 4 * ρ' θ ^ 2 := by
      calc ((ρ'' θ - ρ θ) * Real.cos θ - 2 * ρ' θ * Real.sin θ) ^ 2 +
            ((ρ'' θ - ρ θ) * Real.sin θ + 2 * ρ' θ * Real.cos θ) ^ 2
        _ = ((ρ'' θ - ρ θ) ^ 2 + 4 * ρ' θ ^ 2) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
        _ = (ρ'' θ - ρ θ) ^ 2 + 4 * ρ' θ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    rw [hid]
    have h1 : |ρ'' θ - ρ θ| ≤ 1500003 := by linarith [abs_sub (ρ'' θ) (ρ θ)]
    have h1_sq : (ρ'' θ - ρ θ) ^ 2 ≤ 1500003 ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h2_sq : ρ' θ ^ 2 ≤ 48 ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hρ'_abs 2
    nlinarith
  nlinarith [norm_nonneg (pCurve'' θ)]

private lemma inner_taylor_bound_of_second_deriv {f f' f'' : ℝ → EuclideanSpace ℝ (Fin 2)}
    {M : ℝ} (hf : ∀ θ, HasDerivAt f (f' θ) θ)
    (hf' : ∀ θ, HasDerivAt f' (f'' θ) θ) (hb : ∀ θ, ‖f'' θ‖ ≤ M)
    (v : EuclideanSpace ℝ (Fin 2)) (θ₁ θ₂ : ℝ) :
    inner ℝ v (f θ₂ - f θ₁ - (θ₂ - θ₁) • f' θ₁) ≤ (‖v‖ * M / 2) * (θ₂ - θ₁) ^ 2 := by
  have hnonneg : ∀ (g g' g'' : ℝ → EuclideanSpace ℝ (Fin 2)),
      (∀ s, HasDerivAt g (g' s) s) → (∀ s, HasDerivAt g' (g'' s) s) → (∀ s, ‖g'' s‖ ≤ M) →
      ∀ s ≥ 0, inner ℝ v (g s - g 0 - s • g' 0) ≤ (‖v‖ * M / 2) * s ^ 2 := by
    intro g g' g'' hg hg' hg'' s hs
    have hg'_lip : ∀ u : ℝ, ‖g' u - g' 0‖ ≤ M * |u| := by
      intro u
      have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun x _ ↦ (hg' x).hasDerivWithinAt) (fun x _ ↦ hg'' x) convex_univ
        (mem_univ 0) (mem_univ u)
      rwa [sub_zero, Real.norm_eq_abs] at h
    let ψ : ℝ → ℝ := fun u ↦ inner ℝ v (g u - g 0 - u • g' 0) - (‖v‖ * M / 2) * u ^ 2
    have hψ_deriv : ∀ u : ℝ, HasDerivAt ψ (inner ℝ v (g' u - g' 0) - ‖v‖ * M * u) u := by
      intro u
      have hrem : HasDerivAt (fun x ↦ g x - g 0 - x • g' 0) (g' u - g' 0) u := by
        have h1 := ((hg u).sub_const (g 0)).sub ((hasDerivAt_id u).smul_const (g' 0))
        refine h1.congr_deriv ?_
        simp
      have hlin := (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt u hrem
      have hquad : HasDerivAt (fun x : ℝ ↦ (‖v‖ * M / 2) * x ^ 2) (‖v‖ * M * u) u := by
        convert ((hasDerivAt_pow 2 u).const_mul (‖v‖ * M / 2)) using 1
        ring
      exact (hlin.sub hquad).congr_deriv (by simp)
    have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 s)
      (continuous_iff_continuousAt.mpr fun u ↦ (hψ_deriv u).continuousAt).continuousOn
      (fun u _ ↦ (hψ_deriv u).hasDerivWithinAt)
      (fun u hu ↦ by
        rw [interior_Icc] at hu
        have hcs : inner ℝ v (g' u - g' 0) ≤ ‖v‖ * ‖g' u - g' 0‖ := real_inner_le_norm _ _
        have hlip_u : ‖g' u - g' 0‖ ≤ M * u := by
          simpa [abs_of_pos hu.1] using hg'_lip u
        have hmul : ‖v‖ * ‖g' u - g' 0‖ ≤ ‖v‖ * (M * u) :=
          mul_le_mul_of_nonneg_left hlip_u (norm_nonneg v)
        linarith)
    have hle := hanti ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩ hs
    simp only [ψ, sub_self, zero_smul, inner_zero_right, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero] at hle
    linarith
  rcases le_total 0 (θ₂ - θ₁) with hs | hs
  · have h := hnonneg (fun u ↦ f (θ₁ + u)) (fun u ↦ f' (θ₁ + u)) (fun u ↦ f'' (θ₁ + u))
      (fun u ↦ by
        have hadd : HasDerivAt (fun x : ℝ ↦ θ₁ + x) 1 u := by
          simpa using (hasDerivAt_id u).const_add θ₁
        exact ((hf (θ₁ + u)).scomp u hadd).congr_deriv (one_smul _ _))
      (fun u ↦ by
        have hadd : HasDerivAt (fun x : ℝ ↦ θ₁ + x) 1 u := by
          simpa using (hasDerivAt_id u).const_add θ₁
        exact ((hf' (θ₁ + u)).scomp u hadd).congr_deriv (one_smul _ _))
      (fun u ↦ hb (θ₁ + u)) (θ₂ - θ₁) hs
    simpa [add_sub_cancel] using h
  · have h := hnonneg (fun u ↦ f (θ₁ - u)) (fun u ↦ -f' (θ₁ - u)) (fun u ↦ f'' (θ₁ - u))
      (fun u ↦ by
        have hsub : HasDerivAt (fun x : ℝ ↦ θ₁ - x) (-1) u := by
          simpa using (hasDerivAt_id u).const_sub θ₁
        exact ((hf (θ₁ - u)).scomp u hsub).congr_deriv (neg_one_smul _ _))
      (fun u ↦ by
        have hsub : HasDerivAt (fun x : ℝ ↦ θ₁ - x) (-1) u := by
          simpa using (hasDerivAt_id u).const_sub θ₁
        exact (((hf' (θ₁ - u)).neg).scomp u hsub).congr_deriv (by rw [neg_one_smul, neg_neg]))
      (fun u ↦ hb (θ₁ - u)) (θ₁ - θ₂) (by linarith)
    have hsub1 : θ₁ - (θ₁ - θ₂) = θ₂ := by ring
    have hsub0 : θ₁ - (0 : ℝ) = θ₁ := by ring
    have hsmul : (θ₁ - θ₂) • (-f' θ₁) = (θ₂ - θ₁) • f' θ₁ := by
      rw [smul_neg, ← neg_smul, neg_sub]
    rw [hsub1, hsub0, hsmul] at h
    have hsq_eq : (‖v‖ * M / 2) * (θ₁ - θ₂) ^ 2 = (‖v‖ * M / 2) * (θ₂ - θ₁) ^ 2 := by ring
    linarith

/-- Uniform positive lower bound on Federer's reach for every periodic orbit
$C \subseteq \mathcal{A}$ across all $\alpha \ge 1$. -/
theorem uniform_federerReach_of_periodicOrbit :
    ∃ R₀ > 0, ∀ α ≥ (1 : ℝ), ∀ C : Set (EuclideanSpace ℝ (Fin 2)),
      IsPeriodicOrbit α C → C ⊆ annulus → ENNReal.ofReal R₀ ≤ Metric.federerReachEdist C := by
  let R₀ : ℝ := 12 / (2000000 * Real.pi ^ 2)
  have hR₀_pos : 0 < R₀ := by positivity
  refine ⟨R₀, hR₀_pos, fun α hα C hC hCA ↦ ?_⟩
  rw [Metric.ofReal_le_federerReachEdist_iff_inner_le hR₀_pos]
  rcases hC with ⟨γ, T, hT, hγ, hper, hne, rfl⟩
  have hγA : ∀ t, γ t ∈ annulus := fun t ↦ hCA ⟨t, rfl⟩
  let e := orbitAngleOrderIso hα hγ hγA
  let τ : ℝ → ℝ := e.symm
  let ρ : ℝ → ℝ := fun θ ↦ ‖γ (τ θ)‖
  let ρ' : ℝ → ℝ := fun θ ↦ numRPt (γ (τ θ)) / denRPt α (γ (τ θ))
  let pCurve : ℝ → EuclideanSpace ℝ (Fin 2) := fun θ ↦ polarPt (ρ θ) θ
  let pCurve' : ℝ → EuclideanSpace ℝ (Fin 2) := fun θ ↦
    planarPt (ρ' θ * Real.cos θ - ρ θ * Real.sin θ)
      (ρ' θ * Real.sin θ + ρ θ * Real.cos θ)
  obtain ⟨pCurve'', hp_deriv, hp'_deriv, hp''_bound⟩ :=
    orbit_polar_second_deriv_bound hα hγ hγA
  have hpCurve_mem : ∀ θ : ℝ, pCurve θ ∈ Set.range γ := fun θ ↦ ⟨τ θ, by
    have hpol := orbit_eq_polarPt hγ hT hper hne (τ θ)
    have he : orbitAngle α γ (τ θ) = θ := by
      rw [← orbitAngleOrderIso_apply hα hγ hγA]; exact e.apply_symm_apply θ
    rwa [he] at hpol⟩
  have hρ_ge : ∀ θ : ℝ, Real.sqrt 3 ≤ ρ θ := fun θ ↦ by
    have hp := hγA (τ θ)
    rw [mem_annulus_iff] at hp
    dsimp [ρ]; rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt hp.1
  rintro _ ⟨t₁, rfl⟩ _ ⟨t₂, rfl⟩ v hv
  set θ₁ : ℝ := orbitAngle α γ t₁
  have hp₁_eq : pCurve θ₁ = γ t₁ := by
    have hpol := orbit_eq_polarPt hγ hT hper hne t₁
    have hτ₁ : τ θ₁ = t₁ := by
      dsimp [τ, θ₁]; rw [← orbitAngleOrderIso_apply hα hγ hγA]; exact e.symm_apply_apply t₁
    dsimp [pCurve, ρ]; rw [hτ₁]; exact hpol.symm
  set φ₀ : ℝ := orbitAngle α γ t₂
  let z : ℤ := -round ((φ₀ - θ₁) / (2 * Real.pi))
  set θ₂ : ℝ := φ₀ + (z : ℝ) * (2 * Real.pi)
  have hp₂_eq : pCurve θ₂ = γ t₂ := by
    have hρ_per : ρ θ₂ = ρ φ₀ := orbit_radius_int_two_pi_periodic hα hγ hT hper hγA φ₀ z
    have hcos : Real.cos θ₂ = Real.cos φ₀ := by dsimp [θ₂]; exact Real.cos_add_int_mul_two_pi φ₀ z
    have hsin : Real.sin θ₂ = Real.sin φ₀ := by dsimp [θ₂]; exact Real.sin_add_int_mul_two_pi φ₀ z
    have hp_eq : pCurve θ₂ = pCurve φ₀ := by simp only [pCurve, polarPt, hρ_per, hcos, hsin]
    rw [hp_eq]
    have hpol := orbit_eq_polarPt hγ hT hper hne t₂
    have hτ₂ : τ φ₀ = t₂ := by
      dsimp [τ, φ₀]; rw [← orbitAngleOrderIso_apply hα hγ hγA]; exact e.symm_apply_apply t₂
    dsimp [pCurve, ρ]; rw [hτ₂]; exact hpol.symm
  have hθ_diff : |θ₂ - θ₁| ≤ Real.pi := by
    have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
    have hr := abs_sub_round ((φ₀ - θ₁) / (2 * Real.pi))
    have hrewrite : θ₂ - θ₁ = (2 * Real.pi) * ((φ₀ - θ₁) / (2 * Real.pi) -
        (round ((φ₀ - θ₁) / (2 * Real.pi)) : ℝ)) := by
      dsimp [θ₂, z]; rw [Int.cast_neg]; field_simp [h2pi.ne']; ring
    rw [hrewrite, abs_mul, abs_of_pos h2pi]; nlinarith
  have horth : inner ℝ v (pCurve' θ₁) = 0 := by
    have hsub := Metric.federerNormalCone_subset_orthogonal_range_fderiv
      (hp_deriv θ₁).hasFDerivAt hp₁_eq (Eventually.of_forall hpCurve_mem) hv
    rw [SetLike.mem_coe, Submodule.mem_orthogonal] at hsub
    have h1 := hsub (pCurve' θ₁)
      ⟨1, by change (1 : ℝ) • pCurve' θ₁ = pCurve' θ₁; exact one_smul ℝ _⟩
    rwa [real_inner_comm]
  have htaylor : 2 * inner ℝ v (γ t₂ - γ t₁) ≤ ‖v‖ * 2000000 * (θ₂ - θ₁) ^ 2 := by
    rw [← hp₁_eq, ← hp₂_eq]
    have hsplit : inner ℝ v (pCurve θ₂ - pCurve θ₁) =
        inner ℝ v (pCurve θ₂ - pCurve θ₁ - (θ₂ - θ₁) • pCurve' θ₁) +
          (θ₂ - θ₁) * inner ℝ v (pCurve' θ₁) := by
      rw [← real_inner_smul_right, ← inner_add_right]; congr 1; abel
    rw [hsplit, horth, mul_zero, add_zero]
    have hb := inner_taylor_bound_of_second_deriv hp_deriv hp'_deriv hp''_bound v θ₁ θ₂
    linarith
  have hchord : (12 / Real.pi ^ 2) * (θ₂ - θ₁) ^ 2 ≤ ‖γ t₂ - γ t₁‖ ^ 2 := by
    rw [← hp₁_eq, ← hp₂_eq]
    exact chord_sq_lower_bound (hρ_ge θ₁) (hρ_ge θ₂) hθ_diff
  have hpi_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hsq_le : (θ₂ - θ₁) ^ 2 ≤ (Real.pi ^ 2 / 12) * ‖γ t₂ - γ t₁‖ ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hpi_pos] at hchord
    rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 12)]
    linarith
  have hmul_le : ‖v‖ * 2000000 * (θ₂ - θ₁) ^ 2 ≤
      (‖v‖ * 2000000) * ((Real.pi ^ 2 / 12) * ‖γ t₂ - γ t₁‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hsq_le (by positivity)
  have hcoeff : (‖v‖ * 2000000) * ((Real.pi ^ 2 / 12) * ‖γ t₂ - γ t₁‖ ^ 2) =
      (‖v‖ / R₀) * ‖γ t₂ - γ t₁‖ ^ 2 := by
    dsimp [R₀]; field_simp [hpi_pos.ne']
  linarith

/-! ### Proposition 2.4: Squared-distance Lyapunov function (`\label{p.lyapunov}`) -/

private lemma planar_orth_collinear_sq {u v : EuclideanSpace ℝ (Fin 2)}
    (horth : inner ℝ u v = 0) :
    let w := planarPt (u 1) (-u 0)
    ‖u‖ ^ 2 • v = (inner ℝ w v) • w ∧ ‖w‖ ^ 2 = ‖u‖ ^ 2 := by
  intro w
  refine ⟨?_, ?_⟩
  · ext i
    rw [inner_eq_sum] at horth
    fin_cases i
    · simp only [PiLp.smul_apply, smul_eq_mul, norm_sq_eq_sum_sq, inner_eq_sum, w,
        planarPt_apply_zero, planarPt_apply_one, Fin.zero_eta, Fin.isValue]
      linear_combination horth * u 0
    · simp only [PiLp.smul_apply, smul_eq_mul, norm_sq_eq_sum_sq, inner_eq_sum, w,
        planarPt_apply_zero, planarPt_apply_one, Fin.mk_one, Fin.isValue]
      linear_combination horth * u 1
  · simp only [norm_sq_eq_sum_sq, w, planarPt_apply_zero, planarPt_apply_one]; ring

private lemma isPeriodicOrbit_nonempty_isClosed {α : ℝ} {C : Set (EuclideanSpace ℝ (Fin 2))}
    (hC : IsPeriodicOrbit α C) : C.Nonempty ∧ IsClosed C := by
  rcases hC with ⟨γ, T, hT, hγ, hper, _, rfl⟩
  refine ⟨⟨γ 0, 0, rfl⟩, ?_⟩
  have hrange : Set.range γ = γ '' Set.Icc 0 T := by
    ext p
    simp only [Set.mem_range, Set.mem_image, Set.mem_Icc]
    refine ⟨?_, fun ⟨t, _, ht⟩ ↦ ⟨t, ht⟩⟩
    rintro ⟨t, rfl⟩
    let k : ℤ := ⌊t / T⌋
    refine ⟨t - (k : ℝ) * T, ⟨?_, ?_⟩, ?_⟩
    · have hk := Int.floor_le (t / T); have hmul := (le_div_iff₀ hT).mp hk; linarith
    · have hk := Int.lt_floor_add_one (t / T); have hmul := (div_lt_iff₀ hT).mp hk; linarith
    · have hnat : ∀ n : ℕ, ∀ u : ℝ, γ (u + (n : ℝ) * T) = γ u := by
        intro n; induction n with
        | zero => intro u; simp
        | succ n ih =>
          intro u
          have h1 : u + ((n + 1 : ℕ) : ℝ) * T = (u + (n : ℝ) * T) + T := by push_cast; ring
          rw [h1, hper, ih]
      have hshift : ∀ z : ℤ, ∀ u : ℝ, γ (u + (z : ℝ) * T) = γ u := fun z u ↦ by
        cases z with
        | ofNat n => simpa using hnat n u
        | negSucc n =>
          have h1 : u = (u + (Int.negSucc n : ℝ) * T) + ((n + 1 : ℕ) : ℝ) * T := by
            rw [Int.cast_negSucc]; push_cast; ring
          (conv_rhs => rw [h1]); exact (hnat (n + 1) _).symm
      have hsum : (t - (k : ℝ) * T) + (k : ℝ) * T = t := by ring
      (conv_rhs => rw [← hsum]); exact (hshift k (t - (k : ℝ) * T)).symm
  rw [hrange]
  exact (isCompact_Icc.image hγ.continuous).isClosed

/-- Squared-distance Lyapunov estimate: for all sufficiently large $\alpha$, every periodic
orbit $C \subseteq \mathcal{A}$, and every $z \in \mathbb{R}^2$ with
$\mathrm{dist}(z, C)^2 \le \delta$:
1. $z \in \mathrm{Unp}(C)$ and $y \mapsto \mathrm{dist}(y, C)^2$ has Fréchet derivative
   $2 \langle z - \pi_C(z), \cdot \rangle$ at $z$;
2. $\langle z - \pi_C(z), F_\alpha(\pi_C(z)) \rangle = 0$;
3. $\langle F_\alpha(z), 2(z - \pi_C(z)) \rangle \le -c \, \mathrm{dist}(z, C)^2$. -/
theorem lyapunov_drift_bound_of_periodicOrbit :
    ∃ δ > 0, ∃ c > 0, ∃ α₀ ≥ (1 : ℝ), ∀ α ≥ α₀,
      ∀ C : Set (EuclideanSpace ℝ (Fin 2)),
        IsPeriodicOrbit α C → C ⊆ annulus →
        ∀ z : EuclideanSpace ℝ (Fin 2), Metric.infDist z C ^ 2 ≤ δ →
          z ∈ Metric.unpSet C ∧
          HasFDerivAt (fun y ↦ Metric.infDist y C ^ 2)
            ((2 : ℝ) • innerSL ℝ (z - Metric.nearestPointProj C z)) z ∧
          inner ℝ (z - Metric.nearestPointProj C z)
            (driftVec α (Metric.nearestPointProj C z)) = 0 ∧
          inner ℝ (driftVec α z) ((2 : ℝ) • (z - Metric.nearestPointProj C z)) ≤
            -c * Metric.infDist z C ^ 2 := by
  obtain ⟨R₀, hR₀_pos, hreach_unif⟩ := uniform_federerReach_of_periodicOrbit
  obtain ⟨C_rem, _, α_quad, hα_quad1, hquad_unif⟩ := normalQuadForm_lower_bound
  let r₀ : ℝ := min (R₀ / 2) (1 / 160)
  have hr₀_pos : 0 < r₀ := lt_min (by linarith) (by norm_num)
  have hr₀_lt_R₀ : r₀ < R₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hr₀_le : r₀ ≤ 1 / 160 := min_le_right _ _
  refine ⟨r₀ ^ 2, sq_pos_of_pos hr₀_pos, 1 / 20, by norm_num, α_quad, hα_quad1,
    fun α hα C hC hCA z hzδ ↦ ?_⟩
  have hα_ge1 : 1 ≤ α := hα_quad1.trans hα
  obtain ⟨hC_ne, hC_closed⟩ := isPeriodicOrbit_nonempty_isClosed hC
  have hreach : ENNReal.ofReal R₀ ≤ Metric.federerReachEdist C := hreach_unif α hα_ge1 C hC hCA
  have hinf_le_r₀ : Metric.infDist z C ≤ r₀ := by
    nlinarith [Metric.infDist_nonneg (x := z) (s := C)]
  have hz_unp : z ∈ Metric.unpSet C :=
    Metric.infDist_lt_subset_unpSet_of_le_federerReachEdist hC_ne hC_closed hreach
      (hinf_le_r₀.trans_lt hr₀_lt_R₀)
  have hfderiv : HasFDerivAt (fun y ↦ Metric.infDist y C ^ 2)
      ((2 : ℝ) • innerSL ℝ (z - Metric.nearestPointProj C z)) z :=
    Metric.hasFDerivAt_infDist_sq hC_ne hC_closed hz_unp
  set p : EuclideanSpace ℝ (Fin 2) := Metric.nearestPointProj C z
  have hp_proj : p ∈ Metric.metricProjSet C z :=
    Metric.nearestPointProj_mem_metricProjSet_of_mem_unpSet hz_unp
  have hpC : p ∈ C := Metric.nearestPointProj_mem_of_mem_unpSet hz_unp
  have hpA : p ∈ annulus := hCA hpC
  have hzp_norm : ‖z - p‖ = Metric.infDist z C := by
    rw [← dist_eq_norm]
    exact Metric.dist_nearestPointProj_of_mem_unpSet hz_unp
  have hnorm_cone : z - p ∈ Metric.federerNormalCone C p :=
    Metric.sub_mem_federerNormalCone_of_mem_metricProjSet hp_proj
  have horth : inner ℝ (z - p) (driftVec α p) = 0 := by
    rcases hC with ⟨γ, _, _, hγ, _, _, hC_eq⟩
    have hp_range : p ∈ Set.range γ := hC_eq ▸ hpC
    obtain ⟨t₀, ht₀⟩ := hp_range
    have hγ_t₀ : HasDerivAt γ (driftVec α p) t₀ := ht₀ ▸ hγ t₀
    have hmem_C : ∀ t : ℝ, γ t ∈ C := fun t ↦ hC_eq ▸ ⟨t, rfl⟩
    have hsub := Metric.federerNormalCone_subset_orthogonal_range_fderiv
      hγ_t₀.hasFDerivAt ht₀ (Eventually.of_forall hmem_C) hnorm_cone
    rw [SetLike.mem_coe, Submodule.mem_orthogonal] at hsub
    have h1 := hsub (driftVec α p) ⟨1, by simp⟩
    rwa [real_inner_comm]
  obtain ⟨hq1, hq2, hdrift_ub⟩ := hquad_unif α hα p hpA
  have hquad_ge : α ^ 2 ≤ normalQuadForm α p := by linarith
  have hα_pos : 0 < α := by linarith
  have hdrift_pos : 0 < ‖driftVec α p‖ ^ 2 := by
    by_contra! hnonpos
    have hzero : driftVec α p = 0 := by
      have hn0 : ‖driftVec α p‖ = 0 := by nlinarith [norm_nonneg (driftVec α p)]
      exact norm_eq_zero.mp hn0
    have hnq0 : normalQuadForm α p = 0 := by simp [normalQuadForm_def, hzero]
    nlinarith
  have horth' : inner ℝ (driftVec α p) (z - p) = 0 := by rwa [real_inner_comm]
  obtain ⟨hcol, hw_norm⟩ := planar_orth_collinear_sq horth'
  let w : EuclideanSpace ℝ (Fin 2) := planarPt (driftVec α p 1) (-driftVec α p 0)
  let s : ℝ := inner ℝ w (z - p) / ‖driftVec α p‖ ^ 2
  have hzp_eq : z - p = s • w := by
    have h1 : (‖driftVec α p‖ ^ 2)⁻¹ • (‖driftVec α p‖ ^ 2 • (z - p)) = z - p := by
      rw [smul_smul, inv_mul_cancel₀ hdrift_pos.ne', one_smul]
    rw [← h1, hcol, smul_smul]
    change ((‖driftVec α p‖ ^ 2)⁻¹ * inner ℝ w (z - p)) • w =
      (inner ℝ w (z - p) / ‖driftVec α p‖ ^ 2) • w
    congr 1
    ring
  have hzp_sq : ‖z - p‖ ^ 2 = s ^ 2 * ‖driftVec α p‖ ^ 2 := by
    rw [hzp_eq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hw_norm]
  have hquad_term : inner ℝ (z - p) (driftVecFDeriv α p (z - p)) ≤ -(1 / 20) * ‖z - p‖ ^ 2 := by
    have hlin : driftVecFDeriv α p (s • w) = s • driftVecFDeriv α p w :=
      (driftVecFDeriv α p).map_smul s w
    rw [hzp_sq, hzp_eq, hlin, real_inner_smul_left, real_inner_smul_right,
      inner_perp_driftVecFDeriv_perp]
    have heq1 : s * (s * -normalQuadForm α p) = -(s ^ 2 * normalQuadForm α p) := by ring
    rw [heq1]
    have hmul1 : α ^ 2 * ‖driftVec α p‖ ^ 2 ≤ normalQuadForm α p * (20 * α ^ 2) :=
      mul_le_mul hquad_ge hdrift_ub (sq_nonneg _) (by linarith [sq_nonneg α])
    have hmul2 : (1 / 20) * (s ^ 2 * ‖driftVec α p‖ ^ 2) ≤ s ^ 2 * normalQuadForm α p := by
      have hα2_pos : 0 < α ^ 2 := sq_pos_of_pos hα_pos
      nlinarith [sq_nonneg s]
    linarith
  obtain ⟨_, _, _, hp_le3, _, _, _⟩ := annulus_coord_bounds hpA
  have hrem_bound : ‖driftVec α z - driftVec α p - driftVecFDeriv α p (z - p)‖ ≤
      4 * ‖z - p‖ ^ 2 := by
    have h1 := driftVec_sub_fderiv_bound α p z
    have hzp_le : ‖z - p‖ ≤ 1 / 160 := hzp_norm ▸ hinf_le_r₀.trans hr₀_le
    have hcoeff : ‖p‖ + ‖z - p‖ / 3 ≤ 4 := by linarith
    exact h1.trans (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _))
  have hrem_term : inner ℝ (z - p) (driftVec α z - driftVec α p - driftVecFDeriv α p (z - p)) ≤
      (1 / 40) * ‖z - p‖ ^ 2 := by
    have hcs : inner ℝ (z - p) (driftVec α z - driftVec α p - driftVecFDeriv α p (z - p)) ≤
        ‖z - p‖ * ‖driftVec α z - driftVec α p - driftVecFDeriv α p (z - p)‖ :=
      real_inner_le_norm _ _
    have hzp_le : ‖z - p‖ ≤ 1 / 160 := hzp_norm ▸ hinf_le_r₀.trans hr₀_le
    have hzp_nn : 0 ≤ ‖z - p‖ := norm_nonneg _
    have hmul : ‖z - p‖ * ‖driftVec α z - driftVec α p - driftVecFDeriv α p (z - p)‖ ≤
        ‖z - p‖ * (4 * ‖z - p‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hrem_bound hzp_nn
    nlinarith [sq_nonneg ‖z - p‖]
  have htotal :
      inner ℝ (driftVec α z) ((2 : ℝ) • (z - p)) ≤ -(1 / 20) * Metric.infDist z C ^ 2 := by
    have hdecomp : inner ℝ (driftVec α z) ((2 : ℝ) • (z - p)) =
        2 * inner ℝ (z - p) (driftVec α p) +
          2 * inner ℝ (z - p) (driftVecFDeriv α p (z - p)) +
          2 * inner ℝ (z - p) (driftVec α z - driftVec α p - driftVecFDeriv α p (z - p)) := by
      have hvec : driftVec α z = driftVec α p + driftVecFDeriv α p (z - p) +
          (driftVec α z - driftVec α p - driftVecFDeriv α p (z - p)) := by abel
      conv_lhs =>
        rw [real_inner_smul_right, real_inner_comm (z - p) (driftVec α z), hvec,
          inner_add_right, inner_add_right]
      ring
    have hsum_le : inner ℝ (driftVec α z) ((2 : ℝ) • (z - p)) ≤ -(1 / 20) * ‖z - p‖ ^ 2 := by
      rw [hdecomp, horth]
      linarith
    rwa [hzp_norm] at hsum_le
  exact ⟨hz_unp, hfderiv, horth, htotal⟩

end

end Papers.arxiv_2604_11134
