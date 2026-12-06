module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debomita Chakraborty, Saurabh Trivedi, "On
   Strong Bi-Lipschitz Triviality of Deformations", arXiv:2609.17034,
   https://arxiv.org/abs/2609.17034. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_17034.Defs
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Bi-Lipschitz Triviality of the Counterexample Deformation

Formalization of Proposition 2.2 from Debomita Chakraborty and Saurabh Trivedi, *On Strong
Bi-Lipschitz Triviality of Deformations* (`arXiv:2609.17034`), showing that for `0 < ε < 1` the
one-parameter deformation $F(x, y, t) = \rho(\kappa_\varepsilon(x, t)) + y^2$ is bi-Lipschitz
trivial via the parameter-preserving bi-Lipschitz homeomorphism
$\Phi(x, y, t) = (\kappa_\varepsilon(x, t), y, t)$.

## Main declarations

- `Papers.arxiv_2609_17034.hasDerivAt_kappa_fst`,
  `Papers.arxiv_2609_17034.hasDerivAt_kappa_snd`: partial derivatives of $\kappa_\varepsilon$
  away from $(0, 0)$.
- `Papers.arxiv_2609_17034.kappa_fst_bounds`, `Papers.arxiv_2609_17034.kappa_snd_bound`,
  `Papers.arxiv_2609_17034.kappa_lipschitz_bound`: coordinate-wise MVT estimates and joint
  Lipschitz bound for $\kappa_\varepsilon$.
- `Papers.arxiv_2609_17034.psi`, `Papers.arxiv_2609_17034.psi_lipschitz_bound`: fiberwise
  inverse of $x \mapsto \kappa_\varepsilon(x, t)$ for $|\varepsilon| < 1$ and its Lipschitz bound.
- `Papers.arxiv_2609_17034.forwardTriv`, `Papers.arxiv_2609_17034.inverseTriv`,
  `Papers.arxiv_2609_17034.forwardTriv_biLipschitzWith`,
  `Papers.arxiv_2609_17034.inverseTriv_biLipschitzWith`: parameter-preserving bi-Lipschitz
  trivializing homeomorphisms $\Phi$ and $\Phi^{-1}$.
- `Papers.arxiv_2609_17034.counterexampleDefm_isBiLipschitzTrivial`: Proposition 2.2,
  establishing that $F$ is bi-Lipschitz trivial for $0 < \varepsilon < 1$.

## Source correspondence

- `StrongTriviality.tex:275-311`: partial derivatives of $\kappa$ away from $(0, 0)$ and
  derivative bounds $1 - |\varepsilon| \le \partial_x \kappa \le 1 + |\varepsilon|$ and
  $|\partial_t \kappa| \le |\varepsilon|$.
- `StrongTriviality.tex:313-348`: MVT coordinate estimates (1)–(2) and Lipschitz continuity of
  $(x, t) \mapsto (\kappa(x, t), t)$.
- `StrongTriviality.tex:350-385`: fiberwise strict monotonicity, surjectivity, inverse
  $\psi(u, t)$, and Lipschitz estimate (3).
- `StrongTriviality.tex:386-427`: bi-Lipschitz property of $\Phi$ and $\Phi^{-1}$, identity
  $F(\Phi^{-1}(u, v, t)) = f(u, v)$, and bi-Lipschitz triviality of $F$.

## Formalization Notes

None.
-/

public section

open scoped Topology NNReal

namespace Papers.arxiv_2609_17034

/-! ### Algebraic Helpers for `(x^2 + t^2)^(3/2)` -/

private lemma sum_sq_pos_of_ne_zero {x t : ℝ} (h : (x, t) ≠ 0) : 0 < x ^ 2 + t ^ 2 := by
  by_cases hx : x = 0
  · have ht : t ≠ 0 := fun ht ↦ h (Prod.ext hx ht)
    exact add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_ne_zero ht)
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg t)

private lemma rpow_three_halves_eq_mul_sqrt {s : ℝ} (hs : 0 < s) :
    s ^ ((3 : ℝ) / 2) = s * Real.sqrt s := by
  have h32 : (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 := by norm_num
  rw [h32, Real.rpow_add hs, Real.rpow_one, Real.sqrt_eq_rpow]

private lemma rpow_three_halves_eq_sqrt_pow_three {s : ℝ} (hs : 0 ≤ s) :
    s ^ ((3 : ℝ) / 2) = Real.sqrt s ^ 3 := by
  rcases eq_or_lt_of_le hs with rfl | hpos
  · norm_num
  · calc s ^ ((3 : ℝ) / 2)
        = s * Real.sqrt s := rpow_three_halves_eq_mul_sqrt hpos
      _ = Real.sqrt s ^ 2 * Real.sqrt s := by rw [Real.sq_sqrt hpos.le]
      _ = Real.sqrt s ^ 3 := by ring

private lemma abs_snd_cube_div_rpow_three_halves_le_one {x t : ℝ} (h : (x, t) ≠ 0) :
    |t ^ 3 / (x ^ 2 + t ^ 2) ^ ((3 : ℝ) / 2)| ≤ 1 := by
  have hs : 0 < x ^ 2 + t ^ 2 := sum_sq_pos_of_ne_zero h
  have hr : 0 < Real.sqrt (x ^ 2 + t ^ 2) := Real.sqrt_pos.mpr hs
  have ht : |t| ≤ Real.sqrt (x ^ 2 + t ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg x))
  rw [rpow_three_halves_eq_sqrt_pow_three hs.le, abs_div, abs_pow, abs_pow, abs_of_pos hr,
    div_le_one (pow_pos hr 3)]
  gcongr

private lemma abs_fst_cube_div_rpow_three_halves_le_one {x t : ℝ} (h : (x, t) ≠ 0) :
    |x ^ 3 / (x ^ 2 + t ^ 2) ^ ((3 : ℝ) / 2)| ≤ 1 := by
  have hs : 0 < x ^ 2 + t ^ 2 := sum_sq_pos_of_ne_zero h
  have hr : 0 < Real.sqrt (x ^ 2 + t ^ 2) := Real.sqrt_pos.mpr hs
  have hx : |x| ≤ Real.sqrt (x ^ 2 + t ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg t))
  rw [rpow_three_halves_eq_sqrt_pow_three hs.le, abs_div, abs_pow, abs_pow, abs_of_pos hr,
    div_le_one (pow_pos hr 3)]
  gcongr

/-! ### Partial Derivatives of `κ` Away from `(0, 0)` -/

private lemma hasDerivAt_mul_div_sqrt {a b u : ℝ} (h : (u, b) ≠ 0) :
    HasDerivAt (fun u' : ℝ ↦ (a * u') / Real.sqrt (u' ^ 2 + b ^ 2))
      (a * b ^ 2 / (u ^ 2 + b ^ 2) ^ ((3 : ℝ) / 2)) u := by
  have hs : 0 < u ^ 2 + b ^ 2 := sum_sq_pos_of_ne_zero h
  have hr : 0 < Real.sqrt (u ^ 2 + b ^ 2) := Real.sqrt_pos.mpr hs
  have h1 : HasDerivAt (fun u' : ℝ ↦ u' ^ 2 + b ^ 2) (2 * u) u := by
    simpa using (hasDerivAt_pow 2 u).add_const (b ^ 2)
  have h2 : HasDerivAt (fun u' : ℝ ↦ Real.sqrt (u' ^ 2 + b ^ 2))
      ((2 * u) / (2 * Real.sqrt (u ^ 2 + b ^ 2))) u :=
    h1.sqrt hs.ne'
  have h3 : HasDerivAt (fun u' : ℝ ↦ a * u') (a * 1) u :=
    (hasDerivAt_id u).const_mul a
  have h4 := h3.div h2 hr.ne'
  have hval :
      ((a * 1) * Real.sqrt (u ^ 2 + b ^ 2) -
        (a * u) * ((2 * u) / (2 * Real.sqrt (u ^ 2 + b ^ 2)))) /
        (Real.sqrt (u ^ 2 + b ^ 2)) ^ 2 =
      a * b ^ 2 / (u ^ 2 + b ^ 2) ^ ((3 : ℝ) / 2) := by
    rw [rpow_three_halves_eq_mul_sqrt hs, Real.sq_sqrt hs.le]
    field_simp [hs.ne', hr.ne']
    rw [Real.sq_sqrt hs.le]
    ring
  exact hval ▸ h4

/-- Partial derivative `∂_x κ_ε(x, t) = 1 + ε * t^3 / (x^2 + t^2)^(3/2)` away from `(0, 0)`. -/
theorem hasDerivAt_kappa_fst {ε x t : ℝ} (h : (x, t) ≠ 0) :
    HasDerivAt (fun x' ↦ kappa ε (x', t))
      (1 + ε * (t ^ 3 / (x ^ 2 + t ^ 2) ^ ((3 : ℝ) / 2))) x := by
  have h1 : HasDerivAt (fun x' : ℝ ↦ x' + ε * ((t * x') / Real.sqrt (x' ^ 2 + t ^ 2)))
      (1 + ε * (t * t ^ 2 / (x ^ 2 + t ^ 2) ^ ((3 : ℝ) / 2))) x :=
    (hasDerivAt_id x).add ((hasDerivAt_mul_div_sqrt (a := t) h).const_mul ε)
  have hval : 1 + ε * (t * t ^ 2 / (x ^ 2 + t ^ 2) ^ ((3 : ℝ) / 2)) =
      1 + ε * (t ^ 3 / (x ^ 2 + t ^ 2) ^ ((3 : ℝ) / 2)) := by
    ring
  have hev : (fun x' ↦ kappa ε (x', t)) =ᶠ[𝓝 x]
      (fun x' ↦ x' + ε * ((t * x') / Real.sqrt (x' ^ 2 + t ^ 2))) := by
    by_cases ht : t = 0
    · have hx : x ≠ 0 := fun hx ↦ h (Prod.ext hx ht)
      filter_upwards [isOpen_ne.mem_nhds hx] with x' hx'
      exact kappa_of_ne ε fun h0 ↦ hx' (Prod.mk.inj h0).1
    · exact Filter.Eventually.of_forall fun x' ↦
        kappa_of_ne ε fun h0 ↦ ht (Prod.mk.inj h0).2
  exact hval ▸ h1.congr_of_eventuallyEq hev

/-- Partial derivative `∂_t κ_ε(x, t) = ε * x^3 / (x^2 + t^2)^(3/2)` away from `(0, 0)`. -/
theorem hasDerivAt_kappa_snd {ε x t : ℝ} (h : (x, t) ≠ 0) :
    HasDerivAt (fun t' ↦ kappa ε (x, t'))
      (ε * (x ^ 3 / (x ^ 2 + t ^ 2) ^ ((3 : ℝ) / 2))) t := by
  have htx : (t, x) ≠ 0 := fun h0 ↦ h (Prod.ext (Prod.mk.inj h0).2 (Prod.mk.inj h0).1)
  have h1 : HasDerivAt (fun t' : ℝ ↦ x + ε * ((x * t') / Real.sqrt (t' ^ 2 + x ^ 2)))
      (ε * (x * x ^ 2 / (t ^ 2 + x ^ 2) ^ ((3 : ℝ) / 2))) t :=
    ((hasDerivAt_mul_div_sqrt (a := x) htx).const_mul ε).const_add x
  have hval : ε * (x * x ^ 2 / (t ^ 2 + x ^ 2) ^ ((3 : ℝ) / 2)) =
      ε * (x ^ 3 / (x ^ 2 + t ^ 2) ^ ((3 : ℝ) / 2)) := by
    have hsum : t ^ 2 + x ^ 2 = x ^ 2 + t ^ 2 := add_comm _ _
    rw [hsum]
    ring
  have hev : (fun t' ↦ kappa ε (x, t')) =ᶠ[𝓝 t]
      (fun t' ↦ x + ε * ((x * t') / Real.sqrt (t' ^ 2 + x ^ 2))) := by
    by_cases hx : x = 0
    · have ht : t ≠ 0 := fun ht ↦ h (Prod.ext hx ht)
      filter_upwards [isOpen_ne.mem_nhds ht] with t' ht'
      rw [kappa_of_ne ε fun h0 ↦ ht' (Prod.mk.inj h0).2]
      have hsum : t' ^ 2 + x ^ 2 = x ^ 2 + t' ^ 2 := add_comm _ _
      rw [hsum]; ring
    · refine Filter.Eventually.of_forall fun t' ↦ ?_
      dsimp only
      rw [kappa_of_ne ε fun h0 ↦ hx (Prod.mk.inj h0).1]
      have hsum : t' ^ 2 + x ^ 2 = x ^ 2 + t' ^ 2 := add_comm _ _
      rw [hsum]; ring
  exact hval ▸ h1.congr_of_eventuallyEq hev

theorem deriv_kappa_fst {ε x t : ℝ} (h : (x, t) ≠ 0) :
    deriv (fun x' ↦ kappa ε (x', t)) x =
      1 + ε * (t ^ 3 / (x ^ 2 + t ^ 2) ^ ((3 : ℝ) / 2)) :=
  (hasDerivAt_kappa_fst h).deriv

theorem deriv_kappa_snd {ε x t : ℝ} (h : (x, t) ≠ 0) :
    deriv (fun t' ↦ kappa ε (x, t')) t =
      ε * (x ^ 3 / (x ^ 2 + t ^ 2) ^ ((3 : ℝ) / 2)) :=
  (hasDerivAt_kappa_snd h).deriv

theorem differentiable_kappa_fst {ε t : ℝ} (ht : t ≠ 0) :
    Differentiable ℝ (fun x ↦ kappa ε (x, t)) := fun x ↦
  (@hasDerivAt_kappa_fst ε x t fun h0 ↦ ht (Prod.mk.inj h0).2).differentiableAt

theorem differentiable_kappa_snd {ε x : ℝ} (hx : x ≠ 0) :
    Differentiable ℝ (fun t ↦ kappa ε (x, t)) := fun t ↦
  (@hasDerivAt_kappa_snd ε x t fun h0 ↦ hx (Prod.mk.inj h0).1).differentiableAt

/-- Derivative bounds `1 - |ε| ≤ ∂_x κ_ε(x, t) ≤ 1 + |ε|` away from `(0, 0)`. -/
theorem kappa_fst_deriv_bounds {ε x t : ℝ} (h : (x, t) ≠ 0) :
    1 - |ε| ≤ deriv (fun x' ↦ kappa ε (x', t)) x ∧
      deriv (fun x' ↦ kappa ε (x', t)) x ≤ 1 + |ε| := by
  rw [deriv_kappa_fst h]
  have hb : |ε * (t ^ 3 / (x ^ 2 + t ^ 2) ^ ((3 : ℝ) / 2))| ≤ |ε| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg ε) (abs_snd_cube_div_rpow_three_halves_le_one h)
  obtain ⟨hlo, hhi⟩ := abs_le.mp hb
  exact ⟨by linarith, by linarith⟩

/-- Derivative bound `|∂_t κ_ε(x, t)| ≤ |ε|` away from `(0, 0)`. -/
theorem abs_kappa_snd_deriv_le {ε x t : ℝ} (h : (x, t) ≠ 0) :
    |deriv (fun t' ↦ kappa ε (x, t')) t| ≤ |ε| := by
  rw [deriv_kappa_snd h, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg ε) (abs_fst_cube_div_rpow_three_halves_le_one h)

/-! ### Mean-Value Coordinate Estimates and Lipschitz Bound for `κ` -/

/-- For every fixed `t` and `|ε| < 1`,
`(1 - |ε|) * |x₁ - x₂| ≤ |κ_ε(x₁, t) - κ_ε(x₂, t)| ≤ (1 + |ε|) * |x₁ - x₂|`. -/
theorem kappa_fst_bounds {ε : ℝ} (hε : |ε| < 1) (t x₁ x₂ : ℝ) :
    (1 - |ε|) * |x₁ - x₂| ≤ |kappa ε (x₁, t) - kappa ε (x₂, t)| ∧
      |kappa ε (x₁, t) - kappa ε (x₂, t)| ≤ (1 + |ε|) * |x₁ - x₂| := by
  by_cases ht : t = 0
  · subst ht
    rw [kappa_zero_right, kappa_zero_right]
    have habs : 0 ≤ |ε| := abs_nonneg ε
    have hnonneg : 0 ≤ |x₁ - x₂| := abs_nonneg _
    exact ⟨by nlinarith, by nlinarith⟩
  · have hdiff : Differentiable ℝ (fun x' ↦ kappa ε (x', t)) := differentiable_kappa_fst ht
    have hlo : ∀ x, 1 - |ε| ≤ deriv (fun x' ↦ kappa ε (x', t)) x := fun x ↦
      (kappa_fst_deriv_bounds fun h0 ↦ ht (Prod.mk.inj h0).2).1
    have hhi : ∀ x, deriv (fun x' ↦ kappa ε (x', t)) x ≤ 1 + |ε| := fun x ↦
      (kappa_fst_deriv_bounds fun h0 ↦ ht (Prod.mk.inj h0).2).2
    have hm : 0 < 1 - |ε| := sub_pos.mpr hε
    have hbi := biLipschitzWith_of_deriv_bounds hdiff hm hlo hhi
    obtain ⟨h1, h2⟩ := biLipschitzWith_iff_dist.mp hbi x₁ x₂
    have hcoe1 : (Real.toNNReal (1 - |ε|)⁻¹ : ℝ) = (1 - |ε|)⁻¹ :=
      Real.coe_toNNReal _ (inv_nonneg.mpr hm.le)
    have hcoe2 : (Real.toNNReal (1 + |ε|) : ℝ) = 1 + |ε| :=
      Real.coe_toNNReal _ (by positivity)
    rw [Real.dist_eq, Real.dist_eq, hcoe1] at h1
    rw [Real.dist_eq, Real.dist_eq, hcoe2] at h2
    exact ⟨(le_inv_mul_iff₀ hm).mp h1, h2⟩

/-- For every fixed `x`, `|κ_ε(x, t₁) - κ_ε(x, t₂)| ≤ |ε| * |t₁ - t₂|`. -/
theorem kappa_snd_bound (ε x t₁ t₂ : ℝ) :
    |kappa ε (x, t₁) - kappa ε (x, t₂)| ≤ |ε| * |t₁ - t₂| := by
  by_cases hx : x = 0
  · subst hx
    rw [kappa_zero_left, kappa_zero_left, sub_self, abs_zero]
    exact mul_nonneg (abs_nonneg ε) (abs_nonneg _)
  · have hdiff : Differentiable ℝ (fun t' ↦ kappa ε (x, t')) := differentiable_kappa_snd hx
    have hb : ∀ t, |deriv (fun t' ↦ kappa ε (x, t')) t| ≤ |ε| := fun t ↦
      abs_kappa_snd_deriv_le fun h0 ↦ hx (Prod.mk.inj h0).1
    have hstep : ∀ ⦃a b : ℝ⦄, a ≤ b → |kappa ε (x, a) - kappa ε (x, b)| ≤ |ε| * |a - b| := by
      intro a b hab
      have hlo : -|ε| * (b - a) ≤ kappa ε (x, b) - kappa ε (x, a) :=
        mul_sub_le_image_sub_of_le_deriv hdiff (fun t ↦ (abs_le.mp (hb t)).1) hab
      have hhi : kappa ε (x, b) - kappa ε (x, a) ≤ |ε| * (b - a) :=
        image_sub_le_mul_sub_of_deriv_le hdiff (fun t ↦ (abs_le.mp (hb t)).2) hab
      rw [abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab), abs_sub_comm, abs_le]
      exact ⟨by linarith, hhi⟩
    rcases le_total t₁ t₂ with h12 | h21
    · exact hstep h12
    · rw [abs_sub_comm t₁ t₂, abs_sub_comm (kappa ε (x, t₁)) (kappa ε (x, t₂))]
      exact hstep h21

/-- Joint Lipschitz bound for `κ_ε` on `ℝ × ℝ`. -/
theorem kappa_lipschitz_bound {ε : ℝ} (hε : |ε| < 1) (z₁ z₂ : ℝ × ℝ) :
    |kappa ε z₁ - kappa ε z₂| ≤ (1 + |ε|) * |z₁.1 - z₂.1| + |ε| * |z₁.2 - z₂.2| := by
  calc |kappa ε z₁ - kappa ε z₂|
      = |(kappa ε (z₁.1, z₁.2) - kappa ε (z₂.1, z₁.2)) +
          (kappa ε (z₂.1, z₁.2) - kappa ε (z₂.1, z₂.2))| := by ring_nf
    _ ≤ |kappa ε (z₁.1, z₁.2) - kappa ε (z₂.1, z₁.2)| +
          |kappa ε (z₂.1, z₁.2) - kappa ε (z₂.1, z₂.2)| := abs_add_le _ _
    _ ≤ (1 + |ε|) * |z₁.1 - z₂.1| + |ε| * |z₁.2 - z₂.2| :=
          add_le_add (kappa_fst_bounds hε z₁.2 z₁.1 z₂.1).2 (kappa_snd_bound ε z₂.1 z₁.2 z₂.2)

/-- Lower coercivity bound `(1 - |ε|) * |x| ≤ |κ_ε(x, t)|` for `|ε| < 1`. -/
theorem abs_kappa_ge {ε : ℝ} (hε : |ε| < 1) (x t : ℝ) :
    (1 - |ε|) * |x| ≤ |kappa ε (x, t)| := by
  have h := (kappa_fst_bounds hε t x 0).1
  simpa using h

/-! ### Fiberwise Strict Monotonicity, Surjectivity, and Inverse `ψ` -/

/-- For `|ε| < 1` and fixed `t`, the map `x ↦ κ_ε(x, t)` is strictly increasing. -/
theorem kappa_fst_strictMono {ε : ℝ} (hε : |ε| < 1) (t : ℝ) :
    StrictMono (fun x ↦ kappa ε (x, t)) := by
  by_cases ht : t = 0
  · subst ht
    intro x₁ x₂ hlt
    simpa [kappa_zero_right] using hlt
  · refine strictMono_of_deriv_pos fun x ↦ ?_
    have hpos : 0 < 1 - |ε| := sub_pos.mpr hε
    exact hpos.trans_le (kappa_fst_deriv_bounds fun h0 ↦ ht (Prod.mk.inj h0).2).1

/-- For `|ε| < 1` and fixed `t`, the map `x ↦ κ_ε(x, t)` is continuous. -/
theorem kappa_fst_continuous {ε : ℝ} (hε : |ε| < 1) (t : ℝ) :
    Continuous (fun x ↦ kappa ε (x, t)) := by
  rw [Metric.continuous_iff]
  intro x δ hδ
  have hpos : 0 < 1 + |ε| := by linarith [abs_nonneg ε]
  refine ⟨δ / (1 + |ε|), div_pos hδ hpos, fun x' hx' ↦ ?_⟩
  rw [Real.dist_eq] at hx' ⊢
  calc |kappa ε (x', t) - kappa ε (x, t)|
      ≤ (1 + |ε|) * |x' - x| := (kappa_fst_bounds hε t x' x).2
    _ < (1 + |ε|) * (δ / (1 + |ε|)) := mul_lt_mul_of_pos_left hx' hpos
    _ = δ := mul_div_cancel₀ δ hpos.ne'

/-- For `|ε| < 1` and fixed `t`, the map `x ↦ κ_ε(x, t)` is surjective onto `ℝ`. -/
theorem kappa_fst_surjective {ε : ℝ} (hε : |ε| < 1) (t : ℝ) :
    Function.Surjective (fun x ↦ kappa ε (x, t)) := by
  intro u
  set c : ℝ := 1 - |ε|
  have hc : 0 < c := sub_pos.mpr hε
  set R : ℝ := |u| / c + 1
  have hR : 0 < R := by positivity
  have hnonneg : 0 ≤ kappa ε (R, t) := by
    have hlt := kappa_fst_strictMono hε t hR
    simpa using hlt.le
  have hR_ge_abs : |u| + c ≤ kappa ε (R, t) := by
    have hge : c * |R| ≤ |kappa ε (R, t)| := abs_kappa_ge hε R t
    rw [abs_of_pos hR, abs_of_nonneg hnonneg] at hge
    have hcalc : c * R = |u| + c := by
      dsimp [R]
      rw [mul_add, mul_div_cancel₀ _ hc.ne', mul_one]
    linarith
  have hR_ge : u ≤ kappa ε (R, t) := by
    linarith [le_abs_self u]
  have hnegR_le : kappa ε (-R, t) ≤ u := by
    rw [kappa_neg_fst]
    linarith [neg_abs_le u]
  have hmem : u ∈ Set.Icc (kappa ε (-R, t)) (kappa ε (R, t)) := ⟨hnegR_le, hR_ge⟩
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc (by linarith : -R ≤ R)
    (kappa_fst_continuous hε t).continuousOn hmem
  exact ⟨x, hx⟩

/-- For `|ε| < 1` and fixed `t`, the map `x ↦ κ_ε(x, t)` is bijective. -/
theorem kappa_fst_bijective {ε : ℝ} (hε : |ε| < 1) (t : ℝ) :
    Function.Bijective (fun x ↦ kappa ε (x, t)) :=
  ⟨(kappa_fst_strictMono hε t).injective, kappa_fst_surjective hε t⟩

/-- Fiberwise inverse `ψ(u, t)` of `x ↦ κ_ε(x, t)` for `|ε| < 1`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def psi {ε : ℝ} (hε : |ε| < 1) (p : ℝ × ℝ) : ℝ :=
  Function.surjInv (kappa_fst_surjective hε p.2) p.1

theorem psi_def {ε : ℝ} (hε : |ε| < 1) (p : ℝ × ℝ) :
    psi hε p = Function.surjInv (kappa_fst_surjective hε p.2) p.1 :=
  rfl

theorem psi_apply {ε : ℝ} (hε : |ε| < 1) (u t : ℝ) :
    psi hε (u, t) = Function.surjInv (kappa_fst_surjective hε t) u :=
  rfl

@[simp]
theorem kappa_psi {ε : ℝ} (hε : |ε| < 1) (u t : ℝ) :
    kappa ε (psi hε (u, t), t) = u :=
  Function.surjInv_eq (kappa_fst_surjective hε t) u

@[simp]
theorem psi_kappa {ε : ℝ} (hε : |ε| < 1) (x t : ℝ) :
    psi hε (kappa ε (x, t), t) = x :=
  (kappa_fst_strictMono hε t).injective (kappa_psi hε (kappa ε (x, t)) t)

@[simp]
theorem psi_zero_right {ε : ℝ} (hε : |ε| < 1) (u : ℝ) :
    psi hε (u, 0) = u := by
  have h := psi_kappa hε u 0
  simpa using h

@[simp]
theorem psi_zero_left {ε : ℝ} (hε : |ε| < 1) (t : ℝ) :
    psi hε (0, t) = 0 := by
  have h := psi_kappa hε 0 t
  simpa using h

/-- Joint Lipschitz bound for the fiberwise inverse `ψ(u, t)` when `|ε| < 1`. -/
theorem psi_lipschitz_bound {ε : ℝ} (hε : |ε| < 1) (w₁ w₂ : ℝ × ℝ) :
    |psi hε w₁ - psi hε w₂| ≤ (|w₁.1 - w₂.1| + |ε| * |w₁.2 - w₂.2|) / (1 - |ε|) := by
  set x₁ : ℝ := psi hε w₁
  set x₂ : ℝ := psi hε w₂
  have hx₁ : kappa ε (x₁, w₁.2) = w₁.1 := kappa_psi hε w₁.1 w₁.2
  have hx₂ : kappa ε (x₂, w₂.2) = w₂.1 := kappa_psi hε w₂.1 w₂.2
  have hm : 0 < 1 - |ε| := sub_pos.mpr hε
  have h12 : |kappa ε (x₁, w₁.2) - kappa ε (x₂, w₂.2)| = |w₁.1 - w₂.1| := by
    rw [hx₁, hx₂]
  have hchain : (1 - |ε|) * |x₁ - x₂| ≤ |w₁.1 - w₂.1| + |ε| * |w₁.2 - w₂.2| := by
    calc (1 - |ε|) * |x₁ - x₂|
        ≤ |kappa ε (x₁, w₁.2) - kappa ε (x₂, w₁.2)| := (kappa_fst_bounds hε w₁.2 x₁ x₂).1
      _ = |(kappa ε (x₁, w₁.2) - kappa ε (x₂, w₂.2)) +
            (kappa ε (x₂, w₂.2) - kappa ε (x₂, w₁.2))| := by ring_nf
      _ ≤ |kappa ε (x₁, w₁.2) - kappa ε (x₂, w₂.2)| +
            |kappa ε (x₂, w₂.2) - kappa ε (x₂, w₁.2)| := abs_add_le _ _
      _ ≤ |w₁.1 - w₂.1| + |ε| * |w₂.2 - w₁.2| := by
            rw [h12]
            exact add_le_add le_rfl (kappa_snd_bound ε x₂ w₂.2 w₁.2)
      _ = |w₁.1 - w₂.1| + |ε| * |w₁.2 - w₂.2| := by rw [abs_sub_comm w₂.2 w₁.2]
  exact (le_div_iff₀' hm).mpr hchain

/-! ### Parameter-Preserving Bi-Lipschitz Trivializations `Φ` and `Φ⁻¹` -/

/-- The parameter-preserving map `Φ_ε(x, y, t) = (κ_ε(x, t), y, t)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def forwardTriv (ε : ℝ) (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    EuclideanSpace ℝ (Fin 2) × ℝ :=
  (mkVec2 (kappa ε (p.1 0, p.2)) (p.1 1), p.2)

theorem forwardTriv_def (ε : ℝ) (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    forwardTriv ε p = (mkVec2 (kappa ε (p.1 0, p.2)) (p.1 1), p.2) :=
  rfl

@[simp]
theorem forwardTriv_apply (ε : ℝ) (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    forwardTriv ε p = (mkVec2 (kappa ε (p.1 0, p.2)) (p.1 1), p.2) :=
  rfl

theorem forwardTriv_zero (ε : ℝ) : forwardTriv ε 0 = 0 := by
  simp

theorem forwardTriv_zero_time (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    forwardTriv ε (x, 0) = (x, 0) := by
  simp

/-- The parameter-preserving inverse map `Φ_ε⁻¹(u, v, t) = (ψ_ε(u, t), v, t)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def inverseTriv {ε : ℝ} (hε : |ε| < 1)
    (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    EuclideanSpace ℝ (Fin 2) × ℝ :=
  (mkVec2 (psi hε (p.1 0, p.2)) (p.1 1), p.2)

theorem inverseTriv_def {ε : ℝ} (hε : |ε| < 1) (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    inverseTriv hε p = (mkVec2 (psi hε (p.1 0, p.2)) (p.1 1), p.2) :=
  rfl

@[simp]
theorem inverseTriv_apply {ε : ℝ} (hε : |ε| < 1) (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    inverseTriv hε p = (mkVec2 (psi hε (p.1 0, p.2)) (p.1 1), p.2) :=
  rfl

theorem inverseTriv_zero {ε : ℝ} (hε : |ε| < 1) : inverseTriv hε 0 = 0 := by
  simp only [inverseTriv_apply, Prod.fst_zero, Prod.snd_zero, PiLp.zero_apply,
    psi_zero_left, mkVec2_zero_zero]
  rfl

theorem inverseTriv_zero_time {ε : ℝ} (hε : |ε| < 1) (x : EuclideanSpace ℝ (Fin 2)) :
    inverseTriv hε (x, 0) = (x, 0) := by
  simp only [inverseTriv_apply, psi_zero_right, mkVec2_coords]

theorem inverseTriv_forwardTriv {ε : ℝ} (hε : |ε| < 1) (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    inverseTriv hε (forwardTriv ε p) = p := by
  simp only [inverseTriv_apply, forwardTriv_apply, mkVec2_zero_coord, mkVec2_one_coord,
    psi_kappa, mkVec2_coords]

theorem forwardTriv_inverseTriv {ε : ℝ} (hε : |ε| < 1) (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    forwardTriv ε (inverseTriv hε p) = p := by
  simp only [forwardTriv_apply, inverseTriv_apply, mkVec2_zero_coord, mkVec2_one_coord,
    kappa_psi, mkVec2_coords]

/-- `Φ_ε` and `Φ_ε⁻¹` form a bijection on `EuclideanSpace ℝ (Fin 2) × ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def trivEquiv {ε : ℝ} (hε : |ε| < 1) :
    (EuclideanSpace ℝ (Fin 2) × ℝ) ≃ (EuclideanSpace ℝ (Fin 2) × ℝ) where
  toFun := forwardTriv ε
  invFun := inverseTriv hε
  left_inv := inverseTriv_forwardTriv hε
  right_inv := forwardTriv_inverseTriv hε

private lemma abs_coord_zero_diff_le_dist (x₁ x₂ : EuclideanSpace ℝ (Fin 2)) :
    |x₁ 0 - x₂ 0| ≤ dist x₁ x₂ := by
  have h : dist (mkVec2 (x₁ 0) (x₁ 1)) (mkVec2 (x₂ 0) (x₂ 1)) = dist x₁ x₂ := by
    rw [mkVec2_coords, mkVec2_coords]
  rw [← h, dist_mkVec2, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

private lemma abs_coord_one_diff_le_dist (x₁ x₂ : EuclideanSpace ℝ (Fin 2)) :
    |x₁ 1 - x₂ 1| ≤ dist x₁ x₂ := by
  have h : dist (mkVec2 (x₁ 0) (x₁ 1)) (mkVec2 (x₂ 0) (x₂ 1)) = dist x₁ x₂ := by
    rw [mkVec2_coords, mkVec2_coords]
  rw [← h, dist_mkVec2, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

private lemma dist_fibered_map_le {g : ℝ × ℝ → ℝ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hg : ∀ z₁ z₂ : ℝ × ℝ, |g z₁ - g z₂| ≤ A * |z₁.1 - z₂.1| + B * |z₁.2 - z₂.2|)
    (p₁ p₂ : EuclideanSpace ℝ (Fin 2) × ℝ) :
    dist (mkVec2 (g (p₁.1 0, p₁.2)) (p₁.1 1), p₁.2)
         (mkVec2 (g (p₂.1 0, p₂.2)) (p₂.1 1), p₂.2) ≤ (A + B + 1) * dist p₁ p₂ := by
  have hx : |p₁.1 0 - p₂.1 0| ≤ dist p₁ p₂ :=
    (abs_coord_zero_diff_le_dist p₁.1 p₂.1).trans (le_max_left _ _)
  have hy : |p₁.1 1 - p₂.1 1| ≤ dist p₁ p₂ :=
    (abs_coord_one_diff_le_dist p₁.1 p₂.1).trans (le_max_left _ _)
  have ht : |p₁.2 - p₂.2| ≤ dist p₁ p₂ := by
    rw [← Real.dist_eq]
    exact le_max_right _ _
  have h1 : dist (mkVec2 (g (p₁.1 0, p₁.2)) (p₁.1 1))
                 (mkVec2 (g (p₂.1 0, p₂.2)) (p₂.1 1)) ≤ (A + B + 1) * dist p₁ p₂ := by
    rw [dist_mkVec2]
    have hsqrt : Real.sqrt ((g (p₁.1 0, p₁.2) - g (p₂.1 0, p₂.2)) ^ 2 +
        (p₁.1 1 - p₂.1 1) ^ 2) ≤
        |g (p₁.1 0, p₁.2) - g (p₂.1 0, p₂.2)| + |p₁.1 1 - p₂.1 1| := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [← sq_abs (g _ - g _), ← sq_abs (p₁.1 1 - p₂.1 1)]
      nlinarith [abs_nonneg (g (p₁.1 0, p₁.2) - g (p₂.1 0, p₂.2)), abs_nonneg (p₁.1 1 - p₂.1 1)]
    have hg12 := hg (p₁.1 0, p₁.2) (p₂.1 0, p₂.2)
    calc Real.sqrt ((g (p₁.1 0, p₁.2) - g (p₂.1 0, p₂.2)) ^ 2 + (p₁.1 1 - p₂.1 1) ^ 2)
        ≤ |g (p₁.1 0, p₁.2) - g (p₂.1 0, p₂.2)| + |p₁.1 1 - p₂.1 1| := hsqrt
      _ ≤ (A * |p₁.1 0 - p₂.1 0| + B * |p₁.2 - p₂.2|) + |p₁.1 1 - p₂.1 1| :=
            add_le_add hg12 le_rfl
      _ ≤ (A * dist p₁ p₂ + B * dist p₁ p₂) + dist p₁ p₂ := by gcongr
      _ = (A + B + 1) * dist p₁ p₂ := by ring
  have h2 : dist p₁.2 p₂.2 ≤ (A + B + 1) * dist p₁ p₂ := by
    rw [Real.dist_eq]
    nlinarith [dist_nonneg (x := p₁) (y := p₂)]
  exact max_le h1 h2

/-- Global Lipschitz continuity of `forwardTriv ε` for `|ε| < 1`. -/
theorem forwardTriv_lipschitzWith {ε : ℝ} (hε : |ε| < 1) :
    LipschitzWith (Real.toNNReal (2 + 2 * |ε|)) (forwardTriv ε) := by
  refine LipschitzWith.of_dist_le_mul fun p₁ p₂ ↦ ?_
  have hpos : 0 ≤ 2 + 2 * |ε| := by positivity
  rw [Real.coe_toNNReal _ hpos]
  have h := dist_fibered_map_le (by linarith [abs_nonneg ε]) (abs_nonneg ε)
    (kappa_lipschitz_bound hε) p₁ p₂
  have heq : (1 + |ε|) + |ε| + 1 = 2 + 2 * |ε| := by ring
  rw [← heq]
  exact h

/-- Global Lipschitz continuity of `inverseTriv hε` for `|ε| < 1`. -/
theorem inverseTriv_lipschitzWith {ε : ℝ} (hε : |ε| < 1) :
    LipschitzWith (Real.toNNReal ((1 + |ε|) / (1 - |ε|) + 1)) (inverseTriv hε) := by
  refine LipschitzWith.of_dist_le_mul fun p₁ p₂ ↦ ?_
  have hm : 0 < 1 - |ε| := sub_pos.mpr hε
  have hpos : 0 ≤ (1 + |ε|) / (1 - |ε|) + 1 := by positivity
  rw [Real.coe_toNNReal _ hpos]
  have hg : ∀ w₁ w₂ : ℝ × ℝ,
      |psi hε w₁ - psi hε w₂| ≤
        (1 - |ε|)⁻¹ * |w₁.1 - w₂.1| + (|ε| / (1 - |ε|)) * |w₁.2 - w₂.2| := by
    intro w₁ w₂
    calc |psi hε w₁ - psi hε w₂|
        ≤ (|w₁.1 - w₂.1| + |ε| * |w₁.2 - w₂.2|) / (1 - |ε|) := psi_lipschitz_bound hε w₁ w₂
      _ = (1 - |ε|)⁻¹ * |w₁.1 - w₂.1| + (|ε| / (1 - |ε|)) * |w₁.2 - w₂.2| := by ring
  have h := dist_fibered_map_le (inv_nonneg.mpr hm.le) (div_nonneg (abs_nonneg ε) hm.le) hg p₁ p₂
  have heq : (1 - |ε|)⁻¹ + |ε| / (1 - |ε|) + 1 = (1 + |ε|) / (1 - |ε|) + 1 := by
    field_simp [hm.ne']
  rw [← heq]
  exact h

/-- `Φ_ε(x, y, t) = (κ_ε(x, t), y, t)` is globally bi-Lipschitz for `|ε| < 1`. -/
theorem forwardTriv_biLipschitzWith {ε : ℝ} (hε : |ε| < 1) :
    ∃ K₁ K₂ : ℝ≥0, BiLipschitzWith K₁ K₂ (forwardTriv ε) := by
  refine ⟨Real.toNNReal ((1 + |ε|) / (1 - |ε|) + 1), Real.toNNReal (2 + 2 * |ε|), ?_⟩
  refine biLipschitzWith_iff_dist.mpr fun p₁ p₂ ↦ ?_
  refine ⟨?_, (forwardTriv_lipschitzWith hε).dist_le_mul p₁ p₂⟩
  calc dist p₁ p₂
      = dist (inverseTriv hε (forwardTriv ε p₁)) (inverseTriv hε (forwardTriv ε p₂)) := by
          rw [inverseTriv_forwardTriv, inverseTriv_forwardTriv]
    _ ≤ ↑(Real.toNNReal ((1 + |ε|) / (1 - |ε|) + 1)) *
          dist (forwardTriv ε p₁) (forwardTriv ε p₂) :=
          (inverseTriv_lipschitzWith hε).dist_le_mul _ _

/-- `Φ_ε⁻¹(u, v, t) = (ψ_ε(u, t), v, t)` is globally bi-Lipschitz for `|ε| < 1`. -/
theorem inverseTriv_biLipschitzWith {ε : ℝ} (hε : |ε| < 1) :
    ∃ K₁ K₂ : ℝ≥0, BiLipschitzWith K₁ K₂ (inverseTriv hε) := by
  obtain ⟨K₁, K₂, hbi⟩ := forwardTriv_biLipschitzWith hε
  exact ⟨K₂, K₁, (trivEquiv hε).biLipschitzWith_symm hbi⟩

/-- Trivialization identity `F_ε(Φ_ε⁻¹(u, v, t)) = f_0(u, v)`. -/
theorem counterexampleDefm_comp_inverseTriv {ε : ℝ} (hε : |ε| < 1)
    (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    counterexampleDefm ε (inverseTriv hε p) = centralGerm p.1 := by
  simp only [counterexampleDefm_apply, inverseTriv_apply, mkVec2_zero_coord, mkVec2_one_coord,
    kappa_psi, centralGerm_apply]

/-- Equivalent slice identity `F_ε(x, y, t) = f_0(κ_ε(x, t), y)`. -/
theorem counterexampleDefm_eq_centralGerm_forwardTriv (ε : ℝ)
    (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    counterexampleDefm ε p = centralGerm (forwardTriv ε p).1 := by
  simp only [counterexampleDefm_apply, forwardTriv_apply, mkVec2_zero_coord, mkVec2_one_coord,
    centralGerm_apply]

/-- Proposition 2.2 (`arXiv:2609.17034`): for `0 < ε < 1`, the one-parameter deformation
`F_ε(x, y, t) = ρ(κ_ε(x, t)) + y^2` of `f_0(x, y) = ρ(x) + y^2` is bi-Lipschitz trivial. -/
theorem counterexampleDefm_isBiLipschitzTrivial {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    IsBiLipschitzTrivial centralGerm (counterexampleDefm ε) := by
  have hε : |ε| < 1 := abs_lt.mpr ⟨by linarith, hε1⟩
  obtain ⟨K₁, K₂, hbi⟩ := inverseTriv_biLipschitzWith hε
  refine ⟨Set.univ, Set.univ, K₁, K₂,
    fun t x ↦ mkVec2 (psi hε (x 0, t)) (x 1),
    Filter.univ_mem, Filter.univ_mem, ?_, ?_, ?_, ?_, ?_⟩
  · exact Set.bijOn_univ.mpr (trivEquiv hε).symm.bijective
  · exact hbi.biLipschitzOnWith
  · simp only [PiLp.zero_apply, psi_zero_left, mkVec2_zero_zero]
  · exact Filter.Eventually.of_forall fun x ↦ by
      simp only [psi_zero_right, mkVec2_coords]
  · exact Filter.Eventually.of_forall fun p ↦ counterexampleDefm_comp_inverseTriv hε p

end Papers.arxiv_2609_17034
