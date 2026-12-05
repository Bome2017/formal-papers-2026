module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin You, Juntian Zheng, Minchen Li,
   "Energy-Controllable Time Integration for Elastodynamic Contact", arXiv:2602.08094 (v1),
   https://arxiv.org/abs/2602.08094v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_08094.Definitions
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# 1D Quadratic Barrier Collision Analysis for Implicit, Symplectic, and Trapezoidal Integrators

Formalization of Section 4.3 (`main.tex:762–777`) and Appendix E (`main.tex:1747–1788`) of
*Energy-Controllable Time Integration for Elastodynamic Contact* (`arXiv:2602.08094v1`) for
classical time-integration methods on the one-sided quadratic contact barrier:

1. One-sided quadratic barrier $P(x) = \frac{1}{2} k x^2 \mathbf{1}_{x < 0}$, potential indicator
   erratum witness (`1_{x > 0}`), and closed-form implicit-solve characterization
   `quadBarrier_lin_solve`.
2. Implicit Euler 1D bounce dissipation ($v_1, v_2 \to 0$ as $\hbar = h^2 \omega^2 \to \infty$)
   and symplectic Euler large-$\hbar$ instability ($v_2 > 1$ for $\hbar > 2 / (1 - \beta)$).
3. Trapezoidal 1D bounce exact rational formulas for $\beta < 2/3$ ($v_2 \to 3 - 4\beta$) and
   $2/3 < \beta < 1$ ($v_3 \to 8\beta - 5$), and exact Lebesgue measure $3/4$ for the
   energy-gaining phase set $(0, 1/2) \cup (3/4, 1)$.
4. Core 1D A-1 predicate `IsA1Step1D` and agreement with `a1VelStep` from `Definitions.lean`.

## Source correspondence

- `main.tex` (`arXiv:2602.08094v1`):
  - Section 4.3 & Appendix E (L765, L1756–1766): `quadBarrier`, `quadBarrierGrad`,
    `quadBarrier_nonneg`, `hasDerivAt_quadBarrier`, `not_paperPositiveIndicatorBarrier_bounces`,
    `IsImplicitEuler1DStep`, `implicitEuler1DQuadStep`, `implicitEuler1DQuadStep_iff`,
    `implicitEuler1D_zero_vel_tendsto`, `implicitEuler1D_two_step_dissipation`,
    `symplecticEuler1DStep`, `symplecticEuler1DQuad_unstable`.
  - Appendix E (L1768–1788): `IsTrapezoidal1DStep`, `trapezoidal1DQuadStep`,
    `trapezoidal1DQuadStep_iff`, `trapezoidal1D_step1_exact`, `trapezoidal1D_bounce_lt_two_thirds`,
    `trapezoidal1D_bounce_gt_two_thirds`, `trapezoidal1D_energyGainPhase_volume`.
  - Appendix E (L1789–1790): `IsA1Step1D`, `a1Step1D_eq_a1VelStep`.

## Formalization Notes

- `main.tex:765, 1757` writes $P(x) = \frac{1}{2} k x^2 1_{x > 0}$ with initial state
  $(x_0, v_0) = (\beta h, -1)$ for $\beta \in (0, 1)$, under which the particle immediately exits
  $(0, \infty)$ in one step (`x₁ = (β - 1) h < 0`) with zero restoring force thereafter; the
  intended wall region is $\{x < 0\}$ (`not_paperPositiveIndicatorBarrier_bounces`).
-/

public section

noncomputable section

namespace Papers.arxiv_2602_08094

open Filter
open scoped Topology

/-! ### Shared Asymptotic Helpers -/

private lemma tendsto_one_div_add (c : ℝ) {f : ℝ → ℝ} (hf : Tendsto f atTop atTop) :
    Tendsto (fun x : ℝ ↦ (1 : ℝ) / (c + f x)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (by simpa [add_comm c] using hf.atTop_add tendsto_const_nhds)

private lemma tendsto_one_div_add_pow (c : ℝ) {f : ℝ → ℝ} (hf : Tendsto f atTop atTop)
    {k : ℕ} (hk : k ≠ 0) : Tendsto (fun x : ℝ ↦ (1 : ℝ) / (c + f x) ^ k) atTop (𝓝 0) := by
  simpa [one_div, inv_pow, zero_pow hk] using (tendsto_one_div_add c hf).pow k

private lemma tendsto_hbar {h : ℝ} (hh : 0 < h) : Tendsto (fun ω : ℝ ↦ h ^ 2 * ω ^ 2) atTop atTop :=
  Tendsto.const_mul_atTop (sq_pos_of_pos hh) (tendsto_pow_atTop (by decide))

private lemma tendsto_lin_div_lin {c a b : ℝ} {f : ℝ → ℝ} (hf : Tendsto f atTop atTop) :
    Tendsto (fun x : ℝ ↦ (a * f x + b) / (c + f x)) atTop (𝓝 a) := by
  have ht : Tendsto (fun x : ℝ ↦ a + (b - a * c) * (1 / (c + f x))) atTop
      (𝓝 (a + (b - a * c) * 0)) :=
    (tendsto_const_nhds (x := a)).add ((tendsto_one_div_add c hf).const_mul (b - a * c))
  rw [mul_zero, add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [hf.eventually_gt_atTop (-c)] with x hx
  have hne : c + f x ≠ 0 := by linarith
  field_simp [hne]; ring

private lemma tendsto_quad_div_quad {c a b d : ℝ} {f : ℝ → ℝ} (hf : Tendsto f atTop atTop) :
    Tendsto (fun x : ℝ ↦ (a * f x ^ 2 + b * f x + d) / (c + f x) ^ 2) atTop (𝓝 a) := by
  have h1 := tendsto_one_div_add c hf
  have h2 := tendsto_one_div_add_pow c hf (by decide : (2 : ℕ) ≠ 0)
  have ht : Tendsto (fun x : ℝ ↦ a + (b - 2 * a * c) * (1 / (c + f x)) +
      (d - b * c + a * c ^ 2) * (1 / (c + f x) ^ 2)) atTop
      (𝓝 (a + (b - 2 * a * c) * 0 + (d - b * c + a * c ^ 2) * 0)) :=
    ((tendsto_const_nhds (x := a)).add (h1.const_mul (b - 2 * a * c))).add
      (h2.const_mul (d - b * c + a * c ^ 2))
  rw [mul_zero, mul_zero, add_zero, add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [hf.eventually_gt_atTop (-c)] with x hx
  have hne : c + f x ≠ 0 := by linarith
  field_simp [hne]; ring

/-! ### 1. One-Sided Quadratic Barrier, Indicator Erratum, and 1D Step Rules -/

/-- One-sided quadratic barrier potential $P(x) = \frac{1}{2} k x^2 \mathbf{1}_{x < 0}$. -/
def quadBarrier (k x : ℝ) : ℝ := if x < 0 then (1 / 2 : ℝ) * k * x ^ 2 else 0

lemma quadBarrier_def (k x : ℝ) :
    quadBarrier k x = if x < 0 then (1 / 2 : ℝ) * k * x ^ 2 else 0 := by rw [quadBarrier]

@[simp, grind =] lemma quadBarrier_of_lt {k x : ℝ} (hx : x < 0) :
    quadBarrier k x = (1 / 2 : ℝ) * k * x ^ 2 := by
  rw [quadBarrier_def]; exact ite_eq_left_iff.mpr fun h ↦ (h hx).elim

@[simp, grind =] lemma quadBarrier_of_ge {k x : ℝ} (hx : 0 ≤ x) : quadBarrier k x = 0 := by
  rw [quadBarrier_def]; exact ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hx h).elim

/-- Derivative $P'(x) = k x \mathbf{1}_{x < 0}$ of the one-sided quadratic barrier. -/
def quadBarrierGrad (k x : ℝ) : ℝ := if x < 0 then k * x else 0

lemma quadBarrierGrad_def (k x : ℝ) :
    quadBarrierGrad k x = if x < 0 then k * x else 0 := by rw [quadBarrierGrad]

@[simp, grind =] lemma quadBarrierGrad_of_lt {k x : ℝ} (hx : x < 0) :
    quadBarrierGrad k x = k * x := by
  rw [quadBarrierGrad_def]; exact ite_eq_left_iff.mpr fun h ↦ (h hx).elim

@[simp, grind =] lemma quadBarrierGrad_of_ge {k x : ℝ} (hx : 0 ≤ x) :
    quadBarrierGrad k x = 0 := by
  rw [quadBarrierGrad_def]; exact ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hx h).elim

/-- Nonnegativity of `quadBarrier k x` for `0 ≤ k`. -/
lemma quadBarrier_nonneg {k : ℝ} (hk : 0 ≤ k) (x : ℝ) : 0 ≤ quadBarrier k x := by
  rw [quadBarrier_def]; split_ifs
  · positivity
  · exact le_rfl

/-- `quadBarrier k` is differentiable everywhere on `ℝ` with derivative `quadBarrierGrad k`. -/
theorem hasDerivAt_quadBarrier (k x : ℝ) : HasDerivAt (quadBarrier k) (quadBarrierGrad k x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hq : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * k * y ^ 2) (k * x) x := by
      convert (hasDerivAt_pow 2 x).const_mul ((1 / 2 : ℝ) * k) using 1; ring
    rw [quadBarrierGrad_of_lt hx]
    exact hq.congr_of_eventuallyEq (by filter_upwards [eventually_lt_nhds hx] with y hy; simp [hy])
  · rw [quadBarrierGrad_of_ge le_rfl]
    have hleft : HasDerivWithinAt (quadBarrier k) 0 (Set.Iic 0) 0 := by
      have hq : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * k * y ^ 2) 0 0 := by
        simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_mul ((1 / 2 : ℝ) * k))
      refine hq.hasDerivWithinAt.congr (fun y (hy : y ≤ 0) ↦ ?_) (by simp)
      rcases lt_or_eq_of_le hy with hlt | rfl
      · exact quadBarrier_of_lt hlt
      · simp
    have hright : HasDerivWithinAt (quadBarrier k) 0 (Set.Ici 0) 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr
        (fun y (hy : 0 ≤ y) ↦ quadBarrier_of_ge hy) (quadBarrier_of_ge le_rfl)
    exact (hleft.union hright).hasDerivAt (by simp [Set.Iic_union_Ici])
  · rw [quadBarrierGrad_of_ge hx.le]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      (by filter_upwards [eventually_gt_nhds hx] with y hy; exact quadBarrier_of_ge hy.le)

/-- Erratum witness (`main.tex:765, 1757`): for the paper's `1_{x > 0}` potential
`P_paper(x) = (1/2) k x^2 1_{x > 0}` starting at `(β * h, -1)` with `β < 1`, the particle
leaves `(0, ∞)` on step 1 (`x₁ = (β - 1) h < 0`) and experiences zero wall force thereafter. -/
theorem not_paperPositiveIndicatorBarrier_bounces {h ω β : ℝ} (hh : 0 < h) (hβ1 : β < 1) :
    let gradPaper : ℝ → ℝ := fun x ↦ if 0 < x then ω ^ 2 * x else 0
    let x₁ := (β * h) + h * (-1 : ℝ); let v₁ := (-1 : ℝ) - h * gradPaper x₁
    x₁ < 0 ∧ v₁ = -1 ∧ gradPaper x₁ = 0 ∧
      ∀ n : ℕ, x₁ + (n : ℝ) * h * v₁ < 0 ∧ gradPaper (x₁ + (n : ℝ) * h * v₁) = 0 := by
  intro gradPaper x₁ v₁
  have hx₁ : x₁ < 0 := by
    rw [show x₁ = (β - 1) * h by dsimp [x₁]; ring]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hβ1) hh
  have hg₁ : gradPaper x₁ = 0 := ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hx₁.le h).elim
  have hv₁ : v₁ = -1 := by simp [v₁, hg₁]
  refine ⟨hx₁, hv₁, hg₁, fun n ↦ ?_⟩
  have hxn : x₁ + (n : ℝ) * h * v₁ < 0 := by
    have : 0 ≤ (n : ℝ) * h := mul_nonneg (Nat.cast_nonneg n) hh.le; rw [hv₁]; linarith
  exact ⟨hxn, ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hxn.le h).elim⟩

/-- Closed-form solution of `x₁ + c * quadBarrierGrad ωsq x₁ = rhs` for `0 ≤ c` and `0 ≤ ωsq`. -/
lemma quadBarrier_lin_solve {c ωsq rhs x₁ : ℝ} (hc : 0 ≤ c) (hω : 0 ≤ ωsq) :
    x₁ + c * quadBarrierGrad ωsq x₁ = rhs ↔
      x₁ = if rhs < 0 then rhs / (1 + c * ωsq) else rhs := by
  have h1pos : 0 < 1 + c * ωsq := by positivity
  constructor
  · intro hlin; by_cases hxneg : x₁ < 0
    · rw [quadBarrierGrad_of_lt hxneg] at hlin
      have hrhs : rhs < 0 := by nlinarith
      rw [ite_eq_left_iff.mpr fun h ↦ (h hrhs).elim, eq_div_iff h1pos.ne']; linarith
    · rw [quadBarrierGrad_of_ge (not_lt.mp hxneg)] at hlin
      rw [ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr (by linarith) h).elim]; linarith
  · intro hx₁_eq; split_ifs at hx₁_eq with hrhs
    · have hxneg : x₁ < 0 := by rw [hx₁_eq]; exact div_neg_of_neg_of_pos hrhs h1pos
      rw [quadBarrierGrad_of_lt hxneg, hx₁_eq]; field_simp [h1pos.ne']
    · rw [quadBarrierGrad_of_ge (by rw [hx₁_eq]; exact not_lt.mp hrhs), hx₁_eq]; ring

/-- Implicit Euler 1D step predicate `x₁ = x₀ + h v₁`, `v₁ = v₀ - h acc(x₁)`. -/
def IsImplicitEuler1DStep (acc : ℝ → ℝ) (h x₀ v₀ x₁ v₁ : ℝ) : Prop :=
  x₁ = x₀ + h * v₁ ∧ v₁ = v₀ - h * acc x₁

lemma isImplicitEuler1DStep_def (acc : ℝ → ℝ) (h x₀ v₀ x₁ v₁ : ℝ) :
    IsImplicitEuler1DStep acc h x₀ v₀ x₁ v₁ ↔
      x₁ = x₀ + h * v₁ ∧ v₁ = v₀ - h * acc x₁ := by rw [IsImplicitEuler1DStep]

/-- Closed-form 1D implicit Euler update on `quadBarrierGrad` parameterized by `ħ = h^2 ω^2`. -/
def implicitEuler1DQuadStep (ħ h x₀ v₀ : ℝ) : ℝ × ℝ :=
  let x₁ := if x₀ + h * v₀ < 0 then (x₀ + h * v₀) / (1 + ħ) else x₀ + h * v₀
  (x₁, (x₁ - x₀) / h)

lemma implicitEuler1DQuadStep_def (ħ h x₀ v₀ : ℝ) : implicitEuler1DQuadStep ħ h x₀ v₀ =
    let x₁ := if x₀ + h * v₀ < 0 then (x₀ + h * v₀) / (1 + ħ) else x₀ + h * v₀
    (x₁, (x₁ - x₀) / h) := by rw [implicitEuler1DQuadStep]

@[simp, grind =] lemma implicitEuler1DQuadStep_fst (ħ h x₀ v₀ : ℝ) :
    (implicitEuler1DQuadStep ħ h x₀ v₀).1 =
      if x₀ + h * v₀ < 0 then (x₀ + h * v₀) / (1 + ħ) else x₀ + h * v₀ := by
  rw [implicitEuler1DQuadStep_def]

@[simp, grind =] lemma implicitEuler1DQuadStep_snd (ħ h x₀ v₀ : ℝ) :
    (implicitEuler1DQuadStep ħ h x₀ v₀).2 = ((implicitEuler1DQuadStep ħ h x₀ v₀).1 - x₀) / h := by
  rw [implicitEuler1DQuadStep_def]

/-- Exact equivalence between `IsImplicitEuler1DStep (quadBarrierGrad ωsq)` and
`implicitEuler1DQuadStep (h^2 * ωsq)` when `0 < h` and `0 ≤ ωsq`. -/
theorem implicitEuler1DQuadStep_iff {ωsq h x₀ v₀ x₁ v₁ : ℝ} (hh : 0 < h) (hω : 0 ≤ ωsq) :
    IsImplicitEuler1DStep (quadBarrierGrad ωsq) h x₀ v₀ x₁ v₁ ↔
      (x₁, v₁) = implicitEuler1DQuadStep (h ^ 2 * ωsq) h x₀ v₀ := by
  have hhne : h ≠ 0 := hh.ne'
  rw [isImplicitEuler1DStep_def, implicitEuler1DQuadStep_def, Prod.mk.injEq]
  constructor
  · rintro ⟨hx₁, hv₁⟩
    have hx₁_eq : x₁ =
        if x₀ + h * v₀ < 0 then (x₀ + h * v₀) / (1 + h ^ 2 * ωsq) else x₀ + h * v₀ :=
      (quadBarrier_lin_solve (sq_nonneg h) hω).mp
        (by have : x₁ = x₀ + h * (v₀ - h * quadBarrierGrad ωsq x₁) := by rw [← hv₁]; exact hx₁
            linarith)
    exact ⟨hx₁_eq, by rw [← hx₁_eq, hx₁]; field_simp [hhne]; ring⟩
  · rintro ⟨hx₁_eq, hv₁_eq⟩; rw [← hx₁_eq] at hv₁_eq
    have hx₁ : x₁ = x₀ + h * v₁ := by rw [hv₁_eq]; field_simp [hhne]; ring
    have hlin := (quadBarrier_lin_solve (sq_nonneg h) hω).mpr hx₁_eq
    exact ⟨hx₁, by rw [hv₁_eq]; field_simp [hhne]; linarith⟩

/-- Implicit Euler energy dissipation from `(0, -1)`: `v₁ = -1 / (1 + ħ) → 0` as `ħ → ∞`. -/
theorem implicitEuler1D_zero_vel_tendsto {h : ℝ} (hh : 0 < h) :
    (∀ ħ : ℝ, 0 < ħ → (implicitEuler1DQuadStep ħ h 0 (-1)).2 = -1 / (1 + ħ) ∧
        (1 / 2 : ℝ) * (implicitEuler1DQuadStep ħ h 0 (-1)).2 ^ 2 < 1 / 2) ∧
    Tendsto (fun ħ : ℝ ↦ (implicitEuler1DQuadStep ħ h 0 (-1)).2) atTop (𝓝 0) := by
  have hhne : h ≠ 0 := hh.ne'
  have hformula : ∀ ħ : ℝ, 0 < ħ → (implicitEuler1DQuadStep ħ h 0 (-1)).2 = -1 / (1 + ħ) := by
    intro ħ hħ; have hneg : (0 : ℝ) + h * (-1) < 0 := by linarith
    simp only [implicitEuler1DQuadStep_snd, implicitEuler1DQuadStep_fst,
      ite_eq_left_iff.mpr fun h ↦ (h hneg).elim]
    field_simp [hhne, (by linarith : 1 + ħ ≠ 0)]; ring
  refine ⟨fun ħ hħ ↦ ⟨hformula ħ hħ, ?_⟩, ?_⟩
  · rw [hformula ħ hħ]
    have : (-1 / (1 + ħ)) ^ 2 < 1 := by
      rw [div_pow, neg_one_sq, div_lt_one (by positivity)]; nlinarith
    linarith
  · refine (tendsto_lin_div_lin (c := 1) (a := 0) (b := -1) tendsto_id).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ħ hħ
    dsimp only [id_eq]; rw [hformula ħ hħ]; ring

/-- Implicit Euler two-step dissipation across phases `β ∈ [0, 1)`: starting at `(β * h, -1)`,
`v₁ = -(1 + β * ħ) / (1 + ħ)` and `v₂ = -(1 + (2 * β - 1) * ħ) / (1 + ħ) ^ 2 → 0` as `ħ → ∞`
(with `(1/2) v₂^2 < 1/2` for `ħ > 0`). -/
theorem implicitEuler1D_two_step_dissipation {h β : ℝ} (hh : 0 < h) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    (∀ ħ : ℝ, 0 < ħ →
      let s₁ := implicitEuler1DQuadStep ħ h (β * h) (-1)
      let s₂ := implicitEuler1DQuadStep ħ h s₁.1 s₁.2
      s₁.2 = -(1 + β * ħ) / (1 + ħ) ∧ s₂.2 = -(1 + (2 * β - 1) * ħ) / (1 + ħ) ^ 2 ∧
        (1 / 2 : ℝ) * s₂.2 ^ 2 < 1 / 2) ∧
    Tendsto (fun ħ : ℝ ↦
      let s₁ := implicitEuler1DQuadStep ħ h (β * h) (-1)
      (implicitEuler1DQuadStep ħ h s₁.1 s₁.2).2) atTop (𝓝 0) := by
  have hhne : h ≠ 0 := hh.ne'
  have hsteps : ∀ ħ : ℝ, 0 < ħ →
      let s₁ := implicitEuler1DQuadStep ħ h (β * h) (-1)
      let s₂ := implicitEuler1DQuadStep ħ h s₁.1 s₁.2
      s₁.2 = -(1 + β * ħ) / (1 + ħ) ∧ s₂.2 = -(1 + (2 * β - 1) * ħ) / (1 + ħ) ^ 2 := by
    intro ħ hħ; have h1pos : 0 < 1 + ħ := by linarith
    have hneg1 : β * h + h * (-1) < 0 := by nlinarith
    set s₁ := implicitEuler1DQuadStep ħ h (β * h) (-1)
    have hx₁ : s₁.1 = (β - 1) * h / (1 + ħ) := by
      dsimp only [s₁]; rw [implicitEuler1DQuadStep_fst, ite_eq_left_iff.mpr fun h ↦ (h hneg1).elim]
      ring
    have hv₁ : s₁.2 = -(1 + β * ħ) / (1 + ħ) := by
      dsimp only [s₁]; rw [implicitEuler1DQuadStep_snd, hx₁]; field_simp [hhne, h1pos.ne']; ring
    have hrhs2 : s₁.1 + h * s₁.2 = ((β - 2) - β * ħ) * h / (1 + ħ) := by rw [hx₁, hv₁]; ring
    have hneg2 : s₁.1 + h * s₁.2 < 0 := by
      rw [hrhs2]; refine div_neg_of_neg_of_pos ?_ h1pos
      nlinarith [mul_neg_of_neg_of_pos (by linarith : β - 2 < 0) hh,
        mul_nonneg (mul_nonneg hβ0 hħ.le) hh.le]
    refine ⟨hv₁, ?_⟩
    rw [implicitEuler1DQuadStep_snd, implicitEuler1DQuadStep_fst,
      ite_eq_left_iff.mpr fun h ↦ (h hneg2).elim, hrhs2, hx₁]
    field_simp [hhne, h1pos.ne']; ring
  refine ⟨fun ħ hħ ↦ ?_, ?_⟩
  · obtain ⟨hv₁, hv₂⟩ := hsteps ħ hħ; refine ⟨hv₁, hv₂, ?_⟩; rw [hv₂]
    have hsq : (-(1 + (2 * β - 1) * ħ) / (1 + ħ) ^ 2) ^ 2 < 1 := by
      rw [div_pow, neg_sq, div_lt_one (by positivity)]
      set u := 1 + (2 * β - 1) * ħ; set d := (1 + ħ) ^ 2
      have hlt : u < d := by dsimp [u, d]; nlinarith
      have hgt : -d < u := by dsimp [u, d]; nlinarith
      nlinarith [mul_pos (sub_pos.mpr hlt) (by linarith : 0 < d + u),
        show d ^ 2 - u ^ 2 = (d - u) * (d + u) by ring]
    linarith
  · refine (tendsto_quad_div_quad (c := 1) (a := 0) (b := -(2 * β - 1)) (d := -1)
      tendsto_id).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ħ hħ
    dsimp only [id_eq]; rw [(hsteps ħ hħ).2]; ring

/-- Symplectic Euler 1D step `(v₁ = v₀ - h acc(x₀), x₁ = x₀ + h v₁)`. -/
def symplecticEuler1DStep (acc : ℝ → ℝ) (h x₀ v₀ : ℝ) : ℝ × ℝ :=
  let v₁ := v₀ - h * acc x₀; (x₀ + h * v₁, v₁)

lemma symplecticEuler1DStep_def (acc : ℝ → ℝ) (h x₀ v₀ : ℝ) : symplecticEuler1DStep acc h x₀ v₀ =
    let v₁ := v₀ - h * acc x₀; (x₀ + h * v₁, v₁) := by rw [symplecticEuler1DStep]

/-- Symplectic Euler fails to conserve energy for large `ħ = h^2 ω^2` (`main.tex:1765–1766`):
starting at `(β * h, -1)` with `β ∈ (0, 1)`, step 1 enters `(x₁ = (β - 1) h < 0, v₁ = -1)` and
step 2 exits with `v₂ = (1 - β) ħ - 1 > 1` whenever `2 / (1 - β) < ħ`. -/
theorem symplecticEuler1DQuad_unstable {h ω β : ℝ}
    (hh : 0 < h) (hβ0 : 0 < β) (hβ1 : β < 1) (hħ : 2 / (1 - β) < h ^ 2 * ω ^ 2) :
    let s₁ := symplecticEuler1DStep (quadBarrierGrad (ω ^ 2)) h (β * h) (-1)
    let s₂ := symplecticEuler1DStep (quadBarrierGrad (ω ^ 2)) h s₁.1 s₁.2
    s₁.1 < 0 ∧ s₂.2 = (1 - β) * (h ^ 2 * ω ^ 2) - 1 ∧ 1 < s₂.2 := by
  intro s₁ s₂; have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hs₁_eq : s₁ = ((β - 1) * h, -1) := by
    simp only [s₁, symplecticEuler1DStep_def, quadBarrierGrad_of_ge (mul_nonneg hβ0.le hh.le)]
    ext <;> ring
  have hx₁ : s₁.1 < 0 := by rw [hs₁_eq]; exact mul_neg_of_neg_of_pos (sub_neg.mpr hβ1) hh
  have hv₂ : s₂.2 = (1 - β) * (h ^ 2 * ω ^ 2) - 1 := by
    simp only [s₂, symplecticEuler1DStep_def, quadBarrierGrad_of_lt hx₁]; rw [hs₁_eq]; ring
  have hgt : 2 < (1 - β) * (h ^ 2 * ω ^ 2) := by
    have hmul := mul_lt_mul_of_pos_left hħ h1β; rwa [mul_div_cancel₀ _ h1β.ne'] at hmul
  exact ⟨hx₁, hv₂, by linarith⟩

/-! ### 2. Trapezoidal 1D Bounce and `3 / 4` Energy-Gain Phase Measure -/

/-- Trapezoidal 1D step predicate `x₁ = x₀ + (h/2)(v₀ + v₁)`, `v₁ = v₀ - (h/2)(acc x₀ + acc x₁)`. -/
def IsTrapezoidal1DStep (acc : ℝ → ℝ) (h x₀ v₀ x₁ v₁ : ℝ) : Prop :=
  x₁ = x₀ + (h / 2) * (v₀ + v₁) ∧ v₁ = v₀ - (h / 2) * (acc x₀ + acc x₁)

lemma isTrapezoidal1DStep_def (acc : ℝ → ℝ) (h x₀ v₀ x₁ v₁ : ℝ) :
    IsTrapezoidal1DStep acc h x₀ v₀ x₁ v₁ ↔
      x₁ = x₀ + (h / 2) * (v₀ + v₁) ∧ v₁ = v₀ - (h / 2) * (acc x₀ + acc x₁) := by
  rw [IsTrapezoidal1DStep]

/-- Closed-form 1D trapezoidal step on `quadBarrierGrad` for `ωsq` and `ħ = h^2 ωsq`. -/
def trapezoidal1DQuadStep (ωsq ħ h x₀ v₀ : ℝ) : ℝ × ℝ :=
  let rhs := x₀ + h * v₀ - (h ^ 2 / 4) * quadBarrierGrad ωsq x₀
  let x₁ := if rhs < 0 then rhs / (1 + ħ / 4) else rhs
  (x₁, v₀ - (h / 2) * (quadBarrierGrad ωsq x₀ + quadBarrierGrad ωsq x₁))

lemma trapezoidal1DQuadStep_def (ωsq ħ h x₀ v₀ : ℝ) : trapezoidal1DQuadStep ωsq ħ h x₀ v₀ =
    let rhs := x₀ + h * v₀ - (h ^ 2 / 4) * quadBarrierGrad ωsq x₀
    let x₁ := if rhs < 0 then rhs / (1 + ħ / 4) else rhs
    (x₁, v₀ - (h / 2) * (quadBarrierGrad ωsq x₀ + quadBarrierGrad ωsq x₁)) := by
  rw [trapezoidal1DQuadStep]

@[simp, grind =] lemma trapezoidal1DQuadStep_fst (ωsq ħ h x₀ v₀ : ℝ) :
    (trapezoidal1DQuadStep ωsq ħ h x₀ v₀).1 =
      let rhs := x₀ + h * v₀ - (h ^ 2 / 4) * quadBarrierGrad ωsq x₀
      if rhs < 0 then rhs / (1 + ħ / 4) else rhs := by rw [trapezoidal1DQuadStep_def]

@[simp, grind =] lemma trapezoidal1DQuadStep_snd (ωsq ħ h x₀ v₀ : ℝ) :
    (trapezoidal1DQuadStep ωsq ħ h x₀ v₀).2 = v₀ - (h / 2) *
      (quadBarrierGrad ωsq x₀ + quadBarrierGrad ωsq (trapezoidal1DQuadStep ωsq ħ h x₀ v₀).1) := by
  rw [trapezoidal1DQuadStep_def]

/-- Exact equivalence between `IsTrapezoidal1DStep (quadBarrierGrad ωsq)` and
`trapezoidal1DQuadStep ωsq (h^2 * ωsq)` when `0 ≤ ωsq`. -/
theorem trapezoidal1DQuadStep_iff {ωsq h x₀ v₀ x₁ v₁ : ℝ} (hω : 0 ≤ ωsq) :
    IsTrapezoidal1DStep (quadBarrierGrad ωsq) h x₀ v₀ x₁ v₁ ↔
      (x₁, v₁) = trapezoidal1DQuadStep ωsq (h ^ 2 * ωsq) h x₀ v₀ := by
  rw [isTrapezoidal1DStep_def, trapezoidal1DQuadStep_def, Prod.mk.injEq]
  set rhs := x₀ + h * v₀ - (h ^ 2 / 4) * quadBarrierGrad ωsq x₀
  have hmul_eq : h ^ 2 / 4 * ωsq = h ^ 2 * ωsq / 4 := by ring
  constructor
  · rintro ⟨hx₁, hv₁⟩
    have hx₁_eq : x₁ = if rhs < 0 then rhs / (1 + h ^ 2 * ωsq / 4) else rhs := by
      rw [← hmul_eq]; exact (quadBarrier_lin_solve (by positivity) hω).mp (by
        have : x₁ = x₀ + (h / 2) * (v₀ + (v₀ - (h / 2) *
            (quadBarrierGrad ωsq x₀ + quadBarrierGrad ωsq x₁))) := by rw [← hv₁]; exact hx₁
        dsimp [rhs]; linarith)
    exact ⟨hx₁_eq, by rw [← hx₁_eq]; exact hv₁⟩
  · rintro ⟨hx₁_eq, hv₁_eq⟩; rw [← hx₁_eq] at hv₁_eq
    have hx₁_eq' : x₁ = if rhs < 0 then rhs / (1 + h ^ 2 / 4 * ωsq) else rhs := by rwa [hmul_eq]
    have hlin := (quadBarrier_lin_solve (by positivity) hω).mpr hx₁_eq'
    exact ⟨by dsimp [rhs] at hlin; rw [hv₁_eq]; linarith, hv₁_eq⟩

/-- Step 1 of the trapezoidal 1D bounce (`main.tex:1778`): starting at `(β * h, -1)` with
`β ∈ (0, 1)`, `x₁ = (4 β - 4) h / (4 + ħ) < 0` and `v₁ = (-4 - (2 β - 1) ħ) / (4 + ħ)`,
with `(x₁ * (h * ω^2), v₁) → (4 β - 4, 1 - 2 β)` as `ω → ∞`. -/
theorem trapezoidal1D_step1_exact {h β : ℝ} (hh : 0 < h) (hβ0 : 0 < β) (hβ1 : β < 1) :
    (∀ ω : ℝ, 0 < ω →
      let s₁ := trapezoidal1DQuadStep (ω ^ 2) (h ^ 2 * ω ^ 2) h (β * h) (-1)
      s₁.1 = (4 * β - 4) * h / (4 + h ^ 2 * ω ^ 2) ∧ s₁.1 < 0 ∧
        s₁.2 = (-4 - (2 * β - 1) * (h ^ 2 * ω ^ 2)) / (4 + h ^ 2 * ω ^ 2)) ∧
    Tendsto (fun ω : ℝ ↦ (trapezoidal1DQuadStep (ω ^ 2) (h ^ 2 * ω ^ 2) h (β * h) (-1)).1 *
      (h * ω ^ 2)) atTop (𝓝 (4 * β - 4)) ∧
    Tendsto (fun ω : ℝ ↦ (trapezoidal1DQuadStep (ω ^ 2) (h ^ 2 * ω ^ 2) h (β * h) (-1)).2)
      atTop (𝓝 (1 - 2 * β)) := by
  have hx₀ : 0 ≤ β * h := mul_nonneg hβ0.le hh.le
  have hstep : ∀ ω : ℝ, 0 < ω →
      let s₁ := trapezoidal1DQuadStep (ω ^ 2) (h ^ 2 * ω ^ 2) h (β * h) (-1)
      s₁.1 = (4 * β - 4) * h / (4 + h ^ 2 * ω ^ 2) ∧ s₁.1 < 0 ∧
        s₁.2 = (-4 - (2 * β - 1) * (h ^ 2 * ω ^ 2)) / (4 + h ^ 2 * ω ^ 2) := by
    intro ω hω; have h4 : 0 < 4 + h ^ 2 * ω ^ 2 := by positivity
    have hrhs : β * h + h * (-1 : ℝ) - (h ^ 2 / 4) * quadBarrierGrad (ω ^ 2) (β * h) < 0 := by
      rw [quadBarrierGrad_of_ge hx₀]; nlinarith
    have hx₁ : (trapezoidal1DQuadStep (ω ^ 2) (h ^ 2 * ω ^ 2) h (β * h) (-1)).1 =
        (4 * β - 4) * h / (4 + h ^ 2 * ω ^ 2) := by
      rw [trapezoidal1DQuadStep_fst]; dsimp only
      rw [ite_eq_left_iff.mpr fun h ↦ (h hrhs).elim, quadBarrierGrad_of_ge hx₀]
      field_simp [h4.ne']; ring
    have hx₁_neg : (trapezoidal1DQuadStep (ω ^ 2) (h ^ 2 * ω ^ 2) h (β * h) (-1)).1 < 0 := by
      rw [hx₁]; exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hh) h4
    have hv₁ : (trapezoidal1DQuadStep (ω ^ 2) (h ^ 2 * ω ^ 2) h (β * h) (-1)).2 =
        (-4 - (2 * β - 1) * (h ^ 2 * ω ^ 2)) / (4 + h ^ 2 * ω ^ 2) := by
      rw [trapezoidal1DQuadStep_snd, quadBarrierGrad_of_ge hx₀, quadBarrierGrad_of_lt hx₁_neg, hx₁]
      field_simp [h4.ne']; ring
    exact ⟨hx₁, hx₁_neg, hv₁⟩
  refine ⟨hstep, ?_, ?_⟩
  · refine (tendsto_lin_div_lin (c := 4) (a := 4 * β - 4) (b := 0) (tendsto_hbar hh)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ω hω; rw [(hstep ω hω).1]; ring
  · refine (tendsto_lin_div_lin (c := 4) (a := 1 - 2 * β) (b := -4) (tendsto_hbar hh)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ω hω; rw [(hstep ω hω).2.2]; ring

/-- Case `β < 2 / 3` of the trapezoidal 1D bounce (`main.tex:1779–1780`): for large `ħ`, the
particle leaves the barrier at step 2 with `x₂ / h → 2 - 3 β` and `v₂ → 3 - 4 β`. -/
theorem trapezoidal1D_bounce_lt_two_thirds {h β : ℝ} (hh : 0 < h) (hβ0 : 0 < β) (hβ : β < 2 / 3) :
    (∀ ω : ℝ, 0 < ω → 4 * (2 - β) / (2 - 3 * β) < h ^ 2 * ω ^ 2 →
      let s₁ := trapezoidal1DQuadStep (ω ^ 2) (h ^ 2 * ω ^ 2) h (β * h) (-1)
      let s₂ := trapezoidal1DQuadStep (ω ^ 2) (h ^ 2 * ω ^ 2) h s₁.1 s₁.2
      0 < s₂.1 ∧ s₂.1 = ((2 - 3 * β) * (h ^ 2 * ω ^ 2) - 4 * (2 - β)) * h /
          (4 + h ^ 2 * ω ^ 2) ∧
        s₂.2 = ((3 - 4 * β) * (h ^ 2 * ω ^ 2) - 4) / (4 + h ^ 2 * ω ^ 2)) ∧
    Tendsto (fun ω : ℝ ↦
      let s₁ := trapezoidal1DQuadStep (ω ^ 2) (h ^ 2 * ω ^ 2) h (β * h) (-1)
      (trapezoidal1DQuadStep (ω ^ 2) (h ^ 2 * ω ^ 2) h s₁.1 s₁.2).1 / h) atTop (𝓝 (2 - 3 * β)) ∧
    Tendsto (fun ω : ℝ ↦
      let s₁ := trapezoidal1DQuadStep (ω ^ 2) (h ^ 2 * ω ^ 2) h (β * h) (-1)
      (trapezoidal1DQuadStep (ω ^ 2) (h ^ 2 * ω ^ 2) h s₁.1 s₁.2).2) atTop (𝓝 (3 - 4 * β)) := by
  have hstep1 := (trapezoidal1D_step1_exact hh hβ0 (by linarith)).1
  have h23 : 0 < 2 - 3 * β := by linarith
  have hstep2 : ∀ ω : ℝ, 0 < ω → 4 * (2 - β) / (2 - 3 * β) < h ^ 2 * ω ^ 2 →
      let s₁ := trapezoidal1DQuadStep (ω ^ 2) (h ^ 2 * ω ^ 2) h (β * h) (-1)
      let s₂ := trapezoidal1DQuadStep (ω ^ 2) (h ^ 2 * ω ^ 2) h s₁.1 s₁.2
      0 < s₂.1 ∧ s₂.1 = ((2 - 3 * β) * (h ^ 2 * ω ^ 2) - 4 * (2 - β)) * h /
          (4 + h ^ 2 * ω ^ 2) ∧
        s₂.2 = ((3 - 4 * β) * (h ^ 2 * ω ^ 2) - 4) / (4 + h ^ 2 * ω ^ 2) := by
    intro ω hω hħ; obtain ⟨hx₁, hx₁_neg, hv₁⟩ := hstep1 ω hω
    have h4 : 0 < 4 + h ^ 2 * ω ^ 2 := by positivity
    set s₁ := trapezoidal1DQuadStep (ω ^ 2) (h ^ 2 * ω ^ 2) h (β * h) (-1)
    have hrhs_eq : s₁.1 + h * s₁.2 - (h ^ 2 / 4) * quadBarrierGrad (ω ^ 2) s₁.1 =
        ((2 - 3 * β) * (h ^ 2 * ω ^ 2) - 4 * (2 - β)) * h / (4 + h ^ 2 * ω ^ 2) := by
      rw [quadBarrierGrad_of_lt hx₁_neg, hx₁, hv₁]; field_simp [h4.ne']; ring
    have hnum_pos : 0 < (2 - 3 * β) * (h ^ 2 * ω ^ 2) - 4 * (2 - β) := by
      have hmul := mul_lt_mul_of_pos_left hħ h23; rw [mul_div_cancel₀ _ h23.ne'] at hmul
      exact sub_pos.mpr hmul
    have hrhs_pos : 0 < s₁.1 + h * s₁.2 - (h ^ 2 / 4) * quadBarrierGrad (ω ^ 2) s₁.1 := by
      rw [hrhs_eq]; exact div_pos (mul_pos hnum_pos hh) h4
    set s₂ := trapezoidal1DQuadStep (ω ^ 2) (h ^ 2 * ω ^ 2) h s₁.1 s₁.2
    have hx₂ : s₂.1 = ((2 - 3 * β) * (h ^ 2 * ω ^ 2) - 4 * (2 - β)) * h / (4 + h ^ 2 * ω ^ 2) := by
      dsimp only [s₂]; rw [trapezoidal1DQuadStep_fst]; dsimp only
      rw [ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hrhs_pos.le h).elim, hrhs_eq]
    have hx₂_pos : 0 < s₂.1 := by rw [hx₂]; exact div_pos (mul_pos hnum_pos hh) h4
    have hv₂ : s₂.2 = ((3 - 4 * β) * (h ^ 2 * ω ^ 2) - 4) / (4 + h ^ 2 * ω ^ 2) := by
      have hgrad2 : quadBarrierGrad (ω ^ 2) s₂.1 = 0 := quadBarrierGrad_of_ge hx₂_pos.le
      dsimp only [s₂] at hgrad2 ⊢
      rw [trapezoidal1DQuadStep_snd, hgrad2, quadBarrierGrad_of_lt hx₁_neg, hx₁, hv₁]
      field_simp [h4.ne']; ring
    exact ⟨hx₂_pos, hx₂, hv₂⟩
  have hev_ħ := (tendsto_hbar hh).eventually_gt_atTop (4 * (2 - β) / (2 - 3 * β))
  refine ⟨hstep2, ?_, ?_⟩
  · refine (tendsto_lin_div_lin (c := 4) (a := 2 - 3 * β) (b := -4 * (2 - β))
      (tendsto_hbar hh)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hev_ħ] with ω hω hħ
    dsimp only; rw [(hstep2 ω hω hħ).2.1]; field_simp [hh.ne']; ring
  · refine (tendsto_lin_div_lin (c := 4) (a := 3 - 4 * β) (b := -4) (tendsto_hbar hh)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hev_ħ] with ω hω hħ
    dsimp only; rw [(hstep2 ω hω hħ).2.2]; ring

/-- Case `2 / 3 < β < 1` of the trapezoidal 1D bounce (`main.tex:1781–1784`): step 2 stays
inside the barrier (`x₂ * (h * ω^2) → 8 - 12 β`, `v₂ → 2 β - 1`) and step 3 exits with
`x₃ / h → 5 β - 3` and `v₃ → 8 β - 5`. -/
theorem trapezoidal1D_bounce_gt_two_thirds {h β : ℝ} (hh : 0 < h) (hβ : 2 / 3 < β) (hβ1 : β < 1) :
    (∀ ω : ℝ, 0 < ω →
      let s₁ := trapezoidal1DQuadStep (ω ^ 2) (h ^ 2 * ω ^ 2) h (β * h) (-1)
      let s₂ := trapezoidal1DQuadStep (ω ^ 2) (h ^ 2 * ω ^ 2) h s₁.1 s₁.2
      s₂.1 < 0 ∧ s₂.1 = ((2 - 3 * β) * (h ^ 2 * ω ^ 2) - 4 * (2 - β)) * h /
          (4 + h ^ 2 * ω ^ 2) ^ 2 * 4 ∧
        s₂.2 = ((2 * β - 1) * (h ^ 2 * ω ^ 2) ^ 2 + (24 - 24 * β) * (h ^ 2 * ω ^ 2) - 16) /
          (4 + h ^ 2 * ω ^ 2) ^ 2) ∧
    Tendsto (fun ω : ℝ ↦
      let s₁ := trapezoidal1DQuadStep (ω ^ 2) (h ^ 2 * ω ^ 2) h (β * h) (-1)
      let s₂ := trapezoidal1DQuadStep (ω ^ 2) (h ^ 2 * ω ^ 2) h s₁.1 s₁.2
      (trapezoidal1DQuadStep (ω ^ 2) (h ^ 2 * ω ^ 2) h s₂.1 s₂.2).1 / h) atTop (𝓝 (5 * β - 3)) ∧
    Tendsto (fun ω : ℝ ↦
      let s₁ := trapezoidal1DQuadStep (ω ^ 2) (h ^ 2 * ω ^ 2) h (β * h) (-1)
      let s₂ := trapezoidal1DQuadStep (ω ^ 2) (h ^ 2 * ω ^ 2) h s₁.1 s₁.2
      (trapezoidal1DQuadStep (ω ^ 2) (h ^ 2 * ω ^ 2) h s₂.1 s₂.2).2) atTop (𝓝 (8 * β - 5)) := by
  have hstep1 := (trapezoidal1D_step1_exact hh (by linarith) hβ1).1
  have hstep2 : ∀ ω : ℝ, 0 < ω →
      let s₁ := trapezoidal1DQuadStep (ω ^ 2) (h ^ 2 * ω ^ 2) h (β * h) (-1)
      let s₂ := trapezoidal1DQuadStep (ω ^ 2) (h ^ 2 * ω ^ 2) h s₁.1 s₁.2
      s₂.1 < 0 ∧ s₂.1 = ((2 - 3 * β) * (h ^ 2 * ω ^ 2) - 4 * (2 - β)) * h /
          (4 + h ^ 2 * ω ^ 2) ^ 2 * 4 ∧
        s₂.2 = ((2 * β - 1) * (h ^ 2 * ω ^ 2) ^ 2 + (24 - 24 * β) * (h ^ 2 * ω ^ 2) - 16) /
          (4 + h ^ 2 * ω ^ 2) ^ 2 := by
    intro ω hω; obtain ⟨hx₁, hx₁_neg, hv₁⟩ := hstep1 ω hω
    have h4 : 0 < 4 + h ^ 2 * ω ^ 2 := by positivity
    set s₁ := trapezoidal1DQuadStep (ω ^ 2) (h ^ 2 * ω ^ 2) h (β * h) (-1)
    have hrhs_eq : s₁.1 + h * s₁.2 - (h ^ 2 / 4) * quadBarrierGrad (ω ^ 2) s₁.1 =
        ((2 - 3 * β) * (h ^ 2 * ω ^ 2) - 4 * (2 - β)) * h / (4 + h ^ 2 * ω ^ 2) := by
      rw [quadBarrierGrad_of_lt hx₁_neg, hx₁, hv₁]; field_simp [h4.ne']; ring
    have hnum_neg : (2 - 3 * β) * (h ^ 2 * ω ^ 2) - 4 * (2 - β) < 0 := by
      have h1 : (2 - 3 * β) * (h ^ 2 * ω ^ 2) < 0 :=
        mul_neg_of_neg_of_pos (by linarith) (by positivity)
      linarith
    have hrhs_neg : s₁.1 + h * s₁.2 - (h ^ 2 / 4) * quadBarrierGrad (ω ^ 2) s₁.1 < 0 := by
      rw [hrhs_eq]; exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hnum_neg hh) h4
    set s₂ := trapezoidal1DQuadStep (ω ^ 2) (h ^ 2 * ω ^ 2) h s₁.1 s₁.2
    have hx₂ : s₂.1 = ((2 - 3 * β) * (h ^ 2 * ω ^ 2) - 4 * (2 - β)) * h /
        (4 + h ^ 2 * ω ^ 2) ^ 2 * 4 := by
      dsimp only [s₂]; rw [trapezoidal1DQuadStep_fst]; dsimp only
      rw [ite_eq_left_iff.mpr fun h ↦ (h hrhs_neg).elim, hrhs_eq]; field_simp [h4.ne']
    have hx₂_neg : s₂.1 < 0 := by
      rw [hx₂]; exact mul_neg_of_neg_of_pos
        (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hnum_neg hh) (by positivity)) (by norm_num)
    have hv₂ : s₂.2 = ((2 * β - 1) * (h ^ 2 * ω ^ 2) ^ 2 + (24 - 24 * β) * (h ^ 2 * ω ^ 2) - 16) /
        (4 + h ^ 2 * ω ^ 2) ^ 2 := by
      dsimp only [s₂]
      rw [trapezoidal1DQuadStep_snd, quadBarrierGrad_of_lt hx₂_neg, quadBarrierGrad_of_lt hx₁_neg,
        hx₂, hx₁, hv₁]; field_simp [h4.ne']; ring
    exact ⟨hx₂_neg, hx₂, hv₂⟩
  have h53 : 0 < 5 * β - 3 := by linarith
  have hev_ħ := (tendsto_hbar hh).eventually_gt_atTop (48 / (5 * β - 3))
  have hstep3 : ∀ ω : ℝ, 0 < ω → 48 / (5 * β - 3) < h ^ 2 * ω ^ 2 →
      let s₁ := trapezoidal1DQuadStep (ω ^ 2) (h ^ 2 * ω ^ 2) h (β * h) (-1)
      let s₂ := trapezoidal1DQuadStep (ω ^ 2) (h ^ 2 * ω ^ 2) h s₁.1 s₁.2
      let s₃ := trapezoidal1DQuadStep (ω ^ 2) (h ^ 2 * ω ^ 2) h s₂.1 s₂.2
      s₃.1 / h = ((5 * β - 3) * (h ^ 2 * ω ^ 2) ^ 2 + (40 - 40 * β) * (h ^ 2 * ω ^ 2) +
          (16 * β - 48)) / (4 + h ^ 2 * ω ^ 2) ^ 2 ∧
        s₃.2 = ((8 * β - 5) * (h ^ 2 * ω ^ 2) ^ 2 + (40 - 32 * β) * (h ^ 2 * ω ^ 2) - 16) /
          (4 + h ^ 2 * ω ^ 2) ^ 2 := by
    intro ω hω hħ; obtain ⟨hx₂_neg, hx₂, hv₂⟩ := hstep2 ω hω
    have h4 : 0 < 4 + h ^ 2 * ω ^ 2 := by positivity
    set s₁ := trapezoidal1DQuadStep (ω ^ 2) (h ^ 2 * ω ^ 2) h (β * h) (-1)
    set s₂ := trapezoidal1DQuadStep (ω ^ 2) (h ^ 2 * ω ^ 2) h s₁.1 s₁.2
    have hrhs3_eq : s₂.1 + h * s₂.2 - (h ^ 2 / 4) * quadBarrierGrad (ω ^ 2) s₂.1 =
        ((5 * β - 3) * (h ^ 2 * ω ^ 2) ^ 2 + (40 - 40 * β) * (h ^ 2 * ω ^ 2) +
          (16 * β - 48)) * h / (4 + h ^ 2 * ω ^ 2) ^ 2 := by
      rw [quadBarrierGrad_of_lt hx₂_neg, hx₂, hv₂]; field_simp [h4.ne']; ring
    have hnum3_pos : 0 < (5 * β - 3) * (h ^ 2 * ω ^ 2) ^ 2 + (40 - 40 * β) * (h ^ 2 * ω ^ 2) +
        (16 * β - 48) := by
      have hmul := mul_lt_mul_of_pos_left hħ h53; rw [mul_div_cancel₀ _ h53.ne'] at hmul
      have h1ħ : 1 < h ^ 2 * ω ^ 2 := lt_trans (by rw [one_lt_div h53]; linarith) hħ
      nlinarith [mul_lt_mul_of_pos_left (by nlinarith : h ^ 2 * ω ^ 2 < (h ^ 2 * ω ^ 2) ^ 2) h53,
        mul_pos (by linarith : 0 < 40 - 40 * β) (by positivity : 0 < h ^ 2 * ω ^ 2)]
    have hrhs3_pos : 0 < s₂.1 + h * s₂.2 - (h ^ 2 / 4) * quadBarrierGrad (ω ^ 2) s₂.1 := by
      rw [hrhs3_eq]; exact div_pos (mul_pos hnum3_pos hh) (by positivity)
    set s₃ := trapezoidal1DQuadStep (ω ^ 2) (h ^ 2 * ω ^ 2) h s₂.1 s₂.2
    have hx₃_div : s₃.1 / h = ((5 * β - 3) * (h ^ 2 * ω ^ 2) ^ 2 +
        (40 - 40 * β) * (h ^ 2 * ω ^ 2) + (16 * β - 48)) / (4 + h ^ 2 * ω ^ 2) ^ 2 := by
      dsimp only [s₃]; rw [trapezoidal1DQuadStep_fst]; dsimp only
      rw [ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hrhs3_pos.le h).elim, hrhs3_eq]
      field_simp [h4.ne', hh.ne']
    have hx₃_pos : 0 < s₃.1 := by
      have hd := div_pos hnum3_pos (sq_pos_of_pos h4); rw [← hx₃_div] at hd
      exact (div_pos_iff_of_pos_right hh).mp hd
    have hv₃ : s₃.2 = ((8 * β - 5) * (h ^ 2 * ω ^ 2) ^ 2 + (40 - 32 * β) * (h ^ 2 * ω ^ 2) - 16) /
        (4 + h ^ 2 * ω ^ 2) ^ 2 := by
      have hgrad3 : quadBarrierGrad (ω ^ 2) s₃.1 = 0 := quadBarrierGrad_of_ge hx₃_pos.le
      dsimp only [s₃] at hgrad3 ⊢
      rw [trapezoidal1DQuadStep_snd, hgrad3, quadBarrierGrad_of_lt hx₂_neg, hx₂, hv₂]
      field_simp [h4.ne']; ring
    exact ⟨hx₃_div, hv₃⟩
  refine ⟨hstep2, ?_, ?_⟩
  · refine (tendsto_quad_div_quad (c := 4) (a := 5 * β - 3) (b := 40 - 40 * β) (d := 16 * β - 48)
      (tendsto_hbar hh)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hev_ħ] with ω hω hħ
    dsimp only; rw [(hstep3 ω hω hħ).1]
  · refine (tendsto_quad_div_quad (c := 4) (a := 8 * β - 5) (b := 40 - 32 * β) (d := -16)
      (tendsto_hbar hh)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hev_ħ] with ω hω hħ
    dsimp only; rw [(hstep3 ω hω hħ).2]; ring

/-- Exact `3 / 4` Lebesgue measure of trapezoidal energy-gaining phases (`main.tex:1787`):
in the large-`ħ` limit, the outgoing speed exceeds `1` on `(0, 1/2) ∪ (3/4, 1)`, which has
Lebesgue measure `3 / 4`. -/
theorem trapezoidal1D_energyGainPhase_volume :
    MeasureTheory.volume {β : ℝ | β ∈ Set.Ioo (0 : ℝ) 1 ∧
        ((β < 2 / 3 ∧ 1 < 3 - 4 * β) ∨ (2 / 3 < β ∧ 1 < 8 * β - 5))} = (3 / 4 : ENNReal) := by
  have hset : {β : ℝ | β ∈ Set.Ioo (0 : ℝ) 1 ∧
        ((β < 2 / 3 ∧ 1 < 3 - 4 * β) ∨ (2 / 3 < β ∧ 1 < 8 * β - 5))} =
      Set.Ioo (0 : ℝ) (1 / 2) ∪ Set.Ioo (3 / 4 : ℝ) 1 := by
    ext β; simp only [Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_union]
    constructor
    · rintro ⟨⟨h0, h1⟩, ⟨_, hlt⟩ | ⟨_, hgt⟩⟩
      · exact Or.inl ⟨h0, by linarith⟩
      · exact Or.inr ⟨by linarith, h1⟩
    · rintro (⟨h0, hhalf⟩ | ⟨h34, h1⟩)
      · exact ⟨⟨h0, by linarith⟩, Or.inl ⟨by linarith, by linarith⟩⟩
      · exact ⟨⟨by linarith, h1⟩, Or.inr ⟨by linarith, by linarith⟩⟩
  rw [hset, MeasureTheory.measure_union]
  · rw [Real.volume_Ioo, Real.volume_Ioo, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num [ENNReal.ofReal_div_of_pos]
  · rw [Set.disjoint_left]; intro x hx1 hx2; linarith [hx1.2, hx2.1]
  · exact measurableSet_Ioo

/-! ### 3. Core 1D A-1 Step Predicate -/

/-- A-1 1D step predicate `x₁ = x₀ + h (v₀ - h acc(x₁))`, `v₁ = v₀ - h acc(x₀)`. -/
def IsA1Step1D (acc : ℝ → ℝ) (h x₀ v₀ x₁ v₁ : ℝ) : Prop :=
  x₁ = x₀ + h * (v₀ - h * acc x₁) ∧ v₁ = v₀ - h * acc x₀

lemma isA1Step1D_def (acc : ℝ → ℝ) (h x₀ v₀ x₁ v₁ : ℝ) : IsA1Step1D acc h x₀ v₀ x₁ v₁ ↔
    x₁ = x₀ + h * (v₀ - h * acc x₁) ∧ v₁ = v₀ - h * acc x₀ := by rw [IsA1Step1D]

/-- Agreement between `IsA1Step1D` and `a1VelStep` from `Definitions.lean` on `ℝ`. -/
theorem a1Step1D_eq_a1VelStep (acc : ℝ → ℝ) (h x₀ v₀ x₁ v₁ : ℝ) :
    IsA1Step1D acc h x₀ v₀ x₁ v₁ ↔ x₁ = x₀ + h * (v₀ - h * acc x₁) ∧
      (x₁, v₁) = a1VelStep (ContinuousLinearMap.id ℝ ℝ) acc h x₀ v₀ x₁ := by
  simp only [isA1Step1D_def, a1VelStep_def, aSearchVelStep_def, ContinuousLinearMap.id_apply,
    smul_eq_mul, Prod.mk.injEq, true_and, sub_self, zero_mul, zero_add, one_mul]

end Papers.arxiv_2602_08094
