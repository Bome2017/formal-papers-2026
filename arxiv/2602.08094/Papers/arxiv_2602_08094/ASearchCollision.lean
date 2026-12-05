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

public import Papers.arxiv_2602_08094.QuadraticCollision

/-!
# A-1 and A-search 1D Quadratic Barrier Collision Restitution

Formalization of the A-1 and A-search single-particle bounce analyses in Appendix E
(`main.tex:1789–1832`) of *Energy-Controllable Time Integration for Elastodynamic Contact*
(`arXiv:2602.08094v1`):

1. A-1 4-step exact elastic restitution on the quadratic barrier (`x₁, x₂, x₃ < 0 < x₄`,
   `v₄ → 1` as `ħ = h^2 ω^2 → ∞`, with temporary kinetic energy drops at steps 2 and 3).
2. A-search 1D bounce on the quadratic barrier (`V = 1` exact restitution `v₄ → 1` with
   `v₂ → -β α_max` and `v₃ → min (α_max (1 - β α_max)) 1`), and large-energy `V > 1`
   counterexample (`V = 2, α_max = 3/2, β = 4/5`).

## Source correspondence

- `main.tex` (`arXiv:2602.08094v1`):
  - Appendix E (`\label{appendix:collision}`, L1789–1805): `a1QuadStep`, `a1QuadStep_iff`,
    `a1QuadStep_four_step_exact`.
  - Appendix E (L1806–1832): `aSearch1DQuadStep`, `aSearch1DQuadStep_eq_alg1Step`,
    `aSearch1D_unitEnergy_four_step`, `aSearchLimVelStep`, `not_aSearch_overshoot_restitution`.

## Formalization Notes

- `main.tex:1819, 1821–1826` omits the `α_max` factor in the limiting A-search third-step
  velocity (`v₃ = min (α_max (1 + v₂)) 1` for `V = 1`, rather than `1 + v₂`) and states that
  `v₄ = 1` persists when `V > 1`; for `V = 2, α_max = 3/2, β = 4/5`, the particle remains inside
  the wall at step 3 (`v₃ = -3/10 < 0`) and `v₄ ≠ 1` (`not_aSearch_overshoot_restitution`).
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

private lemma tendsto_cube_div_cube {c a b d e : ℝ} {f : ℝ → ℝ} (hf : Tendsto f atTop atTop) :
    Tendsto (fun x : ℝ ↦ (a * f x ^ 3 + b * f x ^ 2 + d * f x + e) / (c + f x) ^ 3)
      atTop (𝓝 a) := by
  have h1 := tendsto_one_div_add c hf
  have h2 := tendsto_one_div_add_pow c hf (by decide : (2 : ℕ) ≠ 0)
  have h3 := tendsto_one_div_add_pow c hf (by decide : (3 : ℕ) ≠ 0)
  have ht : Tendsto (fun x : ℝ ↦ a + (b - 3 * a * c) * (1 / (c + f x)) +
      (d - 2 * b * c + 3 * a * c ^ 2) * (1 / (c + f x) ^ 2) +
      (e - d * c + b * c ^ 2 - a * c ^ 3) * (1 / (c + f x) ^ 3)) atTop
      (𝓝 (a + (b - 3 * a * c) * 0 + (d - 2 * b * c + 3 * a * c ^ 2) * 0 +
        (e - d * c + b * c ^ 2 - a * c ^ 3) * 0)) :=
    (((tendsto_const_nhds (x := a)).add (h1.const_mul (b - 3 * a * c))).add
      (h2.const_mul (d - 2 * b * c + 3 * a * c ^ 2))).add
      (h3.const_mul (e - d * c + b * c ^ 2 - a * c ^ 3))
  rw [mul_zero, mul_zero, mul_zero, add_zero, add_zero, add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [hf.eventually_gt_atTop (-c)] with x hx
  have hne : c + f x ≠ 0 := by linarith
  field_simp [hne]; ring

/-! ### 1. A-1 Four-Step Exact Elastic Restitution on the Quadratic Barrier -/

/-- Closed-form 1D A-1 step on `quadBarrierGrad` parameterized by `ωsq` and `ħ = h^2 ωsq`. -/
def a1QuadStep (ωsq ħ h x₀ v₀ : ℝ) : ℝ × ℝ :=
  let rhs := x₀ + h * v₀; let x₁ := if rhs < 0 then rhs / (1 + ħ) else rhs
  (x₁, v₀ - h * quadBarrierGrad ωsq x₀)

lemma a1QuadStep_def (ωsq ħ h x₀ v₀ : ℝ) : a1QuadStep ωsq ħ h x₀ v₀ =
    let rhs := x₀ + h * v₀; let x₁ := if rhs < 0 then rhs / (1 + ħ) else rhs
    (x₁, v₀ - h * quadBarrierGrad ωsq x₀) := by rw [a1QuadStep]

@[simp, grind =] lemma a1QuadStep_fst (ωsq ħ h x₀ v₀ : ℝ) : (a1QuadStep ωsq ħ h x₀ v₀).1 =
    if x₀ + h * v₀ < 0 then (x₀ + h * v₀) / (1 + ħ) else x₀ + h * v₀ := by rw [a1QuadStep_def]

@[simp, grind =] lemma a1QuadStep_snd (ωsq ħ h x₀ v₀ : ℝ) :
    (a1QuadStep ωsq ħ h x₀ v₀).2 = v₀ - h * quadBarrierGrad ωsq x₀ := by rw [a1QuadStep_def]

/-- Exact equivalence between `IsA1Step1D (quadBarrierGrad ωsq)` and
`a1QuadStep ωsq (h^2 * ωsq)` when `0 ≤ ωsq`. -/
theorem a1QuadStep_iff {ωsq h x₀ v₀ x₁ v₁ : ℝ} (hω : 0 ≤ ωsq) :
    IsA1Step1D (quadBarrierGrad ωsq) h x₀ v₀ x₁ v₁ ↔
      (x₁, v₁) = a1QuadStep ωsq (h ^ 2 * ωsq) h x₀ v₀ := by
  rw [isA1Step1D_def, a1QuadStep_def, Prod.mk.injEq]
  constructor
  · rintro ⟨hx₁, hv₁⟩; exact ⟨(quadBarrier_lin_solve (sq_nonneg h) hω).mp (by linarith), hv₁⟩
  · rintro ⟨hx₁_eq, hv₁_eq⟩
    exact ⟨by linarith [(quadBarrier_lin_solve (sq_nonneg h) hω).mpr hx₁_eq], hv₁_eq⟩

private lemma a1QuadStep_steps123 {h β ω : ℝ} (hh : 0 < h) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hω : 0 < ω) :
    let ħ := h ^ 2 * ω ^ 2
    let s₁ := a1QuadStep (ω ^ 2) ħ h (β * h) (-1)
    let s₂ := a1QuadStep (ω ^ 2) ħ h s₁.1 s₁.2; let s₃ := a1QuadStep (ω ^ 2) ħ h s₂.1 s₂.2
    s₁.1 = (β - 1) * h / (1 + ħ) ∧ s₁.1 < 0 ∧ s₁.2 = -1 ∧
    s₂.1 = ((β - 2) - ħ) * h / (1 + ħ) ^ 2 ∧ s₂.1 < 0 ∧ s₂.2 = (-1 - β * ħ) / (1 + ħ) ∧
    s₃.1 = ((β - 3) - (2 + β) * ħ - β * ħ ^ 2) * h / (1 + ħ) ^ 3 ∧ s₃.1 < 0 ∧
    s₃.2 = (-1 + (1 - 2 * β) * ħ + (1 - β) * ħ ^ 2) / (1 + ħ) ^ 2 := by
  set ħ := h ^ 2 * ω ^ 2; have hħ : 0 < ħ := by positivity
  have h1pos : 0 < 1 + ħ := by linarith
  have hrhs1 : β * h + h * (-1 : ℝ) < 0 := by nlinarith
  set s₁ := a1QuadStep (ω ^ 2) ħ h (β * h) (-1)
  have hx₁ : s₁.1 = (β - 1) * h / (1 + ħ) := by
    dsimp only [s₁]; rw [a1QuadStep_fst, ite_eq_left_iff.mpr fun h ↦ (h hrhs1).elim]; ring
  have hx₁_neg : s₁.1 < 0 := by
    rw [hx₁]; exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hh) h1pos
  have hv₁ : s₁.2 = -1 := by
    dsimp only [s₁]; rw [a1QuadStep_snd, quadBarrierGrad_of_ge (mul_nonneg hβ0.le hh.le)]; ring
  have hrhs2_eq : s₁.1 + h * s₁.2 = ((β - 2) - ħ) * h / (1 + ħ) := by
    rw [hx₁, hv₁]; field_simp [h1pos.ne']; ring
  have hrhs2 : s₁.1 + h * s₁.2 < 0 := by
    rw [hrhs2_eq]; exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hh) h1pos
  set s₂ := a1QuadStep (ω ^ 2) ħ h s₁.1 s₁.2
  have hx₂ : s₂.1 = ((β - 2) - ħ) * h / (1 + ħ) ^ 2 := by
    dsimp only [s₂]; rw [a1QuadStep_fst, ite_eq_left_iff.mpr fun h ↦ (h hrhs2).elim, hrhs2_eq]
    field_simp [h1pos.ne']
  have hx₂_neg : s₂.1 < 0 := by
    rw [hx₂]; exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hh) (by positivity)
  have hv₂ : s₂.2 = (-1 - β * ħ) / (1 + ħ) := by
    dsimp only [s₂, ħ] at hx₁ ⊢
    rw [a1QuadStep_snd, quadBarrierGrad_of_lt hx₁_neg, hx₁, hv₁]; field_simp [h1pos.ne']; ring
  have hrhs3_eq : s₂.1 + h * s₂.2 = ((β - 3) - (2 + β) * ħ - β * ħ ^ 2) * h / (1 + ħ) ^ 2 := by
    rw [hx₂, hv₂]; field_simp [h1pos.ne']; ring
  have hnum3_neg : (β - 3) - (2 + β) * ħ - β * ħ ^ 2 < 0 := by
    have : 0 < (2 + β) * ħ + β * ħ ^ 2 := by positivity
    linarith
  have hrhs3 : s₂.1 + h * s₂.2 < 0 := by
    rw [hrhs3_eq]; exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hnum3_neg hh) (by positivity)
  set s₃ := a1QuadStep (ω ^ 2) ħ h s₂.1 s₂.2
  have hx₃ : s₃.1 = ((β - 3) - (2 + β) * ħ - β * ħ ^ 2) * h / (1 + ħ) ^ 3 := by
    dsimp only [s₃]; rw [a1QuadStep_fst, ite_eq_left_iff.mpr fun h ↦ (h hrhs3).elim, hrhs3_eq]
    field_simp [h1pos.ne']
  have hx₃_neg : s₃.1 < 0 := by
    rw [hx₃]; exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hnum3_neg hh) (by positivity)
  have hv₃ : s₃.2 = (-1 + (1 - 2 * β) * ħ + (1 - β) * ħ ^ 2) / (1 + ħ) ^ 2 := by
    dsimp only [s₃, ħ] at hx₂ ⊢
    rw [a1QuadStep_snd, quadBarrierGrad_of_lt hx₂_neg, hx₂, hv₂]; field_simp [h1pos.ne']; ring
  exact ⟨hx₁, hx₁_neg, hv₁, hx₂, hx₂_neg, hv₂, hx₃, hx₃_neg, hv₃⟩

private lemma a1QuadStep_step4 {h β ω : ℝ} (hh : 0 < h) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hω : 0 < ω) (hħgt : 6 / (1 - β) < h ^ 2 * ω ^ 2) :
    let ħ := h ^ 2 * ω ^ 2; let s₁ := a1QuadStep (ω ^ 2) ħ h (β * h) (-1)
    let s₂ := a1QuadStep (ω ^ 2) ħ h s₁.1 s₁.2; let s₃ := a1QuadStep (ω ^ 2) ħ h s₂.1 s₂.2
    let s₄ := a1QuadStep (ω ^ 2) ħ h s₃.1 s₃.2
    0 < s₄.1 ∧ s₄.1 / h = ((1 - β) * ħ ^ 3 + (2 - 4 * β) * ħ ^ 2 - (2 + 3 * β) * ħ + (β - 4)) /
        (1 + ħ) ^ 3 ∧
      s₄.2 = (ħ ^ 3 + (4 - 2 * β) * ħ ^ 2 + (3 - 3 * β) * ħ - 1) / (1 + ħ) ^ 3 := by
  obtain ⟨_, _, _, _, _, _, hx₃, hx₃_neg, hv₃⟩ := a1QuadStep_steps123 hh hβ0 hβ1 hω
  set ħ := h ^ 2 * ω ^ 2; have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hħ : 0 < ħ := by positivity
  have h1pos : 0 < 1 + ħ := by linarith
  set s₁ := a1QuadStep (ω ^ 2) ħ h (β * h) (-1)
  set s₂ := a1QuadStep (ω ^ 2) ħ h s₁.1 s₁.2; set s₃ := a1QuadStep (ω ^ 2) ħ h s₂.1 s₂.2
  have hrhs4_eq : s₃.1 + h * s₃.2 =
      ((1 - β) * ħ ^ 3 + (2 - 4 * β) * ħ ^ 2 - (2 + 3 * β) * ħ + (β - 4)) * h / (1 + ħ) ^ 3 := by
    rw [hx₃, hv₃]; field_simp [h1pos.ne']; ring
  have hnum4 : 0 < (1 - β) * ħ ^ 3 + (2 - 4 * β) * ħ ^ 2 - (2 + 3 * β) * ħ + (β - 4) := by
    have hmul := mul_lt_mul_of_pos_left hħgt h1β; rw [mul_div_cancel₀ _ h1β.ne'] at hmul
    have h1ħ : 6 < ħ := lt_trans (by rw [lt_div_iff₀ h1β]; nlinarith) hħgt
    have h6ħ2 : 6 * ħ ^ 2 < (1 - β) * ħ ^ 3 := by
      calc 6 * ħ ^ 2 < ((1 - β) * ħ) * ħ ^ 2 := mul_lt_mul_of_pos_right hmul (sq_pos_of_pos hħ)
        _ = (1 - β) * ħ ^ 3 := by ring
    nlinarith [sq_pos_of_pos hħ]
  have hrhs4 : 0 < s₃.1 + h * s₃.2 := by
    rw [hrhs4_eq]; exact div_pos (mul_pos hnum4 hh) (by positivity)
  set s₄ := a1QuadStep (ω ^ 2) ħ h s₃.1 s₃.2
  have hx₄ : s₄.1 =
      ((1 - β) * ħ ^ 3 + (2 - 4 * β) * ħ ^ 2 - (2 + 3 * β) * ħ + (β - 4)) * h / (1 + ħ) ^ 3 := by
    dsimp only [s₄]; rw [a1QuadStep_fst, ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hrhs4.le h).elim,
      hrhs4_eq]
  have hx₄_pos : 0 < s₄.1 := by rw [hx₄]; exact div_pos (mul_pos hnum4 hh) (by positivity)
  have hx₄_div : s₄.1 / h =
      ((1 - β) * ħ ^ 3 + (2 - 4 * β) * ħ ^ 2 - (2 + 3 * β) * ħ + (β - 4)) / (1 + ħ) ^ 3 := by
    rw [hx₄]; field_simp [hh.ne']
  have hv₄ : s₄.2 = (ħ ^ 3 + (4 - 2 * β) * ħ ^ 2 + (3 - 3 * β) * ħ - 1) / (1 + ħ) ^ 3 := by
    dsimp only [s₄, ħ] at hx₃ ⊢
    rw [a1QuadStep_snd, quadBarrierGrad_of_lt hx₃_neg, hx₃, hv₃]; field_simp [h1pos.ne']; ring
  exact ⟨hx₄_pos, hx₄_div, hv₄⟩

/-- A-1 four-step exact elastic restitution (`main.tex:1789–1805`): for `0 < h` and
`β ∈ (0, 1)`, whenever `6 / (1 - β) < ħ = h^2 ω^2`, the trajectory satisfies
`x₁, x₂, x₃ < 0 < x₄`, temporarily loses kinetic energy at steps 2 and 3
(`(1/2) v₂^2 < 1/2` and `(1/2) v₃^2 < 1/2`), and converges as `ω → ∞` to
`(h ω^2 x₁, v₁) → (β - 1, -1)`, `(h ω^2 x₂, v₂) → (-1, -β)`,
`(h ω^2 x₃, v₃) → (-β, 1 - β)`, and `(x₄ / h, v₄) → (1 - β, 1)`. -/
theorem a1QuadStep_four_step_exact {h β : ℝ} (hh : 0 < h) (hβ0 : 0 < β) (hβ1 : β < 1) :
    (∀ ω : ℝ, 0 < ω → 6 / (1 - β) < h ^ 2 * ω ^ 2 →
      let s₁ := a1QuadStep (ω ^ 2) (h ^ 2 * ω ^ 2) h (β * h) (-1)
      let s₂ := a1QuadStep (ω ^ 2) (h ^ 2 * ω ^ 2) h s₁.1 s₁.2
      let s₃ := a1QuadStep (ω ^ 2) (h ^ 2 * ω ^ 2) h s₂.1 s₂.2
      let s₄ := a1QuadStep (ω ^ 2) (h ^ 2 * ω ^ 2) h s₃.1 s₃.2
      (s₁.1 < 0 ∧ s₂.1 < 0 ∧ s₃.1 < 0 ∧ 0 < s₄.1) ∧
        ((1 / 2 : ℝ) * s₂.2 ^ 2 < 1 / 2 ∧ (1 / 2 : ℝ) * s₃.2 ^ 2 < 1 / 2)) ∧
    (Tendsto (fun ω : ℝ ↦ h * ω ^ 2 * (a1QuadStep (ω ^ 2) (h ^ 2 * ω ^ 2) h (β * h) (-1)).1)
        atTop (𝓝 (β - 1)) ∧
      (∀ ω : ℝ, 0 < ω → (a1QuadStep (ω ^ 2) (h ^ 2 * ω ^ 2) h (β * h) (-1)).2 = -1) ∧
      Tendsto (fun ω : ℝ ↦ let s₁ := a1QuadStep (ω ^ 2) (h ^ 2 * ω ^ 2) h (β * h) (-1)
        h * ω ^ 2 * (a1QuadStep (ω ^ 2) (h ^ 2 * ω ^ 2) h s₁.1 s₁.2).1) atTop (𝓝 (-1)) ∧
      Tendsto (fun ω : ℝ ↦ let s₁ := a1QuadStep (ω ^ 2) (h ^ 2 * ω ^ 2) h (β * h) (-1)
        (a1QuadStep (ω ^ 2) (h ^ 2 * ω ^ 2) h s₁.1 s₁.2).2) atTop (𝓝 (-β)) ∧
      Tendsto (fun ω : ℝ ↦ let s₁ := a1QuadStep (ω ^ 2) (h ^ 2 * ω ^ 2) h (β * h) (-1)
        let s₂ := a1QuadStep (ω ^ 2) (h ^ 2 * ω ^ 2) h s₁.1 s₁.2
        h * ω ^ 2 * (a1QuadStep (ω ^ 2) (h ^ 2 * ω ^ 2) h s₂.1 s₂.2).1) atTop (𝓝 (-β)) ∧
      Tendsto (fun ω : ℝ ↦ let s₁ := a1QuadStep (ω ^ 2) (h ^ 2 * ω ^ 2) h (β * h) (-1)
        let s₂ := a1QuadStep (ω ^ 2) (h ^ 2 * ω ^ 2) h s₁.1 s₁.2
        (a1QuadStep (ω ^ 2) (h ^ 2 * ω ^ 2) h s₂.1 s₂.2).2) atTop (𝓝 (1 - β)) ∧
      Tendsto (fun ω : ℝ ↦ let s₁ := a1QuadStep (ω ^ 2) (h ^ 2 * ω ^ 2) h (β * h) (-1)
        let s₂ := a1QuadStep (ω ^ 2) (h ^ 2 * ω ^ 2) h s₁.1 s₁.2
        let s₃ := a1QuadStep (ω ^ 2) (h ^ 2 * ω ^ 2) h s₂.1 s₂.2
        (a1QuadStep (ω ^ 2) (h ^ 2 * ω ^ 2) h s₃.1 s₃.2).1 / h) atTop (𝓝 (1 - β)) ∧
      Tendsto (fun ω : ℝ ↦ let s₁ := a1QuadStep (ω ^ 2) (h ^ 2 * ω ^ 2) h (β * h) (-1)
        let s₂ := a1QuadStep (ω ^ 2) (h ^ 2 * ω ^ 2) h s₁.1 s₁.2
        let s₃ := a1QuadStep (ω ^ 2) (h ^ 2 * ω ^ 2) h s₂.1 s₂.2
        (a1QuadStep (ω ^ 2) (h ^ 2 * ω ^ 2) h s₃.1 s₃.2).2) atTop (𝓝 1)) := by
  refine ⟨fun ω hω hħgt ↦ ?_, ?_⟩
  · obtain ⟨_, hx₁_neg, _, _, hx₂_neg, hv₂, _, hx₃_neg, hv₃⟩ := a1QuadStep_steps123 hh hβ0 hβ1 hω
    obtain ⟨hx₄_pos, _, _⟩ := a1QuadStep_step4 hh hβ0 hβ1 hω hħgt
    set ħ := h ^ 2 * ω ^ 2; have hħ : 0 < ħ := by positivity
    refine ⟨⟨hx₁_neg, hx₂_neg, hx₃_neg, hx₄_pos⟩, ?_, ?_⟩
    · rw [hv₂]
      have hsq : ((-1 - β * ħ) / (1 + ħ)) ^ 2 < 1 := by
        rw [div_pow, div_lt_one (by positivity)]
        have hdiff : 0 < (1 - β ^ 2) * ħ ^ 2 + 2 * (1 - β) * ħ :=
          add_pos (mul_pos (by nlinarith) (sq_pos_of_pos hħ)) (mul_pos (by linarith) hħ)
        linarith [show (1 + ħ) ^ 2 - (-1 - β * ħ) ^ 2 = (1 - β ^ 2) * ħ ^ 2 + 2 * (1 - β) * ħ by
          ring]
      linarith
    · rw [hv₃]
      have hsq : ((-1 + (1 - 2 * β) * ħ + (1 - β) * ħ ^ 2) / (1 + ħ) ^ 2) ^ 2 < 1 := by
        rw [div_pow, div_lt_one (by positivity)]
        set u := -1 + (1 - 2 * β) * ħ + (1 - β) * ħ ^ 2; set d := (1 + ħ) ^ 2
        have hlt : u < d := by dsimp [u, d]; nlinarith
        have hgt : -d < u := by dsimp [u, d]; nlinarith
        nlinarith [mul_pos (sub_pos.mpr hlt) (by linarith : 0 < d + u),
          show d ^ 2 - u ^ 2 = (d - u) * (d + u) by ring]
      linarith
  · have hbar := tendsto_hbar hh
    have hev_pos : ∀ᶠ ω in atTop, (0 : ℝ) < ω := eventually_gt_atTop 0
    have hev_ħ := hbar.eventually_gt_atTop (6 / (1 - β))
    refine ⟨?_, fun ω hω ↦ (a1QuadStep_steps123 hh hβ0 hβ1 hω).2.2.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine (tendsto_lin_div_lin (c := 1) (a := β - 1) (b := 0) hbar).congr' ?_
      filter_upwards [hev_pos] with ω hω; rw [(a1QuadStep_steps123 hh hβ0 hβ1 hω).1]; ring
    · refine (tendsto_quad_div_quad (c := 1) (a := -1) (b := β - 2) (d := 0) hbar).congr' ?_
      filter_upwards [hev_pos] with ω hω
      dsimp only; rw [(a1QuadStep_steps123 hh hβ0 hβ1 hω).2.2.2.1]; ring
    · refine (tendsto_lin_div_lin (c := 1) (a := -β) (b := -1) hbar).congr' ?_
      filter_upwards [hev_pos] with ω hω
      dsimp only; rw [(a1QuadStep_steps123 hh hβ0 hβ1 hω).2.2.2.2.2.1]; ring
    · refine (tendsto_cube_div_cube (c := 1) (a := -β) (b := -(2 + β)) (d := β - 3) (e := 0)
        hbar).congr' ?_
      filter_upwards [hev_pos] with ω hω
      dsimp only; rw [(a1QuadStep_steps123 hh hβ0 hβ1 hω).2.2.2.2.2.2.1]; ring
    · refine (tendsto_quad_div_quad (c := 1) (a := 1 - β) (b := 1 - 2 * β) (d := -1)
        hbar).congr' ?_
      filter_upwards [hev_pos] with ω hω
      dsimp only; rw [(a1QuadStep_steps123 hh hβ0 hβ1 hω).2.2.2.2.2.2.2.2]; ring
    · refine (tendsto_cube_div_cube (c := 1) (a := 1 - β) (b := 2 - 4 * β)
        (d := -(2 + 3 * β)) (e := β - 4) hbar).congr' ?_
      filter_upwards [hev_pos, hev_ħ] with ω hω hħgt
      dsimp only; rw [(a1QuadStep_step4 hh hβ0 hβ1 hω hħgt).2.1]; ring
    · refine (tendsto_cube_div_cube (c := 1) (a := 1) (b := 4 - 2 * β)
        (d := 3 - 3 * β) (e := -1) hbar).congr' ?_
      filter_upwards [hev_pos, hev_ħ] with ω hω hħgt
      dsimp only; rw [(a1QuadStep_step4 hh hβ0 hβ1 hω hħgt).2.2]; ring

/-! ### 2. A-search 1D Bounce (`V = 1` Exact Restitution and `V > 1` Erratum) -/

/-- One-dimensional A-search step on `quadBarrierGrad` using `aSearchAlpha` from
`Definitions.lean` (`alg1Step` specialized to `E = ℝ`). -/
def aSearch1DQuadStep (ωsq ħ h E_target α_min α_max x₀ v₀ : ℝ) : ℝ × ℝ :=
  let x₁ := if x₀ + h * v₀ < 0 then (x₀ + h * v₀) / (1 + ħ) else x₀ + h * v₀
  let w₁ := v₀ - h * quadBarrierGrad ωsq x₁
  let dv := h * (quadBarrierGrad ωsq x₀ - quadBarrierGrad ωsq x₁)
  let α := aSearchAlpha (quadBarrier ωsq x₁ + (1 / 2 : ℝ) * w₁ ^ 2) (-(w₁ * dv))
    ((1 / 2 : ℝ) * dv ^ 2) E_target α_min α_max
  (x₁, w₁ - α * dv)

lemma aSearch1DQuadStep_def (ωsq ħ h E_target α_min α_max x₀ v₀ : ℝ) :
    aSearch1DQuadStep ωsq ħ h E_target α_min α_max x₀ v₀ =
      let x₁ := if x₀ + h * v₀ < 0 then (x₀ + h * v₀) / (1 + ħ) else x₀ + h * v₀
      let w₁ := v₀ - h * quadBarrierGrad ωsq x₁
      let dv := h * (quadBarrierGrad ωsq x₀ - quadBarrierGrad ωsq x₁)
      let α := aSearchAlpha (quadBarrier ωsq x₁ + (1 / 2 : ℝ) * w₁ ^ 2) (-(w₁ * dv))
        ((1 / 2 : ℝ) * dv ^ 2) E_target α_min α_max
      (x₁, w₁ - α * dv) := by rw [aSearch1DQuadStep]

@[simp, grind =] lemma aSearch1DQuadStep_fst (ωsq ħ h E_target α_min α_max x₀ v₀ : ℝ) :
    (aSearch1DQuadStep ωsq ħ h E_target α_min α_max x₀ v₀).1 =
      if x₀ + h * v₀ < 0 then (x₀ + h * v₀) / (1 + ħ) else x₀ + h * v₀ := by
  rw [aSearch1DQuadStep_def]

@[simp, grind =] lemma aSearch1DQuadStep_snd (ωsq ħ h E_target α_min α_max x₀ v₀ : ℝ) :
    (aSearch1DQuadStep ωsq ħ h E_target α_min α_max x₀ v₀).2 =
      let x₁ := (aSearch1DQuadStep ωsq ħ h E_target α_min α_max x₀ v₀).1
      let w₁ := v₀ - h * quadBarrierGrad ωsq x₁
      let dv := h * (quadBarrierGrad ωsq x₀ - quadBarrierGrad ωsq x₁)
      w₁ - aSearchAlpha (quadBarrier ωsq x₁ + (1 / 2 : ℝ) * w₁ ^ 2) (-(w₁ * dv))
        ((1 / 2 : ℝ) * dv ^ 2) E_target α_min α_max * dv := by
  rw [aSearch1DQuadStep_def]

/-- Exact agreement between `aSearch1DQuadStep` and `alg1Step` from `Definitions.lean` on `ℝ`. -/
theorem aSearch1DQuadStep_eq_alg1Step {ωsq h : ℝ} (hh : 0 < h) (hω : 0 ≤ ωsq)
    (E_target α_min α_max x₀ v₀ : ℝ) :
    let s := aSearch1DQuadStep ωsq (h ^ 2 * ωsq) h E_target α_min α_max x₀ v₀
    let res := alg1Step (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ)
      (quadBarrier ωsq) (quadBarrierGrad ωsq) h E_target α_min α_max x₀ s.1
    s = (res.1, res.2.1) := by
  set s := aSearch1DQuadStep ωsq (h ^ 2 * ωsq) h E_target α_min α_max x₀ v₀
  have hs_eq : (s.1, (s.1 - x₀) / h) = implicitEuler1DQuadStep (h ^ 2 * ωsq) h x₀ v₀ :=
    Prod.ext (by simp [s]) (by rw [implicitEuler1DQuadStep_snd]; simp [s])
  have hs_imp : IsImplicitEuler1DStep (quadBarrierGrad ωsq) h x₀ v₀ s.1 ((s.1 - x₀) / h) :=
    (implicitEuler1DQuadStep_iff hh hω).mpr hs_eq
  rw [isImplicitEuler1DStep_def] at hs_imp
  have hw₁ : (1 / h) * (s.1 - x₀) = v₀ - h * quadBarrierGrad ωsq s.1 := by
    rw [one_div_mul_eq_div, ← hs_imp.2]
  refine Prod.ext rfl ?_; dsimp only [s] at hw₁ ⊢; rw [aSearch1DQuadStep_snd, alg1Step_def]
  simp only [ContinuousLinearMap.id_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial, hw₁]
  congr 1; congr 1; congr 1 <;> ring

private lemma aSearchAlpha_eq_of_pos {a b c E_target α_min α_max : ℝ}
    (hc : 0 < c) (hdisc : 0 ≤ b ^ 2 - 4 * c * (a - E_target)) (hm : -b / (2 * c) ≤ 1) :
    aSearchAlpha a b c E_target α_min α_max = max α_min (min α_max
      ((-b + Real.sqrt (b ^ 2 - 4 * c * (a - E_target))) / (2 * c))) := by
  rw [aSearchAlpha_def]; dsimp only
  rw [ite_eq_left_iff.mpr fun h ↦ (h hc).elim, ite_eq_left_iff.mpr fun h ↦ (h hdisc).elim]
  set d := Real.sqrt (b ^ 2 - 4 * c * (a - E_target))
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hle : |(-b + d) / (2 * c) - 1| ≤ |(-b - d) / (2 * c) - 1| := by
    rw [← sq_le_sq]
    have hdiff : ((-b - d) / (2 * c) - 1) ^ 2 - ((-b + d) / (2 * c) - 1) ^ 2 =
        (4 * d / (2 * c)) * (1 - (-b / (2 * c))) := by field_simp [hc.ne']; ring
    have : 0 ≤ (4 * d / (2 * c)) * (1 - (-b / (2 * c))) :=
      mul_nonneg (div_nonneg (by positivity) (by positivity)) (sub_nonneg.mpr hm)
    linarith
  rw [ite_eq_left_iff.mpr fun h ↦ (h hle).elim]

private lemma aSearch_vel_of_dv_pos {P w dv α_max : ℝ}
    (hw : w ≤ 0) (hdv : 0 < dv) (hα : 0 ≤ α_max) (he : P + (1 / 2 : ℝ) * w ^ 2 ≤ 1 / 2) :
    w - aSearchAlpha (P + (1 / 2 : ℝ) * w ^ 2) (-(w * dv)) ((1 / 2 : ℝ) * dv ^ 2)
      (1 / 2) 0 α_max * dv = max (w - α_max * dv) (-Real.sqrt (1 - 2 * P)) := by
  set a := P + (1 / 2 : ℝ) * w ^ 2; set b := -(w * dv); set c := (1 / 2 : ℝ) * dv ^ 2
  set S := Real.sqrt (1 - 2 * P)
  have hc : 0 < c := by dsimp [c]; positivity
  have hdisc_id : b ^ 2 - 4 * c * (a - 1 / 2) = dv ^ 2 * (1 - 2 * P) := by dsimp [a, b, c]; ring
  have h12P : 0 ≤ 1 - 2 * P := by dsimp [a] at he; nlinarith [sq_nonneg w]
  have hdisc : 0 ≤ b ^ 2 - 4 * c * (a - 1 / 2) := by
    rw [hdisc_id]; exact mul_nonneg (sq_nonneg dv) h12P
  have hm : -b / (2 * c) ≤ 1 := by
    rw [show -b / (2 * c) = w / dv by dsimp [b, c]; field_simp [hdv.ne']]
    linarith [div_nonpos_of_nonpos_of_nonneg hw hdv.le]
  have hr₁_eq : (-b + Real.sqrt (b ^ 2 - 4 * c * (a - 1 / 2))) / (2 * c) = (w + S) / dv := by
    rw [hdisc_id, Real.sqrt_mul (sq_nonneg dv), Real.sqrt_sq hdv.le]
    dsimp [b, c, S]; field_simp [hdv.ne']
  have hr₁_nonneg : 0 ≤ (w + S) / dv := by
    refine div_nonneg ?_ hdv.le
    have : w ^ 2 ≤ S ^ 2 := by rw [Real.sq_sqrt h12P]; dsimp [a] at he; linarith
    nlinarith [Real.sqrt_nonneg (1 - 2 * P)]
  rw [aSearchAlpha_eq_of_pos hc hdisc hm, hr₁_eq, max_eq_right (le_min hα hr₁_nonneg)]
  rcases le_total α_max ((w + S) / dv) with hle | hge
  · rw [min_eq_left hle, max_eq_left]; have := (le_div_iff₀ hdv).mp hle; linarith
  · rw [min_eq_right hge, max_eq_right]
    · rw [div_mul_cancel₀ _ hdv.ne']; ring
    · have := (div_le_iff₀ hdv).mp hge; linarith

private lemma aSearch_vel_of_dv_neg {P w ndv α_max : ℝ}
    (hw : 0 ≤ w) (hndv : 0 < ndv) (hα : 0 ≤ α_max) (he : P + (1 / 2 : ℝ) * w ^ 2 ≤ 1 / 2) :
    w - aSearchAlpha (P + (1 / 2 : ℝ) * w ^ 2) (-(w * (-ndv))) ((1 / 2 : ℝ) * (-ndv) ^ 2)
      (1 / 2) 0 α_max * (-ndv) = min (w + α_max * ndv) (Real.sqrt (1 - 2 * P)) := by
  set a := P + (1 / 2 : ℝ) * w ^ 2; set b := -(w * (-ndv)); set c := (1 / 2 : ℝ) * (-ndv) ^ 2
  set S := Real.sqrt (1 - 2 * P); have hndv_ne : ndv ≠ 0 := hndv.ne'
  have hc : 0 < c := by dsimp [c]; rw [neg_sq]; positivity
  have hdisc_id : b ^ 2 - 4 * c * (a - 1 / 2) = ndv ^ 2 * (1 - 2 * P) := by dsimp [a, b, c]; ring
  have h12P : 0 ≤ 1 - 2 * P := by dsimp [a] at he; nlinarith [sq_nonneg w]
  have hdisc : 0 ≤ b ^ 2 - 4 * c * (a - 1 / 2) := by
    rw [hdisc_id]; exact mul_nonneg (sq_nonneg ndv) h12P
  have hm : -b / (2 * c) ≤ 1 := by
    rw [show -b / (2 * c) = -(w / ndv) by dsimp [b, c]; field_simp [hndv_ne]]
    linarith [div_nonneg hw hndv.le]
  have hr₁_eq : (-b + Real.sqrt (b ^ 2 - 4 * c * (a - 1 / 2))) / (2 * c) = (S - w) / ndv := by
    rw [hdisc_id, Real.sqrt_mul (sq_nonneg ndv), Real.sqrt_sq hndv.le]
    dsimp [b, c, S]; field_simp [hndv_ne]; ring
  have hr₁_nonneg : 0 ≤ (S - w) / ndv := by
    refine div_nonneg ?_ hndv.le
    have : w ^ 2 ≤ S ^ 2 := by rw [Real.sq_sqrt h12P]; dsimp [a] at he; linarith
    nlinarith [Real.sqrt_nonneg (1 - 2 * P)]
  rw [aSearchAlpha_eq_of_pos hc hdisc hm, hr₁_eq, max_eq_right (le_min hα hr₁_nonneg)]
  rcases le_total α_max ((S - w) / ndv) with hle | hge
  · rw [min_eq_left hle, min_eq_left]; · ring
    · have := (le_div_iff₀ hndv).mp hle; linarith
  · rw [min_eq_right hge, min_eq_right]
    · have hmul : (S - w) / ndv * ndv = S - w := div_mul_cancel₀ _ hndv_ne; linarith
    · have := (div_le_iff₀ hndv).mp hge; linarith

private lemma aSearch_wall_next_x {h α_max L₀ Lᵥ : ℝ} (hh : 0 < h) (hLᵥ : Lᵥ < 0)
    {x₀ v₀ : ℝ → ℝ} (hx₀ : Tendsto (fun ω : ℝ ↦ h * ω ^ 2 * x₀ ω) atTop (𝓝 L₀))
    (hv₀ : Tendsto v₀ atTop (𝓝 Lᵥ)) :
    let x₁ (ω : ℝ) := (aSearch1DQuadStep (ω ^ 2) (h ^ 2 * ω ^ 2) h (1 / 2) 0 α_max (x₀ ω) (v₀ ω)).1
    Tendsto (fun ω : ℝ ↦ h * ω ^ 2 * x₁ ω) atTop (𝓝 Lᵥ) ∧ (∀ᶠ ω in atTop, x₁ ω < 0) := by
  intro x₁; have hbar := tendsto_hbar hh
  have hinvħ : Tendsto (fun ω : ℝ ↦ (1 : ℝ) / (h ^ 2 * ω ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hbar
  have ht : Tendsto (fun ω : ℝ ↦ (1 * (h ^ 2 * ω ^ 2) + 0) / (1 + h ^ 2 * ω ^ 2) *
      (h * ω ^ 2 * x₀ ω * (1 / (h ^ 2 * ω ^ 2)) + v₀ ω)) atTop (𝓝 Lᵥ) := by
    simpa using (tendsto_lin_div_lin (c := 1) (a := 1) (b := 0) hbar).mul ((hx₀.mul hinvħ).add hv₀)
  have hsc : Tendsto (fun ω : ℝ ↦ h * ω ^ 2 * x₁ ω) atTop (𝓝 Lᵥ) := by
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      ((hx₀.mul hinvħ).add hv₀).eventually (eventually_lt_nhds (by simpa using hLᵥ))] with ω hω hsum
    have hrhs : x₀ ω + h * v₀ ω < 0 := by
      rw [show x₀ ω + h * v₀ ω = h * (h * ω ^ 2 * x₀ ω * (1 / (h ^ 2 * ω ^ 2)) + v₀ ω) by
        field_simp [hh.ne', hω.ne']]; exact mul_neg_of_pos_of_neg hh hsum
    dsimp only [x₁]; rw [aSearch1DQuadStep_fst, ite_eq_left_iff.mpr fun h ↦ (h hrhs).elim]
    have h1ne : 1 + h ^ 2 * ω ^ 2 ≠ 0 := by positivity
    field_simp [hh.ne', hω.ne', h1ne]; ring
  refine ⟨hsc, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), hsc.eventually (eventually_lt_nhds hLᵥ)]
    with ω hω hneg
  have hpos : 0 < h * ω ^ 2 := by positivity
  exact (mul_neg_iff.mp hneg).resolve_right (fun hc ↦ not_lt.mpr hpos.le hc.1) |>.2

private lemma aSearch_wall_limits {h Lᵥ : ℝ} (hh : 0 < h) {x₁ v₀ : ℝ → ℝ}
    (hx₁_neg : ∀ᶠ ω in atTop, x₁ ω < 0)
    (hx₁_sc : Tendsto (fun ω : ℝ ↦ h * ω ^ 2 * x₁ ω) atTop (𝓝 Lᵥ))
    (hv₀ : Tendsto v₀ atTop (𝓝 Lᵥ)) :
    Tendsto (fun ω : ℝ ↦ quadBarrier (ω ^ 2) (x₁ ω)) atTop (𝓝 0) ∧
    Tendsto (fun ω : ℝ ↦ v₀ ω - h * quadBarrierGrad (ω ^ 2) (x₁ ω)) atTop (𝓝 0) ∧
    Tendsto (fun ω : ℝ ↦ quadBarrier (ω ^ 2) (x₁ ω) +
      (1 / 2 : ℝ) * (v₀ ω - h * quadBarrierGrad (ω ^ 2) (x₁ ω)) ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun ω : ℝ ↦ Real.sqrt (1 - 2 * quadBarrier (ω ^ 2) (x₁ ω))) atTop (𝓝 1) := by
  have hinvħ : Tendsto (fun ω : ℝ ↦ (1 : ℝ) / (h ^ 2 * ω ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_hbar hh)
  have hP : Tendsto (fun ω : ℝ ↦ quadBarrier (ω ^ 2) (x₁ ω)) atTop (𝓝 0) := by
    have ht : Tendsto (fun ω : ℝ ↦ (1 / 2 : ℝ) * (h * ω ^ 2 * x₁ ω) ^ 2 * (1 / (h ^ 2 * ω ^ 2)))
        atTop (𝓝 0) := by simpa using ((hx₁_sc.pow 2).const_mul (1 / 2 : ℝ)).mul hinvħ
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hx₁_neg] with ω hω hx
    rw [quadBarrier_of_lt hx]; field_simp [hh.ne', hω.ne']
  have hw : Tendsto (fun ω : ℝ ↦ v₀ ω - h * quadBarrierGrad (ω ^ 2) (x₁ ω)) atTop (𝓝 0) := by
    have ht : Tendsto (fun ω : ℝ ↦ v₀ ω - h * ω ^ 2 * x₁ ω) atTop (𝓝 (Lᵥ - Lᵥ)) :=
      hv₀.sub hx₁_sc
    rw [sub_self] at ht
    refine ht.congr' ?_
    filter_upwards [hx₁_neg] with ω hx; rw [quadBarrierGrad_of_lt hx]; ring
  exact ⟨hP, hw, by simpa using hP.add ((hw.pow 2).const_mul (1 / 2 : ℝ)),
    by simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (hP.const_mul 2)).sqrt⟩

private lemma aSearch_wall_x_div {ωsq ħ h E_target α_min α_max x₀ v₀ : ℝ}
    (hx₁ : (aSearch1DQuadStep ωsq ħ h E_target α_min α_max x₀ v₀).1 < 0) :
    (aSearch1DQuadStep ωsq ħ h E_target α_min α_max x₀ v₀).1 = (x₀ + h * v₀) / (1 + ħ) := by
  by_cases hlt : x₀ + h * v₀ < 0
  · rw [aSearch1DQuadStep_fst, ite_eq_left_iff.mpr fun hc ↦ (hc hlt).elim]
  · rw [aSearch1DQuadStep_fst, ite_eq_right_iff.mpr fun hc ↦ (hlt hc).elim] at hx₁
    exact (hlt hx₁).elim

private lemma aSearch_unitEnergy_step1 {h β α_max ω : ℝ}
    (hh : 0 < h) (hβ0 : 0 < β) (hβ1 : β < 1) (hα1 : 1 ≤ α_max) (hω : 0 < ω) :
    let s₁ := aSearch1DQuadStep (ω ^ 2) (h ^ 2 * ω ^ 2) h (1 / 2) 0 α_max (β * h) (-1)
    s₁.1 = (β - 1) * h / (1 + h ^ 2 * ω ^ 2) ∧ s₁.1 < 0 ∧
      s₁.2 = -Real.sqrt (1 - (h ^ 2 * ω ^ 2) * (β - 1) ^ 2 / (1 + h ^ 2 * ω ^ 2) ^ 2) := by
  set ħ := h ^ 2 * ω ^ 2; have hħ : 0 < ħ := by positivity
  have h1pos : 0 < 1 + ħ := by linarith
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hrhs1 : β * h + h * (-1 : ℝ) < 0 := by nlinarith
  set s₁ := aSearch1DQuadStep (ω ^ 2) ħ h (1 / 2) 0 α_max (β * h) (-1)
  have hx₁ : s₁.1 = (β - 1) * h / (1 + ħ) := by
    dsimp only [s₁]; rw [aSearch1DQuadStep_fst, ite_eq_left_iff.mpr fun h ↦ (h hrhs1).elim]; ring
  have hx₁_neg : s₁.1 < 0 := by
    rw [hx₁]; exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hh) h1pos
  set w₁ := (-1 : ℝ) - h * quadBarrierGrad (ω ^ 2) s₁.1
  set dv₁ := h * (quadBarrierGrad (ω ^ 2) (β * h) - quadBarrierGrad (ω ^ 2) s₁.1)
  have hw₁_eq : w₁ = -(1 + β * ħ) / (1 + ħ) := by
    dsimp only [w₁, ħ] at hx₁ ⊢; rw [quadBarrierGrad_of_lt hx₁_neg, hx₁]
    field_simp [h1pos.ne']; ring
  have hdv₁_eq : dv₁ = (1 - β) * ħ / (1 + ħ) := by
    dsimp only [dv₁, ħ] at hx₁ ⊢
    rw [quadBarrierGrad_of_ge (mul_nonneg hβ0.le hh.le), quadBarrierGrad_of_lt hx₁_neg, hx₁]
    field_simp [h1pos.ne']; ring
  have hP₁ : quadBarrier (ω ^ 2) s₁.1 = (1 / 2 : ℝ) * ħ * (β - 1) ^ 2 / (1 + ħ) ^ 2 := by
    dsimp only [ħ] at hx₁ ⊢; rw [quadBarrier_of_lt hx₁_neg, hx₁]; field_simp [h1pos.ne']
  have he₁ : quadBarrier (ω ^ 2) s₁.1 + (1 / 2 : ℝ) * w₁ ^ 2 ≤ 1 / 2 := by
    rw [hP₁, hw₁_eq]
    rw [show (1 / 2 : ℝ) * ħ * (β - 1) ^ 2 / (1 + ħ) ^ 2 +
        (1 / 2 : ℝ) * (-(1 + β * ħ) / (1 + ħ)) ^ 2 =
        (ħ * (β - 1) ^ 2 + (1 + β * ħ) ^ 2) / (2 * (1 + ħ) ^ 2) by field_simp [h1pos.ne']]
    rw [div_le_iff₀ (by positivity)]
    have hpos_d : 0 < (1 - β ^ 2) * ħ * (1 + ħ) := mul_pos (mul_pos (by nlinarith) hħ) h1pos
    linarith [show (1 + ħ) ^ 2 - (ħ * (β - 1) ^ 2 + (1 + β * ħ) ^ 2) =
      (1 - β ^ 2) * ħ * (1 + ħ) by ring]
  have hw₁_le : w₁ - α_max * dv₁ ≤ -Real.sqrt (1 - 2 * quadBarrier (ω ^ 2) s₁.1) := by
    have hle1 : w₁ - α_max * dv₁ ≤ -1 := by
      rw [hw₁_eq, hdv₁_eq, show -(1 + β * ħ) / (1 + ħ) - α_max * ((1 - β) * ħ / (1 + ħ)) =
        (-(1 + β * ħ) - α_max * ((1 - β) * ħ)) / (1 + ħ) by ring, div_le_iff₀ h1pos]
      nlinarith [mul_pos h1β hħ]
    have hS1 : Real.sqrt (1 - 2 * quadBarrier (ω ^ 2) s₁.1) ≤ 1 := by
      rw [Real.sqrt_le_left zero_le_one, one_pow, sub_le_self_iff]
      exact mul_nonneg zero_le_two (quadBarrier_nonneg (sq_nonneg ω) _)
    linarith
  have hv₁ : s₁.2 = -Real.sqrt (1 - (h ^ 2 * ω ^ 2) * (β - 1) ^ 2 / (1 + h ^ 2 * ω ^ 2) ^ 2) := by
    dsimp only [s₁]; rw [aSearch1DQuadStep_snd]
    change w₁ - aSearchAlpha (quadBarrier (ω ^ 2) s₁.1 + (1 / 2) * w₁ ^ 2)
      (-(w₁ * dv₁)) ((1 / 2) * dv₁ ^ 2) (1 / 2) 0 α_max * dv₁ = _
    have hw₁_le0 : w₁ ≤ 0 := by
      rw [hw₁_eq]; exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) h1pos.le
    rw [aSearch_vel_of_dv_pos hw₁_le0 (by rw [hdv₁_eq]; positivity) (by linarith) he₁,
      max_eq_right hw₁_le]
    congr 1; rw [hP₁]; dsimp only [ħ]; field_simp [h1pos.ne']
  exact ⟨hx₁, hx₁_neg, hv₁⟩

/-- A-search 4-step exact restitution for unit energy target `V = 1` (`E_target = 1 / 2`,
`α_min = 0`, `1 ≤ α_max`, `β ∈ (0, 1)`, `β * α_max < 1`, `main.tex:1813–1820`): for large `ħ`,
the collision resolves in 4 steps (`x₁, x₂, x₃ < 0 < x₄`) with
`v₁ = -√(1 - ħ (β - 1)^2 / (1 + ħ)^2) → -1`, `v₂ → -(β * α_max)`,
`v₃ → min (α_max * (1 - β * α_max)) 1` (recording the `α_max` factor erratum), and `v₄ → 1`. -/
theorem aSearch1D_unitEnergy_four_step {h β α_max : ℝ}
    (hh : 0 < h) (hβ0 : 0 < β) (hβ1 : β < 1) (hα1 : 1 ≤ α_max) (hβα : β * α_max < 1) :
    let step (ω : ℝ) := aSearch1DQuadStep (ω ^ 2) (h ^ 2 * ω ^ 2) h (1 / 2) 0 α_max
    (∀ ω : ℝ, 0 < ω → let s₁ := step ω (β * h) (-1)
      s₁.1 = (β - 1) * h / (1 + h ^ 2 * ω ^ 2) ∧ s₁.1 < 0 ∧
        s₁.2 = -Real.sqrt (1 - (h ^ 2 * ω ^ 2) * (β - 1) ^ 2 / (1 + h ^ 2 * ω ^ 2) ^ 2)) ∧
    (∀ᶠ ω in atTop,
      let s₁ := step ω (β * h) (-1); let s₂ := step ω s₁.1 s₁.2
      let s₃ := step ω s₂.1 s₂.2; let s₄ := step ω s₃.1 s₃.2
      s₁.1 < 0 ∧ s₂.1 < 0 ∧ s₃.1 < 0 ∧ 0 < s₄.1) ∧
    Tendsto (fun ω : ℝ ↦ (step ω (β * h) (-1)).2) atTop (𝓝 (-1)) ∧
    Tendsto (fun ω : ℝ ↦ let s₁ := step ω (β * h) (-1); (step ω s₁.1 s₁.2).2)
      atTop (𝓝 (-(β * α_max))) ∧
    Tendsto (fun ω : ℝ ↦ let s₁ := step ω (β * h) (-1); let s₂ := step ω s₁.1 s₁.2
      (step ω s₂.1 s₂.2).2) atTop (𝓝 (min (α_max * (1 - β * α_max)) 1)) ∧
    Tendsto (fun ω : ℝ ↦ let s₁ := step ω (β * h) (-1); let s₂ := step ω s₁.1 s₁.2
      let s₃ := step ω s₂.1 s₂.2; (step ω s₃.1 s₃.2).2) atTop (𝓝 1) := by
  intro step
  let s₁ (ω : ℝ) := step ω (β * h) (-1); let s₂ (ω : ℝ) := step ω (s₁ ω).1 (s₁ ω).2
  let s₃ (ω : ℝ) := step ω (s₂ ω).1 (s₂ ω).2; let s₄ (ω : ℝ) := step ω (s₃ ω).1 (s₃ ω).2
  have hβα_pos : 0 < β * α_max := mul_pos hβ0 (by linarith)
  have hbar := tendsto_hbar hh; have hev_pos : ∀ᶠ ω in atTop, (0 : ℝ) < ω := eventually_gt_atTop 0
  have hstep1 : ∀ ω : ℝ, 0 < ω → (s₁ ω).1 = (β - 1) * h / (1 + h ^ 2 * ω ^ 2) ∧ (s₁ ω).1 < 0 ∧
      (s₁ ω).2 = -Real.sqrt (1 - (h ^ 2 * ω ^ 2) * (β - 1) ^ 2 / (1 + h ^ 2 * ω ^ 2) ^ 2) :=
    fun ω hω ↦ aSearch_unitEnergy_step1 hh hβ0 hβ1 hα1 hω
  have hx₁_sc : Tendsto (fun ω : ℝ ↦ h * ω ^ 2 * (s₁ ω).1) atTop (𝓝 (β - 1)) := by
    refine (tendsto_lin_div_lin (c := 1) (a := β - 1) (b := 0) hbar).congr' ?_
    filter_upwards [hev_pos] with ω hω; rw [(hstep1 ω hω).1]; ring
  have hv₁_lim : Tendsto (fun ω : ℝ ↦ (s₁ ω).2) atTop (𝓝 (-1)) := by
    have hrad : Tendsto (fun ω : ℝ ↦ 1 - (h ^ 2 * ω ^ 2) * (β - 1) ^ 2 / (1 + h ^ 2 * ω ^ 2) ^ 2)
        atTop (𝓝 1) := by
      refine (tendsto_quad_div_quad (c := 1) (a := 1) (b := 2 - (β - 1) ^ 2) (d := 1) hbar).congr'
        ?_
      filter_upwards [hev_pos] with ω _; have h1ne : 1 + h ^ 2 * ω ^ 2 ≠ 0 := by positivity
      field_simp [h1ne]; ring
    have hS₁ : Tendsto (fun ω : ℝ ↦ -(s₁ ω).2) atTop (𝓝 1) := by
      refine (by simpa using hrad.sqrt : Tendsto (fun ω ↦ Real.sqrt _) _ _).congr' ?_
      filter_upwards [hev_pos] with ω hω; rw [(hstep1 ω hω).2.2]; ring
    simpa using hS₁.neg
  obtain ⟨hx₂_sc, hev_x₂⟩ :=
    aSearch_wall_next_x (α_max := α_max) hh (by norm_num : (-1 : ℝ) < 0) hx₁_sc hv₁_lim
  obtain ⟨_, hw₂_lim, he₂_lim, hS₂_lim⟩ := aSearch_wall_limits hh hev_x₂ hx₂_sc hv₁_lim
  have hdv₂_lim : Tendsto (fun ω : ℝ ↦
      h * (quadBarrierGrad (ω ^ 2) (s₁ ω).1 - quadBarrierGrad (ω ^ 2) (s₂ ω).1)) atTop (𝓝 β) := by
    have ht : Tendsto (fun ω : ℝ ↦ h * ω ^ 2 * (s₁ ω).1 - h * ω ^ 2 * (s₂ ω).1)
        atTop (𝓝 ((β - 1) - (-1))) := hx₁_sc.sub hx₂_sc
    rw [show (β - 1 : ℝ) - (-1) = β by ring] at ht
    refine ht.congr' ?_
    filter_upwards [hev_pos, hev_x₂] with ω hω hx₂
    rw [quadBarrierGrad_of_lt (hstep1 ω hω).2.1, quadBarrierGrad_of_lt hx₂]; ring
  have hv₂_lim : Tendsto (fun ω : ℝ ↦ (s₂ ω).2) atTop (𝓝 (-(β * α_max))) := by
    have hev_v₂ : ∀ᶠ ω in atTop, (s₂ ω).2 =
        max (((s₁ ω).2 - h * quadBarrierGrad (ω ^ 2) (s₂ ω).1) -
          α_max * (h * (quadBarrierGrad (ω ^ 2) (s₁ ω).1 - quadBarrierGrad (ω ^ 2) (s₂ ω).1)))
          (-Real.sqrt (1 - 2 * quadBarrier (ω ^ 2) (s₂ ω).1)) := by
      filter_upwards [hev_pos, hev_x₂, hdv₂_lim.eventually (eventually_gt_nhds hβ0),
        he₂_lim.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
        with ω hω hx₂ hdv he₂
      have hs₂_eq := aSearch_wall_x_div hx₂; have h1pos : 0 < 1 + h ^ 2 * ω ^ 2 := by positivity
      have hw₂_le : (s₁ ω).2 - h * quadBarrierGrad (ω ^ 2) (s₂ ω).1 ≤ 0 := by
        rw [quadBarrierGrad_of_lt hx₂]
        have hdv_id : h * (quadBarrierGrad (ω ^ 2) (s₁ ω).1 - quadBarrierGrad (ω ^ 2) (s₂ ω).1) =
            -(h ^ 2 * ω ^ 2) * ((s₁ ω).2 - h * ω ^ 2 * (s₁ ω).1) / (1 + h ^ 2 * ω ^ 2) := by
          rw [quadBarrierGrad_of_lt (hstep1 ω hω).2.1, quadBarrierGrad_of_lt hx₂, hs₂_eq]
          field_simp [h1pos.ne']; ring
        have hw_id : (s₁ ω).2 - h * (ω ^ 2 * (s₂ ω).1) =
            ((s₁ ω).2 - h * ω ^ 2 * (s₁ ω).1) / (1 + h ^ 2 * ω ^ 2) := by
          rw [hs₂_eq]; field_simp [h1pos.ne']; ring
        rw [hdv_id] at hdv; have hħ : 0 < h ^ 2 * ω ^ 2 := by positivity
        have hnum := (div_pos_iff_of_pos_right h1pos).mp hdv
        rw [hw_id]; exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) h1pos.le
      dsimp only [s₂, step]; rw [aSearch1DQuadStep_snd]
      exact aSearch_vel_of_dv_pos hw₂_le hdv (by linarith) he₂.le
    have hmax := (hw₂_lim.sub (hdv₂_lim.const_mul α_max)).max hS₂_lim.neg
    rw [show max ((0 : ℝ) - α_max * β) (-1) = -(β * α_max) by
      rw [zero_sub, max_eq_left (by linarith)]; ring] at hmax
    exact hmax.congr' (hev_v₂.mono fun _ h ↦ h.symm)
  obtain ⟨hx₃_sc, hev_x₃⟩ :=
    aSearch_wall_next_x (α_max := α_max) hh (by linarith : -(β * α_max) < 0) hx₂_sc hv₂_lim
  obtain ⟨_, hw₃_lim, he₃_lim, hS₃_lim⟩ := aSearch_wall_limits hh hev_x₃ hx₃_sc hv₂_lim
  have hndv₃_lim : Tendsto (fun ω : ℝ ↦
      -(h * (quadBarrierGrad (ω ^ 2) (s₂ ω).1 - quadBarrierGrad (ω ^ 2) (s₃ ω).1)))
      atTop (𝓝 (1 - β * α_max)) := by
    have ht : Tendsto (fun ω : ℝ ↦ -(h * ω ^ 2 * (s₂ ω).1 - h * ω ^ 2 * (s₃ ω).1))
        atTop (𝓝 (-((-1 : ℝ) - -(β * α_max)))) := (hx₂_sc.sub hx₃_sc).neg
    rw [show -((-1 : ℝ) - -(β * α_max)) = 1 - β * α_max by ring] at ht
    refine ht.congr' ?_
    filter_upwards [hev_x₂, hev_x₃] with ω hx₂ hx₃
    rw [quadBarrierGrad_of_lt hx₂, quadBarrierGrad_of_lt hx₃]; ring
  have hev_v₃ : ∀ᶠ ω in atTop, (s₃ ω).2 =
      min (((s₂ ω).2 - h * quadBarrierGrad (ω ^ 2) (s₃ ω).1) +
        α_max * (-(h * (quadBarrierGrad (ω ^ 2) (s₂ ω).1 - quadBarrierGrad (ω ^ 2) (s₃ ω).1))))
        (Real.sqrt (1 - 2 * quadBarrier (ω ^ 2) (s₃ ω).1)) := by
    filter_upwards [hev_pos, hev_x₂, hev_x₃,
      hndv₃_lim.eventually (eventually_gt_nhds (by linarith : (0 : ℝ) < 1 - β * α_max)),
      he₃_lim.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
      with ω hω hx₂ hx₃ hndv he₃
    have hs₃_eq := aSearch_wall_x_div hx₃; have h1pos : 0 < 1 + h ^ 2 * ω ^ 2 := by positivity
    have hw₃_ge : 0 ≤ (s₂ ω).2 - h * quadBarrierGrad (ω ^ 2) (s₃ ω).1 := by
      rw [quadBarrierGrad_of_lt hx₃]
      have hndv_id : -(h * (quadBarrierGrad (ω ^ 2) (s₂ ω).1 - quadBarrierGrad (ω ^ 2) (s₃ ω).1)) =
          (h ^ 2 * ω ^ 2) * ((s₂ ω).2 - h * ω ^ 2 * (s₂ ω).1) / (1 + h ^ 2 * ω ^ 2) := by
        rw [quadBarrierGrad_of_lt hx₂, quadBarrierGrad_of_lt hx₃, hs₃_eq]
        field_simp [h1pos.ne']; ring
      have hw_id : (s₂ ω).2 - h * (ω ^ 2 * (s₃ ω).1) =
          ((s₂ ω).2 - h * ω ^ 2 * (s₂ ω).1) / (1 + h ^ 2 * ω ^ 2) := by
        rw [hs₃_eq]; field_simp [h1pos.ne']; ring
      rw [hndv_id] at hndv; have hħ : 0 < h ^ 2 * ω ^ 2 := by positivity
      have hpos := (mul_pos_iff_of_pos_left hħ).mp ((div_pos_iff_of_pos_right h1pos).mp hndv)
      rw [hw_id]; exact div_nonneg hpos.le h1pos.le
    dsimp only [s₃, step]; rw [aSearch1DQuadStep_snd]
    set P₃ := quadBarrier (ω ^ 2) (s₃ ω).1
    set w₃ := (s₂ ω).2 - h * quadBarrierGrad (ω ^ 2) (s₃ ω).1
    set ndv₃ := -(h * (quadBarrierGrad (ω ^ 2) (s₂ ω).1 - quadBarrierGrad (ω ^ 2) (s₃ ω).1))
    have hconv := aSearch_vel_of_dv_neg (P := P₃) hw₃_ge hndv (by linarith : 0 ≤ α_max) he₃.le
    have hdv_eq : h * (quadBarrierGrad (ω ^ 2) (s₂ ω).1 - quadBarrierGrad (ω ^ 2) (s₃ ω).1) =
        -ndv₃ := by dsimp [ndv₃]; ring
    dsimp only; rw [hdv_eq]; exact hconv
  have hv₃_lim : Tendsto (fun ω : ℝ ↦ (s₃ ω).2) atTop (𝓝 (min (α_max * (1 - β * α_max)) 1)) := by
    have hmin := (hw₃_lim.add (hndv₃_lim.const_mul α_max)).min hS₃_lim
    rw [zero_add] at hmin; exact hmin.congr' (hev_v₃.mono fun _ h ↦ h.symm)
  have hv₃_lim_pos : 0 < min (α_max * (1 - β * α_max)) 1 :=
    lt_min (mul_pos (by linarith) (by linarith)) zero_lt_one
  have hev_x₄ : ∀ᶠ ω in atTop, 0 < (s₄ ω).1 := by
    have hinvħ : Tendsto (fun ω : ℝ ↦ (1 : ℝ) / (h ^ 2 * ω ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hbar
    have hdiv : Tendsto (fun ω : ℝ ↦ ((s₃ ω).1 + h * (s₃ ω).2) / h) atTop
        (𝓝 (min (α_max * (1 - β * α_max)) 1)) := by
      have ht : Tendsto (fun ω : ℝ ↦ h * ω ^ 2 * (s₃ ω).1 * (1 / (h ^ 2 * ω ^ 2)) + (s₃ ω).2)
          atTop (𝓝 (-(β * α_max) * 0 + min (α_max * (1 - β * α_max)) 1)) :=
        (hx₃_sc.mul hinvħ).add hv₃_lim
      rw [mul_zero, zero_add] at ht
      refine ht.congr' ?_
      filter_upwards [hev_pos] with ω hω; field_simp [hh.ne', hω.ne']
    filter_upwards [hdiv.eventually (eventually_gt_nhds hv₃_lim_pos)] with ω hrhs
    have hrhs_pos : 0 < (s₃ ω).1 + h * (s₃ ω).2 := (div_pos_iff_of_pos_right hh).mp hrhs
    dsimp only [s₄, step]
    rw [aSearch1DQuadStep_fst, ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hrhs_pos.le h).elim]
    exact hrhs_pos
  have hv₄_lim : Tendsto (fun ω : ℝ ↦ (s₄ ω).2) atTop (𝓝 1) := by
    have hndv₄_lim : Tendsto (fun ω : ℝ ↦
        -(h * (quadBarrierGrad (ω ^ 2) (s₃ ω).1 - quadBarrierGrad (ω ^ 2) (s₄ ω).1)))
        atTop (𝓝 (β * α_max)) := by
      have ht : Tendsto (fun ω : ℝ ↦ -(h * ω ^ 2 * (s₃ ω).1))
          atTop (𝓝 (-(-(β * α_max)))) := hx₃_sc.neg
      rw [neg_neg] at ht
      refine ht.congr' ?_
      filter_upwards [hev_x₃, hev_x₄] with ω hx₃ hx₄
      rw [quadBarrierGrad_of_lt hx₃, quadBarrierGrad_of_ge hx₄.le]; ring
    have hev_v₄ : ∀ᶠ ω in atTop, (s₄ ω).2 = min ((s₃ ω).2 + α_max *
        (-(h * (quadBarrierGrad (ω ^ 2) (s₃ ω).1 - quadBarrierGrad (ω ^ 2) (s₄ ω).1)))) 1 := by
      filter_upwards [hev_x₄, hev_v₃, hv₃_lim.eventually (eventually_gt_nhds hv₃_lim_pos),
        hndv₄_lim.eventually (eventually_gt_nhds hβα_pos)] with ω hx₄ hv₃_eq hv₃_pos hndv
      have hS₃_le1 : Real.sqrt (1 - 2 * quadBarrier (ω ^ 2) (s₃ ω).1) ≤ 1 := by
        rw [Real.sqrt_le_left zero_le_one, one_pow, sub_le_self_iff]
        exact mul_nonneg zero_le_two (quadBarrier_nonneg (sq_nonneg ω) _)
      have hv₃_le1 : (s₃ ω).2 ≤ 1 := by rw [hv₃_eq]; exact le_trans (min_le_right _ _) hS₃_le1
      have he₄ : (0 : ℝ) + (1 / 2 : ℝ) * (s₃ ω).2 ^ 2 ≤ 1 / 2 := by nlinarith
      have hP₄ : quadBarrier (ω ^ 2) (s₄ ω).1 = 0 := quadBarrier_of_ge hx₄.le
      have hG₄ : quadBarrierGrad (ω ^ 2) (s₄ ω).1 = 0 := quadBarrierGrad_of_ge hx₄.le
      dsimp only [s₄, step]; rw [aSearch1DQuadStep_snd]
      set ndv₄ := -(h * (quadBarrierGrad (ω ^ 2) (s₃ ω).1 - quadBarrierGrad (ω ^ 2) (s₄ ω).1))
      have hconv := aSearch_vel_of_dv_neg (P := 0) hv₃_pos.le hndv (by linarith : 0 ≤ α_max) he₄
      have hdv_eq : h * (quadBarrierGrad (ω ^ 2) (s₃ ω).1 - quadBarrierGrad (ω ^ 2) (s₄ ω).1) =
          -ndv₄ := by dsimp [ndv₄]; ring
      dsimp only; rw [hdv_eq, hP₄, hG₄]; simpa using hconv
    have hmin := (hv₃_lim.add (hndv₄_lim.const_mul α_max)).min (tendsto_const_nhds (x := (1 : ℝ)))
    have hval : min (min (α_max * (1 - β * α_max)) 1 + α_max * (β * α_max)) 1 = 1 := by
      refine min_eq_right ?_
      rcases le_total (α_max * (1 - β * α_max)) 1 with hle | hge
      · rw [min_eq_left hle]; nlinarith
      · rw [min_eq_right hge]
        have : 0 ≤ α_max * (β * α_max) := by positivity
        linarith
    rw [hval] at hmin; exact hmin.congr' (hev_v₄.mono fun _ h ↦ h.symm)
  refine ⟨hstep1, ?_, hv₁_lim, hv₂_lim, hv₃_lim, hv₄_lim⟩
  filter_upwards [hev_pos, hev_x₂, hev_x₃, hev_x₄] with ω hω hx₂ hx₃ hx₄
  exact ⟨(hstep1 ω hω).2.1, hx₂, hx₃, hx₄⟩

/-- Large-`ħ` limiting A-search scalar velocity step (`main.tex:1818–1826`) for assumed speed
target `V` (`E_target = V^2 / 2`) from expansion velocity `vExp`. -/
def aSearchLimVelStep (V α_min α_max vExp : ℝ) : ℝ :=
  aSearchAlpha 0 0 ((1 / 2 : ℝ) * vExp ^ 2) (V ^ 2 / 2) α_min α_max * vExp

lemma aSearchLimVelStep_apply (V α_min α_max vExp : ℝ) : aSearchLimVelStep V α_min α_max vExp =
    aSearchAlpha 0 0 ((1 / 2 : ℝ) * vExp ^ 2) (V ^ 2 / 2) α_min α_max * vExp := by
  rw [aSearchLimVelStep]

private lemma aSearchAlpha_zero_zero {c E α_max : ℝ}
    (hc : 0 < c) (hE : 0 ≤ E) (hα : 0 ≤ α_max) (hmax : α_max ^ 2 ≤ E / c) :
    aSearchAlpha 0 0 c E 0 α_max = α_max := by
  rw [aSearchAlpha_def]; dsimp only
  have hdisc : 0 ≤ (0 : ℝ) ^ 2 - 4 * c * (0 - E) := by nlinarith
  rw [ite_eq_left_iff.mpr fun h ↦ (h hc).elim, ite_eq_left_iff.mpr fun h ↦ (h hdisc).elim]
  set d := Real.sqrt ((0 : ℝ) ^ 2 - 4 * c * (0 - E))
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hle : |(-0 + d) / (2 * c) - 1| ≤ |(-0 - d) / (2 * c) - 1| := by
    rw [← sq_le_sq]; have : 0 ≤ (4 * d) / (2 * c) := by positivity
    have hid : ((-0 - d) / (2 * c) - 1) ^ 2 - ((-0 + d) / (2 * c) - 1) ^ 2 = (4 * d) / (2 * c) := by
      field_simp [hc.ne']; ring
    linarith
  rw [ite_eq_left_iff.mpr fun h ↦ (h hle).elim, max_eq_right (le_min hα (by positivity))]
  refine min_eq_left ?_; rw [le_div_iff₀ (by positivity)]
  have hsq : (α_max * (2 * c)) ^ 2 ≤ d ^ 2 := by
    rw [Real.sq_sqrt hdisc]; have := (le_div_iff₀ hc).mp hmax; nlinarith
  nlinarith

/-- Erratum counterexample (`main.tex:1821–1826`): for `V = 2`, `α_min = 0`, `α_max = 3 / 2`,
and `β = 4 / 5`, the limiting A-search velocity sequence satisfies `v₂ = -6 / 5`,
`v₃ = -3 / 10` (both `< 0`, so the particle remains inside the wall at step 3, and unequal to
the paper's `max (1 + v₂) (-V) = -1 / 5`), and `v₄ ≠ 1`. -/
theorem not_aSearch_overshoot_restitution :
    let V : ℝ := 2; let α_max : ℝ := 3 / 2; let β : ℝ := 4 / 5
    let v₂ := aSearchLimVelStep V 0 α_max (-β)
    let v₃ := aSearchLimVelStep V 0 α_max (1 + v₂)
    let v₄ := aSearchLimVelStep V 0 α_max (-v₃)
    v₂ = -(6 / 5) ∧ v₃ = -(3 / 10) ∧ v₃ < 0 ∧ v₃ ≠ max (1 + v₂) (-V) ∧ v₄ ≠ 1 := by
  intro V α_max β v₂ v₃ v₄
  have hv₂ : v₂ = -(6 / 5) := by
    dsimp only [v₂, V, α_max, β]; rw [aSearchLimVelStep_apply,
      aSearchAlpha_zero_zero (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num
  have hv₃ : v₃ = -(3 / 10) := by
    dsimp only [v₃, V, α_max]; rw [hv₂, aSearchLimVelStep_apply,
      aSearchAlpha_zero_zero (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num
  have hv₄ : v₄ = 9 / 20 := by
    dsimp only [v₄, V, α_max]; rw [hv₃, aSearchLimVelStep_apply,
      aSearchAlpha_zero_zero (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num
  exact ⟨hv₂, hv₃, by norm_num [hv₃], by rw [hv₂, hv₃]; norm_num, by norm_num [hv₄]⟩

end Papers.arxiv_2602_08094
