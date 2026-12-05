module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Domoshnitsky, Oleg Kupervasser,
   Anatoly Polonsky, "Integro-differential equations in angular stabilization of drone motion by
   distributed feedback control", arXiv:2607.18251 (v1), https://arxiv.org/abs/2607.18251.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_18251/README.md.
-/

public import Papers.arxiv_2607_18251.Defs
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Stability Zones for Distributed Exponential-Kernel Feedback Systems

Formalization of Section 4 of Domoshnitsky, Kupervasser, and Polonsky, *"Integro-differential
equations in angular stabilization of drone motion by distributed feedback control"*
(`arXiv:2607.18251v1`), analyzing exponential stability and Routh–Hurwitz stability zones for the
second-order equation `x'' + γ₁ x' + γ₂ x = 0` under single- and two-kernel distributed feedback.

## Main declarations

- `Papers.arxiv_2607_18251.system41Matrix`,
  `Papers.arxiv_2607_18251.isHurwitzStable_system41Matrix_iff`: companion matrix and necessary and
  sufficient stability condition `0 < γ₁ ∧ 0 < γ₂` for the unforced second-order equation.
- `Papers.arxiv_2607_18251.isHurwitzStable_system44Matrix_iff_of_pos_neg`,
  `Papers.arxiv_2607_18251.exists_isHurwitzStable_system44Matrix_of_pos_neg`,
  `Papers.arxiv_2607_18251.not_isHurwitzStable_system49Matrix_of_pos_neg`: Case I
  (`γ₁ > 0, γ₂ < 0`) stability zone, existence of a position-feedback stabilizer, and instability
  of derivative feedback.
- `Papers.arxiv_2607_18251.exists_isHurwitzStable_system44Matrix_iff_of_neg_pos`,
  `Papers.arxiv_2607_18251.exists_isHurwitzStable_system49Matrix_of_neg_pos`: Case II
  (`γ₁ < 0, γ₂ > 0`) sharp stabilizability threshold `γ₁ ^ 2 < γ₂` for position feedback and
  universal stabilizability via derivative feedback.
- `Papers.arxiv_2607_18251.caseIII_alpha_zone`,
  `Papers.arxiv_2607_18251.caseIII_beta_transform_stable`,
  `Papers.arxiv_2607_18251.exists_isHurwitzStable_system411Matrix_of_neg_neg`,
  `Papers.arxiv_2607_18251.not_isHurwitzStable_caseIIIc_of_neg`: Case III (`γ₁ < 0, γ₂ < 0`)
  two-kernel position-feedback stabilization and instability of two-kernel derivative feedback.

## Source correspondence

- Baseline system (4.1)–(4.2): `drone_stability.tex`, lines 657–666.
- Case I (`γ₁ > 0, γ₂ < 0`): inequalities (4.5)–(4.6), Theorem 4.1, Example 4.1, and Theorem 4.2
  (`drone_stability.tex`, lines 671–816).
- Case II (`γ₁ < 0, γ₂ > 0`): repaired Theorem 4.3 / Example 4.2, Theorem 4.4, and Example 4.3
  (`drone_stability.tex`, lines 818–924).
- Case III (`γ₁ < 0, γ₂ < 0`): system (4.11)–(4.12), Lemma 4.1, repaired Lemma 4.2, Example 4.4,
  and Case III(c) system (4.15) (`drone_stability.tex`, lines 926–1128).

## Formalization Notes

- Section 4.1 (`drone_stability.tex`, lines 756–770): in Example 4.1 (`γ₁ = 2, γ₂ = -4, α = 5,
  β = -25`), the characteristic polynomial of system (4.4) is `λ³ + 7λ² + 6λ + 5` (since
  `α γ₁ + γ₂ = 6`), printed as `λ³ + 7λ² + λ + 5` in the source text.
- Section 4.2 (`drone_stability.tex`, lines 825–840): Theorem 4.3 states that system (4.9) cannot
  be stable for `γ₁ < 0, γ₂ > 0, α > 0` (contradicting Theorem 4.4 at line 859), whereas Example
  4.2 tests system (4.4) at `γ₁ = -4, γ₂ = 2`. Here
  `exists_isHurwitzStable_system44Matrix_iff_of_neg_pos` proves the exact sharp condition
  `γ₁ ^ 2 < γ₂` for system (4.4).
- Section 4.3 (`drone_stability.tex`, lines 1035–1038): the inverse transformation matrix in
  equation (4.13) is printed transposed; `caseIII_beta_transform_stable` uses the exact inverse
  of equation (4.15).
- Section 4.3 (`drone_stability.tex`, lines 1114–1126): the constant term of the characteristic
  polynomial of system (4.15) is `α₁ α₂ γ₂` (printed as `α₁ α₂ γ₁`); since `γ₂ < 0` in Case III,
  positivity still fails for `α₁, α₂ > 0`.
-/

public section

namespace Papers.arxiv_2607_18251

open Matrix Polynomial

/-! ### 0. Baseline Second-Order Homogeneous Equation -/

/-- `2 × 2` companion matrix for the baseline second-order homogeneous linear equation
`x'' + γ₁ x' + γ₂ x = 0`, in state `(x, x')`. -/
@[expose] def system41Matrix (γ₁ γ₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 1 => 1
    | 1, 0 => -γ₂
    | 1, 1 => -γ₁
    | _, _ => 0

theorem system41Matrix_def (γ₁ γ₂ : ℝ) :
    system41Matrix γ₁ γ₂ =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 1 => 1
        | 1, 0 => -γ₂
        | 1, 1 => -γ₁
        | _, _ => 0 :=
  rfl

@[simp]
theorem system41Matrix_apply (γ₁ γ₂ : ℝ) (i j : Fin 2) :
    system41Matrix γ₁ γ₂ i j =
      match i, j with
      | 0, 1 => 1
      | 1, 0 => -γ₂
      | 1, 1 => -γ₁
      | _, _ => 0 :=
  rfl

/-- Trace of `system41Matrix γ₁ γ₂` equals `-γ₁`. -/
theorem trace_system41Matrix (γ₁ γ₂ : ℝ) : (system41Matrix γ₁ γ₂).trace = -γ₁ := by
  simp [Matrix.trace, Fin.sum_univ_two]

/-- Determinant of `system41Matrix γ₁ γ₂` equals `γ₂`. -/
theorem det_system41Matrix (γ₁ γ₂ : ℝ) : (system41Matrix γ₁ γ₂).det = γ₂ := by
  simp [Matrix.det_fin_two]

/-- The unforced second-order companion matrix `system41Matrix γ₁ γ₂` is Hurwitz stable if and
only if `0 < γ₁` and `0 < γ₂`. -/
theorem isHurwitzStable_system41Matrix_iff (γ₁ γ₂ : ℝ) :
    (system41Matrix γ₁ γ₂).IsHurwitzStable ↔ 0 < γ₁ ∧ 0 < γ₂ := by
  rw [Matrix.isHurwitzStable_fin_two_iff, trace_system41Matrix, det_system41Matrix]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, h2⟩

/-- The unforced second-order system `x'' + γ₁ x' + γ₂ x = 0` is globally exponentially stable if
and only if `0 < γ₁` and `0 < γ₂`. -/
theorem isGloballyExpStable_system41Matrix_iff (γ₁ γ₂ : ℝ) :
    IsGloballyExpStable (system41Matrix γ₁ γ₂) ↔ 0 < γ₁ ∧ 0 < γ₂ :=
  (isGloballyExpStable_iff_isHurwitzStable _).trans (isHurwitzStable_system41Matrix_iff γ₁ γ₂)

/-! ### 1. Case I (`γ₁ > 0`, `γ₂ < 0`) -/

/-- Stability zone characterization for `system44Matrix γ₁ γ₂ α β` when `0 < γ₁` and `γ₂ < 0`:
Hurwitz stability holds if and only if `-γ₂ / γ₁ < α` and `β` lies strictly between the parabola
`-γ₁ * α ^ 2 - γ₁ ^ 2 * α - γ₁ * γ₂` and the line `γ₂ * α`. -/
theorem isHurwitzStable_system44Matrix_iff_of_pos_neg {γ₁ γ₂ α β : ℝ}
    (hγ₁ : 0 < γ₁) (hγ₂ : γ₂ < 0) :
    (system44Matrix γ₁ γ₂ α β).IsHurwitzStable ↔
      -γ₂ / γ₁ < α ∧ -γ₁ * α ^ 2 - γ₁ ^ 2 * α - γ₁ * γ₂ < β ∧ β < γ₂ * α := by
  rw [isHurwitzStable_system44Matrix_iff]
  constructor
  · rintro ⟨_, h2, h3, h4⟩
    have hα : -γ₂ / γ₁ < α := (div_lt_iff₀ hγ₁).mpr (by linarith)
    refine ⟨hα, ?_, by linarith⟩
    have hexp : (γ₁ + α) * (α * γ₁ + γ₂) =
        γ₁ * α ^ 2 + γ₁ ^ 2 * α + γ₁ * γ₂ + α * γ₂ := by ring
    linarith
  · rintro ⟨hα, hβ_lo, hβ_hi⟩
    have hα_pos : 0 < α := by
      have hdiv : 0 < -γ₂ / γ₁ := div_pos (neg_pos.mpr hγ₂) hγ₁
      linarith
    have h2 : 0 < α * γ₁ + γ₂ := by
      have := (div_lt_iff₀ hγ₁).mp hα
      linarith
    have hexp : (γ₁ + α) * (α * γ₁ + γ₂) =
        γ₁ * α ^ 2 + γ₁ ^ 2 * α + γ₁ * γ₂ + α * γ₂ := by ring
    exact ⟨by linarith, h2, by linarith, by linarith⟩

/-- The boundary parabola `β = -γ₁ * α ^ 2 - γ₁ ^ 2 * α - γ₁ * γ₂` and boundary line
`β = γ₂ * α` intersect precisely at `(-γ₁, -γ₁ * γ₂)` and `(-γ₂ / γ₁, -(γ₂ ^ 2) / γ₁)`. -/
theorem system44_boundary_intersections {γ₁ γ₂ : ℝ} (hγ₁ : γ₁ ≠ 0) :
    (-γ₁ * (-γ₁) ^ 2 - γ₁ ^ 2 * (-γ₁) - γ₁ * γ₂ = -γ₁ * γ₂ ∧ γ₂ * (-γ₁) = -γ₁ * γ₂) ∧
    (-γ₁ * (-γ₂ / γ₁) ^ 2 - γ₁ ^ 2 * (-γ₂ / γ₁) - γ₁ * γ₂ = -(γ₂ ^ 2) / γ₁ ∧
      γ₂ * (-γ₂ / γ₁) = -(γ₂ ^ 2) / γ₁) ∧
    ∀ α : ℝ, -γ₁ * α ^ 2 - γ₁ ^ 2 * α - γ₁ * γ₂ = γ₂ * α ↔ α = -γ₁ ∨ α = -γ₂ / γ₁ := by
  refine ⟨⟨by ring, by ring⟩, ⟨?_, by ring⟩, fun α ↦ ?_⟩
  · field_simp
    ring
  · have hfac :
        γ₂ * α - (-γ₁ * α ^ 2 - γ₁ ^ 2 * α - γ₁ * γ₂) = (α + γ₁) * (γ₁ * α + γ₂) := by
      ring
    constructor
    · intro heq
      have hprod : (α + γ₁) * (γ₁ * α + γ₂) = 0 := by linarith
      rcases mul_eq_zero.mp hprod with h1 | h2
      · left
        linarith
      · right
        apply eq_div_of_mul_eq hγ₁
        linarith
    · rintro (rfl | rfl)
      · ring
      · field_simp
        ring

/-- For every `γ₁ > 0` and `γ₂ < 0`, there exist distributed position-feedback parameters `α, β`
such that `system44Matrix γ₁ γ₂ α β` is Hurwitz stable and globally exponentially stable. -/
theorem exists_isHurwitzStable_system44Matrix_of_pos_neg {γ₁ γ₂ : ℝ}
    (hγ₁ : 0 < γ₁) (hγ₂ : γ₂ < 0) :
    ∃ α β : ℝ, (system44Matrix γ₁ γ₂ α β).IsHurwitzStable ∧
      IsGloballyExpStable (system44Matrix γ₁ γ₂ α β) := by
  let α : ℝ := -γ₂ / γ₁ + 1
  let lo : ℝ := -γ₁ * α ^ 2 - γ₁ ^ 2 * α - γ₁ * γ₂
  let hi : ℝ := γ₂ * α
  let β : ℝ := (lo + hi) / 2
  have hα : -γ₂ / γ₁ < α := by simp [α]
  have hα_pos : 0 < α := by
    have : 0 < -γ₂ / γ₁ := div_pos (neg_pos.mpr hγ₂) hγ₁
    linarith [show α = -γ₂ / γ₁ + 1 from rfl]
  have hgap : 0 < hi - lo := by
    have hfac : hi - lo = (α + γ₁) * (γ₁ * α + γ₂) := by simp [lo, hi]; ring
    have hlin : γ₁ * α + γ₂ = γ₁ := by
      simp only [α]
      field_simp
      ring
    rw [hfac, hlin]
    exact mul_pos (by linarith) hγ₁
  have hstab : (system44Matrix γ₁ γ₂ α β).IsHurwitzStable := by
    rw [isHurwitzStable_system44Matrix_iff_of_pos_neg hγ₁ hγ₂]
    refine ⟨hα, ?_, ?_⟩ <;> dsimp only [β, lo, hi] at * <;> linarith
  exact ⟨α, β, hstab, isGloballyExpStable_of_isHurwitzStable hstab⟩

/-- Characteristic polynomial of `system44Matrix 2 (-4) 5 (-25)` equals
`λ³ + 7λ² + 6λ + 5`. -/
theorem example42_charpoly :
    (system44Matrix 2 (-4) 5 (-25)).charpoly = X ^ 3 + C 7 * X ^ 2 + C 6 * X + C 5 := by
  rw [charpoly_system44Matrix]
  norm_num

/-- Concrete stabilization witness for `γ₁ = 2`, `γ₂ = -4`, `α = 5`, `β = -25`. -/
theorem example42_system44Matrix_stable :
    (system44Matrix 2 (-4) 5 (-25)).IsHurwitzStable ∧
      IsGloballyExpStable (system44Matrix 2 (-4) 5 (-25)) := by
  have hstab : (system44Matrix 2 (-4) 5 (-25)).IsHurwitzStable := by
    rw [isHurwitzStable_system44Matrix_iff_of_pos_neg (by norm_num) (by norm_num)]
    norm_num
  exact ⟨hstab, isGloballyExpStable_of_isHurwitzStable hstab⟩

/-- When `0 < α`, `0 < γ₁`, and `γ₂ < 0`, single-kernel derivative feedback (`system49Matrix`)
cannot be Hurwitz stable because `α * γ₂ < 0`. -/
theorem not_isHurwitzStable_system49Matrix_of_pos_neg {γ₁ γ₂ α β : ℝ}
    (hα : 0 < α) (hγ₁ : 0 < γ₁) (hγ₂ : γ₂ < 0) :
    ¬ (system49Matrix γ₁ γ₂ α β).IsHurwitzStable := by
  rw [isHurwitzStable_system49Matrix_iff]
  rintro ⟨_, _, h3, _⟩
  have hlt : α * γ₂ < γ₁ + α :=
    (mul_neg_of_pos_of_neg hα hγ₂).trans (add_pos hγ₁ hα)
  linarith [mul_neg_of_pos_of_neg hα hγ₂]

/-- When `0 < α`, `0 < γ₁`, and `γ₂ < 0`, single-kernel derivative feedback (`system49Matrix`)
is never globally exponentially stable. -/
theorem not_isGloballyExpStable_system49Matrix_of_pos_neg {γ₁ γ₂ α β : ℝ}
    (hα : 0 < α) (hγ₁ : 0 < γ₁) (hγ₂ : γ₂ < 0) :
    ¬ IsGloballyExpStable (system49Matrix γ₁ γ₂ α β) := fun hstab ↦
  not_isHurwitzStable_system49Matrix_of_pos_neg hα hγ₁ hγ₂
    (isHurwitzStable_of_isGloballyExpStable hstab)

/-! ### 2. Case II (`γ₁ < 0`, `γ₂ > 0`) -/

/-- Exact sharp stabilizability characterization for `system44Matrix γ₁ γ₂ α β` when `γ₁ < 0`
and `0 < γ₂`: there exist parameters `α, β` making `system44Matrix γ₁ γ₂ α β` Hurwitz stable if
and only if `γ₁ ^ 2 < γ₂`. -/
theorem exists_isHurwitzStable_system44Matrix_iff_of_neg_pos {γ₁ γ₂ : ℝ}
    (hγ₁ : γ₁ < 0) (hγ₂ : 0 < γ₂) :
    (∃ α β : ℝ, (system44Matrix γ₁ γ₂ α β).IsHurwitzStable) ↔ γ₁ ^ 2 < γ₂ := by
  constructor
  · rintro ⟨α, β, hstab⟩
    rw [isHurwitzStable_system44Matrix_iff] at hstab
    obtain ⟨h1, h2, _, _⟩ := hstab
    have hneg : 0 < -γ₁ := neg_pos.mpr hγ₁
    have hid : (-γ₁) * (γ₁ + α) + (α * γ₁ + γ₂) = γ₂ - γ₁ ^ 2 := by ring
    nlinarith [hγ₂]
  · intro hsq
    have hneg : 0 < -γ₁ := neg_pos.mpr hγ₁
    have hdiv_pos : 0 < γ₂ / (-γ₁) := div_pos hγ₂ hneg
    have hlt : -γ₁ < γ₂ / (-γ₁) := (lt_div_iff₀ hneg).mpr (by nlinarith)
    let α : ℝ := (-γ₁ + γ₂ / (-γ₁)) / 2
    have h1 : 0 < γ₁ + α := by dsimp only [α]; linarith [hdiv_pos]
    have h2 : 0 < α * γ₁ + γ₂ := by
      have hα_lt : α < γ₂ / (-γ₁) := by dsimp only [α]; linarith
      have hmul : α * (-γ₁) < γ₂ := (lt_div_iff₀ hneg).mp hα_lt
      linarith
    have hprod : 0 < (γ₁ + α) * (α * γ₁ + γ₂) := mul_pos h1 h2
    let β : ℝ := α * γ₂ - (γ₁ + α) * (α * γ₁ + γ₂) / 2
    refine ⟨α, β, ?_⟩
    rw [isHurwitzStable_system44Matrix_iff]
    refine ⟨h1, h2, ?_, ?_⟩ <;> dsimp only [β] <;> linarith

/-- When `γ₁ < 0`, `0 < γ₂`, and `γ₂ ≤ γ₁ ^ 2`, `system44Matrix γ₁ γ₂ α β` is never Hurwitz
stable for any `α, β : ℝ`. -/
theorem not_isHurwitzStable_system44Matrix_of_neg_pos_of_le_sq {γ₁ γ₂ : ℝ}
    (hγ₁ : γ₁ < 0) (hγ₂ : 0 < γ₂) (hle : γ₂ ≤ γ₁ ^ 2) (α β : ℝ) :
    ¬ (system44Matrix γ₁ γ₂ α β).IsHurwitzStable := fun hstab ↦
  not_lt_of_ge hle ((exists_isHurwitzStable_system44Matrix_iff_of_neg_pos hγ₁ hγ₂).mp ⟨α, β, hstab⟩)

/-- For `γ₁ = -4` and `γ₂ = 2` (where `2 ≤ (-4) ^ 2`), `system44Matrix (-4) 2 α β` is not
Hurwitz stable for any `α, β : ℝ`. -/
theorem example43_system44Matrix_not_stable (α β : ℝ) :
    ¬ (system44Matrix (-4) 2 α β).IsHurwitzStable :=
  not_isHurwitzStable_system44Matrix_of_neg_pos_of_le_sq
    (by norm_num) (by norm_num) (by norm_num) α β

/-- Sufficient stability zone for `system49Matrix γ₁ γ₂ α β` when `γ₁ < 0` and `0 < γ₂`:
`-γ₁ < α` and `β < (γ₁ * α ^ 2 + γ₁ ^ 2 * α + γ₁ * γ₂) / (α + γ₁)`. -/
theorem isHurwitzStable_system49Matrix_of_neg_pos_zone {γ₁ γ₂ α β : ℝ}
    (hγ₁ : γ₁ < 0) (hγ₂ : 0 < γ₂) (hα : -γ₁ < α)
    (hβ : β < (γ₁ * α ^ 2 + γ₁ ^ 2 * α + γ₁ * γ₂) / (α + γ₁)) :
    (system49Matrix γ₁ γ₂ α β).IsHurwitzStable := by
  have hsum : 0 < α + γ₁ := by linarith
  have hα_pos : 0 < α := by linarith
  have h3 : 0 < α * γ₂ := mul_pos hα_pos hγ₂
  have hdiv_pos : 0 < α * γ₂ / (α + γ₁) := div_pos h3 hsum
  have hid :
      α * γ₁ + γ₂ - (γ₁ * α ^ 2 + γ₁ ^ 2 * α + γ₁ * γ₂) / (α + γ₁) =
        α * γ₂ / (α + γ₁) := by
    field_simp [hsum.ne']
    ring
  have h2 : 0 < α * γ₁ + γ₂ - β := by linarith
  have h4 : α * γ₂ < (γ₁ + α) * (α * γ₁ + γ₂ - β) := by
    have hmul : α * γ₂ < (α + γ₁) * (α * γ₁ + γ₂ - β) := by
      have htmp : (α + γ₁) * (α * γ₂ / (α + γ₁)) < (α + γ₁) * (α * γ₁ + γ₂ - β) :=
        mul_lt_mul_of_pos_left (by linarith) hsum
      rwa [mul_div_cancel₀ _ hsum.ne'] at htmp
    linarith
  rw [isHurwitzStable_system49Matrix_iff]
  exact ⟨by linarith, h2, h3, h4⟩

/-- For every `γ₁ < 0` and `0 < γ₂`, there exist distributed derivative-feedback parameters `α, β`
such that `system49Matrix γ₁ γ₂ α β` is Hurwitz stable and globally exponentially stable. -/
theorem exists_isHurwitzStable_system49Matrix_of_neg_pos {γ₁ γ₂ : ℝ}
    (hγ₁ : γ₁ < 0) (hγ₂ : 0 < γ₂) :
    ∃ α β : ℝ, (system49Matrix γ₁ γ₂ α β).IsHurwitzStable ∧
      IsGloballyExpStable (system49Matrix γ₁ γ₂ α β) := by
  let α : ℝ := -γ₁ + 1
  let β : ℝ := (γ₁ * α ^ 2 + γ₁ ^ 2 * α + γ₁ * γ₂) / (α + γ₁) - 1
  have hstab : (system49Matrix γ₁ γ₂ α β).IsHurwitzStable :=
    isHurwitzStable_system49Matrix_of_neg_pos_zone hγ₁ hγ₂ (by dsimp only [α]; linarith)
      (by dsimp only [β]; linarith)
  exact ⟨α, β, hstab, isGloballyExpStable_of_isHurwitzStable hstab⟩

/-- Characteristic polynomial of `system49Matrix (-2) 4 5 (-15)` equals
`λ³ + 3λ² + 9λ + 20`. -/
theorem example47_charpoly :
    (system49Matrix (-2) 4 5 (-15)).charpoly = X ^ 3 + C 3 * X ^ 2 + C 9 * X + C 20 := by
  rw [charpoly_system49Matrix]
  norm_num

/-- Concrete stabilization witness for `γ₁ = -2`, `γ₂ = 4`, `α = 5`, `β = -15`. -/
theorem example47_system49Matrix_stable :
    (system49Matrix (-2) 4 5 (-15)).IsHurwitzStable ∧
      IsGloballyExpStable (system49Matrix (-2) 4 5 (-15)) := by
  have hstab : (system49Matrix (-2) 4 5 (-15)).IsHurwitzStable :=
    isHurwitzStable_system49Matrix_of_neg_pos_zone (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  exact ⟨hstab, isGloballyExpStable_of_isHurwitzStable hstab⟩

/-! ### 3. Case III (`γ₁ < 0`, `γ₂ < 0`) -/

/-- Sufficient decay-rate region for the leading two quartic Routh–Hurwitz inequalities when
`γ₁ < 0` and `γ₂ < 0`: if `-γ₁ < α₂` and `(-γ₁ * α₂ - γ₂) / (γ₁ + α₂) < α₁`, then `0 < α₁`,
`0 < α₂`, `0 < γ₁ + α₁ + α₂`, and `0 < α₁ * γ₁ + α₂ * γ₁ + α₁ * α₂ + γ₂`. -/
theorem caseIII_alpha_zone {γ₁ γ₂ α₁ α₂ : ℝ}
    (hγ₁ : γ₁ < 0) (hγ₂ : γ₂ < 0)
    (hα₂ : -γ₁ < α₂) (hα₁ : (-γ₁ * α₂ - γ₂) / (γ₁ + α₂) < α₁) :
    0 < α₁ ∧ 0 < α₂ ∧ 0 < γ₁ + α₁ + α₂ ∧
      0 < α₁ * γ₁ + α₂ * γ₁ + α₁ * α₂ + γ₂ := by
  have hα₂_pos : 0 < α₂ := by linarith
  have hsum : 0 < γ₁ + α₂ := by linarith
  have hnum : 0 < -γ₁ * α₂ - γ₂ := by nlinarith
  have hα₁_pos : 0 < α₁ := (div_pos hnum hsum).trans hα₁
  have hB : 0 < α₁ * γ₁ + α₂ * γ₁ + α₁ * α₂ + γ₂ := by
    have hmul : -γ₁ * α₂ - γ₂ < α₁ * (γ₁ + α₂) := (div_lt_iff₀ hsum).mp hα₁
    linarith
  exact ⟨hα₁_pos, hα₂_pos, by linarith, hB⟩

/-- Exact inverse linear transformation mapping `(u₁, v₁)` to `(β₁, β₂)` so that
`C - β₂ - β₁ = u₁` and `D - α₂ * β₁ - α₁ * β₂ = v₁` whenever `α₁ ≠ α₂`. -/
theorem caseIII_beta_transform_ids {C D α₁ α₂ u₁ v₁ : ℝ} (hne : α₁ ≠ α₂) :
    let β₁ := (-α₁ * (C - u₁) + (D - v₁)) / (α₂ - α₁)
    let β₂ := (α₂ * (C - u₁) - (D - v₁)) / (α₂ - α₁)
    C - β₂ - β₁ = u₁ ∧ D - α₂ * β₁ - α₁ * β₂ = v₁ := by
  dsimp only
  have hdiff : α₂ - α₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  constructor <;> field_simp [hdiff] <;> ring

/-- If `0 < A`, `0 < B`, `α₁ ≠ α₂`, `0 < u₁`, and `0 < v₁ < -(1 / A ^ 2) * u₁ ^ 2 + (B / A) * u₁`,
then setting `(β₁, β₂)` via the inverse transformation makes `system411Matrix γ₁ γ₂ α₁ α₂ β₁ β₂`
Hurwitz stable and globally exponentially stable. -/
theorem caseIII_beta_transform_stable {γ₁ γ₂ α₁ α₂ u₁ v₁ : ℝ}
    (hA : 0 < γ₁ + α₁ + α₂)
    (hB : 0 < α₁ * γ₁ + α₂ * γ₁ + α₁ * α₂ + γ₂)
    (hne : α₁ ≠ α₂)
    (hu₁ : 0 < u₁)
    (hv₁ : 0 < v₁ ∧
      v₁ < -(1 / (γ₁ + α₁ + α₂) ^ 2) * u₁ ^ 2 +
        ((α₁ * γ₁ + α₂ * γ₁ + α₁ * α₂ + γ₂) / (γ₁ + α₁ + α₂)) * u₁) :
    let C := α₁ * α₂ * γ₁ + α₁ * γ₂ + α₂ * γ₂
    let D := α₁ * α₂ * γ₂
    let β₁ := (-α₁ * (C - u₁) + (D - v₁)) / (α₂ - α₁)
    let β₂ := (α₂ * (C - u₁) - (D - v₁)) / (α₂ - α₁)
    (system411Matrix γ₁ γ₂ α₁ α₂ β₁ β₂).IsHurwitzStable ∧
      IsGloballyExpStable (system411Matrix γ₁ γ₂ α₁ α₂ β₁ β₂) := by
  dsimp only
  set A : ℝ := γ₁ + α₁ + α₂
  set B : ℝ := α₁ * γ₁ + α₂ * γ₁ + α₁ * α₂ + γ₂
  set C : ℝ := α₁ * α₂ * γ₁ + α₁ * γ₂ + α₂ * γ₂
  set D : ℝ := α₁ * α₂ * γ₂
  set β₁ : ℝ := (-α₁ * (C - u₁) + (D - v₁)) / (α₂ - α₁)
  set β₂ : ℝ := (α₂ * (C - u₁) - (D - v₁)) / (α₂ - α₁)
  obtain ⟨hC_id, hD_id⟩ := caseIII_beta_transform_ids (C := C) (D := D) (u₁ := u₁) (v₁ := v₁) hne
  have hA2 : 0 < A ^ 2 := sq_pos_of_pos hA
  have hquad : u₁ ^ 2 + A ^ 2 * v₁ < A * B * u₁ := by
    have hmul :
        A ^ 2 * v₁ <
          A ^ 2 * (-(1 / A ^ 2) * u₁ ^ 2 + (B / A) * u₁) :=
      mul_lt_mul_of_pos_left hv₁.2 hA2
    have hrhs :
        A ^ 2 * (-(1 / A ^ 2) * u₁ ^ 2 + (B / A) * u₁) = A * B * u₁ - u₁ ^ 2 := by
      field_simp [hA.ne']
      ring
    linarith
  have hu₁_lt : u₁ < A * B := by
    have h1 : u₁ * u₁ < (A * B) * u₁ := by nlinarith [mul_pos hA2 hv₁.1]
    exact lt_of_mul_lt_mul_right h1 hu₁.le
  have hstab : (system411Matrix γ₁ γ₂ α₁ α₂ β₁ β₂).IsHurwitzStable := by
    rw [isHurwitzStable_system411Matrix_iff]
    refine ⟨hA, hB, ?_, ?_, ?_, ?_⟩
    · dsimp only [C] at hC_id; linarith
    · dsimp only [D] at hD_id; linarith
    · dsimp only [A, B, C] at hC_id hu₁_lt; linarith
    · dsimp only [A, B, C, D] at hC_id hD_id hquad
      rw [hC_id, hD_id]
      exact hquad
  exact ⟨hstab, isGloballyExpStable_of_isHurwitzStable hstab⟩

/-- For every `γ₁ < 0` and `γ₂ < 0`, there exist two-kernel distributed position-feedback
parameters `α₁, α₂, β₁, β₂` such that `system411Matrix γ₁ γ₂ α₁ α₂ β₁ β₂` is Hurwitz stable and
globally exponentially stable. -/
theorem exists_isHurwitzStable_system411Matrix_of_neg_neg {γ₁ γ₂ : ℝ}
    (hγ₁ : γ₁ < 0) (hγ₂ : γ₂ < 0) :
    ∃ α₁ α₂ β₁ β₂ : ℝ, (system411Matrix γ₁ γ₂ α₁ α₂ β₁ β₂).IsHurwitzStable ∧
      IsGloballyExpStable (system411Matrix γ₁ γ₂ α₁ α₂ β₁ β₂) := by
  let α₂ : ℝ := -γ₁ + 1
  let α₁ : ℝ := max ((-γ₁ * α₂ - γ₂) / (γ₁ + α₂) + 1) (α₂ + 1)
  have hα₂ : -γ₁ < α₂ := by simp [α₂]
  have hα₁_gt : (-γ₁ * α₂ - γ₂) / (γ₁ + α₂) < α₁ :=
    lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hne : α₁ ≠ α₂ := by
    have : α₂ < α₁ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    linarith
  obtain ⟨_, _, hA, hB⟩ := caseIII_alpha_zone hγ₁ hγ₂ hα₂ hα₁_gt
  set A : ℝ := γ₁ + α₁ + α₂
  set B : ℝ := α₁ * γ₁ + α₂ * γ₁ + α₁ * α₂ + γ₂
  let u₁ : ℝ := A * B / 2
  let v₁ : ℝ := B ^ 2 / 8
  have hu₁ : 0 < u₁ := by dsimp only [u₁]; positivity
  have hv₁_pos : 0 < v₁ := by dsimp only [v₁]; positivity
  have hv₁_hi : v₁ < -(1 / A ^ 2) * u₁ ^ 2 + (B / A) * u₁ := by
    have hid : -(1 / A ^ 2) * u₁ ^ 2 + (B / A) * u₁ = B ^ 2 / 4 := by
      dsimp only [u₁]
      field_simp [hA.ne']
      ring
    rw [hid]
    dsimp only [v₁]
    have hB2 : 0 < B ^ 2 := sq_pos_of_pos hB
    linarith
  let C : ℝ := α₁ * α₂ * γ₁ + α₁ * γ₂ + α₂ * γ₂
  let D : ℝ := α₁ * α₂ * γ₂
  let β₁ : ℝ := (-α₁ * (C - u₁) + (D - v₁)) / (α₂ - α₁)
  let β₂ : ℝ := (α₂ * (C - u₁) - (D - v₁)) / (α₂ - α₁)
  exact ⟨α₁, α₂, β₁, β₂, caseIII_beta_transform_stable hA hB hne hu₁ ⟨hv₁_pos, hv₁_hi⟩⟩

/-- Characteristic polynomial of the two-kernel witness for `γ₁ = -2`, `γ₂ = -5`,
`α₁ = 6 - √6`, `α₂ = 6 + √6`, `u₁ = 2`, `v₁ = 1 / 10` equals
`λ⁴ + 10λ³ + λ² + 2λ + 1 / 10`. -/
theorem example410_charpoly :
    let α₁ : ℝ := 6 - Real.sqrt 6
    let α₂ : ℝ := 6 + Real.sqrt 6
    let C₀ : ℝ := α₁ * α₂ * (-2) + α₁ * (-5) + α₂ * (-5)
    let D₀ : ℝ := α₁ * α₂ * (-5)
    let β₁ : ℝ := (-α₁ * (C₀ - 2) + (D₀ - 1 / 10)) / (α₂ - α₁)
    let β₂ : ℝ := (α₂ * (C₀ - 2) - (D₀ - 1 / 10)) / (α₂ - α₁)
    (system411Matrix (-2) (-5) α₁ α₂ β₁ β₂).charpoly =
      X ^ 4 + C 10 * X ^ 3 + C 1 * X ^ 2 + C 2 * X + C (1 / 10) := by
  dsimp only
  set α₁ : ℝ := 6 - Real.sqrt 6
  set α₂ : ℝ := 6 + Real.sqrt 6
  set C₀ : ℝ := α₁ * α₂ * (-2) + α₁ * (-5) + α₂ * (-5)
  set D₀ : ℝ := α₁ * α₂ * (-5)
  have hsq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hne : α₁ ≠ α₂ := by
    have hpos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
    dsimp only [α₁, α₂]; linarith
  obtain ⟨hC_id, hD_id⟩ :=
    caseIII_beta_transform_ids (C := C₀) (D := D₀) (u₁ := 2) (v₁ := 1 / 10) hne
  have hA : (-2 : ℝ) + α₁ + α₂ = 10 := by dsimp only [α₁, α₂]; ring
  have hB : α₁ * (-2) + α₂ * (-2) + α₁ * α₂ + (-5) = 1 := by
    have hprod : α₁ * α₂ = 30 := by
      dsimp only [α₁, α₂]
      linear_combination -hsq
    dsimp only [α₁, α₂] at hprod ⊢
    linarith
  rw [charpoly_system411Matrix]
  dsimp only [C₀, D₀] at hC_id hD_id
  rw [hA, hB, hC_id, hD_id]

/-- Concrete two-kernel stabilization witness for `γ₁ = -2`, `γ₂ = -5` with
`α₁ = 6 - √6`, `α₂ = 6 + √6`, `u₁ = 2`, `v₁ = 1 / 10`. -/
theorem example410_system411Matrix_stable :
    let α₁ : ℝ := 6 - Real.sqrt 6
    let α₂ : ℝ := 6 + Real.sqrt 6
    let C₀ : ℝ := α₁ * α₂ * (-2) + α₁ * (-5) + α₂ * (-5)
    let D₀ : ℝ := α₁ * α₂ * (-5)
    let β₁ : ℝ := (-α₁ * (C₀ - 2) + (D₀ - 1 / 10)) / (α₂ - α₁)
    let β₂ : ℝ := (α₂ * (C₀ - 2) - (D₀ - 1 / 10)) / (α₂ - α₁)
    (system411Matrix (-2) (-5) α₁ α₂ β₁ β₂).IsHurwitzStable ∧
      IsGloballyExpStable (system411Matrix (-2) (-5) α₁ α₂ β₁ β₂) := by
  dsimp only
  set α₁ : ℝ := 6 - Real.sqrt 6
  set α₂ : ℝ := 6 + Real.sqrt 6
  have hsq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hne : α₁ ≠ α₂ := by dsimp only [α₁, α₂]; linarith
  have hA : 0 < (-2 : ℝ) + α₁ + α₂ := by dsimp only [α₁, α₂]; linarith
  have hB : 0 < α₁ * (-2) + α₂ * (-2) + α₁ * α₂ + (-5) := by
    have hprod : α₁ * α₂ = 30 := by
      dsimp only [α₁, α₂]
      linear_combination -hsq
    dsimp only [α₁, α₂] at hprod ⊢
    linarith
  have hA_eq : (-2 : ℝ) + α₁ + α₂ = 10 := by dsimp only [α₁, α₂]; ring
  have hB_eq : α₁ * (-2) + α₂ * (-2) + α₁ * α₂ + (-5) = 1 := by
    have hprod : α₁ * α₂ = 30 := by
      dsimp only [α₁, α₂]
      linear_combination -hsq
    dsimp only [α₁, α₂] at hprod ⊢
    linarith
  refine caseIII_beta_transform_stable hA hB hne (by norm_num) ⟨by norm_num, ?_⟩
  rw [hA_eq, hB_eq]
  norm_num

/-- `4 × 4` state-space matrix for the two-kernel derivative-feedback system:
`x'' + γ₁ x' + γ₂ x = y₁ + y₂`, `y₁' = -α₁ y₁ + β₁ x'`, `y₂' = -α₂ y₂ + β₂ x'`, in state
`(x, x', y₁, y₂)`. -/
@[expose] def system415Matrix (γ₁ γ₂ α₁ α₂ β₁ β₂ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 1 => 1
    | 1, 0 => -γ₂
    | 1, 1 => -γ₁
    | 1, 2 => 1
    | 1, 3 => 1
    | 2, 1 => β₁
    | 2, 2 => -α₁
    | 3, 1 => β₂
    | 3, 3 => -α₂
    | _, _ => 0

theorem system415Matrix_def (γ₁ γ₂ α₁ α₂ β₁ β₂ : ℝ) :
    system415Matrix γ₁ γ₂ α₁ α₂ β₁ β₂ =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 1 => 1
        | 1, 0 => -γ₂
        | 1, 1 => -γ₁
        | 1, 2 => 1
        | 1, 3 => 1
        | 2, 1 => β₁
        | 2, 2 => -α₁
        | 3, 1 => β₂
        | 3, 3 => -α₂
        | _, _ => 0 :=
  rfl

@[simp]
theorem system415Matrix_apply (γ₁ γ₂ α₁ α₂ β₁ β₂ : ℝ) (i j : Fin 4) :
    system415Matrix γ₁ γ₂ α₁ α₂ β₁ β₂ i j =
      match i, j with
      | 0, 1 => 1
      | 1, 0 => -γ₂
      | 1, 1 => -γ₁
      | 1, 2 => 1
      | 1, 3 => 1
      | 2, 1 => β₁
      | 2, 2 => -α₁
      | 3, 1 => β₂
      | 3, 3 => -α₂
      | _, _ => 0 :=
  rfl

/-- Characteristic polynomial of `system415Matrix γ₁ γ₂ α₁ α₂ β₁ β₂`, with constant term
`α₁ * α₂ * γ₂`. -/
theorem charpoly_system415Matrix (γ₁ γ₂ α₁ α₂ β₁ β₂ : ℝ) :
    (system415Matrix γ₁ γ₂ α₁ α₂ β₁ β₂).charpoly =
      X ^ 4 + C (γ₁ + α₁ + α₂) * X ^ 3 +
        C (α₁ * γ₁ + α₂ * γ₁ + α₁ * α₂ + γ₂ - β₁ - β₂) * X ^ 2 +
        C (α₁ * α₂ * γ₁ + α₁ * γ₂ + α₂ * γ₂ - α₁ * β₂ - α₂ * β₁) * X +
        C (α₁ * α₂ * γ₂) := by
  rw [Matrix.charpoly_fin_four_eq, Matrix.trace_fin_four, Matrix.det_fin_four_quartic_routh_hurwitz]
  simp only [system415Matrix_apply, map_zero, map_one, map_neg, map_add, map_sub, map_mul]
  ring

/-- Quartic Routh–Hurwitz criterion for `system415Matrix γ₁ γ₂ α₁ α₂ β₁ β₂`. -/
theorem isHurwitzStable_system415Matrix_iff (γ₁ γ₂ α₁ α₂ β₁ β₂ : ℝ) :
    (system415Matrix γ₁ γ₂ α₁ α₂ β₁ β₂).IsHurwitzStable ↔
      0 < γ₁ + α₁ + α₂ ∧
      0 < α₁ * γ₁ + α₂ * γ₁ + α₁ * α₂ + γ₂ - β₁ - β₂ ∧
      0 < α₁ * α₂ * γ₁ + α₁ * γ₂ + α₂ * γ₂ - α₁ * β₂ - α₂ * β₁ ∧
      0 < α₁ * α₂ * γ₂ ∧
      α₁ * α₂ * γ₁ + α₁ * γ₂ + α₂ * γ₂ - α₁ * β₂ - α₂ * β₁ <
        (γ₁ + α₁ + α₂) * (α₁ * γ₁ + α₂ * γ₁ + α₁ * α₂ + γ₂ - β₁ - β₂) ∧
      (α₁ * α₂ * γ₁ + α₁ * γ₂ + α₂ * γ₂ - α₁ * β₂ - α₂ * β₁) ^ 2 +
        (γ₁ + α₁ + α₂) ^ 2 * (α₁ * α₂ * γ₂) <
        (γ₁ + α₁ + α₂) * (α₁ * γ₁ + α₂ * γ₁ + α₁ * α₂ + γ₂ - β₁ - β₂) *
          (α₁ * α₂ * γ₁ + α₁ * γ₂ + α₂ * γ₂ - α₁ * β₂ - α₂ * β₁) :=
  Matrix.isHurwitzStable_fin_four_iff_of_charpoly
    (charpoly_system415Matrix γ₁ γ₂ α₁ α₂ β₁ β₂)

/-- When `γ₁ < 0`, `γ₂ < 0`, `0 < α₁`, and `0 < α₂`, two-kernel derivative feedback
(`system415Matrix`) is never Hurwitz stable because its constant characteristic polynomial
coefficient `α₁ * α₂ * γ₂` is strictly negative. -/
theorem not_isHurwitzStable_caseIIIc_of_neg {γ₁ γ₂ α₁ α₂ β₁ β₂ : ℝ}
    (hγ₁ : γ₁ < 0) (hγ₂ : γ₂ < 0) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) :
    ¬ (system415Matrix γ₁ γ₂ α₁ α₂ β₁ β₂).IsHurwitzStable := by
  rw [isHurwitzStable_system415Matrix_iff]
  rintro ⟨_, _, _, h4, _, _⟩
  have hlt : γ₁ + α₁ + α₂ < α₁ + α₂ := by linarith [hγ₁]
  have hneg : α₁ * α₂ * γ₂ < 0 := mul_neg_of_pos_of_neg (mul_pos hα₁ hα₂) hγ₂
  linarith [hlt, hneg]

/-- When `γ₁ < 0`, `γ₂ < 0`, `0 < α₁`, and `0 < α₂`, two-kernel derivative feedback
(`system415Matrix`) is never globally exponentially stable. -/
theorem not_isGloballyExpStable_caseIIIc_of_neg {γ₁ γ₂ α₁ α₂ β₁ β₂ : ℝ}
    (hγ₁ : γ₁ < 0) (hγ₂ : γ₂ < 0) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) :
    ¬ IsGloballyExpStable (system415Matrix γ₁ γ₂ α₁ α₂ β₁ β₂) := fun hstab ↦
  not_isHurwitzStable_caseIIIc_of_neg hγ₁ hγ₂ hα₁ hα₂
    (isHurwitzStable_of_isGloballyExpStable hstab)

end Papers.arxiv_2607_18251
