module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fubin Yan, Kenneth W. Shum, "Formalizing
   Extended Complex Numbers, Mobius Transformations, and Cross Ratio in Lean 4",
   arXiv:2606.20358, https://arxiv.org/abs/2606.20358. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Action.Basic
public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine
public import «Papers».arxiv_2606_20358.EComplex

/-!
# Möbius Transformations `LinearFracTrans`

This module formalizes linear fractional (Möbius) transformations on the extended complex plane
`EComplex`: a quadruple $(a, b, c, d) \in \mathbb{C}^4$ with $ad - bc \neq 0$, its action
$z \mapsto (az + b)/(cz + d)$ on $\mathbb{C}_\infty$ (extended at the pole $-d/c$ and at $\infty$),
special classes (translations, dilations, rotations, inversion), the difference formula, the group
structure under matrix multiplication (`Group LinearFracTrans`), the action compatibility
`comp_equivalent` (`MulAction LinearFracTrans EComplex`), and the group isomorphism
`LinearFracTrans ≃* GL (Fin 2) ℂ` intertwining the action on `OnePoint ℂ`.

## Main declarations

* `Papers.arxiv_2606_20358.LinearFracTrans` — structure of invertible $2 \times 2$ complex
  coefficients $(a, b, c, d)$ with `determinant_ne_zero : a * d - b * c ≠ 0`.
* `Papers.arxiv_2606_20358.LinearFracTrans.apply` — action on `EComplex` (`CoeFun`).
* `Papers.arxiv_2606_20358.LinearFracTrans.translation`, `dilation`, `rotation`, `inversion` —
  elementary Möbius transformations.
* `Papers.arxiv_2606_20358.LinearFracTrans.apply_sub_apply` — difference formula for images.
* `Papers.arxiv_2606_20358.LinearFracTrans.comp`, `id`, `inv` — group operations and
  `Group LinearFracTrans`.
* `Papers.arxiv_2606_20358.LinearFracTrans.comp_equivalent` — `(comp f g) z = f (g z)` and
  `MulAction LinearFracTrans EComplex`.
* `Papers.arxiv_2606_20358.LinearFracTrans.toGL` — group isomorphism
  `LinearFracTrans ≃* GL (Fin 2) ℂ` intertwining the Möbius action on `OnePoint ℂ`.

## Source correspondence

* Section 1 (lines 147–156): elementary translations, dilations, rotations, and inversion.
* Section 4.1: `LinearFracTrans`, `apply`, and `CoeFun`.
* Section 4.2: `comp`, `id`, `inv`, `lft_mul_assoc`, `lft_one_mul`, `lft_mul_one`,
  `lft_mul_left_inv`, `lft_mul_right_inv`, `Group LinearFracTrans`, `comp_equivalent`, and
  `MulAction LinearFracTrans EComplex`.
* Section 6.2 (line 650): `apply_sub_apply`.
-/

@[expose] public section

namespace Papers.arxiv_2606_20358

open scoped EComplex
open Matrix

/-- A linear fractional (Möbius) transformation represented by four complex coefficients
$(a, b, c, d)$ with nonvanishing determinant $ad - bc \neq 0$. -/
@[ext]
structure LinearFracTrans where
  /-- Upper-left coefficient $a$. -/
  a : ℂ
  /-- Upper-right coefficient $b$. -/
  b : ℂ
  /-- Lower-left coefficient $c$. -/
  c : ℂ
  /-- Lower-right coefficient $d$. -/
  d : ℂ
  /-- Non-degeneracy condition $ad - bc \neq 0$. -/
  determinant_ne_zero : a * d - b * c ≠ 0

namespace LinearFracTrans

/-- The determinant $ad - bc$ of a linear fractional transformation. -/
def det (f : LinearFracTrans) : ℂ :=
  f.a * f.d - f.b * f.c

/-- The determinant of a linear fractional transformation is nonzero. -/
theorem det_ne_zero (f : LinearFracTrans) : f.det ≠ 0 :=
  f.determinant_ne_zero

/-- When $c = 0$, the coefficient $a$ is nonzero. -/
theorem a_ne_zero_of_c_eq_zero {f : LinearFracTrans} (hc : f.c = 0) : f.a ≠ 0 := by
  intro ha
  apply f.determinant_ne_zero
  rw [ha, hc]
  ring

/-- When $c = 0$, the coefficient $d$ is nonzero. -/
theorem d_ne_zero_of_c_eq_zero {f : LinearFracTrans} (hc : f.c = 0) : f.d ≠ 0 := by
  intro hd
  apply f.determinant_ne_zero
  rw [hc, hd]
  ring

/-- The action of a linear fractional transformation on `EComplex`. -/
noncomputable def apply (f : LinearFracTrans) (z : EComplex) : EComplex :=
  if f.c = 0 then
    match z with
    | some z => some ((f.a / f.d) * z + (f.b / f.d))
    | ∞ => ∞
  else
    match z with
    | some z =>
      if z = -f.d / f.c then ∞
      else some ((f.a * z + f.b) / (f.c * z + f.d))
    | ∞ => some (f.a / f.c)

noncomputable instance : CoeFun LinearFracTrans (fun _ ↦ EComplex → EComplex) :=
  ⟨apply⟩

/-- Functional equality of two linear fractional transformations on `EComplex`. -/
def FunEq (f₁ f₂ : LinearFracTrans) : Prop :=
  ∀ z : EComplex, f₁ z = f₂ z

theorem funEq_refl (f : LinearFracTrans) : FunEq f f :=
  fun _ ↦ rfl

theorem funEq_symm {f₁ f₂ : LinearFracTrans} (h : FunEq f₁ f₂) : FunEq f₂ f₁ :=
  fun z ↦ (h z).symm

theorem funEq_trans {f₁ f₂ f₃ : LinearFracTrans} (h₁ : FunEq f₁ f₂) (h₂ : FunEq f₂ f₃) :
    FunEq f₁ f₃ :=
  fun z ↦ (h₁ z).trans (h₂ z)

/-- Evaluation at `∞` when `f.c = 0`. -/
theorem apply_infty_of_c_eq_zero {f : LinearFracTrans} (hc : f.c = 0) : f ∞ = ∞ := by
  simp [apply, hc]

/-- Evaluation at a finite point when `f.c = 0`. -/
theorem apply_coe_of_c_eq_zero {f : LinearFracTrans} (hc : f.c = 0) (z : ℂ) :
    f (z : EComplex) = (((f.a / f.d) * z + (f.b / f.d) : ℂ) : EComplex) := by
  simp [apply, hc]

/-- Evaluation at `∞` when `f.c ≠ 0`. -/
theorem apply_infty_of_c_ne_zero {f : LinearFracTrans} (hc : f.c ≠ 0) :
    f ∞ = ((f.a / f.c : ℂ) : EComplex) := by
  simp [apply, hc]

/-- Evaluation at the pole `-f.d / f.c` when `f.c ≠ 0`. -/
theorem apply_pole_of_c_ne_zero {f : LinearFracTrans} (hc : f.c ≠ 0) :
    f ((-f.d / f.c : ℂ) : EComplex) = ∞ := by
  simp [apply, hc]

/-- Unified characterization of when `f ∞ = ∞`. -/
theorem apply_infty_eq_infty_iff (f : LinearFracTrans) : f ∞ = ∞ ↔ f.c = 0 := by
  by_cases hc : f.c = 0
  · simp [apply, hc]
  · simp [apply, hc]

/-- Unified formula for `f ∞`. -/
theorem apply_infty_eq_ite (f : LinearFracTrans) :
    f ∞ = if f.c = 0 then ∞ else ((f.a / f.c : ℂ) : EComplex) := by
  by_cases hc : f.c = 0 <;> simp [apply, hc]

/-- Unified characterization of when `f (z : EComplex) = ∞`. -/
theorem apply_coe_eq_infty_iff (f : LinearFracTrans) (z : ℂ) :
    f (z : EComplex) = ∞ ↔ f.c * z + f.d = 0 := by
  by_cases hc : f.c = 0
  · have hd := d_ne_zero_of_c_eq_zero hc
    simp [apply, hc, hd]
  · simp only [apply, hc, ↓reduceIte, ite_eq_left_iff, EComplex.coe_ne_infty, imp_false, not_not]
    constructor
    · intro hz
      rw [hz]
      field_simp
      ring
    · intro hden
      rw [eq_div_iff hc]
      linear_combination hden

/-- Unified formula for `f (z : EComplex)` when `f.c * z + f.d ≠ 0`. -/
theorem apply_coe_of_ne_zero (f : LinearFracTrans) {z : ℂ} (hden : f.c * z + f.d ≠ 0) :
    f (z : EComplex) = (((f.a * z + f.b) / (f.c * z + f.d) : ℂ) : EComplex) := by
  by_cases hc : f.c = 0
  · have hd := d_ne_zero_of_c_eq_zero hc
    rw [apply_coe_of_c_eq_zero hc]
    congr 1
    rw [hc]
    field_simp [hd]
    ring
  · have hne : z ≠ -f.d / f.c := by
      intro hz
      apply hden
      rw [hz]
      field_simp
      ring
    simp [apply, hc, hne]

/-- Unified formula for `f (z : EComplex)`. -/
theorem apply_coe_eq_ite (f : LinearFracTrans) (z : ℂ) :
    f (z : EComplex) =
      if f.c * z + f.d = 0 then ∞ else (((f.a * z + f.b) / (f.c * z + f.d) : ℂ) : EComplex) := by
  by_cases hden : f.c * z + f.d = 0
  · simp [hden, (apply_coe_eq_infty_iff f z).mpr hden]
  · simp [hden, apply_coe_of_ne_zero f hden]

/-! ### Elementary Möbius transformations -/

/-- Translation $z \mapsto z + b$. -/
def translation (b : ℂ) : LinearFracTrans where
  a := 1
  b := b
  c := 0
  d := 1
  determinant_ne_zero := by norm_num

@[simp]
theorem translation_apply_coe (b z : ℂ) :
    translation b (z : EComplex) = ((z + b : ℂ) : EComplex) := by
  rw [apply_coe_of_c_eq_zero rfl]
  simp [translation]

@[simp]
theorem translation_apply_infty (b : ℂ) : translation b ∞ = ∞ :=
  apply_infty_of_c_eq_zero rfl

/-- Dilation $z \mapsto a z$ for a positive real constant $a > 0$. -/
def dilation (a : ℝ) (ha : 0 < a) : LinearFracTrans where
  a := a
  b := 0
  c := 0
  d := 1
  determinant_ne_zero := by
    simp only [mul_one, zero_mul, sub_zero, ne_eq, Complex.ofReal_eq_zero]
    exact ne_of_gt ha

@[simp]
theorem dilation_apply_coe {a : ℝ} (ha : 0 < a) (z : ℂ) :
    dilation a ha (z : EComplex) = (((a : ℂ) * z : ℂ) : EComplex) := by
  rw [apply_coe_of_c_eq_zero rfl]
  simp [dilation]

@[simp]
theorem dilation_apply_infty {a : ℝ} (ha : 0 < a) : dilation a ha ∞ = ∞ :=
  apply_infty_of_c_eq_zero rfl

/-- Rotation $z \mapsto \omega z$ for $|\omega| = 1$. -/
def rotation (ω : ℂ) (hω : ‖ω‖ = 1) : LinearFracTrans where
  a := ω
  b := 0
  c := 0
  d := 1
  determinant_ne_zero := by
    intro h
    simp only [mul_one, zero_mul, sub_zero] at h
    rw [h, norm_zero] at hω
    norm_num at hω

@[simp]
theorem rotation_apply_coe {ω : ℂ} (hω : ‖ω‖ = 1) (z : ℂ) :
    rotation ω hω (z : EComplex) = ((ω * z : ℂ) : EComplex) := by
  rw [apply_coe_of_c_eq_zero rfl]
  simp [rotation]

@[simp]
theorem rotation_apply_infty {ω : ℂ} (hω : ‖ω‖ = 1) : rotation ω hω ∞ = ∞ :=
  apply_infty_of_c_eq_zero rfl

/-- Inversion $z \mapsto 1/z$, which interchanges $0$ and $\infty$. -/
def inversion : LinearFracTrans where
  a := 0
  b := 1
  c := 1
  d := 0
  determinant_ne_zero := by norm_num

@[simp]
theorem inversion_apply_zero : inversion ((0 : ℂ) : EComplex) = ∞ := by
  rw [apply_coe_eq_infty_iff]
  simp [inversion]

@[simp]
theorem inversion_apply_infty : inversion ∞ = ((0 : ℂ) : EComplex) := by
  rw [apply_infty_of_c_ne_zero (by simp [inversion])]
  simp [inversion]

theorem inversion_apply_coe_ne_zero {z : ℂ} (hz : z ≠ 0) :
    inversion (z : EComplex) = ((z⁻¹ : ℂ) : EComplex) := by
  rw [apply_coe_of_ne_zero _ (by simp [inversion, hz])]
  simp [inversion]

/-! ### Difference formula -/

/-- Complex algebraic difference formula between two images of a Möbius transformation. -/
theorem apply_sub_apply_complex (f : LinearFracTrans) {z w : ℂ}
    (hz : f.c * z + f.d ≠ 0) (hw : f.c * w + f.d ≠ 0) :
    (f.a * z + f.b) / (f.c * z + f.d) - (f.a * w + f.b) / (f.c * w + f.d) =
      f.det * (z - w) / ((f.c * z + f.d) * (f.c * w + f.d)) := by
  rw [div_sub_div _ _ hz hw]
  simp only [det]
  ring

/-- Difference between two finite images under a Möbius transformation on `EComplex`. -/
theorem apply_sub_apply (f : LinearFracTrans) {z w : ℂ}
    (hz : f.c * z + f.d ≠ 0) (hw : f.c * w + f.d ≠ 0) :
    f (z : EComplex) - f (w : EComplex) =
      ((f.det * (z - w) / ((f.c * z + f.d) * (f.c * w + f.d)) : ℂ) : EComplex) := by
  rw [apply_coe_of_ne_zero f hz, apply_coe_of_ne_zero f hw, EComplex.coe_sub,
    apply_sub_apply_complex f hz hw]

/-! ### Group structure -/

/-- Composition of two linear fractional transformations via matrix multiplication. -/
def comp (f g : LinearFracTrans) : LinearFracTrans where
  a := f.a * g.a + f.b * g.c
  b := f.a * g.b + f.b * g.d
  c := f.c * g.a + f.d * g.c
  d := f.c * g.b + f.d * g.d
  determinant_ne_zero := by
    have hdet : (f.a * g.a + f.b * g.c) * (f.c * g.b + f.d * g.d) -
        (f.a * g.b + f.b * g.d) * (f.c * g.a + f.d * g.c) =
        (f.a * f.d - f.b * f.c) * (g.a * g.d - g.b * g.c) := by ring
    rw [hdet]
    exact mul_ne_zero f.determinant_ne_zero g.determinant_ne_zero

/-- The identity linear fractional transformation $(1, 0, 0, 1)$. -/
def id : LinearFracTrans where
  a := 1
  b := 0
  c := 0
  d := 1
  determinant_ne_zero := by norm_num

/-- The inverse of a linear fractional transformation, given by the adjugate matrix divided by
its determinant $ad - bc$. -/
noncomputable def inv (f : LinearFracTrans) : LinearFracTrans where
  a := f.d / f.det
  b := -f.b / f.det
  c := -f.c / f.det
  d := f.a / f.det
  determinant_ne_zero := by
    have hdet : (f.d / f.det) * (f.a / f.det) - (-f.b / f.det) * (-f.c / f.det) =
        (f.a * f.d - f.b * f.c) / (f.det ^ 2) := by ring
    rw [hdet]
    exact div_ne_zero f.determinant_ne_zero (pow_ne_zero 2 f.det_ne_zero)

/-- Associativity of composition of linear fractional transformations. -/
theorem lft_mul_assoc (f g h : LinearFracTrans) : comp (comp f g) h = comp f (comp g h) := by
  ext <;> simp [comp] <;> ring

/-- Left identity law for composition. -/
theorem lft_one_mul (f : LinearFracTrans) : comp id f = f := by
  ext <;> simp [comp, id]

/-- Right identity law for composition. -/
theorem lft_mul_one (f : LinearFracTrans) : comp f id = f := by
  ext <;> simp [comp, id]

/-- Left inverse law for composition. -/
theorem lft_mul_left_inv (f : LinearFracTrans) : comp (inv f) f = id := by
  have hd := f.det_ne_zero
  ext
  · simp only [comp, inv, id]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
    have hnum : f.d * f.a + -f.b * f.c = f.det := by simp only [det]; ring
    rw [hnum, div_self hd]
  · simp only [comp, inv, id]
    ring
  · simp only [comp, inv, id]
    ring
  · simp only [comp, inv, id]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
    have hnum : -f.c * f.b + f.a * f.d = f.det := by simp only [det]; ring
    rw [hnum, div_self hd]

/-- Right inverse law for composition. -/
theorem lft_mul_right_inv (f : LinearFracTrans) : comp f (inv f) = id := by
  have hd := f.det_ne_zero
  ext
  · simp only [comp, inv, id]
    rw [mul_div_assoc', mul_div_assoc', ← add_div]
    have hnum : f.a * f.d + f.b * -f.c = f.det := by simp only [det]; ring
    rw [hnum, div_self hd]
  · simp only [comp, inv, id]
    ring
  · simp only [comp, inv, id]
    ring
  · simp only [comp, inv, id]
    rw [mul_div_assoc', mul_div_assoc', ← add_div]
    have hnum : f.c * -f.b + f.d * f.a = f.det := by simp only [det]; ring
    rw [hnum, div_self hd]

noncomputable instance : Group LinearFracTrans where
  mul := comp
  mul_assoc := lft_mul_assoc
  one := id
  one_mul := lft_one_mul
  mul_one := lft_mul_one
  inv := inv
  inv_mul_cancel := lft_mul_left_inv

@[simp]
theorem one_def : (1 : LinearFracTrans) = id := rfl

@[simp]
theorem mul_def (f g : LinearFracTrans) : f * g = comp f g := rfl

@[simp]
theorem inv_def (f : LinearFracTrans) : f⁻¹ = inv f := rfl

/-! ### Group action on `EComplex` -/

/-- The identity transformation acts trivially on `EComplex`. -/
@[simp]
theorem id_apply (z : EComplex) : id z = z := by
  cases z with
  | none => exact apply_infty_of_c_eq_zero rfl
  | some w =>
    rw [apply_coe_of_c_eq_zero rfl]
    simp [id]

/-- Composition of linear fractional transformations agrees with composition of their actions
on `EComplex`. -/
theorem comp_equivalent (z : EComplex) (f g : LinearFracTrans) : (comp f g) z = f (g z) := by
  cases z with
  | none =>
    change (comp f g) ∞ = f (g ∞)
    by_cases hgc : g.c = 0
    · have hga := a_ne_zero_of_c_eq_zero hgc
      rw [apply_infty_of_c_eq_zero hgc]
      by_cases hfc : f.c = 0
      · have hcompc : (comp f g).c = 0 := by simp [comp, hfc, hgc]
        rw [apply_infty_of_c_eq_zero hcompc, apply_infty_of_c_eq_zero hfc]
      · have hcompc : (comp f g).c ≠ 0 := by
          simp only [comp, hgc, mul_zero, add_zero, ne_eq, mul_eq_zero, not_or]
          exact ⟨hfc, hga⟩
        rw [apply_infty_of_c_ne_zero hcompc, apply_infty_of_c_ne_zero hfc]
        congr 1
        simp only [comp, hgc, mul_zero, add_zero]
        field_simp [hfc, hga]
    · rw [apply_infty_of_c_ne_zero hgc]
      by_cases hden : f.c * (g.a / g.c) + f.d = 0
      · have hcompc : (comp f g).c = 0 := by
          have : (comp f g).c * (1 : ℂ) = 0 := by
            calc (comp f g).c * 1 = (f.c * (g.a / g.c) + f.d) * g.c := by
                  simp only [comp]
                  field_simp [hgc]
              _ = 0 := by rw [hden, zero_mul]
          simpa using this
        have h1 : f ((g.a / g.c : ℂ) : EComplex) = ∞ :=
          (apply_coe_eq_infty_iff f _).mpr hden
        rw [apply_infty_of_c_eq_zero hcompc, h1]
      · have hcompc : (comp f g).c ≠ 0 := by
          intro hc0
          apply hden
          calc f.c * (g.a / g.c) + f.d = (comp f g).c / g.c := by
                simp only [comp]
                field_simp [hgc]
            _ = 0 := by rw [hc0, zero_div]
        rw [apply_infty_of_c_ne_zero hcompc, apply_coe_of_ne_zero f hden]
        congr 1
        simp only [comp]
        field_simp [hgc]
  | some w =>
    by_cases hgw : g.c * w + g.d = 0
    · rw [(apply_coe_eq_infty_iff g w).mpr hgw]
      have hcompden : (comp f g).c * w + (comp f g).d = f.c * (g.a * w + g.b) := by
        simp only [comp]
        linear_combination f.d * hgw
      have hgnum : g.a * w + g.b ≠ 0 := by
        intro hnum
        apply g.determinant_ne_zero
        have h1 : g.a * (g.c * w + g.d) - g.c * (g.a * w + g.b) = g.a * g.d - g.b * g.c := by
          ring
        rw [hgw, hnum] at h1
        linear_combination -h1
      by_cases hfc : f.c = 0
      · have hcd0 : (comp f g).c * w + (comp f g).d = 0 := by rw [hcompden, hfc, zero_mul]
        rw [(apply_coe_eq_infty_iff (comp f g) w).mpr hcd0, apply_infty_of_c_eq_zero hfc]
      · have hcdne : (comp f g).c * w + (comp f g).d ≠ 0 := by
          rw [hcompden]
          exact mul_ne_zero hfc hgnum
        rw [apply_coe_of_ne_zero (comp f g) hcdne, apply_infty_of_c_ne_zero hfc]
        congr 1
        have hcompnum : (comp f g).a * w + (comp f g).b = f.a * (g.a * w + g.b) := by
          simp only [comp]
          linear_combination f.b * hgw
        rw [hcompnum, hcompden]
        field_simp [hfc, hgnum]
    · rw [apply_coe_of_ne_zero g hgw]
      have hcompden : (comp f g).c * w + (comp f g).d =
          (f.c * ((g.a * w + g.b) / (g.c * w + g.d)) + f.d) * (g.c * w + g.d) := by
        simp only [comp]
        field_simp [hgw]
        ring
      by_cases hfden : f.c * ((g.a * w + g.b) / (g.c * w + g.d)) + f.d = 0
      · have hcd0 : (comp f g).c * w + (comp f g).d = 0 := by rw [hcompden, hfden, zero_mul]
        rw [(apply_coe_eq_infty_iff (comp f g) w).mpr hcd0,
          (apply_coe_eq_infty_iff f _).mpr hfden]
      · have hcdne : (comp f g).c * w + (comp f g).d ≠ 0 := by
          rw [hcompden]
          exact mul_ne_zero hfden hgw
        rw [apply_coe_of_ne_zero (comp f g) hcdne, apply_coe_of_ne_zero f hfden]
        congr 1
        simp only [comp]
        field_simp [hgw]
        ring

noncomputable instance : MulAction LinearFracTrans EComplex where
  smul := apply
  one_smul := id_apply
  mul_smul f g z := comp_equivalent z f g

@[simp]
theorem smul_def (f : LinearFracTrans) (z : EComplex) : f • z = f z := rfl

/-- Every linear fractional transformation induces a bijection on `EComplex`. -/
theorem apply_bijective (f : LinearFracTrans) : Function.Bijective f :=
  MulAction.bijective f

/-- Every linear fractional transformation is injective on `EComplex`. -/
theorem apply_injective (f : LinearFracTrans) : Function.Injective f :=
  (apply_bijective f).1

/-- Applying `f⁻¹` after `f` recovers the original point of `EComplex`. -/
theorem apply_inv_apply (f : LinearFracTrans) (z : EComplex) : f⁻¹ (f z) = z := by
  rw [← smul_def, ← smul_def, inv_smul_smul]

/-- Applying `f` after `f⁻¹` recovers the original point of `EComplex`. -/
theorem apply_apply_inv (f : LinearFracTrans) (z : EComplex) : f (f⁻¹ z) = z := by
  rw [← smul_def, ← smul_def, smul_inv_smul]

/-! ### Isomorphism with `GL (Fin 2) ℂ` -/

/-- Canonical group isomorphism `LinearFracTrans ≃* GL (Fin 2) ℂ` sending `(a, b, c, d)` to the
invertible $2 \times 2$ matrix `!![a, b; c, d]`. -/
noncomputable def toGL : LinearFracTrans ≃* GL (Fin 2) ℂ where
  toFun f := GeneralLinearGroup.mkOfDetNeZero !![f.a, f.b; f.c, f.d] <| by
    rw [det_fin_two_of]
    exact f.determinant_ne_zero
  invFun g :=
    { a := g 0 0
      b := g 0 1
      c := g 1 0
      d := g 1 1
      determinant_ne_zero := by
        rw [← det_fin_two]
        exact g.det_ne_zero }
  left_inv f := by
    ext <;> simp [GeneralLinearGroup.mkOfDetNeZero]
  right_inv g := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [GeneralLinearGroup.mkOfDetNeZero]
  map_mul' f g := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [GeneralLinearGroup.mkOfDetNeZero, comp, Matrix.mul_apply, Fin.sum_univ_two]

/-- The matrix action of `toGL f` on `OnePoint ℂ` at `∞` agrees with `f ∞`. -/
theorem toGL_smul_infty (f : LinearFracTrans) :
    toGL f • (OnePoint.infty : OnePoint ℂ) = f ∞ := by
  rw [OnePoint.smul_infty_eq_ite, apply_infty_eq_ite]
  simp only [toGL]
  split_ifs <;> rfl

/-- The matrix action of `toGL f` on `OnePoint ℂ` at a finite point agrees with
`f (w : EComplex)`. -/
theorem toGL_smul_coe (f : LinearFracTrans) (w : ℂ) :
    toGL f • (w : OnePoint ℂ) = f (w : EComplex) := by
  rw [OnePoint.smul_some_eq_ite, apply_coe_eq_ite]
  simp only [toGL]
  split_ifs <;> rfl

/-- The matrix action of `toGL f` on `OnePoint ℂ` agrees with `f z` for all `z : OnePoint ℂ`. -/
theorem toGL_smul (f : LinearFracTrans) (z : OnePoint ℂ) :
    toGL f • z = f z := by
  cases z with
  | infty => exact toGL_smul_infty f
  | coe w => exact toGL_smul_coe f w

end LinearFracTrans

end Papers.arxiv_2606_20358
