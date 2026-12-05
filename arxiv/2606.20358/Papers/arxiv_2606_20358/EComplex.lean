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

public import Mathlib.Analysis.Complex.Basic

/-!
# The Extended Complex Plane `EComplex`

This module formalizes the extended complex plane $\mathbb{C}_\infty = \mathbb{C} \cup \{\infty\}$
using `Option ℂ`, where `none` represents the point at infinity $\infty$ and `some z` represents a
finite complex number $z \in \mathbb{C}$. Arithmetic operations (`add`, `neg`, `sub`, `mul`, `inv`,
`div`) extend complex arithmetic by pattern matching with explicit rules for $\infty$ (including
$0 \cdot \infty = \infty$ and $\infty \cdot \infty = \infty$), and `toComplex` projects
$\mathbb{C}_\infty$ back to $\mathbb{C}$ by sending $\infty \mapsto 0$.

## Main declarations

* `Papers.arxiv_2606_20358.EComplex` — the extended complex plane `Option ℂ`.
* `Papers.arxiv_2606_20358.EComplex.infty` — the point at infinity `none` (scoped notation `∞`).
* `Papers.arxiv_2606_20358.EComplex.add`, `neg`, `sub`, `mul`, `inv`, `div` — extended complex
  arithmetic operations and their algebraic typeclass instances.
* `Papers.arxiv_2606_20358.EComplex.toComplex` — projection `EComplex → ℂ` sending `∞` to `0`.

## Source correspondence

* Section 3 (`sec:EComplex`), `EComplex`, `add`, `toComplex`, and extended complex arithmetic.
-/

@[expose] public section

namespace Papers.arxiv_2606_20358

/-- The extended complex plane $\mathbb{C}_\infty = \mathbb{C} \cup \{\infty\}$, represented as
`Option ℂ` where `some z` is a finite complex number and `none` is the point at infinity. -/
abbrev EComplex := Option ℂ

namespace EComplex

/-- The point at infinity $\infty \in \mathbb{C}_\infty$. -/
@[match_pattern]
def infty : EComplex := none

@[inherit_doc]
scoped notation "∞" => EComplex.infty

/-- Scoped zero element `(0 : ℂ)` on `EComplex`. -/
scoped instance : Zero EComplex := ⟨(0 : ℂ)⟩

/-- Scoped unit element `(1 : ℂ)` on `EComplex`. -/
scoped instance : One EComplex := ⟨(1 : ℂ)⟩

/-- Coercion from `ℂ` to `EComplex` is injective. -/
theorem coe_injective : Function.Injective ((↑) : ℂ → EComplex) :=
  Option.some_injective ℂ

theorem coe_inj {z w : ℂ} : ((z : EComplex) = (w : EComplex)) ↔ z = w :=
  Option.some_inj

@[simp]
theorem coe_ne_infty (z : ℂ) : (z : EComplex) ≠ ∞ :=
  Option.some_ne_none z

@[simp]
theorem infty_ne_coe (z : ℂ) : ∞ ≠ (z : EComplex) :=
  (coe_ne_infty z).symm

/-- Every element of `EComplex` is either `∞` or the coercion of a complex number. -/
theorem eq_infty_or_exists_coe (z : EComplex) : z = ∞ ∨ ∃ w : ℂ, z = (w : EComplex) := by
  cases z with
  | none => exact Or.inl rfl
  | some w => exact Or.inr ⟨w, rfl⟩

/-- Addition on `EComplex`, returning `∞` whenever either summand is `∞`. -/
def add : EComplex → EComplex → EComplex
  | ∞, ∞ => ∞
  | (_ : ℂ), ∞ => ∞
  | ∞, (_ : ℂ) => ∞
  | (z : ℂ), (w : ℂ) => ((z + w : ℂ) : EComplex)

/-- Negation on `EComplex`, fixing `∞`. -/
def neg : EComplex → EComplex
  | ∞ => ∞
  | (z : ℂ) => ((-z : ℂ) : EComplex)

/-- Subtraction on `EComplex`, returning `∞` whenever either operand is `∞`. -/
def sub : EComplex → EComplex → EComplex
  | ∞, ∞ => ∞
  | (_ : ℂ), ∞ => ∞
  | ∞, (_ : ℂ) => ∞
  | (z : ℂ), (w : ℂ) => ((z - w : ℂ) : EComplex)

/-- Multiplication on `EComplex`, with $z \cdot \infty = \infty \cdot z = \infty$ for all
$z \in \mathbb{C}_\infty$ (including $0 \cdot \infty = \infty$ and
$\infty \cdot \infty = \infty$). -/
def mul : EComplex → EComplex → EComplex
  | ∞, ∞ => ∞
  | (_ : ℂ), ∞ => ∞
  | ∞, (_ : ℂ) => ∞
  | (z : ℂ), (w : ℂ) => ((z * w : ℂ) : EComplex)

/-- Multiplicative inversion on `EComplex`, sending `∞ ↦ 0` and `0 ↦ ∞`. -/
noncomputable def inv : EComplex → EComplex
  | ∞ => (0 : ℂ)
  | (z : ℂ) => if z = 0 then ∞ else ((z⁻¹ : ℂ) : EComplex)

/-- Division on `EComplex`, sending `∞ / _ ↦ ∞`, `z / ∞ ↦ 0` for `z : ℂ`, and `z / 0 ↦ ∞`. -/
noncomputable def div : EComplex → EComplex → EComplex
  | ∞, _ => ∞
  | (_ : ℂ), ∞ => (0 : ℂ)
  | (z : ℂ), (w : ℂ) => if w = 0 then ∞ else ((z / w : ℂ) : EComplex)

/-- Scoped addition instance on `EComplex`. -/
scoped instance : Add EComplex := ⟨add⟩
/-- Scoped negation instance on `EComplex`. -/
scoped instance : Neg EComplex := ⟨neg⟩
/-- Scoped subtraction instance on `EComplex`. -/
scoped instance : Sub EComplex := ⟨sub⟩
/-- Scoped multiplication instance on `EComplex`. -/
scoped instance : Mul EComplex := ⟨mul⟩
/-- Scoped multiplicative inverse instance on `EComplex`. -/
noncomputable scoped instance : Inv EComplex := ⟨inv⟩
/-- Scoped division instance on `EComplex`. -/
noncomputable scoped instance : Div EComplex := ⟨div⟩

/-- Projection from `EComplex` back to `ℂ`, sending `∞` to `0`. -/
def toComplex : EComplex → ℂ
  | ∞ => 0
  | (z : ℂ) => z

@[scoped simp]
theorem zero_def : (0 : EComplex) = ((0 : ℂ) : EComplex) := rfl

@[scoped simp]
theorem one_def : (1 : EComplex) = ((1 : ℂ) : EComplex) := rfl

@[scoped simp]
theorem coe_add (z w : ℂ) : ((z : EComplex) + (w : EComplex)) = ((z + w : ℂ) : EComplex) := rfl

@[scoped simp]
theorem add_infty (z : EComplex) : z + ∞ = ∞ := by
  cases z <;> rfl

@[scoped simp]
theorem infty_add (z : EComplex) : ∞ + z = ∞ := by
  cases z <;> rfl

@[scoped simp]
theorem coe_neg (z : ℂ) : -(z : EComplex) = ((-z : ℂ) : EComplex) := rfl

@[scoped simp]
theorem neg_infty : -(∞ : EComplex) = ∞ := rfl

@[scoped simp]
theorem coe_sub (z w : ℂ) : ((z : EComplex) - (w : EComplex)) = ((z - w : ℂ) : EComplex) := rfl

@[scoped simp]
theorem sub_infty (z : EComplex) : z - ∞ = ∞ := by
  cases z <;> rfl

@[scoped simp]
theorem infty_sub (z : EComplex) : ∞ - z = ∞ := by
  cases z <;> rfl

/-- Subtraction on `EComplex` coincides with addition of the negation. -/
theorem sub_eq_add_neg (z w : EComplex) : z - w = z + -w := by
  cases z <;> cases w <;> rfl

@[scoped simp]
theorem coe_mul (z w : ℂ) : ((z : EComplex) * (w : EComplex)) = ((z * w : ℂ) : EComplex) := rfl

@[scoped simp]
theorem mul_infty (z : EComplex) : z * ∞ = ∞ := by
  cases z <;> rfl

@[scoped simp]
theorem infty_mul (z : EComplex) : ∞ * z = ∞ := by
  cases z <;> rfl

@[scoped simp]
theorem inv_infty : (∞ : EComplex)⁻¹ = ((0 : ℂ) : EComplex) := rfl

@[scoped simp]
theorem inv_zero_coe : ((0 : ℂ) : EComplex)⁻¹ = ∞ := by
  change inv (some 0) = ∞
  simp [inv]

theorem inv_zero : (0 : EComplex)⁻¹ = ∞ :=
  inv_zero_coe

theorem coe_inv {z : ℂ} (hz : z ≠ 0) : ((z : EComplex))⁻¹ = ((z⁻¹ : ℂ) : EComplex) := by
  change inv (some z) = some z⁻¹
  simp [inv, hz]

@[scoped simp]
theorem inv_inv (z : EComplex) : z⁻¹⁻¹ = z := by
  cases z with
  | none =>
    change (∞ : EComplex)⁻¹⁻¹ = ∞
    simp
  | some w =>
    by_cases hw : w = 0
    · subst hw; simp
    · simp [coe_inv hw, coe_inv (inv_ne_zero hw)]

@[scoped simp]
theorem infty_div (z : EComplex) : ∞ / z = ∞ := rfl

@[scoped simp]
theorem coe_div_infty (z : ℂ) : (z : EComplex) / ∞ = ((0 : ℂ) : EComplex) := rfl

@[scoped simp]
theorem coe_div_zero (z : ℂ) : (z : EComplex) / ((0 : ℂ) : EComplex) = ∞ := by
  change div (some z) (some 0) = ∞
  simp [div]

theorem coe_div {z w : ℂ} (hw : w ≠ 0) :
    ((z : EComplex) / (w : EComplex)) = ((z / w : ℂ) : EComplex) := by
  change div (some z) (some w) = some (z / w)
  simp [div, hw]

/-- Division of a finite complex number by any element of `EComplex` equals multiplication by its
inverse. -/
theorem coe_div_eq_mul_inv (z : ℂ) (w : EComplex) : (z : EComplex) / w = (z : EComplex) * w⁻¹ := by
  cases w with
  | none =>
    change (z : EComplex) / ∞ = (z : EComplex) * (∞ : EComplex)⁻¹
    simp
  | some u =>
    by_cases hu : u = 0
    · subst hu; simp
    · simp [coe_div hu, coe_inv hu, div_eq_mul_inv]

/-- Addition on `EComplex` is commutative. -/
theorem add_comm (z w : EComplex) : z + w = w + z := by
  cases z <;> cases w <;> (try rfl)
  exact congrArg Option.some (by ring)

/-- Addition on `EComplex` is associative. -/
theorem add_assoc (z w u : EComplex) : (z + w) + u = z + (w + u) := by
  cases z <;> cases w <;> cases u <;> (try rfl)
  exact congrArg Option.some (by ring)

/-- Zero is an additive identity on `EComplex`. -/
theorem add_zero (z : EComplex) : z + 0 = z := by
  cases z <;> (try rfl)
  exact congrArg Option.some (by ring)

@[scoped simp]
theorem add_zero_coe (z : EComplex) : z + ((0 : ℂ) : EComplex) = z :=
  add_zero z

/-- Zero is a left additive identity on `EComplex`. -/
theorem zero_add (z : EComplex) : 0 + z = z := by
  cases z <;> (try rfl)
  exact congrArg Option.some (by ring)

@[scoped simp]
theorem zero_add_coe (z : EComplex) : ((0 : ℂ) : EComplex) + z = z :=
  zero_add z

/-- Multiplication on `EComplex` is commutative. -/
theorem mul_comm (z w : EComplex) : z * w = w * z := by
  cases z <;> cases w <;> (try rfl)
  exact congrArg Option.some (by ring)

/-- Multiplication on `EComplex` is associative. -/
theorem mul_assoc (z w u : EComplex) : (z * w) * u = z * (w * u) := by
  cases z <;> cases w <;> cases u <;> (try rfl)
  exact congrArg Option.some (by ring)

/-- One is a multiplicative identity on `EComplex`. -/
theorem mul_one (z : EComplex) : z * 1 = z := by
  cases z <;> (try rfl)
  exact congrArg Option.some (by ring)

@[scoped simp]
theorem mul_one_coe (z : EComplex) : z * ((1 : ℂ) : EComplex) = z :=
  mul_one z

/-- One is a left multiplicative identity on `EComplex`. -/
theorem one_mul (z : EComplex) : 1 * z = z := by
  cases z <;> (try rfl)
  exact congrArg Option.some (by ring)

@[scoped simp]
theorem one_mul_coe (z : EComplex) : ((1 : ℂ) : EComplex) * z = z :=
  one_mul z

@[simp]
theorem toComplex_infty : toComplex ∞ = 0 := rfl

@[simp]
theorem toComplex_coe (z : ℂ) : toComplex (z : EComplex) = z := rfl

/-- On finite points, `toComplex` is a right inverse to the coercion `ℂ → EComplex`. -/
theorem coe_toComplex_of_ne_infty {z : EComplex} (hz : z ≠ ∞) :
    ((toComplex z : ℂ) : EComplex) = z := by
  cases z with
  | none => exact absurd rfl hz
  | some w => rfl

end EComplex

end Papers.arxiv_2606_20358
