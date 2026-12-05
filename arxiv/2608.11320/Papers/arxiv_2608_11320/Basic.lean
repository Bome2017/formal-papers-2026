module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Filmus, Anqi Li, Dor Minzer, "An FKN
   Theorem for the Binary Grassmann Scheme", arXiv:2608.11320 (v1),
   https://arxiv.org/abs/2608.11320v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.FiniteDimensional.GrassmannScheme

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.Positivity

/-!
# Expectations, Inner Products, Norms, and Variance on the Binary Grassmann Scheme

This module sets up the normalized uniform probability measure, $L^2$ inner product, $L^1$ and
$L^2$ norms, and variance on the binary Grassmann scheme $\mathcal{G}_\ell(V)$ over $\mathbb{F}_2$
for Yuval Filmus, Anqi Li, and Dor Minzer, *An FKN Theorem for the Binary Grassmann Scheme*,
`arXiv:2608.11320v1`.

## Main declarations

- `Papers.arxiv_2608_11320.expect`: normalized uniform expectation on
  `Grassmannian (ZMod 2) ℓ V`.
- `Papers.arxiv_2608_11320.probInner`: normalized $L^2$ inner product
  $\langle f, g \rangle = \mathbb{E}_L[f(L) g(L)]$ on `GrassmannScheme.Space (ZMod 2) V ℓ`.
- `Papers.arxiv_2608_11320.l1Norm`, `Papers.arxiv_2608_11320.l2NormSq`,
  `Papers.arxiv_2608_11320.l2Norm`: normalized $L^1$ norm, squared $L^2$ norm, and $L^2$ norm.
- `Papers.arxiv_2608_11320.variance`: variance
  $\mathrm{var}(f) = \mathbb{E}[(f - \mathbb{E}[f])^2]$ and Boolean variance inequalities.

## Source correspondence

- `main.tex` (`arXiv:2608.11320v1`):
  - Section 1.1 (`main.tex:123-129`): `expect`, `probInner`, `l1Norm`, `l2NormSq`, `l2Norm`,
    `variance`.

## Formalization notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_11320

open scoped BigOperators Finset
open GrassmannScheme

section GrassmannNormsAndExpectation

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]

/-- Positivity of `Fintype.card (Grassmannian (ZMod 2) ℓ V)` when `ℓ ≤ finrank (ZMod 2) V`. -/
theorem card_grassmannian_pos {ℓ : ℕ} (hℓn : ℓ ≤ Module.finrank (ZMod 2) V) :
    0 < Fintype.card (Grassmannian (ZMod 2) ℓ V) := by
  rw [card_grassmannian, ZMod.card 2]
  exact Nat.qBinom_pos 2 hℓn

/-- Real positivity of `(Fintype.card (Grassmannian (ZMod 2) ℓ V) : ℝ)` when
`ℓ ≤ finrank (ZMod 2) V`. -/
theorem card_grassmannian_pos_real {ℓ : ℕ} (hℓn : ℓ ≤ Module.finrank (ZMod 2) V) :
    (0 : ℝ) < (Fintype.card (Grassmannian (ZMod 2) ℓ V) : ℝ) :=
  Nat.cast_pos.mpr (card_grassmannian_pos hℓn)

/-- Normalized uniform expectation $\mathbb{E}_{L \in \sqbinom{V}{\ell}}[f(L)]$ on
$\mathcal{G}_\ell(V)$. -/
def expect {ℓ : ℕ} (f : Grassmannian (ZMod 2) ℓ V → ℝ) : ℝ :=
  (Fintype.card (Grassmannian (ZMod 2) ℓ V) : ℝ)⁻¹ * ∑ L : Grassmannian (ZMod 2) ℓ V, f L

/-- Definitional unfolding of `expect`. -/
theorem expect_def {ℓ : ℕ} (f : Grassmannian (ZMod 2) ℓ V → ℝ) :
    expect f =
      (Fintype.card (Grassmannian (ZMod 2) ℓ V) : ℝ)⁻¹ *
        ∑ L : Grassmannian (ZMod 2) ℓ V, f L := by
  rfl

@[simp, grind =]
theorem expect_zero {ℓ : ℕ} : expect (0 : Grassmannian (ZMod 2) ℓ V → ℝ) = 0 := by
  simp [expect_def]

/-- Expectation of a constant function equals the constant when $\ell \le \dim V$. -/
theorem expect_const {ℓ : ℕ} (hℓn : ℓ ≤ Module.finrank (ZMod 2) V) (c : ℝ) :
    expect (fun _ : Grassmannian (ZMod 2) ℓ V ↦ c) = c := by
  rw [expect_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (card_grassmannian_pos_real hℓn).ne', one_mul]

/-- Additivity of `expect`. -/
theorem expect_add {ℓ : ℕ} (f g : Grassmannian (ZMod 2) ℓ V → ℝ) :
    expect (fun L ↦ f L + g L) = expect f + expect g := by
  simp [expect_def, Finset.sum_add_distrib, mul_add]

/-- Subtractivity of `expect`. -/
theorem expect_sub {ℓ : ℕ} (f g : Grassmannian (ZMod 2) ℓ V → ℝ) :
    expect (fun L ↦ f L - g L) = expect f - expect g := by
  simp [expect_def, Finset.sum_sub_distrib, mul_sub]

/-- Scalar homogeneity of `expect`. -/
theorem expect_smul {ℓ : ℕ} (c : ℝ) (f : Grassmannian (ZMod 2) ℓ V → ℝ) :
    expect (fun L ↦ c * f L) = c * expect f := by
  simp [expect_def, ← Finset.mul_sum, mul_left_comm]

/-- Negation pulls out of `expect`. -/
theorem expect_neg {ℓ : ℕ} (f : Grassmannian (ZMod 2) ℓ V → ℝ) :
    expect (fun L ↦ -f L) = -expect f := by
  simp [expect_def, Finset.sum_neg_distrib]

/-- Nonnegativity of `expect` for pointwise nonnegative functions. -/
theorem expect_nonneg {ℓ : ℕ} {f : Grassmannian (ZMod 2) ℓ V → ℝ} (hf : ∀ L, 0 ≤ f L) :
    0 ≤ expect f := by
  rw [expect_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun L _ ↦ hf L)

/-- Pointwise monotonicity of `expect`. -/
theorem expect_mono {ℓ : ℕ} {f g : Grassmannian (ZMod 2) ℓ V → ℝ} (hfg : ∀ L, f L ≤ g L) :
    expect f ≤ expect g := by
  rw [expect_def, expect_def]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun L _ ↦ hfg L)
    (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Upper bound `expect f ≤ 1` when `f ≤ 1` pointwise. -/
theorem expect_le_one {ℓ : ℕ} (hℓn : ℓ ≤ Module.finrank (ZMod 2) V)
    {f : Grassmannian (ZMod 2) ℓ V → ℝ} (hf : ∀ L, f L ≤ 1) : expect f ≤ 1 :=
  (expect_mono hf).trans_eq (expect_const hℓn 1)

/-- Expectation of the Boolean complement `1 - f`. -/
theorem expect_one_sub {ℓ : ℕ} (hℓn : ℓ ≤ Module.finrank (ZMod 2) V)
    (f : Grassmannian (ZMod 2) ℓ V → ℝ) :
    expect (fun L ↦ 1 - f L) = 1 - expect f := by
  rw [expect_sub, expect_const hℓn]

/-- Sum over a finite family of subspaces scaled to `expect`. -/
theorem expect_sum_finset {α : Type*} {ℓ : ℕ} (s : Finset α)
    (f : α → Grassmannian (ZMod 2) ℓ V → ℝ) :
    expect (fun L ↦ ∑ x ∈ s, f x L) = ∑ x ∈ s, expect (f x) := by
  simp only [expect_def, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- A Boolean-valued function with zero expectation vanishes everywhere when $\ell \le \dim V$. -/
theorem eq_zero_of_boolean_expect_eq_zero {ℓ : ℕ} (hℓn : ℓ ≤ Module.finrank (ZMod 2) V)
    {f : Grassmannian (ZMod 2) ℓ V → ℝ} (hf_bool : ∀ L, f L = 0 ∨ f L = 1)
    (h0 : expect f = 0) : ∀ L, f L = 0 := by
  intro L
  rw [expect_def, mul_eq_zero] at h0
  rcases h0 with hinv | hsum
  · exact absurd hinv (inv_ne_zero (card_grassmannian_pos_real hℓn).ne')
  · exact (Finset.sum_eq_zero_iff_of_nonneg (fun A _ ↦ by
      rcases hf_bool A with h | h <;> linarith)).mp hsum L (Finset.mem_univ L)

/-- A Boolean-valued function taking value `1` somewhere has positive expectation. -/
theorem expect_pos_of_boolean_exists {ℓ : ℕ} (hℓn : ℓ ≤ Module.finrank (ZMod 2) V)
    {f : Grassmannian (ZMod 2) ℓ V → ℝ} (hf_bool : ∀ L, f L = 0 ∨ f L = 1)
    (hex : ∃ L, f L = 1) : 0 < expect f := by
  obtain ⟨L₀, hL₀⟩ := hex
  rw [expect_def]
  refine mul_pos (inv_pos.mpr (card_grassmannian_pos_real hℓn)) ?_
  exact Finset.sum_pos' (fun A _ ↦ by rcases hf_bool A with h | h <;> linarith)
    ⟨L₀, Finset.mem_univ _, by linarith⟩

/-- Normalized probabilistic $L^2$ inner product $\langle f, g \rangle = \mathbb{E}_L[f(L) g(L)]$
on `GrassmannScheme.Space (ZMod 2) V ℓ`. -/
def probInner {ℓ : ℕ} (f g : Space (ZMod 2) V ℓ) : ℝ :=
  expect (fun L ↦ f L * g L)

/-- Definitional unfolding of `probInner`. -/
theorem probInner_def {ℓ : ℕ} (f g : Space (ZMod 2) V ℓ) :
    probInner f g = expect (fun L ↦ f L * g L) := by
  rfl

/-- Symmetry of `probInner`. -/
theorem probInner_comm {ℓ : ℕ} (f g : Space (ZMod 2) V ℓ) : probInner f g = probInner g f := by
  simp only [probInner_def]; congr 1; ext L; ring

/-- Relation between `probInner` and the Euclidean inner product on `GrassmannScheme.Space`. -/
theorem probInner_eq_card_inv_mul_inner {ℓ : ℕ} (f g : Space (ZMod 2) V ℓ) :
    probInner f g =
      (Fintype.card (Grassmannian (ZMod 2) ℓ V) : ℝ)⁻¹ *
        @inner ℝ (Space (ZMod 2) V ℓ) _ f g := by
  rw [probInner_def, expect_def, inner_space_eq_sum]

/-- Nonnegativity of `probInner f f`. -/
theorem probInner_self_nonneg {ℓ : ℕ} (f : Space (ZMod 2) V ℓ) : 0 ≤ probInner f f :=
  expect_nonneg fun L ↦ mul_self_nonneg (f L)

/-- Left additivity of `probInner`. -/
theorem probInner_add_left {ℓ : ℕ} (f₁ f₂ g : Space (ZMod 2) V ℓ) :
    probInner (f₁ + f₂) g = probInner f₁ g + probInner f₂ g := by
  simp only [probInner_def, PiLp.add_apply, add_mul, expect_add]

/-- Right additivity of `probInner`. -/
theorem probInner_add_right {ℓ : ℕ} (f g₁ g₂ : Space (ZMod 2) V ℓ) :
    probInner f (g₁ + g₂) = probInner f g₁ + probInner f g₂ := by
  simp only [probInner_def, PiLp.add_apply, mul_add, expect_add]

/-- Left subtractivity of `probInner`. -/
theorem probInner_sub_left {ℓ : ℕ} (f₁ f₂ g : Space (ZMod 2) V ℓ) :
    probInner (f₁ - f₂) g = probInner f₁ g - probInner f₂ g := by
  simp only [probInner_def, PiLp.sub_apply, sub_mul, expect_sub]

/-- Right subtractivity of `probInner`. -/
theorem probInner_sub_right {ℓ : ℕ} (f g₁ g₂ : Space (ZMod 2) V ℓ) :
    probInner f (g₁ - g₂) = probInner f g₁ - probInner f g₂ := by
  simp only [probInner_def, PiLp.sub_apply, mul_sub, expect_sub]

/-- Left scalar homogeneity of `probInner`. -/
theorem probInner_smul_left {ℓ : ℕ} (c : ℝ) (f g : Space (ZMod 2) V ℓ) :
    probInner (c • f) g = c * probInner f g := by
  simp only [probInner_def, PiLp.smul_apply, smul_eq_mul, mul_assoc, expect_smul]

/-- Right scalar homogeneity of `probInner`. -/
theorem probInner_smul_right {ℓ : ℕ} (c : ℝ) (f g : Space (ZMod 2) V ℓ) :
    probInner f (c • g) = c * probInner f g := by
  simp only [probInner_def, PiLp.smul_apply, smul_eq_mul, mul_left_comm (f _), expect_smul]

/-- Normalized $L^1$ norm $\|f\|_1 = \mathbb{E}_L[|f(L)|]$ on $\mathcal{G}_\ell(V)$. -/
def l1Norm {ℓ : ℕ} (f : Grassmannian (ZMod 2) ℓ V → ℝ) : ℝ :=
  expect (fun L ↦ |f L|)

/-- Definitional unfolding of `l1Norm`. -/
theorem l1Norm_def {ℓ : ℕ} (f : Grassmannian (ZMod 2) ℓ V → ℝ) :
    l1Norm f = expect (fun L ↦ |f L|) := by
  rfl

/-- Nonnegativity of `l1Norm`. -/
theorem l1Norm_nonneg {ℓ : ℕ} (f : Grassmannian (ZMod 2) ℓ V → ℝ) : 0 ≤ l1Norm f :=
  expect_nonneg fun L ↦ abs_nonneg (f L)

@[simp, grind =]
theorem l1Norm_zero {ℓ : ℕ} : l1Norm (0 : Grassmannian (ZMod 2) ℓ V → ℝ) = 0 := by
  simp [l1Norm_def, expect_def]

/-- Symmetry of `l1Norm (f - g)`. -/
theorem l1Norm_sub_comm {ℓ : ℕ} (f g : Grassmannian (ZMod 2) ℓ V → ℝ) :
    l1Norm (fun L ↦ f L - g L) = l1Norm (fun L ↦ g L - f L) := by
  simp only [l1Norm_def, abs_sub_comm]

/-- Triangle inequality for `l1Norm`. -/
theorem l1Norm_add_le {ℓ : ℕ} (f g : Grassmannian (ZMod 2) ℓ V → ℝ) :
    l1Norm (fun L ↦ f L + g L) ≤ l1Norm f + l1Norm g := by
  rw [l1Norm_def, l1Norm_def, l1Norm_def, ← expect_add]
  exact expect_mono fun L ↦ abs_add_le (f L) (g L)

/-- Triangle inequality for `l1Norm` difference via an intermediate function `h`. -/
theorem l1Norm_sub_le {ℓ : ℕ} (f g h : Grassmannian (ZMod 2) ℓ V → ℝ) :
    l1Norm (fun L ↦ f L - h L) ≤ l1Norm (fun L ↦ f L - g L) + l1Norm (fun L ↦ g L - h L) := by
  have heq : (fun L ↦ f L - h L) = fun L ↦ (f L - g L) + (g L - h L) := by
    ext L; ring
  rw [heq]
  exact l1Norm_add_le _ _

/-- Expectation difference is bounded by `l1Norm`. -/
theorem abs_expect_sub_le_l1Norm {ℓ : ℕ} (f g : Grassmannian (ZMod 2) ℓ V → ℝ) :
    |expect f - expect g| ≤ l1Norm (fun L ↦ f L - g L) := by
  rw [← expect_sub, expect_def, l1Norm_def, expect_def, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
    (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Normalized squared $L^2$ norm $\|f\|_2^2 = \mathbb{E}_L[f(L)^2]$ on $\mathcal{G}_\ell(V)$. -/
def l2NormSq {ℓ : ℕ} (f : Grassmannian (ZMod 2) ℓ V → ℝ) : ℝ :=
  expect (fun L ↦ (f L) ^ 2)

/-- Normalized $L^2$ norm $\|f\|_2 = \sqrt{\mathbb{E}_L[f(L)^2]}$ on $\mathcal{G}_\ell(V)$. -/
def l2Norm {ℓ : ℕ} (f : Grassmannian (ZMod 2) ℓ V → ℝ) : ℝ :=
  Real.sqrt (l2NormSq f)

/-- Definitional unfolding of `l2NormSq`. -/
theorem l2NormSq_def {ℓ : ℕ} (f : Grassmannian (ZMod 2) ℓ V → ℝ) :
    l2NormSq f = expect (fun L ↦ (f L) ^ 2) := by
  rfl

/-- Definitional unfolding of `l2Norm`. -/
theorem l2Norm_def {ℓ : ℕ} (f : Grassmannian (ZMod 2) ℓ V → ℝ) :
    l2Norm f = Real.sqrt (l2NormSq f) := by
  rfl

/-- Nonnegativity of `l2NormSq`. -/
theorem l2NormSq_nonneg {ℓ : ℕ} (f : Grassmannian (ZMod 2) ℓ V → ℝ) : 0 ≤ l2NormSq f :=
  expect_nonneg fun L ↦ sq_nonneg (f L)

/-- Nonnegativity of `l2Norm`. -/
theorem l2Norm_nonneg {ℓ : ℕ} (f : Grassmannian (ZMod 2) ℓ V → ℝ) : 0 ≤ l2Norm f :=
  Real.sqrt_nonneg _

@[simp, grind =]
theorem l2NormSq_zero {ℓ : ℕ} : l2NormSq (0 : Grassmannian (ZMod 2) ℓ V → ℝ) = 0 := by
  simp [l2NormSq_def, expect_def]

@[simp, grind =]
theorem l2Norm_zero {ℓ : ℕ} : l2Norm (0 : Grassmannian (ZMod 2) ℓ V → ℝ) = 0 := by
  simp [l2Norm_def]

/-- Squaring `l2Norm` recovers `l2NormSq`. -/
theorem l2Norm_sq {ℓ : ℕ} (f : Grassmannian (ZMod 2) ℓ V → ℝ) :
    (l2Norm f) ^ 2 = l2NormSq f :=
  Real.sq_sqrt (l2NormSq_nonneg f)

/-- `l2NormSq` equals `probInner f f`. -/
theorem l2NormSq_eq_probInner_self {ℓ : ℕ} (f : Space (ZMod 2) V ℓ) :
    l2NormSq ⇑f = probInner f f := by
  rw [l2NormSq_def, probInner_def]
  congr 1; ext L; ring

/-- `l2NormSq` equals the Euclidean norm squared divided by $|\mathcal{G}_\ell(V)|$. -/
theorem l2NormSq_eq_card_inv_mul_norm_sq {ℓ : ℕ} (f : Space (ZMod 2) V ℓ) :
    l2NormSq ⇑f = (Fintype.card (Grassmannian (ZMod 2) ℓ V) : ℝ)⁻¹ * ‖f‖ ^ 2 := by
  rw [l2NormSq_eq_probInner_self, probInner_eq_card_inv_mul_inner, real_inner_self_eq_norm_sq]

/-- Symmetry of `l2NormSq (f - g)`. -/
theorem l2NormSq_sub_comm {ℓ : ℕ} (f g : Grassmannian (ZMod 2) ℓ V → ℝ) :
    l2NormSq (fun L ↦ f L - g L) = l2NormSq (fun L ↦ g L - f L) := by
  simp only [l2NormSq_def]; congr 1; ext L; ring

/-- For $\{0, 1\}$-valued functions, $\|f\|_2^2 = \mathbb{E}[f]$. -/
theorem l2NormSq_eq_expect_of_boolean {ℓ : ℕ} {f : Grassmannian (ZMod 2) ℓ V → ℝ}
    (hf : ∀ L, f L = 0 ∨ f L = 1) : l2NormSq f = expect f := by
  rw [l2NormSq_def]; congr 1; ext L; rcases hf L with h | h <;> simp [h]

/-- Monotonicity of `l2NormSq` under pointwise absolute-value bounds. -/
theorem l2NormSq_mono {ℓ : ℕ} {f g : Grassmannian (ZMod 2) ℓ V → ℝ}
    (hfg : ∀ L, |f L| ≤ |g L|) : l2NormSq f ≤ l2NormSq g := by
  rw [l2NormSq_def, l2NormSq_def]
  refine expect_mono fun L ↦ ?_
  rw [← sq_abs (f L), ← sq_abs (g L)]
  exact pow_le_pow_left₀ (abs_nonneg _) (hfg L) 2

/-- Monotonicity of `l2Norm` under pointwise absolute-value bounds. -/
theorem l2Norm_mono {ℓ : ℕ} {f g : Grassmannian (ZMod 2) ℓ V → ℝ}
    (hfg : ∀ L, |f L| ≤ |g L|) : l2Norm f ≤ l2Norm g :=
  Real.sqrt_le_sqrt (l2NormSq_mono hfg)

/-- Algebraic inequality `l2NormSq (f + g) ≤ 2 * l2NormSq f + 2 * l2NormSq g`. -/
theorem l2NormSq_add_le_two_mul {ℓ : ℕ} (f g : Grassmannian (ZMod 2) ℓ V → ℝ) :
    l2NormSq (fun L ↦ f L + g L) ≤ 2 * l2NormSq f + 2 * l2NormSq g := by
  simp only [l2NormSq_def, ← expect_smul, ← expect_add]
  refine expect_mono fun L ↦ ?_
  nlinarith [sq_nonneg (f L - g L)]

/-- Algebraic inequality `l2NormSq (f - g) ≤ 2 * l2NormSq f + 2 * l2NormSq g`. -/
theorem l2NormSq_sub_le_two_mul {ℓ : ℕ} (f g : Grassmannian (ZMod 2) ℓ V → ℝ) :
    l2NormSq (fun L ↦ f L - g L) ≤ 2 * l2NormSq f + 2 * l2NormSq g := by
  have heq : (fun L ↦ f L - g L) = fun L ↦ f L + (-g L) := by ext L; ring
  rw [heq]
  refine (l2NormSq_add_le_two_mul f (fun L ↦ -g L)).trans_eq ?_
  simp [l2NormSq_def]

/-- Cauchy–Schwarz inequality for `probInner`. -/
theorem abs_probInner_le_l2Norm_mul_l2Norm {ℓ : ℕ} (f g : Space (ZMod 2) V ℓ) :
    |probInner f g| ≤ l2Norm ⇑f * l2Norm ⇑g := by
  rw [probInner_def, l2Norm_def, l2Norm_def, l2NormSq_def, l2NormSq_def, expect_def, expect_def,
    expect_def, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Grassmannian (ZMod 2) ℓ V))
    (fun L ↦ |f L|) (fun L ↦ |g L|)
  have habs_sum : |∑ L : Grassmannian (ZMod 2) ℓ V, f L * g L| ≤
      ∑ L : Grassmannian (ZMod 2) ℓ V, |f L| * |g L| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
    exact Finset.sum_congr rfl fun L _ ↦ abs_mul _ _
  have hsq : |∑ L : Grassmannian (ZMod 2) ℓ V, f L * g L| ^ 2 ≤
      (∑ L : Grassmannian (ZMod 2) ℓ V, f L ^ 2) *
        (∑ L : Grassmannian (ZMod 2) ℓ V, g L ^ 2) := by
    calc |∑ L, f L * g L| ^ 2 ≤ (∑ L, |f L| * |g L|) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) habs_sum 2
      _ ≤ (∑ L, |f L| ^ 2) * ∑ L, |g L| ^ 2 := hcs
      _ = (∑ L, f L ^ 2) * ∑ L, g L ^ 2 := by simp only [sq_abs]
  have hc_nn : (0 : ℝ) ≤ (Fintype.card (Grassmannian (ZMod 2) ℓ V) : ℝ)⁻¹ :=
    inv_nonneg.mpr (Nat.cast_nonneg _)
  have hmul : ((Fintype.card (Grassmannian (ZMod 2) ℓ V) : ℝ)⁻¹ *
      |∑ L, f L * g L|) ^ 2 ≤
      ((Fintype.card (Grassmannian (ZMod 2) ℓ V) : ℝ)⁻¹ * ∑ L, f L ^ 2) *
      ((Fintype.card (Grassmannian (ZMod 2) ℓ V) : ℝ)⁻¹ * ∑ L, g L ^ 2) := by
    calc ((Fintype.card (Grassmannian (ZMod 2) ℓ V) : ℝ)⁻¹ * |∑ L, f L * g L|) ^ 2
        = ((Fintype.card (Grassmannian (ZMod 2) ℓ V) : ℝ)⁻¹) ^ 2 * |∑ L, f L * g L| ^ 2 := by
          ring
      _ ≤ ((Fintype.card (Grassmannian (ZMod 2) ℓ V) : ℝ)⁻¹) ^ 2 *
          ((∑ L, f L ^ 2) * ∑ L, g L ^ 2) := mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
      _ = ((Fintype.card (Grassmannian (ZMod 2) ℓ V) : ℝ)⁻¹ * ∑ L, f L ^ 2) *
          ((Fintype.card (Grassmannian (ZMod 2) ℓ V) : ℝ)⁻¹ * ∑ L, g L ^ 2) := by ring
  rw [← Real.sqrt_mul (mul_nonneg hc_nn (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
  exact (Real.le_sqrt_of_sq_le hmul)

/-- Cauchy–Schwarz comparison $\|f\|_1 \le \|f\|_2$. -/
theorem l1Norm_le_l2Norm {ℓ : ℕ} (hℓn : ℓ ≤ Module.finrank (ZMod 2) V)
    (f : Space (ZMod 2) V ℓ) : l1Norm ⇑f ≤ l2Norm ⇑f := by
  let af : Space (ZMod 2) V ℓ := WithLp.toLp 2 fun L ↦ |f L|
  let ones : Space (ZMod 2) V ℓ := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  have hinner : l1Norm ⇑f = |probInner af ones| := by
    rw [probInner_def, l1Norm_def, abs_of_nonneg (expect_nonneg fun L ↦ mul_nonneg (abs_nonneg _)
      (by norm_num))]
    congr 1; ext L; change |f L| = |f L| * 1; ring
  have haf : l2Norm ⇑af = l2Norm ⇑f := by
    simp only [l2Norm_def, l2NormSq_def]
    congr 2; ext L; change |f L| ^ 2 = (f L) ^ 2; rw [sq_abs]
  have hones : l2Norm ⇑ones = 1 := by
    rw [l2Norm_def, l2NormSq_def]
    have hex : expect (fun L ↦ (ones L) ^ 2) = 1 := by
      simpa [ones] using expect_const (V := V) hℓn 1
    rw [hex, Real.sqrt_one]
  calc l1Norm ⇑f = |probInner af ones| := hinner
    _ ≤ l2Norm ⇑af * l2Norm ⇑ones := abs_probInner_le_l2Norm_mul_l2Norm af ones
    _ = l2Norm ⇑f := by rw [haf, hones, mul_one]

/-- Expectation of `f * g` bounded by `l2Norm f * l2Norm g` for bare functions. -/
theorem abs_expect_mul_le_l2Norm_mul_l2Norm {ℓ : ℕ}
    (f g : Grassmannian (ZMod 2) ℓ V → ℝ) :
    |expect (fun L ↦ f L * g L)| ≤ l2Norm f * l2Norm g :=
  abs_probInner_le_l2Norm_mul_l2Norm (WithLp.toLp 2 f) (WithLp.toLp 2 g)

/-- For Boolean functions `f, g`, `l1Norm (f - g) = l2NormSq (f - g)`. -/
theorem l2NormSq_sub_eq_l1Norm_sub_of_boolean {ℓ : ℕ} {f g : Grassmannian (ZMod 2) ℓ V → ℝ}
    (hf : ∀ L, f L = 0 ∨ f L = 1) (hg : ∀ L, g L = 0 ∨ g L = 1) :
    l2NormSq (fun L ↦ f L - g L) = l1Norm (fun L ↦ f L - g L) := by
  rw [l2NormSq_def, l1Norm_def]
  congr 1; ext L
  rcases hf L with h1 | h1 <;> rcases hg L with h2 | h2 <;> simp [h1, h2]

/-- If `|f L| ≤ 1` pointwise, then `l2NormSq f ≤ l1Norm f`. -/
theorem l2NormSq_le_l1Norm_of_abs_le_one {ℓ : ℕ} {f : Grassmannian (ZMod 2) ℓ V → ℝ}
    (hf : ∀ L, |f L| ≤ 1) : l2NormSq f ≤ l1Norm f := by
  rw [l2NormSq_def, l1Norm_def]
  refine expect_mono fun L ↦ ?_
  rw [← sq_abs (f L), sq]
  exact mul_le_of_le_one_right (abs_nonneg _) (hf L)

/-- Variance $\mathrm{var}(f) = \mathbb{E}[(f - \mathbb{E}[f])^2]$ on $\mathcal{G}_\ell(V)$. -/
def variance {ℓ : ℕ} (f : Grassmannian (ZMod 2) ℓ V → ℝ) : ℝ :=
  expect (fun L ↦ (f L - expect f) ^ 2)

/-- Definitional unfolding of `variance`. -/
theorem variance_def {ℓ : ℕ} (f : Grassmannian (ZMod 2) ℓ V → ℝ) :
    variance f = expect (fun L ↦ (f L - expect f) ^ 2) := by
  rfl

/-- Nonnegativity of `variance`. -/
theorem variance_nonneg {ℓ : ℕ} (f : Grassmannian (ZMod 2) ℓ V → ℝ) : 0 ≤ variance f :=
  expect_nonneg fun _ ↦ sq_nonneg _

/-- Identity $\mathrm{var}(f) = \mathbb{E}[f^2] - \mathbb{E}[f]^2$ when $\ell \le \dim V$. -/
theorem variance_eq_l2NormSq_sub_expect_sq {ℓ : ℕ} (hℓn : ℓ ≤ Module.finrank (ZMod 2) V)
    (f : Grassmannian (ZMod 2) ℓ V → ℝ) :
    variance f = l2NormSq f - (expect f) ^ 2 := by
  rw [variance_def, l2NormSq_def]
  have hex : (fun L ↦ (f L - expect f) ^ 2) =
      fun L ↦ (f L) ^ 2 + (- (2 * expect f) * f L + (expect f) ^ 2) := by
    ext L; ring
  rw [hex, expect_add, expect_add, expect_smul, expect_const hℓn]
  ring

/-- Complement invariance of `variance`: $\mathrm{var}(1 - f) = \mathrm{var}(f)$. -/
theorem variance_one_sub {ℓ : ℕ} (hℓn : ℓ ≤ Module.finrank (ZMod 2) V)
    (f : Grassmannian (ZMod 2) ℓ V → ℝ) :
    variance (fun L ↦ 1 - f L) = variance f := by
  rw [variance_def, variance_def, expect_one_sub hℓn]
  congr 1; ext L; ring

/-- Variance never exceeds squared $L^2$ norm: $\mathrm{var}(f) \le \|f\|_2^2$. -/
theorem variance_le_l2NormSq {ℓ : ℕ} (hℓn : ℓ ≤ Module.finrank (ZMod 2) V)
    (f : Grassmannian (ZMod 2) ℓ V → ℝ) : variance f ≤ l2NormSq f := by
  rw [variance_eq_l2NormSq_sub_expect_sq hℓn]
  linarith [sq_nonneg (expect f)]

/-- For a Boolean function, $\mathrm{var}(f) = \mathbb{E}[f](1 - \mathbb{E}[f])$. -/
theorem variance_eq_expect_mul_one_sub_of_boolean {ℓ : ℕ} (hℓn : ℓ ≤ Module.finrank (ZMod 2) V)
    {f : Grassmannian (ZMod 2) ℓ V → ℝ} (hf : ∀ L, f L = 0 ∨ f L = 1) :
    variance f = expect f * (1 - expect f) := by
  rw [variance_eq_l2NormSq_sub_expect_sq hℓn, l2NormSq_eq_expect_of_boolean hf]
  ring

/-- For a Boolean function, $\mathrm{var}(f) \le \mathbb{E}[f]$. -/
theorem variance_le_expect_of_boolean {ℓ : ℕ} (hℓn : ℓ ≤ Module.finrank (ZMod 2) V)
    {f : Grassmannian (ZMod 2) ℓ V → ℝ} (hf : ∀ L, f L = 0 ∨ f L = 1) :
    variance f ≤ expect f := by
  rw [variance_eq_expect_mul_one_sub_of_boolean hℓn hf]
  have hnn : 0 ≤ expect f := expect_nonneg fun L ↦ by rcases hf L with h | h <;> linarith
  nlinarith [sq_nonneg (expect f)]

/-- For a Boolean function with $\mathbb{E}[f] \le 1/2$, $\mathbb{E}[f] \le 2\,\mathrm{var}(f)$. -/
theorem expect_le_two_mul_variance_of_boolean {ℓ : ℕ} (hℓn : ℓ ≤ Module.finrank (ZMod 2) V)
    {f : Grassmannian (ZMod 2) ℓ V → ℝ} (hf : ∀ L, f L = 0 ∨ f L = 1)
    (hhalf : expect f ≤ 1 / 2) : expect f ≤ 2 * variance f := by
  rw [variance_eq_expect_mul_one_sub_of_boolean hℓn hf]
  have hnn : 0 ≤ expect f := expect_nonneg fun L ↦ by rcases hf L with h | h <;> linarith
  nlinarith

/-- If a Boolean function has $\mathrm{var}(f) \le u$, then $\mathbb{E}[f] \le 2u$ or
$\mathbb{E}[f] \ge 1 - 2u$. -/
theorem expect_le_or_ge_of_variance_le {ℓ : ℕ} (hℓn : ℓ ≤ Module.finrank (ZMod 2) V)
    {f : Grassmannian (ZMod 2) ℓ V → ℝ} (hf : ∀ L, f L = 0 ∨ f L = 1) {u : ℝ}
    (hvar : variance f ≤ u) : expect f ≤ 2 * u ∨ 1 - 2 * u ≤ expect f := by
  by_cases hhalf : expect f ≤ 1 / 2
  · left
    exact (expect_le_two_mul_variance_of_boolean hℓn hf hhalf).trans (by linarith)
  · right
    have hf1 : ∀ L, 1 - f L = 0 ∨ 1 - f L = 1 := fun L ↦ by
      rcases hf L with h | h <;> [right; left] <;> linarith
    have hhalf1 : expect (fun L ↦ 1 - f L) ≤ 1 / 2 := by
      rw [expect_one_sub hℓn]; linarith
    have hle := expect_le_two_mul_variance_of_boolean hℓn hf1 hhalf1
    rw [expect_one_sub hℓn, variance_one_sub hℓn] at hle
    linarith

end GrassmannNormsAndExpectation

end Papers.arxiv_2608_11320
