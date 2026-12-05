module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan de Gier, Richard Kenyon, Michael
   Wheeler, Yuyang Zhou, "The five vertex model on a rectangle", arXiv:2606.22004 (v2),
   https://arxiv.org/abs/2606.22004, DOI: https://doi.org/10.4171/aihpd/240. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.NhdsWithin
public import Papers.arxiv_2606_22004.Model

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Field

/-!
# Asymmetric Five-Vertex Model: Stochastic Six-Vertex Origin and Limits

This module formalizes Appendix A (`main.tex`, lines 779-919) of
`arXiv:2606.22004` (`v2`), connecting the asymmetric five-vertex `L` and `R` matrices to the
stochastic six-vertex model (`q → 0` scaling limit) and to the Grothendieck vertex model
(`q = 0, β = α` specialization; Remark A.3 specifies `in the limit q → 0`, matching `q = 0` in
`stochasticDesymL_q_zero_eq_grothendieck` and `stochasticDesymR_q_zero_eq_grothendieck`).

## Main declarations

* `Papers.arxiv_2606_22004.stochasticR`, `ybe_stochasticR`: stochastic six-vertex `R`-matrix
  and its Yang-Baxter equation.
* `Papers.arxiv_2606_22004.ybe_desym_34`, `ybe_desym_56`, `ybe_desym_alpha`: Proposition A.1
  Yang-Baxter preserving desymmetrization and gauge transformations.
* `Papers.arxiv_2606_22004.stochasticDesymL`, `stochasticDesymR`, `ybe_stochasticDesym`:
  Corollary A.2 desymmetrized `L` and `R` matrices and mixed `LLR` Yang-Baxter equation.
* `Papers.arxiv_2606_22004.flippedStochasticL`, `flippedStochasticR`, `ybe_flippedStochastic`,
  `tendsto_flippedStochasticL`, `tendsto_flippedStochasticR`: arrow-flipped/rotated operators,
  `RLL` Yang-Baxter equation, and `q → 0` scaling limit along `𝓝[≠] (0 : ℂ)` to
  `weightW1 ... • lMatrix` and `rMatrix`.
* `Papers.arxiv_2606_22004.grothendieckL`, `grothendieckR`, `ybe_grothendieck`,
  `stochasticDesymL_q_zero_eq_grothendieck`, `stochasticDesymL_q_zero_one_eq_grothendieck`,
  `stochasticDesymR_q_zero_eq_grothendieck`: Remark A.3 (`main.tex:897-919`, explicitly
  specifying `in the limit q → 0`) Grothendieck `L` and `R` matrices, their Yang-Baxter
  equation, and `q = 0` specializations.

## Source correspondence

* Appendix A (`main.tex`, lines 779-919): stochastic weights,
  Proposition A.1 (`thm:desym`), Corollary A.2 (`eq:YBE-desym2`), arrow-flip/rotation scaling
  limit, and Remark A.3 (`main.tex:897-919`).
* `figures/weightsRed.pdf`, `figures/verticalYBEGreenYellow.pdf`, `figures/LYellow.pdf`,
  `figures/RGreen.pdf`, `figures/horizontalYangBaxterOneTwoThree.pdf`, `figures/LBlue.pdf`,
  `figures/RBlue.pdf` (under `arXiv:2606.22004`): graphical vertex weights
  (`eq:weights-stochastic-six`, `eq:L-yellow`, `eq:R-green`, flipped `L` and `R`) and
  `LLR`/`RLL` Yang-Baxter diagrams (`figures/RBlue.pdf` at `main.tex:889` displays corner
  weights `(1 - q) √(z/v) / (1 - q z/v)`).
-/

public section

namespace Papers.arxiv_2606_22004

section StochasticModel

variable {K : Type*} [Field K]

/-- Stochastic six-vertex `R`-matrix (`eq:weights-stochastic-six`) at anisotropy parameter `q`
and spectral ratio `t = v / u`:
weights `(1, 1, q(1 - t)/(1 - qt), (1 - t)/(1 - qt), (1 - q)/(1 - qt), (1 - q)t/(1 - qt))`. -/
def stochasticR (q t : K) : Matrix (Bool × Bool) (Bool × Bool) K :=
  let d := 1 - q * t
  sixVertexMatrix 1 1 (q * (1 - t) / d) ((1 - t) / d) ((1 - q) / d) ((1 - q) * t / d)

theorem stochasticR_def (q t : K) :
    stochasticR q t =
      let d := 1 - q * t
      sixVertexMatrix 1 1 (q * (1 - t) / d) ((1 - t) / d) ((1 - q) / d) ((1 - q) * t / d) := by
  rfl

@[simp]
theorem stochasticR_apply (q t : K) (o i : Bool × Bool) :
    stochasticR q t o i =
      match o, i with
      | (false, false), (false, false) => 1
      | (false, true),  (false, true)  => q * (1 - t) / (1 - q * t)
      | (false, true),  (true, false)  => (1 - q) / (1 - q * t)
      | (true, false),  (false, true)  => (1 - q) * t / (1 - q * t)
      | (true, false),  (true, false)  => (1 - t) / (1 - q * t)
      | (true, true),   (true, true)   => 1
      | _,              _              => 0 := by
  rcases o with ⟨_ | _, _ | _⟩ <;> rcases i with ⟨_ | _, _ | _⟩ <;>
    rw [stochasticR_def, sixVertexMatrix_apply]

private lemma ybe_stochasticR_ratios {q x s : K}
    (hx : 1 - q * x ≠ 0) (hxs : 1 - q * (x * s) ≠ 0) (hs : 1 - q * s ≠ 0) :
    embed12 (stochasticR q x) * embed13 (stochasticR q (x * s)) * embed23 (stochasticR q s) =
      embed23 (stochasticR q s) * embed13 (stochasticR q (x * s)) *
        embed12 (stochasticR q x) := by
  have key : ∀ dA dB dC : K, dA = 1 - q * x → dB = 1 - q * (x * s) → dC = 1 - q * s →
      dA ≠ 0 → dB ≠ 0 → dC ≠ 0 →
      embed12 (sixVertexMatrix 1 1 (q * (1 - x) / dA) ((1 - x) / dA)
          ((1 - q) / dA) ((1 - q) * x / dA)) *
        embed13 (sixVertexMatrix 1 1 (q * (1 - x * s) / dB) ((1 - x * s) / dB)
          ((1 - q) / dB) ((1 - q) * (x * s) / dB)) *
        embed23 (sixVertexMatrix 1 1 (q * (1 - s) / dC) ((1 - s) / dC)
          ((1 - q) / dC) ((1 - q) * s / dC)) =
      embed23 (sixVertexMatrix 1 1 (q * (1 - s) / dC) ((1 - s) / dC)
          ((1 - q) / dC) ((1 - q) * s / dC)) *
        embed13 (sixVertexMatrix 1 1 (q * (1 - x * s) / dB) ((1 - x * s) / dB)
          ((1 - q) / dB) ((1 - q) * (x * s) / dB)) *
        embed12 (sixVertexMatrix 1 1 (q * (1 - x) / dA) ((1 - x) / dA)
          ((1 - q) / dA) ((1 - q) * x / dA)) := by
    intro dA dB dC hdA hdB hdC hA0 hB0 hC0
    apply ybe_sixVertex_of_entries
    all_goals field_simp [hA0, hB0, hC0]
    all_goals
      subst hdA hdB hdC
      ring1
  rw [stochasticR_def, stochasticR_def, stochasticR_def]
  exact key _ _ _ rfl rfl rfl hx hxs hs

/-- Yang-Baxter equation (`eq:YBE-desym`) for the stochastic six-vertex `R`-matrix:
`R_{ab}(v/u) R_{ac}(z/u) R_{bc}(z/v) = R_{bc}(z/v) R_{ac}(z/u) R_{ab}(v/u)`. -/
theorem ybe_stochasticR {q u v z : K} (hv : v ≠ 0)
    (huv : 1 - q * (v / u) ≠ 0) (huz : 1 - q * (z / u) ≠ 0)
    (hzv : 1 - q * (z / v) ≠ 0) :
    embed12 (stochasticR q (v / u)) *
        embed13 (stochasticR q (z / u)) *
        embed23 (stochasticR q (z / v)) =
      embed23 (stochasticR q (z / v)) *
        embed13 (stochasticR q (z / u)) *
        embed12 (stochasticR q (v / u)) := by
  have hzu : z / u = (v / u) * (z / v) := by
    rw [div_mul_div_comm, mul_comm v z, mul_div_mul_right z u hv]
  rw [hzu] at huz ⊢
  exact ybe_stochasticR_ratios huv huz hzv

end StochasticModel

section Desymmetrization

variable {K : Type*} [Field K]

private lemma sixVertex_ybe_entries
    {w1A w2A w3A w4A w5A w6A w1B w2B w3B w4B w5B w6B w1C w2C w3C w4C w5C w6C : K}
    (h : embed12 (sixVertexMatrix w1A w2A w3A w4A w5A w6A) *
           embed13 (sixVertexMatrix w1B w2B w3B w4B w5B w6B) *
           embed23 (sixVertexMatrix w1C w2C w3C w4C w5C w6C) =
         embed23 (sixVertexMatrix w1C w2C w3C w4C w5C w6C) *
           embed13 (sixVertexMatrix w1B w2B w3B w4B w5B w6B) *
           embed12 (sixVertexMatrix w1A w2A w3A w4A w5A w6A)) :
    (w1A * w3B * w5C = w1B * w3A * w5C + w3C * w5B * w6A) ∧
    (w1A * w1C * w5B = w1B * w5A * w5C + w3C * w4A * w5B) ∧
    (w1A * w3B * w6C = w1B * w3A * w6C + w3C * w5A * w6B) ∧
    (w5A * w5C * w6B = w5B * w6A * w6C) ∧
    (w1B * w4C * w5A + w4A * w5B * w6C = w1C * w4B * w5A) ∧
    (w2B * w3C * w5A + w3A * w5B * w6C = w2C * w3B * w5A) ∧
    (w2A * w2C * w5B = w2B * w5A * w5C + w3A * w4C * w5B) ∧
    (w1A * w1C * w6B = w1B * w6A * w6C + w3C * w4A * w6B) ∧
    (w1B * w4C * w6A + w4A * w5C * w6B = w1C * w4B * w6A) ∧
    (w2B * w3C * w6A + w3A * w5C * w6B = w2C * w3B * w6A) ∧
    (w2A * w4B * w5C = w2B * w4A * w5C + w4C * w5B * w6A) ∧
    (w2A * w2C * w6B = w2B * w6A * w6C + w3A * w4C * w6B) ∧
    (w2A * w4B * w6C = w2B * w4A * w6C + w4C * w5A * w6B) := by
  have he := (sixVertex_ybe_iff _ _ _).mp h
  have eval_at : ∀ a' b' c' a b c : Bool,
      ∑ x : Bool, ∑ y : Bool, ∑ z : Bool,
          sixVertexMatrix w1A w2A w3A w4A w5A w6A (a', b') (x, y) *
            sixVertexMatrix w1B w2B w3B w4B w5B w6B (x, c') (a, z) *
            sixVertexMatrix w1C w2C w3C w4C w5C w6C (y, z) (b, c) =
        ∑ x : Bool, ∑ y : Bool, ∑ z : Bool,
          sixVertexMatrix w1C w2C w3C w4C w5C w6C (b', c') (y, z) *
            sixVertexMatrix w1B w2B w3B w4B w5B w6B (a', z) (x, c) *
            sixVertexMatrix w1A w2A w3A w4A w5A w6A (x, y) (a, b) := he
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h' := eval_at false false true false true false
    simp only [Fintype.sum_bool, sixVertexMatrix_apply, mul_zero, zero_mul, add_zero, zero_add]
      at h'
    linear_combination h'
  · have h' := eval_at false false true true false false
    simp only [Fintype.sum_bool, sixVertexMatrix_apply, mul_zero, zero_mul, add_zero, zero_add]
      at h'
    linear_combination h'
  · have h' := eval_at false true false false false true
    simp only [Fintype.sum_bool, sixVertexMatrix_apply, mul_zero, zero_mul, add_zero, zero_add]
      at h'
    linear_combination -h'
  · have h' := eval_at false true false false true false
    simp only [Fintype.sum_bool, sixVertexMatrix_apply, mul_zero, zero_mul, add_zero, zero_add]
      at h'
    linear_combination h'
  · have h' := eval_at false true false true false false
    simp only [Fintype.sum_bool, sixVertexMatrix_apply, mul_zero, zero_mul, add_zero, zero_add]
      at h'
    linear_combination -h'
  · have h' := eval_at false true true true false true
    simp only [Fintype.sum_bool, sixVertexMatrix_apply, mul_zero, zero_mul, add_zero, zero_add]
      at h'
    linear_combination h'
  · have h' := eval_at false true true true true false
    simp only [Fintype.sum_bool, sixVertexMatrix_apply, mul_zero, zero_mul, add_zero, zero_add]
      at h'
    linear_combination -h'
  · have h' := eval_at true false false false false true
    simp only [Fintype.sum_bool, sixVertexMatrix_apply, mul_zero, zero_mul, add_zero, zero_add]
      at h'
    linear_combination -h'
  · have h' := eval_at true false false false true false
    simp only [Fintype.sum_bool, sixVertexMatrix_apply, mul_zero, zero_mul, add_zero, zero_add]
      at h'
    linear_combination h'
  · have h' := eval_at true false true false true true
    simp only [Fintype.sum_bool, sixVertexMatrix_apply, mul_zero, zero_mul, add_zero, zero_add]
      at h'
    linear_combination -h'
  · have h' := eval_at true false true true true false
    simp only [Fintype.sum_bool, sixVertexMatrix_apply, mul_zero, zero_mul, add_zero, zero_add]
      at h'
    linear_combination -h'
  · have h' := eval_at true true false false true true
    simp only [Fintype.sum_bool, sixVertexMatrix_apply, mul_zero, zero_mul, add_zero, zero_add]
      at h'
    linear_combination h'
  · have h' := eval_at true true false true false true
    simp only [Fintype.sum_bool, sixVertexMatrix_apply, mul_zero, zero_mul, add_zero, zero_add]
      at h'
    linear_combination h'

/-- Proposition A.1, part 1 (`thm:desym`): desymmetrizing type-`(3, 4)` vertices via
`w₃ ↦ β * w₃` and `w₄ ↦ β⁻¹ * w₄` across all three operators preserves the Yang-Baxter
equation. -/
theorem ybe_desym_34
    {w1A w2A w3A w4A w5A w6A
     w1B w2B w3B w4B w5B w6B
     w1C w2C w3C w4C w5C w6C β : K}
    (hβ : β ≠ 0)
    (h : embed12 (sixVertexMatrix w1A w2A w3A w4A w5A w6A) *
           embed13 (sixVertexMatrix w1B w2B w3B w4B w5B w6B) *
           embed23 (sixVertexMatrix w1C w2C w3C w4C w5C w6C) =
         embed23 (sixVertexMatrix w1C w2C w3C w4C w5C w6C) *
           embed13 (sixVertexMatrix w1B w2B w3B w4B w5B w6B) *
           embed12 (sixVertexMatrix w1A w2A w3A w4A w5A w6A)) :
    embed12 (sixVertexMatrix w1A w2A (β * w3A) (β⁻¹ * w4A) w5A w6A) *
        embed13 (sixVertexMatrix w1B w2B (β * w3B) (β⁻¹ * w4B) w5B w6B) *
        embed23 (sixVertexMatrix w1C w2C (β * w3C) (β⁻¹ * w4C) w5C w6C) =
      embed23 (sixVertexMatrix w1C w2C (β * w3C) (β⁻¹ * w4C) w5C w6C) *
        embed13 (sixVertexMatrix w1B w2B (β * w3B) (β⁻¹ * w4B) w5B w6B) *
        embed12 (sixVertexMatrix w1A w2A (β * w3A) (β⁻¹ * w4A) w5A w6A) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := sixVertex_ybe_entries h
  apply ybe_sixVertex_of_entries
  · linear_combination β * h1
  · field_simp [hβ]; linear_combination h2
  · linear_combination β * h3
  · exact h4
  · linear_combination β⁻¹ * h5
  · linear_combination β * h6
  · field_simp [hβ]; linear_combination h7
  · field_simp [hβ]; linear_combination h8
  · linear_combination β⁻¹ * h9
  · linear_combination β * h10
  · linear_combination β⁻¹ * h11
  · field_simp [hβ]; linear_combination h12
  · linear_combination β⁻¹ * h13

/-- Proposition A.1, part 2 (`thm:desym`): desymmetrizing type-`(5, 6)` vertices via gauge
factors `g₀, g₁, g₂ ≠ 0` on pairs `(0, 1)`, `(0, 2)`, `(1, 2)` preserves the Yang-Baxter
equation. -/
theorem ybe_desym_56
    {w1A w2A w3A w4A w5A w6A
     w1B w2B w3B w4B w5B w6B
     w1C w2C w3C w4C w5C w6C g₀ g₁ g₂ : K}
    (hg₀ : g₀ ≠ 0) (hg₁ : g₁ ≠ 0) (hg₂ : g₂ ≠ 0)
    (h : embed12 (sixVertexMatrix w1A w2A w3A w4A w5A w6A) *
           embed13 (sixVertexMatrix w1B w2B w3B w4B w5B w6B) *
           embed23 (sixVertexMatrix w1C w2C w3C w4C w5C w6C) =
         embed23 (sixVertexMatrix w1C w2C w3C w4C w5C w6C) *
           embed13 (sixVertexMatrix w1B w2B w3B w4B w5B w6B) *
           embed12 (sixVertexMatrix w1A w2A w3A w4A w5A w6A)) :
    embed12 (sixVertexMatrix w1A w2A w3A w4A (g₁ / g₀ * w5A) (g₀ / g₁ * w6A)) *
        embed13 (sixVertexMatrix w1B w2B w3B w4B (g₂ / g₀ * w5B) (g₀ / g₂ * w6B)) *
        embed23 (sixVertexMatrix w1C w2C w3C w4C (g₂ / g₁ * w5C) (g₁ / g₂ * w6C)) =
      embed23 (sixVertexMatrix w1C w2C w3C w4C (g₂ / g₁ * w5C) (g₁ / g₂ * w6C)) *
        embed13 (sixVertexMatrix w1B w2B w3B w4B (g₂ / g₀ * w5B) (g₀ / g₂ * w6B)) *
        embed12 (sixVertexMatrix w1A w2A w3A w4A (g₁ / g₀ * w5A) (g₀ / g₁ * w6A)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := sixVertex_ybe_entries h
  apply ybe_sixVertex_of_entries
  · field_simp [hg₀, hg₁, hg₂]; linear_combination h1
  · field_simp [hg₀, hg₁, hg₂]; linear_combination h2
  · field_simp [hg₀, hg₁, hg₂]; linear_combination h3
  · field_simp [hg₀, hg₁, hg₂]; exact h4
  · field_simp [hg₀, hg₁, hg₂]; linear_combination h5
  · field_simp [hg₀, hg₁, hg₂]; linear_combination h6
  · field_simp [hg₀, hg₁, hg₂]; linear_combination h7
  · field_simp [hg₀, hg₁, hg₂]; linear_combination h8
  · field_simp [hg₀, hg₁, hg₂]; linear_combination h9
  · field_simp [hg₀, hg₁, hg₂]; linear_combination h10
  · field_simp [hg₀, hg₁, hg₂]; linear_combination h11
  · field_simp [hg₀, hg₁, hg₂]; linear_combination h12
  · field_simp [hg₀, hg₁, hg₂]; linear_combination h13

/-- Proposition A.1, part 3 (`thm:desym`): introducing the parameter `α ≠ 0` via
`(w₁, w₂) ↦ (α w₁, α⁻¹ w₂)` on `(1, 2)` and `(1, 3)` and `(w₃, w₄) ↦ (α w₃, α⁻¹ w₄)` on
`(2, 3)` preserves the Yang-Baxter equation. -/
theorem ybe_desym_alpha
    {w1A w2A w3A w4A w5A w6A
     w1B w2B w3B w4B w5B w6B
     w1C w2C w3C w4C w5C w6C α : K}
    (hα : α ≠ 0)
    (h : embed12 (sixVertexMatrix w1A w2A w3A w4A w5A w6A) *
           embed13 (sixVertexMatrix w1B w2B w3B w4B w5B w6B) *
           embed23 (sixVertexMatrix w1C w2C w3C w4C w5C w6C) =
         embed23 (sixVertexMatrix w1C w2C w3C w4C w5C w6C) *
           embed13 (sixVertexMatrix w1B w2B w3B w4B w5B w6B) *
           embed12 (sixVertexMatrix w1A w2A w3A w4A w5A w6A)) :
    embed12 (sixVertexMatrix (α * w1A) (α⁻¹ * w2A) w3A w4A w5A w6A) *
        embed13 (sixVertexMatrix (α * w1B) (α⁻¹ * w2B) w3B w4B w5B w6B) *
        embed23 (sixVertexMatrix w1C w2C (α * w3C) (α⁻¹ * w4C) w5C w6C) =
      embed23 (sixVertexMatrix w1C w2C (α * w3C) (α⁻¹ * w4C) w5C w6C) *
        embed13 (sixVertexMatrix (α * w1B) (α⁻¹ * w2B) w3B w4B w5B w6B) *
        embed12 (sixVertexMatrix (α * w1A) (α⁻¹ * w2A) w3A w4A w5A w6A) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := sixVertex_ybe_entries h
  apply ybe_sixVertex_of_entries
  · linear_combination α * h1
  · linear_combination α * h2
  · linear_combination α * h3
  · exact h4
  · field_simp [hα]; linear_combination h5
  · field_simp [hα]; linear_combination h6
  · linear_combination α⁻¹ * h7
  · linear_combination α * h8
  · field_simp [hα]; linear_combination h9
  · field_simp [hα]; linear_combination h10
  · linear_combination α⁻¹ * h11
  · linear_combination α⁻¹ * h12
  · linear_combination α⁻¹ * h13

/-- Desymmetrized stochastic `L`-matrix (`eq:L-yellow`) with spectral parameters `uRt, vRt`
(`v / u = (vRt / uRt)^2` and `√(v/u) = vRt / uRt`). -/
def stochasticDesymL (q α β uRt vRt : K) : Matrix (Bool × Bool) (Bool × Bool) K :=
  let s := vRt / uRt
  let t := s ^ 2
  let d := 1 - q * t
  sixVertexMatrix α α⁻¹ (β * q * (1 - t) / d) ((1 - t) / (β * d))
    ((1 - q) * s / d) ((1 - q) * s / d)

theorem stochasticDesymL_def (q α β uRt vRt : K) :
    stochasticDesymL q α β uRt vRt =
      let s := vRt / uRt
      let t := s ^ 2
      let d := 1 - q * t
      sixVertexMatrix α α⁻¹ (β * q * (1 - t) / d) ((1 - t) / (β * d))
        ((1 - q) * s / d) ((1 - q) * s / d) := by
  rfl

@[simp]
theorem stochasticDesymL_apply (q α β uRt vRt : K) (o i : Bool × Bool) :
    stochasticDesymL q α β uRt vRt o i =
      match o, i with
      | (false, false), (false, false) => α
      | (false, true),  (false, true)  =>
          β * q * (1 - (vRt / uRt) ^ 2) / (1 - q * (vRt / uRt) ^ 2)
      | (false, true),  (true, false)  =>
          (1 - q) * (vRt / uRt) / (1 - q * (vRt / uRt) ^ 2)
      | (true, false),  (false, true)  =>
          (1 - q) * (vRt / uRt) / (1 - q * (vRt / uRt) ^ 2)
      | (true, false),  (true, false)  =>
          (1 - (vRt / uRt) ^ 2) / (β * (1 - q * (vRt / uRt) ^ 2))
      | (true, true),   (true, true)   => α⁻¹
      | _,              _              => 0 := by
  rcases o with ⟨_ | _, _ | _⟩ <;> rcases i with ⟨_ | _, _ | _⟩ <;>
    rw [stochasticDesymL_def, sixVertexMatrix_apply]

/-- Desymmetrized stochastic `R`-matrix (`eq:R-green`) with spectral parameters `vRt, zRt`
(`z / v = (zRt / vRt)^2` and `√(z/v) = zRt / vRt`). -/
def stochasticDesymR (q α β vRt zRt : K) : Matrix (Bool × Bool) (Bool × Bool) K :=
  let s := zRt / vRt
  let t := s ^ 2
  let d := 1 - q * t
  sixVertexMatrix 1 1 (α * β * q * (1 - t) / d) ((1 - t) / (α * β * d))
    ((1 - q) * s / d) ((1 - q) * s / d)

theorem stochasticDesymR_def (q α β vRt zRt : K) :
    stochasticDesymR q α β vRt zRt =
      let s := zRt / vRt
      let t := s ^ 2
      let d := 1 - q * t
      sixVertexMatrix 1 1 (α * β * q * (1 - t) / d) ((1 - t) / (α * β * d))
        ((1 - q) * s / d) ((1 - q) * s / d) := by
  rfl

@[simp]
theorem stochasticDesymR_apply (q α β vRt zRt : K) (o i : Bool × Bool) :
    stochasticDesymR q α β vRt zRt o i =
      match o, i with
      | (false, false), (false, false) => 1
      | (false, true),  (false, true)  =>
          α * β * q * (1 - (zRt / vRt) ^ 2) / (1 - q * (zRt / vRt) ^ 2)
      | (false, true),  (true, false)  =>
          (1 - q) * (zRt / vRt) / (1 - q * (zRt / vRt) ^ 2)
      | (true, false),  (false, true)  =>
          (1 - q) * (zRt / vRt) / (1 - q * (zRt / vRt) ^ 2)
      | (true, false),  (true, false)  =>
          (1 - (zRt / vRt) ^ 2) / (α * β * (1 - q * (zRt / vRt) ^ 2))
      | (true, true),   (true, true)   => 1
      | _,              _              => 0 := by
  rcases o with ⟨_ | _, _ | _⟩ <;> rcases i with ⟨_ | _, _ | _⟩ <;>
    rw [stochasticDesymR_def, sixVertexMatrix_apply]

private lemma stochasticDesymL_eq_transform {q α β uRt vRt : K} (hu : uRt ≠ 0) :
    stochasticDesymL q α β uRt vRt =
      sixVertexMatrix (α * 1) (α⁻¹ * 1)
        (β * (q * (1 - vRt ^ 2 / uRt ^ 2) / (1 - q * (vRt ^ 2 / uRt ^ 2))))
        (β⁻¹ * ((1 - vRt ^ 2 / uRt ^ 2) / (1 - q * (vRt ^ 2 / uRt ^ 2))))
        (vRt / uRt * ((1 - q) / (1 - q * (vRt ^ 2 / uRt ^ 2))))
        (uRt / vRt * ((1 - q) * (vRt ^ 2 / uRt ^ 2) / (1 - q * (vRt ^ 2 / uRt ^ 2)))) := by
  rw [stochasticDesymL_def]
  field_simp [hu]

private lemma stochasticDesymR_eq_transform {q α β vRt zRt : K} (hv : vRt ≠ 0) :
    stochasticDesymR q α β vRt zRt =
      sixVertexMatrix 1 1
        (α * (β * (q * (1 - zRt ^ 2 / vRt ^ 2) / (1 - q * (zRt ^ 2 / vRt ^ 2)))))
        (α⁻¹ * (β⁻¹ * ((1 - zRt ^ 2 / vRt ^ 2) / (1 - q * (zRt ^ 2 / vRt ^ 2)))))
        (zRt / vRt * ((1 - q) / (1 - q * (zRt ^ 2 / vRt ^ 2))))
        (vRt / zRt * ((1 - q) * (zRt ^ 2 / vRt ^ 2) / (1 - q * (zRt ^ 2 / vRt ^ 2)))) := by
  rw [stochasticDesymR_def]
  field_simp [hv]

/-- Corollary A.2 (`eq:YBE-desym2`): the desymmetrized operators `stochasticDesymL` and
`stochasticDesymR` satisfy the `LLR` Yang-Baxter equation
`L_{ab}(v/u) L_{ac}(z/u) R_{bc}(z/v) = R_{bc}(z/v) L_{ac}(z/u) L_{ab}(v/u)`. -/
theorem ybe_stochasticDesym {q α β uRt vRt zRt : K}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hu : uRt ≠ 0) (hv : vRt ≠ 0) (hz : zRt ≠ 0)
    (huv : 1 - q * (vRt / uRt) ^ 2 ≠ 0)
    (huz : 1 - q * (zRt / uRt) ^ 2 ≠ 0)
    (hzv : 1 - q * (zRt / vRt) ^ 2 ≠ 0) :
    embed12 (stochasticDesymL q α β uRt vRt) *
        embed13 (stochasticDesymL q α β uRt zRt) *
        embed23 (stochasticDesymR q α β vRt zRt) =
      embed23 (stochasticDesymR q α β vRt zRt) *
        embed13 (stochasticDesymL q α β uRt zRt) *
        embed12 (stochasticDesymL q α β uRt vRt) := by
  have huv' : 1 - q * (vRt ^ 2 / uRt ^ 2) ≠ 0 := by rwa [← div_pow]
  have huz' : 1 - q * (zRt ^ 2 / uRt ^ 2) ≠ 0 := by rwa [← div_pow]
  have hzv' : 1 - q * (zRt ^ 2 / vRt ^ 2) ≠ 0 := by rwa [← div_pow]
  have h0 := ybe_stochasticR (q := q) (u := uRt ^ 2) (v := vRt ^ 2) (z := zRt ^ 2)
    (pow_ne_zero 2 hv) huv' huz' hzv'
  rw [stochasticR_def, stochasticR_def, stochasticR_def] at h0
  have h1 := ybe_desym_34 (β := β) hβ h0
  have h2 := ybe_desym_56 (g₀ := uRt) (g₁ := vRt) (g₂ := zRt) hu hv hz h1
  have h3 := ybe_desym_alpha (α := α) hα h2
  rw [← stochasticDesymL_eq_transform hu, ← stochasticDesymL_eq_transform hu,
    ← stochasticDesymR_eq_transform hv] at h3
  exact h3

end Desymmetrization

section FlippedAndLimit

variable {K : Type*} [Field K]

/-- Arrow-flipped and rotated desymmetrized `L`-matrix (`main.tex:885`, `figures/LBlue.pdf`),
with `t = (vRt / uRt)^2` and weights `(β q (1 - t) / (1 - qt), (1 - t) / (β (1 - qt)), α⁻¹, α,
(1 - q)√t / (1 - qt), (1 - q)√t / (1 - qt))`. -/
def flippedStochasticL (q α β uRt vRt : K) : Matrix (Bool × Bool) (Bool × Bool) K :=
  let s := vRt / uRt
  let t := s ^ 2
  let d := 1 - q * t
  sixVertexMatrix (β * q * (1 - t) / d) ((1 - t) / (β * d)) α⁻¹ α
    ((1 - q) * s / d) ((1 - q) * s / d)

theorem flippedStochasticL_def (q α β uRt vRt : K) :
    flippedStochasticL q α β uRt vRt =
      let s := vRt / uRt
      let t := s ^ 2
      let d := 1 - q * t
      sixVertexMatrix (β * q * (1 - t) / d) ((1 - t) / (β * d)) α⁻¹ α
        ((1 - q) * s / d) ((1 - q) * s / d) := by
  rfl

@[simp]
theorem flippedStochasticL_apply (q α β uRt vRt : K) (o i : Bool × Bool) :
    flippedStochasticL q α β uRt vRt o i =
      match o, i with
      | (false, false), (false, false) =>
          β * q * (1 - (vRt / uRt) ^ 2) / (1 - q * (vRt / uRt) ^ 2)
      | (false, true),  (false, true)  => α⁻¹
      | (false, true),  (true, false)  =>
          (1 - q) * (vRt / uRt) / (1 - q * (vRt / uRt) ^ 2)
      | (true, false),  (false, true)  =>
          (1 - q) * (vRt / uRt) / (1 - q * (vRt / uRt) ^ 2)
      | (true, false),  (true, false)  => α
      | (true, true),   (true, true)   =>
          (1 - (vRt / uRt) ^ 2) / (β * (1 - q * (vRt / uRt) ^ 2))
      | _,              _              => 0 := by
  rcases o with ⟨_ | _, _ | _⟩ <;> rcases i with ⟨_ | _, _ | _⟩ <;>
    rw [flippedStochasticL_def, sixVertexMatrix_apply]

/-- Arrow-flipped and rotated desymmetrized `R`-matrix (`main.tex:889`, `figures/RBlue.pdf`),
with `√t = √(z/v) = zRt / vRt` and `t = (zRt / vRt)^2`. -/
def flippedStochasticR (q α β zRt vRt : K) : Matrix (Bool × Bool) (Bool × Bool) K :=
  let s := zRt / vRt
  let t := s ^ 2
  let d := 1 - q * t
  sixVertexMatrix 1 1 ((1 - t) / (α * β * d)) (α * β * q * (1 - t) / d)
    ((1 - q) * s / d) ((1 - q) * s / d)

theorem flippedStochasticR_def (q α β zRt vRt : K) :
    flippedStochasticR q α β zRt vRt =
      let s := zRt / vRt
      let t := s ^ 2
      let d := 1 - q * t
      sixVertexMatrix 1 1 ((1 - t) / (α * β * d)) (α * β * q * (1 - t) / d)
        ((1 - q) * s / d) ((1 - q) * s / d) := by
  rfl

@[simp]
theorem flippedStochasticR_apply (q α β zRt vRt : K) (o i : Bool × Bool) :
    flippedStochasticR q α β zRt vRt o i =
      match o, i with
      | (false, false), (false, false) => 1
      | (false, true),  (false, true)  =>
          (1 - (zRt / vRt) ^ 2) / (α * β * (1 - q * (zRt / vRt) ^ 2))
      | (false, true),  (true, false)  =>
          (1 - q) * (zRt / vRt) / (1 - q * (zRt / vRt) ^ 2)
      | (true, false),  (false, true)  =>
          (1 - q) * (zRt / vRt) / (1 - q * (zRt / vRt) ^ 2)
      | (true, false),  (true, false)  =>
          α * β * q * (1 - (zRt / vRt) ^ 2) / (1 - q * (zRt / vRt) ^ 2)
      | (true, true),   (true, true)   => 1
      | _,              _              => 0 := by
  rcases o with ⟨_ | _, _ | _⟩ <;> rcases i with ⟨_ | _, _ | _⟩ <;>
    rw [flippedStochasticR_def, sixVertexMatrix_apply]

private lemma ybe_flippedStochastic_ratios {q α β x s : K}
    (hα : α ≠ 0) (hβ : β ≠ 0)
    (hx : 1 - q * x ^ 2 ≠ 0) (hxs : 1 - q * (x * s) ^ 2 ≠ 0) (hs : 1 - q * s ^ 2 ≠ 0) :
    embed12 (sixVertexMatrix 1 1 ((1 - s ^ 2) / (α * β * (1 - q * s ^ 2)))
          (α * β * q * (1 - s ^ 2) / (1 - q * s ^ 2))
          ((1 - q) * s / (1 - q * s ^ 2)) ((1 - q) * s / (1 - q * s ^ 2))) *
        embed13 (sixVertexMatrix (β * q * (1 - x ^ 2) / (1 - q * x ^ 2))
          ((1 - x ^ 2) / (β * (1 - q * x ^ 2))) α⁻¹ α
          ((1 - q) * x / (1 - q * x ^ 2)) ((1 - q) * x / (1 - q * x ^ 2))) *
        embed23 (sixVertexMatrix (β * q * (1 - (x * s) ^ 2) / (1 - q * (x * s) ^ 2))
          ((1 - (x * s) ^ 2) / (β * (1 - q * (x * s) ^ 2))) α⁻¹ α
          ((1 - q) * (x * s) / (1 - q * (x * s) ^ 2))
          ((1 - q) * (x * s) / (1 - q * (x * s) ^ 2))) =
      embed23 (sixVertexMatrix (β * q * (1 - (x * s) ^ 2) / (1 - q * (x * s) ^ 2))
          ((1 - (x * s) ^ 2) / (β * (1 - q * (x * s) ^ 2))) α⁻¹ α
          ((1 - q) * (x * s) / (1 - q * (x * s) ^ 2))
          ((1 - q) * (x * s) / (1 - q * (x * s) ^ 2))) *
        embed13 (sixVertexMatrix (β * q * (1 - x ^ 2) / (1 - q * x ^ 2))
          ((1 - x ^ 2) / (β * (1 - q * x ^ 2))) α⁻¹ α
          ((1 - q) * x / (1 - q * x ^ 2)) ((1 - q) * x / (1 - q * x ^ 2))) *
        embed12 (sixVertexMatrix 1 1 ((1 - s ^ 2) / (α * β * (1 - q * s ^ 2)))
          (α * β * q * (1 - s ^ 2) / (1 - q * s ^ 2))
          ((1 - q) * s / (1 - q * s ^ 2)) ((1 - q) * s / (1 - q * s ^ 2))) := by
  have key : ∀ dA dB dC : K, dA = 1 - q * s ^ 2 → dB = 1 - q * x ^ 2 →
      dC = 1 - q * (x * s) ^ 2 → dA ≠ 0 → dB ≠ 0 → dC ≠ 0 →
      embed12 (sixVertexMatrix 1 1 ((1 - s ^ 2) / (α * β * dA))
          (α * β * q * (1 - s ^ 2) / dA) ((1 - q) * s / dA) ((1 - q) * s / dA)) *
        embed13 (sixVertexMatrix (β * q * (1 - x ^ 2) / dB) ((1 - x ^ 2) / (β * dB)) α⁻¹ α
          ((1 - q) * x / dB) ((1 - q) * x / dB)) *
        embed23 (sixVertexMatrix (β * q * (1 - (x * s) ^ 2) / dC)
          ((1 - (x * s) ^ 2) / (β * dC)) α⁻¹ α
          ((1 - q) * (x * s) / dC) ((1 - q) * (x * s) / dC)) =
      embed23 (sixVertexMatrix (β * q * (1 - (x * s) ^ 2) / dC)
          ((1 - (x * s) ^ 2) / (β * dC)) α⁻¹ α
          ((1 - q) * (x * s) / dC) ((1 - q) * (x * s) / dC)) *
        embed13 (sixVertexMatrix (β * q * (1 - x ^ 2) / dB) ((1 - x ^ 2) / (β * dB)) α⁻¹ α
          ((1 - q) * x / dB) ((1 - q) * x / dB)) *
        embed12 (sixVertexMatrix 1 1 ((1 - s ^ 2) / (α * β * dA))
          (α * β * q * (1 - s ^ 2) / dA) ((1 - q) * s / dA) ((1 - q) * s / dA)) := by
    intro dA dB dC hdA hdB hdC hA0 hB0 hC0
    apply ybe_sixVertex_of_entries
    all_goals field_simp [hα, hβ, hA0, hB0, hC0]
    all_goals
      subst hdA hdB hdC
      ring1
  exact key _ _ _ rfl rfl rfl hs hx hxs

/-- Yang-Baxter equation in `RLL` order for `flippedStochasticR` and `flippedStochasticL`:
`R_{ab}(z/v) L_{ac}(u/v) L_{bc}(u/z) = L_{bc}(u/z) L_{ac}(u/v) R_{ab}(z/v)`. -/
theorem ybe_flippedStochastic {q α β uRt vRt zRt : K}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hv : vRt ≠ 0)
    (huv : 1 - q * (vRt / uRt) ^ 2 ≠ 0)
    (huz : 1 - q * (zRt / uRt) ^ 2 ≠ 0)
    (hzv : 1 - q * (zRt / vRt) ^ 2 ≠ 0) :
    embed12 (flippedStochasticR q α β zRt vRt) *
        embed13 (flippedStochasticL q α β uRt vRt) *
        embed23 (flippedStochasticL q α β uRt zRt) =
      embed23 (flippedStochasticL q α β uRt zRt) *
        embed13 (flippedStochasticL q α β uRt vRt) *
        embed12 (flippedStochasticR q α β zRt vRt) := by
  have hzu : zRt / uRt = (vRt / uRt) * (zRt / vRt) := by
    rw [div_mul_div_comm, mul_comm vRt zRt, mul_div_mul_right zRt uRt hv]
  rw [flippedStochasticR_def, flippedStochasticL_def, flippedStochasticL_def]
  dsimp only
  rw [hzu] at huz ⊢
  exact ybe_flippedStochastic_ratios hα hβ huv huz hzv

section ScalingLimit

open scoped Topology

/-- Scaling limit `q → 0` of the flipped/rotated stochastic `L`-matrix under
`β = α / (q * (1 - r^2))` and `uRt ↦ uRt / r`, recovering `weightW1 ... • lMatrix`. -/
theorem tendsto_flippedStochasticL {r α uRt vRt : ℂ}
    (hr0 : r ≠ 0) (hr1 : 1 - r ^ 2 ≠ 0) (hα : α ≠ 0)
    (hu : uRt ≠ 0) (hv : vRt ≠ 0) (huv : (uRt / vRt) ^ 2 - r ^ 2 ≠ 0) :
    Filter.Tendsto
      (fun q : ℂ ↦
        ((uRt / vRt) ^ 2) •
          flippedStochasticL q α (α / (q * (1 - r ^ 2))) (uRt / r) vRt)
      (𝓝[≠] (0 : ℂ))
      (𝓝 (weightW1 r α ((uRt / vRt) ^ 2) • lMatrix r α (uRt / vRt))) := by
  have hw1 : weightW1 r α ((uRt / vRt) ^ 2) ≠ 0 := by
    rw [weightW1_apply]
    exact div_ne_zero (mul_ne_zero hα huv) hr1
  have huv' : uRt ^ 2 - r ^ 2 * vRt ^ 2 ≠ 0 := by
    intro h
    apply huv
    rw [div_pow, sub_eq_zero, div_eq_iff (pow_ne_zero 2 hv)]
    linear_combination h
  have huv'' : uRt ^ 2 - vRt ^ 2 * r ^ 2 ≠ 0 := fun h ↦ huv' (by linear_combination h)
  refine tendsto_pi_nhds.mpr fun o ↦ tendsto_pi_nhds.mpr fun i ↦ ?_
  have hcont_den : ContinuousAt (fun q : ℂ ↦ 1 - q * (vRt / (uRt / r)) ^ 2) 0 :=
    continuousAt_const.sub (continuousAt_id.mul continuousAt_const)
  have hden0 : (1 : ℂ) - 0 * (vRt / (uRt / r)) ^ 2 ≠ 0 := by simp
  rcases o with ⟨_ | _, _ | _⟩ <;> rcases i with ⟨_ | _, _ | _⟩ <;>
    simp only [Matrix.smul_apply, smul_eq_mul, lMatrix_def, sixVertexMatrix_apply,
      weightW1_apply, weightW3_apply, weightW4_apply, weightW5_apply,
      flippedStochasticL_apply]
  · have hlim : Filter.Tendsto
        (fun q : ℂ ↦ (uRt / vRt) ^ 2 *
          (α * (1 - (vRt / (uRt / r)) ^ 2) /
            ((1 - r ^ 2) * (1 - q * (vRt / (uRt / r)) ^ 2))))
        (𝓝[≠] (0 : ℂ))
        (𝓝 (α * ((uRt / vRt) ^ 2 - r ^ 2) / (1 - r ^ 2) * 1)) := by
      have hc : ContinuousAt
          (fun q : ℂ ↦ (uRt / vRt) ^ 2 *
            (α * (1 - (vRt / (uRt / r)) ^ 2) /
              ((1 - r ^ 2) * (1 - q * (vRt / (uRt / r)) ^ 2)))) 0 :=
        continuousAt_const.mul
          (continuousAt_const.div (continuousAt_const.mul hcont_den)
            (mul_ne_zero hr1 hden0))
      convert tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto using 2
      field_simp [hr0, hr1, hu, hv]
      ring
    refine hlim.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with q hq
    have hq0 : q ≠ 0 := hq
    field_simp [hq0, hr1]
  · simp
  · simp
  · simp
  · simp
  · convert tendsto_const_nhds using 2
    field_simp [hw1, hα, hr1, huv', huv'']
  · have hc : ContinuousAt
        (fun q : ℂ ↦ (uRt / vRt) ^ 2 *
          ((1 - q) * (vRt / (uRt / r)) / (1 - q * (vRt / (uRt / r)) ^ 2))) 0 :=
      continuousAt_const.mul
        (((continuousAt_const.sub continuousAt_id).mul continuousAt_const).div
          hcont_den hden0)
    convert tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto using 2
    field_simp [hw1, hr0, hr1, hα, hu, hv, huv', huv'']
    ring1
  · simp
  · simp
  · have hc : ContinuousAt
        (fun q : ℂ ↦ (uRt / vRt) ^ 2 *
          ((1 - q) * (vRt / (uRt / r)) / (1 - q * (vRt / (uRt / r)) ^ 2))) 0 :=
      continuousAt_const.mul
        (((continuousAt_const.sub continuousAt_id).mul continuousAt_const).div
          hcont_den hden0)
    convert tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto using 2
    field_simp [hw1, hr0, hr1, hα, hu, hv, huv', huv'']
    ring1
  · convert tendsto_const_nhds using 2
    field_simp [hw1, hα, hr1, huv', huv'']
  · simp
  · simp
  · simp
  · simp
  · simp only [mul_zero]
    have hlim : Filter.Tendsto
        (fun q : ℂ ↦ (uRt / vRt) ^ 2 *
          (q * (1 - r ^ 2) * (1 - (vRt / (uRt / r)) ^ 2) /
            (α * (1 - q * (vRt / (uRt / r)) ^ 2))))
        (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
      have hc : ContinuousAt
          (fun q : ℂ ↦ (uRt / vRt) ^ 2 *
            (q * (1 - r ^ 2) * (1 - (vRt / (uRt / r)) ^ 2) /
              (α * (1 - q * (vRt / (uRt / r)) ^ 2)))) 0 :=
        continuousAt_const.mul
          (((continuousAt_id.mul continuousAt_const).mul continuousAt_const).div
            (continuousAt_const.mul hcont_den) (mul_ne_zero hα hden0))
      convert tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto using 2
      simp
    refine hlim.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with q hq
    have hq0 : q ≠ 0 := hq
    field_simp [hq0, hr1, hα]

/-- Scaling limit `q → 0` of the flipped/rotated stochastic `R`-matrix under
`β = α / (q * (1 - r^2))`, recovering `rMatrix r α (zRt / vRt)`. -/
theorem tendsto_flippedStochasticR {r α zRt vRt : ℂ}
    (hr1 : 1 - r ^ 2 ≠ 0) (hα : α ≠ 0) :
    Filter.Tendsto
      (fun q : ℂ ↦
        flippedStochasticR q α (α / (q * (1 - r ^ 2))) zRt vRt)
      (𝓝[≠] (0 : ℂ))
      (𝓝 (rMatrix r α (zRt / vRt))) := by
  refine tendsto_pi_nhds.mpr fun o ↦ tendsto_pi_nhds.mpr fun i ↦ ?_
  have hcont_den : ContinuousAt (fun q : ℂ ↦ 1 - q * (zRt / vRt) ^ 2) 0 :=
    continuousAt_const.sub (continuousAt_id.mul continuousAt_const)
  have hden0 : (1 : ℂ) - 0 * (zRt / vRt) ^ 2 ≠ 0 := by simp
  rcases o with ⟨_ | _, _ | _⟩ <;> rcases i with ⟨_ | _, _ | _⟩ <;>
    simp only [rMatrix_def, couplingF_apply, sixVertexMatrix_apply, flippedStochasticR_apply]
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds
  · have hlim : Filter.Tendsto
        (fun q : ℂ ↦ q * (1 - r ^ 2) * (1 - (zRt / vRt) ^ 2) /
          (α ^ 2 * (1 - q * (zRt / vRt) ^ 2)))
        (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
      have hc : ContinuousAt
          (fun q : ℂ ↦ q * (1 - r ^ 2) * (1 - (zRt / vRt) ^ 2) /
            (α ^ 2 * (1 - q * (zRt / vRt) ^ 2))) 0 :=
        ((continuousAt_id.mul continuousAt_const).mul continuousAt_const).div
          (continuousAt_const.mul hcont_den) (mul_ne_zero (pow_ne_zero 2 hα) hden0)
      convert tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto using 2
      simp
    refine hlim.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with q hq
    have hq0 : q ≠ 0 := hq
    field_simp [hq0, hr1, hα]
  · have hc : ContinuousAt
        (fun q : ℂ ↦ (1 - q) * (zRt / vRt) / (1 - q * (zRt / vRt) ^ 2)) 0 :=
      ((continuousAt_const.sub continuousAt_id).mul continuousAt_const).div
        hcont_den hden0
    convert tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto using 2
    simp
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds
  · have hc : ContinuousAt
        (fun q : ℂ ↦ (1 - q) * (zRt / vRt) / (1 - q * (zRt / vRt) ^ 2)) 0 :=
      ((continuousAt_const.sub continuousAt_id).mul continuousAt_const).div
        hcont_den hden0
    convert tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto using 2
    simp
  · have hlim : Filter.Tendsto
        (fun q : ℂ ↦ α ^ 2 * (1 - (zRt / vRt) ^ 2) /
          ((1 - r ^ 2) * (1 - q * (zRt / vRt) ^ 2)))
        (𝓝[≠] (0 : ℂ))
        (𝓝 (α ^ 2 / ((1 - r ^ 2) / (1 - (zRt / vRt) ^ 2)))) := by
      have hc : ContinuousAt
          (fun q : ℂ ↦ α ^ 2 * (1 - (zRt / vRt) ^ 2) /
            ((1 - r ^ 2) * (1 - q * (zRt / vRt) ^ 2))) 0 :=
        continuousAt_const.div (continuousAt_const.mul hcont_den) (mul_ne_zero hr1 hden0)
      convert tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto using 2
      rw [div_div_eq_mul_div]
      simp
    refine hlim.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with q hq
    have hq0 : q ≠ 0 := hq
    field_simp [hq0, hr1]
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds

end ScalingLimit

end FlippedAndLimit

section GrothendieckRemark

variable {K : Type*} [Field K]

/-- Grothendieck `L`-matrix (`L_Gr` in Remark A.3, `main.tex:897-919`, display at
`main.tex:901-908`). -/
def grothendieckL (α u : K) : Matrix (Bool × Bool) (Bool × Bool) K :=
  sixVertexMatrix u (α * u) 0 (α * u - u⁻¹) 1 1

theorem grothendieckL_def (α u : K) :
    grothendieckL α u = sixVertexMatrix u (α * u) 0 (α * u - u⁻¹) 1 1 := by rfl

@[simp]
theorem grothendieckL_apply (α u : K) (o i : Bool × Bool) :
    grothendieckL α u o i =
      match o, i with
      | (false, false), (false, false) => u
      | (false, true),  (false, true)  => 0
      | (false, true),  (true, false)  => 1
      | (true, false),  (false, true)  => 1
      | (true, false),  (true, false)  => α * u - u⁻¹
      | (true, true),   (true, true)   => α * u
      | _,              _              => 0 := by
  rcases o with ⟨_ | _, _ | _⟩ <;> rcases i with ⟨_ | _, _ | _⟩ <;>
    rw [grothendieckL_def, sixVertexMatrix_apply]

/-- Grothendieck `R`-matrix (`R_Gr` in Remark A.3, `main.tex:897-919`, display at
`main.tex:911-918`). -/
def grothendieckR (α u v : K) : Matrix (Bool × Bool) (Bool × Bool) K :=
  let d := u ^ 2 - v ^ 2
  sixVertexMatrix (u ^ 2 / d) (u ^ 2 / d) 0 α (u * v / d) (u * v / d)

theorem grothendieckR_def (α u v : K) :
    grothendieckR α u v =
      let d := u ^ 2 - v ^ 2
      sixVertexMatrix (u ^ 2 / d) (u ^ 2 / d) 0 α (u * v / d) (u * v / d) := by rfl

@[simp]
theorem grothendieckR_apply (α u v : K) (o i : Bool × Bool) :
    grothendieckR α u v o i =
      match o, i with
      | (false, false), (false, false) => u ^ 2 / (u ^ 2 - v ^ 2)
      | (false, true),  (false, true)  => 0
      | (false, true),  (true, false)  => u * v / (u ^ 2 - v ^ 2)
      | (true, false),  (false, true)  => u * v / (u ^ 2 - v ^ 2)
      | (true, false),  (true, false)  => α
      | (true, true),   (true, true)   => u ^ 2 / (u ^ 2 - v ^ 2)
      | _,              _              => 0 := by
  rcases o with ⟨_ | _, _ | _⟩ <;> rcases i with ⟨_ | _, _ | _⟩ <;>
    rw [grothendieckR_def, sixVertexMatrix_apply]

/-- Algebraic Yang-Baxter equation for the Grothendieck model (Remark A.3, `main.tex:897-919`):
`L_Gr(v)_{ab} L_Gr(u)_{ac} R_Gr(u, v)_{bc} = R_Gr(u, v)_{bc} L_Gr(u)_{ac} L_Gr(v)_{ab}`. -/
theorem ybe_grothendieck {α u v : K}
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ^ 2 - v ^ 2 ≠ 0) :
    embed12 (grothendieckL α v) *
        embed13 (grothendieckL α u) *
        embed23 (grothendieckR α u v) =
      embed23 (grothendieckR α u v) *
        embed13 (grothendieckL α u) *
        embed12 (grothendieckL α v) := by
  rw [grothendieckL_def, grothendieckL_def, grothendieckR_def]
  apply ybe_sixVertex_of_entries
  all_goals field_simp [hu, hv, huv]
  all_goals ring1

/-- Remark A.3 (`main.tex:897-919`, specifically `main.tex:897-908`): in the limit `q → 0`
(matching `q = 0` here, since the weights are regular at `q = 0`) and `β = α`, normalizing
`stochasticDesymL` by `(vRt / uRt)⁻¹` (`1 / √(v/u)`) gives
`grothendieckL (α^2)⁻¹ (α * uRt / vRt)`. -/
theorem stochasticDesymL_q_zero_eq_grothendieck {α uRt vRt : K}
    (hα : α ≠ 0) (hu : uRt ≠ 0) (hv : vRt ≠ 0) :
    (vRt / uRt)⁻¹ • stochasticDesymL (0 : K) α α uRt vRt =
      grothendieckL (α ^ 2)⁻¹ (α * uRt / vRt) := by
  ext o i
  rcases o with ⟨_ | _, _ | _⟩ <;> rcases i with ⟨_ | _, _ | _⟩ <;>
    simp [Matrix.smul_apply, smul_eq_mul] <;>
    field_simp [hα, hu, hv]

/-- Remark A.3 (`main.tex:897-919`, specifically `main.tex:900`): setting the horizontal
spectral parameter in `eq:L-yellow` (`main.tex:870-872`) to `1` (`uRt = 1`) and dividing by
`vRt` recovers `grothendieckL (α^2)⁻¹ (α / vRt)` directly. -/
theorem stochasticDesymL_q_zero_one_eq_grothendieck {α vRt : K}
    (hα : α ≠ 0) (hv : vRt ≠ 0) :
    vRt⁻¹ • stochasticDesymL (0 : K) α α 1 vRt =
      grothendieckL (α ^ 2)⁻¹ (α / vRt) := by
  simpa using stochasticDesymL_q_zero_eq_grothendieck (uRt := (1 : K)) hα one_ne_zero hv

/-- Remark A.3 (`main.tex:897-919`, specifically `main.tex:910-918`): in the limit `q → 0`
(matching `q = 0` here) and `β = α`, under the change of variables `vRt ↦ α / v`,
`zRt ↦ α / u` and normalization by `u^2 / (u^2 - v^2)`, `stochasticDesymR` equals
`grothendieckR (α^2)⁻¹ u v`. -/
theorem stochasticDesymR_q_zero_eq_grothendieck {α u v : K}
    (hα : α ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ^ 2 - v ^ 2 ≠ 0) :
    (u ^ 2 / (u ^ 2 - v ^ 2)) • stochasticDesymR (0 : K) α α (α / v) (α / u) =
      grothendieckR (α ^ 2)⁻¹ u v := by
  ext o i
  rcases o with ⟨_ | _, _ | _⟩ <;> rcases i with ⟨_ | _, _ | _⟩ <;>
    simp [Matrix.smul_apply, smul_eq_mul] <;>
    field_simp [hα, hu, hv, huv]

end GrothendieckRemark

end Papers.arxiv_2606_22004

end
