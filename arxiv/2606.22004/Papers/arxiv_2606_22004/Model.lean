module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan de Gier, Richard Kenyon, Michael
   Wheeler, Yuyang Zhou, "The five vertex model on a rectangle", arXiv:2606.22004,
   https://arxiv.org/abs/2606.22004, DOI: https://doi.org/10.4171/aihpd/240. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Asymmetric Five-Vertex Model: Vertex Weights, Operators, and Yang-Baxter Equations

This module defines the local vertex weights, `L`, `L'`, and `R` matrices on `Bool × Bool`,
tensor-space embeddings on `Bool × Bool × Bool`, and the algebraic Yang-Baxter relations
for the asymmetric five-vertex model (`arXiv:2606.22004`).

## Main declarations

* `Papers.arxiv_2606_22004.weightW1`, `weightW3`, `weightW4`, `weightW5`, `couplingF`: vertex
  weights `w₁, w₃, w₄, w₅ = w₆` and coupling `f(ζ) = (1 - r^2) / (1 - ζ)`.
* `Papers.arxiv_2606_22004.sixVertexMatrix`, `lMatrix`, `lPrimeMatrix`, `rMatrix`: `4 × 4`
  operators on `Bool × Bool` in the ordered basis `e₀⊗e₀, e₀⊗e₁, e₁⊗e₀, e₁⊗e₁`.
* `Papers.arxiv_2606_22004.embed12`, `embed13`, `embed23`, `sixVertex_ybe_iff`,
  `ybe_sixVertex_of_entries`: `8 × 8` tensor embeddings and entrywise YBE criterion.
* `Papers.arxiv_2606_22004.ybe_RLL`, `ybe_RLpLp`, `ybe_RLLp`, `ybe_RLpL`: algebraic Yang-Baxter
  identities `M₁₂ M₁₃ M₂₃ = M₂₃ M₁₃ M₁₂`.

## Source correspondence

* `sections/one.tex` (lines 13-38, 80-116): vertex weights,
  `L`, `R`, `f(ζ)`, and `RLL` Yang-Baxter equation (`eq:RLL-alg`).
* `sections/two.tex` (lines 4-26): dotted `L'` weights and
  mixed Yang-Baxter relation (`eq:YBE`).

## Formalization Notes

* `sections/two.tex:13-18` displays the `4 × 4` matrix for `L'_{ab}` with the middle two
  columns swapped relative to `\fiveWeightsDotted` (`sections/two.tex:21`). Here `lPrimeMatrix`
  matches `\fiveWeightsDotted` and satisfies the Yang-Baxter equations `ybe_RLpLp`, `ybe_RLLp`,
  and `ybe_RLpL`.
-/

public section

namespace Papers.arxiv_2606_22004

section WeightsAndMatrices

variable {K : Type*} [Field K]

/-- Rational coupling function `f(ζ) = (1 - r^2) / (1 - ζ)`. -/
def couplingF (r ζ : K) : K := (1 - r ^ 2) / (1 - ζ)

@[simp]
theorem couplingF_apply (r ζ : K) : couplingF r ζ = (1 - r ^ 2) / (1 - ζ) := by rfl

/-- Unnormalized five-vertex weight `w₁(ζ) = α * (ζ - r^2) / (1 - r^2)`. -/
def weightW1 (r α ζ : K) : K := α * (ζ - r ^ 2) / (1 - r ^ 2)

/-- Unnormalized five-vertex weight `w₃(ζ) = ζ / α`. -/
def weightW3 (α ζ : K) : K := ζ / α

/-- Unnormalized five-vertex weight `w₄(ζ) = α * ζ`. -/
def weightW4 (α ζ : K) : K := α * ζ

/-- Unnormalized corner weight `w₅(ζRt) = w₆(ζRt) = r * ζRt` for `ζ = ζRt^2`. -/
def weightW5 (r ζRt : K) : K := r * ζRt

@[simp]
theorem weightW1_apply (r α ζ : K) : weightW1 r α ζ = α * (ζ - r ^ 2) / (1 - r ^ 2) := by rfl

@[simp]
theorem weightW3_apply (α ζ : K) : weightW3 α ζ = ζ / α := by rfl

@[simp]
theorem weightW4_apply (α ζ : K) : weightW4 α ζ = α * ζ := by rfl

@[simp]
theorem weightW5_apply (r ζRt : K) : weightW5 r ζRt = r * ζRt := by rfl

/-- Six-vertex `4 × 4` matrix built from weights `(w₁, w₂, w₃, w₄, w₅, w₆)` in the ordered basis
`(false, false), (false, true), (true, false), (true, true)` (`e₀⊗e₀, e₀⊗e₁, e₁⊗e₀, e₁⊗e₁`),
matching the `4 × 4` matrix displays in `sections/one.tex`, `sections/two.tex`, and
`sections/appd.tex`:
* `((false, false), (false, false)) ↦ w₁`
* `((false, true),  (false, true))  ↦ w₃`
* `((false, true),  (true, false))  ↦ w₅`
* `((true, false),  (false, true))  ↦ w₆`
* `((true, false),  (true, false))  ↦ w₄`
* `((true, true),   (true, true))   ↦ w₂`. -/
def sixVertexMatrix (w₁ w₂ w₃ w₄ w₅ w₆ : K) :
    Matrix (Bool × Bool) (Bool × Bool) K :=
  Matrix.of fun o i ↦
    match o, i with
    | (false, false), (false, false) => w₁
    | (false, true),  (false, true)  => w₃
    | (false, true),  (true, false)  => w₅
    | (true, false),  (false, true)  => w₆
    | (true, false),  (true, false)  => w₄
    | (true, true),   (true, true)   => w₂
    | _,              _              => 0

@[simp]
theorem sixVertexMatrix_apply (w₁ w₂ w₃ w₄ w₅ w₆ : K) (o i : Bool × Bool) :
    sixVertexMatrix w₁ w₂ w₃ w₄ w₅ w₆ o i =
      match o, i with
      | (false, false), (false, false) => w₁
      | (false, true),  (false, true)  => w₃
      | (false, true),  (true, false)  => w₅
      | (true, false),  (false, true)  => w₆
      | (true, false),  (true, false)  => w₄
      | (true, true),   (true, true)   => w₂
      | _,              _              => 0 := by rfl

/-- Undotted `L`-matrix normalized by `w₁`: `L(ζ)` with `ζ = ζRt^2`. -/
def lMatrix (r α ζRt : K) : Matrix (Bool × Bool) (Bool × Bool) K :=
  let ζ := ζRt ^ 2
  let w1 := weightW1 r α ζ
  sixVertexMatrix 1 0 (weightW3 α ζ / w1) (weightW4 α ζ / w1)
    (weightW5 r ζRt / w1) (weightW5 r ζRt / w1)

/-- Dotted `L'`-matrix normalized by `w₄`: `L'(ζ)` with `ζ = ζRt^2`, matching `\fiveWeightsDotted`
in `sections/two.tex:21`. -/
def lPrimeMatrix (r α ζRt : K) : Matrix (Bool × Bool) (Bool × Bool) K :=
  let ζ := ζRt ^ 2
  let w4 := weightW4 α ζ
  sixVertexMatrix (weightW1 r α ζ / w4) 0 (weightW3 α ζ / w4) 1
    (weightW5 r ζRt / w4) (weightW5 r ζRt / w4)

/-- Intertwining `R`-matrix `R(ζ)` with `ζ = ζRt^2`. -/
def rMatrix (r α ζRt : K) : Matrix (Bool × Bool) (Bool × Bool) K :=
  let ζ := ζRt ^ 2
  sixVertexMatrix 1 1 0 (α ^ 2 / couplingF r ζ) ζRt ζRt

theorem lMatrix_def (r α ζRt : K) :
    lMatrix r α ζRt =
      let ζ := ζRt ^ 2
      let w1 := weightW1 r α ζ
      sixVertexMatrix 1 0 (weightW3 α ζ / w1) (weightW4 α ζ / w1)
        (weightW5 r ζRt / w1) (weightW5 r ζRt / w1) := by rfl

theorem lPrimeMatrix_def (r α ζRt : K) :
    lPrimeMatrix r α ζRt =
      let ζ := ζRt ^ 2
      let w4 := weightW4 α ζ
      sixVertexMatrix (weightW1 r α ζ / w4) 0 (weightW3 α ζ / w4) 1
        (weightW5 r ζRt / w4) (weightW5 r ζRt / w4) := by rfl

theorem rMatrix_def (r α ζRt : K) :
    rMatrix r α ζRt =
      let ζ := ζRt ^ 2
      sixVertexMatrix 1 1 0 (α ^ 2 / couplingF r ζ) ζRt ζRt := by rfl

/-- Embed a `4 × 4` operator `M` on factors `(1, 2)` of `V_a ⊗ V_b ⊗ V_c`. -/
def embed12 (M : Matrix (Bool × Bool) (Bool × Bool) K) :
    Matrix (Bool × Bool × Bool) (Bool × Bool × Bool) K :=
  Matrix.of fun (a', b', c') (a, b, c) ↦
    if c' = c then M (a', b') (a, b) else 0

/-- Embed a `4 × 4` operator `M` on factors `(1, 3)` of `V_a ⊗ V_b ⊗ V_c`. -/
def embed13 (M : Matrix (Bool × Bool) (Bool × Bool) K) :
    Matrix (Bool × Bool × Bool) (Bool × Bool × Bool) K :=
  Matrix.of fun (a', b', c') (a, b, c) ↦
    if b' = b then M (a', c') (a, c) else 0

/-- Embed a `4 × 4` operator `M` on factors `(2, 3)` of `V_a ⊗ V_b ⊗ V_c`. -/
def embed23 (M : Matrix (Bool × Bool) (Bool × Bool) K) :
    Matrix (Bool × Bool × Bool) (Bool × Bool × Bool) K :=
  Matrix.of fun (a', b', c') (a, b, c) ↦
    if a' = a then M (b', c') (b, c) else 0

@[simp]
theorem embed12_apply (M : Matrix (Bool × Bool) (Bool × Bool) K) (o i : Bool × Bool × Bool) :
    embed12 M o i = if o.2.2 = i.2.2 then M (o.1, o.2.1) (i.1, i.2.1) else 0 := by rfl

@[simp]
theorem embed13_apply (M : Matrix (Bool × Bool) (Bool × Bool) K) (o i : Bool × Bool × Bool) :
    embed13 M o i = if o.2.1 = i.2.1 then M (o.1, o.2.2) (i.1, i.2.2) else 0 := by rfl

@[simp]
theorem embed23_apply (M : Matrix (Bool × Bool) (Bool × Bool) K) (o i : Bool × Bool × Bool) :
    embed23 M o i = if o.1 = i.1 then M (o.2.1, o.2.2) (i.2.1, i.2.2) else 0 := by rfl

private lemma mul_embed_lhs (M₁₂ M₁₃ M₂₃ : Matrix (Bool × Bool) (Bool × Bool) K)
    (a' b' c' a b c : Bool) :
    (embed12 M₁₂ * embed13 M₁₃ * embed23 M₂₃) (a', b', c') (a, b, c) =
      ∑ x : Bool, ∑ y : Bool, ∑ z : Bool,
        M₁₂ (a', b') (x, y) * M₁₃ (x, c') (a, z) * M₂₃ (y, z) (b, c) := by
  have h123 : ∀ x y z : Bool,
      (embed12 M₁₂ * embed13 M₁₃) (a', b', c') (x, y, z) =
        ∑ w : Bool, M₁₂ (a', b') (w, y) * M₁₃ (w, c') (x, z) := by
    intro x y z
    simp only [Matrix.mul_apply, embed12_apply, embed13_apply, Fintype.sum_prod_type,
      Fintype.sum_bool]
    cases c' <;> cases y <;> simp
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, h123, embed23_apply]
  simp only [Fintype.sum_bool]
  cases a <;> simp <;> ring

private lemma mul_embed_rhs (M₁₂ M₁₃ M₂₃ : Matrix (Bool × Bool) (Bool × Bool) K)
    (a' b' c' a b c : Bool) :
    (embed23 M₂₃ * embed13 M₁₃ * embed12 M₁₂) (a', b', c') (a, b, c) =
      ∑ x : Bool, ∑ y : Bool, ∑ z : Bool,
        M₂₃ (b', c') (y, z) * M₁₃ (a', z) (x, c) * M₁₂ (x, y) (a, b) := by
  have h2313 : ∀ x y z : Bool,
      (embed23 M₂₃ * embed13 M₁₃) (a', b', c') (x, y, z) =
        ∑ w : Bool, M₂₃ (b', c') (y, w) * M₁₃ (a', w) (x, z) := by
    intro x y z
    simp only [Matrix.mul_apply, embed23_apply, embed13_apply, Fintype.sum_prod_type,
      Fintype.sum_bool]
    cases a' <;> cases y <;> simp
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, h2313, embed12_apply]
  simp only [Fintype.sum_bool]
  cases c <;> simp <;> ring

/-- General six-vertex algebraic Yang-Baxter identity for three `4 × 4` operators `M₁₂, M₁₃, M₂₃`
on `Bool × Bool × Bool`: `M₁₂ * M₁₃ * M₂₃ = M₂₃ * M₁₃ * M₁₂`. -/
theorem sixVertex_ybe_iff (M₁₂ M₁₃ M₂₃ : Matrix (Bool × Bool) (Bool × Bool) K) :
    embed12 M₁₂ * embed13 M₁₃ * embed23 M₂₃ =
      embed23 M₂₃ * embed13 M₁₃ * embed12 M₁₂ ↔
    ∀ (a' b' c' a b c : Bool),
      ∑ x : Bool, ∑ y : Bool, ∑ z : Bool,
          M₁₂ (a', b') (x, y) * M₁₃ (x, c') (a, z) * M₂₃ (y, z) (b, c) =
      ∑ x : Bool, ∑ y : Bool, ∑ z : Bool,
          M₂₃ (b', c') (y, z) * M₁₃ (a', z) (x, c) * M₁₂ (x, y) (a, b) := by
  constructor
  · intro h a' b' c' a b c
    have he := congr_fun (congr_fun h (a', b', c')) (a, b, c)
    rwa [mul_embed_lhs, mul_embed_rhs] at he
  · intro h
    ext ⟨a', b', c'⟩ ⟨a, b, c⟩
    rw [mul_embed_lhs, mul_embed_rhs]
    exact h a' b' c' a b c

private lemma ybe_sixVertex_aux
    {w1A w2A w3A w4A w5A w6A w1B w2B w3B w4B w5B w6B w1C w2C w3C w4C w5C w6C : K}
    (h1 : w1A * w3B * w5C = w1B * w3A * w5C + w3C * w5B * w6A)
    (h2 : w1A * w1C * w5B = w1B * w5A * w5C + w3C * w4A * w5B)
    (h3 : w1A * w3B * w6C = w1B * w3A * w6C + w3C * w5A * w6B)
    (h4 : w5A * w5C * w6B = w5B * w6A * w6C)
    (h5 : w1B * w4C * w5A + w4A * w5B * w6C = w1C * w4B * w5A)
    (h6 : w2B * w3C * w5A + w3A * w5B * w6C = w2C * w3B * w5A)
    (h7 : w2A * w2C * w5B = w2B * w5A * w5C + w3A * w4C * w5B)
    (h8 : w1A * w1C * w6B = w1B * w6A * w6C + w3C * w4A * w6B)
    (h9 : w1B * w4C * w6A + w4A * w5C * w6B = w1C * w4B * w6A)
    (h10 : w2B * w3C * w6A + w3A * w5C * w6B = w2C * w3B * w6A)
    (h11 : w2A * w4B * w5C = w2B * w4A * w5C + w4C * w5B * w6A)
    (h12 : w2A * w2C * w6B = w2B * w6A * w6C + w3A * w4C * w6B)
    (h13 : w2A * w4B * w6C = w2B * w4A * w6C + w4C * w5A * w6B)
    (a' b' c' a b c : Bool) :
    ∑ x : Bool, ∑ y : Bool, ∑ z : Bool,
        sixVertexMatrix w1A w2A w3A w4A w5A w6A (a', b') (x, y) *
          sixVertexMatrix w1B w2B w3B w4B w5B w6B (x, c') (a, z) *
          sixVertexMatrix w1C w2C w3C w4C w5C w6C (y, z) (b, c) =
    ∑ x : Bool, ∑ y : Bool, ∑ z : Bool,
        sixVertexMatrix w1C w2C w3C w4C w5C w6C (b', c') (y, z) *
          sixVertexMatrix w1B w2B w3B w4B w5B w6B (a', z) (x, c) *
          sixVertexMatrix w1A w2A w3A w4A w5A w6A (x, y) (a, b) := by
  simp only [Fintype.sum_bool]
  cases a' <;> cases b' <;> cases c' <;> cases a <;> cases b <;> cases c <;>
    simp only [sixVertexMatrix_apply, mul_zero, zero_mul, add_zero, zero_add]
  all_goals
    try ring1
  · linear_combination h1
  · linear_combination h2
  · linear_combination -h3
  · linear_combination h4
  · linear_combination -h5
  · linear_combination h6
  · linear_combination -h7
  · linear_combination -h8
  · linear_combination h9
  · linear_combination -h10
  · linear_combination -h4
  · linear_combination -h11
  · linear_combination h12
  · linear_combination h13

/-- Sufficient entrywise conditions for the Yang-Baxter equation
`M₁₂ * M₁₃ * M₂₃ = M₂₃ * M₁₃ * M₁₂` on three `sixVertexMatrix` operators. -/
theorem ybe_sixVertex_of_entries
    {w1A w2A w3A w4A w5A w6A w1B w2B w3B w4B w5B w6B w1C w2C w3C w4C w5C w6C : K}
    (h1 : w1A * w3B * w5C = w1B * w3A * w5C + w3C * w5B * w6A)
    (h2 : w1A * w1C * w5B = w1B * w5A * w5C + w3C * w4A * w5B)
    (h3 : w1A * w3B * w6C = w1B * w3A * w6C + w3C * w5A * w6B)
    (h4 : w5A * w5C * w6B = w5B * w6A * w6C)
    (h5 : w1B * w4C * w5A + w4A * w5B * w6C = w1C * w4B * w5A)
    (h6 : w2B * w3C * w5A + w3A * w5B * w6C = w2C * w3B * w5A)
    (h7 : w2A * w2C * w5B = w2B * w5A * w5C + w3A * w4C * w5B)
    (h8 : w1A * w1C * w6B = w1B * w6A * w6C + w3C * w4A * w6B)
    (h9 : w1B * w4C * w6A + w4A * w5C * w6B = w1C * w4B * w6A)
    (h10 : w2B * w3C * w6A + w3A * w5C * w6B = w2C * w3B * w6A)
    (h11 : w2A * w4B * w5C = w2B * w4A * w5C + w4C * w5B * w6A)
    (h12 : w2A * w2C * w6B = w2B * w6A * w6C + w3A * w4C * w6B)
    (h13 : w2A * w4B * w6C = w2B * w4A * w6C + w4C * w5A * w6B) :
    embed12 (sixVertexMatrix w1A w2A w3A w4A w5A w6A) *
        embed13 (sixVertexMatrix w1B w2B w3B w4B w5B w6B) *
        embed23 (sixVertexMatrix w1C w2C w3C w4C w5C w6C) =
      embed23 (sixVertexMatrix w1C w2C w3C w4C w5C w6C) *
        embed13 (sixVertexMatrix w1B w2B w3B w4B w5B w6B) *
        embed12 (sixVertexMatrix w1A w2A w3A w4A w5A w6A) :=
  (sixVertex_ybe_iff _ _ _).mpr
    (ybe_sixVertex_aux h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13)

private lemma sq_sub_mul_sq_ne_zero {uRt vRt r : K} (hv : vRt ≠ 0)
    (huv : (uRt / vRt) ^ 2 - r ^ 2 ≠ 0) :
    uRt ^ 2 - r ^ 2 * vRt ^ 2 ≠ 0 := by
  intro h
  apply huv
  rw [div_pow, sub_eq_zero, div_eq_iff (pow_ne_zero 2 hv)]
  exact sub_eq_zero.mp h

private lemma lMatrix_eq_explicit {r α ζRt : K} (hr1 : 1 - r ^ 2 ≠ 0)
    (hζ0 : ζRt ≠ 0) (hζ : ζRt ^ 2 - r ^ 2 ≠ 0) (hα : α ≠ 0) :
    lMatrix r α ζRt = sixVertexMatrix 1 0
      (ζRt ^ 2 * (1 - r ^ 2) / (α ^ 2 * (ζRt ^ 2 - r ^ 2)))
      (ζRt ^ 2 * (1 - r ^ 2) / (ζRt ^ 2 - r ^ 2))
      (r * ζRt * (1 - r ^ 2) / (α * (ζRt ^ 2 - r ^ 2)))
      (r * ζRt * (1 - r ^ 2) / (α * (ζRt ^ 2 - r ^ 2))) := by
  rw [lMatrix_def]
  simp only [weightW1_apply, weightW3_apply, weightW4_apply, weightW5_apply]
  congr 1 <;> field_simp [hr1, hζ0, hζ, hα]

private lemma lPrimeMatrix_eq_explicit {r α ζRt : K} (hr1 : 1 - r ^ 2 ≠ 0)
    (hζ0 : ζRt ≠ 0) (hα : α ≠ 0) :
    lPrimeMatrix r α ζRt = sixVertexMatrix
      ((ζRt ^ 2 - r ^ 2) / ((1 - r ^ 2) * ζRt ^ 2)) 0 (1 / α ^ 2) 1
      (r / (α * ζRt)) (r / (α * ζRt)) := by
  rw [lPrimeMatrix_def]
  simp only [weightW1_apply, weightW3_apply, weightW4_apply, weightW5_apply]
  congr 1 <;> field_simp [hr1, hζ0, hα]

private lemma rMatrix_eq_explicit {r α ζRt : K} (hr1 : 1 - r ^ 2 ≠ 0) :
    rMatrix r α ζRt = sixVertexMatrix 1 1 0
      (α ^ 2 * (1 - ζRt ^ 2) / (1 - r ^ 2)) ζRt ζRt := by
  rw [rMatrix_def]
  simp only [couplingF_apply]
  congr 1
  field_simp [hr1]

/-- Scalar `RLL` Yang-Baxter equation for the undotted five-vertex `L`-matrix and `R`-matrix:
`R_{ab}(z/v) L_{ac}(u/v) L_{bc}(u/z) = L_{bc}(u/z) L_{ac}(u/v) R_{ab}(z/v)`. -/
theorem ybe_RLL {r α uRt vRt zRt : K}
    (hr1 : 1 - r ^ 2 ≠ 0) (hr0 : r ≠ 0) (hα : α ≠ 0)
    (hu : uRt ≠ 0) (hv : vRt ≠ 0) (hz : zRt ≠ 0)
    (huv : (uRt / vRt) ^ 2 - r ^ 2 ≠ 0) (huz : (uRt / zRt) ^ 2 - r ^ 2 ≠ 0) :
    embed12 (rMatrix r α (zRt / vRt)) *
        embed13 (lMatrix r α (uRt / vRt)) *
        embed23 (lMatrix r α (uRt / zRt)) =
      embed23 (lMatrix r α (uRt / zRt)) *
        embed13 (lMatrix r α (uRt / vRt)) *
        embed12 (rMatrix r α (zRt / vRt)) := by
  have huv' : uRt ^ 2 - r ^ 2 * vRt ^ 2 ≠ 0 := sq_sub_mul_sq_ne_zero hv huv
  have huz' : uRt ^ 2 - r ^ 2 * zRt ^ 2 ≠ 0 := sq_sub_mul_sq_ne_zero hz huz
  have huv'' : uRt ^ 2 - vRt ^ 2 * r ^ 2 ≠ 0 := fun h ↦ huv' (by linear_combination h)
  have huz'' : uRt ^ 2 - zRt ^ 2 * r ^ 2 ≠ 0 := fun h ↦ huz' (by linear_combination h)
  have hd1 : (uRt / zRt) ^ 2 - r ^ 2 = (uRt ^ 2 - r ^ 2 * zRt ^ 2) / zRt ^ 2 := by
    field_simp [hz]
  have hd2 : (uRt / vRt) ^ 2 - r ^ 2 = (uRt ^ 2 - r ^ 2 * vRt ^ 2) / vRt ^ 2 := by
    field_simp [hv]
  rw [rMatrix_eq_explicit hr1,
    lMatrix_eq_explicit hr1 (div_ne_zero hu hv) huv hα,
    lMatrix_eq_explicit hr1 (div_ne_zero hu hz) huz hα]
  apply ybe_sixVertex_of_entries
  · simp only [hd1, hd2]; field_simp [hr1, hr0, hα, hu, hv, hz, huv', huz', huv'', huz'']; ring1
  all_goals
    simp only [hd1, hd2]
    field_simp [hr1, hr0, hα, hu, hv, hz, huv', huz', huv'', huz'']
  all_goals ring1

/-- Scalar `RL'L'` Yang-Baxter equation for the dotted five-vertex `L'`-matrix and `R`-matrix. -/
theorem ybe_RLpLp {r α uRt vRt zRt : K}
    (hr1 : 1 - r ^ 2 ≠ 0) (hr0 : r ≠ 0) (hα : α ≠ 0)
    (hu : uRt ≠ 0) (hv : vRt ≠ 0) (hz : zRt ≠ 0) :
    embed12 (rMatrix r α (zRt / vRt)) *
        embed13 (lPrimeMatrix r α (uRt / vRt)) *
        embed23 (lPrimeMatrix r α (uRt / zRt)) =
      embed23 (lPrimeMatrix r α (uRt / zRt)) *
        embed13 (lPrimeMatrix r α (uRt / vRt)) *
        embed12 (rMatrix r α (zRt / vRt)) := by
  rw [rMatrix_eq_explicit hr1,
    lPrimeMatrix_eq_explicit hr1 (div_ne_zero hu hv) hα,
    lPrimeMatrix_eq_explicit hr1 (div_ne_zero hu hz) hα]
  apply ybe_sixVertex_of_entries
  all_goals field_simp [hr1, hr0, hα, hu, hv, hz]
  all_goals ring1

/-- Mixed `RLL'` Yang-Baxter equation (undotted `L` on factor `a`, dotted `L'` on factor `b`). -/
theorem ybe_RLLp {r α uRt vRt zRt : K}
    (hr1 : 1 - r ^ 2 ≠ 0) (hr0 : r ≠ 0) (hα : α ≠ 0)
    (hu : uRt ≠ 0) (hv : vRt ≠ 0) (hz : zRt ≠ 0)
    (huv : (uRt / vRt) ^ 2 - r ^ 2 ≠ 0) :
    embed12 (rMatrix r α (zRt / vRt)) *
        embed13 (lMatrix r α (uRt / vRt)) *
        embed23 (lPrimeMatrix r α (uRt / zRt)) =
      embed23 (lPrimeMatrix r α (uRt / zRt)) *
        embed13 (lMatrix r α (uRt / vRt)) *
        embed12 (rMatrix r α (zRt / vRt)) := by
  have huv' : uRt ^ 2 - r ^ 2 * vRt ^ 2 ≠ 0 := sq_sub_mul_sq_ne_zero hv huv
  have huv'' : uRt ^ 2 - vRt ^ 2 * r ^ 2 ≠ 0 := fun h ↦ huv' (by linear_combination h)
  have hd2 : (uRt / vRt) ^ 2 - r ^ 2 = (uRt ^ 2 - r ^ 2 * vRt ^ 2) / vRt ^ 2 := by
    field_simp [hv]
  rw [rMatrix_eq_explicit hr1,
    lMatrix_eq_explicit hr1 (div_ne_zero hu hv) huv hα,
    lPrimeMatrix_eq_explicit hr1 (div_ne_zero hu hz) hα]
  apply ybe_sixVertex_of_entries
  all_goals
    simp only [hd2]
    field_simp [hr1, hr0, hα, hu, hv, hz, huv', huv'']
  all_goals ring1

/-- Mixed `RL'L` Yang-Baxter equation (dotted `L'` on factor `a`, undotted `L` on factor `b`). -/
theorem ybe_RLpL {r α uRt vRt zRt : K}
    (hr1 : 1 - r ^ 2 ≠ 0) (hr0 : r ≠ 0) (hα : α ≠ 0)
    (hu : uRt ≠ 0) (hv : vRt ≠ 0) (hz : zRt ≠ 0)
    (huz : (uRt / zRt) ^ 2 - r ^ 2 ≠ 0) :
    embed12 (rMatrix r α (zRt / vRt)) *
        embed13 (lPrimeMatrix r α (uRt / vRt)) *
        embed23 (lMatrix r α (uRt / zRt)) =
      embed23 (lMatrix r α (uRt / zRt)) *
        embed13 (lPrimeMatrix r α (uRt / vRt)) *
        embed12 (rMatrix r α (zRt / vRt)) := by
  have huz' : uRt ^ 2 - r ^ 2 * zRt ^ 2 ≠ 0 := sq_sub_mul_sq_ne_zero hz huz
  have huz'' : uRt ^ 2 - zRt ^ 2 * r ^ 2 ≠ 0 := fun h ↦ huz' (by linear_combination h)
  have hd1 : (uRt / zRt) ^ 2 - r ^ 2 = (uRt ^ 2 - r ^ 2 * zRt ^ 2) / zRt ^ 2 := by
    field_simp [hz]
  rw [rMatrix_eq_explicit hr1,
    lPrimeMatrix_eq_explicit hr1 (div_ne_zero hu hv) hα,
    lMatrix_eq_explicit hr1 (div_ne_zero hu hz) huz hα]
  apply ybe_sixVertex_of_entries
  all_goals
    simp only [hd1]
    field_simp [hr1, hr0, hα, hu, hv, hz, huz', huz'']
  all_goals ring1

end WeightsAndMatrices

end Papers.arxiv_2606_22004

end
