module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "Abelian-normal decimal
   expansions", arXiv:2603.04396 (v2), https://arxiv.org/abs/2603.04396. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_04396.AbelianNormality
public import Mathlib.Algebra.MvPolynomial.Basic

/-!
# Definitions for `C₁₀₀`, Substitution `ϕ`, Constant `Ξ₁₀`, and Generating Polynomials

Core definitions and finite combinatorial API for Section 2 of John M. Campbell,
*Abelian-normal decimal expansions* (`arXiv:2603.04396v2`, `PureAbelianV446.tex`), inside
`namespace Papers.arxiv_2603_04396`:

1. **Base-`100` Champernowne stream and constant (`\eqref{C100}`)**: `c100Digits`, `c100Const`,
   normality and properness inherited from `PaperLib.NumberTheory.NormalNumbers.Champernowne`.
2. **Digit-pair substitution `ϕ` (`\eqref{definephi}`)**: `phiPair`, `phi1`, `phi2`, joint
   preimage counts (`\eqref{PrXYab}`), and uniform coordinate marginals (`\eqref{twouniform}`).
3. **Constant `Ξ₁₀` (`\eqref{defineXi10}`)**: `xi10Digits` and `xi10Const`.
4. **Generating polynomials (`\eqref{defineM}`)**: `polyS`, `polyP1`, `polyP2`, `polyQ`, and
   `wordMonomial`.
-/

public section

namespace Papers.arxiv_2603_04396

open List Real MvPolynomial PaperLib

/-! ### 1. Base-`100` Champernowne Stream `c100Digits` and Constant `c100Const` -/

section ChampernowneBase100

/-- Post-decimal base-`100` digit stream of Champernowne's constant `C₁₀₀`, obtained by
concatenating the canonical MSB-first base-`100` expansions of `1, 2, 3, …`. -/
@[expose]
def c100Digits (i : ℕ) : Fin 100 := Nat.champernowneSeq 100 (by decide) i

/-- Unapplied definitional expansion of `c100Digits`. -/
theorem c100Digits_def : c100Digits = Nat.champernowneSeq 100 (by decide) := rfl

/-- Pointwise evaluation of `c100Digits`. -/
@[simp]
theorem c100Digits_apply (i : ℕ) : c100Digits i = Nat.champernowneSeq 100 (by decide) i := rfl

/-- Base-`100` Champernowne digit stream `c100Digits` satisfies `Nat.IsNormalWordSeq`. -/
theorem isNormalWordSeq_c100Digits : Nat.IsNormalWordSeq c100Digits := by
  rw [c100Digits_def]
  exact Nat.isNormalWordSeq_champernowneSeq (by decide)

/-- `c100Digits` is a proper base-`100` greedy digit sequence. -/
theorem isProperDigits_c100Digits : Real.IsProperDigits c100Digits := by
  rw [isProperDigits_iff]
  intro N
  obtain ⟨i, hi, h0⟩ :=
    Nat.exists_ge_subword_champernowneSeq (b := 100) (by decide) (fun _ : Fin 1 ↦ (0 : Fin 100)) N
  refine ⟨i, hi, ?_⟩
  have hval : (c100Digits i : ℕ) = 0 := congrArg Fin.val (h0 0)
  omega

/-- Champernowne's base-`100` constant `C₁₀₀ ∈ (0, 1)`. -/
@[expose]
noncomputable def c100Const : ℝ := Real.ofDigits c100Digits

/-- Definitional expansion of `c100Const`. -/
theorem c100Const_def : c100Const = Real.ofDigits c100Digits := rfl

/-- Champernowne's constant `C₁₀₀` is normal in base `100`. -/
theorem isNormalInBase_c100Const : Real.IsNormalInBase 100 c100Const :=
  isNormalInBase_ofDigits_of_isNormalWordSeq (by decide) isNormalWordSeq_c100Digits
    isProperDigits_c100Digits

end ChampernowneBase100

/-! ### 2. The Digit-Pair Substitution `ϕ` (`\eqref{definephi}`) -/

section SubstitutionPhi

/-- Base-`10` digit pair `ϕ(10a + b)` (`\eqref{definephi}`): maps `(1,0) ↦ (0,1)`,
`(2,1) ↦ (1,2)`, `(0,2) ↦ (2,0)`, and `(a,b) ↦ (a,b)` otherwise. -/
@[expose]
def phiPair (u : Fin 100) : Fin 10 × Fin 10 :=
  let a : Fin 10 := ⟨u.1 / 10, by omega⟩
  let b : Fin 10 := ⟨u.1 % 10, by omega⟩
  if a = 1 ∧ b = 0 then (0, 1)
  else if a = 2 ∧ b = 1 then (1, 2)
  else if a = 0 ∧ b = 2 then (2, 0)
  else (a, b)

/-- First decimal digit `ϕ₁(u)` of `ϕ(u)`. -/
@[expose]
def phi1 (u : Fin 100) : Fin 10 := (phiPair u).1

/-- Second decimal digit `ϕ₂(u)` of `ϕ(u)`. -/
@[expose]
def phi2 (u : Fin 100) : Fin 10 := (phiPair u).2

theorem phi1_def (u : Fin 100) : phi1 u = (phiPair u).1 := rfl
theorem phi2_def (u : Fin 100) : phi2 u = (phiPair u).2 := rfl

@[simp] theorem phiPair_ten : phiPair 10 = (0, 1) := by decide
@[simp] theorem phiPair_twentyOne : phiPair 21 = (1, 2) := by decide
@[simp] theorem phiPair_two : phiPair 2 = (2, 0) := by decide

/-- Joint preimage count (`\eqref{PrXYab}`): `ϕ(u) = (a, b)` has `2` solutions for
`(0,1), (1,2), (2,0)`, `0` solutions for `(1,0), (2,1), (0,2)`, and `1` solution otherwise. -/
theorem card_filter_phiPair_eq (a b : Fin 10) :
    (Finset.univ.filter fun u : Fin 100 ↦ phiPair u = (a, b)).card =
      if (a, b) = (0, 1) ∨ (a, b) = (1, 2) ∨ (a, b) = (2, 0) then 2
      else if (a, b) = (1, 0) ∨ (a, b) = (2, 1) ∨ (a, b) = (0, 2) then 0
      else 1 := by
  fin_cases a <;> fin_cases b <;> decide

/-- Uniform first-coordinate marginal (`\eqref{twouniform}`):
`# {u : Fin 100 | ϕ₁(u) = d} = 10`. -/
theorem card_filter_phi1_eq_ten (d : Fin 10) :
    (Finset.univ.filter fun u : Fin 100 ↦ phi1 u = d).card = 10 := by
  fin_cases d <;> decide

/-- Uniform second-coordinate marginal (`\eqref{twouniform}`):
`# {u : Fin 100 | ϕ₂(u) = d} = 10`. -/
theorem card_filter_phi2_eq_ten (d : Fin 10) :
    (Finset.univ.filter fun u : Fin 100 ↦ phi2 u = d).card = 10 := by
  fin_cases d <;> decide

/-- Only `u = 99` satisfies both `ϕ₁(u) = 9` and `ϕ₂(u) = 9`. -/
theorem phi1_eq_nine_and_phi2_eq_nine_iff (u : Fin 100) :
    (phi1 u = 9 ∧ phi2 u = 9) ↔ u = 99 := by
  fin_cases u <;> decide

end SubstitutionPhi

/-! ### 3. The Constant `Ξ₁₀` (`\eqref{defineXi10}`) -/

section ConstantXi10

/-- Post-decimal digit stream `x₀ x₁ x₂ … = ϕ(c₀) ϕ(c₁) …` of `Ξ₁₀`. -/
@[expose]
def xi10Digits (k : ℕ) : Fin 10 :=
  if k % 2 = 0 then phi1 (c100Digits (k / 2)) else phi2 (c100Digits (k / 2))

theorem xi10Digits_def (k : ℕ) :
    xi10Digits k =
      if k % 2 = 0 then phi1 (c100Digits (k / 2)) else phi2 (c100Digits (k / 2)) := rfl

@[simp]
theorem xi10Digits_two_mul (i : ℕ) : xi10Digits (2 * i) = phi1 (c100Digits i) := by
  simp [xi10Digits_def]

@[simp]
theorem xi10Digits_two_mul_add_one (i : ℕ) : xi10Digits (2 * i + 1) = phi2 (c100Digits i) := by
  simp [xi10Digits_def, show (2 * i + 1) / 2 = i by omega]

/-- The abelian-normal, non-normal decimal constant `Ξ₁₀ = 0.ϕ(c₁)ϕ(c₂)ϕ(c₃)⋯`. -/
@[expose]
noncomputable def xi10Const : ℝ := Real.ofDigits xi10Digits

theorem xi10Const_def : xi10Const = Real.ofDigits xi10Digits := rfl

end ConstantXi10

/-! ### 4. Generating Polynomials (`\eqref{defineM}`) -/

section GeneratingPolynomials

/-- Averaged linear form `S(z) = (1 / 10) * ∑ d : Fin 10, z_d`. -/
@[expose]
noncomputable def polyS : MvPolynomial (Fin 10) ℝ :=
  (1 / 10 : ℝ) • ∑ d : Fin 10, MvPolynomial.X d

/-- First-coordinate linear form `P₁(z) = (1 / 100) * ∑ u : Fin 100, z_{ϕ₁(u)}`. -/
@[expose]
noncomputable def polyP1 : MvPolynomial (Fin 10) ℝ :=
  (1 / 100 : ℝ) • ∑ u : Fin 100, MvPolynomial.X (phi1 u)

/-- Second-coordinate linear form `P₂(z) = (1 / 100) * ∑ u : Fin 100, z_{ϕ₂(u)}`. -/
@[expose]
noncomputable def polyP2 : MvPolynomial (Fin 10) ℝ :=
  (1 / 100 : ℝ) • ∑ u : Fin 100, MvPolynomial.X (phi2 u)

/-- Pair-block quadratic form `Q(z) = (1 / 100) * ∑ u : Fin 100, z_{ϕ₁(u)} z_{ϕ₂(u)}`. -/
@[expose]
noncomputable def polyQ : MvPolynomial (Fin 10) ℝ :=
  (1 / 100 : ℝ) • ∑ u : Fin 100, MvPolynomial.X (phi1 u) * MvPolynomial.X (phi2 u)

/-- Word monomial `M(w; z) = ∏ j, z_{w_j}` (`\eqref{defineM}`). -/
@[expose]
noncomputable def wordMonomial (w : List (Fin 10)) : MvPolynomial (Fin 10) ℝ :=
  (w.map MvPolynomial.X).prod

theorem polyS_def : polyS = (1 / 10 : ℝ) • ∑ d : Fin 10, MvPolynomial.X d := rfl
theorem polyP1_def : polyP1 = (1 / 100 : ℝ) • ∑ u : Fin 100, MvPolynomial.X (phi1 u) := rfl
theorem polyP2_def : polyP2 = (1 / 100 : ℝ) • ∑ u : Fin 100, MvPolynomial.X (phi2 u) := rfl
theorem polyQ_def :
    polyQ = (1 / 100 : ℝ) • ∑ u : Fin 100, MvPolynomial.X (phi1 u) * MvPolynomial.X (phi2 u) :=
  rfl
theorem wordMonomial_def (w : List (Fin 10)) :
    wordMonomial w = (w.map MvPolynomial.X).prod := rfl

@[simp]
theorem wordMonomial_nil : wordMonomial [] = 1 := rfl

theorem wordMonomial_singleton (d : Fin 10) : wordMonomial [d] = MvPolynomial.X d := by
  simp [wordMonomial_def]

@[simp]
theorem wordMonomial_cons (d : Fin 10) (w : List (Fin 10)) :
    wordMonomial (d :: w) = MvPolynomial.X d * wordMonomial w := by
  simp [wordMonomial_def]

@[simp]
theorem wordMonomial_append (w₁ w₂ : List (Fin 10)) :
    wordMonomial (w₁ ++ w₂) = wordMonomial w₁ * wordMonomial w₂ := by
  simp [wordMonomial_def]

end GeneratingPolynomials

end Papers.arxiv_2603_04396
