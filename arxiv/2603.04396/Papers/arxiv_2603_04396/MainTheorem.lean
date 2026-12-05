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

public import Papers.arxiv_2603_04396.Xi10AbelianNormal
public import Papers.arxiv_2603_04396.Xi10NonNormal

/-!
# Main Theorem: An Abelian-Normal, Non-Normal Decimal Constant (`Ξ₁₀`)

Assembles Theorem 1 and separation witnesses for John M. Campbell,
*Abelian-normal decimal expansions* (`arXiv:2603.04396v2`, `PureAbelianV446.tex`), inside
`namespace Papers.arxiv_2603_04396` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

* `xi10Const_abelianNormal_not_normal`: `Ξ₁₀` is abelian-normal in base `10`
  yet fails to be normal in base `10`.
* `exists_abelianNormalInBase_not_isNormalInBase`: existence of `α ∈ (0, 1)` that is
  abelian-normal in base `10` and not normal in base `10`.
* `exists_abelianNormalInBase_not_isNormalInBase_ge_one`: shifted separation witness `1 + Ξ₁₀ ≥ 1`.
* `c10Const_abelianNormal_and_normal`: `C₁₀` is both normal and abelian-normal in base `10`,
  matching the introductory implication and Example 1.
-/

public section

namespace Papers.arxiv_2603_04396

open List Real

/-- **Theorem 1**: the constant `Ξ₁₀ = 0.ϕ(c₁)ϕ(c₂)ϕ(c₃)⋯` is
abelian-normal in base `10` yet not normal in base `10`. -/
theorem xi10Const_abelianNormal_not_normal :
    IsAbelianNormalInBase 10 xi10Const ∧ ¬ Real.IsNormalInBase 10 xi10Const :=
  ⟨isAbelianNormalInBase_xi10Const, not_isNormalInBase_xi10Const⟩

/-- Existence of a real constant `α ∈ (0, 1)` that is abelian-normal in base `10` yet not normal
in base `10`. -/
theorem exists_abelianNormalInBase_not_isNormalInBase :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      IsAbelianNormalInBase 10 α ∧ ¬ Real.IsNormalInBase 10 α :=
  ⟨xi10Const, xi10Const_pos, xi10Const_lt_one,
    isAbelianNormalInBase_xi10Const, not_isNormalInBase_xi10Const⟩

/-- Integer translation of `Ξ₁₀` (`1 + Ξ₁₀ ≥ 1`) is likewise abelian-normal in base `10` yet
not normal in base `10`. -/
theorem one_add_xi10Const_abelianNormal_not_normal :
    1 ≤ 1 + xi10Const ∧
      IsAbelianNormalInBase 10 (1 + xi10Const) ∧ ¬ Real.IsNormalInBase 10 (1 + xi10Const) := by
  have hfract : Int.fract (1 + xi10Const) = xi10Const := by
    rw [add_comm 1 xi10Const, ← Int.cast_one, Int.fract_add_intCast,
      Int.fract_eq_self.mpr xi10Const_mem_Ico]
  refine ⟨by linarith [xi10Const_pos], ?_, ?_⟩
  · rw [isAbelianNormalInBase_iff_isAbelianNormal, hfract]
    refine ⟨by decide, by linarith [xi10Const_pos], ?_⟩
    rw [digits_xi10Const]
    exact isAbelianNormal_xi10Digits
  · rw [add_comm 1 xi10Const, ← Int.cast_one, Real.isNormalInBase_add_intCast_iff]
    exact not_isNormalInBase_xi10Const

/-- Existence of a real constant `α ≥ 1` that is abelian-normal in base `10` yet not normal in
base `10`. -/
theorem exists_abelianNormalInBase_not_isNormalInBase_ge_one :
    ∃ α : ℝ, 1 ≤ α ∧ IsAbelianNormalInBase 10 α ∧ ¬ Real.IsNormalInBase 10 α :=
  ⟨1 + xi10Const, one_add_xi10Const_abelianNormal_not_normal⟩

/-- Joint positive sanity check on Champernowne's constant `C₁₀`: `C₁₀ ∈ (0, 1)` is normal and
abelian-normal in base `10`, with `A_{12}(C₁₀, 50) = 3` and `B_{12}(C₁₀, 50) = 5`
(Example 1). -/
theorem c10Const_abelianNormal_and_normal :
    0 < c10Const ∧ c10Const < 1 ∧ Real.IsNormalInBase 10 c10Const ∧
      IsAbelianNormalInBase 10 c10Const ∧
      digitBlockCount 10 [1, 2] c10Const 50 = 3 ∧
      abelianBlockCount 10 [1, 2] c10Const 50 = 5 :=
  ⟨c10Const_pos, c10Const_lt_one, isNormalInBase_c10Const, isAbelianNormalInBase_c10Const,
    digitBlockCount_and_abelianBlockCount_c10Const⟩

/-- Joint non-vacuity and concrete display witness on `Ξ₁₀`: `Ξ₁₀ ∈ (0, 1)` has initial `24`
digits `0.01|20|03|04|05|06|07|08|09|01|11|12`, `[0, 1]` density `3 / 200`, and satisfies
Theorem 1. -/
theorem xi10Const_witness_summary :
    0 < xi10Const ∧ xi10Const < 1 ∧
      List.infPrefix xi10Digits 24 =
        [0, 1, 2, 0, 0, 3, 0, 4, 0, 5, 0, 6, 0, 7, 0, 8, 0, 9, 0, 1, 1, 1, 1, 2] ∧
      IsAbelianNormalInBase 10 xi10Const ∧ ¬ Real.IsNormalInBase 10 xi10Const :=
  ⟨xi10Const_pos, xi10Const_lt_one, infPrefix_xi10Digits_twentyFour,
    isAbelianNormalInBase_xi10Const, not_isNormalInBase_xi10Const⟩

end Papers.arxiv_2603_04396
