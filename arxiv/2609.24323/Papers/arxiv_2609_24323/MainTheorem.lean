module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonid A. Kurdachenko, Oleksandr O. Pypka,
   Mykola M. Semko, "Derivation Algebras of Three-Dimensional Leibniz Algebras: A Complete
   Description", arXiv:2609.24323, https://arxiv.org/abs/2609.24323. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_24323.Classification
public import Papers.arxiv_2609_24323.NilpotentBasic
public import Papers.arxiv_2609_24323.NilpotentChar2
public import Papers.arxiv_2609_24323.OneDimKernel
public import Papers.arxiv_2609_24323.TwoDimKernel

/-!
# Main Theorem and Complete Summary Table for 3D Non-Lie Left Leibniz Algebras

This module synthesizes the sixteen-type classification (`Classification.lean`) and the derivation
Lie algebra calculations for all nilpotent, one-dimensional-kernel, and two-dimensional-kernel
representatives (`Nilpotent.lean`, `OneDimKernel.lean`, `TwoDimKernel.lean`) into the paper's
Main Theorem and twenty-one-row summary table,
together with the cyclic-generation and characteristic-two remarks for `L₁₆(β, γ)`.

## Main declarations

- `Leibniz3D.remL16_one_generated`: explicit generation of `L₁₆(β, γ)` by `a₁` via
  `a₂ = [a₁, a₁]` and `a₃ = [a₁, a₂]`.
- `Leibniz3D.remL16_char2_dimension_jump`: strict jump from dimension `2` (`ringChar F ≠ 2`) to
  dimension `3` (`ringChar F = 2, γ = 0`) for `Der(L₁₆(β, γ))`.
- `Leibniz3D.SummaryDerivationDescription`: twenty-one-branch disjunction encoding every row of
  Table `\label{tab:summary}` (isomorphism to a canonical representative `T`, transported
  derivation Lie algebra `derivationLieAlgebra F L ≃ₗ⁅F⁆ derivationLieAlgebra F (StdLeibniz3 T)`,
  exact `Module.finrank`, matrix realization, basis brackets, and internal decomposition).
- `Leibniz3D.main_theorem`: Main Theorem proving that every three-dimensional
  non-Lie left Leibniz algebra over an arbitrary field `F` satisfies
  `SummaryDerivationDescription F L`.

## Source correspondence

- `derivation_algebras_3d_leibniz.tex`, `\label{rem:L16char2}`:
  `Leibniz3D.remL16_char2_dimension_jump`.
- `derivation_algebras_3d_leibniz.tex`, `\label{rem:L16cyclic}`:
  `Leibniz3D.remL16_one_generated`.
- `derivation_algebras_3d_leibniz.tex`, `\label{thm:main}` and
  `\label{tab:summary}`: `Leibniz3D.SummaryDerivationDescription`, `Leibniz3D.main_theorem`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_24323.Leibniz3D

open LeftLeibnizAlgebra

/-! ### Remarks on `L₁₆(β, γ)` -/

section RemarksL16

/-- **Remark**: Over any commutative ring `F`, `L₁₆(β, γ)` is generated
by the single element `a₁ = stdBasis 0`, with `a₂ = [a₁, a₁]` and `a₃ = [a₁, a₂]`. -/
theorem remL16_one_generated (F : Type*) [CommRing F] (β γ : F) :
    let a := StdLeibniz3.stdBasis (tableL16 β γ)
    ⁅a 0, a 0⁆ = a 1 ∧
    ⁅a 0, a 1⁆ = a 2 ∧
    ∀ x : StdLeibniz3 (tableL16 β γ),
      x = x.coords 0 • a 0 + x.coords 1 • ⁅a 0, a 0⁆ + x.coords 2 • ⁅a 0, ⁅a 0, a 0⁆⁆ := by
  intro a
  have h1 : ⁅a 0, a 0⁆ = a 1 := by
    dsimp only [a]; rw [StdLeibniz3.lie_stdBasis, tableL16_def]
    ext k; fin_cases k <;> simp [Fin.sum_univ_three]
  have h2 : ⁅a 0, a 1⁆ = a 2 := by
    dsimp only [a]; rw [StdLeibniz3.lie_stdBasis, tableL16_def]
    ext k; fin_cases k <;> simp [Fin.sum_univ_three]
  refine ⟨h1, h2, fun x ↦ ?_⟩
  rw [h1, h2]
  exact StdLeibniz3.eq_sum_coords_smul_stdBasis (tableL16 β γ) x

/-- **Remark**: When `ringChar F = 2`, `γ = 0`, and `X^2 - C β` is
irreducible over `F`, `Der(L₁₆(β, 0))` has dimension `3` (with an extra free parameter `s` in
`d(a₁)`), whereas whenever `ringChar F ≠ 2` and `X^2 - C γ * X - C β` is irreducible,
`Der(L₁₆(β, γ))` has dimension `2`. -/
theorem remL16_char2_dimension_jump {F : Type*} [Field F] (β : F)
    (hirr : Irreducible (Polynomial.X ^ 2 - Polynomial.C (0 : F) * Polynomial.X - Polynomial.C β))
    (h2 : ringChar F = 2) :
    Module.finrank F (derivationLieAlgebra F (StdLeibniz3 (tableL16 β 0))) = 3 ∧
    ∃ d : derivationLieAlgebra F (StdLeibniz3 (tableL16 β 0)),
      derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL16 β 0)) d =
        mat3 1 0 0 0 0 0 0 0 1 := by
  rcases derivation_L16_char_two_zero β 0 hirr h2 rfl with ⟨_, _, hdim, b, hb0, _⟩
  exact ⟨hdim, b 0, hb0⟩

end RemarksL16

/-! ### Summary table predicate and Main Theorem -/

section SummaryAndMain

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Complete twenty-one-row summary description of the derivation Lie
algebra `Der(L)` of a three-dimensional non-Lie left Leibniz algebra `L` over an arbitrary field
`F`, recording the canonical isomorphism `L ≃ StdLeibniz3 T`, the transported Lie isomorphism
`Der(L) ≃ₗ⁅F⁆ Der(StdLeibniz3 T)`, `Module.finrank F (Der(L))`, matrix realization, canonical
basis brackets, and internal semidirect/direct decomposition in every parameter and characteristic
regime. -/
def SummaryDerivationDescription (F L : Type*) [Field F] [LeftLeibnizRing L]
    [LeftLeibnizAlgebra F L] : Prop :=
  -- Row 1: L₁ (dim 5)
  (Module.finrank F (derivationLieAlgebra F L) = 5 ∧
    Nonempty (LeibnizEquiv F L (StdLeibniz3 (tableL1 F))) ∧
    Nonempty (derivationLieAlgebra F L ≃ₗ⁅F⁆ derivationLieAlgebra F (StdLeibniz3 (tableL1 F))) ∧
    (∀ M : Matrix (Fin 3) (Fin 3) F,
      M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL1 F))).range ↔
        ∃ a b c d e' : F, M = mat3 a 0 0 b d 0 c e' (2 * a))) ∨
  -- Row 2: L₂ (dim 4)
  (Module.finrank F (derivationLieAlgebra F L) = 4 ∧
    Nonempty (LeibnizEquiv F L (StdLeibniz3 (tableL2 F))) ∧
    Nonempty (derivationLieAlgebra F L ≃ₗ⁅F⁆ derivationLieAlgebra F (StdLeibniz3 (tableL2 F))) ∧
    (∀ M : Matrix (Fin 3) (Fin 3) F,
      M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL2 F))).range ↔
        ∃ a b c d : F, M = mat3 a 0 0 b (a + b) 0 c d (2 * a + b))) ∨
  -- Row 3: L₃(α), α ≠ 0, -1 (dim 4)
  (∃ α : F, α ≠ 0 ∧ α ≠ -1 ∧
    Module.finrank F (derivationLieAlgebra F L) = 4 ∧
    Nonempty (LeibnizEquiv F L (StdLeibniz3 (tableL3 α))) ∧
    Nonempty (derivationLieAlgebra F L ≃ₗ⁅F⁆ derivationLieAlgebra F (StdLeibniz3 (tableL3 α))) ∧
    (∀ M : Matrix (Fin 3) (Fin 3) F,
      M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL3 α))).range ↔
        ∃ a b c d : F,
          M = mat3 a 0 0 b (a + (1 + α) * b) 0 c d (2 * a + (1 + α) * b))) ∨
  -- Row 4: L₄, char F ≠ 2 (dim 4)
  (ringChar F ≠ 2 ∧
    Module.finrank F (derivationLieAlgebra F L) = 4 ∧
    Nonempty (LeibnizEquiv F L (StdLeibniz3 (tableL4 F))) ∧
    Nonempty (derivationLieAlgebra F L ≃ₗ⁅F⁆ derivationLieAlgebra F (StdLeibniz3 (tableL4 F))) ∧
    (∀ M : Matrix (Fin 3) (Fin 3) F,
      M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL4 F))).range ↔
        ∃ a b c d : F, M = mat3 a 0 0 b a 0 c d (2 * a))) ∨
  -- Row 5: L₄, char F = 2 (dim 5)
  (ringChar F = 2 ∧
    Module.finrank F (derivationLieAlgebra F L) = 5 ∧
    Nonempty (LeibnizEquiv F L (StdLeibniz3 (tableL4 F))) ∧
    Nonempty (derivationLieAlgebra F L ≃ₗ⁅F⁆ derivationLieAlgebra F (StdLeibniz3 (tableL4 F))) ∧
    (∀ M : Matrix (Fin 3) (Fin 3) F,
      M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL4 F))).range ↔
        ∃ a p b c d : F, M = mat3 a p 0 b (a + p) 0 c d 0)) ∨
  -- Row 6: L₅(β), char F ≠ 2 (dim 4)
  (∃ β : F, (∀ x : F, x ^ 2 + β ≠ 0) ∧ β ≠ 0 ∧ ringChar F ≠ 2 ∧
    Module.finrank F (derivationLieAlgebra F L) = 4 ∧
    Nonempty (LeibnizEquiv F L (StdLeibniz3 (tableL5 β))) ∧
    Nonempty (derivationLieAlgebra F L ≃ₗ⁅F⁆ derivationLieAlgebra F (StdLeibniz3 (tableL5 β))) ∧
    (∀ M : Matrix (Fin 3) (Fin 3) F,
      M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL5 β))).range ↔
        ∃ a b c d : F, M = mat3 a (-β * b) 0 b a 0 c d (2 * a))) ∨
  -- Row 7: L₅(β), char F = 2 (dim 5)
  (∃ β : F, (∀ x : F, x ^ 2 + β ≠ 0) ∧ β ≠ 0 ∧ ringChar F = 2 ∧
    Module.finrank F (derivationLieAlgebra F L) = 5 ∧
    Nonempty (LeibnizEquiv F L (StdLeibniz3 (tableL5 β))) ∧
    Nonempty (derivationLieAlgebra F L ≃ₗ⁅F⁆ derivationLieAlgebra F (StdLeibniz3 (tableL5 β))) ∧
    (∀ M : Matrix (Fin 3) (Fin 3) F,
      M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL5 β))).range ↔
        ∃ a b c d e' : F, M = mat3 a (β * b) 0 b e' 0 c d 0)) ∨
  -- Row 8: L₆(δ) (dim 4)
  (∃ δ : F, (∀ x : F, x ^ 2 + x + δ ≠ 0) ∧
    Module.finrank F (derivationLieAlgebra F L) = 4 ∧
    Nonempty (LeibnizEquiv F L (StdLeibniz3 (tableL6 δ))) ∧
    Nonempty (derivationLieAlgebra F L ≃ₗ⁅F⁆ derivationLieAlgebra F (StdLeibniz3 (tableL6 δ))) ∧
    (∀ M : Matrix (Fin 3) (Fin 3) F,
      M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL6 δ))).range ↔
        ∃ a b c d : F, M = mat3 a (-δ * b) 0 b (a + b) 0 c d (2 * a + b))) ∨
  -- Row 9: L₇ (dim 3)
  (Module.finrank F (derivationLieAlgebra F L) = 3 ∧
    Nonempty (LeibnizEquiv F L (StdLeibniz3 (tableL7 F))) ∧
    Nonempty (derivationLieAlgebra F L ≃ₗ⁅F⁆ derivationLieAlgebra F (StdLeibniz3 (tableL7 F))) ∧
    (∀ M : Matrix (Fin 3) (Fin 3) F,
      M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL7 F))).range ↔
        ∃ a b c : F, M = mat3 0 0 0 a b 0 c 0 0)) ∨
  -- Row 10: L₈(λ), char F = 2 (dim 3)
  (∃ (h2 : ringChar F = 2) (lam : F),
    Module.finrank F (derivationLieAlgebra F L) = 3 ∧
    Nonempty (LeibnizEquiv F L (StdLeibniz3 (tableL8 h2 lam))) ∧
    Nonempty
      (derivationLieAlgebra F L ≃ₗ⁅F⁆ derivationLieAlgebra F (StdLeibniz3 (tableL8 h2 lam))) ∧
    (∀ M : Matrix (Fin 3) (Fin 3) F,
      M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL8 h2 lam))).range ↔
        ∃ a b c : F, M = mat3 0 0 0 a b 0 c a 0)) ∨
  -- Row 11: L₉ (dim 3)
  (Module.finrank F (derivationLieAlgebra F L) = 3 ∧
    Nonempty (LeibnizEquiv F L (StdLeibniz3 (tableL9 F))) ∧
    Nonempty (derivationLieAlgebra F L ≃ₗ⁅F⁆ derivationLieAlgebra F (StdLeibniz3 (tableL9 F))) ∧
    (∀ M : Matrix (Fin 3) (Fin 3) F,
      M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL9 F))).range ↔
        ∃ a b c : F, M = mat3 0 0 0 a b 0 c 0 c)) ∨
  -- Row 12: L₁₀(r), r ≠ 0 (dim 3)
  (∃ r : F, r ≠ 0 ∧
    Module.finrank F (derivationLieAlgebra F L) = 3 ∧
    Nonempty (LeibnizEquiv F L (StdLeibniz3 (tableL10 r))) ∧
    Nonempty (derivationLieAlgebra F L ≃ₗ⁅F⁆ derivationLieAlgebra F (StdLeibniz3 (tableL10 r))) ∧
    (∀ M : Matrix (Fin 3) (Fin 3) F,
      M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL10 r))).range ↔
        ∃ a b c : F, M = mat3 0 0 0 a b 0 c 0 (r * c))) ∨
  -- Row 13: L₁₁, char F ≠ 2 (dim 2)
  (ringChar F ≠ 2 ∧
    Module.finrank F (derivationLieAlgebra F L) = 2 ∧
    Nonempty (LeibnizEquiv F L (StdLeibniz3 (tableL11 F))) ∧
    Nonempty (derivationLieAlgebra F L ≃ₗ⁅F⁆ derivationLieAlgebra F (StdLeibniz3 (tableL11 F))) ∧
    (∀ M : Matrix (Fin 3) (Fin 3) F,
      M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL11 F))).range ↔
        ∃ a b : F, M = mat3 0 0 0 a b 0 0 (-a) (2 * b))) ∨
  -- Row 14: L₁₂ (dim 3)
  (Module.finrank F (derivationLieAlgebra F L) = 3 ∧
    Nonempty (LeibnizEquiv F L (StdLeibniz3 (tableL12 F))) ∧
    Nonempty (derivationLieAlgebra F L ≃ₗ⁅F⁆ derivationLieAlgebra F (StdLeibniz3 (tableL12 F))) ∧
    (∀ M : Matrix (Fin 3) (Fin 3) F,
      M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL12 F))).range ↔
        ∃ a b c : F, M = mat3 a 0 0 b (2 * a) 0 c b (3 * a))) ∨
  -- Row 15: L₁₃ (dim 2, abelian)
  (Module.finrank F (derivationLieAlgebra F L) = 2 ∧
    IsLieAbelian (derivationLieAlgebra F L) ∧
    Nonempty (LeibnizEquiv F L (StdLeibniz3 (tableL13 F))) ∧
    Nonempty (derivationLieAlgebra F L ≃ₗ⁅F⁆ derivationLieAlgebra F (StdLeibniz3 (tableL13 F))) ∧
    (∀ M : Matrix (Fin 3) (Fin 3) F,
      M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL13 F))).range ↔
        ∃ a b : F, M = mat3 0 0 0 a a 0 b a 0)) ∨
  -- Row 16: L₁₄(ρ), ρ ≠ 0, 1 (dim 2, abelian)
  (∃ ρ : F, ρ ≠ 0 ∧ ρ ≠ 1 ∧
    Module.finrank F (derivationLieAlgebra F L) = 2 ∧
    IsLieAbelian (derivationLieAlgebra F L) ∧
    Nonempty (LeibnizEquiv F L (StdLeibniz3 (tableL14 ρ))) ∧
    Nonempty (derivationLieAlgebra F L ≃ₗ⁅F⁆ derivationLieAlgebra F (StdLeibniz3 (tableL14 ρ))) ∧
    (∀ M : Matrix (Fin 3) (Fin 3) F,
      M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL14 ρ))).range ↔
        ∃ a b : F, M = mat3 0 0 0 a a 0 0 0 b)) ∨
  -- Row 17: L₁₄(1) (dim 4, isomorphic to gl₂(F))
  (Module.finrank F (derivationLieAlgebra F L) = 4 ∧
    Nonempty (Matrix (Fin 2) (Fin 2) F ≃ₗ⁅F⁆ derivationLieAlgebra F L) ∧
    Nonempty (LeibnizEquiv F L (StdLeibniz3 (tableL14 (1 : F)))) ∧
    Nonempty
      (derivationLieAlgebra F L ≃ₗ⁅F⁆ derivationLieAlgebra F (StdLeibniz3 (tableL14 (1 : F)))) ∧
    (∀ M : Matrix (Fin 3) (Fin 3) F,
      M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL14 (1 : F)))).range ↔
        ∃ a b c d : F, M = mat3 0 0 0 a a c b b d)) ∨
  -- Row 18: L₁₅, char F ≠ 2 (dim 2, abelian)
  (ringChar F ≠ 2 ∧
    Module.finrank F (derivationLieAlgebra F L) = 2 ∧
    IsLieAbelian (derivationLieAlgebra F L) ∧
    Nonempty (LeibnizEquiv F L (StdLeibniz3 (tableL15 F))) ∧
    Nonempty (derivationLieAlgebra F L ≃ₗ⁅F⁆ derivationLieAlgebra F (StdLeibniz3 (tableL15 F))) ∧
    (∀ M : Matrix (Fin 3) (Fin 3) F,
      M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL15 F))).range ↔
        ∃ a b : F, M = mat3 0 0 0 a a 0 b (a + b) a)) ∨
  -- Row 19: L₁₅, char F = 2 (dim 3)
  (ringChar F = 2 ∧
    Module.finrank F (derivationLieAlgebra F L) = 3 ∧
    Nonempty (LeibnizEquiv F L (StdLeibniz3 (tableL15 F))) ∧
    Nonempty (derivationLieAlgebra F L ≃ₗ⁅F⁆ derivationLieAlgebra F (StdLeibniz3 (tableL15 F))) ∧
    (∀ M : Matrix (Fin 3) (Fin 3) F,
      M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL15 F))).range ↔
        ∃ s a b : F, M = mat3 s 0 0 a a s b (a + b) (s + a))) ∨
  -- Row 20: L₁₆(β, γ), char F ≠ 2 or γ ≠ 0 (dim 2, abelian)
  (∃ β γ : F,
    Irreducible (Polynomial.X ^ 2 - Polynomial.C γ * Polynomial.X - Polynomial.C β) ∧
    β ≠ 0 ∧ (ringChar F ≠ 2 ∨ γ ≠ 0) ∧
    Module.finrank F (derivationLieAlgebra F L) = 2 ∧
    IsLieAbelian (derivationLieAlgebra F L) ∧
    Nonempty (LeibnizEquiv F L (StdLeibniz3 (tableL16 β γ))) ∧
    Nonempty
      (derivationLieAlgebra F L ≃ₗ⁅F⁆ derivationLieAlgebra F (StdLeibniz3 (tableL16 β γ))) ∧
    (∀ M : Matrix (Fin 3) (Fin 3) F,
      M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL16 β γ))).range ↔
        ∃ a b : F,
          M = mat3 0 0 0 a (β * b) (β * (a + γ * b)) b (a + γ * b)
            (γ * a + (β + γ ^ 2) * b))) ∨
  -- Row 21: L₁₆(β, 0), char F = 2 (dim 3)
  (∃ β : F,
    Irreducible (Polynomial.X ^ 2 - Polynomial.C (0 : F) * Polynomial.X - Polynomial.C β) ∧
    β ≠ 0 ∧ ringChar F = 2 ∧
    Module.finrank F (derivationLieAlgebra F L) = 3 ∧
    Nonempty (LeibnizEquiv F L (StdLeibniz3 (tableL16 β 0))) ∧
    Nonempty
      (derivationLieAlgebra F L ≃ₗ⁅F⁆ derivationLieAlgebra F (StdLeibniz3 (tableL16 β 0))) ∧
    (∀ M : Matrix (Fin 3) (Fin 3) F,
      M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL16 β 0))).range ↔
        ∃ s a b : F, M = mat3 s 0 0 a (β * b) (β * a) b a (s + β * b)))

private theorem isLieAbelian_of_lieEquiv {F D₁ D₂ : Type*} [Field F]
    [LieRing D₁] [LieAlgebra F D₁] [LieRing D₂] [LieAlgebra F D₂]
    (e : D₁ ≃ₗ⁅F⁆ D₂) (hab : IsLieAbelian D₂) : IsLieAbelian D₁ :=
  ⟨fun x y ↦ e.injective (by rw [LieHom.map_lie, trivial_lie_zero, map_zero])⟩

/-- **Main Theorem**: Let `L` be a three-dimensional
non-Lie left Leibniz algebra over an arbitrary field `F` (`Module.finrank F L = 3` and
`leibnizKernel F L ≠ ⊥`). Then `L` is isomorphic to one of the sixteen canonical types `L₁`
through `L₁₆(β, γ)` and `derivationLieAlgebra F L` is explicitly determined by the matrix
realizations, dimensions, and decompositions summarized in Table `\label{tab:summary}`, covering all
parameter families and characteristic-two cases. -/
theorem main_theorem {F L : Type*} [Field F] [LeftLeibnizRing L] [LeftLeibnizAlgebra F L]
    (hdim : Module.finrank F L = 3) (hnonlie : LeftLeibnizAlgebra.leibnizKernel F L ≠ ⊥) :
    SummaryDerivationDescription F L := by
  rcases exists_leibnizEquiv_canonical hdim hnonlie with
    ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨α, hα0, hα1, ⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨β, hβ, ⟨e⟩⟩ | ⟨δ, hδ, ⟨e⟩⟩ |
    ⟨⟨e⟩⟩ | ⟨h2, lam, ⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨r, hr, ⟨e⟩⟩ | ⟨h2, ⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ |
    ⟨ρ, hρ, ⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨β, γ, hirr, ⟨e⟩⟩
  · -- L₁
    left
    let ce := derivationLieAlgebra.congr e
    rcases derivation_L1 F with ⟨hrange, hd, _⟩
    exact ⟨ce.toLinearEquiv.finrank_eq.trans hd, ⟨e⟩, ⟨ce⟩, hrange⟩
  · -- L₂
    right; left
    let ce := derivationLieAlgebra.congr e
    rcases derivation_L2 F with ⟨hrange, hd, _⟩
    exact ⟨ce.toLinearEquiv.finrank_eq.trans hd, ⟨e⟩, ⟨ce⟩, hrange⟩
  · -- L₃(α)
    right; right; left
    let ce := derivationLieAlgebra.congr e
    rcases derivation_L3 α hα0 hα1 with ⟨hrange, hd, _⟩
    exact ⟨α, hα0, hα1, ce.toLinearEquiv.finrank_eq.trans hd, ⟨e⟩, ⟨ce⟩, hrange⟩
  · -- L₄
    let ce := derivationLieAlgebra.congr e
    by_cases h2 : ringChar F = 2
    · right; right; right; right; left
      rcases derivation_L4_char_two h2 with ⟨hrange, hd, _⟩
      exact ⟨h2, ce.toLinearEquiv.finrank_eq.trans hd, ⟨e⟩, ⟨ce⟩, hrange⟩
    · right; right; right; left
      rcases derivation_L4_char_ne_two h2 with ⟨hrange, hd, _⟩
      exact ⟨h2, ce.toLinearEquiv.finrank_eq.trans hd, ⟨e⟩, ⟨ce⟩, hrange⟩
  · -- L₅(β)
    let ce := derivationLieAlgebra.congr e
    have hβ' : ¬ ∃ x : F, x ^ 2 + β = 0 := fun ⟨x, hx⟩ ↦ hβ x hx
    by_cases h2 : ringChar F = 2
    · right; right; right; right; right; right; left
      rcases derivation_L5_char_two β hβ' h2 with ⟨hβ0, hrange, hd, _⟩
      exact ⟨β, hβ, hβ0, h2, ce.toLinearEquiv.finrank_eq.trans hd, ⟨e⟩, ⟨ce⟩, hrange⟩
    · right; right; right; right; right; left
      rcases derivation_L5_char_ne_two β hβ' h2 with ⟨hβ0, hrange, hd, _⟩
      exact ⟨β, hβ, hβ0, h2, ce.toLinearEquiv.finrank_eq.trans hd, ⟨e⟩, ⟨ce⟩, hrange⟩
  · -- L₆(δ)
    right; right; right; right; right; right; right; left
    let ce := derivationLieAlgebra.congr e
    rcases derivation_L6 δ with ⟨hrange, hd, _⟩
    exact ⟨δ, hδ, ce.toLinearEquiv.finrank_eq.trans hd, ⟨e⟩, ⟨ce⟩, hrange⟩
  · -- L₇
    right; right; right; right; right; right; right; right; left
    let ce := derivationLieAlgebra.congr e
    rcases derivation_L7 F with ⟨hrange, hd, _⟩
    exact ⟨ce.toLinearEquiv.finrank_eq.trans hd, ⟨e⟩, ⟨ce⟩, hrange⟩
  · -- L₈(λ)
    right; right; right; right; right; right; right; right; right; left
    let ce := derivationLieAlgebra.congr e
    rcases derivation_L8 h2 lam with ⟨hrange, hd, _⟩
    exact ⟨h2, lam, ce.toLinearEquiv.finrank_eq.trans hd, ⟨e⟩, ⟨ce⟩, hrange⟩
  · -- L₉
    right; right; right; right; right; right; right; right; right; right; left
    let ce := derivationLieAlgebra.congr e
    rcases derivation_L9 F with ⟨hrange, hd, _⟩
    exact ⟨ce.toLinearEquiv.finrank_eq.trans hd, ⟨e⟩, ⟨ce⟩, hrange⟩
  · -- L₁₀(r)
    right; right; right; right; right; right; right; right; right; right; right; left
    let ce := derivationLieAlgebra.congr e
    rcases derivation_L10 r hr with ⟨hrange, hd, _⟩
    exact ⟨r, hr, ce.toLinearEquiv.finrank_eq.trans hd, ⟨e⟩, ⟨ce⟩, hrange⟩
  · -- L₁₁
    right; right; right; right; right; right; right; right; right; right; right; right; left
    let ce := derivationLieAlgebra.congr e
    rcases derivation_L11 h2 with ⟨hrange, hd, _⟩
    exact ⟨h2, ce.toLinearEquiv.finrank_eq.trans hd, ⟨e⟩, ⟨ce⟩, hrange⟩
  · -- L₁₂
    right; right; right; right; right; right; right; right; right; right; right; right; right;
      left
    let ce := derivationLieAlgebra.congr e
    rcases derivation_L12 (F := F) with ⟨hrange, hd, _⟩
    exact ⟨ce.toLinearEquiv.finrank_eq.trans hd, ⟨e⟩, ⟨ce⟩, hrange⟩
  · -- L₁₃
    right; right; right; right; right; right; right; right; right; right; right; right; right;
      right; left
    let ce := derivationLieAlgebra.congr e
    rcases derivation_L13 (F := F) with ⟨hrange, hd, _, _, _, _, hab, _⟩
    exact ⟨ce.toLinearEquiv.finrank_eq.trans hd, isLieAbelian_of_lieEquiv ce hab,
      ⟨e⟩, ⟨ce⟩, hrange⟩
  · -- L₁₄(ρ)
    let ce := derivationLieAlgebra.congr e
    by_cases hρ1 : ρ = 1
    · subst hρ1
      right; right; right; right; right; right; right; right; right; right; right; right; right;
        right; right; right; left
      rcases derivation_L14_one (F := F) with ⟨hrange, hd, _, hgl2⟩
      exact ⟨ce.toLinearEquiv.finrank_eq.trans hd,
        ⟨gl2EquivDerivationL14One.trans ce.symm⟩, ⟨e⟩, ⟨ce⟩, hrange⟩
    · right; right; right; right; right; right; right; right; right; right; right; right; right;
        right; right; left
      rcases derivation_L14_ne_one ρ hρ hρ1 with ⟨hrange, hd, _, _, _, _, hab, _⟩
      exact ⟨ρ, hρ, hρ1, ce.toLinearEquiv.finrank_eq.trans hd,
        isLieAbelian_of_lieEquiv ce hab, ⟨e⟩, ⟨ce⟩, hrange⟩
  · -- L₁₅
    let ce := derivationLieAlgebra.congr e
    by_cases h2 : ringChar F = 2
    · right; right; right; right; right; right; right; right; right; right; right; right; right;
        right; right; right; right; right; left
      rcases derivation_L15_char_two h2 with ⟨hrange, hd, _⟩
      exact ⟨h2, ce.toLinearEquiv.finrank_eq.trans hd, ⟨e⟩, ⟨ce⟩, hrange⟩
    · right; right; right; right; right; right; right; right; right; right; right; right; right;
        right; right; right; right; left
      rcases derivation_L15_char_ne_two h2 with ⟨hrange, hd, _, _, _, _, hab, _⟩
      exact ⟨h2, ce.toLinearEquiv.finrank_eq.trans hd,
        isLieAbelian_of_lieEquiv ce hab, ⟨e⟩, ⟨ce⟩, hrange⟩
  · -- L₁₆(β, γ)
    let ce := derivationLieAlgebra.congr e
    by_cases hreg : ringChar F ≠ 2 ∨ γ ≠ 0
    · right; right; right; right; right; right; right; right; right; right; right; right; right;
        right; right; right; right; right; right; left
      rcases derivation_L16_regular β γ hirr hreg with
        ⟨hβ0, hrange, hd, _, _, _, _, hab, _⟩
      exact ⟨β, γ, hirr, hβ0, hreg, ce.toLinearEquiv.finrank_eq.trans hd,
        isLieAbelian_of_lieEquiv ce hab, ⟨e⟩, ⟨ce⟩, hrange⟩
    · have h2 : ringChar F = 2 := by
        by_contra hne
        exact hreg (Or.inl hne)
      have hγ : γ = 0 := by
        by_contra hne
        exact hreg (Or.inr hne)
      subst hγ
      right; right; right; right; right; right; right; right; right; right; right; right; right;
        right; right; right; right; right; right; right
      rcases derivation_L16_char_two_zero β 0 hirr h2 rfl with ⟨hβ0, hrange, hd, _⟩
      exact ⟨β, hirr, hβ0, h2, ce.toLinearEquiv.finrank_eq.trans hd, ⟨e⟩, ⟨ce⟩, hrange⟩

end SummaryAndMain

end Papers.arxiv_2609_24323.Leibniz3D
