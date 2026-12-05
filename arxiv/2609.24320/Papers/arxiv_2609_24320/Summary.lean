module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonid A. Kurdachenko, Oleksandr O. Pypka,
   Mykola M. Semko, "Automorphism Groups of Three-Dimensional Leibniz Algebras: A Complete
   Description", arXiv:2609.24320, https://arxiv.org/abs/2609.24320. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_24320.Classification
public import Papers.arxiv_2609_24320.NilpotentDimOneAnisotropic
public import Papers.arxiv_2609_24320.NonNilpotentDimOne
public import Papers.arxiv_2609_24320.DimTwo

/-!
# Complete Description of Automorphism Groups of 3D Non-Lie Left Leibniz Algebras

This module synthesizes the sixteen-type classification (`Classification.lean`) with the explicit
matrix characterizations `Ξ(Aut(M)) ≤ GL 3 F` and abstract group decompositions established across
Sections 3–5 (`NilpotentDimOne.lean`, `NilpotentDimOneAnisotropic.lean`, `NonNilpotentDimOne.lean`,
and `DimTwo.lean`), proving Theorem 1.1, Table 2, and
the final non-determination remark of `arXiv:2609.24320` under standard Lean axioms.

## Main declarations

- `MainAutomorphismSummary`: complete disjunction matching every row and characteristic/parameter
  branch of Table 2, pairing an explicit left Leibniz algebra isomorphism
  `L ≃ M` to a canonical model `M` with both the exact `3 × 3` matrix subgroup `Ξ(Aut(M))` and the
  abstract group structure of `Aut(L)`.
- `automorphism_group_three_dim_nonLie`: Theorem 1.1, proving that every
  three-dimensional non-Lie left Leibniz algebra `L` over an arbitrary field `F` satisfies
  `MainAutomorphismSummary F L`.
- `aut_does_not_determine_isomorphism_type`: formalization of the concluding remark that distinct
  nonzero parameters `r₁ ≠ r₂` in `Fˣ` yield non-isomorphic three-dimensional non-Lie left Leibniz
  algebras `L₁₀(r₁)` and `L₁₀(r₂)` with isomorphic automorphism groups.

## Source correspondence

- `automorphism_groups_3d_leibniz.tex`,  and
  : `MainAutomorphismSummary`, `automorphism_group_three_dim_nonLie`.
- `automorphism_groups_3d_leibniz.tex`, Section 6 concluding remark:
  `aut_does_not_determine_isomorphism_type`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_24320

universe u v

/-- Complete summary predicate for Theorem 1.1 and Table 2: a left Leibniz `F`-algebra `L` is
isomorphic to one of the canonical
three-dimensional non-Lie models `L₁`–`L₁₆(β, γ)` with both the exact matrix characterization of
`Ξ(Aut(M))` in the canonical basis and the abstract group decomposition of `Aut(L)`. -/
@[expose] def MainAutomorphismSummary (F : Type u) [Field F] (L : Type v)
    [LeftLeibnizRing L] [LeftLeibnizAlgebra F L] : Prop :=
  -- L₁
  (∃ _ : LeibnizEquiv F L (L1 F),
    (∀ M : Matrix (Fin 3) (Fin 3) F,
      (∃ f : LeibnizEquiv F (L1 F) (L1 F),
        (Leibniz3.xi (cL1 F) (hjacL1 F) f : Matrix (Fin 3) (Fin 3) F) = M) ↔
        ∃ a d b c e' : F, a ≠ 0 ∧ d ≠ 0 ∧ M = matL1 a d b c e') ∧
    Nonempty (((Multiplicative F × Multiplicative F) ⋊[autL1Act]
      (Multiplicative F ⋊[autL1SubAct] (Fˣ × Fˣ))) ≃* LeibnizEquiv F L L)) ∨
  -- L₂
  (∃ _ : LeibnizEquiv F L (L2 F),
    (∀ M : Matrix (Fin 3) (Fin 3) F,
      (∃ f : LeibnizEquiv F (L2 F) (L2 F),
        (Leibniz3.xi (cL2 F) (hjacL2 F) f : Matrix (Fin 3) (Fin 3) F) = M) ↔
        ∃ a b c d : F, a * (a + b) ≠ 0 ∧ M = matL2 a b c d) ∧
    Nonempty (((Multiplicative F × Multiplicative F) ⋊[autL2Act] (Fˣ × Fˣ)) ≃*
      LeibnizEquiv F L L)) ∨
  -- L₃(α), α ≠ 0, -1, 1
  (∃ (α : F) (_ : α ≠ 0) (hα1 : α ≠ -1) (_ : α ≠ 1) (_ : LeibnizEquiv F L (L3 F α)),
    (∀ M : Matrix (Fin 3) (Fin 3) F,
      (∃ f : LeibnizEquiv F (L3 F α) (L3 F α),
        (Leibniz3.xi (cL3 α) (hjacL3 α) f : Matrix (Fin 3) (Fin 3) F) = M) ↔
        ∃ α₁ β₂ α₃ β₃ : F, α₁ ≠ 0 ∧ β₂ ≠ 0 ∧ M = matL3Generic α α₁ β₂ α₃ β₃) ∧
    Nonempty (((Multiplicative F × Multiplicative F) ⋊[autL3GenericAct hα1] (Fˣ × Fˣ)) ≃*
      LeibnizEquiv F L L)) ∨
  -- L₃(1), char F ≠ 2
  (∃ (h2 : (2 : F) ≠ 0) (_ : LeibnizEquiv F L (L3 F 1)),
    (∀ M : Matrix (Fin 3) (Fin 3) F,
      (∃ f : LeibnizEquiv F (L3 F 1) (L3 F 1),
        (Leibniz3.xi (cL3 (1 : F)) (hjacL3 (1 : F)) f : Matrix (Fin 3) (Fin 3) F) = M) ↔
        (∃ α₁ β₂ α₃ β₃ : F, α₁ ≠ 0 ∧ β₂ ≠ 0 ∧ M = matL3Generic 1 α₁ β₂ α₃ β₃) ∨
          (∃ α₁ α₂ α₃ β₃ : F, α₁ * (α₁ + 2 * α₂) ≠ 0 ∧ M = matL3Exceptional α₁ α₂ α₃ β₃)) ∧
    Nonempty (((Multiplicative F × Multiplicative F) ⋊[autL3OneAct h2]
      ((Fˣ × Fˣ) ⋊[autL3SwapAct] ℤˣ)) ≃* LeibnizEquiv F L L)) ∨
  -- L₄
  (∃ _ : LeibnizEquiv F L (L4 F),
    (∀ M : Matrix (Fin 3) (Fin 3) F,
      (∃ f : LeibnizEquiv F (L4 F) (L4 F),
        (Leibniz3.xi (cL4 F) (hjacL4 F) f : Matrix (Fin 3) (Fin 3) F) = M) ↔
        ∃ α₁ α₂ α₃ β₃ : F, α₁ ≠ 0 ∧ M = matL4 α₁ α₂ α₃ β₃) ∧
    Nonempty (((Multiplicative F × Multiplicative F) ⋊[autL4Act] (Multiplicative F × Fˣ)) ≃*
      LeibnizEquiv F L L)) ∨
  -- L₅(β), X² + β irreducible over F
  (∃ (β : F) (_ : Irreducible (Polynomial.X ^ 2 + Polynomial.C β))
      (_ : LeibnizEquiv F L (L5 F β)),
    (∀ M : Matrix (Fin 3) (Fin 3) F,
      (∃ f : LeibnizEquiv F (L5 F β) (L5 F β),
        (Leibniz3.xi (cL5 β) (hjacL5 β) f : Matrix (Fin 3) (Fin 3) F) = M) ↔
        ∃ a b ε c d : F, (a ≠ 0 ∨ b ≠ 0) ∧ ε ^ 2 = 1 ∧ M = matL5 β a b ε c d) ∧
    Nonempty (((Multiplicative F × Multiplicative F) ⋊[autL5Act β]
      ((AdjoinRoot (Polynomial.X ^ 2 + Polynomial.C β))ˣ ⋊[autL5GalAct β] SignRoot F)) ≃*
      LeibnizEquiv F L L)) ∨
  -- L₆(δ), X² + X + δ irreducible over F
  (∃ (δ : F) (_ : Irreducible (Polynomial.X ^ 2 + Polynomial.X + Polynomial.C δ))
      (_ : LeibnizEquiv F L (L6 F δ)),
    (∀ M : Matrix (Fin 3) (Fin 3) F,
      (∃ f : LeibnizEquiv F (L6 F δ) (L6 F δ),
        (Leibniz3.xi (cL6 δ) (hjacL6 δ) f : Matrix (Fin 3) (Fin 3) F) = M) ↔
        ∃ α₁ α₂ α₃ β₃ : F, (α₁ ≠ 0 ∨ α₂ ≠ 0) ∧ M = matL6 δ α₁ α₂ α₃ β₃) ∧
    Nonempty (((Multiplicative F × Multiplicative F) ⋊[autL6Act δ]
      (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.X + Polynomial.C δ))ˣ) ≃*
      LeibnizEquiv F L L)) ∨
  -- L₇
  (∃ _ : LeibnizEquiv F L (L7 F),
    (∀ M : Matrix (Fin 3) (Fin 3) F,
      (∃ f : LeibnizEquiv F (L7 F) (L7 F),
        (Leibniz3.xi (cL7 F) (hjacL7 F) f : Matrix.GeneralLinearGroup (Fin 3) F).val = M) ↔
        ∃ α₂ β₂ α₃ : F, β₂ ≠ 0 ∧ M = matL7 α₂ β₂ α₃) ∧
    Nonempty ((Multiplicative F × (Multiplicative F ⋊[unitScalarMulAct F] Fˣ)) ≃*
      LeibnizEquiv F L L)) ∨
  -- L₈(0), char F = 2
  (∃ (hchar2 : CharP F 2) (_ : @LeibnizEquiv F L (L8 F 0) _ _ _
      (@instRingL8 F _ hchar2 0) (@instAlgL8 F _ hchar2 0)),
    (∀ M : Matrix (Fin 3) (Fin 3) F,
      (∃ f : @LeibnizEquiv F (L8 F 0) (L8 F 0) _
          (@instRingL8 F _ hchar2 0) (@instAlgL8 F _ hchar2 0)
          (@instRingL8 F _ hchar2 0) (@instAlgL8 F _ hchar2 0),
        (Leibniz3.xi (cL8 (0 : F)) (@hjacL8 F _ hchar2 0) f :
          Matrix.GeneralLinearGroup (Fin 3) F).val = M) ↔
        ∃ α₂ β₂ α₃ : F, β₂ ≠ 0 ∧ α₂ ^ 2 = 0 * (β₂ ^ 2 - 1) ∧ M = matL8 α₂ β₂ α₃) ∧
    Nonempty ((Multiplicative F ⋊[unitSqMulAct F] Fˣ) ≃* LeibnizEquiv F L L)) ∨
  -- L₈(λ), char F = 2, λ ∉ F²
  (∃ (hchar2 : CharP F 2) (lam : F) (_ : ¬ IsSquare lam)
      (_ : @LeibnizEquiv F L (L8 F lam) _ _ _
        (@instRingL8 F _ hchar2 lam) (@instAlgL8 F _ hchar2 lam)),
    (∀ M : Matrix (Fin 3) (Fin 3) F,
      (∃ f : @LeibnizEquiv F (L8 F lam) (L8 F lam) _
          (@instRingL8 F _ hchar2 lam) (@instAlgL8 F _ hchar2 lam)
          (@instRingL8 F _ hchar2 lam) (@instAlgL8 F _ hchar2 lam),
        (Leibniz3.xi (cL8 lam) (@hjacL8 F _ hchar2 lam) f :
          Matrix.GeneralLinearGroup (Fin 3) F).val = M) ↔
        ∃ α₂ β₂ α₃ : F, β₂ ≠ 0 ∧ α₂ ^ 2 = lam * (β₂ ^ 2 - 1) ∧ M = matL8 α₂ β₂ α₃) ∧
    Nonempty (Multiplicative F ≃* LeibnizEquiv F L L)) ∨
  -- L₉
  (∃ _ : LeibnizEquiv F L (L9 F),
    (∀ M : Matrix (Fin 3) (Fin 3) F,
      (∃ f : LeibnizEquiv F (L9 F) (L9 F),
        (Leibniz3.xi (cL9 F) (hjacL9 F) f : Matrix.GeneralLinearGroup (Fin 3) F).val = M) ↔
        ∃ α₂ β₂ γ₃ : F, β₂ ≠ 0 ∧ γ₃ ≠ 0 ∧ M = matL9 α₂ β₂ γ₃) ∧
    Nonempty (((Multiplicative F ⋊[unitScalarMulAct F] Fˣ) × Fˣ) ≃* LeibnizEquiv F L L)) ∨
  -- L₁₀(r), r ∈ Fˣ
  (∃ (r : F) (_ : r ≠ 0) (_ : LeibnizEquiv F L (L10 F r)),
    (∀ M : Matrix (Fin 3) (Fin 3) F,
      (∃ f : LeibnizEquiv F (L10 F r) (L10 F r),
        (Leibniz3.xi (cL10 r) (hjacL10 r) f : Matrix.GeneralLinearGroup (Fin 3) F).val = M) ↔
        ∃ α₂ β₂ γ₃ : F, β₂ ≠ 0 ∧ γ₃ ≠ 0 ∧ M = matL10 r α₂ β₂ γ₃) ∧
    Nonempty (((Multiplicative F ⋊[unitScalarMulAct F] Fˣ) × Fˣ) ≃* LeibnizEquiv F L L)) ∨
  -- L₁₁, char F ≠ 2
  (∃ (_ : (2 : F) ≠ 0) (_ : LeibnizEquiv F L (L11 F)),
    (∀ M : Matrix (Fin 3) (Fin 3) F,
      (∃ f : LeibnizEquiv F (L11 F) (L11 F),
        (Leibniz3.xi (cL11 F) (hjacL11 F) f : Matrix.GeneralLinearGroup (Fin 3) F).val = M) ↔
        ∃ α₂ β₂ : F, β₂ ≠ 0 ∧ M = matL11 α₂ β₂) ∧
    Nonempty ((Multiplicative F ⋊[unitScalarMulAct F] Fˣ) ≃* LeibnizEquiv F L L)) ∨
  -- L₁₂
  (∃ _ : LeibnizEquiv F L (L12 F),
    (∀ M : Matrix (Fin 3) (Fin 3) F,
      (∃ f : LeibnizEquiv F (L12 F) (L12 F),
        (Leibniz3.xi (cL12 F) (hjacL12 F) f : Matrix.GeneralLinearGroup (Fin 3) F).val = M) ↔
        ∃ a b c : F, a ≠ 0 ∧ M = matL12 a b c) ∧
    Nonempty (((autL12NormalSubgroup F) ⋊[transportedConjAct autL12NormalSubgroup_normal
      (MulEquiv.refl _) autL12DiagMulEquiv] Fˣ) ≃* LeibnizEquiv F L L)) ∨
  -- L₁₃
  (∃ _ : LeibnizEquiv F L (L13 F),
    (∀ M : Matrix (Fin 3) (Fin 3) F,
      (∃ f : LeibnizEquiv F (L13 F) (L13 F),
        (Leibniz3.xi (cL13 F) (hjacL13 F) f : Matrix.GeneralLinearGroup (Fin 3) F).val = M) ↔
        ∃ b c : F, 1 + b ≠ 0 ∧ M = matL13 b c) ∧
    Nonempty ((Multiplicative F × Fˣ) ≃* LeibnizEquiv F L L)) ∨
  -- L₁₄(1)
  (∃ _ : LeibnizEquiv F L (L14 F 1),
    (∀ M : Matrix (Fin 3) (Fin 3) F,
      (∃ f : LeibnizEquiv F (L14 F 1) (L14 F 1),
        (Leibniz3.xi (cL14 (1 : F)) (hjacL14 1) f : Matrix.GeneralLinearGroup (Fin 3) F).val = M) ↔
        ∃ u s v t : F, u * t - v * s ≠ 0 ∧ M = matL14One u s v t) ∧
    Nonempty (Matrix.GeneralLinearGroup (Fin 2) F ≃* LeibnizEquiv F L L)) ∨
  -- L₁₄(ρ), ρ ≠ 0, 1 and (char F = 2 ∨ ρ ≠ -1)
  (∃ (ρ : F) (_ : ρ ≠ 0) (_ : ρ ≠ 1) (_ : (2 : F) = 0 ∨ ρ ≠ -1)
      (_ : LeibnizEquiv F L (L14 F ρ)),
    (∀ M : Matrix (Fin 3) (Fin 3) F,
      (∃ f : LeibnizEquiv F (L14 F ρ) (L14 F ρ),
        (Leibniz3.xi (cL14 ρ) (hjacL14 ρ) f : Matrix.GeneralLinearGroup (Fin 3) F).val = M) ↔
        ∃ u t : F, u ≠ 0 ∧ t ≠ 0 ∧ M = matL14Generic u t) ∧
    Nonempty ((Fˣ × Fˣ) ≃* LeibnizEquiv F L L)) ∨
  -- L₁₄(-1), char F ≠ 2
  (∃ (_ : (2 : F) ≠ 0) (_ : LeibnizEquiv F L (L14 F (-1))),
    (∀ M : Matrix (Fin 3) (Fin 3) F,
      (∃ f : LeibnizEquiv F (L14 F (-1)) (L14 F (-1)),
        (Leibniz3.xi (cL14 (-1 : F)) (hjacL14 (-1)) f :
          Matrix.GeneralLinearGroup (Fin 3) F).val = M) ↔
        (∃ u t : F, u ≠ 0 ∧ t ≠ 0 ∧ M = matL14Generic u t) ∨
          (∃ s y : F, s ≠ 0 ∧ y ≠ 0 ∧ M = matL14Minus s y)) ∧
    Nonempty (((Fˣ × Fˣ) ⋊[swapUnitsAct F] ℤˣ) ≃* LeibnizEquiv F L L)) ∨
  -- L₁₅
  (∃ _ : LeibnizEquiv F L (L15 F),
    (∀ M : Matrix (Fin 3) (Fin 3) F,
      (∃ f : LeibnizEquiv F (L15 F) (L15 F),
        (Leibniz3.xi (cL15 F) (hjacL15 F) f : Matrix.GeneralLinearGroup (Fin 3) F).val = M) ↔
        ∃ a b : F, a ≠ 0 ∧ M = matL15 a b) ∧
    Nonempty ((Multiplicative F × Fˣ) ≃* LeibnizEquiv F L L)) ∨
  -- L₁₆(β, γ), γ ≠ 0 ∨ char F = 2
  (∃ (β γ : F) (_ : Irreducible (polyL16 β γ)) (_ : γ ≠ 0 ∨ (2 : F) = 0)
      (_ : LeibnizEquiv F L (L16 F β γ)),
    (∀ M : Matrix (Fin 3) (Fin 3) F,
      (∃ f : LeibnizEquiv F (L16 F β γ) (L16 F β γ),
        (Leibniz3.xi (cL16 β γ) (hjacL16 β γ) f : Matrix.GeneralLinearGroup (Fin 3) F).val = M) ↔
        ∃ a b : F, (a ≠ 0 ∨ b ≠ 0) ∧ M = matL16Plus β γ a b) ∧
    Nonempty ((AdjoinRoot (polyL16 β γ))ˣ ≃* LeibnizEquiv F L L)) ∨
  -- L₁₆(β, 0), char F ≠ 2
  (∃ (β : F) (_ : Irreducible (polyL16 β 0)) (_ : (2 : F) ≠ 0)
      (_ : LeibnizEquiv F L (L16 F β 0)),
    (∀ M : Matrix (Fin 3) (Fin 3) F,
      (∃ f : LeibnizEquiv F (L16 F β 0) (L16 F β 0),
        (Leibniz3.xi (cL16 β 0) (hjacL16 β 0) f : Matrix.GeneralLinearGroup (Fin 3) F).val = M) ↔
        (∃ a b : F, (a ≠ 0 ∨ b ≠ 0) ∧ M = matL16Plus β 0 a b) ∨
          (∃ a b : F, (a ≠ 0 ∨ b ≠ 0) ∧ M = matL16Minus β a b)) ∧
    Nonempty (((AdjoinRoot (polyL16 β 0))ˣ ⋊[conjRootUnitsActL16 β] ℤˣ) ≃*
      LeibnizEquiv F L L))

/-- **Theorem 1.1**: every three-dimensional non-Lie
left Leibniz algebra `L` over an arbitrary field `F` is isomorphic to one of the sixteen canonical
models `L₁`–`L₁₆(β, γ)` and its automorphism group `Aut(L)` admits the exact matrix description and
group-theoretic decomposition listed in Table 2. -/
theorem automorphism_group_three_dim_nonLie {F : Type u} [Field F] {L : Type v}
    [LeftLeibnizRing L] [LeftLeibnizAlgebra F L]
    (hdim : Module.finrank F L = 3) (hnonLie : ∃ x : L, ⁅x, x⁆ ≠ 0) :
    MainAutomorphismSummary F L := by
  rcases exists_leibnizEquiv_sixteenTypes hdim hnonLie with
    he | he | ⟨α, hα0, hα1, ⟨e⟩⟩ | he | ⟨β, hβ, ⟨e⟩⟩ | ⟨δ, hδ, ⟨e⟩⟩ | he |
    ⟨hchar2, lam, ⟨e⟩⟩ | he | ⟨r, hr, ⟨e⟩⟩ | ⟨h2, ⟨e⟩⟩ | he | he | ⟨ρ, hρ0, ⟨e⟩⟩ | he |
    ⟨β, γ, hirr, ⟨e⟩⟩
  · rcases he with ⟨e⟩
    exact Or.inl ⟨e, xi_L1_mem_iff, ⟨autL1_mulEquiv.trans (autCongr e).symm⟩⟩
  · rcases he with ⟨e⟩
    exact Or.inr <| Or.inl ⟨e, xi_L2_mem_iff, ⟨autL2_mulEquiv.trans (autCongr e).symm⟩⟩
  · by_cases hα : α = 1
    · subst hα
      have h2 : (2 : F) ≠ 0 := two_ne_zero_of_one_ne_neg_one hα1
      exact Or.inr <| Or.inr <| Or.inr <| Or.inl
        ⟨h2, e, xi_L3_one_mem_iff h2, ⟨(autL3_one_mulEquiv h2).trans (autCongr e).symm⟩⟩
    · exact Or.inr <| Or.inr <| Or.inl
        ⟨α, hα0, hα1, hα, e, xi_L3_mem_iff_of_ne_one hα0 hα1 hα,
          ⟨(autL3_mulEquiv_of_ne_one hα0 hα1 hα).trans (autCongr e).symm⟩⟩
  · rcases he with ⟨e⟩
    exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨e, xi_L4_mem_iff, ⟨autL4_mulEquiv.trans (autCongr e).symm⟩⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨β, hβ, e, xi_L5_mem_iff hβ, ⟨(autL5_mulEquiv hβ).trans (autCongr e).symm⟩⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨δ, hδ, e, xi_L6_mem_iff hδ, ⟨(autL6_mulEquiv hδ).trans (autCongr e).symm⟩⟩
  · rcases he with ⟨e⟩
    exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨e, xi_L7_mem_iff, ⟨(autL7MulEquiv F).trans (autCongr e).symm⟩⟩
  · by_cases hsq : IsSquare lam
    · let e₀ := e.trans (@equivL8ZeroOfIsSquare F _ hchar2 lam hsq)
      exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
        ⟨hchar2, e₀, @xi_L8_mem_iff F _ hchar2 0,
          ⟨(@autL8ZeroMulEquiv F _ hchar2).trans (autCongr e₀).symm⟩⟩
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inl
        ⟨hchar2, lam, hsq, e, @xi_L8_mem_iff F _ hchar2 lam,
          ⟨(@autL8MulEquivOfNotIsSquare F _ hchar2 lam hsq).trans (autCongr e).symm⟩⟩
  · rcases he with ⟨e⟩
    exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr <| Or.inl
      ⟨e, xi_L9_mem_iff, ⟨(autL9MulEquiv F).trans (autCongr e).symm⟩⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨r, hr, e, xi_L10_mem_iff hr, ⟨(autL10MulEquiv hr).trans (autCongr e).symm⟩⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨h2, e, xi_L11_mem_iff h2, ⟨(autL11MulEquiv h2).trans (autCongr e).symm⟩⟩
  · rcases he with ⟨e⟩
    exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨e, xi_L12_mem_iff, ⟨autL12SemidirectMulEquiv.trans (autCongr e).symm⟩⟩
  · rcases he with ⟨e⟩
    exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨e, xi_L13_mem_iff, ⟨autL13MulEquiv.trans (autCongr e).symm⟩⟩
  · by_cases hρ1 : ρ = 1
    · subst hρ1
      exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
        ⟨e, xi_L14_one_mem_iff, ⟨autL14OneMulEquiv.trans (autCongr e).symm⟩⟩
    · by_cases hchar : (2 : F) = 0 ∨ ρ ≠ -1
      · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
          Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
          ⟨ρ, hρ0, hρ1, hchar, e, xi_L14_generic_mem_iff hρ0 hρ1 hchar,
            ⟨(autL14GenericMulEquiv hρ0 hρ1 hchar).trans (autCongr e).symm⟩⟩
      · push Not at hchar
        rcases hchar with ⟨h2, rfl⟩
        exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
          Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
          Or.inr <| Or.inl
          ⟨h2, e, xi_L14_minus_mem_iff h2, ⟨(autL14MinusMulEquiv h2).trans (autCongr e).symm⟩⟩
  · rcases he with ⟨e⟩
    exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inl
      ⟨e, xi_L15_mem_iff, ⟨autL15MulEquiv.trans (autCongr e).symm⟩⟩
  · have hirr' : Irreducible (polyL16 β γ) := hirr
    by_cases hcase : γ ≠ 0 ∨ (2 : F) = 0
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inr <| Or.inl
        ⟨β, γ, hirr', hcase, e, xi_L16_generic_mem_iff hirr' hcase,
          ⟨(autL16GenericMulEquiv hirr' hcase).trans (autCongr e).symm⟩⟩
    · push Not at hcase
      rcases hcase with ⟨rfl, h2⟩
      exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inr <| Or.inr
        ⟨β, hirr', h2, e, xi_L16_zero_mem_iff hirr',
          ⟨(autL16ZeroMulEquiv hirr' h2).trans (autCongr e).symm⟩⟩

/-- Concluding remark of `arXiv:2609.24320` (Section 6): over any field `F` with two distinct
nonzero elements `r₁ ≠ r₂`, the three-dimensional non-Lie left Leibniz algebras `L₁₀(r₁)` and
`L₁₀(r₂)` are non-isomorphic (`IsEmpty (LeibnizEquiv F (L10 F r₁) (L10 F r₂))`), yet their
automorphism groups are isomorphic (`Aut(L₁₀(r₁)) ≃* Aut(L₁₀(r₂))`). -/
theorem aut_does_not_determine_isomorphism_type {F : Type u} [Field F] {r₁ r₂ : F}
    (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) (hne : r₁ ≠ r₂) :
    Module.finrank F (L10 F r₁) = 3 ∧ (∃ x : L10 F r₁, ⁅x, x⁆ ≠ 0) ∧
    Module.finrank F (L10 F r₂) = 3 ∧ (∃ x : L10 F r₂, ⁅x, x⁆ ≠ 0) ∧
    IsEmpty (LeibnizEquiv F (L10 F r₁) (L10 F r₂)) ∧
    Nonempty (LeibnizEquiv F (L10 F r₁) (L10 F r₁) ≃* LeibnizEquiv F (L10 F r₂) (L10 F r₂)) :=
  ⟨Leibniz3.finrank_eq_three, nonLie_L10 r₁, Leibniz3.finrank_eq_three, nonLie_L10 r₂,
   not_leibnizEquiv_L10_of_ne hr₁ hr₂ hne, nonempty_autL10Congr hr₁ hr₂⟩

end Papers.arxiv_2609_24320
