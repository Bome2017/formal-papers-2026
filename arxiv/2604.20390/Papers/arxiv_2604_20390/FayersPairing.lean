module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francis Brown, "Multivariable Vandermonde
   determinants, amalgams of matrices and Specht modules", arXiv:2604.20390v1,
   https://arxiv.org/abs/2604.20390v1, DOI: https://doi.org/10.1016/j.jalgebra.2025.03.040.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import PaperLib.RepresentationTheory.Symmetric.Fayers
public import TauCeti.RepresentationTheory.Symmetric.Specht.Module

import TauCeti.RepresentationTheory.Symmetric.Factorization
import TauCeti.RepresentationTheory.Symmetric.Specht.AbsoluteIrreducibility
import TauCeti.RepresentationTheory.Symmetric.Specht.Ideal.Dimension
import TauCeti.RepresentationTheory.Symmetric.Specht.StandardBasis
import TauCeti.RepresentationTheory.Symmetric.Transpose

/-!
# Fayers Pairing, Determinant Tensor Decomposition, and Equivariant Tensors

For an arbitrary Young diagram `μ`, this module constructs the sign-equivariant Fayers bilinear
pairing `M^μ ⊗ M^{μ^t} → ℚ` on tabloids, evaluates it on standard polytabloids to obtain the
scaled sign-twisted Fayers matrix `(μ.card ! / f^μ) • (ℰ F ℰ)_μ`, and decomposes the canonical
alternating determinant tensor `detTensor μ` and symmetrized polytabloid tensors
`rhoTensor μ α β` inside `S^μ ⊗ S^{μ^t}`, under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2604_20390.untransposeTableau`: inverse to tableau transposition.
* `Papers.arxiv_2604_20390.tabloidFayersNum`,
  `Papers.arxiv_2604_20390.fayersTabloidPairing`: tabloid-invariant Fayers pairing on
  `M^μ × M^{μ^t}`, its equivariance `fayersTabloidPairing_smul_smul`, and its standard-polytabloid
  evaluation `fayersTabloidPairing_polytabloid`.
* `Papers.arxiv_2604_20390.detTensor`, `Papers.arxiv_2604_20390.phiTensor`,
  `Papers.arxiv_2604_20390.rhoTensor`,
  `Papers.arxiv_2604_20390.lmap_fayersTabloidPairing_detTensor`,
  `Papers.arxiv_2604_20390.detTensor_eq_phiTensor`,
  `Papers.arxiv_2604_20390.rhoTensor_eq_smul_detTensor`.

## Source correspondence

Correspondence with Francis Brown, *Multivariable Vandermonde determinants, amalgams of matrices
and Specht modules* (`arXiv:2604.20390v1`):

* Section 3.4 (Definitions 3.2 and 3.3) and Section 3.7 (proof of Theorem 3.6, including Fayers's
  Lemma 4.6 and Proposition 4.8): `tabloidFayersTableau`, `tabloidFayersNum`,
  `fayersTabloidPairing`, `fayersTabloidPairing_smul_smul`, `fayersTabloidPairing_polytabloid`,
  `fayersTabloidPairing_colSuperstandard`, `detTensor`, `phiTensor`,
  `detTensor_mem_range_tensorProduct_map`, `lmap_fayersTabloidPairing_detTensor`,
  `detTensor_eq_phiTensor`.
* Section 3.8 (proof of Theorem 3.8): `rhoTensor`, `rhoTensor_eq_smul_detTensor`.
-/

@[expose] public section

open scoped BigOperators Matrix TensorProduct

namespace Papers.arxiv_2604_20390

open TauCeti TauCeti.YoungTableau TauCeti.StandardYoungTableau YoungDiagram

@[instance_reducible]
private noncomputable def instDecidablePredMemRowSubgroupFayers {μ : YoungDiagram}
    (t : YoungTableau μ) : DecidablePred (· ∈ rowSubgroup t) :=
  Classical.decPred _

attribute [local instance] YoungTableau.decidablePredMemColSubgroup
  instDecidablePredMemRowSubgroupFayers

/-! ### Abbreviations for Permutation and Specht Modules -/

/-- The canonical label equivalence between a transposed Young diagram and the original one. -/
abbrev eCard (μ : YoungDiagram) : Fin μ.transpose.card ≃ Fin μ.card :=
  finCongr (YoungDiagram.card_transpose μ)

/-- The rational Young permutation module associated with `μ`. -/
noncomputable abbrev Mμ (μ : YoungDiagram) : Type :=
  (TauCeti.permutationModule (R := ℚ) (TauCeti.shapePartition μ)).V

/-- The rational Young permutation module associated with the transpose `μ.transpose`. -/
noncomputable abbrev Mμt (μ : YoungDiagram) : Type :=
  (TauCeti.permutationModule (R := ℚ) (TauCeti.shapePartition μ.transpose)).V

/-- The rational Specht submodule inside `Mμ μ`. -/
noncomputable abbrev Sμ (μ : YoungDiagram) : Submodule ℚ (Mμ μ) :=
  (TauCeti.spechtSubrepresentation (R := ℚ) μ).toSubmodule

/-- The rational Specht submodule inside `Mμt μ`. -/
noncomputable abbrev Sμt (μ : YoungDiagram) : Submodule ℚ (Mμt μ) :=
  (TauCeti.spechtSubrepresentation (R := ℚ) μ.transpose).toSubmodule

private theorem eCard_permCongr_symm (μ : YoungDiagram) (σ : Equiv.Perm (Fin μ.card)) :
    (eCard μ).permCongr ((eCard μ).symm.permCongr σ) = σ := by
  ext x; simp

private theorem eCard_symm_mul (μ : YoungDiagram) (a b : Equiv.Perm (Fin μ.card)) :
    (eCard μ).symm.permCongr (a * b) =
      (eCard μ).symm.permCongr a * (eCard μ).symm.permCongr b :=
  Equiv.permCongr_mul _ _ _

private theorem eCard_symm_inv (μ : YoungDiagram) (a : Equiv.Perm (Fin μ.card)) :
    (eCard μ).symm.permCongr a⁻¹ = ((eCard μ).symm.permCongr a)⁻¹ :=
  map_inv (eCard μ).symm.permCongrHom a

private theorem transpose_relabel_eCard {μ : YoungDiagram} (σ : Equiv.Perm (Fin μ.card))
    (t : YoungTableau μ) :
    transpose (relabel σ t) = relabel ((eCard μ).symm.permCongr σ) (transpose t) := by
  ext c; simp

private theorem sign_sq_rat {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) :
    (Equiv.Perm.sign σ : ℚ) * (Equiv.Perm.sign σ : ℚ) = 1 := by
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]

private theorem single_tabloid_smul {μ : YoungDiagram} (σ : Equiv.Perm (Fin μ.card))
    (t : YoungTableau μ) :
    (permutationModule (R := ℚ) (shapePartition μ)).ρ σ
        (MonoidAlgebra.single (tabloid t) (1 : ℚ)) =
      MonoidAlgebra.single (tabloid (relabel σ t)) (1 : ℚ) := by
  rw [Representation.ofMulAction_single, ← tabloid_relabel]

/-! ### Untransposing Tableaux and the Tabloid Fayers Pairing -/

/-- The `μ`-tableau obtained from a `μ.transpose`-tableau `s` by swapping cell coordinates and
transporting labels via `eCard μ`. -/
def untransposeTableau {μ : YoungDiagram} (s : YoungTableau μ.transpose) : YoungTableau μ :=
  μ.transposeCellsEquiv.symm.trans (s.trans (eCard μ))

/-- Definitional unfolding of `untransposeTableau`. -/
theorem untransposeTableau_def {μ : YoungDiagram} (s : YoungTableau μ.transpose) :
    untransposeTableau s = μ.transposeCellsEquiv.symm.trans (s.trans (eCard μ)) :=
  rfl

@[simp]
theorem untransposeTableau_apply {μ : YoungDiagram} (s : YoungTableau μ.transpose)
    (c : ↥μ.cells) :
    untransposeTableau s c = eCard μ (s ⟨c.1.swap, YoungDiagram.mem_transpose.mpr c.2⟩) := by
  simp [untransposeTableau_def]

@[simp]
theorem untransposeTableau_symm_apply {μ : YoungDiagram} (s : YoungTableau μ.transpose)
    (k : Fin μ.card) :
    (untransposeTableau s).symm k = μ.transposeCellsEquiv (s.symm ((eCard μ).symm k)) := by
  simp [untransposeTableau_def]

@[simp]
theorem rowIndex_untransposeTableau {μ : YoungDiagram} (s : YoungTableau μ.transpose)
    (k : Fin μ.card) :
    rowIndex (untransposeTableau s) k = colIndex s ((eCard μ).symm k) := by
  rw [rowIndex_def, colIndex_def, untransposeTableau_symm_apply,
    YoungDiagram.transposeCellsEquiv_apply, Prod.fst_swap]

@[simp]
theorem colIndex_untransposeTableau {μ : YoungDiagram} (s : YoungTableau μ.transpose)
    (k : Fin μ.card) :
    colIndex (untransposeTableau s) k = rowIndex s ((eCard μ).symm k) := by
  rw [colIndex_def, rowIndex_def, untransposeTableau_symm_apply,
    YoungDiagram.transposeCellsEquiv_apply, Prod.snd_swap]

@[simp]
theorem untransposeTableau_transpose {μ : YoungDiagram} (t : YoungTableau μ) :
    untransposeTableau (transpose t) = t := by
  ext c; simp [untransposeTableau_apply, transpose_apply]

@[simp]
theorem transpose_untransposeTableau {μ : YoungDiagram} (s : YoungTableau μ.transpose) :
    transpose (untransposeTableau s) = s := by
  ext c; simp [transpose_apply, untransposeTableau_apply]

@[simp]
theorem untransposeTableau_relabel {μ : YoungDiagram}
    (σ : Equiv.Perm (Fin μ.transpose.card)) (s : YoungTableau μ.transpose) :
    untransposeTableau (relabel σ s) =
      relabel ((eCard μ).permCongr σ) (untransposeTableau s) := by
  ext c; simp [untransposeTableau_apply]

@[simp]
theorem untransposeTableau_symm_toTableau {μ : YoungDiagram}
    (β : StandardYoungTableau μ.transpose) :
    untransposeTableau β.toTableau = ((transposeEquiv μ).symm β).toTableau := by
  ext c; simp [untransposeTableau_apply]

/-- The unique `μ`-tableau matching the rows of `t` and the columns of `untransposeTableau s`
when no row of `t` meets a column of `untransposeTableau s` twice. -/
noncomputable def tabloidFayersTableau {μ : YoungDiagram} (t : YoungTableau μ)
    (s : YoungTableau μ.transpose) (h : ¬ RowMeetsColumnTwice t (untransposeTableau s)) :
    YoungTableau μ :=
  have hinj : Function.Injective
      fun x : Fin μ.card ↦ (rowIndex t x, colIndex (untransposeTableau s) x) := by
    intro x y hxy
    rw [Prod.mk.injEq] at hxy
    by_contra hne
    exact h ((rowMeetsColumnTwice_def _ _).mpr ⟨x, y, hne, hxy.1, hxy.2⟩)
  have hmem : ∀ x : Fin μ.card, (rowIndex t x, colIndex (untransposeTableau s) x) ∈ μ := by
    intro x
    set σ := relabelPerm t (untransposeTableau s)
    have ha : relabel σ t = untransposeTableau s := relabel_relabelPerm _ _
    have hinj' : Function.Injective fun z : Fin μ.card ↦ (rowIndex t z, colIndex t (σ⁻¹ z)) := by
      simpa only [← ha, colIndex_relabel] using hinj
    have hlt := colIndex_lt_rowLen_of_injective t σ⁻¹ hinj' x
    rw [← colIndex_relabel σ t x, ha] at hlt
    exact YoungDiagram.mem_iff_lt_rowLen.mpr hlt
  (Equiv.ofBijective
    (fun x : Fin μ.card ↦ ⟨(rowIndex t x, colIndex (untransposeTableau s) x),
      (YoungDiagram.mem_cells _).mpr (hmem x)⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ hxy ↦ hinj (congrArg Subtype.val hxy), by simp⟩)).symm

@[simp]
theorem rowIndex_tabloidFayersTableau {μ : YoungDiagram} (t : YoungTableau μ)
    (s : YoungTableau μ.transpose) (h : ¬ RowMeetsColumnTwice t (untransposeTableau s))
    (x : Fin μ.card) :
    rowIndex (tabloidFayersTableau t s h) x = rowIndex t x := by
  rw [rowIndex_def, tabloidFayersTableau, Equiv.symm_symm, Equiv.coe_ofBijective]

@[simp]
theorem colIndex_tabloidFayersTableau {μ : YoungDiagram} (t : YoungTableau μ)
    (s : YoungTableau μ.transpose) (h : ¬ RowMeetsColumnTwice t (untransposeTableau s))
    (x : Fin μ.card) :
    colIndex (tabloidFayersTableau t s h) x = colIndex (untransposeTableau s) x := by
  rw [colIndex_def, tabloidFayersTableau, Equiv.symm_symm, Equiv.coe_ofBijective]

/-- Characterization of `tabloidFayersTableau` by its row and column indices. -/
theorem eq_tabloidFayersTableau {μ : YoungDiagram} (t : YoungTableau μ)
    (s : YoungTableau μ.transpose) (h : ¬ RowMeetsColumnTwice t (untransposeTableau s))
    {γ : YoungTableau μ} (hrow : ∀ x, rowIndex γ x = rowIndex t x)
    (hcol : ∀ x, colIndex γ x = colIndex (untransposeTableau s) x) :
    γ = tabloidFayersTableau t s h := by
  ext c
  exact congrArg Fin.val <| rowIndex_colIndex_injective (tabloidFayersTableau t s h) <| Prod.ext
    (by dsimp only; rw [rowIndex_tabloidFayersTableau, ← hrow (γ c), rowIndex_apply,
      rowIndex_apply])
    (by dsimp only; rw [colIndex_tabloidFayersTableau, ← hcol (γ c), colIndex_apply,
      colIndex_apply])

/-- The signed Fayers pairing evaluated on raw tableaux `t : YoungTableau μ` and
`s : YoungTableau μ.transpose`. -/
noncomputable def tabloidFayersNum {μ : YoungDiagram} (t : YoungTableau μ)
    (s : YoungTableau μ.transpose) : ℚ := by
  classical
  exact if h : RowMeetsColumnTwice t (untransposeTableau s) then 0
    else (fayersSign μ (tabloidFayersTableau t s h) : ℚ)

/-- Vanishing of `tabloidFayersNum` when a row of `t` meets a column of `untransposeTableau s`
twice. -/
theorem tabloidFayersNum_eq_zero_of_rowMeetsColumnTwice {μ : YoungDiagram}
    {t : YoungTableau μ} {s : YoungTableau μ.transpose}
    (h : RowMeetsColumnTwice t (untransposeTableau s)) :
    tabloidFayersNum t s = 0 := by
  classical simp [tabloidFayersNum, h]

/-- Evaluation of `tabloidFayersNum` as a Fayers sign when `RowMeetsColumnTwice` fails. -/
theorem tabloidFayersNum_eq_fayersSign {μ : YoungDiagram} {t : YoungTableau μ}
    {s : YoungTableau μ.transpose} (h : ¬ RowMeetsColumnTwice t (untransposeTableau s)) :
    tabloidFayersNum t s = (fayersSign μ (tabloidFayersTableau t s h) : ℚ) := by
  classical simp [tabloidFayersNum, h]

/-- `tabloidFayersNum` depends only on the tabloids of its arguments. -/
theorem tabloidFayersNum_congr {μ : YoungDiagram} {t₁ t₂ : YoungTableau μ}
    {s₁ s₂ : YoungTableau μ.transpose} (ht : tabloid t₁ = tabloid t₂)
    (hs : tabloid s₁ = tabloid s₂) :
    tabloidFayersNum t₁ s₁ = tabloidFayersNum t₂ s₂ := by
  have hrow_t : rowIndex t₁ = rowIndex t₂ := tabloid_eq_iff_rowIndex_eq.mp ht
  have hrow_s : rowIndex s₁ = rowIndex s₂ := tabloid_eq_iff_rowIndex_eq.mp hs
  have hcol : ∀ x, colIndex (untransposeTableau s₁) x = colIndex (untransposeTableau s₂) x :=
    fun x ↦ by simp only [colIndex_untransposeTableau, hrow_s]
  have hiff : RowMeetsColumnTwice t₁ (untransposeTableau s₁) ↔
      RowMeetsColumnTwice t₂ (untransposeTableau s₂) := by
    simp only [rowMeetsColumnTwice_def, hrow_t, hcol]
  by_cases h₁ : RowMeetsColumnTwice t₁ (untransposeTableau s₁)
  · rw [tabloidFayersNum_eq_zero_of_rowMeetsColumnTwice h₁,
      tabloidFayersNum_eq_zero_of_rowMeetsColumnTwice (hiff.mp h₁)]
  · have h₂ : ¬ RowMeetsColumnTwice t₂ (untransposeTableau s₂) := mt hiff.mpr h₁
    rw [tabloidFayersNum_eq_fayersSign h₁, tabloidFayersNum_eq_fayersSign h₂,
      eq_tabloidFayersTableau t₂ s₂ h₂ (γ := tabloidFayersTableau t₁ s₁ h₁)
        (fun x ↦ by rw [rowIndex_tabloidFayersTableau, hrow_t])
        (fun x ↦ by rw [colIndex_tabloidFayersTableau, hcol])]

/-- Equivariance of `tabloidFayersNum` under simultaneous diagonal relabeling. -/
theorem tabloidFayersNum_relabel {μ : YoungDiagram} (σ : Equiv.Perm (Fin μ.card))
    (t : YoungTableau μ) (s : YoungTableau μ.transpose) :
    tabloidFayersNum (relabel σ t) (relabel ((eCard μ).symm.permCongr σ) s) =
      (Equiv.Perm.sign σ : ℚ) * tabloidFayersNum t s := by
  have hiff : RowMeetsColumnTwice (relabel σ t)
        (untransposeTableau (relabel ((eCard μ).symm.permCongr σ) s)) ↔
      RowMeetsColumnTwice t (untransposeTableau s) := by
    rw [untransposeTableau_relabel, eCard_permCongr_symm, rowMeetsColumnTwice_relabel_left_iff,
      relabel_relabel, inv_mul_cancel, relabel_one]
  by_cases h : RowMeetsColumnTwice t (untransposeTableau s)
  · rw [tabloidFayersNum_eq_zero_of_rowMeetsColumnTwice (hiff.mpr h),
      tabloidFayersNum_eq_zero_of_rowMeetsColumnTwice h, mul_zero]
  · have h' : ¬ RowMeetsColumnTwice (relabel σ t)
        (untransposeTableau (relabel ((eCard μ).symm.permCongr σ) s)) := mt hiff.mp h
    rw [tabloidFayersNum_eq_fayersSign h', tabloidFayersNum_eq_fayersSign h]
    have heq : relabel σ (tabloidFayersTableau t s h) =
        tabloidFayersTableau (relabel σ t) (relabel ((eCard μ).symm.permCongr σ) s) h' :=
      eq_tabloidFayersTableau _ _ h'
        (fun x ↦ by rw [rowIndex_relabel, rowIndex_tabloidFayersTableau, rowIndex_relabel])
        (fun x ↦ by
          rw [colIndex_relabel, colIndex_tabloidFayersTableau, untransposeTableau_relabel,
            eCard_permCongr_symm, colIndex_relabel])
    rw [← heq, fayersSign_relabel, Units.val_mul, Int.cast_mul]

/-- The bilinear Fayers pairing `M^μ →ₗ[ℚ] M^{μ^t} →ₗ[ℚ] ℚ` defined on the tabloid basis. -/
noncomputable def fayersTabloidPairing (μ : YoungDiagram) : Mμ μ →ₗ[ℚ] Mμt μ →ₗ[ℚ] ℚ :=
  (permutationModuleBasis (R := ℚ) (shapePartition μ)).constr ℚ fun q₁ ↦
    (permutationModuleBasis (R := ℚ) (shapePartition μ.transpose)).constr ℚ fun q₂ ↦
      tabloidFayersNum (Classical.choose (tabloid_surjective q₁))
        (Classical.choose (tabloid_surjective q₂))

/-- Definitional unfolding of `fayersTabloidPairing`. -/
theorem fayersTabloidPairing_def (μ : YoungDiagram) :
    fayersTabloidPairing μ =
      (permutationModuleBasis (R := ℚ) (shapePartition μ)).constr ℚ fun q₁ ↦
        (permutationModuleBasis (R := ℚ) (shapePartition μ.transpose)).constr ℚ fun q₂ ↦
          tabloidFayersNum (Classical.choose (tabloid_surjective q₁))
            (Classical.choose (tabloid_surjective q₂)) :=
  rfl

@[simp]
theorem fayersTabloidPairing_single_single (μ : YoungDiagram) (t : YoungTableau μ)
    (s : YoungTableau μ.transpose) :
    fayersTabloidPairing μ (MonoidAlgebra.single (tabloid t) (1 : ℚ))
        (MonoidAlgebra.single (tabloid s) (1 : ℚ)) =
      tabloidFayersNum t s := by
  rw [fayersTabloidPairing_def, ← MonoidAlgebra.basis_apply, ← MonoidAlgebra.basis_apply,
    Module.Basis.constr_basis, Module.Basis.constr_basis]
  exact tabloidFayersNum_congr (Classical.choose_spec (tabloid_surjective (tabloid t)))
    (Classical.choose_spec (tabloid_surjective (tabloid s)))

/-- Equivariance of `fayersTabloidPairing`: `S_N` acts diagonally via the sign character. -/
theorem fayersTabloidPairing_smul_smul (μ : YoungDiagram) (σ : Equiv.Perm (Fin μ.card))
    (x : Mμ μ) (y : Mμt μ) :
    fayersTabloidPairing μ
        ((permutationModule (R := ℚ) (shapePartition μ)).ρ σ x)
        ((permutationModule (R := ℚ) (shapePartition μ.transpose)).ρ
          ((eCard μ).symm.permCongr σ) y) =
      (Equiv.Perm.sign σ : ℚ) * fayersTabloidPairing μ x y := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ => simp only [map_add, LinearMap.add_apply, hx₁, hx₂, mul_add]
  | single q₁ r₁ =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add y₁ y₂ hy₁ hy₂ => simp only [map_add, hy₁, hy₂, mul_add]
    | single q₂ r₂ =>
      obtain ⟨t, rfl⟩ := tabloid_surjective q₁
      obtain ⟨s, rfl⟩ := tabloid_surjective q₂
      have hr₁ : MonoidAlgebra.single (tabloid t) r₁ =
          r₁ • MonoidAlgebra.single (tabloid t) (1 : ℚ) := by
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      have hr₂ : MonoidAlgebra.single (tabloid s) r₂ =
          r₂ • MonoidAlgebra.single (tabloid s) (1 : ℚ) := by
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [hr₁, hr₂]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul,
        Representation.ofMulAction_single, ← tabloid_relabel,
        fayersTabloidPairing_single_single, tabloidFayersNum_relabel]
      ring

/-! ### Evaluation on Standard Polytabloids -/

open scoped Pointwise in
private theorem youngSymmetrizer_coeff_eq_zero_of_notMem_mul {μ : YoungDiagram}
    (t : YoungTableau μ) {g : Equiv.Perm (Fin μ.card)}
    (hg : g ∉ (rowSubgroup t : Set (Equiv.Perm (Fin μ.card))) *
      (colSubgroup t : Set (Equiv.Perm (Fin μ.card)))) :
    (youngSymmetrizer (R := ℚ) t).coeff g = 0 := by
  classical
  rw [youngSymmetrizer_def, rowSymmetrizer_def, columnAntisymmetrizer_def, Finset.sum_mul]
  simp only [Finset.mul_sum, MonoidAlgebra.coeff_sum, MonoidAlgebra.of_apply,
    Finsupp.finsetSum_apply, MonoidAlgebra.coeff_single_mul_apply, MonoidAlgebra.coeff_smul_apply,
    MonoidAlgebra.coeff_single, Finsupp.single_apply, one_mul]
  refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
  by_cases hmul : (q : Equiv.Perm (Fin μ.card)) = (p : Equiv.Perm (Fin μ.card))⁻¹ * g
  · exact absurd (Set.mem_mul.mpr ⟨(p : Equiv.Perm (Fin μ.card)), p.2,
      (q : Equiv.Perm (Fin μ.card)), q.2, by rw [hmul, mul_inv_cancel_left]⟩) hg
  · simp [hmul]

private theorem youngSymmetrizer_coeff_mul {μ : YoungDiagram} (t : YoungTableau μ)
    {p₀ q₀ : Equiv.Perm (Fin μ.card)} (hp₀ : p₀ ∈ rowSubgroup t) (hq₀ : q₀ ∈ colSubgroup t) :
    (youngSymmetrizer (R := ℚ) t).coeff (p₀ * q₀) = (Equiv.Perm.sign q₀ : ℚ) := by
  classical
  rw [youngSymmetrizer_def, rowSymmetrizer_def, columnAntisymmetrizer_def, Finset.sum_mul]
  simp only [Finset.mul_sum, MonoidAlgebra.coeff_sum, MonoidAlgebra.of_apply,
    Finsupp.finsetSum_apply, MonoidAlgebra.coeff_single_mul_apply, MonoidAlgebra.coeff_smul_apply,
    MonoidAlgebra.coeff_single, Finsupp.single_apply, one_mul]
  have heq (p : rowSubgroup t) (q : colSubgroup t) :
      (q : Equiv.Perm (Fin μ.card)) = (p : Equiv.Perm (Fin μ.card))⁻¹ * (p₀ * q₀) ↔
        p = ⟨p₀, hp₀⟩ ∧ q = ⟨q₀, hq₀⟩ := by
    refine ⟨fun h ↦ ?_, fun ⟨hp, hq⟩ ↦ by simp [hp, hq]⟩
    have hpq : (p : Equiv.Perm (Fin μ.card)) * q = p₀ * q₀ := by rw [h, mul_inv_cancel_left]
    have hdisj : p₀⁻¹ * (p : Equiv.Perm (Fin μ.card)) = q₀ * (q : Equiv.Perm (Fin μ.card))⁻¹ :=
      eq_mul_inv_iff_mul_eq.mpr (by rw [mul_assoc, hpq, ← mul_assoc, inv_mul_cancel, one_mul])
    have hbot : p₀⁻¹ * (p : Equiv.Perm (Fin μ.card)) = 1 := by
      rw [← Subgroup.mem_bot, ← rowSubgroup_inf_colSubgroup_eq_bot t]
      exact Subgroup.mem_inf.mpr ⟨mul_mem (inv_mem hp₀) p.2, hdisj ▸ mul_mem hq₀ (inv_mem q.2)⟩
    have hp_eq : (p : Equiv.Perm (Fin μ.card)) = p₀ := (inv_mul_eq_one.mp hbot).symm
    exact ⟨Subtype.ext hp_eq, Subtype.ext (mul_left_cancel (hp_eq ▸ hpq))⟩
  simp_rw [heq]
  rw [Finset.sum_eq_single ⟨p₀, hp₀⟩ (fun p _ hp ↦ by simp [hp]) (by simp),
    Finset.sum_eq_single ⟨q₀, hq₀⟩ (fun q _ hq ↦ by simp [hq]) (by simp)]
  simp

/-- On the column-superstandard tableau, `tabloidFayersNum` matches the coefficient of the
sign-twisted Young symmetrizer. -/
theorem tabloidFayersNum_colSuperstandard (μ : YoungDiagram) (g : Equiv.Perm (Fin μ.card)) :
    tabloidFayersNum (colSuperstandard μ).toTableau
        (relabel ((eCard μ).symm.permCongr g) (transpose (colSuperstandard μ).toTableau)) =
      (signTwist ℚ _ (youngSymmetrizer (R := ℚ) (colSuperstandard μ).toTableau)).coeff g := by
  set t₀ : YoungTableau μ := (colSuperstandard μ).toTableau
  have hun : untransposeTableau (relabel ((eCard μ).symm.permCongr g) (transpose t₀)) =
      relabel g t₀ := by
    rw [untransposeTableau_relabel, untransposeTableau_transpose, eCard_permCongr_symm]
  rw [coeff_signTwist]
  by_cases h : RowMeetsColumnTwice t₀ (relabel g t₀)
  · have h' : RowMeetsColumnTwice t₀
        (untransposeTableau (relabel ((eCard μ).symm.permCongr g) (transpose t₀))) := by
      rwa [hun]
    rw [tabloidFayersNum_eq_zero_of_rowMeetsColumnTwice h',
      youngSymmetrizer_coeff_eq_zero_of_notMem_mul t₀ (notMem_mul_of_rowMeetsColumnTwice h),
      mul_zero]
  · have h' : ¬ RowMeetsColumnTwice t₀
        (untransposeTableau (relabel ((eCard μ).symm.permCongr g) (transpose t₀))) := by
      rwa [hun]
    obtain ⟨p, hp, q, hq, hfac⟩ := Set.mem_mul.mp (mem_mul_of_not_rowMeetsColumnTwice h)
    have hp' : p ∈ rowSubgroup t₀ := SetLike.mem_coe.mp hp
    have hq' : q ∈ colSubgroup t₀ := SetLike.mem_coe.mp hq
    rw [tabloidFayersNum_eq_fayersSign h']
    have heq : relabel p t₀ =
        tabloidFayersTableau t₀ (relabel ((eCard μ).symm.permCongr g) (transpose t₀)) h' := by
      refine eq_tabloidFayersTableau _ _ h' (fun x ↦ ?_) (fun x ↦ ?_)
      · rw [rowIndex_relabel, mem_rowSubgroup.mp (inv_mem hp')]
      · rw [hun, ← hfac, colIndex_relabel, colIndex_relabel, mul_inv_rev, Equiv.Perm.mul_apply,
          mem_colSubgroup.mp (inv_mem hq')]
    rw [← heq, fayersSign_relabel, fayersSign_colSuperstandard, mul_one, ← hfac,
      youngSymmetrizer_coeff_mul t₀ hp' hq', map_mul, Units.val_mul, Int.cast_mul, mul_assoc,
      sign_sq_rat, mul_one]

private noncomputable def groupAlgRev (G : Type*) [Group G] :
    MonoidAlgebra ℚ G →ₗ[ℚ] MonoidAlgebra ℚ G :=
  (MonoidAlgebra.basis G ℚ).constr ℚ fun g ↦ MonoidAlgebra.single g⁻¹ (1 : ℚ)

private theorem groupAlgRev_single {G : Type*} [Group G] (g : G) (r : ℚ) :
    groupAlgRev G (MonoidAlgebra.single g r) = MonoidAlgebra.single g⁻¹ r := by
  have h1 : MonoidAlgebra.single g r = r • MonoidAlgebra.single g (1 : ℚ) := by
    rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [h1, map_smul, ← MonoidAlgebra.basis_apply, groupAlgRev, Module.Basis.constr_basis,
    MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

private theorem groupAlgRev_coeff {G : Type*} [Group G] (x : MonoidAlgebra ℚ G) (g : G) :
    (groupAlgRev G x).coeff g = x.coeff g⁻¹ := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add]; simp [hx, hy]
  | single h r =>
    classical
    rw [groupAlgRev_single, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single]
    by_cases hg : h = g⁻¹
    · simp [hg]
    · simp [hg, show h⁻¹ ≠ g from fun he ↦ hg (by rw [← he, inv_inv])]

private theorem groupAlgRev_mul {G : Type*} [Group G] (x y : MonoidAlgebra ℚ G) :
    groupAlgRev G (x * y) = groupAlgRev G y * groupAlgRev G x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ => rw [add_mul, map_add, map_add, hx₁, hx₂, mul_add]
  | single g₁ r₁ =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add y₁ y₂ hy₁ hy₂ => rw [mul_add, map_add, map_add, hy₁, hy₂, add_mul]
    | single g₂ r₂ =>
      rw [MonoidAlgebra.single_mul_single, groupAlgRev_single, groupAlgRev_single,
        groupAlgRev_single, MonoidAlgebra.single_mul_single, mul_inv_rev, mul_comm r₁ r₂]

private theorem groupAlgRev_youngSymmetrizer {μ : YoungDiagram} (t : YoungTableau μ) :
    groupAlgRev _ (youngSymmetrizer (R := ℚ) t) =
      columnAntisymmetrizer (R := ℚ) t * rowSymmetrizer (R := ℚ) t := by
  have ha : groupAlgRev _ (rowSymmetrizer (R := ℚ) t) = rowSymmetrizer (R := ℚ) t := by
    ext g; rw [groupAlgRev_coeff, rowSymmetrizer_coeff, rowSymmetrizer_coeff]
    by_cases h : g ∈ rowSubgroup t <;> simp [h]
  have hb : groupAlgRev _ (columnAntisymmetrizer (R := ℚ) t) =
      columnAntisymmetrizer (R := ℚ) t := by
    ext g; rw [groupAlgRev_coeff, columnAntisymmetrizer_coeff, columnAntisymmetrizer_coeff]
    by_cases h : g ∈ colSubgroup t <;> simp [h]
  rw [youngSymmetrizer_def, groupAlgRev_mul, ha, hb]

private theorem colAntisymmetrizer_mul_rowSymmetrizer_sq {μ : YoungDiagram} (t : YoungTableau μ) :
    (columnAntisymmetrizer (R := ℚ) t * rowSymmetrizer (R := ℚ) t) *
        (columnAntisymmetrizer (R := ℚ) t * rowSymmetrizer (R := ℚ) t) =
      ((μ.card.factorial : ℚ) / (standardCount μ : ℚ)) •
        (columnAntisymmetrizer (R := ℚ) t * rowSymmetrizer (R := ℚ) t) := by
  have h := congrArg (groupAlgRev _) (youngSymmetrizer_sq_eq_factorial_div_standardCount t)
  rwa [groupAlgRev_mul, map_smul, groupAlgRev_youngSymmetrizer] at h

private theorem signTwist_colAntisymmetrizer_mul_sandwich_coeff {μ : YoungDiagram}
    (t : YoungTableau μ) (x : MonoidAlgebra ℚ (Equiv.Perm (Fin μ.card)))
    (g : Equiv.Perm (Fin μ.card)) :
    (signTwist ℚ _ (columnAntisymmetrizer (R := ℚ) t) * x *
        signTwist ℚ _ (rowSymmetrizer (R := ℚ) t)).coeff g =
      ∑ q : colSubgroup t, ∑ p : rowSubgroup t,
        (Equiv.Perm.sign (p : Equiv.Perm (Fin μ.card)) : ℚ) *
          x.coeff ((q : Equiv.Perm (Fin μ.card))⁻¹ * g * (p : Equiv.Perm (Fin μ.card))) := by
  have hb : signTwist ℚ _ (columnAntisymmetrizer (R := ℚ) t) =
      ∑ q : colSubgroup t, MonoidAlgebra.single (q : Equiv.Perm (Fin μ.card)) (1 : ℚ) := by
    rw [columnAntisymmetrizer_def, map_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [MonoidAlgebra.of_apply, map_smul, signTwist_single, MonoidAlgebra.smul_single,
      smul_eq_mul, mul_one, sign_sq_rat]
  have ha : signTwist ℚ _ (rowSymmetrizer (R := ℚ) t) =
      ∑ p : rowSubgroup t,
        MonoidAlgebra.single (p : Equiv.Perm (Fin μ.card))
          (Equiv.Perm.sign (p : Equiv.Perm (Fin μ.card)) : ℚ) := by
    rw [rowSymmetrizer_def, map_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [MonoidAlgebra.of_apply, signTwist_single, mul_one]
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ =>
    simp only [mul_add, add_mul, MonoidAlgebra.coeff_add, Finsupp.add_apply, hx₁, hx₂,
      ← Finset.sum_add_distrib]
  | single h r =>
    classical
    rw [hb, ha, Finset.sum_mul, Finset.sum_mul]
    simp only [Finset.mul_sum, MonoidAlgebra.single_mul_single, MonoidAlgebra.coeff_sum,
      Finsupp.finsetSum_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply, one_mul]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    refine (Fintype.sum_equiv (Equiv.inv (rowSubgroup t)) _ _ fun p ↦ ?_).symm
    have hinv : ((q : Equiv.Perm (Fin μ.card)) * h * (p : Equiv.Perm (Fin μ.card))⁻¹ = g) ↔
        (q : Equiv.Perm (Fin μ.card))⁻¹ * g * (p : Equiv.Perm (Fin μ.card)) = h :=
      ⟨fun heq ↦ by rw [← heq]; group, fun heq ↦ by rw [← heq]; group⟩
    simp only [Equiv.inv_apply, Subgroup.coe_inv, Equiv.Perm.sign_inv, hinv]
    by_cases hcond : h = (q : Equiv.Perm (Fin μ.card))⁻¹ * g * (p : Equiv.Perm (Fin μ.card))
    · simp [hcond, mul_comm]
    · simp [hcond, Ne.symm hcond]

private def rowColTransposeEquiv {μ : YoungDiagram} (t : YoungTableau μ) :
    rowSubgroup t ≃ colSubgroup (transpose t) where
  toFun p := ⟨(eCard μ).symm.permCongr p, (mem_colSubgroup_transpose (t := t)).mpr
    (by rw [eCard_permCongr_symm]; exact p.2)⟩
  invFun r := ⟨(eCard μ).permCongr r, (mem_colSubgroup_transpose (t := t)).mp r.2⟩
  left_inv p := Subtype.ext (eCard_permCongr_symm μ p)
  right_inv r := Subtype.ext (by ext x; simp)

private theorem fayersTabloidPairing_colSuperstandard_polytabloid_single (μ : YoungDiagram)
    (τ : Equiv.Perm (Fin μ.card)) :
    fayersTabloidPairing μ (polytabloid (R := ℚ) (colSuperstandard μ).toTableau)
        (MonoidAlgebra.single (tabloid (relabel ((eCard μ).symm.permCongr τ)
          (transpose (colSuperstandard μ).toTableau))) (1 : ℚ)) =
      ∑ q : colSubgroup (colSuperstandard μ).toTableau,
        (signTwist ℚ _ (youngSymmetrizer (R := ℚ) (colSuperstandard μ).toTableau)).coeff
          ((q : Equiv.Perm (Fin μ.card))⁻¹ * τ) := by
  set t₀ : YoungTableau μ := (colSuperstandard μ).toTableau
  set s₀ : YoungTableau μ.transpose := transpose t₀
  rw [polytabloid_eq_sum]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    ← tabloid_relabel]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hqp := fayersTabloidPairing_smul_smul μ (q : Equiv.Perm (Fin μ.card))
    (MonoidAlgebra.single (tabloid t₀) 1)
    (MonoidAlgebra.single
      (tabloid (relabel ((eCard μ).symm.permCongr ((q : Equiv.Perm (Fin μ.card))⁻¹ * τ)) s₀)) 1)
  rw [single_tabloid_smul, single_tabloid_smul, relabel_relabel, ← eCard_symm_mul,
    mul_inv_cancel_left] at hqp
  nth_rewrite 2 [fayersTabloidPairing_single_single] at hqp
  dsimp only [t₀, s₀] at hqp ⊢
  rw [tabloidFayersNum_colSuperstandard] at hqp
  rw [hqp, ← mul_assoc, sign_sq_rat, one_mul]

private theorem fayersTabloidPairing_polytabloid_colSuperstandard_right (μ : YoungDiagram)
    (g : Equiv.Perm (Fin μ.card)) :
    fayersTabloidPairing μ (polytabloid (R := ℚ) (colSuperstandard μ).toTableau)
        (polytabloid (R := ℚ) (relabel ((eCard μ).symm.permCongr g)
          (transpose (colSuperstandard μ).toTableau))) =
      ((μ.card.factorial : ℚ) / (standardCount μ : ℚ)) *
        tabloidFayersNum (colSuperstandard μ).toTableau
          (relabel ((eCard μ).symm.permCongr g⁻¹)
            (transpose (colSuperstandard μ).toTableau)) := by
  set t₀ : YoungTableau μ := (colSuperstandard μ).toTableau
  set s₀ : YoungTableau μ.transpose := transpose t₀
  rw [polytabloid_relabel]
  nth_rewrite 2 [polytabloid_eq_sum]
  simp only [map_sum, map_smul, Representation.ofMulAction_single, smul_eq_mul, ← tabloid_relabel,
    relabel_relabel]
  have hr_sum :
      (∑ r : colSubgroup s₀,
        (Equiv.Perm.sign (r : Equiv.Perm (Fin μ.transpose.card)) : ℚ) *
          fayersTabloidPairing μ (polytabloid (R := ℚ) t₀)
            (MonoidAlgebra.single (tabloid (relabel ((eCard μ).symm.permCongr g * r) s₀)) 1)) =
      ∑ q : colSubgroup t₀, ∑ p : rowSubgroup t₀,
        (Equiv.Perm.sign (p : Equiv.Perm (Fin μ.card)) : ℚ) *
          (signTwist ℚ _ (youngSymmetrizer (R := ℚ) t₀)).coeff
            ((q : Equiv.Perm (Fin μ.card))⁻¹ * g * (p : Equiv.Perm (Fin μ.card))) := by
    rw [Finset.sum_comm]
    refine Fintype.sum_equiv (rowColTransposeEquiv t₀).symm
      (fun r : colSubgroup s₀ ↦ (Equiv.Perm.sign (r : Equiv.Perm (Fin μ.transpose.card)) : ℚ) *
        fayersTabloidPairing μ (polytabloid (R := ℚ) t₀)
          (MonoidAlgebra.single (tabloid (relabel ((eCard μ).symm.permCongr g * r) s₀)) 1))
      (fun p : rowSubgroup t₀ ↦ ∑ q : colSubgroup t₀,
        (Equiv.Perm.sign (p : Equiv.Perm (Fin μ.card)) : ℚ) *
          (signTwist ℚ _ (youngSymmetrizer (R := ℚ) t₀)).coeff
            ((q : Equiv.Perm (Fin μ.card))⁻¹ * g * (p : Equiv.Perm (Fin μ.card))))
      fun r ↦ ?_
    set p : rowSubgroup t₀ := (rowColTransposeEquiv t₀).symm r
    have hre : (eCard μ).symm.permCongr (p : Equiv.Perm (Fin μ.card)) =
        (r : Equiv.Perm (Fin μ.transpose.card)) := by ext x; simp [p, rowColTransposeEquiv]
    have hsign : Equiv.Perm.sign (r : Equiv.Perm (Fin μ.transpose.card)) =
        Equiv.Perm.sign (p : Equiv.Perm (Fin μ.card)) := by
      rw [← hre, Equiv.Perm.sign_permCongr]
    rw [show (eCard μ).symm.permCongr g * r = (eCard μ).symm.permCongr (g * p) by
        rw [eCard_symm_mul, hre],
      fayersTabloidPairing_colSuperstandard_polytabloid_single, hsign, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [mul_assoc]
  rw [hr_sum, ← signTwist_colAntisymmetrizer_mul_sandwich_coeff t₀
    (signTwist ℚ _ (youngSymmetrizer (R := ℚ) t₀)) g]
  have hsq : signTwist ℚ _ (columnAntisymmetrizer (R := ℚ) t₀) *
        signTwist ℚ _ (youngSymmetrizer (R := ℚ) t₀) *
        signTwist ℚ _ (rowSymmetrizer (R := ℚ) t₀) =
      ((μ.card.factorial : ℚ) / (standardCount μ : ℚ)) •
        signTwist ℚ _ (columnAntisymmetrizer (R := ℚ) t₀ * rowSymmetrizer (R := ℚ) t₀) := by
    rw [youngSymmetrizer_def, map_mul,
      ← mul_assoc (signTwist ℚ _ (columnAntisymmetrizer (R := ℚ) t₀)),
      mul_assoc _ (signTwist ℚ _ (columnAntisymmetrizer (R := ℚ) t₀)),
      ← map_mul, ← map_mul, colAntisymmetrizer_mul_rowSymmetrizer_sq, map_smul]
  have hcoeff : (signTwist ℚ _ (columnAntisymmetrizer (R := ℚ) t₀ *
      rowSymmetrizer (R := ℚ) t₀)).coeff g =
      (signTwist ℚ _ (youngSymmetrizer (R := ℚ) t₀)).coeff g⁻¹ := by
    rw [coeff_signTwist, coeff_signTwist, Equiv.Perm.sign_inv,
      ← groupAlgRev_youngSymmetrizer, groupAlgRev_coeff]
  rw [hsq, MonoidAlgebra.coeff_smul_apply, smul_eq_mul, hcoeff,
    tabloidFayersNum_colSuperstandard]

/-- **Fayers's pairing on standard polytabloids**:
`fayersTabloidPairing μ (polytabloid α.toTableau) (polytabloid β.toTableau)` equals
`(μ.card ! / f^μ) * (ℰ F ℰ)_{α, β}`. -/
theorem fayersTabloidPairing_polytabloid (μ : YoungDiagram) (α : StandardYoungTableau μ)
    (β : StandardYoungTableau μ.transpose) :
    fayersTabloidPairing μ (polytabloid (R := ℚ) α.toTableau) (polytabloid (R := ℚ) β.toTableau) =
      ((μ.card.factorial : ℚ) / (standardCount μ : ℚ)) * (fayersSignedMatrix μ α β : ℚ) := by
  set t₀ : YoungTableau μ := (colSuperstandard μ).toTableau
  set s₀ : YoungTableau μ.transpose := transpose t₀
  set b : YoungTableau μ := ((transposeEquiv μ).symm β).toTableau
  set σ : Equiv.Perm (Fin μ.card) := relabelPerm t₀ α.toTableau
  set τ : Equiv.Perm (Fin μ.card) := relabelPerm t₀ b
  have hα : relabel σ t₀ = α.toTableau := relabel_relabelPerm t₀ α.toTableau
  have hb : relabel τ t₀ = b := relabel_relabelPerm t₀ b
  have hβ : relabel ((eCard μ).symm.permCongr τ) s₀ = β.toTableau := by
    rw [← transpose_relabel_eCard, hb]
    change transpose ((transposeEquiv μ).symm β).toTableau = β.toTableau
    rw [← untransposeTableau_symm_toTableau β, transpose_untransposeTableau]
  have hfα : (fayersSign μ α.toTableau : ℤ) = (Equiv.Perm.sign σ : ℤ) := by
    rw [← hα, fayersSign_relabel, fayersSign_colSuperstandard, mul_one]
  have hfβ : (fayersConjSign μ β : ℤ) = (Equiv.Perm.sign τ : ℤ) := by
    rw [fayersConjSign_def]; change (fayersSign μ b : ℤ) = _
    rw [← hb, fayersSign_relabel, fayersSign_colSuperstandard, mul_one]
  have hβ' : β.toTableau =
      relabel ((eCard μ).symm.permCongr σ) (relabel ((eCard μ).symm.permCongr (σ⁻¹ * τ)) s₀) := by
    rw [← hβ, relabel_relabel, ← eCard_symm_mul, mul_inv_cancel_left]
  rw [← hα, hβ', polytabloid_relabel, polytabloid_relabel, fayersTabloidPairing_smul_smul,
    fayersTabloidPairing_polytabloid_colSuperstandard_right, mul_inv_rev, inv_inv]
  have hnum : tabloidFayersNum t₀ (relabel ((eCard μ).symm.permCongr (τ⁻¹ * σ)) s₀) =
      (fayersNumber μ α β : ℚ) * (Equiv.Perm.sign τ : ℚ) := by
    have hun : untransposeTableau (relabel ((eCard μ).symm.permCongr (τ⁻¹ * σ)) s₀) =
        relabel (τ⁻¹ * σ) t₀ := by
      rw [untransposeTableau_relabel, untransposeTableau_transpose, eCard_permCongr_symm]
    have hiff : RowMeetsColumnTwice t₀ (relabel (τ⁻¹ * σ) t₀) ↔
        RowMeetsColumnTwice b α.toTableau := by
      rw [← hb, ← hα, rowMeetsColumnTwice_relabel_left_iff, relabel_relabel]
    by_cases h : RowMeetsColumnTwice b α.toTableau
    · have h' : RowMeetsColumnTwice t₀
          (untransposeTableau (relabel ((eCard μ).symm.permCongr (τ⁻¹ * σ)) s₀)) := by
        rwa [hun, hiff]
      rw [tabloidFayersNum_eq_zero_of_rowMeetsColumnTwice h',
        fayersNumber_eq_zero_of_rowMeetsColumnTwice h, Int.cast_zero, zero_mul]
    · have h' : ¬ RowMeetsColumnTwice t₀
          (untransposeTableau (relabel ((eCard μ).symm.permCongr (τ⁻¹ * σ)) s₀)) := by
        rwa [hun, hiff]
      rw [tabloidFayersNum_eq_fayersSign h', fayersNumber_eq_fayersSign h]
      have heq : relabel τ (tabloidFayersTableau t₀
          (relabel ((eCard μ).symm.permCongr (τ⁻¹ * σ)) s₀) h') = fayersTableau α β h :=
        eq_fayersTableau_of_rowIndex_eq_of_colIndex_eq α β h
          (fun x ↦ by
            rw [rowIndex_relabel, rowIndex_tabloidFayersTableau,
              show ((transposeEquiv μ).symm β).toTableau = b from rfl, ← hb, rowIndex_relabel])
          (fun x ↦ by
            rw [colIndex_relabel, colIndex_tabloidFayersTableau, hun, colIndex_relabel, ← hα,
              colIndex_relabel, mul_inv_rev, inv_inv, ← Equiv.Perm.mul_apply,
              mul_inv_cancel_right])
      have hsign := congrArg (fun t ↦ (fayersSign μ t : ℚ)) heq
      rw [fayersSign_relabel, Units.val_mul, Int.cast_mul] at hsign
      rw [← hsign, mul_right_comm, sign_sq_rat, one_mul]
  rw [hnum, fayersSignedMatrix_apply, Int.cast_mul, Int.cast_mul, hfα, hfβ]
  ring

/-- Hook-length form of `fayersTabloidPairing_polytabloid`. -/
theorem fayersTabloidPairing_polytabloid_hookLength (μ : YoungDiagram)
    (α : StandardYoungTableau μ) (β : StandardYoungTableau μ.transpose) :
    fayersTabloidPairing μ (polytabloid (R := ℚ) α.toTableau) (polytabloid (R := ℚ) β.toTableau) =
      (∏ c ∈ μ.cells, (μ.hookLength c : ℚ)) * (fayersSignedMatrix μ α β : ℚ) := by
  rw [fayersTabloidPairing_polytabloid, cast_factorial_div_standardCount_eq_prod_hookLength]

/-- On the superstandard pair `(1_μ, 1_μ^t)`, the Fayers pairing equals the hook-length product
`H_μ = μ.card ! / f^μ`. -/
theorem fayersTabloidPairing_colSuperstandard (μ : YoungDiagram) :
    fayersTabloidPairing μ
        (polytabloid (R := ℚ) (colSuperstandard μ).toTableau)
        (polytabloid (R := ℚ) (colSuperstandard μ).transpose.toTableau) =
      ∏ c ∈ μ.cells, (μ.hookLength c : ℚ) := by
  rw [fayersTabloidPairing_polytabloid_hookLength, fayersSignedMatrix_transpose_self,
    fayersSign_colSuperstandard, Units.val_one, Int.cast_one, mul_one]

/-! ### Determinant Tensor and Equivariant Tensor Decompositions -/

/-- The canonical alternating determinant tensor `∑ σ, sign(σ) • ({σ · 1_μ} ⊗ {σ · 1_μ^t})`. -/
noncomputable def detTensor (μ : YoungDiagram) : Mμ μ ⊗[ℚ] Mμt μ :=
  ∑ σ : Equiv.Perm (Fin μ.card), (Equiv.Perm.sign σ : ℚ) •
    (MonoidAlgebra.single (tabloid (relabel σ (colSuperstandard μ).toTableau)) (1 : ℚ) ⊗ₜ[ℚ]
      MonoidAlgebra.single
        (tabloid (relabel ((eCard μ).symm.permCongr σ)
          (transpose (colSuperstandard μ).toTableau))) (1 : ℚ))

/-- Definitional unfolding of `detTensor`. -/
theorem detTensor_def (μ : YoungDiagram) :
    detTensor μ =
      ∑ σ : Equiv.Perm (Fin μ.card), (Equiv.Perm.sign σ : ℚ) •
        (MonoidAlgebra.single (tabloid (relabel σ (colSuperstandard μ).toTableau)) (1 : ℚ) ⊗ₜ[ℚ]
          MonoidAlgebra.single
            (tabloid (relabel ((eCard μ).symm.permCongr σ)
              (transpose (colSuperstandard μ).toTableau))) (1 : ℚ)) :=
  rfl

/-- The `Φ`-weighted polytabloid tensor `∑ α β, Φ_{α, β} • (e_α ⊗ e_β)`. -/
noncomputable def phiTensor (μ : YoungDiagram) : Mμ μ ⊗[ℚ] Mμt μ :=
  ∑ α : StandardYoungTableau μ, ∑ β : StandardYoungTableau μ.transpose,
    (fayersPhi μ α β : ℚ) •
      (polytabloid (R := ℚ) α.toTableau ⊗ₜ[ℚ] polytabloid (R := ℚ) β.toTableau)

/-- Definitional unfolding of `phiTensor`. -/
theorem phiTensor_def (μ : YoungDiagram) :
    phiTensor μ =
      ∑ α : StandardYoungTableau μ, ∑ β : StandardYoungTableau μ.transpose,
        (fayersPhi μ α β : ℚ) •
          (polytabloid (R := ℚ) α.toTableau ⊗ₜ[ℚ] polytabloid (R := ℚ) β.toTableau) :=
  rfl

/-- The antisymmetrized polytabloid tensor `ρ_{α, β} = ∑ σ, sign(σ) • (e_{σ α} ⊗ e_{σ β})`. -/
noncomputable def rhoTensor (μ : YoungDiagram) (α : StandardYoungTableau μ)
    (β : StandardYoungTableau μ.transpose) : Mμ μ ⊗[ℚ] Mμt μ :=
  ∑ σ : Equiv.Perm (Fin μ.card), (Equiv.Perm.sign σ : ℚ) •
    (polytabloid (R := ℚ) (relabel σ α.toTableau) ⊗ₜ[ℚ]
      polytabloid (R := ℚ) (relabel ((eCard μ).symm.permCongr σ) β.toTableau))

/-- Definitional unfolding of `rhoTensor`. -/
theorem rhoTensor_def (μ : YoungDiagram) (α : StandardYoungTableau μ)
    (β : StandardYoungTableau μ.transpose) :
    rhoTensor μ α β =
      ∑ σ : Equiv.Perm (Fin μ.card), (Equiv.Perm.sign σ : ℚ) •
        (polytabloid (R := ℚ) (relabel σ α.toTableau) ⊗ₜ[ℚ]
          polytabloid (R := ℚ) (relabel ((eCard μ).symm.permCongr σ) β.toTableau)) :=
  rfl

/-- `detTensor μ` lies in the image of `Sμ μ ⊗[ℚ] Sμt μ` inside `Mμ μ ⊗[ℚ] Mμt μ`. -/
theorem detTensor_mem_range_tensorProduct_map (μ : YoungDiagram) :
    detTensor μ ∈ LinearMap.range (TensorProduct.map (Sμ μ).subtype (Sμt μ).subtype) := by
  set t₀ : YoungTableau μ := (colSuperstandard μ).toTableau
  set s₀ : YoungTableau μ.transpose := transpose t₀
  have hrow_ne : (Nat.card (rowSubgroup t₀) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩)
  have hcol_ne : (Nat.card (colSubgroup t₀) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩)
  let v : Mμ μ ⊗[ℚ] Sμt μ :=
    (Nat.card (rowSubgroup t₀) : ℚ)⁻¹ •
      ∑ σ : Equiv.Perm (Fin μ.card), (Equiv.Perm.sign σ : ℚ) •
        (MonoidAlgebra.single (tabloid (relabel σ t₀)) (1 : ℚ) ⊗ₜ[ℚ]
          ⟨polytabloid (R := ℚ) (relabel ((eCard μ).symm.permCongr σ) s₀),
            polytabloid_mem_spechtSubrepresentation _⟩)
  have hv : TensorProduct.map LinearMap.id (Sμt μ).subtype v = detTensor μ := by
    have hsum : (∑ σ : Equiv.Perm (Fin μ.card), (Equiv.Perm.sign σ : ℚ) •
        (MonoidAlgebra.single (tabloid (relabel σ t₀)) (1 : ℚ) ⊗ₜ[ℚ]
          polytabloid (R := ℚ) (relabel ((eCard μ).symm.permCongr σ) s₀))) =
        (Nat.card (rowSubgroup t₀) : ℚ) • detTensor μ := by
      have hterm : ∀ σ : Equiv.Perm (Fin μ.card), (Equiv.Perm.sign σ : ℚ) •
          (MonoidAlgebra.single (tabloid (relabel σ t₀)) (1 : ℚ) ⊗ₜ[ℚ]
            polytabloid (R := ℚ) (relabel ((eCard μ).symm.permCongr σ) s₀)) =
          ∑ p : rowSubgroup t₀, (Equiv.Perm.sign (σ * (p : Equiv.Perm (Fin μ.card))) : ℚ) •
            (MonoidAlgebra.single
                (tabloid (relabel (σ * (p : Equiv.Perm (Fin μ.card))) t₀)) (1 : ℚ) ⊗ₜ[ℚ]
              MonoidAlgebra.single (tabloid (relabel
                ((eCard μ).symm.permCongr (σ * (p : Equiv.Perm (Fin μ.card)))) s₀)) (1 : ℚ)) :=
        fun σ ↦ by
          rw [polytabloid_relabel, polytabloid_eq_sum]
          simp only [map_sum, map_smul, Representation.ofMulAction_single, ← tabloid_relabel,
            relabel_relabel, TensorProduct.tmul_sum, TensorProduct.tmul_smul, Finset.smul_sum]
          refine (Fintype.sum_equiv (rowColTransposeEquiv t₀) _ _ fun p ↦ ?_).symm
          have hre : (eCard μ).symm.permCongr (σ * (p : Equiv.Perm (Fin μ.card))) =
              (eCard μ).symm.permCongr σ * (rowColTransposeEquiv t₀ p :
                Equiv.Perm (Fin μ.transpose.card)) :=
            eCard_symm_mul μ σ p
          have hsign : (Equiv.Perm.sign (σ * (p : Equiv.Perm (Fin μ.card))) : ℚ) =
              (Equiv.Perm.sign σ : ℚ) *
                (Equiv.Perm.sign (rowColTransposeEquiv t₀ p :
                  Equiv.Perm (Fin μ.transpose.card)) : ℚ) := by
            rw [map_mul, Units.val_mul, Int.cast_mul]
            exact congrArg (fun z ↦ (Equiv.Perm.sign σ : ℚ) * (z : ℚ))
              (congrArg Int.cast (congrArg Units.val (Equiv.Perm.sign_permCongr _ _).symm))
          rw [tabloid_relabel, tabloid_relabel (σ := σ), mul_smul,
            smul_tabloid_eq_self_iff.mpr p.2, hre, hsign, smul_smul]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      have hconst : ∀ p : rowSubgroup t₀, (∑ σ : Equiv.Perm (Fin μ.card),
          (Equiv.Perm.sign (σ * (p : Equiv.Perm (Fin μ.card))) : ℚ) •
            (MonoidAlgebra.single
                (tabloid (relabel (σ * (p : Equiv.Perm (Fin μ.card))) t₀)) (1 : ℚ) ⊗ₜ[ℚ]
              MonoidAlgebra.single (tabloid (relabel
                ((eCard μ).symm.permCongr (σ * (p : Equiv.Perm (Fin μ.card)))) s₀)) (1 : ℚ))) =
          detTensor μ := fun p ↦
        Fintype.sum_equiv (Equiv.mulRight (p : Equiv.Perm (Fin μ.card))) _ _ fun _ ↦ rfl
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card,
        ← Nat.cast_smul_eq_nsmul ℚ]
    simp only [v, map_smul, map_sum, TensorProduct.map_tmul, LinearMap.id_apply,
      Submodule.coe_subtype]
    rw [hsum, smul_smul, inv_mul_cancel₀ hrow_ne, one_smul]
  let u : Sμ μ ⊗[ℚ] Mμt μ :=
    (Nat.card (colSubgroup t₀) : ℚ)⁻¹ •
      ∑ σ : Equiv.Perm (Fin μ.card), (Equiv.Perm.sign σ : ℚ) •
        (⟨polytabloid (R := ℚ) (relabel σ t₀), polytabloid_mem_spechtSubrepresentation _⟩ ⊗ₜ[ℚ]
          MonoidAlgebra.single (tabloid (relabel ((eCard μ).symm.permCongr σ) s₀)) (1 : ℚ))
  have hu : TensorProduct.map (Sμ μ).subtype LinearMap.id u = detTensor μ := by
    have hsum : (∑ σ : Equiv.Perm (Fin μ.card), (Equiv.Perm.sign σ : ℚ) •
        (polytabloid (R := ℚ) (relabel σ t₀) ⊗ₜ[ℚ]
          MonoidAlgebra.single (tabloid (relabel ((eCard μ).symm.permCongr σ) s₀)) (1 : ℚ))) =
        (Nat.card (colSubgroup t₀) : ℚ) • detTensor μ := by
      have hterm : ∀ σ : Equiv.Perm (Fin μ.card), (Equiv.Perm.sign σ : ℚ) •
          (polytabloid (R := ℚ) (relabel σ t₀) ⊗ₜ[ℚ]
            MonoidAlgebra.single (tabloid (relabel ((eCard μ).symm.permCongr σ) s₀)) (1 : ℚ)) =
          ∑ q : colSubgroup t₀, (Equiv.Perm.sign (σ * (q : Equiv.Perm (Fin μ.card))) : ℚ) •
            (MonoidAlgebra.single
                (tabloid (relabel (σ * (q : Equiv.Perm (Fin μ.card))) t₀)) (1 : ℚ) ⊗ₜ[ℚ]
              MonoidAlgebra.single (tabloid (relabel
                ((eCard μ).symm.permCongr (σ * (q : Equiv.Perm (Fin μ.card)))) s₀)) (1 : ℚ)) :=
        fun σ ↦ by
          rw [polytabloid_relabel, polytabloid_eq_sum]
          simp only [map_sum, map_smul, Representation.ofMulAction_single, ← tabloid_relabel,
            relabel_relabel, TensorProduct.sum_tmul, TensorProduct.smul_tmul, Finset.smul_sum]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          have hq_mem : (eCard μ).symm.permCongr (q : Equiv.Perm (Fin μ.card)) ∈ rowSubgroup s₀ :=
            (mem_rowSubgroup_transpose (t := t₀)).mpr (by rw [eCard_permCongr_symm]; exact q.2)
          have hq_fix : tabloid (relabel
              ((eCard μ).symm.permCongr (σ * (q : Equiv.Perm (Fin μ.card)))) s₀) =
              tabloid (relabel ((eCard μ).symm.permCongr σ) s₀) := by
            rw [eCard_symm_mul, tabloid_relabel, tabloid_relabel, mul_smul,
              smul_tabloid_eq_self_iff.mpr hq_mem]
          rw [hq_fix, map_mul, Units.val_mul, Int.cast_mul, TensorProduct.tmul_smul, ← smul_smul]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      have hconst : ∀ q : colSubgroup t₀, (∑ σ : Equiv.Perm (Fin μ.card),
          (Equiv.Perm.sign (σ * (q : Equiv.Perm (Fin μ.card))) : ℚ) •
            (MonoidAlgebra.single
                (tabloid (relabel (σ * (q : Equiv.Perm (Fin μ.card))) t₀)) (1 : ℚ) ⊗ₜ[ℚ]
              MonoidAlgebra.single (tabloid (relabel
                ((eCard μ).symm.permCongr (σ * (q : Equiv.Perm (Fin μ.card)))) s₀)) (1 : ℚ))) =
          detTensor μ := fun q ↦
        Fintype.sum_equiv (Equiv.mulRight (q : Equiv.Perm (Fin μ.card))) _ _ fun _ ↦ rfl
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card,
        ← Nat.cast_smul_eq_nsmul ℚ]
    simp only [u, map_smul, map_sum, TensorProduct.map_tmul, LinearMap.id_apply,
      Submodule.coe_subtype]
    rw [hsum, smul_smul, inv_mul_cancel₀ hcol_ne, one_smul]
  obtain ⟨T, hT⟩ := (Sμ μ).exists_isCompl
  let p₁ : Mμ μ →ₗ[ℚ] Sμ μ := LinearMap.linearProjOfIsCompl T (Sμ μ).subtype
    (Sμ μ).injective_subtype (by simpa [Submodule.range_subtype] using hT)
  have hp₁ : p₁.comp (Sμ μ).subtype = LinearMap.id :=
    LinearMap.ext fun x ↦ LinearMap.linearProjOfIsCompl_apply_left T (Sμ μ).subtype
      (Sμ μ).injective_subtype (by simpa [Submodule.range_subtype] using hT) x
  refine ⟨TensorProduct.map p₁ LinearMap.id v, ?_⟩
  have hcomp : TensorProduct.map ((Sμ μ).subtype.comp p₁) LinearMap.id (detTensor μ) =
      detTensor μ := by
    rw [← hu, ← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_assoc, hp₁]
    simp only [LinearMap.comp_id, hu]
  rw [← hcomp, ← hv, ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
    ← TensorProduct.map_comp]
  simp only [LinearMap.id_comp, LinearMap.comp_id]

private theorem asAlgebraHom_eq_sum_coeff {G V : Type*} [Fintype G] [Monoid G] [AddCommGroup V]
    [Module ℚ V] (ρ : Representation ℚ G V) (x : MonoidAlgebra ℚ G) (v : V) :
    ρ.asAlgebraHom x v = ∑ g : G, x.coeff g • ρ g v := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ =>
    rw [map_add, LinearMap.add_apply, hx₁, hx₂, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun g _ ↦ by rw [MonoidAlgebra.coeff_add]; simp [add_smul]
  | single h r =>
    classical
    rw [Representation.asAlgebraHom_single]
    symm
    refine (Finset.sum_eq_single h (fun g _ hg ↦ ?_)
      (fun hh ↦ absurd (Finset.mem_univ h) hh)).trans ?_
    · rw [MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hg, zero_smul]
    · rw [MonoidAlgebra.coeff_single, Finsupp.single_eq_same, LinearMap.smul_apply]

/-- Contracting the right tensor factor of `detTensor μ` against `polytabloid γ.toTableau` via
`fayersTabloidPairing μ` yields `(μ.card ! / f^μ) • polytabloid γ.toTableau`. -/
theorem lmap_fayersTabloidPairing_detTensor (μ : YoungDiagram) (γ : StandardYoungTableau μ) :
    (TensorProduct.rid ℚ (Mμ μ)).toLinearMap.comp
        ((fayersTabloidPairing μ (polytabloid (R := ℚ) γ.toTableau)).lTensor (Mμ μ))
        (detTensor μ) =
      ((μ.card.factorial : ℚ) / (standardCount μ : ℚ)) • polytabloid (R := ℚ) γ.toTableau := by
  set t₀ : YoungTableau μ := (colSuperstandard μ).toTableau
  set s₀ : YoungTableau μ.transpose := transpose t₀
  set σ₀ : Equiv.Perm (Fin μ.card) := relabelPerm t₀ γ.toTableau
  have hγ : relabel σ₀ t₀ = γ.toTableau := relabel_relabelPerm t₀ γ.toTableau
  rw [detTensor_def, map_sum]
  simp only [map_smul, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
    TensorProduct.rid_tmul, smul_smul]
  have hterm : ∀ σ : Equiv.Perm (Fin μ.card), (Equiv.Perm.sign σ : ℚ) *
      fayersTabloidPairing μ (polytabloid (R := ℚ) γ.toTableau)
        (MonoidAlgebra.single (tabloid (relabel ((eCard μ).symm.permCongr σ) s₀)) (1 : ℚ)) =
      (Equiv.Perm.sign (σ₀⁻¹ * σ) : ℚ) * ∑ q : colSubgroup t₀,
        (signTwist ℚ _ (youngSymmetrizer (R := ℚ) t₀)).coeff
          ((q : Equiv.Perm (Fin μ.card))⁻¹ * (σ₀⁻¹ * σ)) := fun σ ↦ by
    rw [← hγ, polytabloid_relabel]
    have hpair := fayersTabloidPairing_smul_smul μ σ₀ (polytabloid (R := ℚ) t₀)
      (MonoidAlgebra.single
        (tabloid (relabel ((eCard μ).symm.permCongr (σ₀⁻¹ * σ)) s₀)) (1 : ℚ))
    rw [single_tabloid_smul, relabel_relabel, ← eCard_symm_mul, mul_inv_cancel_left] at hpair
    dsimp only [t₀, s₀] at hpair ⊢
    rw [hpair, fayersTabloidPairing_colSuperstandard_polytabloid_single, ← mul_assoc,
      mul_comm (Equiv.Perm.sign σ : ℚ), ← Int.cast_mul, ← Units.val_mul,
      ← Equiv.Perm.sign_inv σ₀, ← map_mul]
  dsimp only [t₀, s₀] at hterm ⊢
  simp_rw [hterm, Finset.mul_sum, Finset.sum_smul]
  rw [← Fintype.sum_equiv (Equiv.mulLeft σ₀)
    (fun τ ↦ ∑ q : colSubgroup t₀, ((Equiv.Perm.sign τ : ℚ) *
      (signTwist ℚ _ (youngSymmetrizer (R := ℚ) (colSuperstandard μ).toTableau)).coeff
        ((q : Equiv.Perm (Fin μ.card))⁻¹ * τ)) •
      MonoidAlgebra.single (tabloid (relabel (σ₀ * τ) (colSuperstandard μ).toTableau)) (1 : ℚ))
    _ fun τ ↦ by simp only [Equiv.coe_mulLeft, inv_mul_cancel_left]; rfl]
  rw [Finset.sum_comm]
  have hcol_sum : ∀ q : colSubgroup t₀, (∑ τ : Equiv.Perm (Fin μ.card),
      ((Equiv.Perm.sign τ : ℚ) *
        (signTwist ℚ _ (youngSymmetrizer (R := ℚ) t₀)).coeff
          ((q : Equiv.Perm (Fin μ.card))⁻¹ * τ)) •
        MonoidAlgebra.single (tabloid (relabel (σ₀ * τ) t₀)) (1 : ℚ)) =
      (Equiv.Perm.sign (q : Equiv.Perm (Fin μ.card)) : ℚ) •
        (permutationModule (R := ℚ) (shapePartition μ)).ρ (σ₀ * q)
          ((permutationModule (R := ℚ) (shapePartition μ)).ρ.asAlgebraHom
            (youngSymmetrizer (R := ℚ) t₀) (MonoidAlgebra.single (tabloid t₀) (1 : ℚ))) :=
    fun q ↦ by
      rw [asAlgebraHom_eq_sum_coeff, map_sum, Finset.smul_sum]
      refine (Fintype.sum_equiv (Equiv.mulLeft (q : Equiv.Perm (Fin μ.card))) _ _ fun h ↦ ?_).symm
      have hcoeff : (Equiv.Perm.sign ((q : Equiv.Perm (Fin μ.card)) * h) : ℚ) *
            (signTwist ℚ _ (youngSymmetrizer (R := ℚ) t₀)).coeff
              ((q : Equiv.Perm (Fin μ.card))⁻¹ * ((q : Equiv.Perm (Fin μ.card)) * h)) =
          (Equiv.Perm.sign (q : Equiv.Perm (Fin μ.card)) : ℚ) *
            (youngSymmetrizer (R := ℚ) t₀).coeff h := by
        rw [inv_mul_cancel_left, coeff_signTwist, map_mul, Units.val_mul, Int.cast_mul, mul_assoc,
          ← mul_assoc (Equiv.Perm.sign h : ℚ), sign_sq_rat, one_mul]
      have hmod : MonoidAlgebra.single
          (tabloid (relabel (σ₀ * ((q : Equiv.Perm (Fin μ.card)) * h)) t₀)) (1 : ℚ) =
          (permutationModule (R := ℚ) (shapePartition μ)).ρ (σ₀ * q)
            ((permutationModule (R := ℚ) (shapePartition μ)).ρ h
              (MonoidAlgebra.single (tabloid t₀) (1 : ℚ))) := by
        rw [single_tabloid_smul, single_tabloid_smul, relabel_relabel, mul_assoc]
      simp only [Equiv.coe_mulLeft]
      rw [hcoeff, hmod, map_smul, smul_smul]
  dsimp only [t₀] at hcol_sum
  simp_rw [hcol_sum, map_mul, mul_apply_eq_comp]
  have hfactor : (∑ q : colSubgroup (colSuperstandard μ).toTableau,
      (Equiv.Perm.sign (q : Equiv.Perm (Fin μ.card)) : ℚ) •
        (permutationModule (R := ℚ) (shapePartition μ)).ρ σ₀
          ((permutationModule (R := ℚ) (shapePartition μ)).ρ (q : Equiv.Perm (Fin μ.card))
            ((permutationModule (R := ℚ) (shapePartition μ)).ρ.asAlgebraHom
              (youngSymmetrizer (R := ℚ) (colSuperstandard μ).toTableau)
              (MonoidAlgebra.single (tabloid (colSuperstandard μ).toTableau) (1 : ℚ))))) =
      (permutationModule (R := ℚ) (shapePartition μ)).ρ σ₀
        (∑ q : colSubgroup (colSuperstandard μ).toTableau,
          (Equiv.Perm.sign (q : Equiv.Perm (Fin μ.card)) : ℚ) •
            (permutationModule (R := ℚ) (shapePartition μ)).ρ (q : Equiv.Perm (Fin μ.card))
              ((permutationModule (R := ℚ) (shapePartition μ)).ρ.asAlgebraHom
                (youngSymmetrizer (R := ℚ) (colSuperstandard μ).toTableau)
                (MonoidAlgebra.single (tabloid (colSuperstandard μ).toTableau) (1 : ℚ)))) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ (map_smul _ _ _).symm
  have hb_act : (∑ q : colSubgroup t₀, (Equiv.Perm.sign (q : Equiv.Perm (Fin μ.card)) : ℚ) •
        (permutationModule (R := ℚ) (shapePartition μ)).ρ (q : Equiv.Perm (Fin μ.card))
          ((permutationModule (R := ℚ) (shapePartition μ)).ρ.asAlgebraHom
            (youngSymmetrizer (R := ℚ) t₀) (MonoidAlgebra.single (tabloid t₀) (1 : ℚ)))) =
      (permutationModule (R := ℚ) (shapePartition μ)).ρ.asAlgebraHom
        (columnAntisymmetrizer (R := ℚ) t₀ * youngSymmetrizer (R := ℚ) t₀)
        (MonoidAlgebra.single (tabloid t₀) (1 : ℚ)) := by
    rw [map_mul, mul_apply_eq_comp, asAlgebraHom_columnAntisymmetrizer_apply]
  have ha_act : (permutationModule (R := ℚ) (shapePartition μ)).ρ.asAlgebraHom
        (rowSymmetrizer (R := ℚ) t₀) (MonoidAlgebra.single (tabloid t₀) (1 : ℚ)) =
      (Nat.card (rowSubgroup t₀) : ℚ) • MonoidAlgebra.single (tabloid t₀) (1 : ℚ) := by
    rw [rowSymmetrizer_def, map_sum, LinearMap.sum_apply]
    have hp : ∀ p : rowSubgroup t₀, (permutationModule (R := ℚ) (shapePartition μ)).ρ.asAlgebraHom
        (MonoidAlgebra.of ℚ (Equiv.Perm (Fin μ.card)) p)
        (MonoidAlgebra.single (tabloid t₀) (1 : ℚ)) = MonoidAlgebra.single (tabloid t₀) (1 : ℚ) :=
      fun p ↦ by
        rw [MonoidAlgebra.of_apply, Representation.asAlgebraHom_single_one,
          Representation.ofMulAction_single, smul_tabloid_eq_self_iff.mpr p.2]
    simp_rw [hp, Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card,
      ← Nat.cast_smul_eq_nsmul ℚ]
  have hrow_ne : (Nat.card (rowSubgroup t₀) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩)
  have hsingle : MonoidAlgebra.single (tabloid t₀) (1 : ℚ) = (Nat.card (rowSubgroup t₀) : ℚ)⁻¹ •
      (permutationModule (R := ℚ) (shapePartition μ)).ρ.asAlgebraHom
        (rowSymmetrizer (R := ℚ) t₀) (MonoidAlgebra.single (tabloid t₀) (1 : ℚ)) := by
    rw [ha_act, smul_smul, inv_mul_cancel₀ hrow_ne, one_smul]
  dsimp only [t₀] at hb_act ha_act hsingle hrow_ne
  have hinner :
      (permutationModule (R := ℚ) (shapePartition μ)).ρ.asAlgebraHom
          (columnAntisymmetrizer (R := ℚ) (colSuperstandard μ).toTableau *
            youngSymmetrizer (R := ℚ) (colSuperstandard μ).toTableau)
          (MonoidAlgebra.single (tabloid (colSuperstandard μ).toTableau) (1 : ℚ)) =
        ((μ.card.factorial : ℚ) / (standardCount μ : ℚ)) •
          polytabloid (R := ℚ) (colSuperstandard μ).toTableau := by
    conv_lhs => arg 2; rw [hsingle]
    rw [map_smul, ← mul_apply_eq_comp, ← map_mul,
      show (columnAntisymmetrizer (R := ℚ) (colSuperstandard μ).toTableau *
            youngSymmetrizer (R := ℚ) (colSuperstandard μ).toTableau) *
          rowSymmetrizer (R := ℚ) (colSuperstandard μ).toTableau =
        (columnAntisymmetrizer (R := ℚ) (colSuperstandard μ).toTableau *
            rowSymmetrizer (R := ℚ) (colSuperstandard μ).toTableau) *
          (columnAntisymmetrizer (R := ℚ) (colSuperstandard μ).toTableau *
            rowSymmetrizer (R := ℚ) (colSuperstandard μ).toTableau) by
        rw [youngSymmetrizer_def]; simp only [mul_assoc],
      colAntisymmetrizer_mul_rowSymmetrizer_sq, map_smul, LinearMap.smul_apply, map_mul,
      mul_apply_eq_comp, ha_act, map_smul, ← polytabloid_def, smul_smul, smul_smul,
      mul_right_comm, inv_mul_cancel₀ hrow_ne, one_mul]
  rw [hfactor, hb_act, hinner, map_smul, ← polytabloid_relabel, hγ]

private noncomputable def spechtContract (μ : YoungDiagram) :
    Sμ μ →ₗ[ℚ] (Sμ μ ⊗[ℚ] Sμt μ) →ₗ[ℚ] Sμ μ where
  toFun v := (TensorProduct.rid ℚ (Sμ μ)).toLinearMap.comp
    (((fayersTabloidPairing μ).compl₁₂ (Sμ μ).subtype (Sμt μ).subtype v).lTensor (Sμ μ))
  map_add' _ _ := TensorProduct.ext' fun _ _ ↦ by simp
  map_smul' _ _ := TensorProduct.ext' fun _ _ ↦ by simp

private theorem spechtContract_tmul (μ : YoungDiagram) (v x : Sμ μ) (y : Sμt μ) :
    spechtContract μ v (x ⊗ₜ[ℚ] y) = fayersTabloidPairing μ (v : Mμ μ) (y : Mμt μ) • x :=
  rfl

private theorem spechtContract_coe_eq (μ : YoungDiagram) (γ : StandardYoungTableau μ)
    (z : Sμ μ ⊗[ℚ] Sμt μ) :
    ((spechtContract μ (standardPolytabloidBasis μ γ) z : Sμ μ) : Mμ μ) =
      ((TensorProduct.rid ℚ (Mμ μ)).toLinearMap.comp
        ((fayersTabloidPairing μ (polytabloid (R := ℚ) γ.toTableau)).lTensor (Mμ μ)))
        (TensorProduct.map (Sμ μ).subtype (Sμt μ).subtype z) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp [spechtContract_tmul, coe_standardPolytabloidBasis]
  | add z₁ z₂ hz₁ hz₂ => rw [map_add, map_add, Submodule.coe_add, hz₁, hz₂, map_add]

private theorem spechtContract_repr_mul (μ : YoungDiagram) (z : Sμ μ ⊗[ℚ] Sμt μ)
    (γ α : StandardYoungTableau μ) :
    ((fayersSignedMatrix μ).map (Int.castRingHom ℚ) *
        (Matrix.of fun α' β' ↦
          ((standardPolytabloidBasis μ).tensorProduct (standardPolytabloidBasis μ.transpose)).repr
            z (α', β'))ᵀ) γ α *
        ((μ.card.factorial : ℚ) / (standardCount μ : ℚ)) =
      (standardPolytabloidBasis μ).repr
        (spechtContract μ (standardPolytabloidBasis μ γ) z) α := by
  let b := standardPolytabloidBasis μ
  let c := standardPolytabloidBasis μ.transpose
  let C : Matrix (StandardYoungTableau μ) (StandardYoungTableau μ.transpose) ℚ :=
    Matrix.of fun α' β' ↦ (b.tensorProduct c).repr z (α', β')
  have hz : z = ∑ α' : StandardYoungTableau μ, ∑ β' : StandardYoungTableau μ.transpose,
      C α' β' • (b α' ⊗ₜ[ℚ] c β') := by
    rw [← (b.tensorProduct c).sum_repr z, Fintype.sum_prod_type]
    simp_rw [Module.Basis.tensorProduct_apply]; rfl
  nth_rewrite 2 [hz]
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ α' β',
      (standardPolytabloidBasis μ).repr
          (spechtContract μ (standardPolytabloidBasis μ γ) (b α' ⊗ₜ[ℚ] c β')) α =
        if α' = α then ((μ.card.factorial : ℚ) / (standardCount μ : ℚ)) *
          (fayersSignedMatrix μ γ β' : ℚ) else 0 := fun α' β' ↦ by
    change (standardPolytabloidBasis μ).repr
        (spechtContract μ (b γ) (b α' ⊗ₜ[ℚ] c β')) α = _
    rw [spechtContract_tmul, coe_standardPolytabloidBasis, coe_standardPolytabloidBasis,
      fayersTabloidPairing_polytabloid, map_smul, Finsupp.smul_apply, smul_eq_mul]
    rw [Module.Basis.repr_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero]
  simp only [hterm, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun β _ ↦ by
    simp only [Matrix.map_apply, eq_intCast, Matrix.transpose_apply, C, Matrix.of_apply]; ring

/-- **Main determinant tensor identity**: `detTensor μ = phiTensor μ`. -/
theorem detTensor_eq_phiTensor (μ : YoungDiagram) : detTensor μ = phiTensor μ := by
  obtain ⟨z, hz⟩ := detTensor_mem_range_tensorProduct_map μ
  let b := standardPolytabloidBasis μ
  let c := standardPolytabloidBasis μ.transpose
  let C : Matrix (StandardYoungTableau μ) (StandardYoungTableau μ.transpose) ℚ :=
    Matrix.of fun α β ↦ (b.tensorProduct c).repr z (α, β)
  have hH_ne : ((μ.card.factorial : ℚ) / (standardCount μ : ℚ)) ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (standardCount_ne_zero _))
  have hmat : (fayersSignedMatrix μ).map (Int.castRingHom ℚ) * Cᵀ = 1 := by
    ext γ α
    have hcon : spechtContract μ (b γ) z =
        ((μ.card.factorial : ℚ) / (standardCount μ : ℚ)) • b γ := by
      apply Subtype.ext
      have h1 := lmap_fayersTabloidPairing_detTensor μ γ
      rw [← hz] at h1
      rw [spechtContract_coe_eq, h1, Submodule.coe_smul, coe_standardPolytabloidBasis]
    have hrep := spechtContract_repr_mul μ z γ α
    rw [hcon, map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.single_apply] at hrep
    have hdiv : ((fayersSignedMatrix μ).map (Int.castRingHom ℚ) * Cᵀ) γ α *
          ((μ.card.factorial : ℚ) / (standardCount μ : ℚ)) =
        (if γ = α then (1 : ℚ) else 0) *
          ((μ.card.factorial : ℚ) / (standardCount μ : ℚ)) := by
      rw [hrep]; split_ifs <;> ring
    exact (mul_right_cancel₀ hH_ne hdiv).trans (by rw [Matrix.one_apply])
  have hC : C = (fayersPhi μ).map (Int.castRingHom ℚ) := fayersPhi_unique_right C hmat
  have hz_exp := congrArg (TensorProduct.map (Sμ μ).subtype (Sμt μ).subtype)
    ((b.tensorProduct c).sum_repr z)
  rw [hz, Fintype.sum_prod_type] at hz_exp
  rw [← hz_exp, phiTensor_def]
  simp only [map_sum, map_smul, Module.Basis.tensorProduct_apply, TensorProduct.map_tmul,
    Submodule.coe_subtype, b, c, coe_standardPolytabloidBasis]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  have hentry := congrFun (congrFun hC α) β
  rw [Matrix.map_apply, eq_intCast] at hentry
  rw [← hentry]; rfl

private theorem spechtContract_smul_left (μ : YoungDiagram) (g : Equiv.Perm (Fin μ.card))
    (v : Sμ μ) (z : Sμ μ ⊗[ℚ] Sμt μ) :
    spechtContract μ ((spechtSubrepresentation (R := ℚ) μ).toRepresentation g v) z =
      (Equiv.Perm.sign g : ℚ) • spechtContract μ v (TensorProduct.map LinearMap.id
        ((spechtSubrepresentation (R := ℚ) μ.transpose).toRepresentation
          ((eCard μ).symm.permCongr g⁻¹)) z) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    rw [spechtContract_tmul, TensorProduct.map_tmul, LinearMap.id_apply, spechtContract_tmul,
      smul_smul]
    congr 1
    have hpair := fayersTabloidPairing_smul_smul μ g (v : Mμ μ)
      ((permutationModule (R := ℚ) (shapePartition μ.transpose)).ρ
        ((eCard μ).symm.permCongr g⁻¹) (y : Mμt μ))
    have hcomp : (permutationModule (R := ℚ) (shapePartition μ.transpose)).ρ
        ((eCard μ).symm.permCongr g)
        ((permutationModule (R := ℚ) (shapePartition μ.transpose)).ρ
          ((eCard μ).symm.permCongr g⁻¹) (y : Mμt μ)) = (y : Mμt μ) := by
      rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul, ← Equiv.permCongr_mul,
        mul_inv_cancel, Equiv.Perm.one_def, Equiv.permCongr_refl, ← Equiv.Perm.one_def, map_one,
        one_apply_eq_self]
    rwa [hcomp] at hpair
  | add z₁ z₂ hz₁ hz₂ => simp only [map_add, smul_add, hz₁, hz₂]

private theorem smul_spechtContract (μ : YoungDiagram) (g : Equiv.Perm (Fin μ.card))
    (v : Sμ μ) (z : Sμ μ ⊗[ℚ] Sμt μ) :
    (spechtSubrepresentation (R := ℚ) μ).toRepresentation g (spechtContract μ v z) =
      spechtContract μ v
        (TensorProduct.map ((spechtSubrepresentation (R := ℚ) μ).toRepresentation g)
          LinearMap.id z) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    rw [spechtContract_tmul, map_smul, TensorProduct.map_tmul, LinearMap.id_apply,
      spechtContract_tmul]
  | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]

private theorem spechtContract_injective_right (μ : YoungDiagram) (z : Sμ μ ⊗[ℚ] Sμt μ)
    (hz : ∀ v : Sμ μ, spechtContract μ v z = 0) : z = 0 := by
  let bc := (standardPolytabloidBasis μ).tensorProduct (standardPolytabloidBasis μ.transpose)
  let C : Matrix (StandardYoungTableau μ) (StandardYoungTableau μ.transpose) ℚ :=
    Matrix.of fun α β ↦ bc.repr z (α, β)
  have hH_ne : ((μ.card.factorial : ℚ) / (standardCount μ : ℚ)) ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (standardCount_ne_zero _))
  have hmat : (fayersSignedMatrix μ).map (Int.castRingHom ℚ) * Cᵀ = 0 := by
    ext γ α
    have hrep := spechtContract_repr_mul μ z γ α
    rw [hz (standardPolytabloidBasis μ γ), map_zero, Finsupp.zero_apply] at hrep
    exact (mul_eq_zero.mp hrep).resolve_right hH_ne
  have hleft : ((fayersPhi μ).map (Int.castRingHom ℚ))ᵀ *
      (fayersSignedMatrix μ).map (Int.castRingHom ℚ) = 1 := by
    rw [show ((fayersPhi μ).map (Int.castRingHom ℚ))ᵀ = ((fayersPhi μ)ᵀ).map (Int.castRingHom ℚ)
        from rfl, ← Matrix.map_mul, fayersPhi_transpose_mul_fayersSignedMatrix,
      Matrix.map_one _ (map_zero _) (map_one _)]
  have hCt : Cᵀ = 0 := by
    rw [← Matrix.one_mul Cᵀ, ← hleft, Matrix.mul_assoc, hmat, Matrix.mul_zero]
  have hC : C = 0 := by simpa using congrArg Matrix.transpose hCt
  rw [← bc.sum_repr z, Fintype.sum_prod_type]
  exact Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun β _ ↦ by
    rw [show bc.repr z (α, β) = 0 from congrFun (congrFun hC α) β, zero_smul]

private noncomputable def spechtIntertwinerOfAlt (μ : YoungDiagram) (z : Sμ μ ⊗[ℚ] Sμt μ)
    (halt : ∀ g : Equiv.Perm (Fin μ.card),
      TensorProduct.map
          ((spechtSubrepresentation (R := ℚ) μ).toRepresentation g)
          ((spechtSubrepresentation (R := ℚ) μ.transpose).toRepresentation
            ((eCard μ).symm.permCongr g)) z =
        (Equiv.Perm.sign g : ℚ) • z) :
    Representation.IntertwiningMap
      (spechtSubrepresentation (R := ℚ) μ).toRepresentation
      (spechtSubrepresentation (R := ℚ) μ).toRepresentation where
  toLinearMap :=
    { toFun := fun v ↦ spechtContract μ v z
      map_add' := fun _ _ ↦ by simp only [map_add, LinearMap.add_apply]
      map_smul' := fun _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply] }
  isIntertwining' g := by
    ext v
    simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
    have h1 := congrArg (TensorProduct.map
      ((spechtSubrepresentation (R := ℚ) μ).toRepresentation g) LinearMap.id) (halt g⁻¹)
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.id_comp,
      ← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel, map_one, Module.End.one_eq_id,
      map_smul, Equiv.Perm.sign_inv] at h1
    rw [spechtContract_smul_left, h1, map_smul, smul_smul, sign_sq_rat, one_smul,
      ← smul_spechtContract]

/-- **Schur-lemma proportionality for `rhoTensor`**:
`rhoTensor μ α β = ((μ.card ! / f^μ) * (ℰ F ℰ)_{α, β}) • detTensor μ`. -/
theorem rhoTensor_eq_smul_detTensor (μ : YoungDiagram) (α : StandardYoungTableau μ)
    (β : StandardYoungTableau μ.transpose) :
    rhoTensor μ α β =
      (((μ.card.factorial : ℚ) / (standardCount μ : ℚ)) * (fayersSignedMatrix μ α β : ℚ)) •
        detTensor μ := by
  obtain ⟨zdet, hzdet⟩ := detTensor_mem_range_tensorProduct_map μ
  let zrho : Sμ μ ⊗[ℚ] Sμt μ :=
    ∑ σ : Equiv.Perm (Fin μ.card), (Equiv.Perm.sign σ : ℚ) •
      (⟨polytabloid (R := ℚ) (relabel σ α.toTableau), polytabloid_mem_spechtSubrepresentation _⟩
        ⊗ₜ[ℚ]
        ⟨polytabloid (R := ℚ) (relabel ((eCard μ).symm.permCongr σ) β.toTableau),
          polytabloid_mem_spechtSubrepresentation _⟩)
  have hzrho : TensorProduct.map (Sμ μ).subtype (Sμt μ).subtype zrho = rhoTensor μ α β := by
    simp only [zrho, rhoTensor_def, map_sum, map_smul, TensorProduct.map_tmul,
      Submodule.coe_subtype]
  have halt_rho : ∀ g : Equiv.Perm (Fin μ.card),
      TensorProduct.map
          ((spechtSubrepresentation (R := ℚ) μ).toRepresentation g)
          ((spechtSubrepresentation (R := ℚ) μ.transpose).toRepresentation
            ((eCard μ).symm.permCongr g)) zrho =
        (Equiv.Perm.sign g : ℚ) • zrho := fun g ↦ by
    simp only [zrho, map_sum, map_smul, TensorProduct.map_tmul]
    refine (Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun σ ↦ ?_).trans (Finset.smul_sum).symm
    have hsign : (Equiv.Perm.sign g : ℚ) * (Equiv.Perm.sign (g * σ) : ℚ) =
        (Equiv.Perm.sign σ : ℚ) := by
      rw [map_mul, Units.val_mul, Int.cast_mul, ← mul_assoc, sign_sq_rat, one_mul]
    have h1 : (spechtSubrepresentation (R := ℚ) μ).toRepresentation g
          ⟨polytabloid (R := ℚ) (relabel σ α.toTableau),
            polytabloid_mem_spechtSubrepresentation _⟩ =
        ⟨polytabloid (R := ℚ) (relabel (g * σ) α.toTableau),
          polytabloid_mem_spechtSubrepresentation _⟩ := Subtype.ext <| by
      change (permutationModule (R := ℚ) (shapePartition μ)).ρ g
          (polytabloid (R := ℚ) (relabel σ α.toTableau)) = _
      rw [← polytabloid_relabel, relabel_relabel]
    have h2 : (spechtSubrepresentation (R := ℚ) μ.transpose).toRepresentation
          ((eCard μ).symm.permCongr g)
          ⟨polytabloid (R := ℚ) (relabel ((eCard μ).symm.permCongr σ) β.toTableau),
            polytabloid_mem_spechtSubrepresentation _⟩ =
        ⟨polytabloid (R := ℚ) (relabel ((eCard μ).symm.permCongr (g * σ)) β.toTableau),
          polytabloid_mem_spechtSubrepresentation _⟩ := Subtype.ext <| by
      change (permutationModule (R := ℚ) (shapePartition μ.transpose)).ρ
          ((eCard μ).symm.permCongr g)
          (polytabloid (R := ℚ) (relabel ((eCard μ).symm.permCongr σ) β.toTableau)) = _
      rw [← polytabloid_relabel, relabel_relabel, ← eCard_symm_mul]
    rw [Equiv.coe_mulLeft, h1, h2, smul_smul, hsign]
  obtain ⟨κ, hκ⟩ :=
    (TauCeti.algebraMap_intertwiningMap_spechtSubrepresentation_bijective μ).surjective
      (spechtIntertwinerOfAlt μ zrho halt_rho)
  set H : ℚ := (μ.card.factorial : ℚ) / (standardCount μ : ℚ)
  have hH_ne : H ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    (Nat.cast_ne_zero.mpr (standardCount_ne_zero _))
  have hdet_act : ∀ v : Sμ μ, spechtContract μ v zdet = H • v := fun v ↦ by
    have hv : v ∈ Submodule.span ℚ (Set.range (standardPolytabloidBasis μ)) := by
      rw [(standardPolytabloidBasis μ).span_eq]; trivial
    refine Submodule.span_induction (fun _ ⟨γ, hγ⟩ ↦ ?_) (by simp)
      (fun x y _ _ hx hy ↦ by rw [map_add, LinearMap.add_apply, hx, hy, smul_add])
      (fun r x _ hx ↦ by rw [map_smul, LinearMap.smul_apply, hx, smul_comm]) hv
    subst hγ
    apply Subtype.ext
    have hcon := lmap_fayersTabloidPairing_detTensor μ γ
    rw [← hzdet] at hcon
    rw [spechtContract_coe_eq, hcon, Submodule.coe_smul, coe_standardPolytabloidBasis]
  have hz_eq : zrho = (κ / H) • zdet := by
    refine sub_eq_zero.mp (spechtContract_injective_right μ _ fun v ↦ ?_)
    have hrho_v : spechtContract μ v zrho = κ • v := by
      have hκv := congrArg (fun F ↦ F v) hκ.symm
      rw [Representation.IntertwiningMap.algebraMap_apply,
        Representation.IntertwiningMap.smul_apply, Representation.IntertwiningMap.coe_one,
        id_eq] at hκv
      exact hκv
    rw [map_sub, map_smul, hrho_v, hdet_act, smul_smul, div_mul_cancel₀ _ hH_ne, sub_self]
  have hM_eq : rhoTensor μ α β = (κ / H) • detTensor μ := by
    rw [← hzrho, ← hzdet, hz_eq, map_smul]
  let evalPair : (Mμ μ ⊗[ℚ] Mμt μ) →ₗ[ℚ] ℚ := TensorProduct.lift (fayersTabloidPairing μ)
  have h1 : tabloidFayersNum (colSuperstandard μ).toTableau
      (transpose (colSuperstandard μ).toTableau) = 1 := by
    have hnot : ¬ RowMeetsColumnTwice (colSuperstandard μ).toTableau
        (untransposeTableau (transpose (colSuperstandard μ).toTableau)) := by
      rw [untransposeTableau_transpose]; exact not_rowMeetsColumnTwice_self _
    rw [tabloidFayersNum_eq_fayersSign hnot,
      ← eq_tabloidFayersTableau _ _ hnot (fun _ ↦ rfl)
        fun _ ↦ by rw [untransposeTableau_transpose],
      fayersSign_colSuperstandard, Units.val_one, Int.cast_one]
  have heval_det : evalPair (detTensor μ) = (μ.card.factorial : ℚ) := by
    rw [detTensor_def, map_sum]
    have hterm : ∀ σ : Equiv.Perm (Fin μ.card), evalPair ((Equiv.Perm.sign σ : ℚ) •
        (MonoidAlgebra.single (tabloid (relabel σ (colSuperstandard μ).toTableau)) (1 : ℚ) ⊗ₜ[ℚ]
          MonoidAlgebra.single (tabloid (relabel ((eCard μ).symm.permCongr σ)
            (transpose (colSuperstandard μ).toTableau))) (1 : ℚ))) = 1 := fun σ ↦ by
      rw [map_smul, TensorProduct.lift.tmul, smul_eq_mul, fayersTabloidPairing_single_single,
        tabloidFayersNum_relabel, h1, mul_one, sign_sq_rat]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  have heval_rho : evalPair (rhoTensor μ α β) =
      (μ.card.factorial : ℚ) * (H * (fayersSignedMatrix μ α β : ℚ)) := by
    rw [rhoTensor_def, map_sum]
    have hterm : ∀ σ : Equiv.Perm (Fin μ.card), evalPair ((Equiv.Perm.sign σ : ℚ) •
        (polytabloid (R := ℚ) (relabel σ α.toTableau) ⊗ₜ[ℚ]
          polytabloid (R := ℚ) (relabel ((eCard μ).symm.permCongr σ) β.toTableau))) =
        H * (fayersSignedMatrix μ α β : ℚ) := fun σ ↦ by
      rw [map_smul, TensorProduct.lift.tmul, smul_eq_mul, polytabloid_relabel,
        polytabloid_relabel, fayersTabloidPairing_smul_smul, fayersTabloidPairing_polytabloid,
        ← mul_assoc, sign_sq_rat, one_mul]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
  have heval := congrArg evalPair hM_eq
  rw [map_smul, smul_eq_mul, heval_det, heval_rho] at heval
  have hc : κ / H = H * (fayersSignedMatrix μ α β : ℚ) :=
    mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) (by rw [mul_comm, heval])
  rwa [hc] at hM_eq

end Papers.arxiv_2604_20390
