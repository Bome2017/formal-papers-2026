module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Yesypenko, "Quasi-Optimal Randomized
   Recovery of $\mathcal{H}^2$ Matrices", arXiv:2610.04574, https://arxiv.org/abs/2610.04574.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_2610_04574.Multilevel
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Multilevel Interaction Equivalence and Cross-Level Orthogonality

Algebraic regrouping and Frobenius orthogonality of multilevel $\mathcal{H}^2$ approximations in
Lean with standard axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. Equivalence between the multilevel telescoping decomposition and the conventional adaptive
   interaction-list representation (`interactionForm_eq_telescopingForm`,
   `assembledH2_exact_eq_interactionForm`) without requiring nestedness or orthogonality on the
   fixed box bases (`GeneralBoxBases`).
2. Cross-level Frobenius orthogonality of the terminal component, exact level differences,
   arbitrary zero-`SS` retained/recovered contributions, and levelwise recovery errors
   (`inner_levelApprox_levelDiff_eq_zero`, `pairwise_orthogonal_levelDiff`,
   `pairwise_orthogonal_levelZeroSSMatrix`, `frobenius_norm_sq_sub_assembledH2`).

## Main declarations

* `Papers.arxiv_2610_04574.LevelNear.interactionMask`,
  `Papers.arxiv_2610_04574.GeneralBoxBases.interactionForm_eq_telescopingForm`,
  `Papers.arxiv_2610_04574.NestedBases.assembledH2_exact_eq_interactionForm`:
  interaction-list masks and algebraic equivalence of telescoping and conventional forms.
* `Papers.arxiv_2610_04574.NestedBases.inner_levelApprox_levelDiff_eq_zero`,
  `Papers.arxiv_2610_04574.NestedBases.pairwise_orthogonal_levelDiff`,
  `Papers.arxiv_2610_04574.NestedBases.pairwise_orthogonal_levelZeroSSMatrix`,
  `Papers.arxiv_2610_04574.NestedBases.frobenius_norm_sq_sub_assembledH2`:
  cross-level Frobenius orthogonality and Pythagorean error decompositions.

## Source correspondence

Corresponds to `main_flat.tex`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2610_04574

section InteractionEquivalence

variable {Box : Type*} [Fintype Box] [DecidableEq Box]

namespace LevelNear

variable {T : AdaptiveTree Box} (N : LevelNear T) (PhysIdx : T.Leaf → Type*)
  [∀ lf, Fintype (PhysIdx lf)]

theorem physNearMask_antitone (hNest : N.IsNestedNear) {ℓ₁ ℓ₂ : ℕ}
    (h1 : N.ℓ₀ ≤ ℓ₁) (h12 : ℓ₁ ≤ ℓ₂) (h2 : ℓ₂ ≤ T.L) :
    N.physNearMask PhysIdx ℓ₂ ⊆ N.physNearMask PhysIdx ℓ₁ := by
  induction h12 with
  | refl => exact Finset.Subset.rfl
  | @step m hm ih =>
    have h1m : ℓ₁ ≤ m := hm
    exact (N.physNearMask_subset_of_isNestedNear hNest (by omega) h2).trans (ih (by omega))

section InteractionMask

variable [∀ lf, DecidableEq (PhysIdx lf)]

/-- Disjoint level-`ℓ` interaction-list mask on physical matrix entries. -/
def interactionMask (ℓ : ℕ) : Finset (T.TotalPhysIdx PhysIdx × T.TotalPhysIdx PhysIdx) :=
  if ℓ = N.ℓ₀ then (N.physNearMask PhysIdx N.ℓ₀)ᶜ
  else N.physNearMask PhysIdx (ℓ - 1) \ N.physNearMask PhysIdx ℓ

theorem interactionMask_disjoint_physNearMask (ℓ : ℕ) :
    Disjoint (N.interactionMask PhysIdx ℓ) (N.physNearMask PhysIdx ℓ) := by
  rw [interactionMask]; split_ifs with h
  · subst h; exact disjoint_compl_left
  · exact Finset.sdiff_disjoint

theorem interactionMask_pairwiseDisjoint (hNest : N.IsNestedNear) :
    (Finset.Ico N.ℓ₀ (T.L + 1) : Set ℕ).PairwiseDisjoint (N.interactionMask PhysIdx) := by
  have hlt : ∀ {a b}, a ∈ Finset.Ico N.ℓ₀ (T.L + 1) → b ∈ Finset.Ico N.ℓ₀ (T.L + 1) →
      a < b → Disjoint (N.interactionMask PhysIdx a) (N.interactionMask PhysIdx b) := by
    intro a b ha hb hab
    rw [Finset.mem_Ico] at ha hb
    have hsub : N.interactionMask PhysIdx b ⊆ N.physNearMask PhysIdx a := by
      rw [interactionMask, ite_eq_right_iff.mpr (by omega)]
      exact Finset.sdiff_subset.trans
        (N.physNearMask_antitone PhysIdx hNest ha.1 (by omega) (by omega))
    exact (N.interactionMask_disjoint_physNearMask PhysIdx a).mono_right hsub
  intro a ha b hb hne
  rcases lt_trichotomy a b with h | rfl | h
  · exact hlt ha hb h
  · exact (hne rfl).elim
  · exact (hlt hb ha h).symm

theorem interactionMask_disjoint_nearL (hNest : N.IsNestedNear) {ℓ : ℕ}
    (hℓ : ℓ ∈ Finset.Ico N.ℓ₀ (T.L + 1)) :
    Disjoint (N.interactionMask PhysIdx ℓ) (N.physNearMask PhysIdx T.L) := by
  rw [Finset.mem_Ico] at hℓ
  exact (N.interactionMask_disjoint_physNearMask PhysIdx ℓ).mono_right
    (N.physNearMask_antitone PhysIdx hNest hℓ.1 (by omega) le_rfl)

theorem interactionMask_biUnion_union_nearL (hNest : N.IsNestedNear) :
    (Finset.Ico N.ℓ₀ (T.L + 1)).biUnion (N.interactionMask PhysIdx) ∪
      N.physNearMask PhysIdx T.L = Finset.univ := by
  suffices ∀ m, N.ℓ₀ ≤ m → m ≤ T.L →
      (Finset.Ico N.ℓ₀ (m + 1)).biUnion (N.interactionMask PhysIdx) ∪
        N.physNearMask PhysIdx m = Finset.univ from
    this T.L N.ℓ₀_le le_rfl
  intro m hm₀ hmL
  induction hm₀ with
  | refl => simp [interactionMask]
  | @step k hk ih =>
    have hhk : N.ℓ₀ ≤ k := hk
    have hstep : N.interactionMask PhysIdx (k + 1) ∪ N.physNearMask PhysIdx (k + 1) =
        N.physNearMask PhysIdx k := by
      rw [interactionMask, ite_eq_right_iff.mpr (by omega)]
      simp only [Nat.add_sub_cancel]
      exact Finset.sdiff_union_of_subset
        (N.physNearMask_subset_of_isNestedNear hNest (by omega) hmL)
    ext x
    have hih := Finset.ext_iff.mp (ih (by omega)) x
    have hs := Finset.ext_iff.mp hstep x
    rw [← Finset.insert_Ico_right_eq_Ico_add_one (by omega), Finset.biUnion_insert]
    simp only [Finset.mem_union, Finset.mem_univ, iff_true] at hih hs ⊢
    rcases hih with h1 | h2
    · exact Or.inl (Or.inr h1)
    · rcases hs.mpr h2 with h3 | h4
      · exact Or.inl (Or.inl h3)
      · exact Or.inr h4

theorem mask_telescope_sum {α : Type*} [AddCommGroup α] (hNest : N.IsNestedNear)
    (W : ℕ → Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) α)
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) α)
    (hWL : W (T.L + 1) = A) :
    ∑ ℓ ∈ Finset.Ico N.ℓ₀ (T.L + 1), maskMatrix (N.interactionMask PhysIdx ℓ) (W ℓ) +
        maskMatrix (N.physNearMask PhysIdx T.L) A =
      W N.ℓ₀ + ∑ ℓ ∈ Finset.Ico N.ℓ₀ (T.L + 1),
        maskMatrix (N.physNearMask PhysIdx ℓ) (W (ℓ + 1) - W ℓ) := by
  rw [← hWL]
  suffices ∀ m, N.ℓ₀ ≤ m → m ≤ T.L →
      ∑ ℓ ∈ Finset.Ico N.ℓ₀ (m + 1), maskMatrix (N.interactionMask PhysIdx ℓ) (W ℓ) +
          maskMatrix (N.physNearMask PhysIdx m) (W (m + 1)) =
        W N.ℓ₀ + ∑ ℓ ∈ Finset.Ico N.ℓ₀ (m + 1),
          maskMatrix (N.physNearMask PhysIdx ℓ) (W (ℓ + 1) - W ℓ) from
    this T.L N.ℓ₀_le le_rfl
  intro m hm₀ hmL
  induction hm₀ with
  | refl =>
    simp only [Nat.Ico_succ_singleton, Finset.sum_singleton, interactionMask, ↓reduceIte,
      maskMatrix_compl, maskMatrix_sub]; abel
  | @step k hk ih =>
    have hhk : N.ℓ₀ ≤ k := hk
    have hsub := N.physNearMask_subset_of_isNestedNear (PhysIdx := PhysIdx) hNest (by omega) hmL
    have him : maskMatrix (N.interactionMask PhysIdx (k + 1)) (W (k + 1)) =
        maskMatrix (N.physNearMask PhysIdx k) (W (k + 1)) -
          maskMatrix (N.physNearMask PhysIdx (k + 1)) (W (k + 1)) := by
      rw [interactionMask, ite_eq_right_iff.mpr (by omega)]
      simp only [Nat.add_sub_cancel]; exact maskMatrix_sdiff hsub (W (k + 1))
    rw [Finset.sum_Ico_succ_top (f := fun ℓ ↦ maskMatrix (N.interactionMask PhysIdx ℓ) (W ℓ))
        (by omega : N.ℓ₀ ≤ k + 1),
      Finset.sum_Ico_succ_top
        (f := fun ℓ ↦ maskMatrix (N.physNearMask PhysIdx ℓ) (W (ℓ + 1) - W ℓ))
        (by omega : N.ℓ₀ ≤ k + 1)]
    rw [him, maskMatrix_sub]
    simp only [Nat.succ_eq_add_one]
    calc
      _ = (∑ ℓ ∈ Finset.Ico N.ℓ₀ (k + 1), maskMatrix (N.interactionMask PhysIdx ℓ) (W ℓ) +
            maskMatrix (N.physNearMask PhysIdx k) (W (k + 1))) +
          (maskMatrix (N.physNearMask PhysIdx (k + 1)) (W (k + 1 + 1)) -
            maskMatrix (N.physNearMask PhysIdx (k + 1)) (W (k + 1))) := by abel
      _ = _ := by rw [ih (by omega)]; abel

end InteractionMask

end LevelNear

/-- General (possibly non-nested) levelwise physical box bases `U`, `V`. -/
structure GeneralBoxBases (T : AdaptiveTree Box) (PhysIdx : T.Leaf → Type*)
    (k : Box → ℕ) (𝕜 : Type*) where
  /-- Outgoing box basis for box `b`. -/
  U : ∀ b : Box, Matrix (T.BoxPhysIdx PhysIdx b) (Fin (k b)) 𝕜
  /-- Incoming box basis for box `b`. -/
  V : ∀ b : Box, Matrix (T.BoxPhysIdx PhysIdx b) (Fin (k b)) 𝕜

namespace GeneralBoxBases

variable {T : AdaptiveTree Box} {PhysIdx : T.Leaf → Type*}
  [∀ lf, Fintype (PhysIdx lf)] [∀ lf, DecidableEq (PhysIdx lf)]
  {k : Box → ℕ} {𝕜 : Type*} [RCLike 𝕜]
  (G : GeneralBoxBases T PhysIdx k 𝕜)

/-- Surviving physical basis factor for partition box `τ` at level `ℓ`, using `G.U τ` on
`T.levelBoxes ℓ` and physical identity on coarser leaf boxes. -/
abbrev GenSurvIdx (T : AdaptiveTree Box) (PhysIdx : T.Leaf → Type*) (k : Box → ℕ) (ℓ : ℕ) :
    Type _ :=
  Σ τ : T.partitionBoxes ℓ, BoxSurvIdx (T.levelBoxes ℓ) (T.BoxPhysIdx PhysIdx) k τ.1

/-- Boxwise outgoing basis block at level `ℓ` for partition box `τ`. -/
def boxGenBasisU (ℓ : ℕ) (τ : Box) :
    Matrix (T.BoxPhysIdx PhysIdx τ)
      (BoxSurvIdx (T.levelBoxes ℓ) (T.BoxPhysIdx PhysIdx) k τ) 𝕜 :=
  if h : τ ∈ T.levelBoxes ℓ then (G.U τ).submatrix id (BoxSurvIdx.compressedEquiv h)
  else (1 : Matrix (T.BoxPhysIdx PhysIdx τ) (T.BoxPhysIdx PhysIdx τ) 𝕜).submatrix id
    (BoxSurvIdx.uncompressedEquiv h)

/-- Boxwise incoming basis block at level `ℓ` for partition box `τ`. -/
def boxGenBasisV (ℓ : ℕ) (τ : Box) :
    Matrix (T.BoxPhysIdx PhysIdx τ)
      (BoxSurvIdx (T.levelBoxes ℓ) (T.BoxPhysIdx PhysIdx) k τ) 𝕜 :=
  if h : τ ∈ T.levelBoxes ℓ then (G.V τ).submatrix id (BoxSurvIdx.compressedEquiv h)
  else (1 : Matrix (T.BoxPhysIdx PhysIdx τ) (T.BoxPhysIdx PhysIdx τ) 𝕜).submatrix id
    (BoxSurvIdx.uncompressedEquiv h)

/-- Global physical-to-surviving outgoing basis map at level `ℓ`. -/
def genBasisU (ℓ : ℕ) : Matrix (T.TotalPhysIdx PhysIdx) (GenSurvIdx T PhysIdx k ℓ) 𝕜 :=
  (Matrix.blockDiagonal' fun τ : T.partitionBoxes ℓ ↦ G.boxGenBasisU ℓ τ.1).submatrix
    (T.levelPhysEquiv PhysIdx ℓ).symm id

/-- Global physical-to-surviving incoming basis map at level `ℓ`. -/
def genBasisV (ℓ : ℕ) : Matrix (T.TotalPhysIdx PhysIdx) (GenSurvIdx T PhysIdx k ℓ) 𝕜 :=
  (Matrix.blockDiagonal' fun τ : T.partitionBoxes ℓ ↦ G.boxGenBasisV ℓ τ.1).submatrix
    (T.levelPhysEquiv PhysIdx ℓ).symm id

/-- Level-`ℓ` compressed approximation `W_ℓ` for general box bases. -/
def genLevelApprox (ℓ : ℕ) (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) :
    Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜 :=
  if ℓ ≤ T.L then
    G.genBasisU ℓ * ((G.genBasisU ℓ)ᴴ * A * G.genBasisV ℓ) * (G.genBasisV ℓ)ᴴ
  else A

@[simp] theorem genLevelApprox_of_le {ℓ : ℕ} (hℓ : ℓ ≤ T.L)
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) :
    G.genLevelApprox ℓ A =
      G.genBasisU ℓ * ((G.genBasisU ℓ)ᴴ * A * G.genBasisV ℓ) * (G.genBasisV ℓ)ᴴ := by
  rw [genLevelApprox, ite_eq_left_iff.mpr fun hn ↦ (hn hℓ).elim]

@[simp] theorem genLevelApprox_succ_L
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) :
    G.genLevelApprox (T.L + 1) A = A := by
  rw [genLevelApprox]; split_ifs with h <;> [omega; rfl]

/-- Successive level difference `D_ℓ = W_{ℓ+1} - W_ℓ` for general box bases. -/
def genLevelDiff (ℓ : ℕ) (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) :
    Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜 :=
  G.genLevelApprox (ℓ + 1) A - G.genLevelApprox ℓ A

theorem boxSubblock_genLevelApprox {ℓ : ℕ} (hℓ : ℓ ≤ T.L) {τ σ : Box}
    (hτ : τ ∈ T.partitionBoxes ℓ) (hσ : σ ∈ T.partitionBoxes ℓ)
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) :
    boxSubblock (G.genLevelApprox ℓ A) τ σ =
      G.boxGenBasisU ℓ τ * ((G.boxGenBasisU ℓ τ)ᴴ * boxSubblock A τ σ * G.boxGenBasisV ℓ σ) *
        (G.boxGenBasisV ℓ σ)ᴴ := by
  rw [G.genLevelApprox_of_le hℓ, genBasisU, genBasisV,
    boxSubblock_level_blockDiagonal' _ _ _ hτ hσ, levelInner_blockDiagonal'_submatrix]

theorem genLevelApprox_coarserLeaves_eq {ℓ : ℕ} (hℓ : ℓ ≤ T.L) {τ σ : Box}
    (hτ : τ ∈ T.partitionBoxes ℓ \ T.levelBoxes ℓ)
    (hσ : σ ∈ T.partitionBoxes ℓ \ T.levelBoxes ℓ)
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) :
    boxSubblock (G.genLevelApprox ℓ A) τ σ = boxSubblock A τ σ := by
  have hτp := (Finset.mem_sdiff.mp hτ).1
  have hτnm := (Finset.mem_sdiff.mp hτ).2
  have hσp := (Finset.mem_sdiff.mp hσ).1
  have hσnm := (Finset.mem_sdiff.mp hσ).2
  rw [G.boxSubblock_genLevelApprox hℓ hτp hσp]
  have hU1 : G.boxGenBasisU ℓ τ * (G.boxGenBasisU ℓ τ)ᴴ = 1 := by
    simp only [boxGenBasisU, hτnm, ↓reduceDIte]
    exact ((isUnitaryMatrix_one _).submatrix_equiv (Equiv.refl _) _).2
  have hV1 : G.boxGenBasisV ℓ σ * (G.boxGenBasisV ℓ σ)ᴴ = 1 := by
    simp only [boxGenBasisV, hσnm, ↓reduceDIte]
    exact ((isUnitaryMatrix_one _).submatrix_equiv (Equiv.refl _) _).2
  calc
    _ = (G.boxGenBasisU ℓ τ * (G.boxGenBasisU ℓ τ)ᴴ) * boxSubblock A τ σ *
          (G.boxGenBasisV ℓ σ * (G.boxGenBasisV ℓ σ)ᴴ) := by simp only [Matrix.mul_assoc]
    _ = boxSubblock A τ σ := by rw [hU1, hV1, Matrix.one_mul, Matrix.mul_one]

theorem genLevelDiff_coarserLeaves_eq_zero {ℓ : ℕ} {τ σ : Box}
    (hτ : τ ∈ T.partitionBoxes ℓ \ T.levelBoxes ℓ)
    (hσ : σ ∈ T.partitionBoxes ℓ \ T.levelBoxes ℓ)
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) :
    boxSubblock (G.genLevelDiff ℓ A) τ σ = 0 := by
  have hLeafτ := T.mem_sdiff_levelBoxes_iff.mp hτ
  have hLeafσ := T.mem_sdiff_levelBoxes_iff.mp hσ
  by_cases hℓ : ℓ ≤ T.L
  · have h1 : boxSubblock (G.genLevelApprox (ℓ + 1) A) τ σ = boxSubblock A τ σ := by
      rcases eq_or_lt_of_le hℓ with rfl | hlt
      · rw [G.genLevelApprox_succ_L]
      · have hτ' := T.mem_sdiff_levelBoxes_iff.mpr ⟨hLeafτ.1, Nat.lt_succ_of_lt hLeafτ.2⟩
        have hσ' := T.mem_sdiff_levelBoxes_iff.mpr ⟨hLeafσ.1, Nat.lt_succ_of_lt hLeafσ.2⟩
        exact G.genLevelApprox_coarserLeaves_eq (by omega) hτ' hσ' A
    rw [genLevelDiff, boxSubblock_sub, h1, G.genLevelApprox_coarserLeaves_eq hℓ hτ hσ A, sub_self]
  · have h1 : G.genLevelApprox (ℓ + 1) A = A := by
      simp [genLevelApprox, show ¬ ℓ + 1 ≤ T.L by omega]
    have h2 : G.genLevelApprox ℓ A = A := by simp [genLevelApprox, hℓ]
    rw [genLevelDiff, h1, h2, sub_self]; ext; rfl

/-- Telescoping form of the adaptive hierarchical approximation. -/
def telescopingForm (N : LevelNear T)
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) :
    Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜 :=
  G.genLevelApprox N.ℓ₀ A +
    ∑ ℓ ∈ Finset.Ico N.ℓ₀ (T.L + 1),
      maskMatrix (N.physNearMask PhysIdx ℓ) (G.genLevelDiff ℓ A)

/-- Conventional interaction-list form of the adaptive hierarchical approximation. -/
def interactionForm (N : LevelNear T)
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) :
    Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜 :=
  ∑ ℓ ∈ Finset.Ico N.ℓ₀ (T.L + 1),
      maskMatrix (N.interactionMask PhysIdx ℓ) (G.genLevelApprox ℓ A) +
    maskMatrix (N.physNearMask PhysIdx T.L) A

theorem interactionForm_eq_telescopingForm (N : LevelNear T) (hNest : N.IsNestedNear)
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) :
    G.interactionForm N A = G.telescopingForm N A :=
  N.mask_telescope_sum PhysIdx hNest (fun ℓ ↦ G.genLevelApprox ℓ A) A (G.genLevelApprox_succ_L A)

end GeneralBoxBases

namespace NestedBases

variable {T : AdaptiveTree Box} {PhysIdx : T.Leaf → Type*}
  [∀ lf, Fintype (PhysIdx lf)] [∀ lf, DecidableEq (PhysIdx lf)]
  {k : Box → ℕ} {ResIdx : Box → Type*}
  [∀ τ, Fintype (ResIdx τ)] [∀ τ, DecidableEq (ResIdx τ)]
  {𝕜 : Type*} [RCLike 𝕜]
  (B : NestedBases T PhysIdx k ResIdx 𝕜)

/-- Physical-coordinate box bases `calUS`, `calVS` extracted from nested bases `B`. -/
def toGeneralBoxBases : GeneralBoxBases T PhysIdx k 𝕜 where
  U b := B.calUS b
  V b := B.calVS b

theorem toGeneralBoxBases_genLevelApprox (ℓ : ℕ)
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) :
    B.toGeneralBoxBases.genLevelApprox ℓ A = B.levelApprox ℓ A := by
  by_cases hℓ : ℓ ≤ T.L
  · apply Matrix.ext; intro p q
    rcases (T.levelPhysEquiv PhysIdx ℓ).surjective p with ⟨⟨⟨τ, hτ⟩, p'⟩, rfl⟩
    rcases (T.levelPhysEquiv PhysIdx ℓ).surjective q with ⟨⟨⟨σ, hσ⟩, q'⟩, rfl⟩
    rw [T.levelPhysEquiv_apply, T.levelPhysEquiv_apply]
    change boxSubblock (B.toGeneralBoxBases.genLevelApprox ℓ A) τ σ p' q' =
      boxSubblock (B.levelApprox ℓ A) τ σ p' q'
    rw [B.toGeneralBoxBases.boxSubblock_genLevelApprox hℓ hτ hσ,
      B.levelApprox_partitionBoxBlock hℓ hτ hσ]
    have hprojU : ∀ (B' : NestedBases T PhysIdx k ResIdx 𝕜) {b : Box} (hb : b ∈ T.partitionBoxes ℓ),
        (B'.calU b * B'.boxSurvFactorU ℓ b) * (B'.calU b * B'.boxSurvFactorU ℓ b)ᴴ =
          B'.toGeneralBoxBases.boxGenBasisU ℓ b *
            (B'.toGeneralBoxBases.boxGenBasisU ℓ b)ᴴ := fun B' {b} hb ↦ by
      by_cases hm : b ∈ T.levelBoxes ℓ
      · have h1 := B'.calUS_submatrix_compressed hm
        have h2 : B'.toGeneralBoxBases.boxGenBasisU ℓ b =
            (B'.calUS b).submatrix id (BoxSurvIdx.compressedEquiv hm) := by
          simp [GeneralBoxBases.boxGenBasisU, toGeneralBoxBases, hm]
        rw [h1, h2, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_submatrix,
          Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]; ext; rfl
      · have hLeaf := (T.mem_sdiff_levelBoxes_iff.mp (Finset.mem_sdiff.mpr ⟨hb, hm⟩)).1
        have hUunit : IsUnitaryMatrix (B'.calU b * B'.boxSurvFactorU ℓ b) := by
          rw [B'.boxSurvFactorU_of_not_mem hm]
          exact (B'.isUnitaryMatrix_calU_of_isLeaf hLeaf).mul
            ((isUnitaryMatrix_one _).submatrix_equiv (Equiv.refl _) _)
        have hGen : B'.toGeneralBoxBases.boxGenBasisU ℓ b *
            (B'.toGeneralBoxBases.boxGenBasisU ℓ b)ᴴ = 1 := by
          simp only [GeneralBoxBases.boxGenBasisU, hm, ↓reduceDIte]
          exact ((isUnitaryMatrix_one _).submatrix_equiv (Equiv.refl _) _).2
        rw [hUunit.2, hGen]
    have hVswap : ∀ {b : Box} (hb : b ∈ T.partitionBoxes ℓ),
        B.toGeneralBoxBases.boxGenBasisV ℓ b = B.swap.toGeneralBoxBases.boxGenBasisU ℓ b := by
      intro b hb; by_cases hm : b ∈ T.levelBoxes ℓ <;>
        simp [GeneralBoxBases.boxGenBasisV, GeneralBoxBases.boxGenBasisU, toGeneralBoxBases, hm]
    have hRHS : (B.calU τ * B.boxSurvFactorU ℓ τ *
          ((B.calU τ * B.boxSurvFactorU ℓ τ)ᴴ * boxSubblock A τ σ *
            (B.calV σ * B.boxSurvFactorV ℓ σ)) *
          (B.calV σ * B.boxSurvFactorV ℓ σ)ᴴ) =
        ((B.calU τ * B.boxSurvFactorU ℓ τ) * (B.calU τ * B.boxSurvFactorU ℓ τ)ᴴ) *
          boxSubblock A τ σ *
          ((B.swap.calU σ * B.swap.boxSurvFactorU ℓ σ) *
            (B.swap.calU σ * B.swap.boxSurvFactorU ℓ σ)ᴴ) := by
      simp only [calV_def, boxSurvFactorV_def, Matrix.mul_assoc]
    have hLHS : (B.toGeneralBoxBases.boxGenBasisU ℓ τ *
          ((B.toGeneralBoxBases.boxGenBasisU ℓ τ)ᴴ * boxSubblock A τ σ *
            B.toGeneralBoxBases.boxGenBasisV ℓ σ) *
          (B.toGeneralBoxBases.boxGenBasisV ℓ σ)ᴴ) =
        (B.toGeneralBoxBases.boxGenBasisU ℓ τ * (B.toGeneralBoxBases.boxGenBasisU ℓ τ)ᴴ) *
          boxSubblock A τ σ *
          (B.swap.toGeneralBoxBases.boxGenBasisU ℓ σ *
            (B.swap.toGeneralBoxBases.boxGenBasisU ℓ σ)ᴴ) := by
      rw [hVswap hσ]; simp only [Matrix.mul_assoc]
    rw [hLHS, hRHS, hprojU B hτ, hprojU B.swap hσ]
  · rw [B.levelApprox_of_gt (by omega)]
    simp [GeneralBoxBases.genLevelApprox, hℓ]

theorem maskMatrix_physNearMask_levelDiff (N : LevelNear T)
    (hUnit : B.IsUnitaryComplete N.ℓ₀) {ℓ : ℕ} (hℓ₀ : N.ℓ₀ ≤ ℓ) (hℓ : ℓ ≤ T.L)
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) :
    maskMatrix (N.physNearMask PhysIdx ℓ) (B.levelDiff ℓ A) =
      B.levelZeroSSMatrix ℓ
        ((B.exactStoredH2Coeffs N A).levelSR ℓ)
        ((B.exactStoredH2Coeffs N A).levelRS ℓ)
        ((B.exactStoredH2Coeffs N A).levelRR ℓ) := by
  apply Matrix.ext; intro p q
  rcases (T.levelPhysEquiv PhysIdx ℓ).surjective p with ⟨⟨⟨τ, hτ⟩, p'⟩, rfl⟩
  rcases (T.levelPhysEquiv PhysIdx ℓ).surjective q with ⟨⟨⟨σ, hσ⟩, q'⟩, rfl⟩
  rw [T.levelPhysEquiv_apply, T.levelPhysEquiv_apply]
  change (maskMatrix (N.physNearMask PhysIdx ℓ) (B.levelDiff ℓ A))
      (T.boxPhysIncl τ p') (T.boxPhysIncl σ q') =
    boxSubblock (B.levelZeroSSMatrix ℓ
      ((B.exactStoredH2Coeffs N A).levelSR ℓ)
      ((B.exactStoredH2Coeffs N A).levelRS ℓ)
      ((B.exactStoredH2Coeffs N A).levelRR ℓ)) τ σ p' q'
  rw [maskMatrix_apply]
  simp only [N.mem_physNearMask_boxPhysIncl_iff hτ hσ p' q']
  by_cases hnear : σ ∈ N.near ℓ τ
  · rw [ite_eq_left_iff.mpr fun hn ↦ (hn hnear).elim, B.boxSubblock_levelZeroSSMatrix hτ hσ]
    change boxSubblock (B.levelDiff ℓ A) τ σ p' q' = _
    have hSR_mem : ∀ (hτm : τ ∈ T.levelBoxes ℓ) (hσm : σ ∈ T.levelBoxes ℓ),
        (B.calU τ * B.boxSurvFactorU ℓ τ) *
          (((B.exactStoredH2Coeffs N A).levelSR ℓ).submatrix
            (fun s ↦ ⟨⟨τ, hτ⟩, s⟩) (fun r ↦ ⟨⟨σ, hσ⟩, r⟩)) *
          (B.calV σ * B.boxResFactorV ℓ σ)ᴴ =
          B.calUS τ * ((B.calUS τ)ᴴ * boxSubblock A τ σ * B.calVR σ) * (B.calVR σ)ᴴ := by
      intro hτm hσm
      have hV_fac : B.calV σ * B.boxResFactorV ℓ σ =
          (B.calVR σ).submatrix (Equiv.refl _) (BoxResIdx.compressedEquiv hσm) :=
        B.swap.calUR_submatrix_compressed hσm
      have hs : (((B.exactStoredH2Coeffs N A).levelSR ℓ).submatrix
          (fun s ↦ ⟨⟨τ, hτ⟩, s⟩) (fun r ↦ ⟨⟨σ, hσ⟩, r⟩)) =
          ((B.calUS τ)ᴴ * boxSubblock A τ σ * B.calVR σ).submatrix
            (BoxSurvIdx.compressedEquiv hτm) (BoxResIdx.compressedEquiv hσm) := by
        ext s r; cases s with
        | compressed _ _ => cases r; simp [hnear]
        | uncompressed hn _ => exact (hn hτm).elim
      rw [B.calUS_submatrix_compressed hτm, hV_fac, hs, Matrix.conjTranspose_submatrix,
        Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]; ext; rfl
    have hRS_mem : ∀ (hτm : τ ∈ T.levelBoxes ℓ) (hσm : σ ∈ T.levelBoxes ℓ),
        (B.calU τ * B.boxResFactorU ℓ τ) *
          (((B.exactStoredH2Coeffs N A).levelRS ℓ).submatrix
            (fun r ↦ ⟨⟨τ, hτ⟩, r⟩) (fun s ↦ ⟨⟨σ, hσ⟩, s⟩)) *
          (B.calV σ * B.boxSurvFactorV ℓ σ)ᴴ =
          B.calUR τ * ((B.calUR τ)ᴴ * boxSubblock A τ σ * B.calVS σ) * (B.calVS σ)ᴴ := by
      intro hτm hσm
      have hV_fac : B.calV σ * B.boxSurvFactorV ℓ σ =
          (B.calVS σ).submatrix (Equiv.refl _) (BoxSurvIdx.compressedEquiv hσm) :=
        B.swap.calUS_submatrix_compressed hσm
      have hs : (((B.exactStoredH2Coeffs N A).levelRS ℓ).submatrix
          (fun r ↦ ⟨⟨τ, hτ⟩, r⟩) (fun s ↦ ⟨⟨σ, hσ⟩, s⟩)) =
          ((B.calUR τ)ᴴ * boxSubblock A τ σ * B.calVS σ).submatrix
            (BoxResIdx.compressedEquiv hτm) (BoxSurvIdx.compressedEquiv hσm) := by
        ext r s; cases r; cases s with
        | compressed _ _ => simp [hnear]
        | uncompressed hn _ => exact (hn hσm).elim
      rw [B.calUR_submatrix_compressed hτm, hV_fac, hs, Matrix.conjTranspose_submatrix,
        Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]; ext; rfl
    have hRR_mem : ∀ (hτm : τ ∈ T.levelBoxes ℓ) (hσm : σ ∈ T.levelBoxes ℓ),
        (B.calU τ * B.boxResFactorU ℓ τ) *
          (((B.exactStoredH2Coeffs N A).levelRR ℓ).submatrix
            (fun r₁ ↦ ⟨⟨τ, hτ⟩, r₁⟩) (fun r₂ ↦ ⟨⟨σ, hσ⟩, r₂⟩)) *
          (B.calV σ * B.boxResFactorV ℓ σ)ᴴ =
          B.calUR τ * ((B.calUR τ)ᴴ * boxSubblock A τ σ * B.calVR σ) * (B.calVR σ)ᴴ := by
      intro hτm hσm
      have hV_fac : B.calV σ * B.boxResFactorV ℓ σ =
          (B.calVR σ).submatrix (Equiv.refl _) (BoxResIdx.compressedEquiv hσm) :=
        B.swap.calUR_submatrix_compressed hσm
      have hs : (((B.exactStoredH2Coeffs N A).levelRR ℓ).submatrix
          (fun r₁ ↦ ⟨⟨τ, hτ⟩, r₁⟩) (fun r₂ ↦ ⟨⟨σ, hσ⟩, r₂⟩)) =
          ((B.calUR τ)ᴴ * boxSubblock A τ σ * B.calVR σ).submatrix
            (BoxResIdx.compressedEquiv hτm) (BoxResIdx.compressedEquiv hσm) := by
        ext r₁ r₂; cases r₁; cases r₂; simp [hnear]
      rw [B.calUR_submatrix_compressed hτm, hV_fac, hs, Matrix.conjTranspose_submatrix,
        Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]; ext; rfl
    have hL0S : ∀ {b c : Box} (hb : b ∉ T.levelBoxes ℓ)
        (M : Matrix (BoxResIdx (T.levelBoxes ℓ) ResIdx b)
          (BoxSurvIdx (T.levelBoxes ℓ) (InIdx T PhysIdx k) k c) 𝕜),
        (B.calU b * B.boxResFactorU ℓ b) * M = 0 := fun hb M ↦ by
      ext i j; simp only [Matrix.mul_apply, Matrix.zero_apply]
      exact Finset.sum_eq_zero fun r _ ↦ (BoxResIdx.isEmpty_of_not_mem hb).elim r
    have hL0R : ∀ {b c : Box} (hb : b ∉ T.levelBoxes ℓ)
        (M : Matrix (BoxResIdx (T.levelBoxes ℓ) ResIdx b)
          (BoxResIdx (T.levelBoxes ℓ) ResIdx c) 𝕜),
        (B.calU b * B.boxResFactorU ℓ b) * M = 0 := fun hb M ↦ by
      ext i j; simp only [Matrix.mul_apply, Matrix.zero_apply]
      exact Finset.sum_eq_zero fun r _ ↦ (BoxResIdx.isEmpty_of_not_mem hb).elim r
    have hR0 : ∀ {b c : Box} (hb : c ∉ T.levelBoxes ℓ)
        (M : Matrix (T.BoxPhysIdx PhysIdx b) (BoxResIdx (T.levelBoxes ℓ) ResIdx c) 𝕜),
        M * (B.calV c * B.boxResFactorV ℓ c)ᴴ = 0 := fun hb M ↦ by
      ext i j; simp only [Matrix.mul_apply, Matrix.zero_apply]
      exact Finset.sum_eq_zero fun r _ ↦ (BoxResIdx.isEmpty_of_not_mem hb).elim r
    have hCoarseEq : ∀ (B' : NestedBases T PhysIdx k ResIdx 𝕜)
        {b₁ b₂ : Box} (hb₁ : b₁ ∈ T.levelBoxes ℓ) (hb₂ : b₂ ∈ T.partitionBoxes ℓ)
        (hb₂nm : b₂ ∉ T.levelBoxes ℓ) (hnear' : b₂ ∈ N.near ℓ b₁)
        (M : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜),
        (B'.calU b₁ * B'.boxResFactorU ℓ b₁) *
          (((B'.exactStoredH2Coeffs N M).levelRS ℓ).submatrix
            (fun r ↦ ⟨⟨b₁, T.levelBoxes_subset_partitionBoxes ℓ hb₁⟩, r⟩)
            (fun s ↦ ⟨⟨b₂, hb₂⟩, s⟩)) *
          (B'.calV b₂ * B'.boxSurvFactorV ℓ b₂)ᴴ =
          B'.calUR b₁ * (B'.calUR b₁)ᴴ * boxSubblock M b₁ b₂ := by
      intro B' b₁ b₂ hb₁ hb₂ hb₂nm hnear' M
      have hLeafLt := T.mem_sdiff_levelBoxes_iff.mp (Finset.mem_sdiff.mpr ⟨hb₂, hb₂nm⟩)
      have hV1 : B'.calV b₂ * B'.boxSurvFactorV ℓ b₂ =
          (B'.calV b₂).submatrix (Equiv.refl _) (BoxSurvIdx.uncompressedEquiv hb₂nm) := by
        rw [B'.boxSurvFactorV_of_not_mem hb₂nm]
        change (B'.calV b₂).submatrix (Equiv.refl _) (Equiv.refl _) *
          (1 : Matrix _ _ 𝕜).submatrix (Equiv.refl _) (BoxSurvIdx.uncompressedEquiv hb₂nm) = _
        rw [Matrix.submatrix_mul_equiv, Matrix.mul_one]
      have hVleaf : B'.calV b₂ = (1 : Matrix (PhysIdx ⟨b₂, hLeafLt.1⟩)
          (PhysIdx ⟨b₂, hLeafLt.1⟩) 𝕜).submatrix (T.leafBoxPhysEquiv PhysIdx ⟨b₂, hLeafLt.1⟩)
          (inIdxLeafEquiv T PhysIdx k hLeafLt.1) := B'.calV_of_isLeaf hLeafLt.1
      have hSub : (((B'.exactStoredH2Coeffs N M).levelRS ℓ).submatrix
            (fun r ↦ ⟨⟨b₁, T.levelBoxes_subset_partitionBoxes ℓ hb₁⟩, r⟩)
            (fun s ↦ ⟨⟨b₂, hb₂⟩, s⟩)) =
            ((B'.calUR b₁)ᴴ * boxSubblock M b₁ b₂ * B'.calV b₂).submatrix
              (BoxResIdx.compressedEquiv hb₁) (BoxSurvIdx.uncompressedEquiv hb₂nm) := by
        ext r s; cases r; cases s with
        | compressed hm _ => exact (hb₂nm hm).elim
        | uncompressed hn idx =>
          simp only [Matrix.submatrix_apply, StoredH2Coeffs.levelRS_apply_uncompressed,
            exactStoredH2Coeffs_C_coarse, BoxResIdx.compressedEquiv_apply,
            BoxSurvIdx.uncompressedEquiv_apply, Matrix.mul_apply, id_eq]
          rw [ite_eq_left_iff.mpr fun hn' ↦ (hn' hnear').elim]
          rw [hVleaf]; symm
          rw [Finset.sum_eq_single ((T.leafBoxPhysEquiv PhysIdx ⟨b₂, hLeafLt.1⟩).symm
              (inIdxLeafEquiv T PhysIdx k hLeafLt.1 idx))]
          · simp [Matrix.one_apply]
          · intro y _ hy
            have hne : T.leafBoxPhysEquiv PhysIdx ⟨b₂, hLeafLt.1⟩ y ≠
                inIdxLeafEquiv T PhysIdx k hLeafLt.1 idx := by
              intro h; apply hy; exact (Equiv.eq_symm_apply _).mpr h
            simp [hne]
          · intro habs; exact (habs (Finset.mem_univ _)).elim
      rw [B'.calUR_submatrix_compressed hb₁, hSub, hV1, Matrix.conjTranspose_submatrix,
        Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
      calc
        _ = (B'.calUR b₁ * (B'.calUR b₁)ᴴ * boxSubblock M b₁ b₂ *
              (B'.calV b₂ * (B'.calV b₂)ᴴ)).submatrix (Equiv.refl _) (Equiv.refl _) := by
            ext; simp only [Matrix.submatrix_apply, Equiv.refl_apply, Matrix.mul_assoc]
        _ = _ := by
            rw [(B'.isUnitaryMatrix_calV_of_isLeaf hLeafLt.1).2, Matrix.mul_one]; ext; rfl
    have hFineEq : ∀ {b₁ b₂ : Box} (hb₁ : b₁ ∈ T.partitionBoxes ℓ) (hb₁nm : b₁ ∉ T.levelBoxes ℓ)
        (hb₂ : b₂ ∈ T.levelBoxes ℓ) (hnear' : b₂ ∈ N.near ℓ b₁),
        (B.calU b₁ * B.boxSurvFactorU ℓ b₁) *
          (((B.exactStoredH2Coeffs N A).levelSR ℓ).submatrix
            (fun s ↦ ⟨⟨b₁, hb₁⟩, s⟩)
            (fun r ↦ ⟨⟨b₂, T.levelBoxes_subset_partitionBoxes ℓ hb₂⟩, r⟩)) *
          (B.calV b₂ * B.boxResFactorV ℓ b₂)ᴴ =
          boxSubblock A b₁ b₂ * B.calVR b₂ * (B.calVR b₂)ᴴ := by
      intro b₁ b₂ hb₁ hb₁nm hb₂ hnear'
      have hLeafLt := T.mem_sdiff_levelBoxes_iff.mp (Finset.mem_sdiff.mpr ⟨hb₁, hb₁nm⟩)
      have hU1 : B.calU b₁ * B.boxSurvFactorU ℓ b₁ =
          (B.calU b₁).submatrix (Equiv.refl _) (BoxSurvIdx.uncompressedEquiv hb₁nm) := by
        rw [B.boxSurvFactorU_of_not_mem hb₁nm]
        change (B.calU b₁).submatrix (Equiv.refl _) (Equiv.refl _) *
          (1 : Matrix _ _ 𝕜).submatrix (Equiv.refl _) (BoxSurvIdx.uncompressedEquiv hb₁nm) = _
        rw [Matrix.submatrix_mul_equiv, Matrix.mul_one]
      have hUleaf : B.calU b₁ = (1 : Matrix (PhysIdx ⟨b₁, hLeafLt.1⟩)
          (PhysIdx ⟨b₁, hLeafLt.1⟩) 𝕜).submatrix (T.leafBoxPhysEquiv PhysIdx ⟨b₁, hLeafLt.1⟩)
          (inIdxLeafEquiv T PhysIdx k hLeafLt.1) := B.calU_of_isLeaf hLeafLt.1
      have hSub : (((B.exactStoredH2Coeffs N A).levelSR ℓ).submatrix
            (fun s ↦ ⟨⟨b₁, hb₁⟩, s⟩)
            (fun r ↦ ⟨⟨b₂, T.levelBoxes_subset_partitionBoxes ℓ hb₂⟩, r⟩)) =
            ((B.calU b₁)ᴴ * boxSubblock A b₁ b₂ * B.calVR b₂).submatrix
              (BoxSurvIdx.uncompressedEquiv hb₁nm) (BoxResIdx.compressedEquiv hb₂) := by
        ext s r; cases r; cases s with
        | compressed hm _ => exact (hb₁nm hm).elim
        | uncompressed hn idx =>
          simp only [Matrix.submatrix_apply, StoredH2Coeffs.levelSR_apply_uncompressed,
            exactStoredH2Coeffs_C_fine, BoxResIdx.compressedEquiv_apply,
            BoxSurvIdx.uncompressedEquiv_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, id_eq]
          rw [ite_eq_left_iff.mpr fun hn' ↦ (hn' hnear').elim]
          rw [hUleaf]; symm
          simp only [Matrix.submatrix_apply]
          refine Finset.sum_congr rfl fun j _ ↦ congrArg (· * B.calVR b₂ j _) ?_
          rw [Finset.sum_eq_single ((T.leafBoxPhysEquiv PhysIdx ⟨b₁, hLeafLt.1⟩).symm
              (inIdxLeafEquiv T PhysIdx k hLeafLt.1 idx))]
          · simp [Matrix.one_apply]
          · intro y _ hy
            have hne : T.leafBoxPhysEquiv PhysIdx ⟨b₁, hLeafLt.1⟩ y ≠
                inIdxLeafEquiv T PhysIdx k hLeafLt.1 idx := by
              intro h; apply hy; exact (Equiv.eq_symm_apply _).mpr h
            simp [hne]
          · intro habs; exact (habs (Finset.mem_univ _)).elim
      have hVR_fac : B.calV b₂ * B.boxResFactorV ℓ b₂ =
          (B.calVR b₂).submatrix (Equiv.refl _) (BoxResIdx.compressedEquiv hb₂) :=
        B.swap.calUR_submatrix_compressed hb₂
      rw [hU1, hSub, hVR_fac, Matrix.conjTranspose_submatrix,
        Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
      calc
        _ = ((B.calU b₁ * (B.calU b₁)ᴴ) * boxSubblock A b₁ b₂ * B.calVR b₂ *
              (B.calVR b₂)ᴴ).submatrix (Equiv.refl _) (Equiv.refl _) := by
            ext; simp only [Matrix.submatrix_apply, Equiv.refl_apply, Matrix.mul_assoc]
        _ = _ := by
            rw [(B.isUnitaryMatrix_calU_of_isLeaf hLeafLt.1).2, Matrix.one_mul]; ext; rfl
    by_cases hτm : τ ∈ T.levelBoxes ℓ <;> by_cases hσm : σ ∈ T.levelBoxes ℓ
    · rw [B.boxSubblock_levelDiff_of_mem_levelBoxes hUnit hℓ₀ hℓ hτm hσm A,
        hSR_mem hτm hσm, hRS_mem hτm hσm, hRR_mem hτm hσm]
      rw [calU_completed_def, calV_completed_def, conjTranspose_fromCols,
        Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows]
      simp only [Matrix.mul_zero, zero_add, Matrix.add_mul, Matrix.mul_assoc]
      have hreorder : ∀ X Y Z : Matrix (T.BoxPhysIdx PhysIdx τ) (T.BoxPhysIdx PhysIdx σ) 𝕜,
          (Y + (X + Z)) p' q' = (X + Y + Z) p' q' := fun X Y Z ↦ by
        simp only [Matrix.add_apply]; ring
      exact hreorder _ _ _
    · have hlfb := Finset.mem_sdiff.mpr ⟨hσ, hσm⟩
      have hz1 : (B.calU τ * B.boxSurvFactorU ℓ τ *
          ((B.exactStoredH2Coeffs N A).levelSR ℓ).submatrix
            (fun s ↦ ⟨⟨τ, hτ⟩, s⟩) (fun r ↦ ⟨⟨σ, hσ⟩, r⟩)) *
          (B.calV σ * B.boxResFactorV ℓ σ)ᴴ = 0 := hR0 hσm _
      have hz3 : (B.calU τ * B.boxResFactorU ℓ τ *
          ((B.exactStoredH2Coeffs N A).levelRR ℓ).submatrix
            (fun r₁ ↦ ⟨⟨τ, hτ⟩, r₁⟩) (fun r₂ ↦ ⟨⟨σ, hσ⟩, r₂⟩)) *
          (B.calV σ * B.boxResFactorV ℓ σ)ᴴ = 0 := hR0 hσm _
      rw [B.boxSubblock_levelDiff_coarsePair hUnit hℓ₀ hℓ hτm hlfb A,
        hz1, hz3, zero_add, add_zero, hCoarseEq B hτm hσ hσm hnear A]
    · have hlfb := Finset.mem_sdiff.mpr ⟨hτ, hτm⟩
      have hz2 : B.calU τ * B.boxResFactorU ℓ τ *
          ((B.exactStoredH2Coeffs N A).levelRS ℓ).submatrix
            (fun r ↦ ⟨⟨τ, hτ⟩, r⟩) (fun s ↦ ⟨⟨σ, hσ⟩, s⟩) *
          (B.calV σ * B.boxSurvFactorV ℓ σ)ᴴ = 0 := by
        rw [hL0S hτm _, Matrix.zero_mul]
      have hz3 : B.calU τ * B.boxResFactorU ℓ τ *
          ((B.exactStoredH2Coeffs N A).levelRR ℓ).submatrix
            (fun r₁ ↦ ⟨⟨τ, hτ⟩, r₁⟩) (fun r₂ ↦ ⟨⟨σ, hσ⟩, r₂⟩) *
          (B.calV σ * B.boxResFactorV ℓ σ)ᴴ = 0 := by
        rw [hL0R hτm _, Matrix.zero_mul]
      rw [B.boxSubblock_levelDiff_finePair hUnit hℓ₀ hℓ hlfb hσm A,
        hz2, hz3, add_zero, add_zero, hFineEq hτ hτm hσm hnear]
    · have h1 : B.levelDiff ℓ A = B.toGeneralBoxBases.genLevelDiff ℓ A := by
        simp [levelDiff_def, GeneralBoxBases.genLevelDiff, B.toGeneralBoxBases_genLevelApprox]
      have h2 := B.toGeneralBoxBases.genLevelDiff_coarserLeaves_eq_zero
        (Finset.mem_sdiff.mpr ⟨hτ, hτm⟩) (Finset.mem_sdiff.mpr ⟨hσ, hσm⟩) A
      rw [← h1] at h2
      have hz1 : (B.calU τ * B.boxSurvFactorU ℓ τ *
          ((B.exactStoredH2Coeffs N A).levelSR ℓ).submatrix
            (fun s ↦ ⟨⟨τ, hτ⟩, s⟩) (fun r ↦ ⟨⟨σ, hσ⟩, r⟩)) *
          (B.calV σ * B.boxResFactorV ℓ σ)ᴴ = 0 := hR0 hσm _
      have hz2 : B.calU τ * B.boxResFactorU ℓ τ *
          ((B.exactStoredH2Coeffs N A).levelRS ℓ).submatrix
            (fun r ↦ ⟨⟨τ, hτ⟩, r⟩) (fun s ↦ ⟨⟨σ, hσ⟩, s⟩) *
          (B.calV σ * B.boxSurvFactorV ℓ σ)ᴴ = 0 := by
        rw [hL0S hτm _, Matrix.zero_mul]
      have hz3 : (B.calU τ * B.boxResFactorU ℓ τ *
          ((B.exactStoredH2Coeffs N A).levelRR ℓ).submatrix
            (fun r₁ ↦ ⟨⟨τ, hτ⟩, r₁⟩) (fun r₂ ↦ ⟨⟨σ, hσ⟩, r₂⟩)) *
          (B.calV σ * B.boxResFactorV ℓ σ)ᴴ = 0 := hR0 hσm _
      rw [h2, hz1, hz2, hz3]; simp
  · rw [ite_eq_right_iff.mpr fun hy ↦ (hnear hy).elim, B.boxSubblock_levelZeroSSMatrix hτ hσ]
    have hSR0 : ((B.exactStoredH2Coeffs N A).levelSR ℓ).submatrix
        (fun s ↦ ⟨⟨τ, hτ⟩, s⟩) (fun r ↦ ⟨⟨σ, hσ⟩, r⟩) = 0 := by
      ext (⟨_, _⟩ | ⟨_, _⟩) ⟨_, _⟩ <;> simp [hnear]
    have hRS0 : ((B.exactStoredH2Coeffs N A).levelRS ℓ).submatrix
        (fun r ↦ ⟨⟨τ, hτ⟩, r⟩) (fun s ↦ ⟨⟨σ, hσ⟩, s⟩) = 0 := by
      ext ⟨_, _⟩ (⟨_, _⟩ | ⟨_, _⟩) <;> simp [hnear]
    have hRR0 : ((B.exactStoredH2Coeffs N A).levelRR ℓ).submatrix
        (fun r₁ ↦ ⟨⟨τ, hτ⟩, r₁⟩) (fun r₂ ↦ ⟨⟨σ, hσ⟩, r₂⟩) = 0 := by
      ext ⟨_, _⟩ ⟨_, _⟩; simp [hnear]
    rw [hSR0, hRS0, hRR0]; simp

theorem assembledH2_exact_eq_telescopingForm (N : LevelNear T)
    (hUnit : B.IsUnitaryComplete N.ℓ₀)
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) :
    B.assembledH2 N (B.exactStoredH2Coeffs N A) = B.toGeneralBoxBases.telescopingForm N A := by
  rw [assembledH2_def, GeneralBoxBases.telescopingForm, B.toGeneralBoxBases_genLevelApprox,
    exactStoredH2Coeffs_C_term, B.levelApprox_of_le N.ℓ₀_le]
  congr 1
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  rw [Finset.mem_Ico] at hℓ
  rw [← B.maskMatrix_physNearMask_levelDiff N hUnit hℓ.1 (by omega) A]
  simp [levelDiff_def, GeneralBoxBases.genLevelDiff, B.toGeneralBoxBases_genLevelApprox]

theorem assembledH2_exact_eq_interactionForm (N : LevelNear T)
    (hUnit : B.IsUnitaryComplete N.ℓ₀) (hNest : N.IsNestedNear)
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) :
    B.assembledH2 N (B.exactStoredH2Coeffs N A) = B.toGeneralBoxBases.interactionForm N A := by
  rw [B.assembledH2_exact_eq_telescopingForm N hUnit A,
    B.toGeneralBoxBases.interactionForm_eq_telescopingForm N hNest A]

end NestedBases

end InteractionEquivalence

/-! ### 2. Cross-Level Frobenius Orthogonality and Norm Decompositions -/

section CrossLevelOrthogonality

variable {Box : Type*} [Fintype Box] [DecidableEq Box]

namespace NestedBases

variable {T : AdaptiveTree Box} {PhysIdx : T.Leaf → Type*}
  [∀ lf, Fintype (PhysIdx lf)] [∀ lf, DecidableEq (PhysIdx lf)]
  {k : Box → ℕ} {ResIdx : Box → Type*}
  [∀ τ, Fintype (ResIdx τ)] [∀ τ, DecidableEq (ResIdx τ)]
  {𝕜 : Type*} [RCLike 𝕜]
  (B : NestedBases T PhysIdx k ResIdx 𝕜)

/-- Any matrix supported in the level-`ℓ` surviving subspace `calUS_level ℓ * C * (calVS_level ℓ)ᴴ`
is Frobenius-orthogonal to any matrix `Z` whose level-`ℓ` surviving block vanishes. -/
theorem frobenius_inner_calUS_level_mul_eq_zero {ℓ : ℕ}
    (C : Matrix (LevelSurvIdx T PhysIdx k ℓ) (LevelSurvIdx T PhysIdx k ℓ) 𝕜)
    {Z : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜}
    (hZ : (B.calUS_level ℓ)ᴴ * Z * B.calVS_level ℓ = 0) :
    ⟪B.calUS_level ℓ * C * (B.calVS_level ℓ)ᴴ, Z⟫_𝕜 = 0 := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
  have h1 : (B.calUS_level ℓ * C * (B.calVS_level ℓ)ᴴ)ᴴ * Z =
      B.calVS_level ℓ * (Cᴴ * (B.calUS_level ℓ)ᴴ * Z) := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [h1, Matrix.trace_mul_comm]
  have h2 : Cᴴ * (B.calUS_level ℓ)ᴴ * Z * B.calVS_level ℓ =
      Cᴴ * ((B.calUS_level ℓ)ᴴ * Z * B.calVS_level ℓ) := by
    simp only [Matrix.mul_assoc]
  rw [h2, hZ, Matrix.mul_zero, Matrix.trace_zero]

theorem exists_calUS_factor_of_calU_level_lt {ℓ' ℓ : ℕ} (hlt : ℓ' < ℓ) :
    ∃ TU : Matrix (LevelSurvIdx T PhysIdx k ℓ) (LevelInIdx T PhysIdx k ℓ') 𝕜,
      B.calU_level ℓ' = B.calUS_level ℓ * TU := by
  have h1 : 1 ≤ ℓ' + 1 := by omega
  let e := survToNextInEquiv (T := T) (PhysIdx := PhysIdx) (k := k) h1
  have hU : B.calU_level ℓ' = B.calUS_level (ℓ' + 1) *
      (1 : Matrix (LevelSurvIdx T PhysIdx k (ℓ' + 1))
        (LevelSurvIdx T PhysIdx k (ℓ' + 1)) 𝕜).submatrix id e.symm := by
    have hs := B.calU_level_sub_one_eq_calUS_level h1
    change B.calU_level (ℓ' + 1 - 1) = _
    rw [hs]
    change (B.calUS_level (ℓ' + 1)).submatrix (Equiv.refl _) e.symm =
      (B.calUS_level (ℓ' + 1)).submatrix (Equiv.refl _) (Equiv.refl _) *
        (1 : Matrix _ _ 𝕜).submatrix (Equiv.refl _) e.symm
    rw [Matrix.submatrix_mul_equiv, Matrix.mul_one]
  obtain ⟨TU', hTU'⟩ := B.exists_calUS_factor_of_le (by omega : ℓ' + 1 ≤ ℓ)
  exact ⟨TU' * (1 : Matrix _ _ 𝕜).submatrix id e.symm, by rw [hU, hTU', Matrix.mul_assoc]⟩

theorem exists_calVS_factor_of_calV_level_lt {ℓ' ℓ : ℕ} (hlt : ℓ' < ℓ) :
    ∃ TV : Matrix (LevelSurvIdx T PhysIdx k ℓ) (LevelInIdx T PhysIdx k ℓ') 𝕜,
      B.calV_level ℓ' = B.calVS_level ℓ * TV :=
  B.swap.exists_calUS_factor_of_calU_level_lt hlt

theorem exists_surv_core_of_calU_completed_lt {ℓ' ℓ : ℕ} (hlt : ℓ' < ℓ)
    (M : Matrix (LevelSurvIdx T PhysIdx k ℓ' ⊕ LevelResIdx T ResIdx ℓ')
      (LevelSurvIdx T PhysIdx k ℓ' ⊕ LevelResIdx T ResIdx ℓ') 𝕜) :
    ∃ C : Matrix (LevelSurvIdx T PhysIdx k ℓ) (LevelSurvIdx T PhysIdx k ℓ) 𝕜,
      B.calU_completed_level ℓ' * M * (B.calV_completed_level ℓ')ᴴ =
        B.calUS_level ℓ * C * (B.calVS_level ℓ)ᴴ := by
  obtain ⟨TU, hTU⟩ := B.exists_calUS_factor_of_calU_level_lt hlt
  obtain ⟨TV, hTV⟩ := B.exists_calVS_factor_of_calV_level_lt hlt
  have hVc : B.calV_completed_level ℓ' =
      B.calV_level ℓ' * Matrix.fromCols (B.V_S_level ℓ') (B.V_R_level ℓ') :=
    B.swap.calU_completed_level_eq ℓ'
  refine ⟨TU * Matrix.fromCols (B.U_S_level ℓ') (B.U_R_level ℓ') * M *
      (Matrix.fromCols (B.V_S_level ℓ') (B.V_R_level ℓ'))ᴴ * TVᴴ, ?_⟩
  rw [B.calU_completed_level_eq ℓ', hVc, hTU, hTV]
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem exists_surv_core_of_levelApprox_le {ℓ' ℓ : ℕ} (hle : ℓ' ≤ ℓ) (hℓ' : ℓ' ≤ T.L)
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) :
    ∃ C : Matrix (LevelSurvIdx T PhysIdx k ℓ) (LevelSurvIdx T PhysIdx k ℓ) 𝕜,
      B.levelApprox ℓ' A = B.calUS_level ℓ * C * (B.calVS_level ℓ)ᴴ := by
  obtain ⟨TU, hTU⟩ := B.exists_calUS_factor_of_le hle
  obtain ⟨TV, hTV⟩ := B.exists_calVS_factor_of_le hle
  refine ⟨TU * B.levelCore ℓ' A * TVᴴ, ?_⟩
  rw [B.levelApprox_of_le hℓ', hTU, hTV]
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem exists_surv_core_of_levelDiff_lt {ℓ' ℓ : ℕ} (hlt : ℓ' < ℓ) (hℓ' : ℓ' ≤ T.L)
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) :
    ∃ C : Matrix (LevelSurvIdx T PhysIdx k ℓ) (LevelSurvIdx T PhysIdx k ℓ) 𝕜,
      B.levelDiff ℓ' A = B.calUS_level ℓ * C * (B.calVS_level ℓ)ᴴ := by
  obtain ⟨TU, hTU⟩ := B.exists_calUS_factor_of_calU_level_lt hlt
  obtain ⟨TV, hTV⟩ := B.exists_calVS_factor_of_calV_level_lt hlt
  obtain ⟨C₀, hC₀⟩ := B.exists_surv_core_of_levelApprox_le hlt.le hℓ' A
  refine ⟨TU * B.incomingCore ℓ' A * TVᴴ - C₀, ?_⟩
  rw [B.levelDiff_def, B.levelApprox_succ_eq_incoming hℓ', hTU, hTV, hC₀]
  simp only [Matrix.conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

/-- The level-`ℓ` surviving block of any zero-`SS` matrix `levelZeroSSMatrix ℓ M_SR M_RS M_RR`
vanishes under nested orthonormal box bases. -/
theorem calUS_level_conjTranspose_mul_levelZeroSSMatrix_eq_zero {ℓ₀ ℓ : ℕ}
    (hOrth : B.IsOrthonormal ℓ₀) (hℓ : ℓ₀ ≤ ℓ)
    (M_SR : Matrix (LevelSurvIdx T PhysIdx k ℓ) (LevelResIdx T ResIdx ℓ) 𝕜)
    (M_RS : Matrix (LevelResIdx T ResIdx ℓ) (LevelSurvIdx T PhysIdx k ℓ) 𝕜)
    (M_RR : Matrix (LevelResIdx T ResIdx ℓ) (LevelResIdx T ResIdx ℓ) 𝕜) :
    (B.calUS_level ℓ)ᴴ * B.levelZeroSSMatrix ℓ M_SR M_RS M_RR * B.calVS_level ℓ = 0 := by
  have hU := (B.calUS_UR_level_orthogonality hOrth hℓ).2.1
  have hV : (B.calVR_level ℓ)ᴴ * B.calVS_level ℓ = 0 := by
    rw [← Matrix.conjTranspose_conjTranspose (B.calVS_level ℓ), ← Matrix.conjTranspose_mul,
      (B.calVS_VR_level_orthogonality hOrth hℓ).2.1, Matrix.conjTranspose_zero]
  rw [B.levelZeroSSMatrix_expand]
  simp only [Matrix.mul_add, Matrix.add_mul]
  have hz1 : (B.calUS_level ℓ)ᴴ * (B.calUS_level ℓ * M_SR * (B.calVR_level ℓ)ᴴ) *
      B.calVS_level ℓ = 0 := by
    calc
      _ = (B.calUS_level ℓ)ᴴ * B.calUS_level ℓ * M_SR *
            ((B.calVR_level ℓ)ᴴ * B.calVS_level ℓ) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hV, Matrix.mul_zero]
  have hz2 : (B.calUS_level ℓ)ᴴ * (B.calUR_level ℓ * M_RS * (B.calVS_level ℓ)ᴴ) *
      B.calVS_level ℓ = 0 := by
    calc
      _ = ((B.calUS_level ℓ)ᴴ * B.calUR_level ℓ) * M_RS * (B.calVS_level ℓ)ᴴ *
            B.calVS_level ℓ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hU, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
  have hz3 : (B.calUS_level ℓ)ᴴ * (B.calUR_level ℓ * M_RR * (B.calVR_level ℓ)ᴴ) *
      B.calVS_level ℓ = 0 := by
    calc
      _ = ((B.calUS_level ℓ)ᴴ * B.calUR_level ℓ) * M_RR * (B.calVR_level ℓ)ᴴ *
            B.calVS_level ℓ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hU, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
  rw [hz1, hz2, hz3, add_zero, add_zero]

/-- The level-`ℓ` surviving block of the exact level difference `levelDiff ℓ A` vanishes under
nested orthonormal box bases. -/
theorem calUS_level_conjTranspose_mul_levelDiff_eq_zero {ℓ₀ ℓ : ℕ}
    (hOrth : B.IsOrthonormal ℓ₀) (hℓ₀ : ℓ₀ ≤ ℓ) (hℓ : ℓ ≤ T.L)
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) :
    (B.calUS_level ℓ)ᴴ * B.levelDiff ℓ A * B.calVS_level ℓ = 0 := by
  have hUS : (B.calUS_level ℓ)ᴴ * B.calUS_level ℓ = 1 :=
    isOrthonormalCols_iff.mp (B.calUS_UR_level_orthogonality hOrth hℓ₀).1
  have hVS : (B.calVS_level ℓ)ᴴ * B.calVS_level ℓ = 1 :=
    isOrthonormalCols_iff.mp (B.calVS_VR_level_orthogonality hOrth hℓ₀).1
  have hW0 : (B.calUS_level ℓ)ᴴ * B.levelApprox ℓ A * B.calVS_level ℓ = B.levelCore ℓ A := by
    rw [B.levelApprox_of_le hℓ]
    calc
      _ = ((B.calUS_level ℓ)ᴴ * B.calUS_level ℓ) * B.levelCore ℓ A *
            ((B.calVS_level ℓ)ᴴ * B.calVS_level ℓ) := by simp only [Matrix.mul_assoc]
      _ = B.levelCore ℓ A := by rw [hUS, hVS, Matrix.one_mul, Matrix.mul_one]
  have hW1 : (B.calUS_level ℓ)ᴴ * B.levelApprox (ℓ + 1) A * B.calVS_level ℓ = B.levelCore ℓ A := by
    rcases eq_or_lt_of_le hℓ with rfl | hlt
    · rw [B.levelApprox_succ_L, B.levelCore_def]
    · obtain ⟨TU, hTU⟩ := B.exists_calUS_factor_of_le (by omega : ℓ ≤ ℓ + 1)
      obtain ⟨TV, hTV⟩ := B.exists_calVS_factor_of_le (by omega : ℓ ≤ ℓ + 1)
      have hUS1 : (B.calUS_level (ℓ + 1))ᴴ * B.calUS_level (ℓ + 1) = 1 :=
        isOrthonormalCols_iff.mp (B.calUS_UR_level_orthogonality hOrth (by omega)).1
      have hVS1 : (B.calVS_level (ℓ + 1))ᴴ * B.calVS_level (ℓ + 1) = 1 :=
        isOrthonormalCols_iff.mp (B.calVS_VR_level_orthogonality hOrth (by omega)).1
      have hL : (B.calUS_level ℓ)ᴴ * B.calUS_level (ℓ + 1) * (B.calUS_level (ℓ + 1))ᴴ =
          (B.calUS_level ℓ)ᴴ := by
        calc
          _ = TUᴴ * ((B.calUS_level (ℓ + 1))ᴴ * B.calUS_level (ℓ + 1)) *
                (B.calUS_level (ℓ + 1))ᴴ := by
              rw [hTU, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
          _ = (B.calUS_level ℓ)ᴴ := by rw [hUS1, Matrix.mul_one, ← Matrix.conjTranspose_mul, ← hTU]
      have hR : B.calVS_level (ℓ + 1) * (B.calVS_level (ℓ + 1))ᴴ * B.calVS_level ℓ =
          B.calVS_level ℓ := by
        calc
          _ = B.calVS_level (ℓ + 1) *
                ((B.calVS_level (ℓ + 1))ᴴ * B.calVS_level (ℓ + 1)) * TV := by
              rw [hTV]; simp only [Matrix.mul_assoc]
          _ = B.calVS_level ℓ := by rw [hVS1, Matrix.mul_one, ← hTV]
      rw [B.levelApprox_of_le (by omega), B.levelCore_def (ℓ + 1), B.levelCore_def ℓ]
      calc
        _ = ((B.calUS_level ℓ)ᴴ * B.calUS_level (ℓ + 1) * (B.calUS_level (ℓ + 1))ᴴ) * A *
              (B.calVS_level (ℓ + 1) * (B.calVS_level (ℓ + 1))ᴴ * B.calVS_level ℓ) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hL, hR]
  rw [B.levelDiff_def, Matrix.mul_sub, Matrix.sub_mul, hW1, hW0, sub_self]

/-- Cross-level Frobenius orthogonality between `levelApprox ℓ' A` and `levelDiff ℓ A`
for `ℓ₀ ≤ ℓ' ≤ ℓ ≤ T.L` under nested orthonormal box bases. -/
theorem inner_levelApprox_levelDiff_eq_zero {ℓ₀ ℓ' ℓ : ℕ}
    (hOrth : B.IsOrthonormal ℓ₀) (hℓ₀ : ℓ₀ ≤ ℓ') (hle : ℓ' ≤ ℓ) (hℓ : ℓ ≤ T.L)
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) :
    ⟪B.levelApprox ℓ' A, B.levelDiff ℓ A⟫_𝕜 = 0 := by
  obtain ⟨C, hC⟩ := B.exists_surv_core_of_levelApprox_le hle (hle.trans hℓ) A
  rw [hC]
  exact B.frobenius_inner_calUS_level_mul_eq_zero C
    (B.calUS_level_conjTranspose_mul_levelDiff_eq_zero hOrth (hℓ₀.trans hle) hℓ A)

/-- Mutual Frobenius orthogonality of the exact level contributions `levelDiff ℓ A` across levels
`ℓ ∈ [ℓ₀, T.L]` under nested orthonormal box bases. -/
theorem pairwise_orthogonal_levelDiff {ℓ₀ : ℕ} (hOrth : B.IsOrthonormal ℓ₀)
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) :
    (Finset.Ico ℓ₀ (T.L + 1) : Set ℕ).Pairwise fun ℓ₁ ℓ₂ ↦
      ⟪B.levelDiff ℓ₁ A, B.levelDiff ℓ₂ A⟫_𝕜 = 0 := by
  have hlt : ∀ {a b}, a ∈ Finset.Ico ℓ₀ (T.L + 1) → b ∈ Finset.Ico ℓ₀ (T.L + 1) →
      a < b → ⟪B.levelDiff a A, B.levelDiff b A⟫_𝕜 = 0 := by
    intro a b ha hb hab
    rw [Finset.mem_Ico] at ha hb
    obtain ⟨C, hC⟩ := B.exists_surv_core_of_levelDiff_lt hab (by omega) A
    rw [hC]
    exact B.frobenius_inner_calUS_level_mul_eq_zero C
      (B.calUS_level_conjTranspose_mul_levelDiff_eq_zero hOrth hb.1 (by omega) A)
  intro a ha b hb hne
  rcases lt_trichotomy a b with h | rfl | h
  · exact hlt ha hb h
  · exact (hne rfl).elim
  · rw [← inner_conj_symm, hlt hb ha h, map_zero]

/-- Pythagorean Frobenius-norm decomposition of `A` into the terminal approximation
`levelApprox ℓ₀ A` and the exact level differences `levelDiff ℓ A`. -/
theorem frobenius_norm_sq_multilevel_telescope {ℓ₀ : ℕ} (hOrth : B.IsOrthonormal ℓ₀)
    (hℓ₀ : ℓ₀ ≤ T.L) (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) :
    ‖A‖ ^ 2 = ‖B.levelApprox ℓ₀ A‖ ^ 2 + ∑ ℓ ∈ Finset.Ico ℓ₀ (T.L + 1), ‖B.levelDiff ℓ A‖ ^ 2 := by
  conv_lhs => rw [B.multilevel_telescope (by omega : ℓ₀ ≤ T.L + 1) A]
  refine frobenius_norm_add_sum_sq_of_orthogonal _ _ _ (fun ℓ hℓ ↦ ?_)
    (B.pairwise_orthogonal_levelDiff hOrth A)
  rw [Finset.mem_Ico] at hℓ
  exact B.inner_levelApprox_levelDiff_eq_zero hOrth le_rfl hℓ.1 (by omega) A

/-- Cross-level Frobenius orthogonality between any surviving-coordinate matrix at level `ℓ' ≤ ℓ`
and any zero-`SS` matrix `levelZeroSSMatrix ℓ M_SR M_RS M_RR` at level `ℓ`. -/
theorem inner_calUS_level_levelZeroSSMatrix_eq_zero {ℓ₀ ℓ' ℓ : ℕ}
    (hOrth : B.IsOrthonormal ℓ₀) (hℓ₀ : ℓ₀ ≤ ℓ') (hle : ℓ' ≤ ℓ)
    (C' : Matrix (LevelSurvIdx T PhysIdx k ℓ') (LevelSurvIdx T PhysIdx k ℓ') 𝕜)
    (M_SR : Matrix (LevelSurvIdx T PhysIdx k ℓ) (LevelResIdx T ResIdx ℓ) 𝕜)
    (M_RS : Matrix (LevelResIdx T ResIdx ℓ) (LevelSurvIdx T PhysIdx k ℓ) 𝕜)
    (M_RR : Matrix (LevelResIdx T ResIdx ℓ) (LevelResIdx T ResIdx ℓ) 𝕜) :
    ⟪B.calUS_level ℓ' * C' * (B.calVS_level ℓ')ᴴ,
      B.levelZeroSSMatrix ℓ M_SR M_RS M_RR⟫_𝕜 = 0 := by
  obtain ⟨TU, hTU⟩ := B.exists_calUS_factor_of_le hle
  obtain ⟨TV, hTV⟩ := B.exists_calVS_factor_of_le hle
  have hrew : B.calUS_level ℓ' * C' * (B.calVS_level ℓ')ᴴ =
      B.calUS_level ℓ * (TU * C' * TVᴴ) * (B.calVS_level ℓ)ᴴ := by
    rw [hTU, hTV]; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hrew]
  exact B.frobenius_inner_calUS_level_mul_eq_zero _
    (B.calUS_level_conjTranspose_mul_levelZeroSSMatrix_eq_zero hOrth (hℓ₀.trans hle)
      M_SR M_RS M_RR)

/-- Cross-level Frobenius orthogonality for arbitrary retained or recovered levelwise
zero-`SS` contributions `levelZeroSSMatrix ℓ (M_SR ℓ) (M_RS ℓ) (M_RR ℓ)`. -/
theorem pairwise_orthogonal_levelZeroSSMatrix {ℓ₀ : ℕ} (hOrth : B.IsOrthonormal ℓ₀)
    (M_SR : ∀ ℓ, Matrix (LevelSurvIdx T PhysIdx k ℓ) (LevelResIdx T ResIdx ℓ) 𝕜)
    (M_RS : ∀ ℓ, Matrix (LevelResIdx T ResIdx ℓ) (LevelSurvIdx T PhysIdx k ℓ) 𝕜)
    (M_RR : ∀ ℓ, Matrix (LevelResIdx T ResIdx ℓ) (LevelResIdx T ResIdx ℓ) 𝕜) :
    (Finset.Ico ℓ₀ (T.L + 1) : Set ℕ).Pairwise fun ℓ₁ ℓ₂ ↦
      ⟪B.levelZeroSSMatrix ℓ₁ (M_SR ℓ₁) (M_RS ℓ₁) (M_RR ℓ₁),
        B.levelZeroSSMatrix ℓ₂ (M_SR ℓ₂) (M_RS ℓ₂) (M_RR ℓ₂)⟫_𝕜 = 0 := by
  have hlt : ∀ {a b}, a ∈ Finset.Ico ℓ₀ (T.L + 1) → b ∈ Finset.Ico ℓ₀ (T.L + 1) →
      a < b → ⟪B.levelZeroSSMatrix a (M_SR a) (M_RS a) (M_RR a),
        B.levelZeroSSMatrix b (M_SR b) (M_RS b) (M_RR b)⟫_𝕜 = 0 := by
    intro a b ha hb hab
    rw [Finset.mem_Ico] at ha hb
    obtain ⟨C, hC⟩ := B.exists_surv_core_of_calU_completed_lt hab
      (Matrix.fromBlocks 0 (M_SR a) (M_RS a) (M_RR a))
    rw [B.levelZeroSSMatrix_def a, hC]
    exact B.frobenius_inner_calUS_level_mul_eq_zero C
      (B.calUS_level_conjTranspose_mul_levelZeroSSMatrix_eq_zero hOrth hb.1
        (M_SR b) (M_RS b) (M_RR b))
  intro a ha b hb hne
  rcases lt_trichotomy a b with h | rfl | h
  · exact hlt ha hb h
  · exact (hne rfl).elim
  · rw [← inner_conj_symm, hlt hb ha h, map_zero]

/-- Pythagorean Frobenius-norm identity for any assembled $\mathcal{H}^2$ representation
under nested orthonormal box bases. -/
theorem frobenius_norm_sq_assembledH2 (N : LevelNear T) (hOrth : B.IsOrthonormal N.ℓ₀)
    (C : StoredH2Coeffs T N PhysIdx k ResIdx 𝕜) :
    ‖B.assembledH2 N C‖ ^ 2 = ‖C.C_term‖ ^ 2 +
      ∑ ℓ ∈ Finset.Ico N.ℓ₀ (T.L + 1),
        ‖B.levelZeroSSMatrix ℓ (C.levelSR ℓ) (C.levelRS ℓ) (C.levelRR ℓ)‖ ^ 2 := by
  rw [B.assembledH2_def, frobenius_norm_add_sum_sq_of_orthogonal _ _ _
    (fun ℓ hℓ ↦ B.inner_calUS_level_levelZeroSSMatrix_eq_zero hOrth le_rfl
      (Finset.mem_Ico.mp hℓ).1 C.C_term _ _ _)
    (B.pairwise_orthogonal_levelZeroSSMatrix hOrth C.levelSR C.levelRS C.levelRR)]
  rw [frobenius_norm_conj_of_orthonormalCols
    (B.calUS_UR_level_orthogonality hOrth le_rfl).1
    (B.calVS_VR_level_orthogonality hOrth le_rfl).1]

/-- Cross-level Frobenius orthogonality of the levelwise errors
`levelDiff ℓ A - levelZeroSSMatrix ℓ (M_SR ℓ) (M_RS ℓ) (M_RR ℓ)`. -/
theorem pairwise_orthogonal_levelDiff_sub_levelZeroSSMatrix {ℓ₀ : ℕ}
    (hOrth : B.IsOrthonormal ℓ₀)
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜)
    (M_SR : ∀ ℓ, Matrix (LevelSurvIdx T PhysIdx k ℓ) (LevelResIdx T ResIdx ℓ) 𝕜)
    (M_RS : ∀ ℓ, Matrix (LevelResIdx T ResIdx ℓ) (LevelSurvIdx T PhysIdx k ℓ) 𝕜)
    (M_RR : ∀ ℓ, Matrix (LevelResIdx T ResIdx ℓ) (LevelResIdx T ResIdx ℓ) 𝕜) :
    (Finset.Ico ℓ₀ (T.L + 1) : Set ℕ).Pairwise fun ℓ₁ ℓ₂ ↦
      ⟪B.levelDiff ℓ₁ A - B.levelZeroSSMatrix ℓ₁ (M_SR ℓ₁) (M_RS ℓ₁) (M_RR ℓ₁),
        B.levelDiff ℓ₂ A - B.levelZeroSSMatrix ℓ₂ (M_SR ℓ₂) (M_RS ℓ₂) (M_RR ℓ₂)⟫_𝕜 = 0 := by
  have hlt : ∀ {a b}, a ∈ Finset.Ico ℓ₀ (T.L + 1) → b ∈ Finset.Ico ℓ₀ (T.L + 1) →
      a < b →
      ⟪B.levelDiff a A - B.levelZeroSSMatrix a (M_SR a) (M_RS a) (M_RR a),
        B.levelDiff b A - B.levelZeroSSMatrix b (M_SR b) (M_RS b) (M_RR b)⟫_𝕜 = 0 := by
    intro a b ha hb hab
    rw [Finset.mem_Ico] at ha hb
    obtain ⟨C₁, hC₁⟩ := B.exists_surv_core_of_levelDiff_lt hab (by omega) A
    obtain ⟨C₂, hC₂⟩ := B.exists_surv_core_of_calU_completed_lt hab
      (Matrix.fromBlocks 0 (M_SR a) (M_RS a) (M_RR a))
    have hL : B.levelDiff a A - B.levelZeroSSMatrix a (M_SR a) (M_RS a) (M_RR a) =
        B.calUS_level b * (C₁ - C₂) * (B.calVS_level b)ᴴ := by
      rw [hC₁, B.levelZeroSSMatrix_def a, hC₂]
      simp only [Matrix.mul_sub, Matrix.sub_mul]
    have hR : (B.calUS_level b)ᴴ *
        (B.levelDiff b A - B.levelZeroSSMatrix b (M_SR b) (M_RS b) (M_RR b)) *
        B.calVS_level b = 0 := by
      rw [Matrix.mul_sub, Matrix.sub_mul,
        B.calUS_level_conjTranspose_mul_levelDiff_eq_zero hOrth hb.1 (by omega) A,
        B.calUS_level_conjTranspose_mul_levelZeroSSMatrix_eq_zero hOrth hb.1
          (M_SR b) (M_RS b) (M_RR b),
        sub_zero]
    rw [hL]
    exact B.frobenius_inner_calUS_level_mul_eq_zero (C₁ - C₂) hR
  intro a ha b hb hne
  rcases lt_trichotomy a b with h | rfl | h
  · exact hlt ha hb h
  · exact (hne rfl).elim
  · rw [← inner_conj_symm, hlt hb ha h, map_zero]

/-- Exact Pythagorean decomposition of the global multilevel error `‖A - B.assembledH2 N C‖ ^ 2`
into the terminal core error and the sum of squared levelwise errors. -/
theorem frobenius_norm_sq_sub_assembledH2 (N : LevelNear T) (hOrth : B.IsOrthonormal N.ℓ₀)
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜)
    (C : StoredH2Coeffs T N PhysIdx k ResIdx 𝕜) :
    ‖A - B.assembledH2 N C‖ ^ 2 =
      ‖B.levelCore N.ℓ₀ A - C.C_term‖ ^ 2 +
        ∑ ℓ ∈ Finset.Ico N.ℓ₀ (T.L + 1),
          ‖B.levelDiff ℓ A -
            B.levelZeroSSMatrix ℓ (C.levelSR ℓ) (C.levelRS ℓ) (C.levelRR ℓ)‖ ^ 2 := by
  have hsplit : A - B.assembledH2 N C =
      B.calUS_level N.ℓ₀ * (B.levelCore N.ℓ₀ A - C.C_term) * (B.calVS_level N.ℓ₀)ᴴ +
        ∑ ℓ ∈ Finset.Ico N.ℓ₀ (T.L + 1),
          (B.levelDiff ℓ A -
            B.levelZeroSSMatrix ℓ (C.levelSR ℓ) (C.levelRS ℓ) (C.levelRR ℓ)) := by
    conv_lhs => rw [B.multilevel_telescope (ℓ₀ := N.ℓ₀) (by have := N.ℓ₀_le; omega) A]
    rw [B.assembledH2_def, B.levelApprox_of_le N.ℓ₀_le, Finset.sum_sub_distrib]
    simp only [Matrix.mul_sub, Matrix.sub_mul]
    abel
  rw [hsplit, frobenius_norm_add_sum_sq_of_orthogonal _ _ _ ?_
    (B.pairwise_orthogonal_levelDiff_sub_levelZeroSSMatrix hOrth A
      C.levelSR C.levelRS C.levelRR)]
  · rw [frobenius_norm_conj_of_orthonormalCols
      (B.calUS_UR_level_orthogonality hOrth le_rfl).1
      (B.calVS_VR_level_orthogonality hOrth le_rfl).1]
  · intro ℓ hℓ
    rw [Finset.mem_Ico] at hℓ
    obtain ⟨TU, hTU⟩ := B.exists_calUS_factor_of_le hℓ.1
    obtain ⟨TV, hTV⟩ := B.exists_calVS_factor_of_le hℓ.1
    have hL : B.calUS_level N.ℓ₀ * (B.levelCore N.ℓ₀ A - C.C_term) * (B.calVS_level N.ℓ₀)ᴴ =
        B.calUS_level ℓ * (TU * (B.levelCore N.ℓ₀ A - C.C_term) * TVᴴ) *
          (B.calVS_level ℓ)ᴴ := by
      rw [hTU, hTV]; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have hR : (B.calUS_level ℓ)ᴴ *
        (B.levelDiff ℓ A - B.levelZeroSSMatrix ℓ (C.levelSR ℓ) (C.levelRS ℓ) (C.levelRR ℓ)) *
        B.calVS_level ℓ = 0 := by
      rw [Matrix.mul_sub, Matrix.sub_mul,
        B.calUS_level_conjTranspose_mul_levelDiff_eq_zero hOrth hℓ.1 (by omega) A,
        B.calUS_level_conjTranspose_mul_levelZeroSSMatrix_eq_zero hOrth hℓ.1
          (C.levelSR ℓ) (C.levelRS ℓ) (C.levelRR ℓ),
        sub_zero]
    rw [hL]
    exact B.frobenius_inner_calUS_level_mul_eq_zero _ hR

end NestedBases

end CrossLevelOrthogonality

end Papers.arxiv_2610_04574
