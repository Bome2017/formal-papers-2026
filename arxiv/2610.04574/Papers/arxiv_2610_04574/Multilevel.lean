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

public import Papers.arxiv_2610_04574.MultilevelBase

/-!
# Nested Basis Hierarchy, Telescoping Decomposition, and Completed Coordinates

Incoming and nested box basis hierarchies `NestedBases`, global levelwise operators, exact
multilevel telescoping (`multilevel_telescope`), completed-coordinate identities on same-level
and leaf-box pairs (`levelDiff_boxBlock_completed`, `levelDiff_coarsePair_completed`,
`levelDiff_finePair_completed`), and the stored coefficient representation (`StoredH2Coeffs`,
`assembledH2`) in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_2610_04574.InIdx`, `Papers.arxiv_2610_04574.NestedBases`: incoming index
  type and recursive nested box bases (`calU`, `calV`, `calUS`, `calUR`, `calVS`, `calVR`).
* `Papers.arxiv_2610_04574.NestedBases.levelApprox`,
  `Papers.arxiv_2610_04574.NestedBases.levelDiff`,
  `Papers.arxiv_2610_04574.NestedBases.multilevel_telescope`: levelwise projections and
  exact telescoping decomposition.
* `Papers.arxiv_2610_04574.NestedBases.levelDiff_boxBlock_completed`,
  `Papers.arxiv_2610_04574.NestedBases.levelDiff_coarsePair_completed`,
  `Papers.arxiv_2610_04574.NestedBases.levelDiff_finePair_completed`: completed-coordinate
  block identities with zero `SS` blocks.
* `Papers.arxiv_2610_04574.StoredH2Coeffs`, `Papers.arxiv_2610_04574.NestedBases.assembledH2`,
  `Papers.arxiv_2610_04574.NestedBases.exactStoredH2Coeffs`: stored multilevel representation.

## Source correspondence

Corresponds to `main_flat.tex`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2610_04574

section NestedSection

variable {Box : Type*} [Fintype Box] [DecidableEq Box]

/-- Incoming coordinate index type `InIdx` entering box `τ`. -/
inductive InIdx (T : AdaptiveTree Box) (PhysIdx : T.Leaf → Type*) (k : Box → ℕ) (τ : Box) :
    Type _
  | leaf (h : T.IsLeaf τ) (i : PhysIdx ⟨τ, h⟩) : InIdx T PhysIdx k τ
  | child (h : ¬ T.IsLeaf τ) (ν : T.children τ) (i : Fin (k ν.1)) : InIdx T PhysIdx k τ

/-- Equivalence between leaf incoming indices and physical coordinates `PhysIdx ⟨τ, h⟩`. -/
def inIdxLeafEquiv (T : AdaptiveTree Box) (PhysIdx : T.Leaf → Type*) (k : Box → ℕ)
    {τ : Box} (h : T.IsLeaf τ) : InIdx T PhysIdx k τ ≃ PhysIdx ⟨τ, h⟩ where
  toFun | .leaf _ i => i | .child hnot _ _ => False.elim (hnot h)
  invFun i := .leaf h i
  left_inv x := by cases x with | leaf _ _ => rfl | child hn _ _ => exact (hn h).elim
  right_inv _ := rfl

@[simp, grind =] theorem inIdxLeafEquiv_apply (T : AdaptiveTree Box) (PhysIdx : T.Leaf → Type*)
    (k : Box → ℕ) {τ : Box} (h h' : T.IsLeaf τ) (i : PhysIdx ⟨τ, h'⟩) :
    inIdxLeafEquiv T PhysIdx k h (.leaf h' i) = i := rfl

@[simp, grind =] theorem inIdxLeafEquiv_symm_apply (T : AdaptiveTree Box)
    (PhysIdx : T.Leaf → Type*) (k : Box → ℕ) {τ : Box} (h : T.IsLeaf τ) (i : PhysIdx ⟨τ, h⟩) :
    (inIdxLeafEquiv T PhysIdx k h).symm i = .leaf h i := rfl

/-- Equivalence between nonleaf incoming indices and child surviving coordinates. -/
def inIdxNonleafEquiv (T : AdaptiveTree Box) (PhysIdx : T.Leaf → Type*) (k : Box → ℕ)
    {τ : Box} (h : ¬ T.IsLeaf τ) :
    InIdx T PhysIdx k τ ≃ Σ ν : T.children τ, Fin (k ν.1) where
  toFun | .leaf hL _ => False.elim (h hL) | .child _ ν i => ⟨ν, i⟩
  invFun x := .child h x.1 x.2
  left_inv x := by cases x with | leaf hL _ => exact (h hL).elim | child _ _ _ => rfl
  right_inv x := by cases x; rfl

@[simp, grind =] theorem inIdxNonleafEquiv_apply (T : AdaptiveTree Box) (PhysIdx : T.Leaf → Type*)
    (k : Box → ℕ) {τ : Box} (h h' : ¬ T.IsLeaf τ) (ν : T.children τ) (i : Fin (k ν.1)) :
    inIdxNonleafEquiv T PhysIdx k h (.child h' ν i) = ⟨ν, i⟩ := rfl

@[simp, grind =] theorem inIdxNonleafEquiv_symm_apply (T : AdaptiveTree Box)
    (PhysIdx : T.Leaf → Type*) (k : Box → ℕ) {τ : Box} (h : ¬ T.IsLeaf τ)
    (x : Σ ν : T.children τ, Fin (k ν.1)) :
    (inIdxNonleafEquiv T PhysIdx k h).symm x = .child h x.1 x.2 := rfl

instance instDecidableEqInIdx {T : AdaptiveTree Box} {PhysIdx : T.Leaf → Type*}
    [∀ lf, DecidableEq (PhysIdx lf)] {k : Box → ℕ} {τ : Box} :
    DecidableEq (InIdx T PhysIdx k τ) :=
  if h : T.IsLeaf τ then (inIdxLeafEquiv T PhysIdx k h).decidableEq
  else (inIdxNonleafEquiv T PhysIdx k h).decidableEq

instance instFintypeInIdx (T : AdaptiveTree Box) (PhysIdx : T.Leaf → Type*)
    [∀ lf, Fintype (PhysIdx lf)] (k : Box → ℕ) (τ : Box) :
    Fintype (InIdx T PhysIdx k τ) :=
  if h : T.IsLeaf τ then Fintype.ofEquiv _ (inIdxLeafEquiv T PhysIdx k h).symm
  else Fintype.ofEquiv _ (inIdxNonleafEquiv T PhysIdx k h).symm

/-- Local surviving and residual box transforms `(U_S, U_R, V_S, V_R)` across `T`. -/
structure NestedBases (T : AdaptiveTree Box) (PhysIdx : T.Leaf → Type*)
    [∀ lf, Fintype (PhysIdx lf)] [∀ lf, DecidableEq (PhysIdx lf)]
    (k : Box → ℕ) (ResIdx : Box → Type*)
    [∀ τ, Fintype (ResIdx τ)] [∀ τ, DecidableEq (ResIdx τ)]
    (𝕜 : Type*) [RCLike 𝕜] where
  /-- Local outgoing surviving transform factor `U_{S_τ}`. -/
  U_S : ∀ τ, Matrix (InIdx T PhysIdx k τ) (Fin (k τ)) 𝕜
  /-- Local outgoing residual transform factor `U_{R_τ}`. -/
  U_R : ∀ τ, Matrix (InIdx T PhysIdx k τ) (ResIdx τ) 𝕜
  /-- Local incoming surviving transform factor `V_{S_τ}`. -/
  V_S : ∀ τ, Matrix (InIdx T PhysIdx k τ) (Fin (k τ)) 𝕜
  /-- Local incoming residual transform factor `V_{R_τ}`. -/
  V_R : ∀ τ, Matrix (InIdx T PhysIdx k τ) (ResIdx τ) 𝕜

namespace NestedBases

variable {T : AdaptiveTree Box} {PhysIdx : T.Leaf → Type*}
  [∀ lf, Fintype (PhysIdx lf)] [∀ lf, DecidableEq (PhysIdx lf)]
  {k : Box → ℕ} {ResIdx : Box → Type*}
  [∀ τ, Fintype (ResIdx τ)] [∀ τ, DecidableEq (ResIdx τ)]
  {𝕜 : Type*} [RCLike 𝕜]
  (B : NestedBases T PhysIdx k ResIdx 𝕜)

/-- Swap outgoing and incoming box bases `(U, V) ↦ (V, U)`. -/
def swap : NestedBases T PhysIdx k ResIdx 𝕜 := ⟨B.V_S, B.V_R, B.U_S, B.U_R⟩
@[simp] theorem swap_swap : B.swap.swap = B := by rfl

/-- Completed local outgoing transform `[U_S U_R]`. -/
def U_loc (τ : Box) : Matrix (InIdx T PhysIdx k τ) (Fin (k τ) ⊕ ResIdx τ) 𝕜 :=
  Matrix.fromCols (B.U_S τ) (B.U_R τ)
/-- Completed local incoming transform `[V_S V_R]`. -/
def V_loc (τ : Box) : Matrix (InIdx T PhysIdx k τ) (Fin (k τ) ⊕ ResIdx τ) 𝕜 :=
  Matrix.fromCols (B.V_S τ) (B.V_R τ)

/-- Column-orthonormality of local completed transforms at levels `≥ ℓ₀`. -/
def IsOrthonormal (ℓ₀ : ℕ) : Prop :=
  ∀ τ, ℓ₀ ≤ T.lev τ → IsOrthonormalCols (B.U_loc τ) ∧ IsOrthonormalCols (B.V_loc τ)

/-- Unitarity of local completed transforms at levels `≥ ℓ₀`. -/
def IsUnitaryComplete (ℓ₀ : ℕ) : Prop :=
  ∀ τ, ℓ₀ ≤ T.lev τ → IsUnitaryMatrix (B.U_loc τ) ∧ IsUnitaryMatrix (B.V_loc τ)

theorem IsUnitaryComplete.isOrthonormal {ℓ₀ : ℕ} (h : B.IsUnitaryComplete ℓ₀) :
    B.IsOrthonormal ℓ₀ := fun τ hτ ↦ ⟨(h τ hτ).1.isOrthonormalCols, (h τ hτ).2.isOrthonormalCols⟩

theorem IsOrthonormal.swap {ℓ₀ : ℕ} (h : B.IsOrthonormal ℓ₀) : B.swap.IsOrthonormal ℓ₀ :=
  fun τ hτ ↦ (h τ hτ).symm

theorem IsUnitaryComplete.swap {ℓ₀ : ℕ} (h : B.IsUnitaryComplete ℓ₀) :
    B.swap.IsUnitaryComplete ℓ₀ := fun τ hτ ↦ (h τ hτ).symm

/-- Depth-indexed recursion helper computing incoming physical coordinate map `calU`. -/
def calUAux (B : NestedBases T PhysIdx k ResIdx 𝕜) :
    ℕ → ∀ τ : Box, Matrix (T.BoxPhysIdx PhysIdx τ) (InIdx T PhysIdx k τ) 𝕜
  | 0, _ => 0
  | n + 1, τ =>
    if h : T.IsLeaf τ then
      (1 : Matrix (PhysIdx ⟨τ, h⟩) (PhysIdx ⟨τ, h⟩) 𝕜).submatrix
        (T.leafBoxPhysEquiv PhysIdx ⟨τ, h⟩) (inIdxLeafEquiv T PhysIdx k h)
    else
      (Matrix.blockDiagonal' fun ν : T.children τ ↦ calUAux B n ν.1 * B.U_S ν.1).submatrix
        (T.nonleafBoxPhysEquiv PhysIdx h).symm (inIdxNonleafEquiv T PhysIdx k h)

/-- Recursive physical-to-incoming coordinate map `\mathcal U_τ`. -/
def calU (B : NestedBases T PhysIdx k ResIdx 𝕜) (τ : Box) :
    Matrix (T.BoxPhysIdx PhysIdx τ) (InIdx T PhysIdx k τ) 𝕜 :=
  calUAux B (T.L + 1 - T.lev τ) τ

/-- Recursive physical-to-incoming source map `\mathcal V_τ`. -/
def calV (τ : Box) : Matrix (T.BoxPhysIdx PhysIdx τ) (InIdx T PhysIdx k τ) 𝕜 := B.swap.calU τ
/-- Physical surviving target basis `\mathcal U_{S_τ}`. -/
def calUS (τ : Box) : Matrix (T.BoxPhysIdx PhysIdx τ) (Fin (k τ)) 𝕜 := B.calU τ * B.U_S τ
/-- Physical residual target basis `\mathcal U_{R_τ}`. -/
def calUR (τ : Box) : Matrix (T.BoxPhysIdx PhysIdx τ) (ResIdx τ) 𝕜 := B.calU τ * B.U_R τ
/-- Physical surviving source basis `\mathcal V_{S_τ}`. -/
def calVS (τ : Box) : Matrix (T.BoxPhysIdx PhysIdx τ) (Fin (k τ)) 𝕜 := B.calV τ * B.V_S τ
/-- Physical residual source basis `\mathcal V_{R_τ}`. -/
def calVR (τ : Box) : Matrix (T.BoxPhysIdx PhysIdx τ) (ResIdx τ) 𝕜 := B.calV τ * B.V_R τ

/-- Completed physical target basis `[\mathcal U_{S_τ} \mathcal U_{R_τ}]`. -/
def calU_completed (τ : Box) : Matrix (T.BoxPhysIdx PhysIdx τ) (Fin (k τ) ⊕ ResIdx τ) 𝕜 :=
  Matrix.fromCols (B.calUS τ) (B.calUR τ)
/-- Completed physical source basis `[\mathcal V_{S_τ} \mathcal V_{R_τ}]`. -/
def calV_completed (τ : Box) : Matrix (T.BoxPhysIdx PhysIdx τ) (Fin (k τ) ⊕ ResIdx τ) 𝕜 :=
  Matrix.fromCols (B.calVS τ) (B.calVR τ)

theorem calV_def (τ : Box) : B.calV τ = B.swap.calU τ := rfl
theorem calUS_def (τ : Box) : B.calUS τ = B.calU τ * B.U_S τ := rfl
theorem calUR_def (τ : Box) : B.calUR τ = B.calU τ * B.U_R τ := rfl
theorem calVS_def (τ : Box) : B.calVS τ = B.calV τ * B.V_S τ := rfl
theorem calVR_def (τ : Box) : B.calVR τ = B.calV τ * B.V_R τ := rfl
theorem calU_completed_def (τ : Box) :
    B.calU_completed τ = Matrix.fromCols (B.calUS τ) (B.calUR τ) := rfl
theorem calV_completed_def (τ : Box) :
    B.calV_completed τ = Matrix.fromCols (B.calVS τ) (B.calVR τ) := rfl

@[simp] theorem swap_calU : B.swap.calU = B.calV := by rfl
@[simp] theorem swap_calUS : B.swap.calUS = B.calVS := by rfl
@[simp] theorem swap_calUR : B.swap.calUR = B.calVR := by rfl
@[simp] theorem swap_calU_completed : B.swap.calU_completed = B.calV_completed := by rfl

theorem calU_completed_eq_mul (τ : Box) : B.calU_completed τ = B.calU τ * B.U_loc τ :=
  (Matrix.mul_fromCols (B.calU τ) (B.U_S τ) (B.U_R τ)).symm

theorem calV_completed_eq_mul (τ : Box) : B.calV_completed τ = B.calV τ * B.V_loc τ :=
  (Matrix.mul_fromCols (B.calV τ) (B.V_S τ) (B.V_R τ)).symm

theorem calU_of_isLeaf {τ : Box} (h : T.IsLeaf τ) :
    B.calU τ = (1 : Matrix (PhysIdx ⟨τ, h⟩) (PhysIdx ⟨τ, h⟩) 𝕜).submatrix
      (T.leafBoxPhysEquiv PhysIdx ⟨τ, h⟩) (inIdxLeafEquiv T PhysIdx k h) := by
  have hfuel : T.L + 1 - T.lev τ = (T.L - T.lev τ) + 1 := by have := T.lev_le τ; omega
  rw [calU, hfuel, calUAux]; simp only [h, ↓reduceDIte]

theorem calV_of_isLeaf {τ : Box} (h : T.IsLeaf τ) :
    B.calV τ = (1 : Matrix (PhysIdx ⟨τ, h⟩) (PhysIdx ⟨τ, h⟩) 𝕜).submatrix
      (T.leafBoxPhysEquiv PhysIdx ⟨τ, h⟩) (inIdxLeafEquiv T PhysIdx k h) :=
  B.swap.calU_of_isLeaf h

theorem calU_of_not_isLeaf {τ : Box} (h : ¬ T.IsLeaf τ) :
    B.calU τ = (Matrix.blockDiagonal' fun ν : T.children τ ↦ B.calUS ν.1).submatrix
      (T.nonleafBoxPhysEquiv PhysIdx h).symm (inIdxNonleafEquiv T PhysIdx k h) := by
  have hfuel : T.L + 1 - T.lev τ = (T.L - T.lev τ) + 1 := by have := T.lev_le τ; omega
  rw [calU, hfuel, calUAux]; simp only [h, ↓reduceDIte]
  congr 1; refine congrArg Matrix.blockDiagonal' (funext fun ⟨ν, hν⟩ ↦ ?_)
  have hch : T.L - T.lev τ = T.L + 1 - T.lev ν := by have := T.children_lev hν; omega
  rw [hch]; rfl

theorem calV_of_not_isLeaf {τ : Box} (h : ¬ T.IsLeaf τ) :
    B.calV τ = (Matrix.blockDiagonal' fun ν : T.children τ ↦ B.calVS ν.1).submatrix
      (T.nonleafBoxPhysEquiv PhysIdx h).symm (inIdxNonleafEquiv T PhysIdx k h) :=
  B.swap.calU_of_not_isLeaf h

theorem isUnitaryMatrix_calU_of_isLeaf {τ : Box} (h : T.IsLeaf τ) :
    IsUnitaryMatrix (B.calU τ) := by
  rw [B.calU_of_isLeaf h]; exact (isUnitaryMatrix_one _).submatrix_equiv _ _

theorem isUnitaryMatrix_calV_of_isLeaf {τ : Box} (h : T.IsLeaf τ) :
    IsUnitaryMatrix (B.calV τ) := B.swap.isUnitaryMatrix_calU_of_isLeaf h

theorem isOrthonormalCols_calU {ℓ₀ : ℕ} (hOrth : B.IsOrthonormal ℓ₀) {τ : Box}
    (hτ : ℓ₀ ≤ T.lev τ + 1) : IsOrthonormalCols (B.calU τ) := by
  induction hd : T.L - T.lev τ using Nat.strong_induction_on generalizing τ with
  | _ d ih =>
    by_cases hLeaf : T.IsLeaf τ
    · exact (B.isUnitaryMatrix_calU_of_isLeaf hLeaf).isOrthonormalCols
    · rw [B.calU_of_not_isLeaf hLeaf]
      refine (isOrthonormalCols_blockDiagonal' fun ⟨ν, hν⟩ ↦ ?_).submatrix_equiv _ _
      have := T.children_lev hν; have := T.lev_le ν
      exact (ih (T.L - T.lev ν) (by omega) (by omega) rfl).mul
        ((isOrthonormalCols_fromCols_iff _ _).mp (hOrth ν (by omega)).1).1

theorem isOrthonormalCols_calV {ℓ₀ : ℕ} (hOrth : B.IsOrthonormal ℓ₀) {τ : Box}
    (hτ : ℓ₀ ≤ T.lev τ + 1) : IsOrthonormalCols (B.calV τ) :=
  B.swap.isOrthonormalCols_calU hOrth.swap hτ

theorem isOrthonormalCols_calU_completed {ℓ₀ : ℕ} (hOrth : B.IsOrthonormal ℓ₀) {τ : Box}
    (hτ : ℓ₀ ≤ T.lev τ) :
    IsOrthonormalCols (B.calU_completed τ) ∧ IsOrthonormalCols (B.calV_completed τ) := by
  rw [B.calU_completed_eq_mul, B.calV_completed_eq_mul]
  exact ⟨(B.isOrthonormalCols_calU hOrth (by omega)).mul (hOrth τ hτ).1,
    (B.isOrthonormalCols_calV hOrth (by omega)).mul (hOrth τ hτ).2⟩

/-- Level-`ℓ` incoming coordinate index type across partition boxes. -/
abbrev LevelInIdx (T : AdaptiveTree Box) (PhysIdx : T.Leaf → Type*) (k : Box → ℕ) (ℓ : ℕ) :
    Type _ := Σ τ : T.partitionBoxes ℓ, InIdx T PhysIdx k τ.1

/-- Level-`ℓ` surviving coordinate index type across partition boxes. -/
abbrev LevelSurvIdx (T : AdaptiveTree Box) (PhysIdx : T.Leaf → Type*) (k : Box → ℕ) (ℓ : ℕ) :
    Type _ := Σ τ : T.partitionBoxes ℓ, BoxSurvIdx (T.levelBoxes ℓ) (InIdx T PhysIdx k) k τ.1

/-- Level-`ℓ` residual coordinate index type across partition boxes. -/
abbrev LevelResIdx (T : AdaptiveTree Box) (ResIdx : Box → Type*) (ℓ : ℕ) : Type _ :=
  Σ τ : T.partitionBoxes ℓ, BoxResIdx (T.levelBoxes ℓ) ResIdx τ.1

/-- Level-`ℓ` boxwise outgoing surviving factor (`U_S τ` on `levelBoxes ℓ`, else `I`). -/
def boxSurvFactorU (ℓ : ℕ) (τ : Box) :
    Matrix (InIdx T PhysIdx k τ) (BoxSurvIdx (T.levelBoxes ℓ) (InIdx T PhysIdx k) k τ) 𝕜 :=
  if h : τ ∈ T.levelBoxes ℓ then (B.U_S τ).submatrix id (BoxSurvIdx.compressedEquiv h)
  else (1 : Matrix (InIdx T PhysIdx k τ) (InIdx T PhysIdx k τ) 𝕜).submatrix id
    (BoxSurvIdx.uncompressedEquiv h)

theorem boxSurvFactorU_of_mem {ℓ : ℕ} {τ : Box} (h : τ ∈ T.levelBoxes ℓ) :
    B.boxSurvFactorU ℓ τ = (B.U_S τ).submatrix id (BoxSurvIdx.compressedEquiv h) := by
  simp only [boxSurvFactorU, h, ↓reduceDIte]

theorem boxSurvFactorU_of_not_mem {ℓ : ℕ} {τ : Box} (h : τ ∉ T.levelBoxes ℓ) :
    B.boxSurvFactorU ℓ τ = (1 : Matrix (InIdx T PhysIdx k τ) (InIdx T PhysIdx k τ) 𝕜).submatrix
      id (BoxSurvIdx.uncompressedEquiv h) := by
  simp only [boxSurvFactorU, h, ↓reduceDIte]

/-- Level-`ℓ` boxwise incoming surviving factor (`V_S τ` on `levelBoxes ℓ`, else `I`). -/
def boxSurvFactorV (ℓ : ℕ) (τ : Box) :
    Matrix (InIdx T PhysIdx k τ) (BoxSurvIdx (T.levelBoxes ℓ) (InIdx T PhysIdx k) k τ) 𝕜 :=
  B.swap.boxSurvFactorU ℓ τ

theorem boxSurvFactorV_def (ℓ : ℕ) (τ : Box) :
    B.boxSurvFactorV ℓ τ = B.swap.boxSurvFactorU ℓ τ := rfl

theorem boxSurvFactorV_of_mem {ℓ : ℕ} {τ : Box} (h : τ ∈ T.levelBoxes ℓ) :
    B.boxSurvFactorV ℓ τ = (B.V_S τ).submatrix id (BoxSurvIdx.compressedEquiv h) :=
  B.swap.boxSurvFactorU_of_mem h

theorem boxSurvFactorV_of_not_mem {ℓ : ℕ} {τ : Box} (h : τ ∉ T.levelBoxes ℓ) :
    B.boxSurvFactorV ℓ τ = (1 : Matrix (InIdx T PhysIdx k τ) (InIdx T PhysIdx k τ) 𝕜).submatrix
      id (BoxSurvIdx.uncompressedEquiv h) :=
  B.swap.boxSurvFactorU_of_not_mem h

/-- Level-`ℓ` boxwise outgoing residual factor (`U_R τ` on `levelBoxes ℓ`, empty otherwise). -/
def boxResFactorU (ℓ : ℕ) (τ : Box) :
    Matrix (InIdx T PhysIdx k τ) (BoxResIdx (T.levelBoxes ℓ) ResIdx τ) 𝕜 :=
  if h : τ ∈ T.levelBoxes ℓ then (B.U_R τ).submatrix id (BoxResIdx.compressedEquiv h)
  else Matrix.of fun _ r ↦ (BoxResIdx.isEmpty_of_not_mem h).elim r

/-- Level-`ℓ` boxwise incoming residual factor (`V_R τ` on `levelBoxes ℓ`, empty otherwise). -/
def boxResFactorV (ℓ : ℕ) (τ : Box) :
    Matrix (InIdx T PhysIdx k τ) (BoxResIdx (T.levelBoxes ℓ) ResIdx τ) 𝕜 :=
  B.swap.boxResFactorU ℓ τ

/-- Global physical-to-incoming target coordinate map at level `ℓ`. -/
def calU_level (ℓ : ℕ) : Matrix (T.TotalPhysIdx PhysIdx) (LevelInIdx T PhysIdx k ℓ) 𝕜 :=
  (Matrix.blockDiagonal' fun τ : T.partitionBoxes ℓ ↦ B.calU τ.1).submatrix
    (T.levelPhysEquiv PhysIdx ℓ).symm id

theorem calU_level_def (ℓ : ℕ) : B.calU_level ℓ =
    (Matrix.blockDiagonal' fun τ : T.partitionBoxes ℓ ↦ B.calU τ.1).submatrix
      (T.levelPhysEquiv PhysIdx ℓ).symm id := rfl

/-- Global physical-to-incoming source coordinate map at level `ℓ`. -/
def calV_level (ℓ : ℕ) : Matrix (T.TotalPhysIdx PhysIdx) (LevelInIdx T PhysIdx k ℓ) 𝕜 :=
  B.swap.calU_level ℓ

/-- Block-diagonal level-`ℓ` local outgoing surviving factor. -/
def U_S_level (ℓ : ℕ) : Matrix (LevelInIdx T PhysIdx k ℓ) (LevelSurvIdx T PhysIdx k ℓ) 𝕜 :=
  Matrix.blockDiagonal' fun τ : T.partitionBoxes ℓ ↦ B.boxSurvFactorU ℓ τ.1

/-- Block-diagonal level-`ℓ` local incoming surviving factor. -/
def V_S_level (ℓ : ℕ) : Matrix (LevelInIdx T PhysIdx k ℓ) (LevelSurvIdx T PhysIdx k ℓ) 𝕜 :=
  B.swap.U_S_level ℓ

/-- Block-diagonal level-`ℓ` local outgoing residual factor. -/
def U_R_level (ℓ : ℕ) : Matrix (LevelInIdx T PhysIdx k ℓ) (LevelResIdx T ResIdx ℓ) 𝕜 :=
  Matrix.blockDiagonal' fun τ : T.partitionBoxes ℓ ↦ B.boxResFactorU ℓ τ.1

/-- Block-diagonal level-`ℓ` local incoming residual factor. -/
def V_R_level (ℓ : ℕ) : Matrix (LevelInIdx T PhysIdx k ℓ) (LevelResIdx T ResIdx ℓ) 𝕜 :=
  B.swap.U_R_level ℓ

/-- Global level-`ℓ` physical surviving target basis `\mathcal U_{S_ℓ}`. -/
def calUS_level (ℓ : ℕ) : Matrix (T.TotalPhysIdx PhysIdx) (LevelSurvIdx T PhysIdx k ℓ) 𝕜 :=
  B.calU_level ℓ * B.U_S_level ℓ
/-- Global level-`ℓ` physical surviving source basis `\mathcal V_{S_ℓ}`. -/
def calVS_level (ℓ : ℕ) : Matrix (T.TotalPhysIdx PhysIdx) (LevelSurvIdx T PhysIdx k ℓ) 𝕜 :=
  B.swap.calUS_level ℓ
/-- Global level-`ℓ` physical residual target basis `\mathcal U_{R_ℓ}`. -/
def calUR_level (ℓ : ℕ) : Matrix (T.TotalPhysIdx PhysIdx) (LevelResIdx T ResIdx ℓ) 𝕜 :=
  B.calU_level ℓ * B.U_R_level ℓ
/-- Global level-`ℓ` physical residual source basis `\mathcal V_{R_ℓ}`. -/
def calVR_level (ℓ : ℕ) : Matrix (T.TotalPhysIdx PhysIdx) (LevelResIdx T ResIdx ℓ) 𝕜 :=
  B.swap.calUR_level ℓ

/-- Global level-`ℓ` completed physical target basis `[\mathcal U_{S_ℓ} \mathcal U_{R_ℓ}]`. -/
def calU_completed_level (ℓ : ℕ) :
    Matrix (T.TotalPhysIdx PhysIdx) (LevelSurvIdx T PhysIdx k ℓ ⊕ LevelResIdx T ResIdx ℓ) 𝕜 :=
  Matrix.fromCols (B.calUS_level ℓ) (B.calUR_level ℓ)

/-- Global level-`ℓ` completed physical source basis `[\mathcal V_{S_ℓ} \mathcal V_{R_ℓ}]`. -/
def calV_completed_level (ℓ : ℕ) :
    Matrix (T.TotalPhysIdx PhysIdx) (LevelSurvIdx T PhysIdx k ℓ ⊕ LevelResIdx T ResIdx ℓ) 𝕜 :=
  B.swap.calU_completed_level ℓ

theorem calV_level_def (ℓ : ℕ) : B.calV_level ℓ = B.swap.calU_level ℓ := rfl
theorem calUS_level_def (ℓ : ℕ) : B.calUS_level ℓ = B.calU_level ℓ * B.U_S_level ℓ := rfl
theorem calVS_level_def (ℓ : ℕ) : B.calVS_level ℓ = B.swap.calUS_level ℓ := rfl
theorem calUR_level_def (ℓ : ℕ) : B.calUR_level ℓ = B.calU_level ℓ * B.U_R_level ℓ := rfl
theorem calVR_level_def (ℓ : ℕ) : B.calVR_level ℓ = B.swap.calUR_level ℓ := rfl
theorem calU_completed_level_def (ℓ : ℕ) :
    B.calU_completed_level ℓ = Matrix.fromCols (B.calUS_level ℓ) (B.calUR_level ℓ) := rfl
theorem calV_completed_level_def (ℓ : ℕ) :
    B.calV_completed_level ℓ = Matrix.fromCols (B.calVS_level ℓ) (B.calVR_level ℓ) := by rfl

theorem calU_completed_level_eq (ℓ : ℕ) :
    B.calU_completed_level ℓ =
      B.calU_level ℓ * Matrix.fromCols (B.U_S_level ℓ) (B.U_R_level ℓ) :=
  (Matrix.mul_fromCols (B.calU_level ℓ) (B.U_S_level ℓ) (B.U_R_level ℓ)).symm

theorem calUS_level_eq_blockDiagonal' (ℓ : ℕ) :
    B.calUS_level ℓ =
      (Matrix.blockDiagonal' fun τ : T.partitionBoxes ℓ ↦
        B.calU τ.1 * B.boxSurvFactorU ℓ τ.1).submatrix (T.levelPhysEquiv PhysIdx ℓ).symm id := by
  change (Matrix.blockDiagonal' fun τ : T.partitionBoxes ℓ ↦ B.calU τ.1).submatrix
      (T.levelPhysEquiv PhysIdx ℓ).symm (Equiv.refl _) *
      (B.U_S_level ℓ).submatrix (Equiv.refl _) id = _
  rw [Matrix.submatrix_mul_equiv, U_S_level, ← Matrix.blockDiagonal'_mul]

theorem calUR_level_eq_blockDiagonal' (ℓ : ℕ) :
    B.calUR_level ℓ =
      (Matrix.blockDiagonal' fun τ : T.partitionBoxes ℓ ↦
        B.calU τ.1 * B.boxResFactorU ℓ τ.1).submatrix (T.levelPhysEquiv PhysIdx ℓ).symm id := by
  change (Matrix.blockDiagonal' fun τ : T.partitionBoxes ℓ ↦ B.calU τ.1).submatrix
      (T.levelPhysEquiv PhysIdx ℓ).symm (Equiv.refl _) *
      (B.U_R_level ℓ).submatrix (Equiv.refl _) id = _
  rw [Matrix.submatrix_mul_equiv, U_R_level, ← Matrix.blockDiagonal'_mul]

/-- Equivalence splitting `LevelSurvIdx ℓ ⊕ LevelResIdx ℓ` boxwise over `partitionBoxes ℓ`. -/
def levelSplitColEquiv (ℓ : ℕ) :
    LevelSurvIdx T PhysIdx k ℓ ⊕ LevelResIdx T ResIdx ℓ ≃
      Σ τ : T.partitionBoxes ℓ,
        BoxSurvIdx (T.levelBoxes ℓ) (InIdx T PhysIdx k) k τ.1 ⊕
          BoxResIdx (T.levelBoxes ℓ) ResIdx τ.1 where
  toFun | .inl ⟨τ, s⟩ => ⟨τ, .inl s⟩ | .inr ⟨τ, r⟩ => ⟨τ, .inr r⟩
  invFun | ⟨τ, .inl s⟩ => .inl ⟨τ, s⟩ | ⟨τ, .inr r⟩ => .inr ⟨τ, r⟩
  left_inv := by rintro (⟨τ, s⟩ | ⟨τ, r⟩) <;> rfl
  right_inv := by rintro ⟨τ, s | r⟩ <;> rfl

theorem fromCols_U_level_eq_blockDiagonal' (ℓ : ℕ) :
    Matrix.fromCols (B.U_S_level ℓ) (B.U_R_level ℓ) =
      (Matrix.blockDiagonal' fun τ : T.partitionBoxes ℓ ↦
        Matrix.fromCols (B.boxSurvFactorU ℓ τ.1) (B.boxResFactorU ℓ τ.1)).submatrix
        id (levelSplitColEquiv ℓ) := by
  ext ⟨τ, i⟩ (⟨σ, s⟩ | ⟨σ, r⟩)
  · rcases eq_or_ne τ σ with rfl | hne <;>
      simp [U_S_level, levelSplitColEquiv, Matrix.blockDiagonal'_apply, *]
  · rcases eq_or_ne τ σ with rfl | hne <;>
      simp [U_R_level, levelSplitColEquiv, Matrix.blockDiagonal'_apply, *]

/-- Equivalence splitting compressed box coordinates into `Fin (k τ) ⊕ ResIdx τ`. -/
def boxSplitCompressedEquiv {ℓ : ℕ} {τ : Box} (h : τ ∈ T.levelBoxes ℓ) :
    BoxSurvIdx (T.levelBoxes ℓ) (InIdx T PhysIdx k) k τ ⊕
      BoxResIdx (T.levelBoxes ℓ) ResIdx τ ≃ Fin (k τ) ⊕ ResIdx τ :=
  Equiv.sumCongr (BoxSurvIdx.compressedEquiv h) (BoxResIdx.compressedEquiv h)

/-- Equivalence identifying uncompressed coarser-leaf split coordinates with `InIdx`. -/
def boxSplitUncompressedEquiv {ℓ : ℕ} {τ : Box} (h : τ ∉ T.levelBoxes ℓ) :
    BoxSurvIdx (T.levelBoxes ℓ) (InIdx T PhysIdx k) k τ ⊕
      BoxResIdx (T.levelBoxes ℓ) ResIdx τ ≃ InIdx T PhysIdx k τ where
  toFun | .inl s => BoxSurvIdx.uncompressedEquiv h s
        | .inr r => (BoxResIdx.isEmpty_of_not_mem h).elim r
  invFun i := .inl ((BoxSurvIdx.uncompressedEquiv h).symm i)
  left_inv | .inl s => by simp | .inr r => (BoxResIdx.isEmpty_of_not_mem h).elim r
  right_inv i := by simp

theorem fromCols_boxFactorU_of_mem {ℓ : ℕ} {τ : Box} (h : τ ∈ T.levelBoxes ℓ) :
    Matrix.fromCols (B.boxSurvFactorU ℓ τ) (B.boxResFactorU ℓ τ) =
      (B.U_loc τ).submatrix id (boxSplitCompressedEquiv h) := by
  ext i (s | r) <;> simp [boxSurvFactorU, boxResFactorU, U_loc, boxSplitCompressedEquiv, h]

theorem fromCols_boxFactorU_of_not_mem {ℓ : ℕ} {τ : Box} (h : τ ∉ T.levelBoxes ℓ) :
    Matrix.fromCols (B.boxSurvFactorU ℓ τ) (B.boxResFactorU ℓ τ) =
      (1 : Matrix (InIdx T PhysIdx k τ) (InIdx T PhysIdx k τ) 𝕜).submatrix id
        (boxSplitUncompressedEquiv h) := by
  ext i (s | r)
  · simp [boxSurvFactorU, boxSplitUncompressedEquiv, h]
  · exact (BoxResIdx.isEmpty_of_not_mem h).elim r

theorem isUnitaryMatrix_calU_level_L : IsUnitaryMatrix (B.calU_level T.L) := by
  refine (isUnitaryMatrix_blockDiagonal' fun ⟨τ, hτ⟩ ↦ ?_).submatrix_equiv _ (Equiv.refl _)
  rw [T.partitionBoxes_L, T.mem_leaves_iff] at hτ
  exact B.isUnitaryMatrix_calU_of_isLeaf hτ

theorem isOrthonormalCols_calU_level {ℓ₀ ℓ : ℕ} (hOrth : B.IsOrthonormal ℓ₀) (hℓ : ℓ₀ ≤ ℓ + 1) :
    IsOrthonormalCols (B.calU_level ℓ) := by
  refine (isOrthonormalCols_blockDiagonal' fun ⟨τ, hτ⟩ ↦ ?_).submatrix_equiv _ (Equiv.refl _)
  dsimp only
  rcases T.mem_partitionBoxes_iff.mp hτ with hlev | ⟨hLeaf, _⟩
  · exact B.isOrthonormalCols_calU hOrth (by omega)
  · exact (B.isUnitaryMatrix_calU_of_isLeaf hLeaf).isOrthonormalCols

theorem isOrthonormalCols_fromCols_U_level {ℓ₀ ℓ : ℕ} (hOrth : B.IsOrthonormal ℓ₀)
    (hℓ : ℓ₀ ≤ ℓ) : IsOrthonormalCols (Matrix.fromCols (B.U_S_level ℓ) (B.U_R_level ℓ)) := by
  rw [B.fromCols_U_level_eq_blockDiagonal']
  refine (isOrthonormalCols_blockDiagonal' fun ⟨τ, _⟩ ↦ ?_).submatrix_equiv (Equiv.refl _) _
  dsimp only
  by_cases hm : τ ∈ T.levelBoxes ℓ
  · rw [B.fromCols_boxFactorU_of_mem hm]
    have := T.mem_levelBoxes_iff.mp hm
    exact (hOrth τ (by omega)).1.submatrix_equiv (Equiv.refl _) _
  · rw [B.fromCols_boxFactorU_of_not_mem hm]
    exact (isOrthonormalCols_one _).submatrix_equiv (Equiv.refl _) _

theorem isUnitaryMatrix_fromCols_U_level {ℓ₀ ℓ : ℕ} (hUnit : B.IsUnitaryComplete ℓ₀)
    (hℓ : ℓ₀ ≤ ℓ) : IsUnitaryMatrix (Matrix.fromCols (B.U_S_level ℓ) (B.U_R_level ℓ)) := by
  rw [B.fromCols_U_level_eq_blockDiagonal']
  refine (isUnitaryMatrix_blockDiagonal' fun ⟨τ, _⟩ ↦ ?_).submatrix_equiv (Equiv.refl _) _
  dsimp only
  by_cases hm : τ ∈ T.levelBoxes ℓ
  · rw [B.fromCols_boxFactorU_of_mem hm]
    have := T.mem_levelBoxes_iff.mp hm
    exact (hUnit τ (by omega)).1.submatrix_equiv (Equiv.refl _) _
  · rw [B.fromCols_boxFactorU_of_not_mem hm]
    exact (isUnitaryMatrix_one _).submatrix_equiv (Equiv.refl _) _

theorem isOrthonormalCols_calU_completed_level {ℓ₀ ℓ : ℕ} (hOrth : B.IsOrthonormal ℓ₀)
    (hℓ : ℓ₀ ≤ ℓ) :
    IsOrthonormalCols (B.calU_completed_level ℓ) ∧
      IsOrthonormalCols (B.calV_completed_level ℓ) := by
  have hU : ∀ (B' : NestedBases T PhysIdx k ResIdx 𝕜), B'.IsOrthonormal ℓ₀ →
      IsOrthonormalCols (B'.calU_completed_level ℓ) := fun B' hO ↦ by
    rw [B'.calU_completed_level_eq]
    exact (B'.isOrthonormalCols_calU_level hO (by omega)).mul
      (B'.isOrthonormalCols_fromCols_U_level hO hℓ)
  exact ⟨hU B hOrth, hU B.swap hOrth.swap⟩

theorem calUS_UR_level_orthogonality {ℓ₀ ℓ : ℕ} (hOrth : B.IsOrthonormal ℓ₀) (hℓ : ℓ₀ ≤ ℓ) :
    IsOrthonormalCols (B.calUS_level ℓ) ∧
      (B.calUS_level ℓ)ᴴ * B.calUR_level ℓ = 0 ∧
      IsOrthonormalCols (B.calUR_level ℓ) :=
  (isOrthonormalCols_fromCols_iff _ _).mp (B.isOrthonormalCols_calU_completed_level hOrth hℓ).1

theorem calVS_VR_level_orthogonality {ℓ₀ ℓ : ℕ} (hOrth : B.IsOrthonormal ℓ₀) (hℓ : ℓ₀ ≤ ℓ) :
    IsOrthonormalCols (B.calVS_level ℓ) ∧
      (B.calVS_level ℓ)ᴴ * B.calVR_level ℓ = 0 ∧
      IsOrthonormalCols (B.calVR_level ℓ) :=
  B.swap.calUS_UR_level_orthogonality hOrth.swap hℓ

/-- Canonical map from level-`ℓ` surviving indices to level-`(ℓ - 1)` incoming indices. -/
def survToNextIn {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    LevelSurvIdx T PhysIdx k ℓ → LevelInIdx T PhysIdx k (ℓ - 1)
  | ⟨⟨τ, _⟩, .compressed hm i⟩ =>
    let _ : T.lev τ = ℓ := T.mem_levelBoxes_iff.mp hm
    Option.casesOn (motive := fun o ↦ T.parent τ = o → LevelInIdx T PhysIdx k (ℓ - 1))
      (T.parent τ)
      (fun hp ↦ False.elim (by have := (T.parent_eq_none_iff τ).mp hp; omega))
      (fun ρ hp ↦
        have hmem : τ ∈ T.children ρ := (T.mem_children_iff_parent ρ τ).mpr hp
        have hlevρ : T.lev ρ = ℓ - 1 := by have := T.children_lev hmem; omega
        have hnotLeaf : ¬ T.IsLeaf ρ :=
          T.isLeaf_iff.not.mpr (Finset.nonempty_iff_ne_empty.mp ⟨τ, hmem⟩)
        ⟨⟨ρ, T.mem_partitionBoxes_iff.mpr (Or.inl hlevρ)⟩, .child hnotLeaf ⟨τ, hmem⟩ i⟩)
      rfl
  | ⟨⟨τ, hτ⟩, .uncompressed hnm i⟩ =>
    have hLeafLt := T.mem_sdiff_levelBoxes_iff.mp (Finset.mem_sdiff.mpr ⟨hτ, hnm⟩)
    have hmem' : τ ∈ T.partitionBoxes (ℓ - 1) := by
      rw [T.mem_partitionBoxes_iff]
      rcases eq_or_lt_of_le (by omega : T.lev τ ≤ ℓ - 1) with heq | hlt'
      · exact Or.inl heq
      · exact Or.inr ⟨hLeafLt.1, hlt'⟩
    ⟨⟨τ, hmem'⟩, i⟩

theorem nextInToSurv_aux_mem {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {ρ ν : Box}
    (hρ : ρ ∈ T.partitionBoxes (ℓ - 1)) (hnotLeaf : ¬ T.IsLeaf ρ) (hν : ν ∈ T.children ρ) :
    ν ∈ T.levelBoxes ℓ := by
  have hlevρ : T.lev ρ = ℓ - 1 := by
    rcases T.mem_partitionBoxes_iff.mp hρ with heq | ⟨hL, _⟩
    · exact heq
    · exact False.elim (hnotLeaf hL)
  exact T.mem_levelBoxes_iff.mpr (by have := T.children_lev hν; omega)

theorem nextInToSurv_aux_lt {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {ρ : Box}
    (hρ : ρ ∈ T.partitionBoxes (ℓ - 1)) : T.lev ρ < ℓ := by
  rcases T.mem_partitionBoxes_iff.mp hρ with heq | ⟨_, hlt'⟩ <;> omega

/-- Inverse map from level-`(ℓ - 1)` incoming indices to level-`ℓ` surviving indices. -/
def nextInToSurv {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    LevelInIdx T PhysIdx k (ℓ - 1) → LevelSurvIdx T PhysIdx k ℓ
  | ⟨⟨ρ, hρ⟩, .leaf hLeaf i⟩ =>
    have hlt := nextInToSurv_aux_lt hℓ hρ
    ⟨⟨ρ, T.mem_partitionBoxes_iff.mpr (Or.inr ⟨hLeaf, hlt⟩)⟩,
      .uncompressed (by simp [hlt.ne]) (.leaf hLeaf i)⟩
  | ⟨⟨ρ, hρ⟩, .child hnotLeaf ⟨ν, hν⟩ i⟩ =>
    have hm := nextInToSurv_aux_mem hℓ hρ hnotLeaf hν
    ⟨⟨ν, T.levelBoxes_subset_partitionBoxes ℓ hm⟩, .compressed hm i⟩

/-- Equivalence identifying `LevelSurvIdx ℓ` with `LevelInIdx (ℓ - 1)`. -/
def survToNextInEquiv {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    LevelSurvIdx T PhysIdx k ℓ ≃ LevelInIdx T PhysIdx k (ℓ - 1) where
  toFun := survToNextIn hℓ
  invFun := nextInToSurv hℓ
  left_inv := by
    rintro ⟨⟨τ, hτ⟩, s⟩
    cases s with
    | compressed hm i =>
      dsimp only [survToNextIn]
      have hlev : T.lev τ = ℓ := T.mem_levelBoxes_iff.mp hm
      have hopt : ∀ (o : Option Box) (ho : T.parent τ = o),
          nextInToSurv hℓ (Option.casesOn
            (motive := fun o' ↦ T.parent τ = o' → LevelInIdx T PhysIdx k (ℓ - 1)) o
            (fun hp ↦ False.elim (by have := (T.parent_eq_none_iff τ).mp hp; omega))
            (fun ρ hp ↦
              have hmem := (T.mem_children_iff_parent ρ τ).mpr hp
              have hlevρ : T.lev ρ = ℓ - 1 := by have := T.children_lev hmem; omega
              have hnl : ¬ T.IsLeaf ρ :=
                T.isLeaf_iff.not.mpr (Finset.nonempty_iff_ne_empty.mp ⟨τ, hmem⟩)
              ⟨⟨ρ, T.mem_partitionBoxes_iff.mpr (Or.inl hlevρ)⟩, .child hnl ⟨τ, hmem⟩ i⟩)
            ho) = ⟨⟨τ, hτ⟩, .compressed hm i⟩ := by
        intro o ho; rcases o with _ | ρ
        · exfalso; have := (T.parent_eq_none_iff τ).mp ho; omega
        · rfl
      exact hopt (T.parent τ) rfl
    | uncompressed hnm i =>
      have hLeafLt := T.mem_sdiff_levelBoxes_iff.mp (Finset.mem_sdiff.mpr ⟨hτ, hnm⟩)
      cases i with
      | leaf hL j => rfl
      | child hnot _ _ => exact False.elim (hnot hLeafLt.1)
  right_inv := by
    rintro ⟨⟨ρ, hρ⟩, y⟩
    cases y with
    | leaf hLeaf i => rfl
    | child hnotLeaf ν i =>
      rcases ν with ⟨ν, hν⟩
      dsimp only [nextInToSurv, survToNextIn]
      have hp : T.parent ν = some ρ := (T.mem_children_iff_parent ρ ν).mp hν
      have hlevν : T.lev ν = ℓ := by
        have hlevρ : T.lev ρ = ℓ - 1 := by
          rcases T.mem_partitionBoxes_iff.mp hρ with heq | ⟨hL, _⟩
          · exact heq
          · exact False.elim (hnotLeaf hL)
        have h2 := T.children_lev hν
        exact by rw [h2, hlevρ]; omega
      have hopt : ∀ (o : Option Box) (ho : T.parent ν = o),
          Option.casesOn
            (motive := fun o' ↦ T.parent ν = o' → LevelInIdx T PhysIdx k (ℓ - 1)) o
            (fun hp' ↦ False.elim (by have := (T.parent_eq_none_iff ν).mp hp'; omega))
            (fun ρ' hp' ↦
              have hmem' := (T.mem_children_iff_parent ρ' ν).mpr hp'
              have hlevρ' : T.lev ρ' = ℓ - 1 := by
                have h2 := T.children_lev hmem'; rw [hlevν] at h2; omega
              have hnl' : ¬ T.IsLeaf ρ' :=
                T.isLeaf_iff.not.mpr (Finset.nonempty_iff_ne_empty.mp ⟨ν, hmem'⟩)
              ⟨⟨ρ', T.mem_partitionBoxes_iff.mpr (Or.inl hlevρ')⟩, .child hnl' ⟨ν, hmem'⟩ i⟩)
            ho = ⟨⟨ρ, hρ⟩, .child hnotLeaf ⟨ν, hν⟩ i⟩ := by
        intro o ho; rcases o with _ | ρ'
        · exfalso; have := (T.parent_eq_none_iff ν).mp ho; omega
        · cases hp.symm.trans ho; rfl
      exact hopt (T.parent ν) rfl

omit [∀ lf, Fintype (PhysIdx lf)] [∀ lf, DecidableEq (PhysIdx lf)] in
@[simp] theorem survToNextInEquiv_symm_leaf {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {ρ : Box}
    (hρ : ρ ∈ T.partitionBoxes (ℓ - 1)) (hLeaf : T.IsLeaf ρ) (i : PhysIdx ⟨ρ, hLeaf⟩) :
    (survToNextInEquiv (T := T) (PhysIdx := PhysIdx) (k := k) hℓ).symm
      ⟨⟨ρ, hρ⟩, .leaf hLeaf i⟩ =
      ⟨⟨ρ, T.mem_partitionBoxes_iff.mpr (Or.inr ⟨hLeaf, nextInToSurv_aux_lt hℓ hρ⟩)⟩,
        .uncompressed (by simp [(nextInToSurv_aux_lt hℓ hρ).ne]) (.leaf hLeaf i)⟩ := rfl

omit [∀ lf, Fintype (PhysIdx lf)] [∀ lf, DecidableEq (PhysIdx lf)] in
theorem survToNextInEquiv_symm_child {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {ρ : Box}
    (hρ : ρ ∈ T.partitionBoxes (ℓ - 1)) (hnotLeaf : ¬ T.IsLeaf ρ) (ν : T.children ρ)
    (i : Fin (k ν.1)) :
    (survToNextInEquiv (T := T) (PhysIdx := PhysIdx) (k := k) hℓ).symm
      ⟨⟨ρ, hρ⟩, .child hnotLeaf ν i⟩ =
      ⟨⟨ν.1, T.levelBoxes_subset_partitionBoxes ℓ (nextInToSurv_aux_mem hℓ hρ hnotLeaf ν.2)⟩,
        .compressed (nextInToSurv_aux_mem hℓ hρ hnotLeaf ν.2) i⟩ := rfl

theorem calU_level_sub_one_eq_calUS_level {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    B.calU_level (ℓ - 1) =
      (B.calUS_level ℓ).submatrix id
        (survToNextInEquiv (T := T) (PhysIdx := PhysIdx) (k := k) hℓ).symm := by
  rw [B.calUS_level_eq_blockDiagonal']
  ext ⟨lf, ip⟩ ⟨⟨ρ, hρ⟩, y⟩
  cases y with
  | leaf hLeaf iy =>
    dsimp only at hLeaf iy ⊢
    have hlt : T.lev ρ < ℓ := nextInToSurv_aux_lt hℓ hρ
    have hρℓ : ρ ∈ T.partitionBoxes ℓ := T.mem_partitionBoxes_iff.mpr (Or.inr ⟨hLeaf, hlt⟩)
    have hnm : ρ ∉ T.levelBoxes ℓ := by simp [hlt.ne]
    simp only [calU_level, Matrix.submatrix_apply, id_eq, survToNextInEquiv_symm_leaf]
    by_cases hanc : T.ancestorAt (ℓ - 1) lf.1 = ρ
    · have hlfp : lf ∈ T.descLeaves ρ := hanc ▸ T.mem_descLeaves_ancestorAt_leaf (ℓ - 1) lf
      have hkey₁ := T.levelPhysEquiv_symm_boxPhysIncl PhysIdx hρ ⟨⟨lf, hlfp⟩, ip⟩
      have hkey₂ := T.levelPhysEquiv_symm_boxPhysIncl PhysIdx hρℓ ⟨⟨lf, hlfp⟩, ip⟩
      have hbox : T.boxPhysIncl ρ ⟨⟨lf, hlfp⟩, ip⟩ = ⟨lf, ip⟩ := rfl
      rw [hbox] at hkey₁ hkey₂
      rw [hkey₁, hkey₂, Matrix.blockDiagonal'_apply_eq, Matrix.blockDiagonal'_apply_eq,
        Matrix.mul_apply, Finset.sum_eq_single (InIdx.leaf hLeaf iy)]
      · dsimp only; simp [boxSurvFactorU, hnm, Matrix.one_apply]
      · intro s _ hs
        cases s with
        | leaf hL j =>
          simp only [boxSurvFactorU, hnm, ↓reduceDIte, Matrix.submatrix_apply, id_eq,
            BoxSurvIdx.uncompressedEquiv_apply, Matrix.one_apply]
          have hne : j ≠ iy := fun hj ↦ by subst hj; exact hs rfl
          simp [hne]
        | child hnot _ _ => exact (hnot hLeaf).elim
      · intro habs; exact (habs (Finset.mem_univ _)).elim
    · have hancℓ : T.ancestorAt ℓ lf.1 ≠ ρ := fun h1 ↦ hanc
        (T.eq_ancestorAt_of_mem_partitionBoxes hρ
          (h1 ▸ T.mem_descLeaves_ancestorAt_leaf ℓ lf)).symm
      have hne₁ : ((T.levelPhysEquiv PhysIdx (ℓ - 1)).symm ⟨lf, ip⟩).1 ≠ ⟨ρ, hρ⟩ :=
        fun h ↦ hanc (by simpa [T.levelPhysEquiv_symm_fst] using congrArg Subtype.val h)
      have hne₂ : ((T.levelPhysEquiv PhysIdx ℓ).symm ⟨lf, ip⟩).1 ≠ ⟨ρ, hρℓ⟩ :=
        fun h ↦ hancℓ (by simpa [T.levelPhysEquiv_symm_fst] using congrArg Subtype.val h)
      rw [Matrix.blockDiagonal'_apply_ne (M := fun τ : T.partitionBoxes (ℓ - 1) ↦ B.calU τ.1)
          _ _ hne₁,
        Matrix.blockDiagonal'_apply_ne
          (M := fun τ : T.partitionBoxes ℓ ↦ B.calU τ.1 * B.boxSurvFactorU ℓ τ.1) _ _ hne₂]
  | child hnotLeaf ν iy =>
    rcases ν with ⟨ν, hν⟩
    dsimp only at hnotLeaf hν iy ⊢
    have hm : ν ∈ T.levelBoxes ℓ := nextInToSurv_aux_mem hℓ hρ hnotLeaf hν
    have hνp : ν ∈ T.partitionBoxes ℓ := T.levelBoxes_subset_partitionBoxes ℓ hm
    simp only [calU_level, Matrix.submatrix_apply, id_eq, survToNextInEquiv_symm_child]
    by_cases hancν : T.ancestorAt ℓ lf.1 = ν
    · have hlfν : lf ∈ T.descLeaves ν := hancν ▸ T.mem_descLeaves_ancestorAt_leaf ℓ lf
      have hkey₁ := T.levelPhysEquiv_symm_boxPhysIncl PhysIdx hρ
        (T.nonleafBoxPhysEquiv PhysIdx hnotLeaf ⟨⟨ν, hν⟩, ⟨⟨lf, hlfν⟩, ip⟩⟩)
      have hkey₂ := T.levelPhysEquiv_symm_boxPhysIncl PhysIdx hνp ⟨⟨lf, hlfν⟩, ip⟩
      have hbox₁ : T.boxPhysIncl ρ
          (T.nonleafBoxPhysEquiv PhysIdx hnotLeaf ⟨⟨ν, hν⟩, ⟨⟨lf, hlfν⟩, ip⟩⟩) = ⟨lf, ip⟩ := rfl
      have hbox₂ : T.boxPhysIncl ν ⟨⟨lf, hlfν⟩, ip⟩ = ⟨lf, ip⟩ := rfl
      rw [hbox₁] at hkey₁; rw [hbox₂] at hkey₂
      rw [hkey₁, hkey₂, Matrix.blockDiagonal'_apply_eq, Matrix.blockDiagonal'_apply_eq,
        B.calU_of_not_isLeaf hnotLeaf]
      simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply]
      change Matrix.blockDiagonal' (fun c : T.children ρ ↦ B.calUS c.1)
          ⟨⟨ν, hν⟩, ⟨⟨lf, hlfν⟩, ip⟩⟩ ⟨⟨ν, hν⟩, iy⟩ =
        (B.calU ν * B.boxSurvFactorU ℓ ν) ⟨⟨lf, hlfν⟩, ip⟩ (BoxSurvIdx.compressed hm iy)
      rw [Matrix.blockDiagonal'_apply_eq]
      simp [boxSurvFactorU, hm, calUS, Matrix.mul_apply]
    · have hne₂ : ((T.levelPhysEquiv PhysIdx ℓ).symm ⟨lf, ip⟩).1 ≠ ⟨ν, hνp⟩ := by
        intro h
        have h1 := congrArg Subtype.val h
        rw [T.levelPhysEquiv_symm_fst] at h1
        exact hancν h1
      rw [Matrix.blockDiagonal'_apply_ne
        (M := fun τ : T.partitionBoxes ℓ ↦ B.calU τ.1 * B.boxSurvFactorU ℓ τ.1) _ _ hne₂]
      by_cases hancρ : T.ancestorAt (ℓ - 1) lf.1 = ρ
      · have hlfρ : lf ∈ T.descLeaves ρ := hancρ ▸ T.mem_descLeaves_ancestorAt_leaf (ℓ - 1) lf
        have hkey₁ := T.levelPhysEquiv_symm_boxPhysIncl PhysIdx hρ ⟨⟨lf, hlfρ⟩, ip⟩
        have hbox : T.boxPhysIncl ρ ⟨⟨lf, hlfρ⟩, ip⟩ = ⟨lf, ip⟩ := rfl
        rw [hbox] at hkey₁
        rw [hkey₁, Matrix.blockDiagonal'_apply_eq, B.calU_of_not_isLeaf hnotLeaf]
        simp only [Matrix.submatrix_apply, inIdxNonleafEquiv]
        refine Matrix.blockDiagonal'_apply_ne _ _ _ fun heq ↦ hancν ?_
        have hmemν : lf ∈ T.descLeaves ν := by
          have h1 := ((T.nonleafBoxPhysEquiv PhysIdx hnotLeaf).symm ⟨⟨lf, hlfρ⟩, ip⟩).2.1.2
          have h2 : ((T.nonleafBoxPhysEquiv PhysIdx hnotLeaf).symm ⟨⟨lf, hlfρ⟩, ip⟩).1.1 = ν :=
            congrArg Subtype.val heq
          rwa [← h2]
        exact (T.eq_ancestorAt_of_mem_partitionBoxes hνp hmemν).symm
      · have hne₁ : ((T.levelPhysEquiv PhysIdx (ℓ - 1)).symm ⟨lf, ip⟩).1 ≠ ⟨ρ, hρ⟩ := by
          intro h
          have h1 := congrArg Subtype.val h
          rw [T.levelPhysEquiv_symm_fst] at h1
          exact hancρ h1
        rw [Matrix.blockDiagonal'_apply_ne
          (M := fun τ : T.partitionBoxes (ℓ - 1) ↦ B.calU τ.1) _ _ hne₁]

theorem calV_level_sub_one_eq_calVS_level {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    B.calV_level (ℓ - 1) =
      (B.calVS_level ℓ).submatrix id
        (survToNextInEquiv (T := T) (PhysIdx := PhysIdx) (k := k) hℓ).symm :=
  B.swap.calU_level_sub_one_eq_calUS_level hℓ

theorem calUS_level_sub_one_factor {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    B.calUS_level (ℓ - 1) =
      B.calUS_level ℓ * (B.U_S_level (ℓ - 1)).submatrix
        (survToNextInEquiv (T := T) (PhysIdx := PhysIdx) (k := k) hℓ) id := by
  let e := survToNextInEquiv (T := T) (PhysIdx := PhysIdx) (k := k) hℓ
  calc
    B.calUS_level (ℓ - 1)
      = (B.calUS_level ℓ).submatrix id e.symm *
          (((B.U_S_level (ℓ - 1)).submatrix e id).submatrix e.symm id) := by
        rw [calUS_level, B.calU_level_sub_one_eq_calUS_level hℓ]
        congr 1; ext y j; simp [e]
    _ = B.calUS_level ℓ * (B.U_S_level (ℓ - 1)).submatrix e id := by
        rw [Matrix.submatrix_mul_equiv]; ext p j; rfl

theorem exists_calUS_factor_of_le {ℓ' ℓ : ℕ} (hle : ℓ' ≤ ℓ) :
    ∃ TU : Matrix (LevelSurvIdx T PhysIdx k ℓ) (LevelSurvIdx T PhysIdx k ℓ') 𝕜,
      B.calUS_level ℓ' = B.calUS_level ℓ * TU := by
  induction hdiff : ℓ - ℓ' generalizing ℓ with
  | zero =>
    have heq : ℓ' = ℓ := by omega
    subst heq; exact ⟨1, by simp⟩
  | succ d ih =>
    have h1 : 1 ≤ ℓ := by omega
    obtain ⟨TU', hTU'⟩ := ih (by omega : ℓ' ≤ ℓ - 1) (by omega)
    exact ⟨(B.U_S_level (ℓ - 1)).submatrix (survToNextInEquiv h1) id * TU', by
      rw [hTU', B.calUS_level_sub_one_factor h1, Matrix.mul_assoc]⟩

theorem exists_calVS_factor_of_le {ℓ' ℓ : ℕ} (hle : ℓ' ≤ ℓ) :
    ∃ TV : Matrix (LevelSurvIdx T PhysIdx k ℓ) (LevelSurvIdx T PhysIdx k ℓ') 𝕜,
      B.calVS_level ℓ' = B.calVS_level ℓ * TV :=
  B.swap.exists_calUS_factor_of_le hle

/-- Level-`ℓ` surviving core matrix `C_{S_ℓ, S_ℓ}`. -/
def levelCore (ℓ : ℕ) (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) :
    Matrix (LevelSurvIdx T PhysIdx k ℓ) (LevelSurvIdx T PhysIdx k ℓ) 𝕜 :=
  (B.calUS_level ℓ)ᴴ * A * B.calVS_level ℓ

theorem levelCore_def (ℓ : ℕ) (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) :
    B.levelCore ℓ A = (B.calUS_level ℓ)ᴴ * A * B.calVS_level ℓ := rfl

/-- Level-`ℓ` incoming core matrix `C_{S_{ℓ+1}, S_{ℓ+1}}`. -/
def incomingCore (ℓ : ℕ) (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) :
    Matrix (LevelInIdx T PhysIdx k ℓ) (LevelInIdx T PhysIdx k ℓ) 𝕜 :=
  (B.calU_level ℓ)ᴴ * A * B.calV_level ℓ

theorem incomingCore_def (ℓ : ℕ)
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) :
    B.incomingCore ℓ A = (B.calU_level ℓ)ᴴ * A * B.calV_level ℓ := rfl

/-- Level-`ℓ` physical approximation `W_ℓ` (`A` for `ℓ > T.L`). -/
def levelApprox (ℓ : ℕ) (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) :
    Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜 :=
  if ℓ ≤ T.L then B.calUS_level ℓ * B.levelCore ℓ A * (B.calVS_level ℓ)ᴴ else A

@[simp] theorem levelApprox_of_le {ℓ : ℕ} (hℓ : ℓ ≤ T.L)
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) :
    B.levelApprox ℓ A = B.calUS_level ℓ * B.levelCore ℓ A * (B.calVS_level ℓ)ᴴ := by
  rw [levelApprox]; simp [hℓ]

@[simp] theorem levelApprox_of_gt {ℓ : ℕ} (hℓ : T.L < ℓ)
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) :
    B.levelApprox ℓ A = A := by
  rw [levelApprox, ite_eq_right_iff.mpr fun h ↦ by omega]

theorem levelApprox_succ_L
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) :
    B.levelApprox (T.L + 1) A = A := by
  rw [levelApprox]; split_ifs with h
  · omega
  · rfl

theorem levelApprox_succ_eq_incoming {ℓ : ℕ} (hℓ : ℓ ≤ T.L)
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) :
    B.levelApprox (ℓ + 1) A = B.calU_level ℓ * B.incomingCore ℓ A * (B.calV_level ℓ)ᴴ := by
  rcases eq_or_lt_of_le hℓ with rfl | hlt
  · rw [B.levelApprox_succ_L]
    have hU := B.isUnitaryMatrix_calU_level_L
    have hV := B.swap.isUnitaryMatrix_calU_level_L
    simp only [incomingCore, calV_level]
    calc
      A = (B.calU_level T.L * (B.calU_level T.L)ᴴ) * A *
            (B.swap.calU_level T.L * (B.swap.calU_level T.L)ᴴ) := by
        rw [(isUnitaryMatrix_iff.mp hU).2, (isUnitaryMatrix_iff.mp hV).2,
          Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  · have h1 : 1 ≤ ℓ + 1 := by omega
    rw [B.levelApprox_of_le (by omega)]
    have hU : B.calU_level ℓ = (B.calUS_level (ℓ + 1)).submatrix id
        (survToNextInEquiv (T := T) (PhysIdx := PhysIdx) (k := k) h1).symm :=
      B.calU_level_sub_one_eq_calUS_level h1
    have hV : B.calV_level ℓ = (B.calVS_level (ℓ + 1)).submatrix id
        (survToNextInEquiv (T := T) (PhysIdx := PhysIdx) (k := k) h1).symm :=
      B.calV_level_sub_one_eq_calVS_level h1
    let e := (survToNextInEquiv (T := T) (PhysIdx := PhysIdx) (k := k) h1).symm
    have hCore : B.incomingCore ℓ A = (B.levelCore (ℓ + 1) A).submatrix e e := by
      rw [incomingCore, hU, hV, Matrix.conjTranspose_submatrix]; rfl
    rw [hU, hV, hCore, Matrix.conjTranspose_submatrix]
    ext p q
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply, id_eq]
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact congrArg (· * star (B.calVS_level (ℓ + 1) q (e j))) (e.sum_comp _).symm

/-- Level-`ℓ` difference contribution `D_ℓ = W_{ℓ+1} - W_ℓ`. -/
def levelDiff (ℓ : ℕ) (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) :
    Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜 :=
  B.levelApprox (ℓ + 1) A - B.levelApprox ℓ A

theorem levelDiff_def (ℓ : ℕ) (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) :
    B.levelDiff ℓ A = B.levelApprox (ℓ + 1) A - B.levelApprox ℓ A := rfl

theorem multilevel_telescope {ℓ₀ : ℕ} (hℓ₀ : ℓ₀ ≤ T.L + 1)
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) :
    A = B.levelApprox ℓ₀ A + ∑ ℓ ∈ Finset.Ico ℓ₀ (T.L + 1), B.levelDiff ℓ A := by
  have hsum : ∑ ℓ ∈ Finset.Ico ℓ₀ (T.L + 1), B.levelDiff ℓ A =
      B.levelApprox (T.L + 1) A - B.levelApprox ℓ₀ A :=
    Finset.sum_Ico_sub (fun ℓ ↦ B.levelApprox ℓ A) hℓ₀
  rw [hsum, B.levelApprox_succ_L, add_sub_cancel]

/-- Exact level-`ℓ` surviving-residual block `C_{S_ℓ, R_ℓ}`. -/
def levelCoreSR (ℓ : ℕ) (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) :
    Matrix (LevelSurvIdx T PhysIdx k ℓ) (LevelResIdx T ResIdx ℓ) 𝕜 :=
  (B.calUS_level ℓ)ᴴ * A * B.calVR_level ℓ

/-- Exact level-`ℓ` residual-surviving block `C_{R_ℓ, S_ℓ}`. -/
def levelCoreRS (ℓ : ℕ) (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) :
    Matrix (LevelResIdx T ResIdx ℓ) (LevelSurvIdx T PhysIdx k ℓ) 𝕜 :=
  (B.calUR_level ℓ)ᴴ * A * B.calVS_level ℓ

/-- Exact level-`ℓ` residual-residual block `C_{R_ℓ, R_ℓ}`. -/
def levelCoreRR (ℓ : ℕ) (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) :
    Matrix (LevelResIdx T ResIdx ℓ) (LevelResIdx T ResIdx ℓ) 𝕜 :=
  (B.calUR_level ℓ)ᴴ * A * B.calVR_level ℓ

/-- Physical matrix contribution at level `ℓ` with zero `SS` block and blocks `M_SR`, `M_RS`,
`M_RR`. -/
def levelZeroSSMatrix (ℓ : ℕ)
    (M_SR : Matrix (LevelSurvIdx T PhysIdx k ℓ) (LevelResIdx T ResIdx ℓ) 𝕜)
    (M_RS : Matrix (LevelResIdx T ResIdx ℓ) (LevelSurvIdx T PhysIdx k ℓ) 𝕜)
    (M_RR : Matrix (LevelResIdx T ResIdx ℓ) (LevelResIdx T ResIdx ℓ) 𝕜) :
    Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜 :=
  B.calU_completed_level ℓ * Matrix.fromBlocks 0 M_SR M_RS M_RR * (B.calV_completed_level ℓ)ᴴ

theorem levelZeroSSMatrix_def (ℓ : ℕ)
    (M_SR : Matrix (LevelSurvIdx T PhysIdx k ℓ) (LevelResIdx T ResIdx ℓ) 𝕜)
    (M_RS : Matrix (LevelResIdx T ResIdx ℓ) (LevelSurvIdx T PhysIdx k ℓ) 𝕜)
    (M_RR : Matrix (LevelResIdx T ResIdx ℓ) (LevelResIdx T ResIdx ℓ) 𝕜) :
    B.levelZeroSSMatrix ℓ M_SR M_RS M_RR =
      B.calU_completed_level ℓ * Matrix.fromBlocks 0 M_SR M_RS M_RR *
        (B.calV_completed_level ℓ)ᴴ := rfl

theorem levelZeroSSMatrix_expand (ℓ : ℕ)
    (M_SR : Matrix (LevelSurvIdx T PhysIdx k ℓ) (LevelResIdx T ResIdx ℓ) 𝕜)
    (M_RS : Matrix (LevelResIdx T ResIdx ℓ) (LevelSurvIdx T PhysIdx k ℓ) 𝕜)
    (M_RR : Matrix (LevelResIdx T ResIdx ℓ) (LevelResIdx T ResIdx ℓ) 𝕜) :
    B.levelZeroSSMatrix ℓ M_SR M_RS M_RR =
      B.calUS_level ℓ * M_SR * (B.calVR_level ℓ)ᴴ +
        B.calUR_level ℓ * M_RS * (B.calVS_level ℓ)ᴴ +
        B.calUR_level ℓ * M_RR * (B.calVR_level ℓ)ᴴ := by
  rw [levelZeroSSMatrix, calU_completed_level, calV_completed_level_def, conjTranspose_fromCols,
    Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows]
  simp only [Matrix.mul_zero, zero_add, Matrix.add_mul]; abel

theorem levelDiff_eq_completed {ℓ₀ ℓ : ℕ} (hUnit : B.IsUnitaryComplete ℓ₀)
    (hℓ₀ : ℓ₀ ≤ ℓ) (hℓ : ℓ ≤ T.L)
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) :
    B.levelDiff ℓ A =
      B.levelZeroSSMatrix ℓ (B.levelCoreSR ℓ A) (B.levelCoreRS ℓ A) (B.levelCoreRR ℓ A) := by
  have hproj : ∀ (B' : NestedBases T PhysIdx k ResIdx 𝕜), B'.IsUnitaryComplete ℓ₀ →
      B'.calUS_level ℓ * (B'.calUS_level ℓ)ᴴ + B'.calUR_level ℓ * (B'.calUR_level ℓ)ᴴ =
        B'.calU_level ℓ * (B'.calU_level ℓ)ᴴ := fun B' hU' ↦ by
    have hUU := ((isUnitaryMatrix_fromCols_iff _ _).mp
      (B'.isUnitaryMatrix_fromCols_U_level hU' hℓ₀)).2.2.2
    calc
      _ = B'.calU_level ℓ *
            (B'.U_S_level ℓ * (B'.U_S_level ℓ)ᴴ + B'.U_R_level ℓ * (B'.U_R_level ℓ)ᴴ) *
            (B'.calU_level ℓ)ᴴ := by
          simp only [calUS_level, calUR_level, Matrix.conjTranspose_mul,
            Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = _ := by rw [hUU, Matrix.mul_one]
  have hW1 : B.levelApprox (ℓ + 1) A =
      (B.calUS_level ℓ * (B.calUS_level ℓ)ᴴ + B.calUR_level ℓ * (B.calUR_level ℓ)ᴴ) * A *
        (B.calVS_level ℓ * (B.calVS_level ℓ)ᴴ + B.calVR_level ℓ * (B.calVR_level ℓ)ᴴ) := by
    change B.levelApprox (ℓ + 1) A =
      (B.calUS_level ℓ * (B.calUS_level ℓ)ᴴ + B.calUR_level ℓ * (B.calUR_level ℓ)ᴴ) * A *
        (B.swap.calUS_level ℓ * (B.swap.calUS_level ℓ)ᴴ +
          B.swap.calUR_level ℓ * (B.swap.calUR_level ℓ)ᴴ)
    rw [hproj B hUnit, hproj B.swap hUnit.swap, B.levelApprox_succ_eq_incoming hℓ]
    simp only [incomingCore, calV_level, Matrix.mul_assoc]
  rw [levelDiff, hW1, B.levelApprox_of_le hℓ, B.levelZeroSSMatrix_expand]
  simp only [levelCore, levelCoreSR, levelCoreRS, levelCoreRR,
    Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
  abel

theorem levelApprox_partitionBoxBlock {ℓ : ℕ} (hℓ : ℓ ≤ T.L) {τ σ : Box}
    (hτ : τ ∈ T.partitionBoxes ℓ) (hσ : σ ∈ T.partitionBoxes ℓ)
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) :
    boxSubblock (B.levelApprox ℓ A) τ σ =
      (B.calU τ * B.boxSurvFactorU ℓ τ) *
        ((B.calU τ * B.boxSurvFactorU ℓ τ)ᴴ * boxSubblock A τ σ *
          (B.calV σ * B.boxSurvFactorV ℓ σ)) *
        (B.calV σ * B.boxSurvFactorV ℓ σ)ᴴ := by
  rw [B.levelApprox_of_le hℓ, levelCore]
  change boxSubblock (B.calUS_level ℓ *
    ((B.calUS_level ℓ)ᴴ * A * B.swap.calUS_level ℓ) * (B.swap.calUS_level ℓ)ᴴ) τ σ = _
  rw [B.calUS_level_eq_blockDiagonal', B.swap.calUS_level_eq_blockDiagonal',
    boxSubblock_level_blockDiagonal' _ _ _ hτ hσ, levelInner_blockDiagonal'_submatrix]
  rfl

theorem levelApprox_boxBlock {ℓ : ℕ} (hℓ : ℓ ≤ T.L) {τ σ : Box}
    (hτ : τ ∈ T.levelBoxes ℓ) (hσ : σ ∈ T.levelBoxes ℓ)
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) :
    boxSubblock (B.levelApprox ℓ A) τ σ =
      B.calUS τ * ((B.calUS τ)ᴴ * boxSubblock A τ σ * B.calVS σ) * (B.calVS σ)ᴴ := by
  rw [B.levelApprox_partitionBoxBlock hℓ (T.levelBoxes_subset_partitionBoxes ℓ hτ)
    (T.levelBoxes_subset_partitionBoxes ℓ hσ)]
  have hfac : ∀ (B' : NestedBases T PhysIdx k ResIdx 𝕜) (b : Box) (hb : b ∈ T.levelBoxes ℓ),
      (B'.calU b * B'.boxSurvFactorU ℓ b) * (B'.calU b * B'.boxSurvFactorU ℓ b)ᴴ =
        B'.calUS b * (B'.calUS b)ᴴ := fun B' b hb ↦ by
    have h1 : B'.calU b * B'.boxSurvFactorU ℓ b =
        (B'.calUS b).submatrix (Equiv.refl _) (BoxSurvIdx.compressedEquiv hb) := by
      simp only [boxSurvFactorU, hb, ↓reduceDIte, calUS]; ext p s; simp [Matrix.mul_apply]
    rw [h1, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]; ext p q; rfl
  calc
    _ = ((B.calU τ * B.boxSurvFactorU ℓ τ) * (B.calU τ * B.boxSurvFactorU ℓ τ)ᴴ) *
          boxSubblock A τ σ *
          ((B.swap.calU σ * B.swap.boxSurvFactorU ℓ σ) *
            (B.swap.calU σ * B.swap.boxSurvFactorU ℓ σ)ᴴ) := by
        simp only [calV, boxSurvFactorV, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by rw [hfac B τ hτ, hfac B.swap σ hσ]; simp only [swap_calUS, Matrix.mul_assoc]

theorem boxSubblock_levelZeroSSMatrix {ℓ : ℕ} {τ σ : Box}
    (hτ : τ ∈ T.partitionBoxes ℓ) (hσ : σ ∈ T.partitionBoxes ℓ)
    (M_SR : Matrix (LevelSurvIdx T PhysIdx k ℓ) (LevelResIdx T ResIdx ℓ) 𝕜)
    (M_RS : Matrix (LevelResIdx T ResIdx ℓ) (LevelSurvIdx T PhysIdx k ℓ) 𝕜)
    (M_RR : Matrix (LevelResIdx T ResIdx ℓ) (LevelResIdx T ResIdx ℓ) 𝕜) :
    boxSubblock (B.levelZeroSSMatrix ℓ M_SR M_RS M_RR) τ σ =
      (B.calU τ * B.boxSurvFactorU ℓ τ) *
          M_SR.submatrix (fun s ↦ ⟨⟨τ, hτ⟩, s⟩) (fun r ↦ ⟨⟨σ, hσ⟩, r⟩) *
          (B.calV σ * B.boxResFactorV ℓ σ)ᴴ +
        (B.calU τ * B.boxResFactorU ℓ τ) *
          M_RS.submatrix (fun r ↦ ⟨⟨τ, hτ⟩, r⟩) (fun s ↦ ⟨⟨σ, hσ⟩, s⟩) *
          (B.calV σ * B.boxSurvFactorV ℓ σ)ᴴ +
        (B.calU τ * B.boxResFactorU ℓ τ) *
          M_RR.submatrix (fun r₁ ↦ ⟨⟨τ, hτ⟩, r₁⟩) (fun r₂ ↦ ⟨⟨σ, hσ⟩, r₂⟩) *
          (B.calV σ * B.boxResFactorV ℓ σ)ᴴ := by
  rw [B.levelZeroSSMatrix_expand, boxSubblock_add, boxSubblock_add]
  change boxSubblock (B.calUS_level ℓ * M_SR * (B.swap.calUR_level ℓ)ᴴ) τ σ +
    boxSubblock (B.calUR_level ℓ * M_RS * (B.swap.calUS_level ℓ)ᴴ) τ σ +
    boxSubblock (B.calUR_level ℓ * M_RR * (B.swap.calUR_level ℓ)ᴴ) τ σ = _
  rw [B.calUS_level_eq_blockDiagonal', B.calUR_level_eq_blockDiagonal',
    B.swap.calUS_level_eq_blockDiagonal', B.swap.calUR_level_eq_blockDiagonal',
    boxSubblock_level_blockDiagonal' _ _ M_SR hτ hσ,
    boxSubblock_level_blockDiagonal' _ _ M_RS hτ hσ,
    boxSubblock_level_blockDiagonal' _ _ M_RR hτ hσ]
  rfl

theorem calUS_submatrix_compressed {ℓ : ℕ} {b : Box} (hb : b ∈ T.levelBoxes ℓ) :
    B.calU b * B.boxSurvFactorU ℓ b =
      (B.calUS b).submatrix (Equiv.refl _) (BoxSurvIdx.compressedEquiv hb) := by
  simp only [boxSurvFactorU, hb, ↓reduceDIte, calUS]; ext p s; simp [Matrix.mul_apply]

theorem calUR_submatrix_compressed {ℓ : ℕ} {b : Box} (hb : b ∈ T.levelBoxes ℓ) :
    B.calU b * B.boxResFactorU ℓ b =
      (B.calUR b).submatrix (Equiv.refl _) (BoxResIdx.compressedEquiv hb) := by
  simp only [boxResFactorU, hb, ↓reduceDIte, calUR]; ext p r; simp [Matrix.mul_apply]

theorem boxSubblock_levelDiff_of_mem_levelBoxes {ℓ₀ ℓ : ℕ} (hUnit : B.IsUnitaryComplete ℓ₀)
    (hℓ₀ : ℓ₀ ≤ ℓ) (hℓ : ℓ ≤ T.L) {τ σ : Box}
    (hτ : τ ∈ T.levelBoxes ℓ) (hσ : σ ∈ T.levelBoxes ℓ)
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) :
    boxSubblock (B.levelDiff ℓ A) τ σ =
      B.calU_completed τ *
        Matrix.fromBlocks 0
          ((B.calUS τ)ᴴ * boxSubblock A τ σ * B.calVR σ)
          ((B.calUR τ)ᴴ * boxSubblock A τ σ * B.calVS σ)
          ((B.calUR τ)ᴴ * boxSubblock A τ σ * B.calVR σ) *
        (B.calV_completed σ)ᴴ := by
  have hτp := T.levelBoxes_subset_partitionBoxes ℓ hτ
  have hσp := T.levelBoxes_subset_partitionBoxes ℓ hσ
  rw [B.levelDiff_eq_completed hUnit hℓ₀ hℓ, B.boxSubblock_levelZeroSSMatrix hτp hσp]
  have hSR : (B.levelCoreSR ℓ A).submatrix (fun s ↦ ⟨⟨τ, hτp⟩, s⟩) (fun r ↦ ⟨⟨σ, hσp⟩, r⟩) =
      (B.calU τ * B.boxSurvFactorU ℓ τ)ᴴ * boxSubblock A τ σ *
        (B.swap.calU σ * B.swap.boxResFactorU ℓ σ) := by
    change ((B.calUS_level ℓ)ᴴ * A * B.swap.calUR_level ℓ).submatrix _ _ = _
    rw [B.calUS_level_eq_blockDiagonal', B.swap.calUR_level_eq_blockDiagonal',
      levelInner_blockDiagonal'_submatrix]
  have hRS : (B.levelCoreRS ℓ A).submatrix (fun r ↦ ⟨⟨τ, hτp⟩, r⟩) (fun s ↦ ⟨⟨σ, hσp⟩, s⟩) =
      (B.calU τ * B.boxResFactorU ℓ τ)ᴴ * boxSubblock A τ σ *
        (B.swap.calU σ * B.swap.boxSurvFactorU ℓ σ) := by
    change ((B.calUR_level ℓ)ᴴ * A * B.swap.calUS_level ℓ).submatrix _ _ = _
    rw [B.calUR_level_eq_blockDiagonal', B.swap.calUS_level_eq_blockDiagonal',
      levelInner_blockDiagonal'_submatrix]
  have hRR : (B.levelCoreRR ℓ A).submatrix (fun r₁ ↦ ⟨⟨τ, hτp⟩, r₁⟩) (fun r₂ ↦ ⟨⟨σ, hσp⟩, r₂⟩) =
      (B.calU τ * B.boxResFactorU ℓ τ)ᴴ * boxSubblock A τ σ *
        (B.swap.calU σ * B.swap.boxResFactorU ℓ σ) := by
    change ((B.calUR_level ℓ)ᴴ * A * B.swap.calUR_level ℓ).submatrix _ _ = _
    rw [B.calUR_level_eq_blockDiagonal', B.swap.calUR_level_eq_blockDiagonal',
      levelInner_blockDiagonal'_submatrix]
  have hPS : ∀ B' : NestedBases T PhysIdx k ResIdx 𝕜, ∀ b (hb : b ∈ T.levelBoxes ℓ),
      (B'.calU b * B'.boxSurvFactorU ℓ b) * (B'.calU b * B'.boxSurvFactorU ℓ b)ᴴ =
        B'.calUS b * (B'.calUS b)ᴴ := fun B' b hb ↦ by
    rw [B'.calUS_submatrix_compressed hb, Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv]; ext; rfl
  have hPR : ∀ B' : NestedBases T PhysIdx k ResIdx 𝕜, ∀ b (hb : b ∈ T.levelBoxes ℓ),
      (B'.calU b * B'.boxResFactorU ℓ b) * (B'.calU b * B'.boxResFactorU ℓ b)ᴴ =
        B'.calUR b * (B'.calUR b)ᴴ := fun B' b hb ↦ by
    rw [B'.calUR_submatrix_compressed hb, Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv]; ext; rfl
  rw [hSR, hRS, hRR, calU_completed, calV_completed, conjTranspose_fromCols,
    Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows]
  simp only [calV, boxSurvFactorV, boxResFactorV, Matrix.mul_zero, zero_add, Matrix.add_mul]
  calc
    _ = ((B.calU τ * B.boxSurvFactorU ℓ τ) * (B.calU τ * B.boxSurvFactorU ℓ τ)ᴴ) *
          boxSubblock A τ σ *
          ((B.swap.calU σ * B.swap.boxResFactorU ℓ σ) *
            (B.swap.calU σ * B.swap.boxResFactorU ℓ σ)ᴴ) +
        ((B.calU τ * B.boxResFactorU ℓ τ) * (B.calU τ * B.boxResFactorU ℓ τ)ᴴ) *
          boxSubblock A τ σ *
          ((B.swap.calU σ * B.swap.boxSurvFactorU ℓ σ) *
            (B.swap.calU σ * B.swap.boxSurvFactorU ℓ σ)ᴴ) +
        ((B.calU τ * B.boxResFactorU ℓ τ) * (B.calU τ * B.boxResFactorU ℓ τ)ᴴ) *
          boxSubblock A τ σ *
          ((B.swap.calU σ * B.swap.boxResFactorU ℓ σ) *
            (B.swap.calU σ * B.swap.boxResFactorU ℓ σ)ᴴ) := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [hPS B τ hτ, hPR B τ hτ, hPS B.swap σ hσ, hPR B.swap σ hσ]
      simp only [swap_calUS, swap_calUR, Matrix.mul_assoc]; abel

theorem levelDiff_boxBlock_completed {ℓ₀ ℓ : ℕ} (hUnit : B.IsUnitaryComplete ℓ₀)
    (hℓ₀ : ℓ₀ ≤ ℓ) (hℓ : ℓ ≤ T.L) {τ σ : Box}
    (hτ : τ ∈ T.levelBoxes ℓ) (hσ : σ ∈ T.levelBoxes ℓ)
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) :
    (B.calU_completed τ)ᴴ * boxSubblock (B.levelDiff ℓ A) τ σ * B.calV_completed σ =
      Matrix.fromBlocks 0
        ((B.calUS τ)ᴴ * boxSubblock A τ σ * B.calVR σ)
        ((B.calUR τ)ᴴ * boxSubblock A τ σ * B.calVS σ)
        ((B.calUR τ)ᴴ * boxSubblock A τ σ * B.calVR σ) := by
  have hOrth := hUnit.isOrthonormal
  have hlevτ : T.lev τ = ℓ := T.mem_levelBoxes_iff.mp hτ
  have hlevσ : T.lev σ = ℓ := T.mem_levelBoxes_iff.mp hσ
  have hU := (B.isOrthonormalCols_calU_completed hOrth (τ := τ) (by omega)).1
  have hV := (B.isOrthonormalCols_calU_completed hOrth (τ := σ) (by omega)).2
  rw [B.boxSubblock_levelDiff_of_mem_levelBoxes hUnit hℓ₀ hℓ hτ hσ]
  calc
    _ = ((B.calU_completed τ)ᴴ * B.calU_completed τ) *
          (Matrix.fromBlocks (0 : Matrix (Fin (k τ)) (Fin (k σ)) 𝕜)
            ((B.calUS τ)ᴴ * boxSubblock A τ σ * B.calVR σ)
            ((B.calUR τ)ᴴ * boxSubblock A τ σ * B.calVS σ)
            ((B.calUR τ)ᴴ * boxSubblock A τ σ * B.calVR σ)) *
          ((B.calV_completed σ)ᴴ * B.calV_completed σ) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [isOrthonormalCols_iff.mp hU, isOrthonormalCols_iff.mp hV,
                  Matrix.one_mul, Matrix.mul_one]

theorem boxSubblock_levelDiff_coarsePair {ℓ₀ ℓ : ℕ} (hUnit : B.IsUnitaryComplete ℓ₀)
    (hℓ₀ : ℓ₀ ≤ ℓ) (hℓ : ℓ ≤ T.L) {τ lfb : Box}
    (hτ : τ ∈ T.levelBoxes ℓ) (hlfb : lfb ∈ T.partitionBoxes ℓ \ T.levelBoxes ℓ)
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) :
    boxSubblock (B.levelDiff ℓ A) τ lfb = B.calUR τ * (B.calUR τ)ᴴ * boxSubblock A τ lfb := by
  have hτp := T.levelBoxes_subset_partitionBoxes ℓ hτ
  have hlfb_p : lfb ∈ T.partitionBoxes ℓ := (Finset.mem_sdiff.mp hlfb).1
  have hlfb_nm : lfb ∉ T.levelBoxes ℓ := (Finset.mem_sdiff.mp hlfb).2
  have hLeafLt := T.mem_sdiff_levelBoxes_iff.mp hlfb
  have hR0 : ∀ {m : Type _} (M : Matrix m (BoxResIdx (T.levelBoxes ℓ) ResIdx lfb) 𝕜),
      M * (B.calV lfb * B.boxResFactorV ℓ lfb)ᴴ = 0 := fun M ↦ by
    ext i j; simp only [Matrix.mul_apply, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun r _ ↦ (BoxResIdx.isEmpty_of_not_mem hlfb_nm).elim r
  have hVsurv_unit : IsUnitaryMatrix (B.calV lfb * B.boxSurvFactorV ℓ lfb) := by
    have hb : B.boxSurvFactorV ℓ lfb =
        (1 : Matrix (InIdx T PhysIdx k lfb) (InIdx T PhysIdx k lfb) 𝕜).submatrix id
          (BoxSurvIdx.uncompressedEquiv hlfb_nm) := by
      simp [boxSurvFactorV, boxSurvFactorU, hlfb_nm]
    rw [hb]
    exact (B.isUnitaryMatrix_calV_of_isLeaf hLeafLt.1).mul
      ((isUnitaryMatrix_one _).submatrix_equiv (Equiv.refl _) _)
  have hRS : (B.levelCoreRS ℓ A).submatrix (fun r ↦ ⟨⟨τ, hτp⟩, r⟩) (fun s ↦ ⟨⟨lfb, hlfb_p⟩, s⟩) =
      (B.calU τ * B.boxResFactorU ℓ τ)ᴴ * boxSubblock A τ lfb *
        (B.calV lfb * B.boxSurvFactorV ℓ lfb) := by
    change ((B.calUR_level ℓ)ᴴ * A * B.swap.calUS_level ℓ).submatrix _ _ = _
    rw [B.calUR_level_eq_blockDiagonal', B.swap.calUS_level_eq_blockDiagonal',
      levelInner_blockDiagonal'_submatrix]; rfl
  have hPR : (B.calU τ * B.boxResFactorU ℓ τ) * (B.calU τ * B.boxResFactorU ℓ τ)ᴴ =
      B.calUR τ * (B.calUR τ)ᴴ := by
    rw [B.calUR_submatrix_compressed hτ, Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv]; ext; rfl
  rw [B.levelDiff_eq_completed hUnit hℓ₀ hℓ, B.boxSubblock_levelZeroSSMatrix hτp hlfb_p]
  have hz1 : (B.calU τ * B.boxSurvFactorU ℓ τ *
      (B.levelCoreSR ℓ A).submatrix (fun s ↦ ⟨⟨τ, hτp⟩, s⟩) (fun r ↦ ⟨⟨lfb, hlfb_p⟩, r⟩)) *
      (B.calV lfb * B.boxResFactorV ℓ lfb)ᴴ = 0 := hR0 _
  have hz3 : (B.calU τ * B.boxResFactorU ℓ τ *
      (B.levelCoreRR ℓ A).submatrix (fun r₁ ↦ ⟨⟨τ, hτp⟩, r₁⟩) (fun r₂ ↦ ⟨⟨lfb, hlfb_p⟩, r₂⟩)) *
      (B.calV lfb * B.boxResFactorV ℓ lfb)ᴴ = 0 := hR0 _
  rw [hz1, hz3, zero_add, add_zero, hRS]
  calc
    _ = ((B.calU τ * B.boxResFactorU ℓ τ) * (B.calU τ * B.boxResFactorU ℓ τ)ᴴ) *
          boxSubblock A τ lfb *
          ((B.calV lfb * B.boxSurvFactorV ℓ lfb) *
            (B.calV lfb * B.boxSurvFactorV ℓ lfb)ᴴ) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hVsurv_unit.2, Matrix.mul_one, hPR]

theorem levelDiff_coarsePair_completed {ℓ₀ ℓ : ℕ} (hUnit : B.IsUnitaryComplete ℓ₀)
    (hℓ₀ : ℓ₀ ≤ ℓ) (hℓ : ℓ ≤ T.L) {τ lfb : Box}
    (hτ : τ ∈ T.levelBoxes ℓ) (hlfb : lfb ∈ T.partitionBoxes ℓ \ T.levelBoxes ℓ)
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) :
    (B.calU_completed τ)ᴴ * boxSubblock (B.levelDiff ℓ A) τ lfb =
      Matrix.fromRows 0 ((B.calUR τ)ᴴ * boxSubblock A τ lfb) := by
  have hlevτ : T.lev τ = ℓ := T.mem_levelBoxes_iff.mp hτ
  have horth := (isOrthonormalCols_fromCols_iff _ _).mp
    (B.isOrthonormalCols_calU_completed hUnit.isOrthonormal (τ := τ) (by omega)).1
  rw [B.boxSubblock_levelDiff_coarsePair hUnit hℓ₀ hℓ hτ hlfb A,
    calU_completed, conjTranspose_fromCols, Matrix.fromRows_mul]
  congr 1
  · calc
      _ = ((B.calUS τ)ᴴ * B.calUR τ) * (B.calUR τ)ᴴ * boxSubblock A τ lfb := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [horth.2.1, Matrix.zero_mul, Matrix.zero_mul]
  · calc
      _ = ((B.calUR τ)ᴴ * B.calUR τ) * ((B.calUR τ)ᴴ * boxSubblock A τ lfb) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [isOrthonormalCols_iff.mp horth.2.2, Matrix.one_mul]

theorem boxSubblock_levelDiff_finePair {ℓ₀ ℓ : ℕ} (hUnit : B.IsUnitaryComplete ℓ₀)
    (hℓ₀ : ℓ₀ ≤ ℓ) (hℓ : ℓ ≤ T.L) {lfb τ : Box}
    (hlfb : lfb ∈ T.partitionBoxes ℓ \ T.levelBoxes ℓ) (hτ : τ ∈ T.levelBoxes ℓ)
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) :
    boxSubblock (B.levelDiff ℓ A) lfb τ = boxSubblock A lfb τ * B.calVR τ * (B.calVR τ)ᴴ := by
  have hAdj : (B.swap.levelDiff ℓ Aᴴ)ᴴ = B.levelDiff ℓ A := by
    have hW : ∀ m, (B.swap.levelApprox m Aᴴ)ᴴ = B.levelApprox m A := by
      intro m; by_cases hm : m ≤ T.L
      · simp [levelApprox, hm, levelCore, calVS_level, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      · simp [levelApprox, hm]
    simp [levelDiff, Matrix.conjTranspose_sub, hW]
  have hboxAdj : (boxSubblock (B.swap.levelDiff ℓ Aᴴ) τ lfb)ᴴ =
      boxSubblock (B.levelDiff ℓ A) lfb τ := by rw [boxSubblock_conjTranspose, hAdj]
  have hboxAAdj : (boxSubblock Aᴴ τ lfb)ᴴ = boxSubblock A lfb τ := by
    rw [boxSubblock_conjTranspose, Matrix.conjTranspose_conjTranspose]
  have h1 := congrArg Matrix.conjTranspose
    (B.swap.boxSubblock_levelDiff_coarsePair hUnit.swap hℓ₀ hℓ hτ hlfb Aᴴ)
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hboxAdj, swap_calUR, hboxAAdj, Matrix.mul_assoc] using h1

theorem levelDiff_finePair_completed {ℓ₀ ℓ : ℕ} (hUnit : B.IsUnitaryComplete ℓ₀)
    (hℓ₀ : ℓ₀ ≤ ℓ) (hℓ : ℓ ≤ T.L) {lfb τ : Box}
    (hlfb : lfb ∈ T.partitionBoxes ℓ \ T.levelBoxes ℓ) (hτ : τ ∈ T.levelBoxes ℓ)
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) :
    boxSubblock (B.levelDiff ℓ A) lfb τ * B.calV_completed τ =
      Matrix.fromCols 0 (boxSubblock A lfb τ * B.calVR τ) := by
  have hlevτ : T.lev τ = ℓ := T.mem_levelBoxes_iff.mp hτ
  have horth := (isOrthonormalCols_fromCols_iff _ _).mp
    (B.isOrthonormalCols_calU_completed hUnit.isOrthonormal (τ := τ) (by omega)).2
  have hR_S : (B.calVR τ)ᴴ * B.calVS τ = 0 := by
    rw [← Matrix.conjTranspose_conjTranspose (B.calVS τ), ← Matrix.conjTranspose_mul, horth.2.1,
      Matrix.conjTranspose_zero]
  rw [B.boxSubblock_levelDiff_finePair hUnit hℓ₀ hℓ hlfb hτ A,
    calV_completed, Matrix.mul_fromCols]
  congr 1
  · calc
      _ = boxSubblock A lfb τ * B.calVR τ * ((B.calVR τ)ᴴ * B.calVS τ) := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hR_S, Matrix.mul_zero]
  · calc
      _ = boxSubblock A lfb τ * B.calVR τ * ((B.calVR τ)ᴴ * B.calVR τ) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [isOrthonormalCols_iff.mp horth.2.2, Matrix.mul_one]

/-- Stored coefficient blocks of a multilevel representation. -/
structure StoredH2Coeffs (T : AdaptiveTree Box) (N : LevelNear T)
    (PhysIdx : T.Leaf → Type*) [∀ lf, Fintype (PhysIdx lf)] [∀ lf, DecidableEq (PhysIdx lf)]
    (k : Box → ℕ) (ResIdx : Box → Type*)
    [∀ τ, Fintype (ResIdx τ)] [∀ τ, DecidableEq (ResIdx τ)] (𝕜 : Type*) where
  /-- Surviving-residual block between same-level boxes `(ρ, σ)`. -/
  C_SR : ∀ ρ σ, Matrix (Fin (k ρ)) (ResIdx σ) 𝕜
  /-- Residual-surviving block between same-level boxes `(ρ, σ)`. -/
  C_RS : ∀ ρ σ, Matrix (ResIdx ρ) (Fin (k σ)) 𝕜
  /-- Residual-residual block between same-level boxes `(ρ, σ)`. -/
  C_RR : ∀ ρ σ, Matrix (ResIdx ρ) (ResIdx σ) 𝕜
  /-- Coarse leaf interaction block between `ρ` and coarser leaf `lf`. -/
  C_coarse : ∀ (ρ : Box) (lf : T.Leaf), Matrix (ResIdx ρ) (PhysIdx lf) 𝕜
  /-- Fine leaf interaction block between coarser leaf `lf` and `σ`. -/
  C_fine : ∀ (lf : T.Leaf) (σ : Box), Matrix (PhysIdx lf) (ResIdx σ) 𝕜
  /-- Terminal surviving core block at coarsest level `N.ℓ₀`. -/
  C_term : Matrix (LevelSurvIdx T PhysIdx k N.ℓ₀) (LevelSurvIdx T PhysIdx k N.ℓ₀) 𝕜

/-- Assembled level-`ℓ` surviving-residual block matrix restricted to near-neighbor pairs. -/
def StoredH2Coeffs.levelSR {N : LevelNear T}
    (C : StoredH2Coeffs T N PhysIdx k ResIdx 𝕜) (ℓ : ℕ) :
    Matrix (LevelSurvIdx T PhysIdx k ℓ) (LevelResIdx T ResIdx ℓ) 𝕜 :=
  Matrix.of fun ⟨⟨ρ, hρ⟩, s⟩ ⟨⟨σ, _⟩, .compressed _ r⟩ ↦
    if σ ∈ N.near ℓ ρ then
      match s with
      | .compressed _ i => C.C_SR ρ σ i r
      | .uncompressed hnm idx =>
        have hLeaf := (T.mem_sdiff_levelBoxes_iff.mp (Finset.mem_sdiff.mpr ⟨hρ, hnm⟩)).1
        C.C_fine ⟨ρ, hLeaf⟩ σ (inIdxLeafEquiv T PhysIdx k hLeaf idx) r
    else 0

@[simp, grind =] theorem StoredH2Coeffs.levelSR_apply_compressed {N : LevelNear T}
    (C : StoredH2Coeffs T N PhysIdx k ResIdx 𝕜) (ℓ : ℕ) {ρ σ : Box}
    (hρ : ρ ∈ T.partitionBoxes ℓ) (hσ : σ ∈ T.partitionBoxes ℓ)
    (hρm : ρ ∈ T.levelBoxes ℓ) (hσm : σ ∈ T.levelBoxes ℓ) (i : Fin (k ρ)) (r : ResIdx σ) :
    C.levelSR ℓ ⟨⟨ρ, hρ⟩, .compressed hρm i⟩ ⟨⟨σ, hσ⟩, .compressed hσm r⟩ =
      if σ ∈ N.near ℓ ρ then C.C_SR ρ σ i r else 0 := rfl

@[simp, grind =] theorem StoredH2Coeffs.levelSR_apply_uncompressed {N : LevelNear T}
    (C : StoredH2Coeffs T N PhysIdx k ResIdx 𝕜) (ℓ : ℕ) {ρ σ : Box}
    (hρ : ρ ∈ T.partitionBoxes ℓ) (hσ : σ ∈ T.partitionBoxes ℓ)
    (hρnm : ρ ∉ T.levelBoxes ℓ) (hσm : σ ∈ T.levelBoxes ℓ)
    (idx : InIdx T PhysIdx k ρ) (r : ResIdx σ) :
    C.levelSR ℓ ⟨⟨ρ, hρ⟩, .uncompressed hρnm idx⟩ ⟨⟨σ, hσ⟩, .compressed hσm r⟩ =
      if σ ∈ N.near ℓ ρ then
        have hLeaf := (T.mem_sdiff_levelBoxes_iff.mp (Finset.mem_sdiff.mpr ⟨hρ, hρnm⟩)).1
        C.C_fine ⟨ρ, hLeaf⟩ σ (inIdxLeafEquiv T PhysIdx k hLeaf idx) r
      else 0 := rfl

/-- Assembled level-`ℓ` residual-surviving block matrix restricted to near-neighbor pairs. -/
def StoredH2Coeffs.levelRS {N : LevelNear T}
    (C : StoredH2Coeffs T N PhysIdx k ResIdx 𝕜) (ℓ : ℕ) :
    Matrix (LevelResIdx T ResIdx ℓ) (LevelSurvIdx T PhysIdx k ℓ) 𝕜 :=
  Matrix.of fun ⟨⟨ρ, _⟩, .compressed _ r⟩ ⟨⟨σ, hσ⟩, s⟩ ↦
    if σ ∈ N.near ℓ ρ then
      match s with
      | .compressed _ j => C.C_RS ρ σ r j
      | .uncompressed hnm idx =>
        have hLeaf := (T.mem_sdiff_levelBoxes_iff.mp (Finset.mem_sdiff.mpr ⟨hσ, hnm⟩)).1
        C.C_coarse ρ ⟨σ, hLeaf⟩ r (inIdxLeafEquiv T PhysIdx k hLeaf idx)
    else 0

@[simp, grind =] theorem StoredH2Coeffs.levelRS_apply_compressed {N : LevelNear T}
    (C : StoredH2Coeffs T N PhysIdx k ResIdx 𝕜) (ℓ : ℕ) {ρ σ : Box}
    (hρ : ρ ∈ T.partitionBoxes ℓ) (hσ : σ ∈ T.partitionBoxes ℓ)
    (hρm : ρ ∈ T.levelBoxes ℓ) (hσm : σ ∈ T.levelBoxes ℓ) (r : ResIdx ρ) (j : Fin (k σ)) :
    C.levelRS ℓ ⟨⟨ρ, hρ⟩, .compressed hρm r⟩ ⟨⟨σ, hσ⟩, .compressed hσm j⟩ =
      if σ ∈ N.near ℓ ρ then C.C_RS ρ σ r j else 0 := rfl

@[simp, grind =] theorem StoredH2Coeffs.levelRS_apply_uncompressed {N : LevelNear T}
    (C : StoredH2Coeffs T N PhysIdx k ResIdx 𝕜) (ℓ : ℕ) {ρ σ : Box}
    (hρ : ρ ∈ T.partitionBoxes ℓ) (hσ : σ ∈ T.partitionBoxes ℓ)
    (hρm : ρ ∈ T.levelBoxes ℓ) (hσnm : σ ∉ T.levelBoxes ℓ)
    (r : ResIdx ρ) (idx : InIdx T PhysIdx k σ) :
    C.levelRS ℓ ⟨⟨ρ, hρ⟩, .compressed hρm r⟩ ⟨⟨σ, hσ⟩, .uncompressed hσnm idx⟩ =
      if σ ∈ N.near ℓ ρ then
        have hLeaf := (T.mem_sdiff_levelBoxes_iff.mp (Finset.mem_sdiff.mpr ⟨hσ, hσnm⟩)).1
        C.C_coarse ρ ⟨σ, hLeaf⟩ r (inIdxLeafEquiv T PhysIdx k hLeaf idx)
      else 0 := rfl

/-- Assembled level-`ℓ` residual-residual block matrix restricted to near-neighbor pairs. -/
def StoredH2Coeffs.levelRR {N : LevelNear T}
    (C : StoredH2Coeffs T N PhysIdx k ResIdx 𝕜) (ℓ : ℕ) :
    Matrix (LevelResIdx T ResIdx ℓ) (LevelResIdx T ResIdx ℓ) 𝕜 :=
  Matrix.of fun ⟨⟨ρ, _⟩, .compressed _ r₁⟩ ⟨⟨σ, _⟩, .compressed _ r₂⟩ ↦
    if σ ∈ N.near ℓ ρ then C.C_RR ρ σ r₁ r₂ else 0

@[simp, grind =] theorem StoredH2Coeffs.levelRR_apply {N : LevelNear T}
    (C : StoredH2Coeffs T N PhysIdx k ResIdx 𝕜) (ℓ : ℕ) {ρ σ : Box}
    (hρ : ρ ∈ T.partitionBoxes ℓ) (hσ : σ ∈ T.partitionBoxes ℓ)
    (hρm : ρ ∈ T.levelBoxes ℓ) (hσm : σ ∈ T.levelBoxes ℓ) (r₁ : ResIdx ρ) (r₂ : ResIdx σ) :
    C.levelRR ℓ ⟨⟨ρ, hρ⟩, .compressed hρm r₁⟩ ⟨⟨σ, hσ⟩, .compressed hσm r₂⟩ =
      if σ ∈ N.near ℓ ρ then C.C_RR ρ σ r₁ r₂ else 0 := rfl

/-- Global $\mathcal{H}^2$ matrix assembled from nested bases `B` and stored blocks `C`. -/
def assembledH2 (N : LevelNear T) (C : StoredH2Coeffs T N PhysIdx k ResIdx 𝕜) :
    Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜 :=
  B.calUS_level N.ℓ₀ * C.C_term * (B.calVS_level N.ℓ₀)ᴴ +
    ∑ ℓ ∈ Finset.Ico N.ℓ₀ (T.L + 1),
      B.levelZeroSSMatrix ℓ (C.levelSR ℓ) (C.levelRS ℓ) (C.levelRR ℓ)

theorem assembledH2_def (N : LevelNear T) (C : StoredH2Coeffs T N PhysIdx k ResIdx 𝕜) :
    B.assembledH2 N C =
      B.calUS_level N.ℓ₀ * C.C_term * (B.calVS_level N.ℓ₀)ᴴ +
        ∑ ℓ ∈ Finset.Ico N.ℓ₀ (T.L + 1),
          B.levelZeroSSMatrix ℓ (C.levelSR ℓ) (C.levelRS ℓ) (C.levelRR ℓ) := rfl

/-- Exact stored $\mathcal{H}^2$ coefficient blocks obtained by projecting `A` onto `B`. -/
def exactStoredH2Coeffs (N : LevelNear T)
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) :
    StoredH2Coeffs T N PhysIdx k ResIdx 𝕜 where
  C_SR ρ σ := (B.calUS ρ)ᴴ * boxSubblock A ρ σ * B.calVR σ
  C_RS ρ σ := (B.calUR ρ)ᴴ * boxSubblock A ρ σ * B.calVS σ
  C_RR ρ σ := (B.calUR ρ)ᴴ * boxSubblock A ρ σ * B.calVR σ
  C_coarse ρ lf :=
    ((B.calUR ρ)ᴴ * boxSubblock A ρ lf.1).submatrix id (T.leafBoxPhysEquiv PhysIdx lf).symm
  C_fine lf σ :=
    (boxSubblock A lf.1 σ * B.calVR σ).submatrix (T.leafBoxPhysEquiv PhysIdx lf).symm id
  C_term := B.levelCore N.ℓ₀ A

@[simp] theorem exactStoredH2Coeffs_C_SR (N : LevelNear T)
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) (ρ σ : Box) :
    (B.exactStoredH2Coeffs N A).C_SR ρ σ = (B.calUS ρ)ᴴ * boxSubblock A ρ σ * B.calVR σ := rfl

@[simp] theorem exactStoredH2Coeffs_C_RS (N : LevelNear T)
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) (ρ σ : Box) :
    (B.exactStoredH2Coeffs N A).C_RS ρ σ = (B.calUR ρ)ᴴ * boxSubblock A ρ σ * B.calVS σ := rfl

@[simp] theorem exactStoredH2Coeffs_C_RR (N : LevelNear T)
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) (ρ σ : Box) :
    (B.exactStoredH2Coeffs N A).C_RR ρ σ = (B.calUR ρ)ᴴ * boxSubblock A ρ σ * B.calVR σ := rfl

@[simp] theorem exactStoredH2Coeffs_C_coarse (N : LevelNear T)
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) (ρ : Box) (lf : T.Leaf) :
    (B.exactStoredH2Coeffs N A).C_coarse ρ lf =
      ((B.calUR ρ)ᴴ * boxSubblock A ρ lf.1).submatrix id (T.leafBoxPhysEquiv PhysIdx lf).symm :=
  rfl

@[simp] theorem exactStoredH2Coeffs_C_fine (N : LevelNear T)
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) (lf : T.Leaf) (σ : Box) :
    (B.exactStoredH2Coeffs N A).C_fine lf σ =
      (boxSubblock A lf.1 σ * B.calVR σ).submatrix (T.leafBoxPhysEquiv PhysIdx lf).symm id := rfl

@[simp] theorem exactStoredH2Coeffs_C_term (N : LevelNear T)
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) :
    (B.exactStoredH2Coeffs N A).C_term = B.levelCore N.ℓ₀ A := rfl

end NestedBases

end NestedSection

end Papers.arxiv_2610_04574
