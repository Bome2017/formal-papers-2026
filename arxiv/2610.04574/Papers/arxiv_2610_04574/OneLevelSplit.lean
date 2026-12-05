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

public import Papers.arxiv_2610_04574.OneLevelDet

/-!
# One-Level Coordinate Split and Admissible Comparison Class

Formalizes the one-level box partition, local surviving/residual coordinate split, global
block-diagonal unitary transforms, and the admissible one-level comparison class $\mathcal{M}$
with optimal error $\mathrm{opt}(\mathbf{A})$ in Lean with standard axioms, supporting any
compressed subset `proc : Finset B` ($\mathcal{T} \subseteq \mathcal{B}$).

## Main declarations

* `Papers.arxiv_2610_04574.BoxPartition`: box partition with reflexive symmetric near-neighbor
  relation, compressed subset `proc`, ranks `k`, near/far split (`nearFarEquiv`), and
  `minSampleWidth`.
* `Papers.arxiv_2610_04574.OneLevelBases`: local bases `(U_S, U_R, V_S, V_R)`, global unitaries
  (`U_global`, `V_global`), transformed blocks (`C_SS`, `C_SR`, `C_RS`, `C_RR`), and `assemble`.
* `Papers.arxiv_2610_04574.BoxPartition.OneLevelClass`,
  `Papers.arxiv_2610_04574.BoxPartition.oneLevelOpt`: admissible class $\mathcal{M}$ and optimal
  error $\mathrm{opt}(\mathbf{A})$, with competitor far-field rank/norm bounds and factorization
  membership (`mem_oneLevelClass_of_far_block_factor`).

## Source correspondence

Corresponds to `main_flat.tex`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace Matrix
  Matrix.Norms.Frobenius

namespace Papers.arxiv_2610_04574

theorem isUnitaryMatrix_fromCols_blockDiagonal' {o 𝕜 : Type*} [Fintype o] [DecidableEq o]
    [RCLike 𝕜] {mf n₁ n₂ : o → Type*} [∀ i, Fintype (mf i)] [∀ i, DecidableEq (mf i)]
    [∀ i, Fintype (n₁ i)] [∀ i, DecidableEq (n₁ i)]
    [∀ i, Fintype (n₂ i)] [∀ i, DecidableEq (n₂ i)]
    {F : ∀ i, Matrix (mf i) (n₁ i) 𝕜} {G : ∀ i, Matrix (mf i) (n₂ i) 𝕜}
    (h : ∀ i, IsUnitaryMatrix (Matrix.fromCols (F i) (G i))) :
    IsUnitaryMatrix (Matrix.fromCols (Matrix.blockDiagonal' F) (Matrix.blockDiagonal' G)) := by
  let e := Equiv.sigmaSumDistrib n₁ n₂
  have heq : Matrix.fromCols (Matrix.blockDiagonal' F) (Matrix.blockDiagonal' G) =
      (Matrix.blockDiagonal' fun i ↦ Matrix.fromCols (F i) (G i)).submatrix
        (Equiv.refl _) e.symm := by
    ext ⟨a, i⟩ (⟨b, s⟩ | ⟨b, r⟩) <;> by_cases hab : a = b
    · subst hab; rfl
    · change Matrix.blockDiagonal' F ⟨a, i⟩ ⟨b, s⟩ =
        Matrix.blockDiagonal' (fun i ↦ Matrix.fromCols (F i) (G i)) ⟨a, i⟩ ⟨b, .inl s⟩
      rw [Matrix.blockDiagonal'_apply_ne _ _ _ hab, Matrix.blockDiagonal'_apply_ne _ _ _ hab]
    · subst hab; rfl
    · change Matrix.blockDiagonal' G ⟨a, i⟩ ⟨b, r⟩ =
        Matrix.blockDiagonal' (fun i ↦ Matrix.fromCols (F i) (G i)) ⟨a, i⟩ ⟨b, .inr r⟩
      rw [Matrix.blockDiagonal'_apply_ne _ _ _ hab, Matrix.blockDiagonal'_apply_ne _ _ _ hab]
  rw [heq]; exact (isUnitaryMatrix_blockDiagonal' h).submatrix_equiv _ _

theorem conjTranspose_blockDiagonal'_mul_submatrix {B : Type*} [Fintype B] [DecidableEq B]
    {Dom Col : B → Type*} [∀ τ, Fintype (Dom τ)] {κ 𝕜 : Type*} [RCLike 𝕜]
    (F : ∀ τ, Matrix (Dom τ) (Col τ) 𝕜) (M : Matrix (Σ τ, Dom τ) κ 𝕜) (τ : B) :
    ((Matrix.blockDiagonal' F)ᴴ * M).submatrix (fun a ↦ ⟨τ, a⟩) id =
      (F τ)ᴴ * M.submatrix (fun i ↦ ⟨τ, i⟩) id := by
  ext a j; simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [← Finset.univ_sigma_univ, Finset.sum_sigma, Finset.sum_eq_single τ]
  · simp [Matrix.blockDiagonal'_apply_eq]
  · intro b _ hb; exact Finset.sum_eq_zero fun _ _ ↦ by
      rw [Matrix.blockDiagonal'_apply_ne _ _ _ hb, star_zero, zero_mul]
  · exact fun h ↦ (h (Finset.mem_univ τ)).elim

theorem mul_blockDiagonal'_submatrix {B : Type*} [Fintype B] [DecidableEq B]
    {Dom Col : B → Type*} [∀ τ, Fintype (Dom τ)] {ι 𝕜 : Type*} [RCLike 𝕜]
    (M : Matrix ι (Σ τ, Dom τ) 𝕜) (G : ∀ τ, Matrix (Dom τ) (Col τ) 𝕜) (σ : B) :
    (M * Matrix.blockDiagonal' G).submatrix id (fun b ↦ ⟨σ, b⟩) =
      M.submatrix id (fun j ↦ ⟨σ, j⟩) * G σ := by
  ext i b; simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply]
  rw [← Finset.univ_sigma_univ, Finset.sum_sigma, Finset.sum_eq_single σ]
  · simp [Matrix.blockDiagonal'_apply_eq]
  · intro c _ hc; exact Finset.sum_eq_zero fun _ _ ↦ by
      rw [Matrix.blockDiagonal'_apply_ne _ _ _ hc, mul_zero]
  · exact fun h ↦ (h (Finset.mem_univ σ)).elim

/-! ### 1. Box Partition and Near/Far Coordinate Splits -/

/-- A box partition of `Σ τ : B, Dom τ` with compressed box subset `proc`, reflexive symmetric
near-neighbor lists `near`, and prescribed ranks `1 ≤ k τ ≤ |Dom τ|` on `proc`. -/
structure BoxPartition (B : Type*) [Fintype B] [DecidableEq B]
    (Dom : B → Type*) [∀ τ, Fintype (Dom τ)] where
  /-- Subset of boxes compressed at this level. -/
  proc : Finset B
  /-- Reflexive, symmetric near-field box list for each box. -/
  near : B → Finset B
  self_mem_near : ∀ τ, τ ∈ near τ
  near_symm : ∀ τ σ, σ ∈ near τ ↔ τ ∈ near σ
  /-- Target surviving rank per box. -/
  k : B → ℕ
  k_pos : ∀ τ ∈ proc, 1 ≤ k τ
  k_le : ∀ τ ∈ proc, k τ ≤ Fintype.card (Dom τ)

namespace BoxPartition
variable {B : Type*} [Fintype B] [DecidableEq B] {Dom : B → Type*} [∀ τ, Fintype (Dom τ)]
  (P : BoxPartition B Dom)
/-- Global index type `Σ τ : B, Dom τ`. -/
abbrev TotalIdx (_ : BoxPartition B Dom) : Type _ := Σ τ : B, Dom τ
/-- Complementary dimension `|Dom τ| - k τ` of box `τ`. -/
def ResDim (τ : B) : ℕ := Fintype.card (Dom τ) - P.k τ
theorem resDim_def : P.ResDim = fun τ ↦ Fintype.card (Dom τ) - P.k τ := by rfl
@[simp, grind =] theorem resDim_apply (τ : B) : P.ResDim τ = Fintype.card (Dom τ) - P.k τ := by rfl
theorem add_resDim {τ : B} (hτ : τ ∈ P.proc) : P.k τ + P.ResDim τ = Fintype.card (Dom τ) := by
  have hk := P.k_le τ hτ; rw [resDim_apply]; omega
/-- Complementary coordinate index for box `τ`. -/
abbrev ResIdx (τ : B) : Type := Fin (P.ResDim τ)
/-- Global surviving coordinate index across all boxes. -/
abbrev SurvIdx : Type _ := Σ τ : B, BoxSurvIdx P.proc Dom P.k τ
/-- Global complementary coordinate index across all boxes. -/
abbrev ComplIdx : Type _ := Σ τ : B, BoxResIdx P.proc P.ResIdx τ
/-- Strict near-neighbor boxes `near τ \ {τ}` of `τ`. -/
def nearNeighbors (τ : B) : Finset B := P.near τ \ {τ}
theorem nearNeighbors_def : P.nearNeighbors = fun τ ↦ P.near τ \ {τ} := by rfl
@[simp, grind =] theorem mem_nearNeighbors_iff {τ σ : B} :
    σ ∈ P.nearNeighbors τ ↔ σ ∈ P.near τ ∧ σ ≠ τ := by simp [nearNeighbors]
/-- Far-field boxes `(near τ)ᶜ` relative to `τ`. -/
def farBoxes (τ : B) : Finset B := (P.near τ)ᶜ
theorem farBoxes_def : P.farBoxes = fun τ ↦ (P.near τ)ᶜ := by rfl
@[simp, grind =] theorem mem_farBoxes_iff {τ σ : B} :
    σ ∈ P.farBoxes τ ↔ σ ∉ P.near τ := by simp [farBoxes]
/-- Total near-field dimension `n_τ = ∑_{σ ∈ near τ} |Dom σ|`. -/
def nearDim (τ : B) : ℕ := ∑ σ ∈ P.near τ, Fintype.card (Dom σ)
theorem nearDim_def : P.nearDim = fun τ ↦ ∑ σ ∈ P.near τ, Fintype.card (Dom σ) := by rfl
@[simp, grind =] theorem nearDim_apply (τ : B) :
    P.nearDim τ = ∑ σ ∈ P.near τ, Fintype.card (Dom σ) := by rfl
/-- Near-field coordinate index `Σ σ : near τ, Dom σ`. -/
abbrev NearIdx (τ : B) : Type _ := Σ σ : P.near τ, Dom σ.1
/-- Far-field coordinate index `Σ σ : farBoxes τ, Dom σ`. -/
abbrev FarIdx (τ : B) : Type _ := Σ σ : P.farBoxes τ, Dom σ.1
theorem card_nearIdx (τ : B) : Fintype.card (P.NearIdx τ) = P.nearDim τ := by
  rw [Fintype.card_sigma, nearDim_apply, ← Finset.sum_attach (P.near τ)]; rfl
/-- Equivalence partitioning `P.TotalIdx` into `P.NearIdx τ` and `P.FarIdx τ`. -/
def nearFarEquiv (τ : B) : P.NearIdx τ ⊕ P.FarIdx τ ≃ P.TotalIdx where
  toFun | .inl x => ⟨x.1.1, x.2⟩ | .inr x => ⟨x.1.1, x.2⟩
  invFun p := if h : p.1 ∈ P.near τ then .inl ⟨⟨p.1, h⟩, p.2⟩
    else .inr ⟨⟨p.1, P.mem_farBoxes_iff.mpr h⟩, p.2⟩
  left_inv
    | .inl ⟨⟨_, _⟩, _⟩ => by dsimp only; split_ifs; rfl
    | .inr ⟨⟨σ, hσ⟩, _⟩ => by
      have hnot : σ ∉ P.near τ := P.mem_farBoxes_iff.mp hσ; dsimp only; split_ifs; rfl
  right_inv := fun ⟨_, _⟩ ↦ by dsimp only; split_ifs <;> rfl
@[simp, grind =] theorem nearFarEquiv_inl (τ : B) (x : P.NearIdx τ) :
    P.nearFarEquiv τ (.inl x) = ⟨x.1.1, x.2⟩ := by rfl
@[simp, grind =] theorem nearFarEquiv_inr (τ : B) (x : P.FarIdx τ) :
    P.nearFarEquiv τ (.inr x) = ⟨x.1.1, x.2⟩ := by rfl
/-- Minimum sketch column count $\max_{\tau \in \mathcal{T}} (n_\tau + k_\tau + p)$. -/
def minSampleWidth (p : ℕ) : ℕ := P.proc.fold max 0 fun τ ↦ P.nearDim τ + P.k τ + p
theorem minSampleWidth_def (p : ℕ) :
    P.minSampleWidth p = P.proc.fold max 0 fun τ ↦ P.nearDim τ + P.k τ + p := by rfl
theorem minSampleWidth_le_iff {p s : ℕ} :
    P.minSampleWidth p ≤ s ↔ ∀ τ ∈ P.proc, P.nearDim τ + P.k τ + p ≤ s := by
  rw [minSampleWidth_def, Finset.fold_max_le]; simp
theorem nearDim_add_k_add_le_of_minSampleWidth_le {p s : ℕ}
    (hs : P.minSampleWidth p ≤ s) {τ : B} (hτ : τ ∈ P.proc) :
    P.nearDim τ + P.k τ + p ≤ s := P.minSampleWidth_le_iff.mp hs τ hτ
theorem minSampleWidth_eq_sup' (p : ℕ) (h : P.proc.Nonempty) :
    P.minSampleWidth p = P.proc.sup' h fun τ ↦ P.nearDim τ + P.k τ + p :=
  le_antisymm
    (P.minSampleWidth_le_iff.mpr fun _ hτ ↦ Finset.le_sup' (fun b ↦ P.nearDim b + P.k b + p) hτ)
    (Finset.sup'_le h _ fun _ hτ ↦ P.nearDim_add_k_add_le_of_minSampleWidth_le le_rfl hτ)
end BoxPartition

/-! ### 2. One-Level Box Bases and Global Coordinate Split -/

/-- Local target and source basis factors `(U_S, U_R, V_S, V_R)` on a `BoxPartition`. -/
structure OneLevelBases {B : Type*} [Fintype B] [DecidableEq B]
    {Dom : B → Type*} [∀ τ, Fintype (Dom τ)]
    (P : BoxPartition B Dom) (𝕜 : Type*) [RCLike 𝕜] where
  /-- Surviving target basis per box. -/
  U_S : ∀ τ, Matrix (Dom τ) (Fin (P.k τ)) 𝕜
  /-- Complementary target basis per box. -/
  U_R : ∀ τ, Matrix (Dom τ) (P.ResIdx τ) 𝕜
  /-- Surviving source basis per box. -/
  V_S : ∀ τ, Matrix (Dom τ) (Fin (P.k τ)) 𝕜
  /-- Complementary source basis per box. -/
  V_R : ∀ τ, Matrix (Dom τ) (P.ResIdx τ) 𝕜

namespace OneLevelBases
variable {B : Type*} [Fintype B] [DecidableEq B] {Dom : B → Type*} [∀ τ, Fintype (Dom τ)]
  {P : BoxPartition B Dom} {𝕜 : Type*} [RCLike 𝕜] (bases : OneLevelBases P 𝕜)
/-- Swaps target `(U_S, U_R)` and source `(V_S, V_R)` bases for adjoint duality. -/
def swap (bases : OneLevelBases P 𝕜) : OneLevelBases P 𝕜 :=
  ⟨bases.V_S, bases.V_R, bases.U_S, bases.U_R⟩
theorem swap_def : bases.swap = ⟨bases.V_S, bases.V_R, bases.U_S, bases.U_R⟩ := by rfl
@[simp, grind =] theorem swap_U_S : bases.swap.U_S = bases.V_S := by rfl
@[simp, grind =] theorem swap_U_R : bases.swap.U_R = bases.V_R := by rfl
@[simp, grind =] theorem swap_V_S : bases.swap.V_S = bases.U_S := by rfl
@[simp, grind =] theorem swap_V_R : bases.swap.V_R = bases.U_R := by rfl
@[simp] theorem swap_swap : bases.swap.swap = bases := by rfl
/-- Boxwise complementary target factor (empty outside `P.proc`). -/
def U_R_box (bases : OneLevelBases P 𝕜) (τ : B) : Matrix (Dom τ) (BoxResIdx P.proc P.ResIdx τ) 𝕜 :=
  Matrix.of fun i j ↦ match j with | .compressed _ r => bases.U_R τ i r
theorem U_R_box_def (τ : B) :
    bases.U_R_box τ = Matrix.of fun i j ↦ match j with | .compressed _ r => bases.U_R τ i r := by
  rfl
@[simp, grind =] theorem U_R_box_compressed_apply {τ : B} (hτ : τ ∈ P.proc)
    (i : Dom τ) (r : P.ResIdx τ) : bases.U_R_box τ i (.compressed hτ r) = bases.U_R τ i r := by rfl
/-- Boxwise complementary source factor (empty outside `P.proc`). -/
def V_R_box (bases : OneLevelBases P 𝕜) (τ : B) : Matrix (Dom τ) (BoxResIdx P.proc P.ResIdx τ) 𝕜 :=
  bases.swap.U_R_box τ
theorem V_R_box_def (τ : B) : bases.V_R_box τ = bases.swap.U_R_box τ := by rfl
@[simp] theorem swap_U_R_box (τ : B) : bases.swap.U_R_box τ = bases.V_R_box τ := by rfl
@[simp] theorem swap_V_R_box (τ : B) : bases.swap.V_R_box τ = bases.U_R_box τ := by rfl
/-- Global block-diagonal complementary target basis `U_R`. -/
def U_R_global (bases : OneLevelBases P 𝕜) : Matrix P.TotalIdx P.ComplIdx 𝕜 :=
  Matrix.blockDiagonal' bases.U_R_box
theorem U_R_global_def : bases.U_R_global = Matrix.blockDiagonal' bases.U_R_box := by rfl
/-- Global block-diagonal complementary source basis `V_R`. -/
def V_R_global (bases : OneLevelBases P 𝕜) : Matrix P.TotalIdx P.ComplIdx 𝕜 := bases.swap.U_R_global
theorem V_R_global_def : bases.V_R_global = Matrix.blockDiagonal' bases.V_R_box := by rfl
@[simp] theorem swap_U_R_global : bases.swap.U_R_global = bases.V_R_global := by rfl
@[simp] theorem swap_V_R_global : bases.swap.V_R_global = bases.U_R_global := by rfl
/-- Complementary-complementary transformed block `C_RR = U_Rᴴ * A * V_R`. -/
def C_RR (bases : OneLevelBases P 𝕜) (A : Matrix P.TotalIdx P.TotalIdx 𝕜) :
    Matrix P.ComplIdx P.ComplIdx 𝕜 := (bases.U_R_global)ᴴ * A * bases.V_R_global
theorem C_RR_def (A : Matrix P.TotalIdx P.TotalIdx 𝕜) :
    bases.C_RR A = (bases.U_R_global)ᴴ * A * bases.V_R_global := by rfl
@[simp] theorem swap_C_RR (A : Matrix P.TotalIdx P.TotalIdx 𝕜) :
    bases.swap.C_RR Aᴴ = (bases.C_RR A)ᴴ := by simp [C_RR_def, Matrix.mul_assoc]

section DecidableDom
variable [∀ τ, DecidableEq (Dom τ)]
/-- Unitary completion predicate on all compressed boxes `τ ∈ P.proc`. -/
def IsUnitary (bases : OneLevelBases P 𝕜) : Prop :=
  ∀ τ ∈ P.proc, IsUnitaryMatrix (Matrix.fromCols (bases.U_S τ) (bases.U_R τ)) ∧
    IsUnitaryMatrix (Matrix.fromCols (bases.V_S τ) (bases.V_R τ))
theorem isUnitary_def : bases.IsUnitary = ∀ τ ∈ P.proc,
    IsUnitaryMatrix (Matrix.fromCols (bases.U_S τ) (bases.U_R τ)) ∧
      IsUnitaryMatrix (Matrix.fromCols (bases.V_S τ) (bases.V_R τ)) := by rfl
@[simp, grind =] theorem isUnitary_iff {bases : OneLevelBases P 𝕜} :
    bases.IsUnitary ↔ ∀ τ ∈ P.proc,
      IsUnitaryMatrix (Matrix.fromCols (bases.U_S τ) (bases.U_R τ)) ∧
        IsUnitaryMatrix (Matrix.fromCols (bases.V_S τ) (bases.V_R τ)) := by rfl
theorem IsUnitary.swap {bases : OneLevelBases P 𝕜} (h : bases.IsUnitary) :
    bases.swap.IsUnitary := fun τ hτ ↦ (h τ hτ).symm
/-- Boxwise surviving target factor (identity outside `P.proc`). -/
def U_S_box (bases : OneLevelBases P 𝕜) (τ : B) :
    Matrix (Dom τ) (BoxSurvIdx P.proc Dom P.k τ) 𝕜 :=
  Matrix.of fun i j ↦ match j with
    | .compressed _ s => bases.U_S τ i s | .uncompressed _ i' => if i = i' then 1 else 0
theorem U_S_box_def (τ : B) : bases.U_S_box τ = Matrix.of fun i j ↦ match j with
    | .compressed _ s => bases.U_S τ i s | .uncompressed _ i' => if i = i' then 1 else 0 := by rfl
@[simp, grind =] theorem U_S_box_compressed_apply {τ : B} (hτ : τ ∈ P.proc) (i : Dom τ)
    (s : Fin (P.k τ)) : bases.U_S_box τ i (.compressed hτ s) = bases.U_S τ i s := by rfl
@[simp, grind =] theorem U_S_box_uncompressed_apply {τ : B} (hτ : τ ∉ P.proc) (i i' : Dom τ) :
    bases.U_S_box τ i (.uncompressed hτ i') = if i = i' then 1 else 0 := by rfl
/-- Boxwise surviving source factor (identity outside `P.proc`). -/
def V_S_box (bases : OneLevelBases P 𝕜) (τ : B) :
    Matrix (Dom τ) (BoxSurvIdx P.proc Dom P.k τ) 𝕜 := bases.swap.U_S_box τ
theorem V_S_box_def (τ : B) : bases.V_S_box τ = bases.swap.U_S_box τ := by rfl
@[simp] theorem swap_U_S_box (τ : B) : bases.swap.U_S_box τ = bases.V_S_box τ := by rfl
@[simp] theorem swap_V_S_box (τ : B) : bases.swap.V_S_box τ = bases.U_S_box τ := by rfl
/-- Boxwise completed target matrix `[U_S_box τ, U_R_box τ]`. -/
def U_box (bases : OneLevelBases P 𝕜) (τ : B) :
    Matrix (Dom τ) (BoxSurvIdx P.proc Dom P.k τ ⊕ BoxResIdx P.proc P.ResIdx τ) 𝕜 :=
  Matrix.fromCols (bases.U_S_box τ) (bases.U_R_box τ)
theorem U_box_def (τ : B) : bases.U_box τ = Matrix.fromCols (bases.U_S_box τ) (bases.U_R_box τ) :=
  by rfl
/-- Boxwise completed source matrix `[V_S_box τ, V_R_box τ]`. -/
def V_box (bases : OneLevelBases P 𝕜) (τ : B) :
    Matrix (Dom τ) (BoxSurvIdx P.proc Dom P.k τ ⊕ BoxResIdx P.proc P.ResIdx τ) 𝕜 :=
  bases.swap.U_box τ
theorem V_box_def (τ : B) : bases.V_box τ = Matrix.fromCols (bases.V_S_box τ) (bases.V_R_box τ) :=
  by rfl
theorem isUnitaryMatrix_U_box (h : bases.IsUnitary) (τ : B) : IsUnitaryMatrix (bases.U_box τ) := by
  by_cases hτ : τ ∈ P.proc
  · let e : BoxSurvIdx P.proc Dom P.k τ ⊕ BoxResIdx P.proc P.ResIdx τ ≃
        Fin (P.k τ) ⊕ P.ResIdx τ :=
      Equiv.sumCongr (BoxSurvIdx.compressedEquiv hτ) (BoxResIdx.compressedEquiv hτ)
    have heq : bases.U_box τ =
        (Matrix.fromCols (bases.U_S τ) (bases.U_R τ)).submatrix (Equiv.refl _) e := by
      ext i (j | j)
      · cases j with | compressed _ _ => rfl | uncompressed hn _ => exact (hn hτ).elim
      · cases j with | compressed _ _ => rfl
    rw [heq]; exact (h τ hτ).1.submatrix_equiv (Equiv.refl _) e
  · have hEmpty : IsEmpty (BoxResIdx P.proc P.ResIdx τ) := BoxResIdx.isEmpty_of_not_mem hτ
    let e : BoxSurvIdx P.proc Dom P.k τ ⊕ BoxResIdx P.proc P.ResIdx τ ≃ Dom τ :=
      (@Equiv.sumEmpty _ _ hEmpty).trans (BoxSurvIdx.uncompressedEquiv hτ)
    have heq : bases.U_box τ = (1 : Matrix (Dom τ) (Dom τ) 𝕜).submatrix (Equiv.refl _) e := by
      ext i (j | j)
      · cases j with
        | compressed hin _ => exact (hτ hin).elim
        | uncompressed _ i' => by_cases hii' : i = i' <;> simp [U_box, e, Matrix.one_apply, hii']
      · exact hEmpty.elim j
    rw [heq]; exact (isUnitaryMatrix_one (Dom τ)).submatrix_equiv (Equiv.refl _) e
theorem isUnitaryMatrix_V_box (h : bases.IsUnitary) (τ : B) : IsUnitaryMatrix (bases.V_box τ) :=
  bases.swap.isUnitaryMatrix_U_box h.swap τ
/-- Global block-diagonal surviving target basis `U_S`. -/
def U_S_global (bases : OneLevelBases P 𝕜) : Matrix P.TotalIdx P.SurvIdx 𝕜 :=
  Matrix.blockDiagonal' bases.U_S_box
theorem U_S_global_def : bases.U_S_global = Matrix.blockDiagonal' bases.U_S_box := by rfl
/-- Global block-diagonal surviving source basis `V_S`. -/
def V_S_global (bases : OneLevelBases P 𝕜) : Matrix P.TotalIdx P.SurvIdx 𝕜 := bases.swap.U_S_global
theorem V_S_global_def : bases.V_S_global = Matrix.blockDiagonal' bases.V_S_box := by rfl
/-- Global target unitary `[U_S, U_R]`. -/
def U_global (bases : OneLevelBases P 𝕜) : Matrix P.TotalIdx (P.SurvIdx ⊕ P.ComplIdx) 𝕜 :=
  Matrix.fromCols bases.U_S_global bases.U_R_global
theorem U_global_def : bases.U_global = Matrix.fromCols bases.U_S_global bases.U_R_global := by rfl
/-- Global source unitary `[V_S, V_R]`. -/
def V_global (bases : OneLevelBases P 𝕜) : Matrix P.TotalIdx (P.SurvIdx ⊕ P.ComplIdx) 𝕜 :=
  Matrix.fromCols bases.V_S_global bases.V_R_global
theorem V_global_def : bases.V_global = Matrix.fromCols bases.V_S_global bases.V_R_global := by rfl
@[simp] theorem swap_U_S_global : bases.swap.U_S_global = bases.V_S_global := by rfl
@[simp] theorem swap_V_S_global : bases.swap.V_S_global = bases.U_S_global := by rfl
@[simp] theorem swap_U_global : bases.swap.U_global = bases.V_global := by rfl
@[simp] theorem swap_V_global : bases.swap.V_global = bases.U_global := by rfl
theorem isUnitaryMatrix_U_global (h : bases.IsUnitary) : IsUnitaryMatrix bases.U_global :=
  isUnitaryMatrix_fromCols_blockDiagonal' (bases.isUnitaryMatrix_U_box h)
theorem isUnitaryMatrix_V_global (h : bases.IsUnitary) : IsUnitaryMatrix bases.V_global :=
  bases.swap.isUnitaryMatrix_U_global h.swap
/-- Transformed matrix `U_globalᴴ * A * V_global` in `(S, R)` block coordinates. -/
def transformedMatrix (bases : OneLevelBases P 𝕜) (A : Matrix P.TotalIdx P.TotalIdx 𝕜) :
    Matrix (P.SurvIdx ⊕ P.ComplIdx) (P.SurvIdx ⊕ P.ComplIdx) 𝕜 :=
  (bases.U_global)ᴴ * A * bases.V_global
theorem transformedMatrix_def (A : Matrix P.TotalIdx P.TotalIdx 𝕜) :
    bases.transformedMatrix A = (bases.U_global)ᴴ * A * bases.V_global := by rfl
/-- Surviving-surviving transformed block `C_SS = U_Sᴴ * A * V_S`. -/
def C_SS (bases : OneLevelBases P 𝕜) (A : Matrix P.TotalIdx P.TotalIdx 𝕜) :
    Matrix P.SurvIdx P.SurvIdx 𝕜 := (bases.U_S_global)ᴴ * A * bases.V_S_global
theorem C_SS_def (A : Matrix P.TotalIdx P.TotalIdx 𝕜) :
    bases.C_SS A = (bases.U_S_global)ᴴ * A * bases.V_S_global := by rfl
/-- Surviving-complementary transformed block `C_SR = U_Sᴴ * A * V_R`. -/
def C_SR (bases : OneLevelBases P 𝕜) (A : Matrix P.TotalIdx P.TotalIdx 𝕜) :
    Matrix P.SurvIdx P.ComplIdx 𝕜 := (bases.U_S_global)ᴴ * A * bases.V_R_global
theorem C_SR_def (A : Matrix P.TotalIdx P.TotalIdx 𝕜) :
    bases.C_SR A = (bases.U_S_global)ᴴ * A * bases.V_R_global := by rfl
/-- Complementary-surviving transformed block `C_RS = U_Rᴴ * A * V_S`. -/
def C_RS (bases : OneLevelBases P 𝕜) (A : Matrix P.TotalIdx P.TotalIdx 𝕜) :
    Matrix P.ComplIdx P.SurvIdx 𝕜 := (bases.U_R_global)ᴴ * A * bases.V_S_global
theorem C_RS_def (A : Matrix P.TotalIdx P.TotalIdx 𝕜) :
    bases.C_RS A = (bases.U_R_global)ᴴ * A * bases.V_S_global := by rfl
@[simp] theorem swap_C_SS (A : Matrix P.TotalIdx P.TotalIdx 𝕜) :
    bases.swap.C_SS Aᴴ = (bases.C_SS A)ᴴ := by simp [C_SS_def, Matrix.mul_assoc]
@[simp] theorem swap_C_SR (A : Matrix P.TotalIdx P.TotalIdx 𝕜) :
    bases.swap.C_SR Aᴴ = (bases.C_RS A)ᴴ := by simp [C_SR_def, C_RS_def, Matrix.mul_assoc]
@[simp] theorem swap_C_RS (A : Matrix P.TotalIdx P.TotalIdx 𝕜) :
    bases.swap.C_RS Aᴴ = (bases.C_SR A)ᴴ := by simp [C_SR_def, C_RS_def, Matrix.mul_assoc]
theorem transformedMatrix_eq_fromBlocks (A : Matrix P.TotalIdx P.TotalIdx 𝕜) :
    bases.transformedMatrix A =
      Matrix.fromBlocks (bases.C_SS A) (bases.C_SR A) (bases.C_RS A) (bases.C_RR A) := by
  rw [transformedMatrix_def, U_global_def, V_global_def, conjTranspose_fromCols,
    Matrix.fromRows_mul, Matrix.fromRows_mul_fromCols]; rfl
/-- Reconstructs a matrix in total coordinates from `(S, R)` blocks. -/
def assemble (bases : OneLevelBases P 𝕜)
    (C_SS : Matrix P.SurvIdx P.SurvIdx 𝕜) (M_SR : Matrix P.SurvIdx P.ComplIdx 𝕜)
    (M_RS : Matrix P.ComplIdx P.SurvIdx 𝕜) (M_RR : Matrix P.ComplIdx P.ComplIdx 𝕜) :
    Matrix P.TotalIdx P.TotalIdx 𝕜 :=
  bases.U_global * Matrix.fromBlocks C_SS M_SR M_RS M_RR * (bases.V_global)ᴴ
theorem assemble_def (C_SS M_SR M_RS M_RR) : bases.assemble C_SS M_SR M_RS M_RR =
    bases.U_global * Matrix.fromBlocks C_SS M_SR M_RS M_RR * (bases.V_global)ᴴ := by rfl
theorem assemble_eq_add (C_SS M_SR M_RS M_RR) :
    bases.assemble C_SS M_SR M_RS M_RR =
      bases.U_S_global * C_SS * (bases.V_S_global)ᴴ +
        bases.U_S_global * M_SR * (bases.V_R_global)ᴴ +
        bases.U_R_global * M_RS * (bases.V_S_global)ᴴ +
        bases.U_R_global * M_RR * (bases.V_R_global)ᴴ := by
  rw [assemble_def, U_global_def, V_global_def, conjTranspose_fromCols,
    Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows]; simp only [Matrix.add_mul]; abel
theorem conjTranspose_assemble (C_SS M_SR M_RS M_RR) :
    (bases.assemble C_SS M_SR M_RS M_RR)ᴴ = bases.swap.assemble C_SSᴴ M_RSᴴ M_SRᴴ M_RRᴴ := by
  rw [assemble_def, bases.swap.assemble_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.fromBlocks_conjTranspose, ← Matrix.mul_assoc]; rfl
theorem assemble_exact (h : bases.IsUnitary) (A : Matrix P.TotalIdx P.TotalIdx 𝕜) :
    bases.assemble (bases.C_SS A) (bases.C_SR A) (bases.C_RS A) (bases.C_RR A) = A := by
  have hU := bases.isUnitaryMatrix_U_global h; have hV := bases.isUnitaryMatrix_V_global h
  rw [assemble_def, ← bases.transformedMatrix_eq_fromBlocks A, transformedMatrix_def]
  calc bases.U_global * ((bases.U_global)ᴴ * A * bases.V_global) * (bases.V_global)ᴴ
      = (bases.U_global * (bases.U_global)ᴴ) * A * (bases.V_global * (bases.V_global)ᴴ) := by
          simp only [Matrix.mul_assoc]
    _ = A := by rw [hU.2, hV.2, Matrix.one_mul, Matrix.mul_one]
theorem frobenius_norm_sub_assemble (h : bases.IsUnitary)
    (A : Matrix P.TotalIdx P.TotalIdx 𝕜) (C_SS M_SR M_RS M_RR) :
    ‖A - bases.assemble C_SS M_SR M_RS M_RR‖ =
      ‖bases.transformedMatrix A - Matrix.fromBlocks C_SS M_SR M_RS M_RR‖ := by
  have hA : A = bases.U_global * bases.transformedMatrix A * (bases.V_global)ᴴ := by
    rw [bases.transformedMatrix_eq_fromBlocks A]; exact (bases.assemble_exact h A).symm
  have hdiff : A - bases.assemble C_SS M_SR M_RS M_RR = bases.U_global *
      (bases.transformedMatrix A - Matrix.fromBlocks C_SS M_SR M_RS M_RR) * (bases.V_global)ᴴ := by
    nth_rw 1 [hA]; rw [assemble_def, ← Matrix.sub_mul, ← Matrix.mul_sub]
  rw [hdiff, frobenius_norm_conj_of_orthonormalCols
    (bases.isUnitaryMatrix_U_global h).isOrthonormalCols
    (bases.isUnitaryMatrix_V_global h).isOrthonormalCols]
end DecidableDom
end OneLevelBases

/-! ### 3. Admissible Class $\mathcal{M}$, $\mathrm{opt}(\mathbf{A})$, and Far-Field Bounds -/

private lemma blockDiagonal'_mul_mul_conjTranspose_apply {B : Type*} [Fintype B] [DecidableEq B]
    {Row₁ Row₂ Col₁ Col₂ : B → Type*} [∀ τ, Fintype (Col₁ τ)] [∀ τ, Fintype (Col₂ τ)]
    {𝕜 : Type*} [RCLike 𝕜]
    (F : ∀ τ, Matrix (Row₁ τ) (Col₁ τ) 𝕜) (G : ∀ τ, Matrix (Row₂ τ) (Col₂ τ) 𝕜)
    (M : Matrix (Σ τ, Col₁ τ) (Σ τ, Col₂ τ) 𝕜) (τ σ : B) (i : Row₁ τ) (j : Row₂ σ) :
    (Matrix.blockDiagonal' F * M * (Matrix.blockDiagonal' G)ᴴ) ⟨τ, i⟩ ⟨σ, j⟩ =
      (F τ * M.submatrix (fun a ↦ ⟨τ, a⟩) (fun b ↦ ⟨σ, b⟩) * (G σ)ᴴ) i j := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply]
  rw [← Finset.univ_sigma_univ, Finset.sum_sigma, Finset.sum_eq_single τ]
  · simp only [Matrix.blockDiagonal'_apply_eq]
    refine Finset.sum_congr rfl fun a _ ↦ congrArg (F τ i a * ·) ?_
    rw [← Finset.univ_sigma_univ, Finset.sum_sigma, Finset.sum_eq_single σ]
    · simp only [Matrix.blockDiagonal'_apply_eq]
    · intro b _ hb; exact Finset.sum_eq_zero fun _ _ ↦ by
        rw [Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hb), star_zero, mul_zero]
    · exact fun h ↦ (h (Finset.mem_univ σ)).elim
  · intro b _ hb; exact Finset.sum_eq_zero fun _ _ ↦ by
      rw [Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hb), zero_mul]
  · exact fun h ↦ (h (Finset.mem_univ τ)).elim

theorem conjTranspose_blockDiagonal'_mul_mul_apply {B : Type*} [Fintype B] [DecidableEq B]
    {Dom Col₁ Col₂ : B → Type*} [∀ τ, Fintype (Dom τ)] {𝕜 : Type*} [RCLike 𝕜]
    (F : ∀ τ, Matrix (Dom τ) (Col₁ τ) 𝕜) (G : ∀ τ, Matrix (Dom τ) (Col₂ τ) 𝕜)
    (M : Matrix (Σ τ, Dom τ) (Σ τ, Dom τ) 𝕜) (τ σ : B) (a : Col₁ τ) (b : Col₂ σ) :
    ((Matrix.blockDiagonal' F)ᴴ * M * Matrix.blockDiagonal' G) ⟨τ, a⟩ ⟨σ, b⟩ =
      ((F τ)ᴴ * M.submatrix (fun i ↦ ⟨τ, i⟩) (fun j ↦ ⟨σ, j⟩) * G σ) a b := by
  simpa [Matrix.blockDiagonal'_conjTranspose] using
    blockDiagonal'_mul_mul_conjTranspose_apply (fun c ↦ (F c)ᴴ) (fun c ↦ (G c)ᴴ) M τ σ a b

namespace BoxPartition

variable {B : Type*} [Fintype B] [DecidableEq B] {Dom : B → Type*} [∀ τ, Fintype (Dom τ)]
  (P : BoxPartition B Dom)

/-- Subblock `A_{τ, σ}` between boxes `τ` and `σ`. -/
def boxBlock {𝕜 : Type*} (A : Matrix P.TotalIdx P.TotalIdx 𝕜) (τ σ : B) :
    Matrix (Dom τ) (Dom σ) 𝕜 := A.submatrix (fun i ↦ ⟨τ, i⟩) (fun j ↦ ⟨σ, j⟩)
theorem boxBlock_def {𝕜 : Type*} (A : Matrix P.TotalIdx P.TotalIdx 𝕜) (τ σ : B) :
    P.boxBlock A τ σ = A.submatrix (fun i ↦ ⟨τ, i⟩) (fun j ↦ ⟨σ, j⟩) := by rfl
@[simp, grind =] theorem boxBlock_apply {𝕜 : Type*} (A : Matrix P.TotalIdx P.TotalIdx 𝕜)
    (τ σ : B) (i : Dom τ) (j : Dom σ) : P.boxBlock A τ σ i j = A ⟨τ, i⟩ ⟨σ, j⟩ := by rfl
/-- Near-field row block `A_{τ, near τ}` of box `τ`. -/
def nearRowBlock {𝕜 : Type*} (A : Matrix P.TotalIdx P.TotalIdx 𝕜) (τ : B) :
    Matrix (Dom τ) (P.NearIdx τ) 𝕜 := A.submatrix (fun i ↦ ⟨τ, i⟩) (fun j ↦ ⟨j.1.1, j.2⟩)
theorem nearRowBlock_def {𝕜 : Type*} (A : Matrix P.TotalIdx P.TotalIdx 𝕜) (τ : B) :
    P.nearRowBlock A τ = A.submatrix (fun i ↦ ⟨τ, i⟩) (fun j ↦ ⟨j.1.1, j.2⟩) := by rfl
@[simp, grind =] theorem nearRowBlock_apply {𝕜 : Type*} (A : Matrix P.TotalIdx P.TotalIdx 𝕜)
    (τ : B) (i : Dom τ) (j : P.NearIdx τ) : P.nearRowBlock A τ i j = A ⟨τ, i⟩ ⟨j.1.1, j.2⟩ := by rfl
/-- Far-field row block `A_{τ, farBoxes τ}` of box `τ`. -/
def farRowBlock {𝕜 : Type*} (A : Matrix P.TotalIdx P.TotalIdx 𝕜) (τ : B) :
    Matrix (Dom τ) (P.FarIdx τ) 𝕜 := A.submatrix (fun i ↦ ⟨τ, i⟩) (fun j ↦ ⟨j.1.1, j.2⟩)
theorem farRowBlock_def {𝕜 : Type*} (A : Matrix P.TotalIdx P.TotalIdx 𝕜) (τ : B) :
    P.farRowBlock A τ = A.submatrix (fun i ↦ ⟨τ, i⟩) (fun j ↦ ⟨j.1.1, j.2⟩) := by rfl
@[simp, grind =] theorem farRowBlock_apply {𝕜 : Type*} (A : Matrix P.TotalIdx P.TotalIdx 𝕜)
    (τ : B) (i : Dom τ) (j : P.FarIdx τ) : P.farRowBlock A τ i j = A ⟨τ, i⟩ ⟨j.1.1, j.2⟩ := by rfl
/-- Far-field column block `A_{farBoxes τ, τ}` of box `τ`. -/
def farColBlock {𝕜 : Type*} (A : Matrix P.TotalIdx P.TotalIdx 𝕜) (τ : B) :
    Matrix (P.FarIdx τ) (Dom τ) 𝕜 := A.submatrix (fun i ↦ ⟨i.1.1, i.2⟩) (fun j ↦ ⟨τ, j⟩)
theorem farColBlock_def {𝕜 : Type*} (A : Matrix P.TotalIdx P.TotalIdx 𝕜) (τ : B) :
    P.farColBlock A τ = A.submatrix (fun i ↦ ⟨i.1.1, i.2⟩) (fun j ↦ ⟨τ, j⟩) := by rfl
@[simp, grind =] theorem farColBlock_apply {𝕜 : Type*} (A : Matrix P.TotalIdx P.TotalIdx 𝕜)
    (τ : B) (i : P.FarIdx τ) (j : Dom τ) : P.farColBlock A τ i j = A ⟨i.1.1, i.2⟩ ⟨τ, j⟩ := by rfl
@[simp] theorem conjTranspose_farColBlock {𝕜 : Type*} [Star 𝕜]
    (A : Matrix P.TotalIdx P.TotalIdx 𝕜) (τ : B) :
    (P.farColBlock A τ)ᴴ = P.farRowBlock Aᴴ τ := by rfl
@[simp] theorem conjTranspose_farRowBlock {𝕜 : Type*} [Star 𝕜]
    (A : Matrix P.TotalIdx P.TotalIdx 𝕜) (τ : B) :
    (P.farRowBlock A τ)ᴴ = P.farColBlock Aᴴ τ := by rfl

/-- Near-field support predicate on `SR` blocks. -/
def IsNearSupportedSR {𝕜 : Type*} [Zero 𝕜] (M_SR : Matrix P.SurvIdx P.ComplIdx 𝕜) : Prop :=
  ∀ i j, j.1 ∉ P.near i.1 → M_SR i j = 0
theorem isNearSupportedSR_def {𝕜 : Type*} [Zero 𝕜] (M_SR : Matrix P.SurvIdx P.ComplIdx 𝕜) :
    P.IsNearSupportedSR M_SR = ∀ i j, j.1 ∉ P.near i.1 → M_SR i j = 0 := by rfl
@[simp, grind =] theorem isNearSupportedSR_iff {𝕜 : Type*} [Zero 𝕜]
    {M_SR : Matrix P.SurvIdx P.ComplIdx 𝕜} :
    P.IsNearSupportedSR M_SR ↔ ∀ i j, j.1 ∉ P.near i.1 → M_SR i j = 0 := by rfl
/-- Near-field support predicate on `RS` blocks. -/
def IsNearSupportedRS {𝕜 : Type*} [Zero 𝕜] (M_RS : Matrix P.ComplIdx P.SurvIdx 𝕜) : Prop :=
  ∀ i j, j.1 ∉ P.near i.1 → M_RS i j = 0
theorem isNearSupportedRS_def {𝕜 : Type*} [Zero 𝕜] (M_RS : Matrix P.ComplIdx P.SurvIdx 𝕜) :
    P.IsNearSupportedRS M_RS = ∀ i j, j.1 ∉ P.near i.1 → M_RS i j = 0 := by rfl
@[simp, grind =] theorem isNearSupportedRS_iff {𝕜 : Type*} [Zero 𝕜]
    {M_RS : Matrix P.ComplIdx P.SurvIdx 𝕜} :
    P.IsNearSupportedRS M_RS ↔ ∀ i j, j.1 ∉ P.near i.1 → M_RS i j = 0 := by rfl
/-- Near-field support predicate on `RR` blocks. -/
def IsNearSupportedRR {𝕜 : Type*} [Zero 𝕜] (M_RR : Matrix P.ComplIdx P.ComplIdx 𝕜) : Prop :=
  ∀ i j, j.1 ∉ P.near i.1 → M_RR i j = 0
theorem isNearSupportedRR_def {𝕜 : Type*} [Zero 𝕜] (M_RR : Matrix P.ComplIdx P.ComplIdx 𝕜) :
    P.IsNearSupportedRR M_RR = ∀ i j, j.1 ∉ P.near i.1 → M_RR i j = 0 := by rfl
@[simp, grind =] theorem isNearSupportedRR_iff {𝕜 : Type*} [Zero 𝕜]
    {M_RR : Matrix P.ComplIdx P.ComplIdx 𝕜} :
    P.IsNearSupportedRR M_RR ↔ ∀ i j, j.1 ∉ P.near i.1 → M_RR i j = 0 := by rfl

theorem IsNearSupportedSR.conjTranspose {P : BoxPartition B Dom} {𝕜 : Type*} [RCLike 𝕜]
    {M_SR : Matrix P.SurvIdx P.ComplIdx 𝕜} (h : P.IsNearSupportedSR M_SR) :
    P.IsNearSupportedRS M_SRᴴ := fun i j hij ↦ by simp [h j i (mt (P.near_symm i.1 j.1).mpr hij)]
theorem IsNearSupportedRS.conjTranspose {P : BoxPartition B Dom} {𝕜 : Type*} [RCLike 𝕜]
    {M_RS : Matrix P.ComplIdx P.SurvIdx 𝕜} (h : P.IsNearSupportedRS M_RS) :
    P.IsNearSupportedSR M_RSᴴ := fun i j hij ↦ by simp [h j i (mt (P.near_symm i.1 j.1).mpr hij)]
theorem IsNearSupportedRR.conjTranspose {P : BoxPartition B Dom} {𝕜 : Type*} [RCLike 𝕜]
    {M_RR : Matrix P.ComplIdx P.ComplIdx 𝕜} (h : P.IsNearSupportedRR M_RR) :
    P.IsNearSupportedRR M_RRᴴ := fun i j hij ↦ by simp [h j i (mt (P.near_symm i.1 j.1).mpr hij)]

theorem sum_frobenius_norm_sq_farRowBlock_sub_le {𝕜 : Type*} [RCLike 𝕜]
    (A Ā : Matrix P.TotalIdx P.TotalIdx 𝕜) :
    ∑ τ ∈ P.proc, ‖P.farRowBlock A τ - P.farRowBlock Ā τ‖ ^ 2 ≤ ‖A - Ā‖ ^ 2 := by
  set E : Matrix P.TotalIdx P.TotalIdx 𝕜 := A - Ā
  have hsub (τ : B) : P.farRowBlock A τ - P.farRowBlock Ā τ = P.farRowBlock E τ := rfl
  simp_rw [hsub, frobenius_norm_sq_eq_sum, farRowBlock_apply]
  rw [← Finset.univ_sigma_univ, Finset.sum_sigma]
  refine (Finset.sum_le_sum fun τ _ ↦ Finset.sum_le_sum fun i _ ↦ ?_).trans
    (Finset.sum_le_univ_sum_of_nonneg fun _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [← Finset.univ_sigma_univ, Finset.sum_sigma, Finset.sum_sigma]
  have hatt : ∑ a : P.farBoxes τ, ∑ s : Dom a.1, ‖E ⟨τ, i⟩ ⟨a.1, s⟩‖ ^ 2 =
      ∑ σ ∈ P.farBoxes τ, ∑ j : Dom σ, ‖E ⟨τ, i⟩ ⟨σ, j⟩‖ ^ 2 :=
    Finset.sum_attach (P.farBoxes τ) fun σ ↦ ∑ j : Dom σ, ‖E ⟨τ, i⟩ ⟨σ, j⟩‖ ^ 2
  rw [hatt]; exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem sum_frobenius_norm_sq_farColBlock_sub_le {𝕜 : Type*} [RCLike 𝕜]
    (A Ā : Matrix P.TotalIdx P.TotalIdx 𝕜) :
    ∑ σ ∈ P.proc, ‖P.farColBlock A σ - P.farColBlock Ā σ‖ ^ 2 ≤ ‖A - Ā‖ ^ 2 := by
  have hnorm (σ : B) : ‖P.farColBlock A σ - P.farColBlock Ā σ‖ =
      ‖P.farRowBlock Aᴴ σ - P.farRowBlock Āᴴ σ‖ := by
    rw [← Matrix.frobenius_norm_conjTranspose, Matrix.conjTranspose_sub,
      conjTranspose_farColBlock, conjTranspose_farColBlock]
  have hE : ‖Aᴴ - Āᴴ‖ = ‖A - Ā‖ := by
    rw [← Matrix.conjTranspose_sub, Matrix.frobenius_norm_conjTranspose]
  simp_rw [hnorm]; rw [← hE]; exact P.sum_frobenius_norm_sq_farRowBlock_sub_le Aᴴ Āᴴ

section ClassAndOpt

variable [∀ τ, DecidableEq (Dom τ)]

/-- Admissible one-level comparison class $\mathcal{M}$. -/
def OneLevelClass (P : BoxPartition B Dom) (𝕜 : Type*) [RCLike 𝕜] :
    Set (Matrix P.TotalIdx P.TotalIdx 𝕜) :=
  {Ā | ∃ (bases : OneLevelBases P 𝕜) (C_SS : Matrix P.SurvIdx P.SurvIdx 𝕜)
      (M_SR : Matrix P.SurvIdx P.ComplIdx 𝕜) (M_RS : Matrix P.ComplIdx P.SurvIdx 𝕜)
      (M_RR : Matrix P.ComplIdx P.ComplIdx 𝕜),
    bases.IsUnitary ∧ P.IsNearSupportedSR M_SR ∧ P.IsNearSupportedRS M_RS ∧
      P.IsNearSupportedRR M_RR ∧ Ā = bases.assemble C_SS M_SR M_RS M_RR}
theorem oneLevelClass_def (𝕜 : Type*) [RCLike 𝕜] : P.OneLevelClass 𝕜 =
    {Ā | ∃ (bases : OneLevelBases P 𝕜), ∃ C_SS M_SR M_RS M_RR,
      bases.IsUnitary ∧ P.IsNearSupportedSR M_SR ∧ P.IsNearSupportedRS M_RS ∧
        P.IsNearSupportedRR M_RR ∧ Ā = bases.assemble C_SS M_SR M_RS M_RR} := by rfl
@[simp, grind =] theorem mem_oneLevelClass_iff {𝕜 : Type*} [RCLike 𝕜]
    {Ā : Matrix P.TotalIdx P.TotalIdx 𝕜} : Ā ∈ P.OneLevelClass 𝕜 ↔
      ∃ (bases : OneLevelBases P 𝕜), ∃ C_SS M_SR M_RS M_RR,
        bases.IsUnitary ∧ P.IsNearSupportedSR M_SR ∧ P.IsNearSupportedRS M_RS ∧
          P.IsNearSupportedRR M_RR ∧ Ā = bases.assemble C_SS M_SR M_RS M_RR := by rfl

theorem zero_mem_oneLevelClass (𝕜 : Type*) [RCLike 𝕜] :
    (0 : Matrix P.TotalIdx P.TotalIdx 𝕜) ∈ P.OneLevelClass 𝕜 := by
  let z := fun τ : B ↦ (0 : Matrix (Dom τ) (Fin 0) 𝕜)
  let uS := fun τ ↦ if hτ : τ ∈ P.proc then topLeftSingularCols (z τ) (P.k τ) (P.k_le τ hτ) else 0
  let uR := fun τ ↦
    if hτ : τ ∈ P.proc then complLeftSingularCols (z τ) (P.k τ) (P.k_le τ hτ) else 0
  have hU : (OneLevelBases.mk uS uR uS uR).IsUnitary := fun τ hτ ↦ by
    simp only [uS, uR, hτ, ↓reduceDIte]
    exact ⟨isUnitaryMatrix_fromCols_leftSingularCols _ _ _,
      isUnitaryMatrix_fromCols_leftSingularCols _ _ _⟩
  exact ⟨⟨uS, uR, uS, uR⟩, 0, 0, 0, 0, hU, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl,
    by simp [OneLevelBases.assemble_def]⟩

theorem conjTranspose_mem_oneLevelClass {𝕜 : Type*} [RCLike 𝕜]
    {Ā : Matrix P.TotalIdx P.TotalIdx 𝕜} (hĀ : Ā ∈ P.OneLevelClass 𝕜) :
    Āᴴ ∈ P.OneLevelClass 𝕜 := by
  rcases P.mem_oneLevelClass_iff.mp hĀ with ⟨bases, C_SS, M_SR, M_RS, M_RR, hU, hSR, hRS, hRR, rfl⟩
  exact P.mem_oneLevelClass_iff.mpr ⟨bases.swap, C_SSᴴ, M_RSᴴ, M_SRᴴ, M_RRᴴ, hU.swap,
    hRS.conjTranspose, hSR.conjTranspose, hRR.conjTranspose,
    bases.conjTranspose_assemble C_SS M_SR M_RS M_RR⟩

/-- Best Frobenius-norm one-level approximation error
`opt(A) := inf_{Ā ∈ M} ‖A - Ā‖_F`. -/
def oneLevelOpt (P : BoxPartition B Dom) {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix P.TotalIdx P.TotalIdx 𝕜) : ℝ := sInf ((fun Ā ↦ ‖A - Ā‖) '' P.OneLevelClass 𝕜)
theorem oneLevelOpt_def {𝕜 : Type*} [RCLike 𝕜] (A : Matrix P.TotalIdx P.TotalIdx 𝕜) :
    P.oneLevelOpt A = sInf ((fun Ā ↦ ‖A - Ā‖) '' P.OneLevelClass 𝕜) := by rfl
theorem oneLevelOpt_nonneg {𝕜 : Type*} [RCLike 𝕜] (A : Matrix P.TotalIdx P.TotalIdx 𝕜) :
    0 ≤ P.oneLevelOpt A := Real.sInf_nonneg fun _ ⟨_, _, hrfl⟩ ↦ hrfl ▸ norm_nonneg _
theorem oneLevelOpt_le_of_mem {𝕜 : Type*} [RCLike 𝕜] (A : Matrix P.TotalIdx P.TotalIdx 𝕜)
    {Ā : Matrix P.TotalIdx P.TotalIdx 𝕜} (hĀ : Ā ∈ P.OneLevelClass 𝕜) :
    P.oneLevelOpt A ≤ ‖A - Ā‖ :=
  csInf_le ⟨0, fun _ ⟨_, _, hrfl⟩ ↦ hrfl ▸ norm_nonneg _⟩ ⟨Ā, hĀ, rfl⟩

private lemma oneLevelOpt_conjTranspose_le {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix P.TotalIdx P.TotalIdx 𝕜) : P.oneLevelOpt Aᴴ ≤ P.oneLevelOpt A := by
  rw [P.oneLevelOpt_def A]
  refine le_csInf ⟨‖A - 0‖, ⟨0, P.zero_mem_oneLevelClass 𝕜, rfl⟩⟩ fun _ ⟨Ā, hĀ, hEq⟩ ↦ ?_
  subst hEq; dsimp only
  rw [← Matrix.frobenius_norm_conjTranspose (A - Ā), Matrix.conjTranspose_sub]
  exact P.oneLevelOpt_le_of_mem Aᴴ (P.conjTranspose_mem_oneLevelClass hĀ)

theorem oneLevelOpt_conjTranspose {𝕜 : Type*} [RCLike 𝕜] (A : Matrix P.TotalIdx P.TotalIdx 𝕜) :
    P.oneLevelOpt Aᴴ = P.oneLevelOpt A :=
  le_antisymm (P.oneLevelOpt_conjTranspose_le A) (by simpa using P.oneLevelOpt_conjTranspose_le Aᴴ)

/-- Every competitor $\overline{\mathbf{A}} \in \mathcal{M}$ has far-field row block rank at most
$k_\tau$ on each compressed box $\tau \in \mathcal{T}$. -/
theorem rank_farRowBlock_le_of_mem_oneLevelClass {𝕜 : Type*} [RCLike 𝕜]
    {Ā : Matrix P.TotalIdx P.TotalIdx 𝕜} (hĀ : Ā ∈ P.OneLevelClass 𝕜)
    {τ : B} (hτ : τ ∈ P.proc) : (P.farRowBlock Ā τ).rank ≤ P.k τ := by
  rcases P.mem_oneLevelClass_iff.mp hĀ with ⟨bases, C_SS, M_SR, M_RS, M_RR, _, _, hRS, hRR, rfl⟩
  let N := C_SS * (bases.V_S_global)ᴴ + M_SR * (bases.V_R_global)ᴴ
  let W : Matrix (Fin (P.k τ)) (P.FarIdx τ) 𝕜 :=
    Matrix.of fun s y ↦ N ⟨τ, .compressed hτ s⟩ ⟨y.1.1, y.2⟩
  have hfac : P.farRowBlock (bases.assemble C_SS M_SR M_RS M_RR) τ = bases.U_S τ * W := by
    ext i y; have hfar : y.1.1 ∉ P.near τ := P.mem_farBoxes_iff.mp y.1.2
    rw [farRowBlock_apply, bases.assemble_eq_add]; simp only [Matrix.add_apply]
    have hRS0 : (bases.U_R_global * M_RS * (bases.V_S_global)ᴴ) ⟨τ, i⟩ ⟨y.1.1, y.2⟩ = 0 := by
      rw [bases.U_R_global_def, bases.V_S_global_def, blockDiagonal'_mul_mul_conjTranspose_apply]
      simp [show M_RS.submatrix (fun a ↦ ⟨τ, a⟩) (fun b ↦ ⟨y.1.1, b⟩) = 0 from
        Matrix.ext fun a b ↦ P.isNearSupportedRS_iff.mp hRS ⟨τ, a⟩ ⟨y.1.1, b⟩ hfar]
    have hRR0 : (bases.U_R_global * M_RR * (bases.V_R_global)ᴴ) ⟨τ, i⟩ ⟨y.1.1, y.2⟩ = 0 := by
      rw [bases.U_R_global_def, bases.V_R_global_def, blockDiagonal'_mul_mul_conjTranspose_apply]
      simp [show M_RR.submatrix (fun a ↦ ⟨τ, a⟩) (fun b ↦ ⟨y.1.1, b⟩) = 0 from
        Matrix.ext fun a b ↦ P.isNearSupportedRR_iff.mp hRR ⟨τ, a⟩ ⟨y.1.1, b⟩ hfar]
    have hcomb : (bases.U_S_global * C_SS * (bases.V_S_global)ᴴ) ⟨τ, i⟩ ⟨y.1.1, y.2⟩ +
        (bases.U_S_global * M_SR * (bases.V_R_global)ᴴ) ⟨τ, i⟩ ⟨y.1.1, y.2⟩ =
        (bases.U_S_global * N) ⟨τ, i⟩ ⟨y.1.1, y.2⟩ := by
      simp only [N, Matrix.mul_add, ← Matrix.mul_assoc, Matrix.add_apply]
    rw [hRS0, hRR0, add_zero, add_zero, hcomb, bases.U_S_global_def, Matrix.mul_apply,
      ← Finset.univ_sigma_univ, Finset.sum_sigma, Finset.sum_eq_single τ]
    · simp only [Matrix.blockDiagonal'_apply_eq]
      rw [← (BoxSurvIdx.compressedEquiv hτ).symm.sum_comp]; simp [Matrix.mul_apply, W]
    · intro b _ hb; exact Finset.sum_eq_zero fun _ _ ↦ by
        rw [Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hb), zero_mul]
    · exact fun h ↦ (h (Finset.mem_univ τ)).elim
  rw [hfac]
  exact (Matrix.rank_mul_le_left (bases.U_S τ) W).trans
    ((bases.U_S τ).rank_le_card_width.trans_eq (Fintype.card_fin (P.k τ)))

/-- Every competitor $\overline{\mathbf{A}} \in \mathcal{M}$ has far-field column block rank at most
$k_\tau$ on each compressed box $\tau \in \mathcal{T}$. -/
theorem rank_farColBlock_le_of_mem_oneLevelClass {𝕜 : Type*} [RCLike 𝕜]
    {Ā : Matrix P.TotalIdx P.TotalIdx 𝕜} (hĀ : Ā ∈ P.OneLevelClass 𝕜)
    {τ : B} (hτ : τ ∈ P.proc) : (P.farColBlock Ā τ).rank ≤ P.k τ := by
  rw [← Matrix.rank_conjTranspose, conjTranspose_farColBlock]
  exact P.rank_farRowBlock_le_of_mem_oneLevelClass (P.conjTranspose_mem_oneLevelClass hĀ) hτ

private lemma complLeftSingularCols_conjTranspose_mul_eq_zero_of_rank_le
    {m l : Type*} [Fintype m] [DecidableEq m] [Fintype l] {𝕜 : Type*} [RCLike 𝕜]
    (M : Matrix m l 𝕜) {k : ℕ} (hk : k ≤ Fintype.card m) (hrank : M.rank ≤ k) :
    (complLeftSingularCols M k hk)ᴴ * M = 0 := by
  have hle := frobenius_norm_sq_one_sub_topLeftSingularCols_mul_le M k hk hrank
  rw [sub_self, norm_zero, ← frobenius_norm_complLeftSingularCols_conjTranspose_mul_eq] at hle
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by simpa using hle) (sq_nonneg _)))

/-- If every non-neighboring block `(τ, σ)` of `C_bar` factors on the left through a `k' τ ≤ k τ`
basis when `τ ∈ P.proc` and on the right through a `k' σ ≤ k σ` basis when `σ ∈ P.proc`, then
`C_bar ∈ P.OneLevelClass 𝕜`. -/
theorem mem_oneLevelClass_of_far_row_col_factor {𝕜 : Type*} [RCLike 𝕜]
    {C_bar : Matrix P.TotalIdx P.TotalIdx 𝕜} (k' : B → ℕ) (hk' : ∀ τ ∈ P.proc, k' τ ≤ P.k τ)
    (L : ∀ τ : P.proc, Matrix (Dom τ.1) (Fin (k' τ.1)) 𝕜)
    (R : ∀ σ : P.proc, Matrix (Dom σ.1) (Fin (k' σ.1)) 𝕜)
    (hL : ∀ (τ : P.proc) (σ : B), σ ∉ P.near τ.1 →
      ∃ M₁ : Matrix (Fin (k' τ.1)) (Dom σ) 𝕜, P.boxBlock C_bar τ.1 σ = L τ * M₁)
    (hR : ∀ (τ : B) (σ : P.proc), σ.1 ∉ P.near τ →
      ∃ M₂ : Matrix (Dom τ) (Fin (k' σ.1)) 𝕜, P.boxBlock C_bar τ σ.1 = M₂ * (R σ)ᴴ) :
    C_bar ∈ P.OneLevelClass 𝕜 := by
  let bases : OneLevelBases P 𝕜 :=
    { U_S := fun τ ↦ if hτ : τ ∈ P.proc then
        topLeftSingularCols (L ⟨τ, hτ⟩) (P.k τ) (P.k_le τ hτ) else 0
      U_R := fun τ ↦ if hτ : τ ∈ P.proc then
        complLeftSingularCols (L ⟨τ, hτ⟩) (P.k τ) (P.k_le τ hτ) else 0
      V_S := fun σ ↦ if hσ : σ ∈ P.proc then
        topLeftSingularCols (R ⟨σ, hσ⟩) (P.k σ) (P.k_le σ hσ) else 0
      V_R := fun σ ↦ if hσ : σ ∈ P.proc then
        complLeftSingularCols (R ⟨σ, hσ⟩) (P.k σ) (P.k_le σ hσ) else 0 }
  have hU : bases.IsUnitary := fun τ hτ ↦ by
    simp only [bases, hτ, ↓reduceDIte]
    exact ⟨isUnitaryMatrix_fromCols_leftSingularCols _ _ _,
      isUnitaryMatrix_fromCols_leftSingularCols _ _ _⟩
  have hUR_ann (τ : B) (hτ : τ ∈ P.proc) : (bases.U_R_box τ)ᴴ * L ⟨τ, hτ⟩ = 0 := by
    have h0 : (bases.U_R τ)ᴴ * L ⟨τ, hτ⟩ = 0 := by
      simp only [bases, hτ, ↓reduceDIte]
      exact complLeftSingularCols_conjTranspose_mul_eq_zero_of_rank_le (L ⟨τ, hτ⟩) (P.k_le τ hτ)
        ((L ⟨τ, hτ⟩).rank_le_card_width.trans ((Fintype.card_fin (k' τ)).le.trans (hk' τ hτ)))
    ext ⟨_, r⟩ j; exact congrArg (fun X ↦ X r j) h0
  have hVR_ann (σ : B) (hσ : σ ∈ P.proc) : (R ⟨σ, hσ⟩)ᴴ * bases.V_R_box σ = 0 := by
    have h0' : (bases.V_R σ)ᴴ * R ⟨σ, hσ⟩ = 0 := by
      simp only [bases, hσ, ↓reduceDIte]
      exact complLeftSingularCols_conjTranspose_mul_eq_zero_of_rank_le (R ⟨σ, hσ⟩) (P.k_le σ hσ)
        ((R ⟨σ, hσ⟩).rank_le_card_width.trans ((Fintype.card_fin (k' σ)).le.trans (hk' σ hσ)))
    have h0 : (R ⟨σ, hσ⟩)ᴴ * bases.V_R σ = 0 := by simpa using congrArg Matrix.conjTranspose h0'
    ext i ⟨_, r⟩; exact congrArg (fun X ↦ X i r) h0
  have hSR : P.IsNearSupportedSR (bases.C_SR C_bar) := by
    rintro ⟨τ, s⟩ ⟨σ, ⟨hσ, r⟩⟩ hfar; obtain ⟨M₂, hM₂⟩ := hR τ ⟨σ, hσ⟩ hfar
    rw [bases.C_SR_def, bases.U_S_global_def, bases.V_R_global_def,
      conjTranspose_blockDiagonal'_mul_mul_apply, ← P.boxBlock_def C_bar τ σ, hM₂,
      Matrix.mul_assoc ((bases.U_S_box τ)ᴴ), Matrix.mul_assoc M₂, hVR_ann σ hσ,
      Matrix.mul_zero, Matrix.mul_zero, Matrix.zero_apply]
  have hRS : P.IsNearSupportedRS (bases.C_RS C_bar) := by
    rintro ⟨τ, ⟨hτ, r⟩⟩ ⟨σ, s⟩ hfar; obtain ⟨M₁, hM₁⟩ := hL ⟨τ, hτ⟩ σ hfar
    rw [bases.C_RS_def, bases.U_R_global_def, bases.V_S_global_def,
      conjTranspose_blockDiagonal'_mul_mul_apply, ← P.boxBlock_def C_bar τ σ, hM₁,
      ← Matrix.mul_assoc ((bases.U_R_box τ)ᴴ), hUR_ann τ hτ, Matrix.zero_mul, Matrix.zero_mul,
      Matrix.zero_apply]
  have hRR : P.IsNearSupportedRR (bases.C_RR C_bar) := by
    rintro ⟨τ, ⟨hτ, r⟩⟩ ⟨σ, ⟨hσ, r'⟩⟩ hfar; obtain ⟨M₁, hM₁⟩ := hL ⟨τ, hτ⟩ σ hfar
    rw [bases.C_RR_def, bases.U_R_global_def, bases.V_R_global_def,
      conjTranspose_blockDiagonal'_mul_mul_apply, ← P.boxBlock_def C_bar τ σ, hM₁,
      ← Matrix.mul_assoc ((bases.U_R_box τ)ᴴ), hUR_ann τ hτ, Matrix.zero_mul, Matrix.zero_mul,
      Matrix.zero_apply]
  exact P.mem_oneLevelClass_iff.mpr ⟨bases, bases.C_SS C_bar, bases.C_SR C_bar,
    bases.C_RS C_bar, bases.C_RR C_bar, hU, hSR, hRS, hRR, (bases.assemble_exact hU C_bar).symm⟩

/-- Blockwise far-field factorization criterion for membership in `P.OneLevelClass 𝕜`
(used in the multilevel competitor projection of Theorem 4.3). -/
theorem mem_oneLevelClass_of_far_block_factor {𝕜 : Type*} [RCLike 𝕜]
    {C_bar : Matrix P.TotalIdx P.TotalIdx 𝕜} (k' : B → ℕ) (hk' : ∀ τ ∈ P.proc, k' τ ≤ P.k τ)
    (L : ∀ τ : P.proc, Matrix (Dom τ.1) (Fin (k' τ.1)) 𝕜)
    (R : ∀ σ : P.proc, Matrix (Dom σ.1) (Fin (k' σ.1)) 𝕜)
    (hboth : ∀ (τ σ : B) (hτ : τ ∈ P.proc) (hσ : σ ∈ P.proc), σ ∉ P.near τ →
      ∃ M : Matrix (Fin (k' τ)) (Fin (k' σ)) 𝕜,
        P.boxBlock C_bar τ σ = L ⟨τ, hτ⟩ * M * (R ⟨σ, hσ⟩)ᴴ)
    (hleft : ∀ (τ σ : B) (hτ : τ ∈ P.proc), σ ∉ P.proc → σ ∉ P.near τ →
      ∃ M₁ : Matrix (Fin (k' τ)) (Dom σ) 𝕜, P.boxBlock C_bar τ σ = L ⟨τ, hτ⟩ * M₁)
    (hright : ∀ (τ σ : B), τ ∉ P.proc → ∀ (hσ : σ ∈ P.proc), σ ∉ P.near τ →
      ∃ M₂ : Matrix (Dom τ) (Fin (k' σ)) 𝕜, P.boxBlock C_bar τ σ = M₂ * (R ⟨σ, hσ⟩)ᴴ) :
    C_bar ∈ P.OneLevelClass 𝕜 := by
  refine P.mem_oneLevelClass_of_far_row_col_factor k' hk' L R
    (fun ⟨τ, hτ⟩ σ hfar ↦ ?_) (fun τ ⟨σ, hσ⟩ hfar ↦ ?_)
  · by_cases hσ : σ ∈ P.proc
    · obtain ⟨M, hM⟩ := hboth τ σ hτ hσ hfar; exact ⟨M * (R ⟨σ, hσ⟩)ᴴ, by rw [hM, Matrix.mul_assoc]⟩
    · exact hleft τ σ hτ hσ hfar
  · by_cases hτ : τ ∈ P.proc
    · obtain ⟨M, hM⟩ := hboth τ σ hτ hσ hfar; exact ⟨L ⟨τ, hτ⟩ * M, hM⟩
    · exact hright τ σ hτ hσ hfar

end ClassAndOpt

end BoxPartition

end Papers.arxiv_2610_04574
