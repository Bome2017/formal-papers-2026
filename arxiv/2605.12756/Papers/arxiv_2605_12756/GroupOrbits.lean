module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhehang Du, Hangfeng He, Weijie Su,
   "Uncovering Symmetry Transfer in Large Language Models via Layer-Peeled Optimization",
   arXiv:2605.12756 (v1), https://arxiv.org/abs/2605.12756. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Papers.arxiv_2605_12756.Defs

/-!
# Permutation Actions, Group Orbits, and Multi-Block Target Matrices

Group permutation actions on vocabulary probability vectors, single-block orbit matrices,
block slicing/concatenation, and multi-block group-orbit target distributions.

## Main declarations

- `permActionVec`, `permMatrix`, `permMatrix_mulVec`, `permMatrix_mul`, `permMatrix_one`,
  `permMatrix_transpose`, `permMatrix_inv`, `isMultiplyPretransitive_two_iff_permMatrix`,
  `orbitMatrix`, `blockSlice`, `concatBlocks`, `IsGroupOrbitBlock`, `multiBlockColEquiv`,
  `IsMultiBlockGroupOrbit`, `multiBlockOrbitMatrix`, `multiBlockOrbitMatrixFin`,
  `isMultiBlockGroupOrbit_animals_witness`.

## Source correspondence

From `main.tex`:
- `\label{def:multi_block_group_orbit_Y}`: `permActionVec`, `permMatrix`, `orbitMatrix`,
  `IsGroupOrbitBlock`, `IsMultiBlockGroupOrbit`, `multiBlockOrbitMatrix`,
  `multiBlockOrbitMatrixFin`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_12756

open scoped Matrix InnerProductSpace Fin.NatCast

/-! ### 5. Permutation matrices, group orbits, and multi-block target matrices -/

section GroupOrbits

section SingleGroup
variable {m : ℕ} {G : Type*} [Group G] [MulAction G (Fin m)]

/-- Permutation action of `G` on `Fin m → ℝ`: `(permActionVec g y) i = y (g⁻¹ • i)`. -/
def permActionVec (g : G) (y : Fin m → ℝ) : Fin m → ℝ := fun i ↦ y (g⁻¹ • i)
lemma permActionVec_def (g : G) (y : Fin m → ℝ) :
    permActionVec g y = fun i ↦ y (g⁻¹ • i) := rfl
@[simp, grind =] lemma permActionVec_apply (g : G) (y : Fin m → ℝ) (i : Fin m) :
    permActionVec g y i = y (g⁻¹ • i) := rfl
@[simp] theorem permActionVec_one (y : Fin m → ℝ) : permActionVec (1 : G) y = y := by ext i; simp

theorem permActionVec_mul (g h : G) (y : Fin m → ℝ) :
    permActionVec (g * h) y = permActionVec g (permActionVec h y) := by
  ext i; simp [mul_inv_rev, mul_smul]

theorem sum_permActionVec (g : G) (y : Fin m → ℝ) :
    ∑ i : Fin m, permActionVec g y i = ∑ i : Fin m, y i :=
  Fintype.sum_equiv (MulAction.toPerm g⁻¹) _ _ fun _ ↦ rfl

theorem isSimplexWeightOn_permActionVec (g : G) (y : Fin m → ℝ) :
    Finset.univ.IsSimplexWeightOn (permActionVec g y) ↔ Finset.univ.IsSimplexWeightOn y := by
  simp only [Finset.isSimplexWeightOn_iff, Finset.mem_univ, true_implies, permActionVec_apply]
  rw [show ∑ i : Fin m, y (g⁻¹ • i) = ∑ i : Fin m, y i from sum_permActionVec g y]
  exact and_congr ⟨fun h i ↦ by simpa using h (g • i), fun h i ↦ h (g⁻¹ • i)⟩ Iff.rfl

theorem softmax_permActionVec (g : G) (z : Fin m → ℝ) :
    Finset.univ.softmax (permActionVec g z) = permActionVec g (Finset.univ.softmax z) :=
  softmax_comp_equiv (MulAction.toPerm g⁻¹) z

theorem crossEntropyLoss_permActionVec (g : G) (q p : Fin m → ℝ) :
    crossEntropyLoss (permActionVec g q) (permActionVec g p) = crossEntropyLoss q p :=
  crossEntropyLoss_comp_equiv (MulAction.toPerm g⁻¹) q p

theorem dotProduct_permActionVec (g : G) (u v : Fin m → ℝ) :
    permActionVec g u ⬝ᵥ permActionVec g v = u ⬝ᵥ v :=
  Fintype.sum_equiv (MulAction.toPerm g⁻¹) _ _ fun _ ↦ rfl

/-- The `m × m` permutation matrix $\rho(g)$ associated with `g : G` acting on `Fin m`. -/
def permMatrix (g : G) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ if i = g • j then 1 else 0
lemma permMatrix_def (g : G) :
    permMatrix (m := m) g = Matrix.of fun i j ↦ if i = g • j then 1 else 0 := rfl
@[simp, grind =] lemma permMatrix_apply (g : G) (i j : Fin m) :
    permMatrix g i j = if i = g • j then 1 else 0 := rfl

@[simp] theorem permMatrix_mulVec (g : G) (y : Fin m → ℝ) :
    permMatrix g *ᵥ y = permActionVec g y := by
  ext i; simp only [Matrix.mulVec, dotProduct, permMatrix_apply, permActionVec_apply]
  rw [Finset.sum_eq_single (g⁻¹ • i) (fun j _ hj ↦ by
    have hne : i ≠ g • j := fun h ↦ hj (inv_smul_eq_iff.mpr h).symm
    simp [hne]) (by simp)]
  simp

theorem permMatrix_mul (g h : G) :
    permMatrix (m := m) (g * h) = permMatrix (m := m) g * permMatrix (m := m) h := by
  ext i j; simp only [Matrix.mul_apply, permMatrix_apply, mul_smul]
  rw [Finset.sum_eq_single (h • j) (fun k _ hk ↦ by simp [hk]) (by simp)]; simp

@[simp] theorem permMatrix_one : permMatrix (m := m) (1 : G) = 1 := by
  ext i j; simp [Matrix.one_apply]

theorem permMatrix_transpose (g : G) :
    (permMatrix (m := m) g)ᵀ = permMatrix (m := m) g⁻¹ := by
  ext i j; simp only [Matrix.transpose_apply, permMatrix_apply]
  by_cases h : j = g • i
  · rw [ite_eq_left_iff.mpr fun hc ↦ (hc h).elim,
      ite_eq_left_iff.mpr fun hc ↦ (hc (inv_smul_eq_iff.mpr h).symm).elim]
  · rw [ite_eq_right_iff.mpr fun hc ↦ (h hc).elim,
      ite_eq_right_iff.mpr fun hc ↦ (h (inv_smul_eq_iff.mp hc.symm)).elim]

theorem permMatrix_inv (g : G) : (permMatrix (m := m) g)⁻¹ = permMatrix (m := m) g⁻¹ :=
  Matrix.inv_eq_right_inv (by rw [← permMatrix_mul, mul_inv_cancel, permMatrix_one])

/-- Characterization of `MulAction.IsMultiplyPretransitive G (Fin m) 2` via `permMatrix`. -/
theorem isMultiplyPretransitive_two_iff_permMatrix :
    MulAction.IsMultiplyPretransitive G (Fin m) 2 ↔
      ∀ {i₁ i₂ j₁ j₂ : Fin m}, i₁ ≠ i₂ → j₁ ≠ j₂ → ∃ g : G,
        permMatrix g *ᵥ Pi.single i₁ (1 : ℝ) = Pi.single j₁ 1 ∧
        permMatrix g *ᵥ Pi.single i₂ (1 : ℝ) = Pi.single j₂ 1 := by
  rw [MulAction.is_two_pretransitive_iff]
  refine forall₄_congr fun i₁ i₂ j₁ j₂ ↦ forall₂_congr fun _ _ ↦ exists_congr fun g ↦ ?_
  have hsingle (a b : Fin m) :
      permMatrix g *ᵥ Pi.single a (1 : ℝ) = Pi.single b 1 ↔ g • a = b := by
    rw [permMatrix_mulVec]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hb := congrFun h b
      simp only [permActionVec_apply, Pi.single_apply, ↓reduceIte] at hb
      split_ifs at hb with hgb
      · exact (inv_smul_eq_iff.mp hgb).symm
      · exact absurd hb.symm one_ne_zero
    · ext k; simp only [permActionVec_apply, Pi.single_apply]
      by_cases hkb : k = b
      · subst hkb; simp [inv_smul_eq_iff.mpr h.symm]
      · have hne : g⁻¹ • k ≠ a := fun heq ↦ hkb (by rw [← h, ← heq, smul_inv_smul])
        simp [hkb, hne]
  rw [hsingle i₁ j₁, hsingle i₂ j₂]

/-- The group-orbit matrix `[g ∘ y | g ∈ G] : Matrix (Fin m) G ℝ`. -/
def orbitMatrix (y : Fin m → ℝ) : Matrix (Fin m) G ℝ :=
  Matrix.of fun i g ↦ permActionVec g y i
lemma orbitMatrix_def (y : Fin m → ℝ) :
    orbitMatrix (G := G) y = Matrix.of fun i g ↦ permActionVec g y i := rfl
@[simp, grind =] lemma orbitMatrix_apply (y : Fin m → ℝ) (i : Fin m) (g : G) :
    orbitMatrix (G := G) y i g = permActionVec g y i := rfl

theorem orbitMatrix_col_one (y : Fin m → ℝ) :
    (fun i ↦ orbitMatrix (G := G) y i 1) = y := by ext i; simp

/-- Left multiplication of `orbitMatrix y` by `permMatrix h` permutes columns by `h * ·`. -/
theorem permMatrix_mul_orbitMatrix (h : G) (y : Fin m → ℝ) :
    permMatrix h * orbitMatrix (G := G) y =
      (orbitMatrix (G := G) y).submatrix id (fun g ↦ h * g) := by
  ext i g
  have hc := congrFun (permMatrix_mulVec h (fun r ↦ orbitMatrix (G := G) y r g)) i
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, orbitMatrix_apply, permActionVec_apply,
    mul_inv_rev, mul_smul] using hc

end SingleGroup

section Blocks
variable {m nBlk : ℕ}

/-- The `b`-th block extracted from a concatenated matrix via `finSigmaFinEquiv`. -/
def blockSlice (blockSizes : Fin nBlk → ℕ)
    (Y : Matrix (Fin m) (Fin (∑ b : Fin nBlk, blockSizes b)) ℝ) (b : Fin nBlk) :
    Matrix (Fin m) (Fin (blockSizes b)) ℝ :=
  Matrix.of fun i j ↦ Y i (finSigmaFinEquiv ⟨b, j⟩)
lemma blockSlice_def (blockSizes : Fin nBlk → ℕ)
    (Y : Matrix (Fin m) (Fin (∑ b : Fin nBlk, blockSizes b)) ℝ) (b : Fin nBlk) :
    blockSlice blockSizes Y b = Matrix.of fun i j ↦ Y i (finSigmaFinEquiv ⟨b, j⟩) := rfl
@[simp, grind =] lemma blockSlice_apply (blockSizes : Fin nBlk → ℕ)
    (Y : Matrix (Fin m) (Fin (∑ b : Fin nBlk, blockSizes b)) ℝ)
    (b : Fin nBlk) (i : Fin m) (j : Fin (blockSizes b)) :
    blockSlice blockSizes Y b i j = Y i (finSigmaFinEquiv ⟨b, j⟩) := rfl

/-- Horizontal concatenation of block matrices via `finSigmaFinEquiv`. -/
def concatBlocks {blockSizes : Fin nBlk → ℕ}
    (B : ∀ b : Fin nBlk, Matrix (Fin m) (Fin (blockSizes b)) ℝ) :
    Matrix (Fin m) (Fin (∑ b : Fin nBlk, blockSizes b)) ℝ :=
  Matrix.of fun i k ↦ let p := finSigmaFinEquiv.symm k; B p.1 i p.2
lemma concatBlocks_def {blockSizes : Fin nBlk → ℕ}
    (B : ∀ b : Fin nBlk, Matrix (Fin m) (Fin (blockSizes b)) ℝ) :
    concatBlocks B = Matrix.of fun i k ↦ let p := finSigmaFinEquiv.symm k; B p.1 i p.2 := rfl
@[simp, grind =] lemma concatBlocks_apply_finSigmaFinEquiv {blockSizes : Fin nBlk → ℕ}
    (B : ∀ b : Fin nBlk, Matrix (Fin m) (Fin (blockSizes b)) ℝ)
    (i : Fin m) (b : Fin nBlk) (j : Fin (blockSizes b)) :
    concatBlocks B i (finSigmaFinEquiv ⟨b, j⟩) = B b i j := by
  have heq : finSigmaFinEquiv.symm (finSigmaFinEquiv (⟨b, j⟩ : Σ b', Fin (blockSizes b'))) =
      ⟨b, j⟩ := finSigmaFinEquiv.symm_apply_apply ⟨b, j⟩
  change (let p := finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨b, j⟩); B p.1 i p.2) = B b i j
  rw [heq]

@[simp] theorem blockSlice_concatBlocks {blockSizes : Fin nBlk → ℕ}
    (B : ∀ b : Fin nBlk, Matrix (Fin m) (Fin (blockSizes b)) ℝ) (b : Fin nBlk) :
    blockSlice blockSizes (concatBlocks B) b = B b := by ext i j; simp

/-- A matrix `B : Matrix (Fin m) ι ℝ` forms a closed, balanced `G`-orbit block generated by
probability vector `y : Fin m → ℝ`. -/
def IsGroupOrbitBlock (G : Type*) [Group G] [MulAction G (Fin m)]
    {ι : Type*} (y : Fin m → ℝ) (B : Matrix (Fin m) ι ℝ) : Prop :=
  Finset.univ.IsSimplexWeightOn y ∧ Nonempty ι ∧
    (∀ j : ι, ∃ g : G, (fun r ↦ B r j) = permActionVec g y) ∧
    (∀ (j : ι) (g : G), ∃ j' : ι, (fun r ↦ B r j') = permActionVec g (fun r ↦ B r j)) ∧
    ∀ j₁ j₂ : ι,
      Set.ncard {j : ι | (fun r ↦ B r j) = fun r ↦ B r j₁} =
        Set.ncard {j : ι | (fun r ↦ B r j) = fun r ↦ B r j₂}
lemma isGroupOrbitBlock_def (G : Type*) [Group G] [MulAction G (Fin m)]
    {ι : Type*} (y : Fin m → ℝ) (B : Matrix (Fin m) ι ℝ) :
    IsGroupOrbitBlock G y B =
      (Finset.univ.IsSimplexWeightOn y ∧ Nonempty ι ∧
        (∀ j : ι, ∃ g : G, (fun r ↦ B r j) = permActionVec g y) ∧
        (∀ (j : ι) (g : G), ∃ j' : ι, (fun r ↦ B r j') = permActionVec g (fun r ↦ B r j)) ∧
        ∀ j₁ j₂ : ι,
          Set.ncard {j : ι | (fun r ↦ B r j) = fun r ↦ B r j₁} =
            Set.ncard {j : ι | (fun r ↦ B r j) = fun r ↦ B r j₂}) := rfl
@[simp, grind =] lemma isGroupOrbitBlock_iff {G : Type*} [Group G] [MulAction G (Fin m)]
    {ι : Type*} {y : Fin m → ℝ} {B : Matrix (Fin m) ι ℝ} :
    IsGroupOrbitBlock G y B ↔
      Finset.univ.IsSimplexWeightOn y ∧ Nonempty ι ∧
        (∀ j : ι, ∃ g : G, (fun r ↦ B r j) = permActionVec g y) ∧
        (∀ (j : ι) (g : G), ∃ j' : ι, (fun r ↦ B r j') = permActionVec g (fun r ↦ B r j)) ∧
        ∀ j₁ j₂ : ι,
          Set.ncard {j : ι | (fun r ↦ B r j) = fun r ↦ B r j₁} =
            Set.ncard {j : ι | (fun r ↦ B r j) = fun r ↦ B r j₂} := Iff.rfl

theorem IsGroupOrbitBlock.col_isSimplexWeightOn {G : Type*} [Group G] [MulAction G (Fin m)]
    {ι : Type*} {y : Fin m → ℝ} {B : Matrix (Fin m) ι ℝ}
    (hB : IsGroupOrbitBlock G y B) (j : ι) : Finset.univ.IsSimplexWeightOn (fun r ↦ B r j) := by
  obtain ⟨g, hg⟩ := hB.2.2.1 j; rw [hg]; exact (isSimplexWeightOn_permActionVec g y).mpr hB.1

theorem isGroupOrbitBlock_orbitMatrix (G : Type*) [Group G] [MulAction G (Fin m)]
    {y : Fin m → ℝ} (hy : Finset.univ.IsSimplexWeightOn y) :
    IsGroupOrbitBlock G y (orbitMatrix (G := G) y) := by
  refine ⟨hy, ⟨1⟩, fun g ↦ ⟨g, rfl⟩, fun g g' ↦ ⟨g' * g, ?_⟩, fun g₁ g₂ ↦ ?_⟩
  · ext i; simp [permActionVec_apply, mul_inv_rev, mul_smul]
  · refine Set.ncard_congr (fun g _ ↦ g₂ * g₁⁻¹ * g) (fun g hg ↦ ?_) (fun _ _ _ _ ↦ mul_left_cancel)
      (fun g hg ↦ ⟨g₁ * g₂⁻¹ * g, ?_, by simp [← mul_assoc]⟩)
    · have hcol : permActionVec g y = permActionVec g₁ y := hg
      have hcol' : permActionVec (g₂ * g₁⁻¹ * g) y = permActionVec g₂ y := by
        rw [permActionVec_mul, hcol, ← permActionVec_mul, inv_mul_cancel_right]
      exact hcol'
    · have hcol : permActionVec g y = permActionVec g₂ y := hg
      have hcol' : permActionVec (g₁ * g₂⁻¹ * g) y = permActionVec g₁ y := by
        rw [permActionVec_mul, hcol, ← permActionVec_mul, inv_mul_cancel_right]
      exact hcol'

theorem isGroupOrbitBlock_submatrix_equiv {G : Type*} [Group G] [MulAction G (Fin m)]
    {ι ι' : Type*} (e : ι' ≃ ι) {y : Fin m → ℝ} {B : Matrix (Fin m) ι ℝ} :
    IsGroupOrbitBlock G y (B.submatrix id e) ↔ IsGroupOrbitBlock G y B := by
  simp only [isGroupOrbitBlock_iff, Matrix.submatrix_apply, id_eq]
  refine and_congr_right fun _ ↦ and_congr ⟨fun ⟨j'⟩ ↦ ⟨e j'⟩, fun ⟨j⟩ ↦ ⟨e.symm j⟩⟩ ?_
  refine and_congr (by rw [e.forall_congr_left]; simp) (and_congr ?_ ?_)
  · rw [e.forall_congr_left]; simp [e.exists_congr_left]
  · rw [e.forall_congr_left]; refine forall_congr' fun j₁ ↦ ?_
    rw [e.forall_congr_left]; refine forall_congr' fun j₂ ↦ ?_
    have hcard (j₀ : ι) : Set.ncard {j' : ι' | (fun r ↦ B r (e j')) = fun r ↦ B r j₀} =
        Set.ncard {j : ι | (fun r ↦ B r j) = fun r ↦ B r j₀} :=
      Set.ncard_congr (fun j' _ ↦ e j') (fun _ hj' ↦ hj') (fun _ _ _ _ h ↦ e.injective h)
        fun j hj ↦ ⟨e.symm j, by simpa using hj, by simp⟩
    simp only [Equiv.apply_symm_apply]; rw [hcard j₁, hcard j₂]

/-- Column equivalence `(Σ b : Fin nBlk, G b) ≃ Fin (∑ b, Fintype.card (G b))`. -/
def multiBlockColEquiv (G : Fin nBlk → Type*) [∀ b, Fintype (G b)]
    (enum : ∀ b : Fin nBlk, Fin (Fintype.card (G b)) ≃ G b) :
    (Σ b : Fin nBlk, G b) ≃ Fin (∑ b : Fin nBlk, Fintype.card (G b)) :=
  (Equiv.sigmaCongrRight fun b ↦ (enum b).symm).trans finSigmaFinEquiv
lemma multiBlockColEquiv_def (G : Fin nBlk → Type*) [∀ b, Fintype (G b)]
    (enum : ∀ b : Fin nBlk, Fin (Fintype.card (G b)) ≃ G b) :
    multiBlockColEquiv G enum =
      (Equiv.sigmaCongrRight fun b ↦ (enum b).symm).trans finSigmaFinEquiv := rfl

variable (G : Fin nBlk → Type*) [∀ b, Group (G b)] [∀ b, MulAction (G b) (Fin m)]

/-- Multi-block group-orbit target distribution matrix: each block `blockSlice blockSizes Y b` is
a closed, balanced `G b`-orbit block generated by `y b`. -/
def IsMultiBlockGroupOrbit (blockSizes : Fin nBlk → ℕ) (y : Fin nBlk → Fin m → ℝ)
    (Y : Matrix (Fin m) (Fin (∑ b : Fin nBlk, blockSizes b)) ℝ) : Prop :=
  ∀ b : Fin nBlk, IsGroupOrbitBlock (G b) (y b) (blockSlice blockSizes Y b)
lemma isMultiBlockGroupOrbit_def (blockSizes : Fin nBlk → ℕ) (y : Fin nBlk → Fin m → ℝ)
    (Y : Matrix (Fin m) (Fin (∑ b : Fin nBlk, blockSizes b)) ℝ) :
    IsMultiBlockGroupOrbit G blockSizes y Y =
      ∀ b : Fin nBlk, IsGroupOrbitBlock (G b) (y b) (blockSlice blockSizes Y b) := rfl
@[simp, grind =] lemma isMultiBlockGroupOrbit_iff {blockSizes : Fin nBlk → ℕ}
    {y : Fin nBlk → Fin m → ℝ} {Y : Matrix (Fin m) (Fin (∑ b : Fin nBlk, blockSizes b)) ℝ} :
    IsMultiBlockGroupOrbit G blockSizes y Y ↔
      ∀ b : Fin nBlk, IsGroupOrbitBlock (G b) (y b) (blockSlice blockSizes Y b) := Iff.rfl

theorem IsMultiBlockGroupOrbit.col_isSimplexWeightOn {blockSizes : Fin nBlk → ℕ}
    {y : Fin nBlk → Fin m → ℝ} {Y : Matrix (Fin m) (Fin (∑ b : Fin nBlk, blockSizes b)) ℝ}
    (hY : IsMultiBlockGroupOrbit G blockSizes y Y) (k : Fin (∑ b : Fin nBlk, blockSizes b)) :
    Finset.univ.IsSimplexWeightOn (fun i ↦ Y i k) := by
  let p := finSigmaFinEquiv.symm k
  have hcol : (fun i ↦ Y i k) = fun i ↦ blockSlice blockSizes Y p.1 i p.2 := by
    ext i; simp [p, blockSlice_apply]
  exact hcol ▸ (hY p.1).col_isSimplexWeightOn p.2

/-- Canonical multi-block group-orbit matrix indexed by `(b : Fin nBlk) × G b`. -/
def multiBlockOrbitMatrix (y : Fin nBlk → Fin m → ℝ) : Matrix (Fin m) (Σ b : Fin nBlk, G b) ℝ :=
  Matrix.of fun i p ↦ orbitMatrix (G := G p.1) (y p.1) i p.2
lemma multiBlockOrbitMatrix_def (y : Fin nBlk → Fin m → ℝ) :
    multiBlockOrbitMatrix G y = Matrix.of fun i p ↦ orbitMatrix (G := G p.1) (y p.1) i p.2 := rfl
@[simp, grind =] lemma multiBlockOrbitMatrix_apply (y : Fin nBlk → Fin m → ℝ) (i : Fin m)
    (b : Fin nBlk) (g : G b) : multiBlockOrbitMatrix G y i ⟨b, g⟩ = permActionVec g (y b) i := rfl

/-- `Fin`-indexed multi-block orbit matrix via `multiBlockColEquiv G enum`. -/
def multiBlockOrbitMatrixFin [∀ b, Fintype (G b)]
    (enum : ∀ b : Fin nBlk, Fin (Fintype.card (G b)) ≃ G b) (y : Fin nBlk → Fin m → ℝ) :
    Matrix (Fin m) (Fin (∑ b : Fin nBlk, Fintype.card (G b))) ℝ :=
  (multiBlockOrbitMatrix G y).submatrix id (multiBlockColEquiv G enum).symm
lemma multiBlockOrbitMatrixFin_def [∀ b, Fintype (G b)]
    (enum : ∀ b : Fin nBlk, Fin (Fintype.card (G b)) ≃ G b) (y : Fin nBlk → Fin m → ℝ) :
    multiBlockOrbitMatrixFin G enum y =
      (multiBlockOrbitMatrix G y).submatrix id (multiBlockColEquiv G enum).symm := rfl

@[simp, grind =] lemma multiBlockOrbitMatrixFin_apply [∀ b, Fintype (G b)]
    (enum : ∀ b : Fin nBlk, Fin (Fintype.card (G b)) ≃ G b)
    (y : Fin nBlk → Fin m → ℝ) (i : Fin m) (b : Fin nBlk) (j : Fin (Fintype.card (G b))) :
    multiBlockOrbitMatrixFin G enum y i (finSigmaFinEquiv ⟨b, j⟩) =
      permActionVec (enum b j) (y b) i := by
  have hinv : (multiBlockColEquiv G enum).symm (finSigmaFinEquiv ⟨b, j⟩) = ⟨b, enum b j⟩ := by
    rw [multiBlockColEquiv_def, Equiv.symm_trans_apply, Equiv.symm_apply_apply]
    exact Sigma.ext rfl (heq_of_eq ((enum b).symm_symm_apply j))
  simp [multiBlockOrbitMatrixFin_def, hinv]

theorem blockSlice_multiBlockOrbitMatrixFin [∀ b, Fintype (G b)]
    (enum : ∀ b : Fin nBlk, Fin (Fintype.card (G b)) ≃ G b)
    (y : Fin nBlk → Fin m → ℝ) (b : Fin nBlk) :
    blockSlice (fun b' ↦ Fintype.card (G b')) (multiBlockOrbitMatrixFin G enum y) b =
      (orbitMatrix (G := G b) (y b)).submatrix id (enum b) := by
  ext i j; simp [blockSlice_apply]

theorem isMultiBlockGroupOrbit_multiBlockOrbitMatrixFin [∀ b, Fintype (G b)]
    (enum : ∀ b : Fin nBlk, Fin (Fintype.card (G b)) ≃ G b)
    {y : Fin nBlk → Fin m → ℝ} (hy : ∀ b, Finset.univ.IsSimplexWeightOn (y b)) :
    IsMultiBlockGroupOrbit G (fun b ↦ Fintype.card (G b)) y
      (multiBlockOrbitMatrixFin G enum y) := by
  intro b; rw [blockSlice_multiBlockOrbitMatrixFin, isGroupOrbitBlock_submatrix_equiv]
  exact isGroupOrbitBlock_orbitMatrix (G b) (hy b)

end Blocks

end GroupOrbits

section Witnesses

/-- Non-vacuity witness for `IsMultiBlockGroupOrbit`: the `3 × 4` animal target matrix. -/
theorem isMultiBlockGroupOrbit_animals_witness :
    let G : Fin 2 → Type := fun _ ↦ Equiv.Perm (Fin 3)
    let blockSizes : Fin 2 → ℕ := ![3, 1]
    let y : Fin 2 → Fin 3 → ℝ := ![ ![1, 0, 0], ![(1 : ℝ) / 3, 1 / 3, 1 / 3] ]
    let B0 : Matrix (Fin 3) (Fin 3) ℝ := 1
    let B1 : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ) / 3
    let B : ∀ b : Fin 2, Matrix (Fin 3) (Fin (blockSizes b)) ℝ := fun b ↦
      match b with | 0 => B0 | 1 => B1
    IsMultiBlockGroupOrbit G blockSizes y (concatBlocks B) := by
  intro G blockSizes y B0 B1 B b; fin_cases b
  · change IsGroupOrbitBlock (Equiv.Perm (Fin 3)) (y 0) (blockSlice blockSizes (concatBlocks B) 0)
    rw [blockSlice_concatBlocks]; dsimp only [blockSizes, Matrix.cons_val_zero]
    refine ⟨⟨fun i _ ↦ by fin_cases i <;> norm_num [y], by simp [y, Fin.sum_univ_three]⟩,
      ⟨0⟩, fun j ↦ ⟨Equiv.swap 0 j, ?_⟩, fun j g ↦ ⟨g j, ?_⟩, fun j₁ j₂ ↦ ?_⟩
    · ext i; fin_cases i <;> fin_cases j <;>
        simp [B, B0, permActionVec_apply, Equiv.Perm.smul_def, Equiv.swap_apply_def, y]
    · ext i; simp only [B, B0, Matrix.one_apply, permActionVec_apply, Equiv.Perm.smul_def,
        Equiv.Perm.inv_def]
      by_cases hig : i = g j
      · subst hig; simp
      · have hne : g.symm i ≠ j := fun h ↦ hig (by rw [← h, g.apply_symm_apply])
        simp [hig, hne]
    · have hsing (j₀ : Fin 3) : {j : Fin 3 | (fun r ↦ B 0 r j) = fun r ↦ B 0 r j₀} = {j₀} := by
        ext j; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
        by_contra hne; have hj := congrFun h j; simp [B, B0, hne] at hj
      simp [hsing j₁, hsing j₂]
  · change IsGroupOrbitBlock (Equiv.Perm (Fin 3)) (y 1) (blockSlice blockSizes (concatBlocks B) 1)
    rw [blockSlice_concatBlocks]
    dsimp only [blockSizes, Matrix.cons_val_one, Matrix.cons_val_zero]
    have hconst : ∀ i : Fin 3, y 1 i = (1 : ℝ) / 3 := fun i ↦ by fin_cases i <;> norm_num [y]
    refine ⟨⟨fun i _ ↦ by fin_cases i <;> norm_num [y], by simp [y, Fin.sum_univ_three]; norm_num⟩,
      ⟨0⟩, fun _ ↦ ⟨1, by ext i; simp [B, B1, hconst]⟩,
      fun _ _ ↦ ⟨0, by ext i; simp [B, B1]⟩, fun j₁ j₂ ↦ by rw [Fin.eq_zero j₁, Fin.eq_zero j₂]⟩


end Witnesses

end Papers.arxiv_2605_12756
