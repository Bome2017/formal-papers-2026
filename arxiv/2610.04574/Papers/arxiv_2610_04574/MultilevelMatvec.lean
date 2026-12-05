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
public import Papers.arxiv_2610_04574.MultilevelEquiv

/-!
# Boxwise Matrix-Vector Multiplication with Nested Bases

Recursive three-pass matrix-vector multiplication (`adaptiveTreeMatvec`) for the stored
multilevel $\mathcal{H}^2$ representation in Lean with standard axioms (`propext`,
`Classical.choice`, `Quot.sound`):
1. Upward pass (`upwardInVec`, `upwardSurvVec`, `upwardResVec`) gathering surviving child
   coordinates bottom-up without forming global basis matrices, proved equal to application of
   `(calV τ)ᴴ`, `(calVS τ)ᴴ`, and `(calVR τ)ᴴ`.
2. Interaction pass (`interactionSurvVec`, `interactionResVec`, `interactionFineLeafVec`)
   evaluating colleague (`SR`, `RS`, `RR`), coarse-pair, fine-pair, and coarsest-level (`C_term`)
   blocks.
3. Top-down downward pass (`downwardPassVec`, `adaptiveTreeMatvec`) propagating parent surviving
   vectors to children and proving exact equality `adaptiveTreeMatvec_eq_assembledH2_mulVec` with
   `(B.assembledH2 N C).mulVec q` whenever `ℬ_{ℓ₀} = 𝒯_{ℓ₀}`.

## Main declarations

* `Papers.arxiv_2610_04574.NestedBases.upwardInVec`,
  `Papers.arxiv_2610_04574.NestedBases.upwardSurvVec`,
  `Papers.arxiv_2610_04574.NestedBases.upwardResVec`:
  recursive upward pass and exactness (`upwardInVec_eq_calV_mulVec`).
* `Papers.arxiv_2610_04574.NestedBases.interactionSurvVec`,
  `Papers.arxiv_2610_04574.NestedBases.interactionResVec`,
  `Papers.arxiv_2610_04574.NestedBases.interactionFineLeafVec`:
  interaction-pass accumulators across colleague, coarse, fine, and terminal pairs.
* `Papers.arxiv_2610_04574.NestedBases.downwardPassVec`,
  `Papers.arxiv_2610_04574.NestedBases.adaptiveTreeMatvec`,
  `Papers.arxiv_2610_04574.NestedBases.adaptiveTreeMatvec_eq_assembledH2_mulVec`:
  top-down downward pass, full three-pass tree matrix-vector product, and exactness theorem.

## Source correspondence

Corresponds to `main_flat.tex`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2610_04574

section AdaptiveTreeMatvec

variable {Box : Type*} [Fintype Box] [DecidableEq Box]

namespace NestedBases

variable {T : AdaptiveTree Box} {PhysIdx : T.Leaf → Type*}
  [∀ lf, Fintype (PhysIdx lf)] [∀ lf, DecidableEq (PhysIdx lf)]
  {k : Box → ℕ} {ResIdx : Box → Type*}
  [∀ τ, Fintype (ResIdx τ)] [∀ τ, DecidableEq (ResIdx τ)]
  {𝕜 : Type*} [RCLike 𝕜]
  (B : NestedBases T PhysIdx k ResIdx 𝕜)

/-! ### 1. Upward Pass -/

/-- Fuel-indexed bottom-up evaluation of the incoming vector `q̂_τ` on `InIdx`. -/
def upwardInVecAux (B : NestedBases T PhysIdx k ResIdx 𝕜)
    (q : T.TotalPhysIdx PhysIdx → 𝕜) : ℕ → ∀ τ : Box, InIdx T PhysIdx k τ → 𝕜
  | 0, _ => 0
  | n + 1, τ =>
    if h : T.IsLeaf τ then
      fun idx ↦ q ⟨⟨τ, h⟩, inIdxLeafEquiv T PhysIdx k h idx⟩
    else
      fun idx ↦
        let x := inIdxNonleafEquiv T PhysIdx k h idx
        ((B.V_S x.1.1)ᴴ).mulVec (upwardInVecAux B q n x.1.1) x.2

/-- Upward-pass incoming coordinate vector `q̂_τ` for box `τ`, computed recursively from leaf
blocks and child surviving vectors without forming `calV`. -/
def upwardInVec (q : T.TotalPhysIdx PhysIdx → 𝕜) (τ : Box) : InIdx T PhysIdx k τ → 𝕜 :=
  upwardInVecAux B q (T.L + 1 - T.lev τ) τ

/-- Upward-pass surviving vector `q̂_{S_τ} = V_{S_τ}^* q̂_τ`. -/
def upwardSurvVec (q : T.TotalPhysIdx PhysIdx → 𝕜) (τ : Box) : Fin (k τ) → 𝕜 :=
  ((B.V_S τ)ᴴ).mulVec (B.upwardInVec q τ)

/-- Upward-pass residual vector `q̂_{R_τ} = V_{R_τ}^* q̂_τ`. -/
def upwardResVec (q : T.TotalPhysIdx PhysIdx → 𝕜) (τ : Box) : ResIdx τ → 𝕜 :=
  ((B.V_R τ)ᴴ).mulVec (B.upwardInVec q τ)

theorem upwardInVec_of_isLeaf {τ : Box} (h : T.IsLeaf τ) (q : T.TotalPhysIdx PhysIdx → 𝕜) :
    B.upwardInVec q τ = fun idx ↦ q ⟨⟨τ, h⟩, inIdxLeafEquiv T PhysIdx k h idx⟩ := by
  have hfuel : T.L + 1 - T.lev τ = (T.L - T.lev τ) + 1 := by have := T.lev_le τ; omega
  rw [upwardInVec, hfuel, upwardInVecAux]; simp only [h, ↓reduceDIte]

theorem upwardInVec_of_not_isLeaf {τ : Box} (h : ¬ T.IsLeaf τ)
    (q : T.TotalPhysIdx PhysIdx → 𝕜) :
    B.upwardInVec q τ = fun idx ↦
      let x := inIdxNonleafEquiv T PhysIdx k h idx
      B.upwardSurvVec q x.1.1 x.2 := by
  have hfuel : T.L + 1 - T.lev τ = (T.L - T.lev τ) + 1 := by have := T.lev_le τ; omega
  ext idx; rw [upwardInVec, hfuel, upwardInVecAux]; simp only [h, ↓reduceDIte]
  have hch : T.L - T.lev τ =
      T.L + 1 - T.lev (inIdxNonleafEquiv T PhysIdx k h idx).1.1 := by
    have := T.children_lev (inIdxNonleafEquiv T PhysIdx k h idx).1.2; omega
  rw [hch]; rfl

/-- Exactness of the upward pass: `upwardInVec q τ` equals `(calV τ)ᴴ *ᵥ (q ∘ boxPhysIncl τ)`. -/
theorem upwardInVec_eq_calV_mulVec (q : T.TotalPhysIdx PhysIdx → 𝕜) (τ : Box) :
    B.upwardInVec q τ = ((B.calV τ)ᴴ).mulVec (q ∘ T.boxPhysIncl τ) := by
  induction hd : T.L - T.lev τ using Nat.strong_induction_on generalizing τ with
  | _ d ih =>
    by_cases hLeaf : T.IsLeaf τ
    · ext idx
      rw [B.upwardInVec_of_isLeaf hLeaf, B.calV_of_isLeaf hLeaf]
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
        Function.comp_apply]
      symm
      rw [Finset.sum_eq_single ((T.leafBoxPhysEquiv PhysIdx ⟨τ, hLeaf⟩).symm
          (inIdxLeafEquiv T PhysIdx k hLeaf idx))]
      · have hincl := T.boxPhysIncl_leafBoxPhysEquiv_symm PhysIdx ⟨τ, hLeaf⟩
          (inIdxLeafEquiv T PhysIdx k hLeaf idx)
        dsimp only at hincl
        simp [Matrix.one_apply, hincl]
      · intro p _ hp
        have hne : T.leafBoxPhysEquiv PhysIdx ⟨τ, hLeaf⟩ p ≠
            inIdxLeafEquiv T PhysIdx k hLeaf idx :=
          fun heq ↦ hp ((Equiv.eq_symm_apply _).mpr heq)
        simp [hne]
      · intro habs; exact (habs (Finset.mem_univ _)).elim
    · ext idx
      rcases (inIdxNonleafEquiv T PhysIdx k hLeaf).symm.surjective idx with ⟨⟨ν, i⟩, rfl⟩
      rw [B.upwardInVec_of_not_isLeaf hLeaf]
      dsimp only
      rw [Equiv.apply_symm_apply]
      have hch := T.children_lev ν.2; have hle := T.lev_le ν.1
      have hih := ih (T.L - T.lev ν.1) (by omega) (τ := ν.1) rfl
      have hL : B.upwardSurvVec q ν.1 i =
          (((B.calVS ν.1)ᴴ).mulVec (q ∘ T.boxPhysIncl ν.1)) i := by
        simp only [upwardSurvVec, hih, Matrix.mulVec_mulVec, ← Matrix.conjTranspose_mul,
          ← B.calVS_def]
      rw [hL, B.calV_of_not_isLeaf hLeaf]
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
        Equiv.apply_symm_apply, Function.comp_apply]
      symm
      rw [← (T.nonleafBoxPhysEquiv PhysIdx hLeaf).sum_comp, ← Finset.univ_sigma_univ,
        Finset.sum_sigma, Finset.sum_eq_single ν]
      · simp only [Equiv.symm_apply_apply, Matrix.blockDiagonal'_apply_eq]; rfl
      · intro c _ hc; refine Finset.sum_eq_zero fun p' _ ↦ ?_
        rw [Equiv.symm_apply_apply,
          Matrix.blockDiagonal'_apply_ne (M := fun x : T.children τ ↦ B.calVS x.1) _ _ hc,
          star_zero, zero_mul]
      · intro habs; exact (habs (Finset.mem_univ _)).elim

theorem upwardSurvVec_eq_calVS_mulVec (q : T.TotalPhysIdx PhysIdx → 𝕜) (τ : Box) :
    B.upwardSurvVec q τ = ((B.calVS τ)ᴴ).mulVec (q ∘ T.boxPhysIncl τ) := by
  rw [upwardSurvVec, B.upwardInVec_eq_calV_mulVec, Matrix.mulVec_mulVec,
    ← Matrix.conjTranspose_mul, ← B.calVS_def]

theorem upwardResVec_eq_calVR_mulVec (q : T.TotalPhysIdx PhysIdx → 𝕜) (τ : Box) :
    B.upwardResVec q τ = ((B.calVR τ)ᴴ).mulVec (q ∘ T.boxPhysIncl τ) := by
  rw [upwardResVec, B.upwardInVec_eq_calV_mulVec, Matrix.mulVec_mulVec,
    ← Matrix.conjTranspose_mul, ← B.calVR_def]

/-! ### 2. Interaction Pass and Downward Pass -/

/-- Coarsest-level surviving interaction contribution
`∑_{σ ∈ 𝒯_{ℓ₀}} C_{S_ρ, S_σ} q̂_{S_σ}`. -/
def interactionTermSurvVec (N : LevelNear T) (C : StoredH2Coeffs T N PhysIdx k ResIdx 𝕜)
    (q : T.TotalPhysIdx PhysIdx → 𝕜) (ρ : Box) : Fin (k ρ) → 𝕜 :=
  if hρ : ρ ∈ T.levelBoxes N.ℓ₀ then
    ∑ σ : T.levelBoxes N.ℓ₀,
      (C.C_term.submatrix
        (fun i ↦ ⟨⟨ρ, T.levelBoxes_subset_partitionBoxes N.ℓ₀ hρ⟩, .compressed hρ i⟩)
        (fun j ↦ ⟨⟨σ.1, T.levelBoxes_subset_partitionBoxes N.ℓ₀ σ.2⟩,
          .compressed σ.2 j⟩)).mulVec (B.upwardSurvVec q σ.1)
  else 0

/-- Same-level surviving interaction contribution
`∑_{σ ∈ near(ρ) ∩ 𝒯_{lev(ρ)}} C_{S_ρ, R_σ} q̂_{R_σ}`. -/
def interactionColleagueSurvVec (N : LevelNear T) (C : StoredH2Coeffs T N PhysIdx k ResIdx 𝕜)
    (q : T.TotalPhysIdx PhysIdx → 𝕜) (ρ : Box) : Fin (k ρ) → 𝕜 :=
  ∑ σ ∈ N.near (T.lev ρ) ρ ∩ T.levelBoxes (T.lev ρ),
    (C.C_SR ρ σ).mulVec (B.upwardResVec q σ)

/-- Total surviving interaction vector `û_{S_ρ}` accumulated in the interaction pass. -/
def interactionSurvVec (N : LevelNear T) (C : StoredH2Coeffs T N PhysIdx k ResIdx 𝕜)
    (q : T.TotalPhysIdx PhysIdx → 𝕜) (ρ : Box) : Fin (k ρ) → 𝕜 :=
  B.interactionColleagueSurvVec N C q ρ + B.interactionTermSurvVec N C q ρ

/-- Total residual interaction vector `û_{R_ρ}` from colleague (`RS`, `RR`) and coarse-pair
blocks in the interaction pass. -/
def interactionResVec (N : LevelNear T) (C : StoredH2Coeffs T N PhysIdx k ResIdx 𝕜)
    (q : T.TotalPhysIdx PhysIdx → 𝕜) (ρ : Box) : ResIdx ρ → 𝕜 :=
  (∑ σ ∈ N.near (T.lev ρ) ρ ∩ T.levelBoxes (T.lev ρ),
      ((C.C_RS ρ σ).mulVec (B.upwardSurvVec q σ) +
        (C.C_RR ρ σ).mulVec (B.upwardResVec q σ))) +
    ∑ lfb ∈ (N.near (T.lev ρ) ρ ∩
        (T.partitionBoxes (T.lev ρ) \ T.levelBoxes (T.lev ρ))).attach,
      let hLeaf := (T.mem_sdiff_levelBoxes_iff.mp (Finset.mem_inter.mp lfb.2).2).1
      (C.C_coarse ρ ⟨lfb.1, hLeaf⟩).mulVec (fun j ↦ q ⟨⟨lfb.1, hLeaf⟩, j⟩)

/-- Fine-pair leaf vector `u_λ` accumulated directly on coarser leaves `λ` across finer levels. -/
def interactionFineLeafVec (N : LevelNear T) (C : StoredH2Coeffs T N PhysIdx k ResIdx 𝕜)
    (q : T.TotalPhysIdx PhysIdx → 𝕜) (lf : T.Leaf) : PhysIdx lf → 𝕜 :=
  ∑ ℓ ∈ Finset.Ico N.ℓ₀ (T.L + 1),
    if lf.1 ∈ T.partitionBoxes ℓ \ T.levelBoxes ℓ then
      ∑ σ ∈ N.near ℓ lf.1 ∩ T.levelBoxes ℓ,
        (C.C_fine lf σ).mulVec (B.upwardResVec q σ)
    else 0

theorem interactionTermSurvVec_def (N : LevelNear T) (C : StoredH2Coeffs T N PhysIdx k ResIdx 𝕜)
    (q : T.TotalPhysIdx PhysIdx → 𝕜) (ρ : Box) :
    B.interactionTermSurvVec N C q ρ =
      if hρ : ρ ∈ T.levelBoxes N.ℓ₀ then
        ∑ σ : T.levelBoxes N.ℓ₀,
          (C.C_term.submatrix
            (fun i ↦ ⟨⟨ρ, T.levelBoxes_subset_partitionBoxes N.ℓ₀ hρ⟩, .compressed hρ i⟩)
            (fun j ↦ ⟨⟨σ.1, T.levelBoxes_subset_partitionBoxes N.ℓ₀ σ.2⟩,
              .compressed σ.2 j⟩)).mulVec (B.upwardSurvVec q σ.1)
      else 0 := rfl

theorem interactionColleagueSurvVec_def (N : LevelNear T)
    (C : StoredH2Coeffs T N PhysIdx k ResIdx 𝕜) (q : T.TotalPhysIdx PhysIdx → 𝕜) (ρ : Box) :
    B.interactionColleagueSurvVec N C q ρ =
      ∑ σ ∈ N.near (T.lev ρ) ρ ∩ T.levelBoxes (T.lev ρ),
        (C.C_SR ρ σ).mulVec (B.upwardResVec q σ) := rfl

theorem interactionSurvVec_def (N : LevelNear T) (C : StoredH2Coeffs T N PhysIdx k ResIdx 𝕜)
    (q : T.TotalPhysIdx PhysIdx → 𝕜) (ρ : Box) :
    B.interactionSurvVec N C q ρ =
      B.interactionColleagueSurvVec N C q ρ + B.interactionTermSurvVec N C q ρ := rfl

theorem interactionResVec_def (N : LevelNear T) (C : StoredH2Coeffs T N PhysIdx k ResIdx 𝕜)
    (q : T.TotalPhysIdx PhysIdx → 𝕜) (ρ : Box) :
    B.interactionResVec N C q ρ =
      (∑ σ ∈ N.near (T.lev ρ) ρ ∩ T.levelBoxes (T.lev ρ),
          ((C.C_RS ρ σ).mulVec (B.upwardSurvVec q σ) +
            (C.C_RR ρ σ).mulVec (B.upwardResVec q σ))) +
        ∑ lfb ∈ (N.near (T.lev ρ) ρ ∩
            (T.partitionBoxes (T.lev ρ) \ T.levelBoxes (T.lev ρ))).attach,
          let hLeaf := (T.mem_sdiff_levelBoxes_iff.mp (Finset.mem_inter.mp lfb.2).2).1
          (C.C_coarse ρ ⟨lfb.1, hLeaf⟩).mulVec (fun j ↦ q ⟨⟨lfb.1, hLeaf⟩, j⟩) := rfl

theorem interactionFineLeafVec_def (N : LevelNear T) (C : StoredH2Coeffs T N PhysIdx k ResIdx 𝕜)
    (q : T.TotalPhysIdx PhysIdx → 𝕜) (lf : T.Leaf) :
    B.interactionFineLeafVec N C q lf =
      ∑ ℓ ∈ Finset.Ico N.ℓ₀ (T.L + 1),
        if lf.1 ∈ T.partitionBoxes ℓ \ T.levelBoxes ℓ then
          ∑ σ ∈ N.near ℓ lf.1 ∩ T.levelBoxes ℓ,
            (C.C_fine lf σ).mulVec (B.upwardResVec q σ)
        else 0 := rfl

/-- Top-down downward pass propagating parent surviving components and applying `U_τ` locally. -/
def downwardPassVec (B : NestedBases T PhysIdx k ResIdx 𝕜)
    (uS : ∀ ρ, Fin (k ρ) → 𝕜) (uR : ∀ ρ, ResIdx ρ → 𝕜)
    (ℓ₀ : ℕ) (τ : Box) : InIdx T PhysIdx k τ → 𝕜 :=
  if T.lev τ < ℓ₀ then 0
  else
    let parentSurv : Fin (k τ) → 𝕜 :=
      if T.lev τ = ℓ₀ then 0
      else match hp : T.parent τ with
        | none => 0
        | some ρ =>
          have hmem : τ ∈ T.children ρ := (T.mem_children_iff_parent ρ τ).mpr hp
          have hnl : ¬ T.IsLeaf ρ :=
            T.isLeaf_iff.not.mpr (Finset.nonempty_iff_ne_empty.mp ⟨τ, hmem⟩)
          have : T.lev ρ < T.lev τ := by have := T.children_lev hmem; omega
          fun i ↦ downwardPassVec B uS uR ℓ₀ ρ (.child hnl ⟨τ, hmem⟩ i)
    (B.U_S τ).mulVec (uS τ + parentSurv) + (B.U_R τ).mulVec (uR τ)
termination_by T.lev τ

/-- Three-pass boxwise matrix-vector product `u = Ã q` using only local basis factors and
stored coefficient blocks. -/
def adaptiveTreeMatvec (N : LevelNear T) (C : StoredH2Coeffs T N PhysIdx k ResIdx 𝕜)
    (q : T.TotalPhysIdx PhysIdx → 𝕜) : T.TotalPhysIdx PhysIdx → 𝕜 :=
  fun ⟨lf, ip⟩ ↦
    B.downwardPassVec (B.interactionSurvVec N C q) (B.interactionResVec N C q)
      N.ℓ₀ lf.1 (.leaf lf.2 ip) +
      B.interactionFineLeafVec N C q lf ip

theorem adaptiveTreeMatvec_def (N : LevelNear T) (C : StoredH2Coeffs T N PhysIdx k ResIdx 𝕜)
    (q : T.TotalPhysIdx PhysIdx → 𝕜) :
    B.adaptiveTreeMatvec N C q = fun ⟨lf, ip⟩ ↦
      B.downwardPassVec (B.interactionSurvVec N C q) (B.interactionResVec N C q)
        N.ℓ₀ lf.1 (.leaf lf.2 ip) +
        B.interactionFineLeafVec N C q lf ip := rfl

@[simp, grind =] theorem adaptiveTreeMatvec_apply (N : LevelNear T)
    (C : StoredH2Coeffs T N PhysIdx k ResIdx 𝕜) (q : T.TotalPhysIdx PhysIdx → 𝕜)
    (lf : T.Leaf) (ip : PhysIdx lf) :
    B.adaptiveTreeMatvec N C q ⟨lf, ip⟩ =
      B.downwardPassVec (B.interactionSurvVec N C q) (B.interactionResVec N C q)
        N.ℓ₀ lf.1 (.leaf lf.2 ip) +
        B.interactionFineLeafVec N C q lf ip := rfl

/-! ### 3. Downward-Pass Accumulation and Exactness Proof -/

private def boxPhysEval (lf : T.Leaf) (ip : PhysIdx lf) (b : Box)
    (v : T.BoxPhysIdx PhysIdx b → 𝕜) : 𝕜 :=
  if h : lf ∈ T.descLeaves b then v ⟨⟨lf, h⟩, ip⟩ else 0

omit [∀ lf, Fintype (PhysIdx lf)] [∀ lf, DecidableEq (PhysIdx lf)] in
private lemma boxPhysEval_of_mem {lf : T.Leaf} {ip : PhysIdx lf} {b : Box}
    (h : lf ∈ T.descLeaves b) (v : T.BoxPhysIdx PhysIdx b → 𝕜) :
    boxPhysEval (T := T) lf ip b v = v ⟨⟨lf, h⟩, ip⟩ := by
  simp only [boxPhysEval, h, ↓reduceDIte]

private lemma downwardPassVec_ancestorAt_eq_sum (uS : ∀ ρ, Fin (k ρ) → 𝕜)
    (uR : ∀ ρ, ResIdx ρ → 𝕜) {ℓ₀ : ℕ} (lf : T.Leaf) (ip : PhysIdx lf)
    {m : ℕ} (hm₀ : ℓ₀ ≤ m) (hm : m ≤ T.lev lf.1) :
    boxPhysEval (T := T) lf ip (T.ancestorAt m lf.1)
        ((B.calU (T.ancestorAt m lf.1)).mulVec
          (B.downwardPassVec uS uR ℓ₀ (T.ancestorAt m lf.1))) =
      ∑ ℓ ∈ Finset.Ico ℓ₀ (m + 1),
        boxPhysEval (T := T) lf ip (T.ancestorAt ℓ lf.1)
          ((B.calUS (T.ancestorAt ℓ lf.1)).mulVec (uS (T.ancestorAt ℓ lf.1)) +
            (B.calUR (T.ancestorAt ℓ lf.1)).mulVec (uR (T.ancestorAt ℓ lf.1))) := by
  induction hm₀ with
  | refl =>
    have hlev : T.lev (T.ancestorAt ℓ₀ lf.1) = ℓ₀ := by
      rw [T.lev_ancestorAt_eq_min]; omega
    simp only [Nat.Ico_succ_singleton, Finset.sum_singleton]
    congr 1
    rw [downwardPassVec]
    simp only [hlev, lt_irrefl, ↓reduceIte, add_zero,
      Matrix.mulVec_add, Matrix.mulVec_mulVec, ← B.calUS_def, ← B.calUR_def]
  | @step n hn ih =>
    have hhn : ℓ₀ ≤ n := hn
    set ν := T.ancestorAt (n + 1) lf.1 with hν_def
    have hlevν : T.lev ν = n + 1 := by rw [hν_def, T.lev_ancestorAt_eq_min]; omega
    obtain ⟨ρ, hp, hmem, hlevρ⟩ := T.exists_parent_of_pos (by omega : 0 < T.lev ν)
    have hnl : ¬ T.IsLeaf ρ :=
      T.isLeaf_iff.not.mpr (Finset.nonempty_iff_ne_empty.mp ⟨ν, hmem⟩)
    have hρ_anc : T.ancestorAt n lf.1 = ρ := by
      have h1 := T.ancestorAt_trans (by omega : n ≤ n + 1) lf.1
      rw [← hν_def, T.ancestorAt_of_lt_lev (by omega : n < T.lev ν) hp,
        T.ancestorAt_of_lev_le (by omega : T.lev ρ ≤ n)] at h1
      exact h1.symm
    have hstep_vec : (B.calU ν).mulVec (B.downwardPassVec uS uR ℓ₀ ν) =
        ((B.calUS ν).mulVec (uS ν) + (B.calUR ν).mulVec (uR ν)) +
          (B.calUS ν).mulVec
            (fun i ↦ B.downwardPassVec uS uR ℓ₀ ρ (.child hnl ⟨ν, hmem⟩ i)) := by
      conv_lhs => rw [downwardPassVec]
      have hnotlt : ¬ T.lev ν < ℓ₀ := by omega
      have hne : T.lev ν ≠ ℓ₀ := by omega
      simp only [hnotlt, hne, ↓reduceIte]
      have hp_eq : (match hp' : T.parent ν with
          | none => (0 : Fin (k ν) → 𝕜)
          | some ρ' =>
            have hmem' := (T.mem_children_iff_parent ρ' ν).mpr hp'
            have hnl' : ¬ T.IsLeaf ρ' :=
              T.isLeaf_iff.not.mpr (Finset.nonempty_iff_ne_empty.mp ⟨ν, hmem'⟩)
            fun i ↦ B.downwardPassVec uS uR ℓ₀ ρ' (.child hnl' ⟨ν, hmem'⟩ i)) =
          fun i ↦ B.downwardPassVec uS uR ℓ₀ ρ (.child hnl ⟨ν, hmem⟩ i) := by
        split
        · rename_i hp'; cases hp.symm.trans hp'
        · rename_i ρ' hp'; cases Option.some.inj (hp.symm.trans hp'); rfl
      rw [hp_eq]
      simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, ← B.calUS_def, ← B.calUR_def]
      abel
    have hlfν : lf ∈ T.descLeaves ν := hν_def ▸ T.mem_descLeaves_ancestorAt_leaf (n + 1) lf
    have hlfρ : lf ∈ T.descLeaves ρ := hρ_anc ▸ T.mem_descLeaves_ancestorAt_leaf n lf
    have hsymm : (T.nonleafBoxPhysEquiv PhysIdx hnl).symm ⟨⟨lf, hlfρ⟩, ip⟩ =
        ⟨⟨ν, hmem⟩, ⟨⟨lf, hlfν⟩, ip⟩⟩ :=
      (T.nonleafBoxPhysEquiv PhysIdx hnl).symm_apply_eq.mpr rfl
    have hparent_eval :
        ((B.calUS ν).mulVec
          (fun i ↦ B.downwardPassVec uS uR ℓ₀ ρ (.child hnl ⟨ν, hmem⟩ i))) ⟨⟨lf, hlfν⟩, ip⟩ =
        ((B.calU ρ).mulVec (B.downwardPassVec uS uR ℓ₀ ρ)) ⟨⟨lf, hlfρ⟩, ip⟩ := by
      rw [B.calU_of_not_isLeaf hnl]
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
      symm
      rw [← (inIdxNonleafEquiv T PhysIdx k hnl).symm.sum_comp,
        ← Finset.univ_sigma_univ, Finset.sum_sigma, Finset.sum_eq_single ⟨ν, hmem⟩]
      · simp only [hsymm, Equiv.apply_symm_apply, Matrix.blockDiagonal'_apply_eq]
        rfl
      · intro c _ hc; refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [hsymm, Equiv.apply_symm_apply,
          Matrix.blockDiagonal'_apply_ne (M := fun x : T.children ρ ↦ B.calUS x.1) _ _ hc.symm,
          zero_mul]
      · intro habs; exact (habs (Finset.mem_univ _)).elim
    rw [Finset.sum_Ico_succ_top (by omega : ℓ₀ ≤ n + 1), ← ih (by omega),
      ← hν_def, hρ_anc,
      boxPhysEval_of_mem hlfν, boxPhysEval_of_mem hlfρ, boxPhysEval_of_mem hlfν,
      hstep_vec, Pi.add_apply, hparent_eval, add_comm]

private lemma downwardPassVec_leaf_eq_sum (uS : ∀ ρ, Fin (k ρ) → 𝕜)
    (uR : ∀ ρ, ResIdx ρ → 𝕜) {ℓ₀ : ℕ} (lf : T.Leaf) (ip : PhysIdx lf)
    (hℓ₀ : ℓ₀ ≤ T.lev lf.1) :
    B.downwardPassVec uS uR ℓ₀ lf.1 (.leaf lf.2 ip) =
      ∑ ℓ ∈ Finset.Ico ℓ₀ (T.lev lf.1 + 1),
        boxPhysEval (T := T) lf ip (T.ancestorAt ℓ lf.1)
          ((B.calUS (T.ancestorAt ℓ lf.1)).mulVec (uS (T.ancestorAt ℓ lf.1)) +
            (B.calUR (T.ancestorAt ℓ lf.1)).mulVec (uR (T.ancestorAt ℓ lf.1))) := by
  rw [← B.downwardPassVec_ancestorAt_eq_sum uS uR lf ip hℓ₀ le_rfl]
  have hanc : T.ancestorAt (T.lev lf.1) lf.1 = lf.1 := T.ancestorAt_of_lev_le le_rfl
  rw [hanc]
  have hlf : lf ∈ T.descLeaves lf.1 := by
    rw [T.descLeaves_of_isLeaf lf.2]; exact Finset.mem_singleton_self lf
  have heq : T.leafBoxPhysEquiv PhysIdx lf ⟨⟨lf, hlf⟩, ip⟩ = ip := rfl
  rw [boxPhysEval_of_mem hlf, B.calU_of_isLeaf lf.2]
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
  symm
  rw [Finset.sum_eq_single (.leaf lf.2 ip)]
  · change (1 : Matrix (PhysIdx lf) (PhysIdx lf) 𝕜)
        (T.leafBoxPhysEquiv PhysIdx lf ⟨⟨lf, hlf⟩, ip⟩)
        (inIdxLeafEquiv T PhysIdx k lf.2 (.leaf lf.2 ip)) *
        B.downwardPassVec uS uR ℓ₀ lf.1 (.leaf lf.2 ip) = _
    rw [heq, inIdxLeafEquiv_apply, Matrix.one_apply_eq, one_mul]
  · intro idx _ hne
    cases idx with
    | leaf hL j =>
      have hj : ip ≠ j := fun h ↦ by subst h; exact hne rfl
      change (1 : Matrix (PhysIdx lf) (PhysIdx lf) 𝕜)
          (T.leafBoxPhysEquiv PhysIdx lf ⟨⟨lf, hlf⟩, ip⟩)
          (inIdxLeafEquiv T PhysIdx k lf.2 (.leaf hL j)) * _ = 0
      rw [heq, inIdxLeafEquiv_apply, Matrix.one_apply_ne hj, zero_mul]
    | child hnot _ _ => exact (hnot lf.2).elim
  · intro habs; exact (habs (Finset.mem_univ _)).elim

omit [∀ lf, DecidableEq (PhysIdx lf)] in
private lemma mulVec_apply_boxPhysIncl_eq_sum_partitionBoxes (ℓ : ℕ)
    (M : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜)
    (q : T.TotalPhysIdx PhysIdx → 𝕜) {τ : Box} (p : T.BoxPhysIdx PhysIdx τ) :
    M.mulVec q (T.boxPhysIncl τ p) =
      ∑ σ : T.partitionBoxes ℓ,
        (boxSubblock M τ σ.1).mulVec (q ∘ T.boxPhysIncl σ.1) p := by
  simp only [Matrix.mulVec, dotProduct, boxSubblock_apply, Function.comp_apply]
  rw [← (T.levelPhysEquiv PhysIdx ℓ).sum_comp, ← Finset.univ_sigma_univ, Finset.sum_sigma]
  rfl

private lemma assembledH2_term_mulVec_apply (N : LevelNear T)
    (hCoarsest : T.partitionBoxes N.ℓ₀ = T.levelBoxes N.ℓ₀)
    (C : StoredH2Coeffs T N PhysIdx k ResIdx 𝕜) (q : T.TotalPhysIdx PhysIdx → 𝕜)
    (lf : T.Leaf) (ip : PhysIdx lf) (hℓ₀_lf : N.ℓ₀ ≤ T.lev lf.1) :
    ((B.calUS_level N.ℓ₀ * C.C_term * (B.calVS_level N.ℓ₀)ᴴ).mulVec q) ⟨lf, ip⟩ =
      ∑ ℓ ∈ Finset.Ico N.ℓ₀ (T.lev lf.1 + 1),
        boxPhysEval (T := T) lf ip (T.ancestorAt ℓ lf.1)
          ((B.calUS (T.ancestorAt ℓ lf.1)).mulVec
            (B.interactionTermSurvVec N C q (T.ancestorAt ℓ lf.1))) := by
  have hsum_single : ∑ ℓ ∈ Finset.Ico N.ℓ₀ (T.lev lf.1 + 1),
      boxPhysEval (T := T) lf ip (T.ancestorAt ℓ lf.1)
        ((B.calUS (T.ancestorAt ℓ lf.1)).mulVec
          (B.interactionTermSurvVec N C q (T.ancestorAt ℓ lf.1))) =
      boxPhysEval (T := T) lf ip (T.ancestorAt N.ℓ₀ lf.1)
        ((B.calUS (T.ancestorAt N.ℓ₀ lf.1)).mulVec
          (B.interactionTermSurvVec N C q (T.ancestorAt N.ℓ₀ lf.1))) := by
    refine Finset.sum_eq_single N.ℓ₀ (fun ℓ hℓ hne ↦ ?_)
      (fun habs ↦ (habs (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)).elim)
    rw [Finset.mem_Ico] at hℓ
    have hnm : T.ancestorAt ℓ lf.1 ∉ T.levelBoxes N.ℓ₀ := by
      rw [T.mem_levelBoxes_iff, T.lev_ancestorAt_eq_min]; omega
    simp [interactionTermSurvVec, hnm, boxPhysEval]
  rw [hsum_single]
  set τ₀ := T.ancestorAt N.ℓ₀ lf.1
  have hτ₀p : τ₀ ∈ T.partitionBoxes N.ℓ₀ := T.ancestorAt_leaf_mem_partitionBoxes N.ℓ₀ lf
  have hτ₀m : τ₀ ∈ T.levelBoxes N.ℓ₀ := hCoarsest ▸ hτ₀p
  have hlf₀ : lf ∈ T.descLeaves τ₀ := T.mem_descLeaves_ancestorAt_leaf N.ℓ₀ lf
  have hincl₀ : (⟨lf, ip⟩ : T.TotalPhysIdx PhysIdx) = T.boxPhysIncl τ₀ ⟨⟨lf, hlf₀⟩, ip⟩ := rfl
  rw [hincl₀, mulVec_apply_boxPhysIncl_eq_sum_partitionBoxes N.ℓ₀, boxPhysEval_of_mem hlf₀]
  simp only [interactionTermSurvVec, hτ₀m, ↓reduceDIte, Matrix.mulVec_sum, Finset.sum_apply]
  let e : T.partitionBoxes N.ℓ₀ ≃ T.levelBoxes N.ℓ₀ :=
    Equiv.subtypeEquivRight fun b ↦ by rw [hCoarsest]
  rw [← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun ⟨σ, hσm⟩ _ ↦ ?_
  have hσp : σ ∈ T.partitionBoxes N.ℓ₀ := T.levelBoxes_subset_partitionBoxes N.ℓ₀ hσm
  have he_eq : e.symm ⟨σ, hσm⟩ = ⟨σ, hσp⟩ := Subtype.ext rfl
  rw [he_eq]
  have hc_sub : C.C_term.submatrix (fun s ↦ ⟨⟨τ₀, hτ₀p⟩, s⟩) (fun s' ↦ ⟨⟨σ, hσp⟩, s'⟩) =
      (C.C_term.submatrix
        (fun i ↦ ⟨⟨τ₀, T.levelBoxes_subset_partitionBoxes N.ℓ₀ hτ₀m⟩, .compressed hτ₀m i⟩)
        (fun j ↦ ⟨⟨σ, hσp⟩, .compressed hσm j⟩)).submatrix
        (BoxSurvIdx.compressedEquiv hτ₀m) (BoxSurvIdx.compressedEquiv hσm) := by
    ext (⟨_, i⟩ | ⟨hn, _⟩) (⟨_, j⟩ | ⟨hn', _⟩)
    · rfl
    · exact (hn' hσm).elim
    · exact (hn hτ₀m).elim
    · exact (hn hτ₀m).elim
  have hblock : boxSubblock (B.calUS_level N.ℓ₀ * C.C_term * (B.calVS_level N.ℓ₀)ᴴ) τ₀ σ =
      B.calUS τ₀ * C.C_term.submatrix
        (fun i ↦ ⟨⟨τ₀, T.levelBoxes_subset_partitionBoxes N.ℓ₀ hτ₀m⟩, .compressed hτ₀m i⟩)
        (fun j ↦ ⟨⟨σ, hσp⟩, .compressed hσm j⟩) *
        (B.calVS σ)ᴴ := by
    rw [B.calUS_level_eq_blockDiagonal', B.calVS_level_def,
      B.swap.calUS_level_eq_blockDiagonal',
      boxSubblock_level_blockDiagonal' _ _ C.C_term hτ₀p hσp,
      hc_sub, B.calUS_submatrix_compressed hτ₀m, B.swap.calUS_submatrix_compressed hσm,
      swap_calUS, Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
    ext; rfl
  dsimp only
  rw [hblock, B.upwardSurvVec_eq_calVS_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

private lemma levelZeroSSMatrix_mulVec_of_le (N : LevelNear T)
    (C : StoredH2Coeffs T N PhysIdx k ResIdx 𝕜) (q : T.TotalPhysIdx PhysIdx → 𝕜)
    (lf : T.Leaf) (ip : PhysIdx lf) {ℓ : ℕ} (hℓ_lf : ℓ ≤ T.lev lf.1) :
    ((B.levelZeroSSMatrix ℓ (C.levelSR ℓ) (C.levelRS ℓ) (C.levelRR ℓ)).mulVec q) ⟨lf, ip⟩ =
      boxPhysEval (T := T) lf ip (T.ancestorAt ℓ lf.1)
        ((B.calUS (T.ancestorAt ℓ lf.1)).mulVec
            (B.interactionColleagueSurvVec N C q (T.ancestorAt ℓ lf.1)) +
          (B.calUR (T.ancestorAt ℓ lf.1)).mulVec
            (B.interactionResVec N C q (T.ancestorAt ℓ lf.1))) := by
  have hlfτ' : lf ∈ T.descLeaves (T.ancestorAt ℓ lf.1) := T.mem_descLeaves_ancestorAt_leaf ℓ lf
  obtain ⟨τ, hτ_def, rfl⟩ : ∃ τ, T.ancestorAt ℓ lf.1 = τ ∧ T.lev τ = ℓ :=
    ⟨T.ancestorAt ℓ lf.1, rfl, by rw [T.lev_ancestorAt_eq_min]; omega⟩
  rw [hτ_def] at hlfτ' ⊢
  set ℓ := T.lev τ
  have hτm : τ ∈ T.levelBoxes ℓ := T.mem_levelBoxes_iff.mpr rfl
  have hτp : τ ∈ T.partitionBoxes ℓ := T.levelBoxes_subset_partitionBoxes ℓ hτm
  have hlfτ : lf ∈ T.descLeaves τ := hlfτ'
  have hincl : (⟨lf, ip⟩ : T.TotalPhysIdx PhysIdx) = T.boxPhysIncl τ ⟨⟨lf, hlfτ⟩, ip⟩ := rfl
  rw [hincl, mulVec_apply_boxPhysIncl_eq_sum_partitionBoxes ℓ, boxPhysEval_of_mem hlfτ]
  have hterm_σ : ∀ σ : T.partitionBoxes ℓ,
      (boxSubblock (B.levelZeroSSMatrix ℓ (C.levelSR ℓ) (C.levelRS ℓ) (C.levelRR ℓ)) τ σ.1).mulVec
          (q ∘ T.boxPhysIncl σ.1) ⟨⟨lf, hlfτ⟩, ip⟩ =
        if hσm : σ.1 ∈ T.levelBoxes ℓ then
          if σ.1 ∈ N.near ℓ τ then
            (((B.calUS τ).mulVec ((C.C_SR τ σ.1).mulVec (B.upwardResVec q σ.1)))
                ⟨⟨lf, hlfτ⟩, ip⟩ +
              (((B.calUR τ).mulVec ((C.C_RS τ σ.1).mulVec (B.upwardSurvVec q σ.1)))
                  ⟨⟨lf, hlfτ⟩, ip⟩ +
                ((B.calUR τ).mulVec ((C.C_RR τ σ.1).mulVec (B.upwardResVec q σ.1)))
                  ⟨⟨lf, hlfτ⟩, ip⟩))
          else 0
        else
          if σ.1 ∈ N.near ℓ τ then
            let hLeaf := (T.mem_sdiff_levelBoxes_iff.mp (Finset.mem_sdiff.mpr ⟨σ.2, hσm⟩)).1
            ((B.calUR τ).mulVec
              ((C.C_coarse τ ⟨σ.1, hLeaf⟩).mulVec (fun j ↦ q ⟨⟨σ.1, hLeaf⟩, j⟩)))
              ⟨⟨lf, hlfτ⟩, ip⟩
          else 0 := by
    rintro ⟨σ, hσp⟩
    dsimp only
    rw [B.boxSubblock_levelZeroSSMatrix hτp hσp]
    by_cases hσm : σ ∈ T.levelBoxes ℓ
    · simp only [hσm, ↓reduceDIte]
      by_cases hnear : σ ∈ N.near ℓ τ
      · simp only [hnear, ↓reduceIte]
        have hV_R : B.calV σ * B.boxResFactorV ℓ σ =
            (B.calVR σ).submatrix (Equiv.refl _) (BoxResIdx.compressedEquiv hσm) :=
          B.swap.calUR_submatrix_compressed hσm
        have hV_S : B.calV σ * B.boxSurvFactorV ℓ σ =
            (B.calVS σ).submatrix (Equiv.refl _) (BoxSurvIdx.compressedEquiv hσm) :=
          B.swap.calUS_submatrix_compressed hσm
        have hs1 : (C.levelSR ℓ).submatrix (fun s ↦ ⟨⟨τ, hτp⟩, s⟩) (fun r ↦ ⟨⟨σ, hσp⟩, r⟩) =
            (C.C_SR τ σ).submatrix
              (BoxSurvIdx.compressedEquiv hτm) (BoxResIdx.compressedEquiv hσm) := by
          ext (⟨_, i⟩ | ⟨hn, _⟩) ⟨_, r⟩
          · simp [hnear]
          · exact (hn hτm).elim
        have hs2 : (C.levelRS ℓ).submatrix (fun r ↦ ⟨⟨τ, hτp⟩, r⟩) (fun s ↦ ⟨⟨σ, hσp⟩, s⟩) =
            (C.C_RS τ σ).submatrix
              (BoxResIdx.compressedEquiv hτm) (BoxSurvIdx.compressedEquiv hσm) := by
          ext ⟨_, r⟩ (⟨_, j⟩ | ⟨hn, _⟩)
          · simp [hnear]
          · exact (hn hσm).elim
        have hs3 : (C.levelRR ℓ).submatrix (fun r₁ ↦ ⟨⟨τ, hτp⟩, r₁⟩) (fun r₂ ↦ ⟨⟨σ, hσp⟩, r₂⟩) =
            (C.C_RR τ σ).submatrix
              (BoxResIdx.compressedEquiv hτm) (BoxResIdx.compressedEquiv hσm) := by
          ext ⟨_, r₁⟩ ⟨_, r₂⟩; simp [hnear]
        have hb1 : B.calU τ * B.boxSurvFactorU ℓ τ *
            (C.levelSR ℓ).submatrix (fun s ↦ ⟨⟨τ, hτp⟩, s⟩) (fun r ↦ ⟨⟨σ, hσp⟩, r⟩) *
            (B.calV σ * B.boxResFactorV ℓ σ)ᴴ =
            B.calUS τ * C.C_SR τ σ * (B.calVR σ)ᴴ := by
          rw [B.calUS_submatrix_compressed hτm, hs1, hV_R, Matrix.conjTranspose_submatrix,
            Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]; ext; rfl
        have hb2 : B.calU τ * B.boxResFactorU ℓ τ *
            (C.levelRS ℓ).submatrix (fun r ↦ ⟨⟨τ, hτp⟩, r⟩) (fun s ↦ ⟨⟨σ, hσp⟩, s⟩) *
            (B.calV σ * B.boxSurvFactorV ℓ σ)ᴴ =
            B.calUR τ * C.C_RS τ σ * (B.calVS σ)ᴴ := by
          rw [B.calUR_submatrix_compressed hτm, hs2, hV_S, Matrix.conjTranspose_submatrix,
            Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]; ext; rfl
        have hb3 : B.calU τ * B.boxResFactorU ℓ τ *
            (C.levelRR ℓ).submatrix (fun r₁ ↦ ⟨⟨τ, hτp⟩, r₁⟩) (fun r₂ ↦ ⟨⟨σ, hσp⟩, r₂⟩) *
            (B.calV σ * B.boxResFactorV ℓ σ)ᴴ =
            B.calUR τ * C.C_RR τ σ * (B.calVR σ)ᴴ := by
          rw [B.calUR_submatrix_compressed hτm, hs3, hV_R, Matrix.conjTranspose_submatrix,
            Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]; ext; rfl
        rw [hb1, hb2, hb3, B.upwardSurvVec_eq_calVS_mulVec, B.upwardResVec_eq_calVR_mulVec]
        simp only [Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, Pi.add_apply]
        abel
      · simp only [hnear, ↓reduceIte]
        have hz1 : (C.levelSR ℓ).submatrix (fun s ↦ ⟨⟨τ, hτp⟩, s⟩) (fun r ↦ ⟨⟨σ, hσp⟩, r⟩) = 0 := by
          ext (⟨_, _⟩ | ⟨_, _⟩) ⟨_, _⟩ <;> simp [hnear]
        have hz2 : (C.levelRS ℓ).submatrix (fun r ↦ ⟨⟨τ, hτp⟩, r⟩) (fun s ↦ ⟨⟨σ, hσp⟩, s⟩) = 0 := by
          ext ⟨_, _⟩ (⟨_, _⟩ | ⟨_, _⟩) <;> simp [hnear]
        have hz3 : (C.levelRR ℓ).submatrix
            (fun r₁ ↦ ⟨⟨τ, hτp⟩, r₁⟩) (fun r₂ ↦ ⟨⟨σ, hσp⟩, r₂⟩) = 0 := by
          ext ⟨_, _⟩ ⟨_, _⟩; simp [hnear]
        rw [hz1, hz2, hz3]; simp
    · simp only [hσm, ↓reduceDIte]
      have hR0 : ∀ {m : Type _} (M : Matrix m (BoxResIdx (T.levelBoxes ℓ) ResIdx σ) 𝕜),
          M * (B.calV σ * B.boxResFactorV ℓ σ)ᴴ = 0 := fun M ↦ by
        ext i j; simp only [Matrix.mul_apply, Matrix.zero_apply]
        exact Finset.sum_eq_zero fun r _ ↦ (BoxResIdx.isEmpty_of_not_mem hσm).elim r
      rw [hR0 _, hR0 _, zero_add, add_zero]
      by_cases hnear : σ ∈ N.near ℓ τ
      · simp only [hnear, ↓reduceIte]
        have hLeaf := (T.mem_sdiff_levelBoxes_iff.mp (Finset.mem_sdiff.mpr ⟨hσp, hσm⟩)).1
        let eLeaf : BoxSurvIdx (T.levelBoxes ℓ) (InIdx T PhysIdx k) k σ ≃ PhysIdx ⟨σ, hLeaf⟩ :=
          (BoxSurvIdx.uncompressedEquiv hσm).trans (inIdxLeafEquiv T PhysIdx k hLeaf)
        have hV1 : B.calV σ * B.boxSurvFactorV ℓ σ =
            (1 : Matrix (PhysIdx ⟨σ, hLeaf⟩) (PhysIdx ⟨σ, hLeaf⟩) 𝕜).submatrix
              (T.leafBoxPhysEquiv PhysIdx ⟨σ, hLeaf⟩) eLeaf := by
          rw [B.boxSurvFactorV_of_not_mem hσm, B.calV_of_isLeaf hLeaf]
          ext p s
          simp only [Matrix.mul_apply, Matrix.submatrix_apply]
          rw [Finset.sum_eq_single (BoxSurvIdx.uncompressedEquiv hσm s)]
          · change (1 : Matrix (PhysIdx ⟨σ, hLeaf⟩) (PhysIdx ⟨σ, hLeaf⟩) 𝕜) _ _ *
                (1 : Matrix (InIdx T PhysIdx k σ) (InIdx T PhysIdx k σ) 𝕜)
                  (BoxSurvIdx.uncompressedEquiv hσm s)
                  (BoxSurvIdx.uncompressedEquiv hσm s) = _
            rw [Matrix.one_apply_eq, mul_one]; rfl
          · intro x _ hx
            change (1 : Matrix (PhysIdx ⟨σ, hLeaf⟩) (PhysIdx ⟨σ, hLeaf⟩) 𝕜) _ _ *
                (1 : Matrix (InIdx T PhysIdx k σ) (InIdx T PhysIdx k σ) 𝕜) x
                  (BoxSurvIdx.uncompressedEquiv hσm s) = 0
            rw [Matrix.one_apply_ne hx, mul_zero]
          · intro habs; exact (habs (Finset.mem_univ _)).elim
        have hs : (C.levelRS ℓ).submatrix (fun r ↦ ⟨⟨τ, hτp⟩, r⟩) (fun s ↦ ⟨⟨σ, hσp⟩, s⟩) =
            (C.C_coarse τ ⟨σ, hLeaf⟩).submatrix (BoxResIdx.compressedEquiv hτm) eLeaf := by
          ext ⟨_, r⟩ (⟨hm, _⟩ | ⟨_, idx⟩)
          · exact (hσm hm).elim
          · simp [eLeaf, hnear]
        rw [B.calUR_submatrix_compressed hτm, hs, hV1, Matrix.conjTranspose_submatrix,
          Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.conjTranspose_one,
          Matrix.mul_one]
        have hv : ((B.calUR τ * C.C_coarse τ ⟨σ, hLeaf⟩).submatrix (Equiv.refl _)
            (T.leafBoxPhysEquiv PhysIdx ⟨σ, hLeaf⟩)).mulVec (q ∘ T.boxPhysIncl σ) =
            (B.calUR τ).mulVec ((C.C_coarse τ ⟨σ, hLeaf⟩).mulVec
              (fun j ↦ q ⟨⟨σ, hLeaf⟩, j⟩)) := by
          rw [Matrix.mulVec_mulVec]
          ext p; simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
            Equiv.refl_apply, Function.comp_apply]
          rw [← (T.leafBoxPhysEquiv PhysIdx ⟨σ, hLeaf⟩).symm.sum_comp]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hincl_σ := T.boxPhysIncl_leafBoxPhysEquiv_symm PhysIdx ⟨σ, hLeaf⟩ j
          dsimp only at hincl_σ
          simp [hincl_σ]
        rw [hv]
      · simp only [hnear, ↓reduceIte]
        have hz : (C.levelRS ℓ).submatrix (fun r ↦ ⟨⟨τ, hτp⟩, r⟩) (fun s ↦ ⟨⟨σ, hσp⟩, s⟩) = 0 := by
          ext ⟨_, _⟩ (⟨_, _⟩ | ⟨_, _⟩) <;> simp [hnear]
        rw [hz]; simp
  simp_rw [hterm_σ]
  rw [interactionColleagueSurvVec, interactionResVec]
  simp only [Matrix.mulVec_add, Matrix.mulVec_sum, Pi.add_apply, Finset.sum_apply]
  rw [Finset.sum_dite,
    Finset.univ_eq_attach
      (s := Finset.univ.filter fun σ : T.partitionBoxes ℓ ↦ σ.1 ∈ T.levelBoxes ℓ),
    Finset.univ_eq_attach
      (s := Finset.univ.filter fun σ : T.partitionBoxes ℓ ↦ σ.1 ∉ T.levelBoxes ℓ)]
  have h1 : (∑ x ∈ (Finset.univ.filter fun σ : T.partitionBoxes ℓ ↦ σ.1 ∈ T.levelBoxes ℓ).attach,
      if x.1.1 ∈ N.near ℓ τ then
        ((B.calUS τ).mulVec ((C.C_SR τ x.1.1).mulVec (B.upwardResVec q x.1.1))) ⟨⟨lf, hlfτ⟩, ip⟩ +
          (((B.calUR τ).mulVec ((C.C_RS τ x.1.1).mulVec (B.upwardSurvVec q x.1.1)))
              ⟨⟨lf, hlfτ⟩, ip⟩ +
            ((B.calUR τ).mulVec ((C.C_RR τ x.1.1).mulVec (B.upwardResVec q x.1.1)))
              ⟨⟨lf, hlfτ⟩, ip⟩)
      else 0) =
      ∑ b ∈ N.near ℓ τ ∩ T.levelBoxes ℓ,
        (((B.calUS τ).mulVec ((C.C_SR τ b).mulVec (B.upwardResVec q b))) ⟨⟨lf, hlfτ⟩, ip⟩ +
          (((B.calUR τ).mulVec ((C.C_RS τ b).mulVec (B.upwardSurvVec q b))) ⟨⟨lf, hlfτ⟩, ip⟩ +
            ((B.calUR τ).mulVec ((C.C_RR τ b).mulVec (B.upwardResVec q b)))
              ⟨⟨lf, hlfτ⟩, ip⟩)) := by
    rw [Finset.sum_attach (Finset.univ.filter fun σ : T.partitionBoxes ℓ ↦ σ.1 ∈ T.levelBoxes ℓ)
      (fun y ↦ if y.1 ∈ N.near ℓ τ then
        ((B.calUS τ).mulVec ((C.C_SR τ y.1).mulVec (B.upwardResVec q y.1))) ⟨⟨lf, hlfτ⟩, ip⟩ +
          (((B.calUR τ).mulVec ((C.C_RS τ y.1).mulVec (B.upwardSurvVec q y.1))) ⟨⟨lf, hlfτ⟩, ip⟩ +
            ((B.calUR τ).mulVec ((C.C_RR τ y.1).mulVec (B.upwardResVec q y.1))) ⟨⟨lf, hlfτ⟩, ip⟩)
      else 0), ← Finset.sum_filter]
    refine Finset.sum_bij (fun x _ ↦ x.1)
      (fun x hx ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact Finset.mem_inter.mpr ⟨hx.2, hx.1⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun b hb ↦ ⟨⟨b, T.levelBoxes_subset_partitionBoxes ℓ (Finset.mem_inter.mp hb).2⟩, by
        simp [(Finset.mem_inter.mp hb).1, T.mem_levelBoxes_iff.mp (Finset.mem_inter.mp hb).2]⟩)
      (fun _ _ ↦ rfl)
  have h2 : (∑ x ∈ (Finset.univ.filter fun σ : T.partitionBoxes ℓ ↦ σ.1 ∉ T.levelBoxes ℓ).attach,
      if x.1.1 ∈ N.near ℓ τ then
        let hLeaf := (T.mem_sdiff_levelBoxes_iff.mp
          (Finset.mem_sdiff.mpr ⟨x.1.2, (Finset.mem_filter.mp x.2).2⟩)).1
        ((B.calUR τ).mulVec
          ((C.C_coarse τ ⟨x.1.1, hLeaf⟩).mulVec (fun j ↦ q ⟨⟨x.1.1, hLeaf⟩, j⟩)))
          ⟨⟨lf, hlfτ⟩, ip⟩
      else 0) =
      ∑ lfb ∈ (N.near ℓ τ ∩ (T.partitionBoxes ℓ \ T.levelBoxes ℓ)).attach,
        let hLeaf := (T.mem_sdiff_levelBoxes_iff.mp (Finset.mem_inter.mp lfb.2).2).1
        ((B.calUR τ).mulVec
          ((C.C_coarse τ ⟨lfb.1, hLeaf⟩).mulVec (fun j ↦ q ⟨⟨lfb.1, hLeaf⟩, j⟩)))
          ⟨⟨lf, hlfτ⟩, ip⟩ := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij
      (fun x hx ↦ ⟨x.1.1, Finset.mem_inter.mpr
        ⟨(Finset.mem_filter.mp hx).2,
          Finset.mem_sdiff.mpr ⟨x.1.2, (Finset.mem_filter.mp x.2).2⟩⟩⟩)
      (fun _ _ ↦ Finset.mem_attach _ _)
      (fun _ _ _ _ h ↦ by
        have h' : _ = _ := congrArg Subtype.val h
        exact Subtype.ext (Subtype.ext h'))
      (fun b _ ↦
        have hb := Finset.mem_inter.mp b.2
        have hbs := Finset.mem_sdiff.mp hb.2
        ⟨⟨⟨b.1, hbs.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbs.2⟩⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hb.1⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [h1, h2, Finset.sum_add_distrib, Finset.sum_add_distrib]
  abel

private lemma levelZeroSSMatrix_mulVec_of_gt (N : LevelNear T)
    (C : StoredH2Coeffs T N PhysIdx k ResIdx 𝕜) (q : T.TotalPhysIdx PhysIdx → 𝕜)
    (lf : T.Leaf) (ip : PhysIdx lf) {ℓ : ℕ} (hlt : T.lev lf.1 < ℓ) :
    ((B.levelZeroSSMatrix ℓ (C.levelSR ℓ) (C.levelRS ℓ) (C.levelRR ℓ)).mulVec q) ⟨lf, ip⟩ =
      (∑ σ ∈ N.near ℓ lf.1 ∩ T.levelBoxes ℓ,
        (C.C_fine lf σ).mulVec (B.upwardResVec q σ)) ip := by
  have hτp : lf.1 ∈ T.partitionBoxes ℓ := T.mem_partitionBoxes_iff.mpr (Or.inr ⟨lf.2, hlt⟩)
  have hτnm : lf.1 ∉ T.levelBoxes ℓ := by rw [T.mem_levelBoxes_iff]; omega
  have hlfm : lf ∈ T.descLeaves lf.1 := by
    rw [T.descLeaves_of_isLeaf lf.2]; exact Finset.mem_singleton_self lf
  have hincl : (⟨lf, ip⟩ : T.TotalPhysIdx PhysIdx) = T.boxPhysIncl lf.1 ⟨⟨lf, hlfm⟩, ip⟩ := rfl
  rw [hincl, mulVec_apply_boxPhysIncl_eq_sum_partitionBoxes ℓ]
  have hterm_σ : ∀ σ : T.partitionBoxes ℓ,
      (boxSubblock (B.levelZeroSSMatrix ℓ (C.levelSR ℓ) (C.levelRS ℓ) (C.levelRR ℓ))
          lf.1 σ.1).mulVec (q ∘ T.boxPhysIncl σ.1) ⟨⟨lf, hlfm⟩, ip⟩ =
        if σ.1 ∈ N.near ℓ lf.1 ∧ σ.1 ∈ T.levelBoxes ℓ then
          ((C.C_fine lf σ.1).mulVec (B.upwardResVec q σ.1)) ip
        else 0 := by
    rintro ⟨σ, hσp⟩
    dsimp only
    rw [B.boxSubblock_levelZeroSSMatrix hτp hσp]
    have hL0S : (B.calU lf.1 * B.boxResFactorU ℓ lf.1) *
        (C.levelRS ℓ).submatrix (fun r ↦ ⟨⟨lf.1, hτp⟩, r⟩) (fun s ↦ ⟨⟨σ, hσp⟩, s⟩) = 0 := by
      ext i j; simp only [Matrix.mul_apply, Matrix.zero_apply]
      exact Finset.sum_eq_zero fun r _ ↦ (BoxResIdx.isEmpty_of_not_mem hτnm).elim r
    have hL0R : (B.calU lf.1 * B.boxResFactorU ℓ lf.1) *
        (C.levelRR ℓ).submatrix (fun r₁ ↦ ⟨⟨lf.1, hτp⟩, r₁⟩) (fun r₂ ↦ ⟨⟨σ, hσp⟩, r₂⟩) = 0 := by
      ext i j; simp only [Matrix.mul_apply, Matrix.zero_apply]
      exact Finset.sum_eq_zero fun r _ ↦ (BoxResIdx.isEmpty_of_not_mem hτnm).elim r
    rw [hL0S, hL0R, Matrix.zero_mul, Matrix.zero_mul, add_zero, add_zero]
    by_cases hσm : σ ∈ T.levelBoxes ℓ
    · by_cases hnear : σ ∈ N.near ℓ lf.1
      · rw [ite_eq_left_iff.mpr fun hn ↦ (hn ⟨hnear, hσm⟩).elim]
        let eLeaf : BoxSurvIdx (T.levelBoxes ℓ) (InIdx T PhysIdx k) k lf.1 ≃ PhysIdx lf :=
          (BoxSurvIdx.uncompressedEquiv hτnm).trans (inIdxLeafEquiv T PhysIdx k lf.2)
        have hU1 : B.calU lf.1 * B.boxSurvFactorU ℓ lf.1 =
            (1 : Matrix (PhysIdx lf) (PhysIdx lf) 𝕜).submatrix
              (T.leafBoxPhysEquiv PhysIdx lf) eLeaf := by
          rw [B.boxSurvFactorU_of_not_mem hτnm, B.calU_of_isLeaf lf.2]
          ext p s
          simp only [Matrix.mul_apply, Matrix.submatrix_apply]
          rw [Finset.sum_eq_single (BoxSurvIdx.uncompressedEquiv hτnm s)]
          · change (1 : Matrix (PhysIdx lf) (PhysIdx lf) 𝕜) _ _ *
                (1 : Matrix (InIdx T PhysIdx k lf.1) (InIdx T PhysIdx k lf.1) 𝕜)
                  (BoxSurvIdx.uncompressedEquiv hτnm s)
                  (BoxSurvIdx.uncompressedEquiv hτnm s) = _
            rw [Matrix.one_apply_eq, mul_one]; rfl
          · intro x _ hx
            change (1 : Matrix (PhysIdx lf) (PhysIdx lf) 𝕜) _ _ *
                (1 : Matrix (InIdx T PhysIdx k lf.1) (InIdx T PhysIdx k lf.1) 𝕜) x
                  (BoxSurvIdx.uncompressedEquiv hτnm s) = 0
            rw [Matrix.one_apply_ne hx, mul_zero]
          · intro habs; exact (habs (Finset.mem_univ _)).elim
        have hs : (C.levelSR ℓ).submatrix (fun s ↦ ⟨⟨lf.1, hτp⟩, s⟩) (fun r ↦ ⟨⟨σ, hσp⟩, r⟩) =
            (C.C_fine lf σ).submatrix eLeaf (BoxResIdx.compressedEquiv hσm) := by
          ext (⟨hm, _⟩ | ⟨_, idx⟩) ⟨_, r⟩
          · exact (hτnm hm).elim
          · simp [eLeaf, hnear]
        have hV_R : B.calV σ * B.boxResFactorV ℓ σ =
            (B.calVR σ).submatrix (Equiv.refl _) (BoxResIdx.compressedEquiv hσm) :=
          B.swap.calUR_submatrix_compressed hσm
        rw [hU1, hs, hV_R, Matrix.conjTranspose_submatrix,
          Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.one_mul,
          B.upwardResVec_eq_calVR_mulVec, Matrix.mulVec_mulVec]
        have heq : T.leafBoxPhysEquiv PhysIdx lf ⟨⟨lf, hlfm⟩, ip⟩ = ip := rfl
        simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Equiv.refl_apply, heq]
      · rw [ite_eq_right_iff.mpr fun h ↦ (hnear h.1).elim]
        have hz : (C.levelSR ℓ).submatrix
            (fun s ↦ ⟨⟨lf.1, hτp⟩, s⟩) (fun r ↦ ⟨⟨σ, hσp⟩, r⟩) = 0 := by
          ext (⟨_, _⟩ | ⟨_, _⟩) ⟨_, _⟩ <;> simp [hnear]
        rw [hz]; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ (hσm h.2).elim]
      have hR0 : (B.calU lf.1 * B.boxSurvFactorU ℓ lf.1 *
          (C.levelSR ℓ).submatrix (fun s ↦ ⟨⟨lf.1, hτp⟩, s⟩) (fun r ↦ ⟨⟨σ, hσp⟩, r⟩)) *
          (B.calV σ * B.boxResFactorV ℓ σ)ᴴ = 0 := by
        ext i j; simp only [Matrix.mul_apply, Matrix.zero_apply]
        exact Finset.sum_eq_zero fun r _ ↦ (BoxResIdx.isEmpty_of_not_mem hσm).elim r
      rw [hR0]; simp
  simp_rw [hterm_σ, ← Finset.sum_filter]
  rw [Finset.sum_apply]
  refine Finset.sum_bij (fun x _ ↦ x.1)
    (fun x hx ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact Finset.mem_inter.mpr ⟨hx.1, hx.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun b hb ↦ ⟨⟨b, T.levelBoxes_subset_partitionBoxes ℓ (Finset.mem_inter.mp hb).2⟩, by
      simp [(Finset.mem_inter.mp hb).1, T.mem_levelBoxes_iff.mp (Finset.mem_inter.mp hb).2]⟩)
    (fun _ _ ↦ rfl)

/-- Exactness of the three-pass recursive boxwise matrix-vector multiplication:
`adaptiveTreeMatvec` equals `(B.assembledH2 N C).mulVec q` whenever `ℬ_{ℓ₀} = 𝒯_{ℓ₀}`. -/
theorem adaptiveTreeMatvec_eq_assembledH2_mulVec (N : LevelNear T)
    (hCoarsest : T.partitionBoxes N.ℓ₀ = T.levelBoxes N.ℓ₀)
    (C : StoredH2Coeffs T N PhysIdx k ResIdx 𝕜)
    (q : T.TotalPhysIdx PhysIdx → 𝕜) :
    B.adaptiveTreeMatvec N C q = (B.assembledH2 N C).mulVec q := by
  ext ⟨lf, ip⟩
  have hℓ₀_lf : N.ℓ₀ ≤ T.lev lf.1 := by
    by_contra hlt; push Not at hlt
    have hp : lf.1 ∈ T.partitionBoxes N.ℓ₀ :=
      T.mem_partitionBoxes_iff.mpr (Or.inr ⟨lf.2, hlt⟩)
    rw [hCoarsest, T.mem_levelBoxes_iff] at hp
    omega
  have hlev_le : T.lev lf.1 ≤ T.L := T.lev_le lf.1
  rw [adaptiveTreeMatvec_apply, B.downwardPassVec_leaf_eq_sum _ _ lf ip hℓ₀_lf,
    B.assembledH2_def, Matrix.add_mulVec, Pi.add_apply, Matrix.sum_mulVec, Finset.sum_apply,
    ← Finset.sum_Ico_consecutive _ (by omega : N.ℓ₀ ≤ T.lev lf.1 + 1)
      (by omega : T.lev lf.1 + 1 ≤ T.L + 1),
    B.assembledH2_term_mulVec_apply N hCoarsest C q lf ip hℓ₀_lf]
  have hCoarseCombine :
      ∑ ℓ ∈ Finset.Ico N.ℓ₀ (T.lev lf.1 + 1),
        boxPhysEval (T := T) lf ip (T.ancestorAt ℓ lf.1)
          ((B.calUS (T.ancestorAt ℓ lf.1)).mulVec
              (B.interactionSurvVec N C q (T.ancestorAt ℓ lf.1)) +
            (B.calUR (T.ancestorAt ℓ lf.1)).mulVec
              (B.interactionResVec N C q (T.ancestorAt ℓ lf.1))) =
      (∑ ℓ ∈ Finset.Ico N.ℓ₀ (T.lev lf.1 + 1),
        boxPhysEval (T := T) lf ip (T.ancestorAt ℓ lf.1)
          ((B.calUS (T.ancestorAt ℓ lf.1)).mulVec
            (B.interactionTermSurvVec N C q (T.ancestorAt ℓ lf.1)))) +
      ∑ ℓ ∈ Finset.Ico N.ℓ₀ (T.lev lf.1 + 1),
        ((B.levelZeroSSMatrix ℓ (C.levelSR ℓ) (C.levelRS ℓ) (C.levelRR ℓ)).mulVec q)
          ⟨lf, ip⟩ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    rw [Finset.mem_Ico] at hℓ
    rw [B.levelZeroSSMatrix_mulVec_of_le N C q lf ip (by omega)]
    have hlfτ := T.mem_descLeaves_ancestorAt_leaf ℓ lf
    simp only [boxPhysEval_of_mem hlfτ, interactionSurvVec, Matrix.mulVec_add, Pi.add_apply]
    abel
  have hFineCombine : B.interactionFineLeafVec N C q lf ip =
      ∑ ℓ ∈ Finset.Ico (T.lev lf.1 + 1) (T.L + 1),
        ((B.levelZeroSSMatrix ℓ (C.levelSR ℓ) (C.levelRS ℓ) (C.levelRR ℓ)).mulVec q)
          ⟨lf, ip⟩ := by
    rw [interactionFineLeafVec, Finset.sum_apply,
      ← Finset.sum_Ico_consecutive _ (by omega : N.ℓ₀ ≤ T.lev lf.1 + 1)
        (by omega : T.lev lf.1 + 1 ≤ T.L + 1)]
    have hz : ∑ ℓ ∈ Finset.Ico N.ℓ₀ (T.lev lf.1 + 1),
        (if lf.1 ∈ T.partitionBoxes ℓ \ T.levelBoxes ℓ then
          ∑ σ ∈ N.near ℓ lf.1 ∩ T.levelBoxes ℓ,
            (C.C_fine lf σ).mulVec (B.upwardResVec q σ)
        else 0) ip = 0 := by
      refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
      rw [Finset.mem_Ico] at hℓ
      have hnm : lf.1 ∉ T.partitionBoxes ℓ \ T.levelBoxes ℓ := by
        rw [T.mem_sdiff_levelBoxes_iff]; omega
      simp [hnm]
    rw [hz, zero_add]
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    rw [Finset.mem_Ico] at hℓ
    have hm : lf.1 ∈ T.partitionBoxes ℓ \ T.levelBoxes ℓ :=
      T.mem_sdiff_levelBoxes_iff.mpr ⟨lf.2, by omega⟩
    rw [ite_eq_left_iff.mpr fun hn ↦ (hn hm).elim,
      B.levelZeroSSMatrix_mulVec_of_gt N C q lf ip (by omega)]
  rw [hCoarseCombine, hFineCombine, add_assoc]

end NestedBases

end AdaptiveTreeMatvec

/-! ### 4. Concrete Adaptive Multilevel Witness -/

section AdaptiveNonVacuityWitness

/-- Five-box adaptive binary tree of depth `L = 2` with root `0`, nonleaf `1` (children `3, 4` at
depth `2`), and a coarser leaf `2` at depth `1`, so `ℬ₂ \ 𝒯₂ = {2}` is nonempty while
`ℬ₁ = 𝒯₁ = {1, 2}`. -/
def adaptiveDemoTree : AdaptiveTree (Fin 5) where
  L := 2
  lev | ⟨0, _⟩ => 0 | ⟨1, _⟩ | ⟨2, _⟩ => 1 | ⟨3, _⟩ | ⟨4, _⟩ => 2
  parent | ⟨0, _⟩ => none | ⟨1, _⟩ | ⟨2, _⟩ => some 0 | ⟨3, _⟩ | ⟨4, _⟩ => some 1
  children | ⟨0, _⟩ => {1, 2} | ⟨1, _⟩ => {3, 4} | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ => ∅
  lev_le τ := by fin_cases τ <;> decide
  parent_eq_none_iff τ := by fin_cases τ <;> decide
  mem_children_iff_parent ρ ν := by fin_cases ρ <;> fin_cases ν <;> decide
  children_lev {ρ ν} h := by revert h; fin_cases ρ <;> fin_cases ν <;> decide

/-- Adaptive near-neighbor structure with coarsest transformed level `ℓ₀ = 1`, full level-`1`
neighborhoods, and diagonal level-`2` neighborhoods. -/
def adaptiveDemoNear : LevelNear adaptiveDemoTree where
  ℓ₀ := 1
  ℓ₀_le := by decide
  near ℓ τ :=
    if ℓ ≤ 1 then adaptiveDemoTree.partitionBoxes ℓ
    else if τ ∈ adaptiveDemoTree.partitionBoxes ℓ then {τ} else ∅
  near_subset_partition {ℓ τ} _ _ _ := by
    by_cases h1 : ℓ ≤ 1
    · simp [h1]
    · by_cases h2 : τ ∈ adaptiveDemoTree.partitionBoxes ℓ
      · simp [h1, h2, Finset.singleton_subset_iff]
      · simp [h1, h2]
  self_mem_near {ℓ τ} _ _ hτ := by
    by_cases h1 : ℓ ≤ 1 <;> simp [h1, hτ]
  near_symm {ℓ τ σ} _ _ hτ hσ := by
    by_cases h1 : ℓ ≤ 1
    · simp [h1, hτ, hσ]
    · simp [h1, hτ, hσ, eq_comm]

theorem adaptiveDemoNear_isNestedNear : adaptiveDemoNear.IsNestedNear := by
  intro ℓ τ σ h1 h2 hτ hσ
  have hℓ : ℓ = 2 := by change 1 < ℓ at h1; change ℓ ≤ 2 at h2; omega
  subst hℓ
  have hσp : σ ∈ adaptiveDemoTree.partitionBoxes 2 :=
    adaptiveDemoNear.near_subset_partition (by decide) le_rfl hτ hσ
  change adaptiveDemoTree.ancestorAt 1 σ ∈
    adaptiveDemoNear.near 1 (adaptiveDemoTree.ancestorAt 1 τ)
  simp only [adaptiveDemoNear, le_refl, ↓reduceIte]
  rcases adaptiveDemoTree.mem_partitionBoxes_iff.mp hσp with hlev | ⟨hLeaf, hlt⟩
  · obtain ⟨ρ, hp, _, hlevρ⟩ := adaptiveDemoTree.exists_parent_of_pos (ν := σ) (by omega)
    rw [adaptiveDemoTree.ancestorAt_of_lt_lev (by omega) hp,
      adaptiveDemoTree.ancestorAt_of_lev_le (by omega)]
    exact adaptiveDemoTree.mem_partitionBoxes_iff.mpr (Or.inl (by omega))
  · rw [adaptiveDemoTree.ancestorAt_of_lev_le (by omega)]
    exact adaptiveDemoTree.mem_partitionBoxes_iff.mpr
      (by rcases eq_or_lt_of_le (by omega : adaptiveDemoTree.lev σ ≤ 1) with h | h
          · exact Or.inl h
          · exact Or.inr ⟨hLeaf, h⟩)

theorem adaptiveDemoTree_coarsest_eq :
    adaptiveDemoTree.partitionBoxes adaptiveDemoNear.ℓ₀ =
      adaptiveDemoTree.levelBoxes adaptiveDemoNear.ℓ₀ := by
  decide

theorem adaptiveDemoTree_has_coarser_leaf :
    (adaptiveDemoTree.partitionBoxes 2 \ adaptiveDemoTree.levelBoxes 2).Nonempty :=
  ⟨2, by decide⟩

/-- Equivalence splitting `Fin 2` into `Fin 1 ⊕ Fin 1` for the adaptive demo tree. -/
def finTwoSumEquiv : Fin 2 ≃ Fin 1 ⊕ Fin 1 where
  toFun | ⟨0, _⟩ => .inl 0 | ⟨1, _⟩ => .inr 0
  invFun | .inl _ => 0 | .inr _ => 1
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by
    rcases x with a | b
    · fin_cases a; rfl
    · fin_cases b; rfl

/-- Equivalence identifying incoming coordinates of non-root box `τ` with `Fin 1 ⊕ Fin 1`. -/
def adaptiveDemoInEquiv (τ : Fin 5) (hτ : 1 ≤ adaptiveDemoTree.lev τ) :
    InIdx adaptiveDemoTree (fun _ ↦ Fin 2) (fun _ ↦ 1) τ ≃ Fin 1 ⊕ Fin 1 :=
  if hLeaf : adaptiveDemoTree.IsLeaf τ then
    (inIdxLeafEquiv adaptiveDemoTree (fun _ ↦ Fin 2) (fun _ ↦ 1) hLeaf).trans finTwoSumEquiv
  else
    have hτ1 : τ = 1 := by
      fin_cases τ
      · simp [adaptiveDemoTree] at hτ
      · rfl
      · exact (hLeaf (by decide)).elim
      · exact (hLeaf (by decide)).elim
      · exact (hLeaf (by decide)).elim
    { toFun := fun idx ↦
        let x := inIdxNonleafEquiv adaptiveDemoTree (fun _ ↦ Fin 2) (fun _ ↦ 1) hLeaf idx
        if x.1.1 = 3 then .inl 0 else .inr 0
      invFun := fun s ↦
        match s with
        | .inl _ => .child hLeaf ⟨3, by subst hτ1; decide⟩ 0
        | .inr _ => .child hLeaf ⟨4, by subst hτ1; decide⟩ 0
      left_inv := fun idx ↦ by
        subst hτ1
        cases idx with
        | leaf hL _ => exact (hLeaf hL).elim
        | child hnl ν i =>
          rcases ν with ⟨ν, hν⟩
          fin_cases i
          have h34 : ν = 3 ∨ ν = 4 := by revert hν; fin_cases ν <;> decide
          rcases h34 with rfl | rfl <;> rfl
      right_inv := fun s ↦ by
        subst hτ1
        rcases s with a | b
        · fin_cases a; rfl
        · fin_cases b; rfl }

/-- Unitary-complete nested bases on the 6-DOF adaptive tree `adaptiveDemoTree` over any `RCLike`
field `𝕜`. -/
def adaptiveDemoBases (𝕜 : Type*) [RCLike 𝕜] :
    NestedBases adaptiveDemoTree (fun _ ↦ Fin 2) (fun _ ↦ 1) (fun _ ↦ Fin 1) 𝕜 where
  U_S τ := if h : 1 ≤ adaptiveDemoTree.lev τ then
      (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) 𝕜).submatrix (adaptiveDemoInEquiv τ h) Sum.inl
    else 0
  U_R τ := if h : 1 ≤ adaptiveDemoTree.lev τ then
      (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) 𝕜).submatrix (adaptiveDemoInEquiv τ h) Sum.inr
    else 0
  V_S τ := if h : 1 ≤ adaptiveDemoTree.lev τ then
      (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) 𝕜).submatrix (adaptiveDemoInEquiv τ h) Sum.inl
    else 0
  V_R τ := if h : 1 ≤ adaptiveDemoTree.lev τ then
      (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) 𝕜).submatrix (adaptiveDemoInEquiv τ h) Sum.inr
    else 0

theorem adaptiveDemoBases_isUnitaryComplete (𝕜 : Type*) [RCLike 𝕜] :
    (adaptiveDemoBases 𝕜).IsUnitaryComplete adaptiveDemoNear.ℓ₀ := by
  have hU : ∀ {τ : Fin 5} (hτ : 1 ≤ adaptiveDemoTree.lev τ),
      IsUnitaryMatrix ((adaptiveDemoBases 𝕜).U_loc τ) := by
    intro τ hτ
    have hfc : (adaptiveDemoBases 𝕜).U_loc τ =
        (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) 𝕜).submatrix
          (adaptiveDemoInEquiv τ hτ) (Equiv.refl _) := by
      change Matrix.fromCols ((adaptiveDemoBases 𝕜).U_S τ) ((adaptiveDemoBases 𝕜).U_R τ) = _
      ext x (i | r) <;> {
        simp only [Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, adaptiveDemoBases, hτ,
          ↓reduceDIte, Matrix.submatrix_apply]
        rfl }
    rw [hfc, isUnitaryMatrix_iff, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_mul_equiv, Matrix.conjTranspose_one, Matrix.mul_one]
    exact ⟨by ext (a | a) (b | b) <;> rfl, by
      ext x y
      simp only [Matrix.submatrix_apply, Matrix.one_apply,
        (adaptiveDemoInEquiv τ hτ).injective.eq_iff]⟩
  intro τ hτ
  exact ⟨hU hτ, hU hτ⟩

/-- Joint intended-domain satisfaction of interaction-form equivalence, Pythagorean multilevel
error decomposition, and recursive three-pass matrix-vector multiplication on `adaptiveDemoTree`
over `ℂ`. -/
theorem adaptiveDemo_joint_properties
    (A : Matrix (adaptiveDemoTree.TotalPhysIdx (fun _ ↦ Fin 2))
      (adaptiveDemoTree.TotalPhysIdx (fun _ ↦ Fin 2)) ℂ)
    (q : adaptiveDemoTree.TotalPhysIdx (fun _ ↦ Fin 2) → ℂ) :
    let B := adaptiveDemoBases ℂ
    let C := B.exactStoredH2Coeffs adaptiveDemoNear A
    B.assembledH2 adaptiveDemoNear C = B.toGeneralBoxBases.interactionForm adaptiveDemoNear A ∧
      ‖A - B.assembledH2 adaptiveDemoNear C‖ ^ 2 =
        ∑ ℓ ∈ Finset.Ico adaptiveDemoNear.ℓ₀ (adaptiveDemoTree.L + 1),
          ‖B.levelDiff ℓ A -
            B.levelZeroSSMatrix ℓ (C.levelSR ℓ) (C.levelRS ℓ) (C.levelRR ℓ)‖ ^ 2 ∧
      B.adaptiveTreeMatvec adaptiveDemoNear C q = (B.assembledH2 adaptiveDemoNear C).mulVec q := by
  intro B C
  have hUnit := adaptiveDemoBases_isUnitaryComplete ℂ
  have hOrth := hUnit.isOrthonormal
  refine ⟨B.assembledH2_exact_eq_interactionForm adaptiveDemoNear hUnit
      adaptiveDemoNear_isNestedNear A, ?_,
    B.adaptiveTreeMatvec_eq_assembledH2_mulVec adaptiveDemoNear adaptiveDemoTree_coarsest_eq C q⟩
  rw [B.frobenius_norm_sq_sub_assembledH2 adaptiveDemoNear hOrth A C,
    B.exactStoredH2Coeffs_C_term adaptiveDemoNear A, sub_self, norm_zero]
  ring

end AdaptiveNonVacuityWitness

end Papers.arxiv_2610_04574
