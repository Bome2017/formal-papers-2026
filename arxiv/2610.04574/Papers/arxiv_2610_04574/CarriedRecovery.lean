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

public import Papers.arxiv_2610_04574.OneLevelRecovery

import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Levelwise Partition Bridge and Carried-Sketch Multilevel Recovery

Bridges one-level boxwise recovery (`BoxPartition`, `singleLevelRecovery`) with the adaptive
multilevel $\mathcal{H}^2$ hierarchy (`AdaptiveTree`, `NestedBases`, `StoredH2Coeffs`), and
formalizes carried-sketch multilevel recovery with its cross-level sketch invariants, terminal
pseudoinverse perturbation formula, and carried test co-isometry with standard Lean axioms.

## Main declarations
* `Papers.arxiv_2610_04574.CanonicalResIdx`, `Papers.arxiv_2610_04574.levelBoxPartition`,
  `Papers.arxiv_2610_04574.levelSurvEquiv`, `Papers.arxiv_2610_04574.levelComplEquiv`
* `Papers.arxiv_2610_04574.NestedBases.recoveredLevelContrib`,
  `Papers.arxiv_2610_04574.NestedBases.levelRecoveryErr`,
  `Papers.arxiv_2610_04574.applySingleLevelStep`,
  `Papers.arxiv_2610_04574.applySingleLevelStep_levelRecoveryErr`
* `Papers.arxiv_2610_04574.CarriedHierarchyOut`,
  `Papers.arxiv_2610_04574.carriedMultilevelRecovery`,
  `Papers.arxiv_2610_04574.carriedIncomingAt_Y_in`,
  `Papers.arxiv_2610_04574.carriedMultilevelRecovery_C_term_of_posDef`,
  `Papers.arxiv_2610_04574.carriedBases_calV_coisometry`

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
open NestedBases

section LevelPartition
variable {Box : Type*} [Fintype Box] [DecidableEq Box]
/-- Canonical residual coordinate index `Fin (|InIdx τ| - k τ)` for box `τ`. -/
abbrev CanonicalResIdx (T : AdaptiveTree Box) (PhysIdx : T.Leaf → Type*)
    [∀ lf, Fintype (PhysIdx lf)] (k : Box → ℕ) (τ : Box) : Type :=
  Fin (Fintype.card (InIdx T PhysIdx k τ) - k τ)
namespace AdaptiveTree
/-- Admissibility condition requiring `1 ≤ k τ ≤ |InIdx τ|` on compressed boxes across levels. -/
def IsRankBounded (T : AdaptiveTree Box) (N : LevelNear T) (PhysIdx : T.Leaf → Type*)
    [∀ lf, Fintype (PhysIdx lf)] (k : Box → ℕ) : Prop :=
  ∀ ℓ, N.ℓ₀ ≤ ℓ → ℓ ≤ T.L → ∀ τ ∈ T.levelBoxes ℓ,
    1 ≤ k τ ∧ k τ ≤ Fintype.card (InIdx T PhysIdx k τ)
theorem isRankBounded_def (T : AdaptiveTree Box) (N : LevelNear T) (PhysIdx : T.Leaf → Type*)
    [∀ lf, Fintype (PhysIdx lf)] (k : Box → ℕ) : T.IsRankBounded N PhysIdx k =
      (∀ ℓ, N.ℓ₀ ≤ ℓ → ℓ ≤ T.L → ∀ τ ∈ T.levelBoxes ℓ,
        1 ≤ k τ ∧ k τ ≤ Fintype.card (InIdx T PhysIdx k τ)) := by rfl
@[simp, grind =] theorem isRankBounded_iff {T : AdaptiveTree Box} {N : LevelNear T}
    {PhysIdx : T.Leaf → Type*} [∀ lf, Fintype (PhysIdx lf)] {k : Box → ℕ} :
    T.IsRankBounded N PhysIdx k ↔ ∀ ℓ, N.ℓ₀ ≤ ℓ → ℓ ≤ T.L → ∀ τ ∈ T.levelBoxes ℓ,
      1 ≤ k τ ∧ k τ ≤ Fintype.card (InIdx T PhysIdx k τ) := by rfl
end AdaptiveTree
/-- Canonical one-level `BoxPartition` on `T.partitionBoxes ℓ` with `proc = T.levelBoxes ℓ`. -/
def levelBoxPartition (T : AdaptiveTree Box) (N : LevelNear T) (PhysIdx : T.Leaf → Type*)
    [∀ lf, Fintype (PhysIdx lf)] (k : Box → ℕ) (hRank : T.IsRankBounded N PhysIdx k)
    {ℓ : ℕ} (hℓ₀ : N.ℓ₀ ≤ ℓ) (hℓ : ℓ ≤ T.L) :
    BoxPartition (T.partitionBoxes ℓ) (fun b ↦ InIdx T PhysIdx k b.1) where
  proc := Finset.univ.filter fun b : T.partitionBoxes ℓ ↦ b.1 ∈ T.levelBoxes ℓ
  near b := Finset.univ.filter fun c : T.partitionBoxes ℓ ↦ c.1 ∈ N.near ℓ b.1
  self_mem_near b := Finset.mem_filter.mpr ⟨Finset.mem_univ b, N.self_mem_near hℓ₀ hℓ b.2⟩
  near_symm b c := by simp [N.near_symm hℓ₀ hℓ b.2 c.2]
  k b := k b.1
  k_pos b hb := (T.isRankBounded_iff.mp hRank ℓ hℓ₀ hℓ b.1 (Finset.mem_filter.mp hb).2).1
  k_le b hb := (T.isRankBounded_iff.mp hRank ℓ hℓ₀ hℓ b.1 (Finset.mem_filter.mp hb).2).2
section PartitionAPI
variable {T : AdaptiveTree Box} {N : LevelNear T} {PhysIdx : T.Leaf → Type*}
  [∀ lf, Fintype (PhysIdx lf)] {k : Box → ℕ} (hRank : T.IsRankBounded N PhysIdx k)
  {ℓ : ℕ} (hℓ₀ : N.ℓ₀ ≤ ℓ) (hℓ : ℓ ≤ T.L)
@[simp, grind =] theorem mem_levelBoxPartition_proc_iff (b : T.partitionBoxes ℓ) :
    b ∈ (levelBoxPartition T N PhysIdx k hRank hℓ₀ hℓ).proc ↔ b.1 ∈ T.levelBoxes ℓ := by
  simp [levelBoxPartition]
@[simp, grind =] theorem mem_levelBoxPartition_near_iff (b c : T.partitionBoxes ℓ) :
    c ∈ (levelBoxPartition T N PhysIdx k hRank hℓ₀ hℓ).near b ↔ c.1 ∈ N.near ℓ b.1 := by
  simp [levelBoxPartition]
@[simp, grind =] theorem levelBoxPartition_k (b : T.partitionBoxes ℓ) :
    (levelBoxPartition T N PhysIdx k hRank hℓ₀ hℓ).k b = k b.1 := by rfl
theorem levelBoxPartition_nearDim (b : T.partitionBoxes ℓ) :
    (levelBoxPartition T N PhysIdx k hRank hℓ₀ hℓ).nearDim b =
      ∑ σ ∈ N.near ℓ b.1, Fintype.card (InIdx T PhysIdx k σ) := by
  rw [BoxPartition.nearDim_apply]
  exact Finset.sum_bij (fun (c : T.partitionBoxes ℓ) _ ↦ c.1)
    (fun c hc ↦ (mem_levelBoxPartition_near_iff hRank hℓ₀ hℓ b c).mp hc)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun σ hσ ↦ ⟨⟨σ, N.near_subset_partition hℓ₀ hℓ b.2 hσ⟩,
      (mem_levelBoxPartition_near_iff hRank hℓ₀ hℓ b _).mpr hσ, rfl⟩) (fun _ _ ↦ rfl)
/-- Fiberwise equivalence between `(levelBoxPartition ...).ResIdx b` and `CanonicalResIdx`. -/
def levelBoxResEquiv (b : T.partitionBoxes ℓ) :
    (levelBoxPartition T N PhysIdx k hRank hℓ₀ hℓ).ResIdx b ≃ CanonicalResIdx T PhysIdx k b.1 :=
  finCongr ((levelBoxPartition T N PhysIdx k hRank hℓ₀ hℓ).resDim_apply b)
/-- Equivalence between `(levelBoxPartition ...).SurvIdx` and `LevelSurvIdx T PhysIdx k ℓ`. -/
def levelSurvEquiv :
    (levelBoxPartition T N PhysIdx k hRank hℓ₀ hℓ).SurvIdx ≃ LevelSurvIdx T PhysIdx k ℓ where
  toFun
    | ⟨b, .compressed hb i⟩ => ⟨b, .compressed (by simpa using hb) i⟩
    | ⟨b, .uncompressed hnb i⟩ => ⟨b, .uncompressed (by simpa using hnb) i⟩
  invFun
    | ⟨b, .compressed hm i⟩ => ⟨b, .compressed (by simpa using hm) i⟩
    | ⟨b, .uncompressed hnm i⟩ => ⟨b, .uncompressed (by simpa using hnm) i⟩
  left_inv := by rintro ⟨b, _ | _⟩ <;> rfl
  right_inv := by rintro ⟨b, _ | _⟩ <;> rfl
/-- Equivalence between `(levelBoxPartition ...).ComplIdx` and `LevelResIdx`. -/
def levelComplEquiv : (levelBoxPartition T N PhysIdx k hRank hℓ₀ hℓ).ComplIdx ≃
    LevelResIdx T (CanonicalResIdx T PhysIdx k) ℓ where
  toFun | ⟨b, .compressed hb r⟩ => ⟨b, .compressed
    ((mem_levelBoxPartition_proc_iff hRank hℓ₀ hℓ b).mp hb) (levelBoxResEquiv hRank hℓ₀ hℓ b r)⟩
  invFun | ⟨b, .compressed hm r⟩ => ⟨b, .compressed
    ((mem_levelBoxPartition_proc_iff hRank hℓ₀ hℓ b).mpr hm)
    ((levelBoxResEquiv hRank hℓ₀ hℓ b).symm r)⟩
  left_inv := by rintro ⟨b, ⟨_, r⟩⟩; simp
  right_inv := by rintro ⟨b, ⟨_, r⟩⟩; simp
end PartitionAPI

namespace NestedBases
section StoredAgree
variable {T : AdaptiveTree Box} {N : LevelNear T}
  {PhysIdx : T.Leaf → Type*} [∀ lf, Fintype (PhysIdx lf)] [∀ lf, DecidableEq (PhysIdx lf)]
  {k : Box → ℕ} {ResIdx : Box → Type*} [∀ τ, Fintype (ResIdx τ)] [∀ τ, DecidableEq (ResIdx τ)]
  {𝕜 : Type*}
/-- Coefficient agreement of `C₁, C₂` on all blocks read at level `j`. -/
def StoredH2Coeffs.AgreeAtLevel (C₁ C₂ : StoredH2Coeffs T N PhysIdx k ResIdx 𝕜) (j : ℕ) : Prop :=
  (∀ ρ σ, T.lev ρ = j → T.lev σ = j →
      C₁.C_SR ρ σ = C₂.C_SR ρ σ ∧ C₁.C_RS ρ σ = C₂.C_RS ρ σ ∧ C₁.C_RR ρ σ = C₂.C_RR ρ σ) ∧
    (∀ (ρ : Box) (lf : T.Leaf), T.lev ρ = j → C₁.C_coarse ρ lf = C₂.C_coarse ρ lf) ∧
    (∀ (lf : T.Leaf) (σ : Box), T.lev σ = j → C₁.C_fine lf σ = C₂.C_fine lf σ)
theorem StoredH2Coeffs.AgreeAtLevel.trans {C₁ C₂ C₃ : StoredH2Coeffs T N PhysIdx k ResIdx 𝕜}
    {j : ℕ} (h12 : C₁.AgreeAtLevel C₂ j) (h23 : C₂.AgreeAtLevel C₃ j) :
    C₁.AgreeAtLevel C₃ j :=
  ⟨fun ρ σ hρ hσ ↦ ⟨(h12.1 ρ σ hρ hσ).1.trans (h23.1 ρ σ hρ hσ).1,
    (h12.1 ρ σ hρ hσ).2.1.trans (h23.1 ρ σ hρ hσ).2.1,
    (h12.1 ρ σ hρ hσ).2.2.trans (h23.1 ρ σ hρ hσ).2.2⟩,
    fun ρ lf hρ ↦ (h12.2.1 ρ lf hρ).trans (h23.2.1 ρ lf hρ),
    fun lf σ hσ ↦ (h12.2.2 lf σ hσ).trans (h23.2.2 lf σ hσ)⟩
theorem StoredH2Coeffs.levelBlocks_eq_of_agreeAtLevel [RCLike 𝕜]
    {C₁ C₂ : StoredH2Coeffs T N PhysIdx k ResIdx 𝕜} {j : ℕ} (h : C₁.AgreeAtLevel C₂ j) :
    C₁.levelSR j = C₂.levelSR j ∧ C₁.levelRS j = C₂.levelRS j ∧ C₁.levelRR j = C₂.levelRR j := by
  refine ⟨?_, ?_, ?_⟩
  · ext ⟨⟨ρ, _⟩, s⟩ ⟨⟨σ, _⟩, ⟨hσm, _⟩⟩; have hσl := T.mem_levelBoxes_iff.mp hσm
    cases s with
    | compressed hρm _ => simp [(h.1 ρ σ (T.mem_levelBoxes_iff.mp hρm) hσl).1]
    | uncompressed _ _ => simp [h.2.2 _ σ hσl]
  · ext ⟨⟨ρ, _⟩, ⟨hρm, _⟩⟩ ⟨⟨σ, _⟩, s⟩; have hρl := T.mem_levelBoxes_iff.mp hρm
    cases s with
    | compressed hσm _ => simp [(h.1 ρ σ hρl (T.mem_levelBoxes_iff.mp hσm)).2.1]
    | uncompressed _ _ => simp [h.2.1 ρ _ hρl]
  · ext ⟨⟨ρ, _⟩, ⟨hρm, _⟩⟩ ⟨⟨σ, _⟩, ⟨hσm, _⟩⟩
    simp [(h.1 ρ σ (T.mem_levelBoxes_iff.mp hρm) (T.mem_levelBoxes_iff.mp hσm)).2.2]
end StoredAgree
variable {T : AdaptiveTree Box} {PhysIdx : T.Leaf → Type*}
  [∀ lf, Fintype (PhysIdx lf)] [∀ lf, DecidableEq (PhysIdx lf)]
  {k : Box → ℕ} {ResIdx : Box → Type*} [∀ τ, Fintype (ResIdx τ)] [∀ τ, DecidableEq (ResIdx τ)]
  {𝕜 : Type*} [RCLike 𝕜]
/-- Local agreement of two `NestedBases` on all strictly finer boxes `ℓ < T.lev ν`. -/
def AgreeAbove (B₁ B₂ : NestedBases T PhysIdx k ResIdx 𝕜) (ℓ : ℕ) : Prop :=
  ∀ ν, ℓ < T.lev ν →
    B₁.U_S ν = B₂.U_S ν ∧ B₁.U_R ν = B₂.U_R ν ∧ B₁.V_S ν = B₂.V_S ν ∧ B₁.V_R ν = B₂.V_R ν
theorem agreeAbove_def (B₁ B₂ : NestedBases T PhysIdx k ResIdx 𝕜) (ℓ : ℕ) :
    B₁.AgreeAbove B₂ ℓ = (∀ ν, ℓ < T.lev ν →
      B₁.U_S ν = B₂.U_S ν ∧ B₁.U_R ν = B₂.U_R ν ∧ B₁.V_S ν = B₂.V_S ν ∧ B₁.V_R ν = B₂.V_R ν) := by
  rfl
@[simp, grind =] theorem agreeAbove_iff {B₁ B₂ : NestedBases T PhysIdx k ResIdx 𝕜} {ℓ : ℕ} :
    B₁.AgreeAbove B₂ ℓ ↔ ∀ ν, ℓ < T.lev ν →
      B₁.U_S ν = B₂.U_S ν ∧ B₁.U_R ν = B₂.U_R ν ∧ B₁.V_S ν = B₂.V_S ν ∧ B₁.V_R ν = B₂.V_R ν := by
  rfl
section AgreeLemmas
variable {B₁ B₂ B₃ : NestedBases T PhysIdx k ResIdx 𝕜} {ℓ j : ℕ}
theorem AgreeAbove.swap (h : B₁.AgreeAbove B₂ ℓ) : B₁.swap.AgreeAbove B₂.swap ℓ :=
  fun ν hν ↦ ⟨(h ν hν).2.2.1, (h ν hν).2.2.2, (h ν hν).1, (h ν hν).2.1⟩
theorem AgreeAbove.mono {ℓ₁ ℓ₂ : ℕ} (h : B₁.AgreeAbove B₂ ℓ₁) (hle : ℓ₁ ≤ ℓ₂) :
    B₁.AgreeAbove B₂ ℓ₂ := fun ν hν ↦ h ν (lt_of_le_of_lt hle hν)
theorem AgreeAbove.trans (h12 : B₁.AgreeAbove B₂ ℓ) (h23 : B₂.AgreeAbove B₃ ℓ) :
    B₁.AgreeAbove B₃ ℓ :=
  fun ν hν ↦ ⟨(h12 ν hν).1.trans (h23 ν hν).1, (h12 ν hν).2.1.trans (h23 ν hν).2.1,
    (h12 ν hν).2.2.1.trans (h23 ν hν).2.2.1, (h12 ν hν).2.2.2.trans (h23 ν hν).2.2.2⟩
theorem calU_eq_of_agreeAbove (h : B₁.AgreeAbove B₂ ℓ) {τ : Box} (hτ : ℓ ≤ T.lev τ) :
    B₁.calU τ = B₂.calU τ := by
  induction hd : T.L - T.lev τ using Nat.strong_induction_on generalizing τ with | _ _ ih =>
  by_cases hLeaf : T.IsLeaf τ
  · rw [B₁.calU_of_isLeaf hLeaf, B₂.calU_of_isLeaf hLeaf]
  · rw [B₁.calU_of_not_isLeaf hLeaf, B₂.calU_of_not_isLeaf hLeaf]
    refine congrArg (fun f ↦ (Matrix.blockDiagonal' f).submatrix _ _) (funext fun ν ↦ ?_)
    have := T.children_lev ν.2; have := T.lev_le ν.1
    rw [B₁.calUS_def, B₂.calUS_def, ih _ (by omega) (by omega) rfl, (h ν.1 (by omega)).1]
theorem calV_eq_of_agreeAbove (h : B₁.AgreeAbove B₂ ℓ) {τ : Box} (hτ : ℓ ≤ T.lev τ) :
    B₁.calV τ = B₂.calV τ := calU_eq_of_agreeAbove h.swap hτ
theorem calU_level_eq_of_agreeAbove (h : B₁.AgreeAbove B₂ ℓ) (hj : ℓ ≤ j) :
    B₁.calU_level j = B₂.calU_level j := by
  rw [B₁.calU_level_def, B₂.calU_level_def]
  refine congrArg (fun f ↦ (Matrix.blockDiagonal' f).submatrix _ _) (funext fun τ ↦ ?_)
  rcases T.mem_partitionBoxes_iff.mp τ.2 with hlev | ⟨hLeaf, _⟩
  · exact calU_eq_of_agreeAbove h (hlev.symm ▸ hj)
  · rw [B₁.calU_of_isLeaf hLeaf, B₂.calU_of_isLeaf hLeaf]
theorem calV_level_eq_of_agreeAbove (h : B₁.AgreeAbove B₂ ℓ) (hj : ℓ ≤ j) :
    B₁.calV_level j = B₂.calV_level j := calU_level_eq_of_agreeAbove h.swap hj
theorem incomingCore_eq_of_agreeAbove (h : B₁.AgreeAbove B₂ ℓ) (hj : ℓ ≤ j)
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) :
    B₁.incomingCore j A = B₂.incomingCore j A := by
  rw [B₁.incomingCore_def, B₂.incomingCore_def, calU_level_eq_of_agreeAbove h hj,
    calV_level_eq_of_agreeAbove h hj]
private lemma U_level_eq_of_agreeAbove (h : B₁.AgreeAbove B₂ ℓ) (hj : ℓ < j) :
    B₁.U_S_level j = B₂.U_S_level j ∧ B₁.U_R_level j = B₂.U_R_level j := by
  refine ⟨congrArg Matrix.blockDiagonal' (funext fun τ ↦ ?_),
    congrArg Matrix.blockDiagonal' (funext fun τ ↦ ?_)⟩
  · by_cases hm : τ.1 ∈ T.levelBoxes j
    · rw [B₁.boxSurvFactorU_of_mem hm, B₂.boxSurvFactorU_of_mem hm,
        (h τ.1 ((T.mem_levelBoxes_iff.mp hm).symm ▸ hj)).1]
    · rw [B₁.boxSurvFactorU_of_not_mem hm, B₂.boxSurvFactorU_of_not_mem hm]
  · ext i ⟨hm, r⟩
    change (if h : τ.1 ∈ T.levelBoxes j then
        (B₁.U_R τ.1).submatrix id (BoxResIdx.compressedEquiv h) else _) i ⟨hm, r⟩ =
      (if h : τ.1 ∈ T.levelBoxes j then
        (B₂.U_R τ.1).submatrix id (BoxResIdx.compressedEquiv h) else _) i ⟨hm, r⟩
    simp [hm, (h τ.1 ((T.mem_levelBoxes_iff.mp hm).symm ▸ hj)).2.1]
theorem calCompleted_level_eq_of_agreeAbove (h : B₁.AgreeAbove B₂ ℓ) (hj : ℓ < j) :
    B₁.calUS_level j = B₂.calUS_level j ∧ B₁.calUR_level j = B₂.calUR_level j ∧
      B₁.calVS_level j = B₂.calVS_level j ∧ B₁.calVR_level j = B₂.calVR_level j := by
  obtain ⟨hUS, hUR⟩ := U_level_eq_of_agreeAbove h hj
  obtain ⟨hVS, hVR⟩ := U_level_eq_of_agreeAbove h.swap hj
  have hU := calU_level_eq_of_agreeAbove h hj.le
  have hV := calU_level_eq_of_agreeAbove h.swap hj.le
  exact ⟨by rw [B₁.calUS_level_def, B₂.calUS_level_def, hU, hUS],
    by rw [B₁.calUR_level_def, B₂.calUR_level_def, hU, hUR],
    by rw [B₁.calVS_level_def, B₂.calVS_level_def, B₁.swap.calUS_level_def,
        B₂.swap.calUS_level_def, hV, hVS],
    by rw [B₁.calVR_level_def, B₂.calVR_level_def, B₁.swap.calUR_level_def,
        B₂.swap.calUR_level_def, hV, hVR]⟩
theorem levelOps_eq_of_agreeAbove (h : B₁.AgreeAbove B₂ ℓ) (hj : ℓ < j)
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜)
    (M_SR : Matrix (LevelSurvIdx T PhysIdx k j) (LevelResIdx T ResIdx j) 𝕜)
    (M_RS : Matrix (LevelResIdx T ResIdx j) (LevelSurvIdx T PhysIdx k j) 𝕜)
    (M_RR : Matrix (LevelResIdx T ResIdx j) (LevelResIdx T ResIdx j) 𝕜) :
    B₁.levelCore j A = B₂.levelCore j A ∧ B₁.levelApprox j A = B₂.levelApprox j A ∧
      B₁.levelDiff j A = B₂.levelDiff j A ∧
      B₁.levelZeroSSMatrix j M_SR M_RS M_RR = B₂.levelZeroSSMatrix j M_SR M_RS M_RR := by
  obtain ⟨hUS, hUR, hVS, hVR⟩ := calCompleted_level_eq_of_agreeAbove h hj
  obtain ⟨hUS', _, hVS', _⟩ := calCompleted_level_eq_of_agreeAbove h (Nat.lt_succ_of_lt hj)
  have hW : ∀ m, B₁.calUS_level m = B₂.calUS_level m → B₁.calVS_level m = B₂.calVS_level m →
      B₁.levelApprox m A = B₂.levelApprox m A := fun m h1 h2 ↦ by
    by_cases hm : m ≤ T.L
    · rw [B₁.levelApprox_of_le hm, B₂.levelApprox_of_le hm, B₁.levelCore_def, B₂.levelCore_def,
        h1, h2]
    · rw [B₁.levelApprox_of_gt (lt_of_not_ge hm), B₂.levelApprox_of_gt (lt_of_not_ge hm)]
  exact ⟨by rw [B₁.levelCore_def, B₂.levelCore_def, hUS, hVS], hW j hUS hVS,
    by rw [B₁.levelDiff_def, B₂.levelDiff_def, hW _ hUS' hVS', hW j hUS hVS],
    by rw [B₁.levelZeroSSMatrix_expand, B₂.levelZeroSSMatrix_expand, hUS, hUR, hVS, hVR]⟩
end AgreeLemmas
/-- Physical-coordinate contribution $\widetilde{\mathbf{D}}_\ell$ assembled at level `ℓ`. -/
def recoveredLevelContrib (B : NestedBases T PhysIdx k ResIdx 𝕜) (N : LevelNear T)
    (C : StoredH2Coeffs T N PhysIdx k ResIdx 𝕜) (ℓ : ℕ) :
    Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜 :=
  B.levelZeroSSMatrix ℓ (C.levelSR ℓ) (C.levelRS ℓ) (C.levelRR ℓ)
theorem recoveredLevelContrib_def (B : NestedBases T PhysIdx k ResIdx 𝕜) (N : LevelNear T)
    (C : StoredH2Coeffs T N PhysIdx k ResIdx 𝕜) (ℓ : ℕ) : B.recoveredLevelContrib N C ℓ =
      B.levelZeroSSMatrix ℓ (C.levelSR ℓ) (C.levelRS ℓ) (C.levelRR ℓ) := by rfl
/-- Physical-coordinate level recovery error $\mathbf{E}_\ell := \mathbf{D}_\ell -
\widetilde{\mathbf{D}}_\ell$. -/
def levelRecoveryErr (B : NestedBases T PhysIdx k ResIdx 𝕜) (N : LevelNear T)
    (C : StoredH2Coeffs T N PhysIdx k ResIdx 𝕜)
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) (ℓ : ℕ) :
    Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜 :=
  B.levelDiff ℓ A - B.recoveredLevelContrib N C ℓ
theorem levelRecoveryErr_def (B : NestedBases T PhysIdx k ResIdx 𝕜) (N : LevelNear T)
    (C : StoredH2Coeffs T N PhysIdx k ResIdx 𝕜)
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) (ℓ : ℕ) :
    B.levelRecoveryErr N C A ℓ = B.levelDiff ℓ A - B.recoveredLevelContrib N C ℓ := by rfl
theorem levelRecoveryErr_eq_of_agree {N : LevelNear T}
    {B₁ B₂ : NestedBases T PhysIdx k ResIdx 𝕜} {C₁ C₂ : StoredH2Coeffs T N PhysIdx k ResIdx 𝕜}
    {ℓ j : ℕ} (hB : B₁.AgreeAbove B₂ ℓ) (hj : ℓ < j) (hC : C₁.AgreeAtLevel C₂ j)
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) :
    B₁.levelRecoveryErr N C₁ A j = B₂.levelRecoveryErr N C₂ A j := by
  obtain ⟨hSR, hRS, hRR⟩ := StoredH2Coeffs.levelBlocks_eq_of_agreeAtLevel hC
  obtain ⟨_, _, hD, hZ⟩ := levelOps_eq_of_agreeAbove hB hj A (C₂.levelSR j) (C₂.levelRS j)
    (C₂.levelRR j)
  rw [levelRecoveryErr_def, levelRecoveryErr_def, recoveredLevelContrib_def,
    recoveredLevelContrib_def, hSR, hRS, hRR, hD, hZ]
theorem sub_assembledH2_eq (B : NestedBases T PhysIdx k ResIdx 𝕜) (N : LevelNear T)
    (C : StoredH2Coeffs T N PhysIdx k ResIdx 𝕜)
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) :
    A - B.assembledH2 N C =
      B.calUS_level N.ℓ₀ * (B.levelCore N.ℓ₀ A - C.C_term) * (B.calVS_level N.ℓ₀)ᴴ +
        ∑ ℓ ∈ Finset.Ico N.ℓ₀ (T.L + 1), B.levelRecoveryErr N C A ℓ := by
  conv_lhs => rw [B.multilevel_telescope (ℓ₀ := N.ℓ₀) (by have := N.ℓ₀_le; omega) A]
  rw [B.assembledH2_def, B.levelApprox_of_le N.ℓ₀_le]
  simp only [levelRecoveryErr_def, recoveredLevelContrib_def, Finset.sum_sub_distrib,
    Matrix.mul_sub, Matrix.sub_mul]; abel
end NestedBases

/-- Initial nested basis hierarchy before top-down processing, vacuously unitary above `T.L`. -/
def defaultNestedBases (T : AdaptiveTree Box) (PhysIdx : T.Leaf → Type*)
    [∀ lf, Fintype (PhysIdx lf)] [∀ lf, DecidableEq (PhysIdx lf)] (k : Box → ℕ)
    (𝕜 : Type*) [RCLike 𝕜] : NestedBases T PhysIdx k (CanonicalResIdx T PhysIdx k) 𝕜 :=
  let uS τ := if hk : k τ ≤ Fintype.card (InIdx T PhysIdx k τ) then
    topLeftSingularCols (0 : Matrix (InIdx T PhysIdx k τ) (Fin 0) 𝕜) (k τ) hk else 0
  let uR τ := if hk : k τ ≤ Fintype.card (InIdx T PhysIdx k τ) then
    complLeftSingularCols (0 : Matrix (InIdx T PhysIdx k τ) (Fin 0) 𝕜) (k τ) hk else 0
  ⟨uS, uR, uS, uR⟩
theorem isUnitaryComplete_defaultNestedBases_succ_L (T : AdaptiveTree Box)
    (PhysIdx : T.Leaf → Type*) [∀ lf, Fintype (PhysIdx lf)] [∀ lf, DecidableEq (PhysIdx lf)]
    (k : Box → ℕ) (𝕜 : Type*) [RCLike 𝕜] :
    (defaultNestedBases T PhysIdx k 𝕜).IsUnitaryComplete (T.L + 1) :=
  fun τ hτ ↦ absurd hτ (by have := T.lev_le τ; omega)
/-- Zero-initialized stored $\mathcal{H}^2$ coefficient blocks. -/
def zeroStoredH2Coeffs (T : AdaptiveTree Box) (N : LevelNear T) (PhysIdx : T.Leaf → Type*)
    [∀ lf, Fintype (PhysIdx lf)] [∀ lf, DecidableEq (PhysIdx lf)] (k : Box → ℕ)
    (ResIdx : Box → Type*) [∀ τ, Fintype (ResIdx τ)] [∀ τ, DecidableEq (ResIdx τ)]
    (𝕜 : Type*) [RCLike 𝕜] : StoredH2Coeffs T N PhysIdx k ResIdx 𝕜 :=
  ⟨fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0, 0⟩
/-- Output of updating a multilevel hierarchy `(B, C)` at a single level `ℓ`. -/
structure LevelStepOut (T : AdaptiveTree Box) (N : LevelNear T)
    (PhysIdx : T.Leaf → Type*) [∀ lf, Fintype (PhysIdx lf)] [∀ lf, DecidableEq (PhysIdx lf)]
    (k : Box → ℕ) (𝕜 : Type*) [RCLike 𝕜] where
  /-- Updated nested bases. -/
  bases : NestedBases T PhysIdx k (CanonicalResIdx T PhysIdx k) 𝕜
  /-- Updated stored $\mathcal{H}^2$ coefficient blocks. -/
  coeffs : StoredH2Coeffs T N PhysIdx k (CanonicalResIdx T PhysIdx k) 𝕜
/-- Runs `singleLevelRecovery` at level `ℓ` and writes recovered bases and blocks into `(B, C)`.
-/
def applySingleLevelStep {T : AdaptiveTree Box} {N : LevelNear T}
    {PhysIdx : T.Leaf → Type*} [∀ lf, Fintype (PhysIdx lf)] [∀ lf, DecidableEq (PhysIdx lf)]
    {k : Box → ℕ} (hRank : T.IsRankBounded N PhysIdx k) {ℓ : ℕ} (hℓ₀ : N.ℓ₀ ≤ ℓ) (hℓ : ℓ ≤ T.L)
    {κ 𝕜 : Type*} [Fintype κ] [DecidableEq κ] [RCLike 𝕜] (p : ℕ)
    (B : NestedBases T PhysIdx k (CanonicalResIdx T PhysIdx k) 𝕜)
    (C : StoredH2Coeffs T N PhysIdx k (CanonicalResIdx T PhysIdx k) 𝕜)
    (Y_in Z_in Ω_in Ψ_in : Matrix (LevelInIdx T PhysIdx k ℓ) κ 𝕜) :
    LevelStepOut T N PhysIdx k 𝕜 :=
  let P_ℓ := levelBoxPartition T N PhysIdx k hRank hℓ₀ hℓ
  let out := P_ℓ.singleLevelRecovery p Y_in Z_in Ω_in Ψ_in
  let eS := (levelSurvEquiv hRank hℓ₀ hℓ).symm; let eR := (levelComplEquiv hRank hℓ₀ hℓ).symm
  let bOf : ∀ {τ}, τ ∈ T.levelBoxes ℓ → T.partitionBoxes ℓ :=
    fun hτ ↦ ⟨_, T.levelBoxes_subset_partitionBoxes ℓ hτ⟩
  let cmpS {τ} (hτ : τ ∈ T.levelBoxes ℓ) i := eS ⟨bOf hτ, .compressed hτ i⟩
  let cmpR {τ} (hτ : τ ∈ T.levelBoxes ℓ) r := eR ⟨bOf hτ, .compressed hτ r⟩
  let lfS (lf : T.Leaf) (hlt : T.lev lf.1 < ℓ) ip :=
    eS ⟨⟨lf.1, T.mem_partitionBoxes_iff.mpr (Or.inr ⟨lf.2, hlt⟩)⟩,
      .uncompressed (by simp [hlt.ne]) (.leaf lf.2 ip)⟩
  ⟨⟨fun τ ↦ if hτ : τ ∈ T.levelBoxes ℓ then out.bases.U_S (bOf hτ) else B.U_S τ,
    fun τ ↦ if hτ : τ ∈ T.levelBoxes ℓ then
      (out.bases.U_R (bOf hτ)).submatrix id (levelBoxResEquiv hRank hℓ₀ hℓ (bOf hτ)).symm
      else B.U_R τ,
    fun τ ↦ if hτ : τ ∈ T.levelBoxes ℓ then out.bases.V_S (bOf hτ) else B.V_S τ,
    fun τ ↦ if hτ : τ ∈ T.levelBoxes ℓ then
      (out.bases.V_R (bOf hτ)).submatrix id (levelBoxResEquiv hRank hℓ₀ hℓ (bOf hτ)).symm
      else B.V_R τ⟩,
   ⟨fun ρ σ ↦ if h : ρ ∈ T.levelBoxes ℓ ∧ σ ∈ T.levelBoxes ℓ then
      Matrix.of fun i r ↦ out.M_SR (cmpS h.1 i) (cmpR h.2 r) else C.C_SR ρ σ,
    fun ρ σ ↦ if h : ρ ∈ T.levelBoxes ℓ ∧ σ ∈ T.levelBoxes ℓ then
      Matrix.of fun r j ↦ out.M_RS (cmpR h.1 r) (cmpS h.2 j) else C.C_RS ρ σ,
    fun ρ σ ↦ if h : ρ ∈ T.levelBoxes ℓ ∧ σ ∈ T.levelBoxes ℓ then
      Matrix.of fun r₁ r₂ ↦ out.M_RR (cmpR h.1 r₁) (cmpR h.2 r₂) else C.C_RR ρ σ,
    fun ρ lf ↦ if h : ρ ∈ T.levelBoxes ℓ ∧ T.lev lf.1 < ℓ then
      Matrix.of fun r ip ↦ out.M_RS (cmpR h.1 r) (lfS lf h.2 ip) else C.C_coarse ρ lf,
    fun lf σ ↦ if h : T.lev lf.1 < ℓ ∧ σ ∈ T.levelBoxes ℓ then
      Matrix.of fun ip r ↦ out.M_SR (lfS lf h.1 ip) (cmpR h.2 r) else C.C_fine lf σ,
    C.C_term⟩⟩

section StepProperties
variable {T : AdaptiveTree Box} {N : LevelNear T}
  {PhysIdx : T.Leaf → Type*} [∀ lf, Fintype (PhysIdx lf)] [∀ lf, DecidableEq (PhysIdx lf)]
  {k : Box → ℕ} (hRank : T.IsRankBounded N PhysIdx k) {ℓ : ℕ} (hℓ₀ : N.ℓ₀ ≤ ℓ) (hℓ : ℓ ≤ T.L)
  {κ 𝕜 : Type*} [Fintype κ] [DecidableEq κ] [RCLike 𝕜] (p : ℕ)
  (B : NestedBases T PhysIdx k (CanonicalResIdx T PhysIdx k) 𝕜)
  (C : StoredH2Coeffs T N PhysIdx k (CanonicalResIdx T PhysIdx k) 𝕜)
  (Y_in Z_in Ω_in Ψ_in : Matrix (LevelInIdx T PhysIdx k ℓ) κ 𝕜)
theorem applySingleLevelStep_agreeAbove :
    (applySingleLevelStep hRank hℓ₀ hℓ p B C Y_in Z_in Ω_in Ψ_in).bases.AgreeAbove B ℓ := by
  intro ν hν; have hnm : ν ∉ T.levelBoxes ℓ := by rw [T.mem_levelBoxes_iff]; omega
  simp only [applySingleLevelStep, hnm, ↓reduceDIte, and_self]
theorem applySingleLevelStep_agreeAtLevel_ne {j : ℕ} (hne : j ≠ ℓ) :
    (applySingleLevelStep hRank hℓ₀ hℓ p B C Y_in Z_in Ω_in Ψ_in).coeffs.AgreeAtLevel C j := by
  have hnm : ∀ x, T.lev x = j → x ∉ T.levelBoxes ℓ := fun _ hx ↦ by
    rw [T.mem_levelBoxes_iff]; omega
  exact ⟨fun ρ _ hρ _ ↦ by simp only [applySingleLevelStep, hnm ρ hρ, false_and, ↓reduceDIte,
      and_self],
    fun ρ _ hρ ↦ by simp only [applySingleLevelStep, hnm ρ hρ, false_and, ↓reduceDIte],
    fun _ σ hσ ↦ by simp only [applySingleLevelStep, hnm σ hσ, and_false, ↓reduceDIte]⟩
private lemma swap_applySingleLevelStep_bases :
    (applySingleLevelStep hRank hℓ₀ hℓ p B C Y_in Z_in Ω_in Ψ_in).bases.swap =
      (applySingleLevelStep hRank hℓ₀ hℓ p B.swap C Z_in Y_in Ψ_in Ω_in).bases := by
  let step := (applySingleLevelStep hRank hℓ₀ hℓ p B C Y_in Z_in Ω_in Ψ_in).bases
  change (⟨step.V_S, step.V_R, step.U_S, step.U_R⟩ : NestedBases _ _ _ _ _) = _
  simp only [step, applySingleLevelStep, BoxPartition.singleLevelRecovery_bases,
    BoxPartition.recoveredBases_U_S, BoxPartition.recoveredBases_U_R,
    BoxPartition.recoveredBases_V_S, BoxPartition.recoveredBases_V_R]; rfl
theorem isUnitaryComplete_applySingleLevelStep (hUnit : B.IsUnitaryComplete (ℓ + 1)) :
    (applySingleLevelStep hRank hℓ₀ hℓ p B C Y_in Z_in Ω_in Ψ_in).bases.IsUnitaryComplete ℓ := by
  intro τ hτ; let step := (applySingleLevelStep hRank hℓ₀ hℓ p B C Y_in Z_in Ω_in Ψ_in).bases
  change IsUnitaryMatrix (Matrix.fromCols (step.U_S τ) (step.U_R τ)) ∧
    IsUnitaryMatrix (Matrix.fromCols (step.V_S τ) (step.V_R τ))
  rcases eq_or_lt_of_le hτ with hlev | hgt
  · have hm : τ ∈ T.levelBoxes ℓ := T.mem_levelBoxes_iff.mpr hlev.symm
    let P_ℓ := levelBoxPartition T N PhysIdx k hRank hℓ₀ hℓ
    let b : T.partitionBoxes ℓ := ⟨τ, T.levelBoxes_subset_partitionBoxes ℓ hm⟩
    obtain ⟨hU, hV⟩ := (OneLevelBases.isUnitary_iff.mp
      (P_ℓ.isUnitary_recoveredBases p Y_in Z_in Ω_in Ψ_in)) b
      ((mem_levelBoxPartition_proc_iff hRank hℓ₀ hℓ b).mpr hm)
    have hfc : ∀ (S : Matrix (InIdx T PhysIdx k τ) (Fin (k τ)) 𝕜)
        (R : Matrix (InIdx T PhysIdx k τ) (P_ℓ.ResIdx b) 𝕜),
        Matrix.fromCols S (R.submatrix id (levelBoxResEquiv hRank hℓ₀ hℓ b).symm) =
          (Matrix.fromCols S R).submatrix (Equiv.refl _)
            (Equiv.sumCongr (Equiv.refl _) (levelBoxResEquiv hRank hℓ₀ hℓ b).symm) :=
      fun _ _ ↦ by ext _ (_ | _) <;> rfl
    simp only [step, applySingleLevelStep, hm, ↓reduceDIte,
      BoxPartition.singleLevelRecovery_bases]
    exact ⟨hfc _ _ ▸ hU.submatrix_equiv _ _, hfc _ _ ▸ hV.submatrix_equiv _ _⟩
  · have hnm : τ ∉ T.levelBoxes ℓ := by rw [T.mem_levelBoxes_iff]; omega
    have hprev : IsUnitaryMatrix (Matrix.fromCols (B.U_S τ) (B.U_R τ)) ∧
        IsUnitaryMatrix (Matrix.fromCols (B.V_S τ) (B.V_R τ)) := hUnit τ hgt
    simpa only [step, applySingleLevelStep, hnm, ↓reduceDIte] using hprev
theorem applySingleLevelStep_U_S_level :
    (applySingleLevelStep hRank hℓ₀ hℓ p B C Y_in Z_in Ω_in Ψ_in).bases.U_S_level ℓ =
      ((levelBoxPartition T N PhysIdx k hRank hℓ₀ hℓ).singleLevelRecovery p
        Y_in Z_in Ω_in Ψ_in).bases.U_S_global.submatrix id
        (levelSurvEquiv hRank hℓ₀ hℓ).symm := by
  let step := (applySingleLevelStep hRank hℓ₀ hℓ p B C Y_in Z_in Ω_in Ψ_in).bases
  ext ⟨b, i⟩ ⟨c, s⟩; rw [OneLevelBases.U_S_global_def, Matrix.submatrix_apply, id_eq]
  change Matrix.blockDiagonal' (fun τ : T.partitionBoxes ℓ ↦ step.boxSurvFactorU ℓ τ.1)
    ⟨b, i⟩ ⟨c, s⟩ = _
  by_cases hbc : b = c
  · subst hbc; dsimp only [levelSurvEquiv, Equiv.coe_fn_symm_mk]
    cases s with
    | compressed hm j =>
      rw [Matrix.blockDiagonal'_apply_eq, Matrix.blockDiagonal'_apply_eq,
        step.boxSurvFactorU_of_mem hm]
      dsimp only [Matrix.submatrix_apply, id_eq, BoxSurvIdx.compressedEquiv_apply, step,
        applySingleLevelStep]; simp only [hm, ↓reduceDIte]
      exact (OneLevelBases.U_S_box_compressed_apply _
        ((mem_levelBoxPartition_proc_iff hRank hℓ₀ hℓ b).mpr hm) i j).symm
    | uncompressed hnm _ =>
      rw [Matrix.blockDiagonal'_apply_eq, Matrix.blockDiagonal'_apply_eq,
        step.boxSurvFactorU_of_not_mem hnm, Matrix.submatrix_apply,
        OneLevelBases.U_S_box_uncompressed_apply]
      simp only [id_eq, BoxSurvIdx.uncompressedEquiv_apply, Matrix.one_apply]
      exact ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hbc,
      Matrix.blockDiagonal'_apply_ne _ _ _ (by cases s <;> exact hbc)]
theorem applySingleLevelStep_V_S_level :
    (applySingleLevelStep hRank hℓ₀ hℓ p B C Y_in Z_in Ω_in Ψ_in).bases.V_S_level ℓ =
      ((levelBoxPartition T N PhysIdx k hRank hℓ₀ hℓ).singleLevelRecovery p
        Y_in Z_in Ω_in Ψ_in).bases.V_S_global.submatrix id
        (levelSurvEquiv hRank hℓ₀ hℓ).symm := by
  change (applySingleLevelStep hRank hℓ₀ hℓ p B C Y_in Z_in Ω_in Ψ_in).bases.swap.U_S_level ℓ = _
  rw [swap_applySingleLevelStep_bases, applySingleLevelStep_U_S_level,
    BoxPartition.singleLevelRecovery_bases, BoxPartition.singleLevelRecovery_bases,
    ← BoxPartition.swap_recoveredBases, OneLevelBases.U_S_global_def,
    OneLevelBases.V_S_global_def]
  exact congrArg (Matrix.submatrix · id _)
    (congrArg Matrix.blockDiagonal' (funext fun τ ↦ OneLevelBases.swap_U_S_box _ τ))
theorem applySingleLevelStep_U_R_level :
    (applySingleLevelStep hRank hℓ₀ hℓ p B C Y_in Z_in Ω_in Ψ_in).bases.U_R_level ℓ =
      ((levelBoxPartition T N PhysIdx k hRank hℓ₀ hℓ).singleLevelRecovery p
        Y_in Z_in Ω_in Ψ_in).bases.U_R_global.submatrix id
        (levelComplEquiv hRank hℓ₀ hℓ).symm := by
  let step := (applySingleLevelStep hRank hℓ₀ hℓ p B C Y_in Z_in Ω_in Ψ_in).bases
  ext ⟨b, i⟩ ⟨c, ⟨hm, r⟩⟩; rw [OneLevelBases.U_R_global_def, Matrix.submatrix_apply, id_eq]
  change Matrix.blockDiagonal' (fun τ : T.partitionBoxes ℓ ↦ step.boxResFactorU ℓ τ.1)
    ⟨b, i⟩ ⟨c, ⟨hm, r⟩⟩ = _
  dsimp only [levelComplEquiv, Equiv.coe_fn_symm_mk]
  by_cases hbc : b = c
  · subst hbc; rw [Matrix.blockDiagonal'_apply_eq, Matrix.blockDiagonal'_apply_eq]
    change (if h : b.1 ∈ T.levelBoxes ℓ then
      (step.U_R b.1).submatrix id (BoxResIdx.compressedEquiv h) else _) i ⟨hm, r⟩ = _
    simp only [hm, ↓reduceDIte, Matrix.submatrix_apply, id_eq, BoxResIdx.compressedEquiv_apply,
      OneLevelBases.U_R_box_compressed_apply, step, applySingleLevelStep]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hbc, Matrix.blockDiagonal'_apply_ne _ _ _ hbc]
theorem applySingleLevelStep_V_R_level :
    (applySingleLevelStep hRank hℓ₀ hℓ p B C Y_in Z_in Ω_in Ψ_in).bases.V_R_level ℓ =
      ((levelBoxPartition T N PhysIdx k hRank hℓ₀ hℓ).singleLevelRecovery p
        Y_in Z_in Ω_in Ψ_in).bases.V_R_global.submatrix id
        (levelComplEquiv hRank hℓ₀ hℓ).symm := by
  change (applySingleLevelStep hRank hℓ₀ hℓ p B C Y_in Z_in Ω_in Ψ_in).bases.swap.U_R_level ℓ = _
  rw [swap_applySingleLevelStep_bases, applySingleLevelStep_U_R_level,
    BoxPartition.singleLevelRecovery_bases, BoxPartition.singleLevelRecovery_bases,
    ← BoxPartition.swap_recoveredBases, OneLevelBases.swap_U_R_global]
theorem applySingleLevelStep_levelBlocks :
    let step := applySingleLevelStep hRank hℓ₀ hℓ p B C Y_in Z_in Ω_in Ψ_in
    let out := (levelBoxPartition T N PhysIdx k hRank hℓ₀ hℓ).singleLevelRecovery p
      Y_in Z_in Ω_in Ψ_in
    let eS := (levelSurvEquiv hRank hℓ₀ hℓ).symm; let eR := (levelComplEquiv hRank hℓ₀ hℓ).symm
    step.coeffs.levelSR ℓ = out.M_SR.submatrix eS eR ∧
      step.coeffs.levelRS ℓ = out.M_RS.submatrix eR eS ∧
      step.coeffs.levelRR ℓ = out.M_RR.submatrix eR eR := by
  let P_ℓ := levelBoxPartition T N PhysIdx k hRank hℓ₀ hℓ
  have hSR := P_ℓ.isNearSupportedSR_recoveredSR p Y_in Z_in Ω_in Ψ_in
  have hRS := P_ℓ.isNearSupportedRS_recoveredRS p Y_in Z_in Ω_in Ψ_in
  have hRR := P_ℓ.isNearSupportedRR_recoveredRR p Y_in Z_in Ω_in Ψ_in
  refine ⟨?_, ?_, ?_⟩
  · ext ⟨⟨ρ, hρ⟩, s⟩ ⟨⟨σ, hσ⟩, ⟨hσm, r⟩⟩; have hσl := T.mem_levelBoxes_iff.mp hσm
    by_cases hnr : σ ∈ N.near ℓ ρ
    · cases s with
      | compressed hm _ => simp [applySingleLevelStep, hnr, T.mem_levelBoxes_iff.mp hm, hσl]
      | uncompressed hnm idx =>
        obtain ⟨hL, hlt⟩ := T.mem_sdiff_levelBoxes_iff.mp (Finset.mem_sdiff.mpr ⟨hρ, hnm⟩)
        cases idx with
        | leaf _ _ => simp [applySingleLevelStep, hnr, hlt, hσl]
        | child hn _ _ => exact (hn hL).elim
    · have hnb : (⟨σ, hσ⟩ : T.partitionBoxes ℓ) ∉
          P_ℓ.near ((levelSurvEquiv hRank hℓ₀ hℓ).symm ⟨⟨ρ, hρ⟩, s⟩).1 := by
        cases s <;> exact mt (mem_levelBoxPartition_near_iff hRank hℓ₀ hℓ _ _).mp hnr
      have h0 := (P_ℓ.isNearSupportedSR_iff.mp hSR _
        ((levelComplEquiv hRank hℓ₀ hℓ).symm ⟨⟨σ, hσ⟩, .compressed hσm r⟩) hnb).symm
      cases s <;> simp only [StoredH2Coeffs.levelSR_apply_compressed,
        StoredH2Coeffs.levelSR_apply_uncompressed, hnr, ↓reduceIte, Matrix.submatrix_apply,
        BoxPartition.singleLevelRecovery_M_SR] <;> exact h0
  · ext ⟨⟨ρ, hρ⟩, ⟨hρm, r⟩⟩ ⟨⟨σ, hσ⟩, s⟩; have hρl := T.mem_levelBoxes_iff.mp hρm
    by_cases hnr : σ ∈ N.near ℓ ρ
    · cases s with
      | compressed hm _ => simp [applySingleLevelStep, hnr, hρl, T.mem_levelBoxes_iff.mp hm]
      | uncompressed hnm idx =>
        obtain ⟨hL, hlt⟩ := T.mem_sdiff_levelBoxes_iff.mp (Finset.mem_sdiff.mpr ⟨hσ, hnm⟩)
        cases idx with
        | leaf _ _ => simp [applySingleLevelStep, hnr, hρl, hlt]
        | child hn _ _ => exact (hn hL).elim
    · have hnb : ((levelSurvEquiv hRank hℓ₀ hℓ).symm ⟨⟨σ, hσ⟩, s⟩).1 ∉ P_ℓ.near ⟨ρ, hρ⟩ := by
        cases s <;> exact mt (mem_levelBoxPartition_near_iff hRank hℓ₀ hℓ _ _).mp hnr
      have h0 := (P_ℓ.isNearSupportedRS_iff.mp hRS
        ((levelComplEquiv hRank hℓ₀ hℓ).symm ⟨⟨ρ, hρ⟩, .compressed hρm r⟩) _ hnb).symm
      cases s <;> simp only [StoredH2Coeffs.levelRS_apply_compressed,
        StoredH2Coeffs.levelRS_apply_uncompressed, hnr, ↓reduceIte, Matrix.submatrix_apply,
        BoxPartition.singleLevelRecovery_M_RS] <;> exact h0
  · ext ⟨⟨ρ, hρ⟩, ⟨hρm, r₁⟩⟩ ⟨⟨σ, hσ⟩, ⟨hσm, r₂⟩⟩
    by_cases hnr : σ ∈ N.near ℓ ρ
    · simp [applySingleLevelStep, hnr, T.mem_levelBoxes_iff.mp hρm, T.mem_levelBoxes_iff.mp hσm]
    · have h0 := (P_ℓ.isNearSupportedRR_iff.mp hRR
        ((levelComplEquiv hRank hℓ₀ hℓ).symm ⟨⟨ρ, hρ⟩, .compressed hρm r₁⟩)
        ((levelComplEquiv hRank hℓ₀ hℓ).symm ⟨⟨σ, hσ⟩, .compressed hσm r₂⟩)
        (mt (mem_levelBoxPartition_near_iff hRank hℓ₀ hℓ _ _).mp hnr)).symm
      simp only [StoredH2Coeffs.levelRR_apply, hnr, ↓reduceIte, Matrix.submatrix_apply,
        BoxPartition.singleLevelRecovery_M_RR]; exact h0
private lemma submatrix_mul_submatrix_conjTranspose {I J S S' R R' : Type*}
    [Fintype S] [Fintype S'] [Fintype R] [Fintype R']
    (X : Matrix I S 𝕜) (M : Matrix S R 𝕜) (Y : Matrix J R 𝕜) (e₁ : S ≃ S') (e₂ : R ≃ R') :
    X.submatrix id e₁.symm * M.submatrix e₁.symm e₂.symm * (Y.submatrix id e₂.symm)ᴴ =
      X * M * Yᴴ := by
  change X.submatrix (Equiv.refl I) e₁.symm * M.submatrix e₁.symm e₂.symm *
      Yᴴ.submatrix e₂.symm (Equiv.refl J) = _
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]; rfl
private lemma submatrix_mul_conjTranspose_self {I J K : Type*} [Fintype J] [Fintype K]
    (M : Matrix I J 𝕜) (e : K ≃ J) : M.submatrix id e * (M.submatrix id e)ᴴ = M * Mᴴ := by
  change M.submatrix (Equiv.refl I) e * Mᴴ.submatrix e (Equiv.refl I) = _
  rw [Matrix.submatrix_mul_equiv]; rfl
theorem applySingleLevelStep_recoveredLevelContrib :
    (applySingleLevelStep hRank hℓ₀ hℓ p B C Y_in Z_in Ω_in Ψ_in).bases.recoveredLevelContrib N
        (applySingleLevelStep hRank hℓ₀ hℓ p B C Y_in Z_in Ω_in Ψ_in).coeffs ℓ =
      let out := (levelBoxPartition T N PhysIdx k hRank hℓ₀ hℓ).singleLevelRecovery p
        Y_in Z_in Ω_in Ψ_in
      B.calU_level ℓ * out.bases.assemble 0 out.M_SR out.M_RS out.M_RR * (B.calV_level ℓ)ᴴ := by
  have hAg := applySingleLevelStep_agreeAbove hRank hℓ₀ hℓ p B C Y_in Z_in Ω_in Ψ_in
  have hU := calU_level_eq_of_agreeAbove hAg le_rfl
  have hV := calV_level_eq_of_agreeAbove hAg le_rfl
  have hUS := applySingleLevelStep_U_S_level hRank hℓ₀ hℓ p B C Y_in Z_in Ω_in Ψ_in
  have hVS := applySingleLevelStep_V_S_level hRank hℓ₀ hℓ p B C Y_in Z_in Ω_in Ψ_in
  have hUR := applySingleLevelStep_U_R_level hRank hℓ₀ hℓ p B C Y_in Z_in Ω_in Ψ_in
  have hVR := applySingleLevelStep_V_R_level hRank hℓ₀ hℓ p B C Y_in Z_in Ω_in Ψ_in
  obtain ⟨hSR, hRS, hRR⟩ :=
    applySingleLevelStep_levelBlocks hRank hℓ₀ hℓ p B C Y_in Z_in Ω_in Ψ_in
  generalize applySingleLevelStep hRank hℓ₀ hℓ p B C Y_in Z_in Ω_in Ψ_in = step at *
  generalize (levelBoxPartition T N PhysIdx k hRank hℓ₀ hℓ).singleLevelRecovery p
    Y_in Z_in Ω_in Ψ_in = out at *
  dsimp only; rw [recoveredLevelContrib_def, step.bases.levelZeroSSMatrix_expand,
    out.bases.assemble_eq_add, step.bases.calUS_level_def, step.bases.calUR_level_def,
    step.bases.calVS_level_def, step.bases.calVR_level_def, step.bases.swap.calUS_level_def,
    step.bases.swap.calUR_level_def, ← step.bases.calV_level_def, hU, hV]
  have h1 : step.bases.U_S_level ℓ * step.coeffs.levelSR ℓ * (step.bases.swap.U_R_level ℓ)ᴴ =
      out.bases.U_S_global * out.M_SR * (out.bases.V_R_global)ᴴ := by
    change step.bases.U_S_level ℓ * step.coeffs.levelSR ℓ * (step.bases.V_R_level ℓ)ᴴ = _
    rw [hUS, hSR, hVR, submatrix_mul_submatrix_conjTranspose]
  have h2 : step.bases.U_R_level ℓ * step.coeffs.levelRS ℓ * (step.bases.swap.U_S_level ℓ)ᴴ =
      out.bases.U_R_global * out.M_RS * (out.bases.V_S_global)ᴴ := by
    change step.bases.U_R_level ℓ * step.coeffs.levelRS ℓ * (step.bases.V_S_level ℓ)ᴴ = _
    rw [hUR, hRS, hVS, submatrix_mul_submatrix_conjTranspose]
  have h3 : step.bases.U_R_level ℓ * step.coeffs.levelRR ℓ * (step.bases.swap.U_R_level ℓ)ᴴ =
      out.bases.U_R_global * out.M_RR * (out.bases.V_R_global)ᴴ := by
    change step.bases.U_R_level ℓ * step.coeffs.levelRR ℓ * (step.bases.V_R_level ℓ)ᴴ = _
    rw [hUR, hRR, hVR, submatrix_mul_submatrix_conjTranspose]
  simp only [Matrix.mul_zero, Matrix.zero_mul, zero_add, Matrix.conjTranspose_mul, Matrix.mul_add,
    Matrix.add_mul, ← h1, ← h2, ← h3, Matrix.mul_assoc]
theorem applySingleLevelStep_levelRecoveryErr
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) :
    let P_ℓ := levelBoxPartition T N PhysIdx k hRank hℓ₀ hℓ
    let step := applySingleLevelStep hRank hℓ₀ hℓ p B C
      (B.incomingCore ℓ A * Ω_in) ((B.incomingCore ℓ A)ᴴ * Ψ_in) Ω_in Ψ_in
    step.bases.levelRecoveryErr N step.coeffs A ℓ = B.calU_level ℓ *
      (B.incomingCore ℓ A - P_ℓ.singleLevelCompletedApprox p (B.incomingCore ℓ A) Ω_in Ψ_in) *
      (B.calV_level ℓ)ᴴ := by
  dsimp only; rw [(levelBoxPartition T N PhysIdx k hRank hℓ₀ hℓ).singleLevelCompletedApprox_def]
  set Y₀ := B.incomingCore ℓ A * Ω_in; set Z₀ := (B.incomingCore ℓ A)ᴴ * Ψ_in
  have hAg := applySingleLevelStep_agreeAbove hRank hℓ₀ hℓ p B C Y₀ Z₀ Ω_in Ψ_in
  have hU := calU_level_eq_of_agreeAbove hAg le_rfl
  have hV := calV_level_eq_of_agreeAbove hAg le_rfl
  have hIn := incomingCore_eq_of_agreeAbove hAg le_rfl A
  have hUS := applySingleLevelStep_U_S_level hRank hℓ₀ hℓ p B C Y₀ Z₀ Ω_in Ψ_in
  have hVS := applySingleLevelStep_V_S_level hRank hℓ₀ hℓ p B C Y₀ Z₀ Ω_in Ψ_in
  have hRec := applySingleLevelStep_recoveredLevelContrib hRank hℓ₀ hℓ p B C Y₀ Z₀ Ω_in Ψ_in
  generalize applySingleLevelStep hRank hℓ₀ hℓ p B C Y₀ Z₀ Ω_in Ψ_in = step at *
  generalize (levelBoxPartition T N PhysIdx k hRank hℓ₀ hℓ).singleLevelRecovery p
    Y₀ Z₀ Ω_in Ψ_in = out at *
  dsimp only at hRec ⊢; let eS := (levelSurvEquiv hRank hℓ₀ hℓ).symm
  have hUS_c : step.bases.calUS_level ℓ =
      (B.calU_level ℓ * out.bases.U_S_global).submatrix id eS := by
    rw [step.bases.calUS_level_def, hU, hUS]; symm
    exact Matrix.submatrix_mul_equiv (B.calU_level ℓ) out.bases.U_S_global
      (Equiv.refl _) (Equiv.refl _) eS
  have hVS_c : step.bases.calVS_level ℓ =
      (B.calV_level ℓ * out.bases.V_S_global).submatrix id eS := by
    rw [step.bases.calVS_level_def, step.bases.swap.calUS_level_def, ← step.bases.calV_level_def,
      hV]; change B.calV_level ℓ * step.bases.V_S_level ℓ = _; rw [hVS]; symm
    exact Matrix.submatrix_mul_equiv (B.calV_level ℓ) out.bases.V_S_global
      (Equiv.refl _) (Equiv.refl _) eS
  have hW : step.bases.levelApprox ℓ A = B.calU_level ℓ *
      (out.bases.U_S_global * out.bases.C_SS (B.incomingCore ℓ A) * (out.bases.V_S_global)ᴴ) *
      (B.calV_level ℓ)ᴴ := by
    rw [step.bases.levelApprox_of_le hℓ, step.bases.levelCore_def, hUS_c, hVS_c,
      OneLevelBases.C_SS_def, B.incomingCore_def]
    calc _ = ((B.calU_level ℓ * out.bases.U_S_global).submatrix id eS *
            ((B.calU_level ℓ * out.bases.U_S_global).submatrix id eS)ᴴ) * A *
            ((B.calV_level ℓ * out.bases.V_S_global).submatrix id eS *
            ((B.calV_level ℓ * out.bases.V_S_global).submatrix id eS)ᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [submatrix_mul_conjTranspose_self, submatrix_mul_conjTranspose_self]
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [levelRecoveryErr_def, step.bases.levelDiff_def,
    step.bases.levelApprox_succ_eq_incoming hℓ A, hU, hV, hIn, hW, hRec,
    out.bases.assemble_eq_add, out.bases.assemble_eq_add]
  simp only [Matrix.mul_zero, Matrix.zero_mul, zero_add, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_add, Matrix.add_mul]; abel
theorem frobenius_norm_applySingleLevelStep_levelRecoveryErr
    (hUnit : B.IsUnitaryComplete (ℓ + 1))
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) :
    let P_ℓ := levelBoxPartition T N PhysIdx k hRank hℓ₀ hℓ
    let step := applySingleLevelStep hRank hℓ₀ hℓ p B C
      (B.incomingCore ℓ A * Ω_in) ((B.incomingCore ℓ A)ᴴ * Ψ_in) Ω_in Ψ_in
    ‖step.bases.levelRecoveryErr N step.coeffs A ℓ‖ =
      ‖B.incomingCore ℓ A - P_ℓ.singleLevelCompletedApprox p (B.incomingCore ℓ A) Ω_in Ψ_in‖ := by
  dsimp only; rw [applySingleLevelStep_levelRecoveryErr, B.calV_level_def,
    frobenius_norm_conj_of_orthonormalCols
      (B.isOrthonormalCols_calU_level hUnit.isOrthonormal le_rfl)
      (B.swap.isOrthonormalCols_calU_level hUnit.isOrthonormal.swap le_rfl)]
end StepProperties

/-- Borel measurability of `applySingleLevelStep` from measurability of the incoming hierarchy and
levelwise sketches. -/
theorem measurable_applySingleLevelStep {T : AdaptiveTree Box} {N : LevelNear T}
    {PhysIdx : T.Leaf → Type*} [∀ lf, Fintype (PhysIdx lf)] [∀ lf, DecidableEq (PhysIdx lf)]
    {k : Box → ℕ} (hRank : T.IsRankBounded N PhysIdx k) {ℓ : ℕ} (hℓ₀ : N.ℓ₀ ≤ ℓ) (hℓ : ℓ ≤ T.L)
    {X κ 𝕜 : Type*} [MeasurableSpace X] [Fintype κ] [DecidableEq κ] [RCLike 𝕜] (p : ℕ)
    {B : X → NestedBases T PhysIdx k (CanonicalResIdx T PhysIdx k) 𝕜}
    {C : X → StoredH2Coeffs T N PhysIdx k (CanonicalResIdx T PhysIdx k) 𝕜}
    {Y Z Ω Ψ : X → Matrix (LevelInIdx T PhysIdx k ℓ) κ 𝕜}
    (hUS : ∀ τ, Measurable fun x ↦ (B x).U_S τ) (hUR : ∀ τ, Measurable fun x ↦ (B x).U_R τ)
    (hVS : ∀ τ, Measurable fun x ↦ (B x).V_S τ) (hVR : ∀ τ, Measurable fun x ↦ (B x).V_R τ)
    (hSR : ∀ ρ σ, Measurable fun x ↦ (C x).C_SR ρ σ)
    (hRS : ∀ ρ σ, Measurable fun x ↦ (C x).C_RS ρ σ)
    (hRR : ∀ ρ σ, Measurable fun x ↦ (C x).C_RR ρ σ)
    (hCo : ∀ ρ lf, Measurable fun x ↦ (C x).C_coarse ρ lf)
    (hFi : ∀ lf σ, Measurable fun x ↦ (C x).C_fine lf σ)
    (hYm : Measurable Y) (hZm : Measurable Z) (hΩm : Measurable Ω) (hΨm : Measurable Ψ) :
    let st x := applySingleLevelStep hRank hℓ₀ hℓ p (B x) (C x) (Y x) (Z x) (Ω x) (Ψ x)
    (∀ τ, Measurable fun x ↦ (st x).bases.U_S τ) ∧
      (∀ τ, Measurable fun x ↦ (st x).bases.U_R τ) ∧
      (∀ τ, Measurable fun x ↦ (st x).bases.V_S τ) ∧
      (∀ τ, Measurable fun x ↦ (st x).bases.V_R τ) ∧
      (∀ ρ σ, Measurable fun x ↦ (st x).coeffs.C_SR ρ σ) ∧
      (∀ ρ σ, Measurable fun x ↦ (st x).coeffs.C_RS ρ σ) ∧
      (∀ ρ σ, Measurable fun x ↦ (st x).coeffs.C_RR ρ σ) ∧
      (∀ ρ lf, Measurable fun x ↦ (st x).coeffs.C_coarse ρ lf) ∧
      (∀ lf σ, Measurable fun x ↦ (st x).coeffs.C_fine lf σ) := by
  let P_ℓ := levelBoxPartition T N PhysIdx k hRank hℓ₀ hℓ
  obtain ⟨oUS, oUR, oVS, oVR, oSR, oRS, oRR⟩ :=
    P_ℓ.measurable_singleLevelRecovery p hYm hZm hΩm hΨm
  refine ⟨fun τ ↦ ?_, fun τ ↦ ?_, fun τ ↦ ?_, fun τ ↦ ?_, fun ρ σ ↦ ?_, fun ρ σ ↦ ?_,
    fun ρ σ ↦ ?_, fun ρ lf ↦ ?_, fun lf σ ↦ ?_⟩
  · by_cases hτ : τ ∈ T.levelBoxes ℓ <;> simp only [applySingleLevelStep, hτ, ↓reduceDIte]
    exacts [oUS _, hUS τ]
  · by_cases hτ : τ ∈ T.levelBoxes ℓ <;> simp only [applySingleLevelStep, hτ, ↓reduceDIte]
    · exact Measurable.of_eval_matrix _ fun i r ↦ by
        dsimp only [Matrix.submatrix_apply, id_eq]
        exact (Matrix.measurable_apply).comp (oUR _)
    · exact hUR τ
  · by_cases hτ : τ ∈ T.levelBoxes ℓ <;> simp only [applySingleLevelStep, hτ, ↓reduceDIte]
    exacts [oVS _, hVS τ]
  · by_cases hτ : τ ∈ T.levelBoxes ℓ <;> simp only [applySingleLevelStep, hτ, ↓reduceDIte]
    · exact Measurable.of_eval_matrix _ fun i r ↦ by
        dsimp only [Matrix.submatrix_apply, id_eq]
        exact (Matrix.measurable_apply).comp (oVR _)
    · exact hVR τ
  · by_cases h : ρ ∈ T.levelBoxes ℓ ∧ σ ∈ T.levelBoxes ℓ
    · simp only [applySingleLevelStep, h, and_self, ↓reduceDIte]
      exact Measurable.of_eval_matrix _ fun i r ↦ by
        dsimp only [Matrix.of_apply]; exact (Matrix.measurable_apply).comp oSR
    · simp only [applySingleLevelStep, h, ↓reduceDIte]; exact hSR ρ σ
  · by_cases h : ρ ∈ T.levelBoxes ℓ ∧ σ ∈ T.levelBoxes ℓ
    · simp only [applySingleLevelStep, h, and_self, ↓reduceDIte]
      exact Measurable.of_eval_matrix _ fun r j' ↦ by
        dsimp only [Matrix.of_apply]; exact (Matrix.measurable_apply).comp oRS
    · simp only [applySingleLevelStep, h, ↓reduceDIte]; exact hRS ρ σ
  · by_cases h : ρ ∈ T.levelBoxes ℓ ∧ σ ∈ T.levelBoxes ℓ
    · simp only [applySingleLevelStep, h, and_self, ↓reduceDIte]
      exact Measurable.of_eval_matrix _ fun r₁ r₂ ↦ by
        dsimp only [Matrix.of_apply]; exact (Matrix.measurable_apply).comp oRR
    · simp only [applySingleLevelStep, h, ↓reduceDIte]; exact hRR ρ σ
  · by_cases h : ρ ∈ T.levelBoxes ℓ ∧ T.lev lf.1 < ℓ
    · simp only [applySingleLevelStep, h, and_self, ↓reduceDIte]
      exact Measurable.of_eval_matrix _ fun r ip ↦ by
        dsimp only [Matrix.of_apply]; exact (Matrix.measurable_apply).comp oRS
    · simp only [applySingleLevelStep, h, ↓reduceDIte]; exact hCo ρ lf
  · by_cases h : T.lev lf.1 < ℓ ∧ σ ∈ T.levelBoxes ℓ
    · simp only [applySingleLevelStep, h, and_self, ↓reduceDIte]
      exact Measurable.of_eval_matrix _ fun ip r ↦ by
        dsimp only [Matrix.of_apply]; exact (Matrix.measurable_apply).comp oSR
    · simp only [applySingleLevelStep, h, ↓reduceDIte]; exact hFi lf σ
end LevelPartition

section CarriedMultilevel
variable {Box : Type*} [Fintype Box] [DecidableEq Box]
/-- Physical rows of a test or sketch matrix `Ω` restricted to descendant leaves of box `σ`. -/
def boxTestPhysBlock {T : AdaptiveTree Box} {PhysIdx : T.Leaf → Type*} {κ 𝕜 : Type*}
    (Ω : Matrix (T.TotalPhysIdx PhysIdx) κ 𝕜) (σ : Box) : Matrix (T.BoxPhysIdx PhysIdx σ) κ 𝕜 :=
  Ω.submatrix (T.boxPhysIncl σ) id
theorem boxTestPhysBlock_def {T : AdaptiveTree Box} {PhysIdx : T.Leaf → Type*} {κ 𝕜 : Type*}
    (Ω : Matrix (T.TotalPhysIdx PhysIdx) κ 𝕜) (σ : Box) :
    boxTestPhysBlock Ω σ = Ω.submatrix (T.boxPhysIncl σ) id := by rfl
@[simp, grind =] theorem boxTestPhysBlock_apply {T : AdaptiveTree Box} {PhysIdx : T.Leaf → Type*}
    {κ 𝕜 : Type*} (Ω : Matrix (T.TotalPhysIdx PhysIdx) κ 𝕜) (σ : Box)
    (q : T.BoxPhysIdx PhysIdx σ) (j : κ) :
    boxTestPhysBlock Ω σ q j = Ω (T.boxPhysIncl σ q) j := by rfl
section CarriedAlgebra
variable {T : AdaptiveTree Box} {N : LevelNear T}
  {PhysIdx : T.Leaf → Type*} [∀ lf, Fintype (PhysIdx lf)] [∀ lf, DecidableEq (PhysIdx lf)]
  {k : Box → ℕ} {ResIdx : Box → Type*} [∀ τ, Fintype (ResIdx τ)] [∀ τ, DecidableEq (ResIdx τ)]
  {κ 𝕜 : Type*} [RCLike 𝕜]
theorem conjTranspose_calU_level_mul_submatrix (B : NestedBases T PhysIdx k ResIdx 𝕜) (ℓ : ℕ)
    (M : Matrix (T.TotalPhysIdx PhysIdx) κ 𝕜) (b : T.partitionBoxes ℓ) :
    ((B.calU_level ℓ)ᴴ * M).submatrix (fun i ↦ ⟨b, i⟩) id =
      (B.calU b.1)ᴴ * boxTestPhysBlock M b.1 := by
  ext i j; simp only [NestedBases.calU_level_def, Matrix.submatrix_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, id_eq, boxTestPhysBlock_apply]
  rw [← (T.levelPhysEquiv PhysIdx ℓ).sum_comp, ← Finset.univ_sigma_univ, Finset.sum_sigma,
    Finset.sum_eq_single b]
  · simp
  · intro c _ hcb; exact Finset.sum_eq_zero fun _ _ ↦ by
      rw [Equiv.symm_apply_apply, Matrix.blockDiagonal'_apply_ne _ _ _ hcb, star_zero, zero_mul]
  · exact fun h ↦ (h (Finset.mem_univ b)).elim
theorem conjTranspose_calV_level_mul_submatrix (B : NestedBases T PhysIdx k ResIdx 𝕜) (ℓ : ℕ)
    (M : Matrix (T.TotalPhysIdx PhysIdx) κ 𝕜) (b : T.partitionBoxes ℓ) :
    ((B.calV_level ℓ)ᴴ * M).submatrix (fun i ↦ ⟨b, i⟩) id =
      (B.calV b.1)ᴴ * boxTestPhysBlock M b.1 :=
  conjTranspose_calU_level_mul_submatrix B.swap ℓ M b
/-- Forward carried neighbor-subtraction update `Y_S - C.levelSR ℓ * Ω_R`. -/
def carriedForwardSub (C : StoredH2Coeffs T N PhysIdx k ResIdx 𝕜) (ℓ : ℕ)
    (Y_S : Matrix (LevelSurvIdx T PhysIdx k ℓ) κ 𝕜)
    (Ω_R : Matrix (LevelResIdx T ResIdx ℓ) κ 𝕜) : Matrix (LevelSurvIdx T PhysIdx k ℓ) κ 𝕜 :=
  Y_S - C.levelSR ℓ * Ω_R
theorem carriedForwardSub_def (C : StoredH2Coeffs T N PhysIdx k ResIdx 𝕜) (ℓ : ℕ)
    (Y_S : Matrix (LevelSurvIdx T PhysIdx k ℓ) κ 𝕜)
    (Ω_R : Matrix (LevelResIdx T ResIdx ℓ) κ 𝕜) :
    carriedForwardSub C ℓ Y_S Ω_R = Y_S - C.levelSR ℓ * Ω_R := by rfl
/-- Adjoint carried neighbor-subtraction update `Z_S - (C.levelRS ℓ)ᴴ * Ψ_R`. -/
def carriedAdjointSub (C : StoredH2Coeffs T N PhysIdx k ResIdx 𝕜) (ℓ : ℕ)
    (Z_S : Matrix (LevelSurvIdx T PhysIdx k ℓ) κ 𝕜)
    (Ψ_R : Matrix (LevelResIdx T ResIdx ℓ) κ 𝕜) : Matrix (LevelSurvIdx T PhysIdx k ℓ) κ 𝕜 :=
  Z_S - (C.levelRS ℓ)ᴴ * Ψ_R
theorem carriedAdjointSub_def (C : StoredH2Coeffs T N PhysIdx k ResIdx 𝕜) (ℓ : ℕ)
    (Z_S : Matrix (LevelSurvIdx T PhysIdx k ℓ) κ 𝕜)
    (Ψ_R : Matrix (LevelResIdx T ResIdx ℓ) κ 𝕜) :
    carriedAdjointSub C ℓ Z_S Ψ_R = Z_S - (C.levelRS ℓ)ᴴ * Ψ_R := by rfl
theorem carriedForwardSub_boxBlock (C : StoredH2Coeffs T N PhysIdx k ResIdx 𝕜) (ℓ : ℕ)
    (Y_S : Matrix (LevelSurvIdx T PhysIdx k ℓ) κ 𝕜)
    (Ω_R : Matrix (LevelResIdx T ResIdx ℓ) κ 𝕜) (b : T.partitionBoxes ℓ) :
    (carriedForwardSub C ℓ Y_S Ω_R).submatrix (fun s ↦ ⟨b, s⟩) id =
      Y_S.submatrix (fun s ↦ ⟨b, s⟩) id -
        ∑ c ∈ Finset.univ.filter (fun c : T.partitionBoxes ℓ ↦ c.1 ∈ N.near ℓ b.1),
          (C.levelSR ℓ).submatrix (fun s ↦ ⟨b, s⟩) (fun r ↦ ⟨c, r⟩) *
            Ω_R.submatrix (fun r ↦ ⟨c, r⟩) id := by
  rcases b with ⟨ρ, hρ⟩; ext s j
  simp only [carriedForwardSub_def, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.sum_apply, id_eq, sub_right_inj]
  rw [← Finset.univ_sigma_univ, Finset.sum_sigma, ← Finset.sum_subset
    (Finset.filter_subset (fun c : T.partitionBoxes ℓ ↦ c.1 ∈ N.near ℓ ρ) _)]
  rintro ⟨σ, hσ⟩ _ hc; have hnr : σ ∉ N.near ℓ ρ := by simpa using hc
  refine Finset.sum_eq_zero fun ⟨_, _⟩ _ ↦ ?_; cases s <;> simp [hnr]
theorem carriedAdjointSub_boxBlock (C : StoredH2Coeffs T N PhysIdx k ResIdx 𝕜)
    {ℓ : ℕ} (hℓ₀ : N.ℓ₀ ≤ ℓ) (hℓ : ℓ ≤ T.L)
    (Z_S : Matrix (LevelSurvIdx T PhysIdx k ℓ) κ 𝕜)
    (Ψ_R : Matrix (LevelResIdx T ResIdx ℓ) κ 𝕜) (b : T.partitionBoxes ℓ) :
    (carriedAdjointSub C ℓ Z_S Ψ_R).submatrix (fun s ↦ ⟨b, s⟩) id =
      Z_S.submatrix (fun s ↦ ⟨b, s⟩) id -
        ∑ c ∈ Finset.univ.filter (fun c : T.partitionBoxes ℓ ↦ c.1 ∈ N.near ℓ b.1),
          ((C.levelRS ℓ).submatrix (fun r ↦ ⟨c, r⟩) (fun s ↦ ⟨b, s⟩))ᴴ *
            Ψ_R.submatrix (fun r ↦ ⟨c, r⟩) id := by
  rcases b with ⟨ρ, hρ⟩; ext s j
  simp only [carriedAdjointSub_def, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.sum_apply, id_eq, sub_right_inj]
  rw [← Finset.univ_sigma_univ, Finset.sum_sigma, ← Finset.sum_subset
    (Finset.filter_subset (fun c : T.partitionBoxes ℓ ↦ c.1 ∈ N.near ℓ ρ) _)]
  rintro ⟨σ, hσ⟩ _ hc; have hnr := mt (N.near_symm hℓ₀ hℓ hσ hρ).mp (by simpa using hc)
  refine Finset.sum_eq_zero fun ⟨_, _⟩ _ ↦ ?_; cases s <;> simp [hnr]
private lemma survSub_core_identity (B' : NestedBases T PhysIdx k ResIdx 𝕜) {m : ℕ}
    (hOrth : B'.IsOrthonormal m) (hm : m ≤ T.L)
    (A_op E_prev : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜)
    (Φ : Matrix (T.TotalPhysIdx PhysIdx) κ 𝕜)
    (M_SR : Matrix (LevelSurvIdx T PhysIdx k m) (LevelResIdx T ResIdx m) 𝕜)
    (M_RS : Matrix (LevelResIdx T ResIdx m) (LevelSurvIdx T PhysIdx k m) 𝕜)
    (M_RR : Matrix (LevelResIdx T ResIdx m) (LevelResIdx T ResIdx m) 𝕜) :
    let Φ_in := (B'.calV_level m)ᴴ * Φ
    let Φ_S := (B'.V_S_level m)ᴴ * Φ_in; let Φ_R := (B'.V_R_level m)ᴴ * Φ_in
    let W_in := B'.incomingCore m A_op * Φ_in + (B'.calU_level m)ᴴ * E_prev * Φ
    Φ_S = (B'.calVS_level m)ᴴ * Φ ∧
      (B'.U_S_level m)ᴴ * W_in - M_SR * Φ_R = B'.levelCore m A_op * Φ_S +
        (B'.calUS_level m)ᴴ *
          ((B'.levelDiff m A_op - B'.levelZeroSSMatrix m M_SR M_RS M_RR) + E_prev) * Φ := by
  intro Φ_in Φ_S Φ_R W_in
  have hΦS : Φ_S = (B'.calVS_level m)ᴴ * Φ := by
    simp only [Φ_S, Φ_in, B'.calVS_level_def, B'.swap.calUS_level_def, B'.calV_level_def,
      Matrix.conjTranspose_mul, Matrix.mul_assoc]; rfl
  have hΦR : Φ_R = (B'.calVR_level m)ᴴ * Φ := by
    simp only [Φ_R, Φ_in, B'.calVR_level_def, B'.swap.calUR_level_def, B'.calV_level_def,
      Matrix.conjTranspose_mul, Matrix.mul_assoc]; rfl
  obtain ⟨hUS_orth, hUS_UR, _⟩ := B'.calUS_UR_level_orthogonality hOrth le_rfl
  have hU_orth := B'.isOrthonormalCols_calU_level hOrth (Nat.le_succ m)
  have hW1 : (B'.calUS_level m)ᴴ * B'.levelApprox (m + 1) A_op * Φ =
      (B'.U_S_level m)ᴴ * (B'.incomingCore m A_op * Φ_in) := by
    rw [B'.levelApprox_succ_eq_incoming hm A_op, B'.calUS_level_def, Matrix.conjTranspose_mul]
    calc _ = (B'.U_S_level m)ᴴ * ((B'.calU_level m)ᴴ * B'.calU_level m) *
            B'.incomingCore m A_op * Φ_in := by simp only [Φ_in, Matrix.mul_assoc]
      _ = _ := by rw [isOrthonormalCols_iff.mp hU_orth, Matrix.mul_one, Matrix.mul_assoc]
  have hD : (B'.calUS_level m)ᴴ * B'.levelZeroSSMatrix m M_SR M_RS M_RR * Φ = M_SR * Φ_R := by
    rw [B'.levelZeroSSMatrix_expand, hΦR]
    simp only [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc]
    rw [isOrthonormalCols_iff.mp hUS_orth, hUS_UR]; simp [Matrix.mul_assoc]
  have hW0 : (B'.calUS_level m)ᴴ * B'.levelApprox m A_op * Φ = B'.levelCore m A_op * Φ_S := by
    rw [B'.levelApprox_of_le hm, hΦS, ← Matrix.mul_assoc (B'.calUS_level m)ᴴ,
      ← Matrix.mul_assoc (B'.calUS_level m)ᴴ, isOrthonormalCols_iff.mp hUS_orth, Matrix.one_mul,
      Matrix.mul_assoc]
  have hUc : (B'.U_S_level m)ᴴ * ((B'.calU_level m)ᴴ * E_prev * Φ) =
      (B'.calUS_level m)ᴴ * E_prev * Φ := by
    simp only [B'.calUS_level_def, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  exact ⟨hΦS, by
    simp only [W_in, B'.levelDiff_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub,
      Matrix.sub_mul, hW1, hD, hW0, hUc]; abel⟩
end CarriedAlgebra

/-- Incoming hierarchy factors and carried sketch/test arrays entering level `ℓ`. -/
structure CarriedLevelIn (T : AdaptiveTree Box) (N : LevelNear T)
    (PhysIdx : T.Leaf → Type*) [∀ lf, Fintype (PhysIdx lf)] [∀ lf, DecidableEq (PhysIdx lf)]
    (k : Box → ℕ) (ℓ : ℕ) (κ 𝕜 : Type*) [RCLike 𝕜] where
  /-- Current nested bases. -/
  bases : NestedBases T PhysIdx k (CanonicalResIdx T PhysIdx k) 𝕜
  /-- Current stored coefficient blocks. -/
  coeffs : StoredH2Coeffs T N PhysIdx k (CanonicalResIdx T PhysIdx k) 𝕜
  /-- Forward carried sketch entering level `ℓ`. -/
  Y_in : Matrix (LevelInIdx T PhysIdx k ℓ) κ 𝕜
  /-- Adjoint carried sketch entering level `ℓ`. -/
  Z_in : Matrix (LevelInIdx T PhysIdx k ℓ) κ 𝕜
  /-- Carried forward test matrix entering level `ℓ`. -/
  Ω_in : Matrix (LevelInIdx T PhysIdx k ℓ) κ 𝕜
  /-- Carried adjoint test matrix entering level `ℓ`. -/
  Ψ_in : Matrix (LevelInIdx T PhysIdx k ℓ) κ 𝕜
/-- Output of carried-sketch multilevel recovery. -/
structure CarriedHierarchyOut (T : AdaptiveTree Box) (N : LevelNear T)
    (PhysIdx : T.Leaf → Type*) [∀ lf, Fintype (PhysIdx lf)] [∀ lf, DecidableEq (PhysIdx lf)]
    (k : Box → ℕ) (κ 𝕜 : Type*) [RCLike 𝕜] where
  /-- Recovered nested bases. -/
  bases : NestedBases T PhysIdx k (CanonicalResIdx T PhysIdx k) 𝕜
  /-- Recovered stored $\mathcal{H}^2$ coefficient blocks. -/
  coeffs : StoredH2Coeffs T N PhysIdx k (CanonicalResIdx T PhysIdx k) 𝕜
  /-- Surviving forward sketch at level `N.ℓ₀`. -/
  Y_term : Matrix (LevelSurvIdx T PhysIdx k N.ℓ₀) κ 𝕜
  /-- Surviving adjoint sketch at level `N.ℓ₀`. -/
  Z_term : Matrix (LevelSurvIdx T PhysIdx k N.ℓ₀) κ 𝕜
  /-- Surviving forward test matrix at level `N.ℓ₀`. -/
  Ω_term : Matrix (LevelSurvIdx T PhysIdx k N.ℓ₀) κ 𝕜
  /-- Surviving adjoint test matrix at level `N.ℓ₀`. -/
  Ψ_term : Matrix (LevelSurvIdx T PhysIdx k N.ℓ₀) κ 𝕜
  /-- Reconstructed physical-coordinate $\mathcal{H}^2$ approximation. -/
  approx : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜

section CarriedRecursion
variable {T : AdaptiveTree Box} {N : LevelNear T}
  {PhysIdx : T.Leaf → Type*} [∀ lf, Fintype (PhysIdx lf)] [∀ lf, DecidableEq (PhysIdx lf)]
  {k : Box → ℕ} (hRank : T.IsRankBounded N PhysIdx k)
  {κ 𝕜 : Type*} [Fintype κ] [DecidableEq κ] [RCLike 𝕜]
/-- Processes level `ℓ + 1`, subtracts `SR`/`RS` contributions, and transports to level `ℓ`. -/
def carriedTransitionStep {ℓ : ℕ} (hℓ₀ : N.ℓ₀ ≤ ℓ + 1) (hℓ : ℓ + 1 ≤ T.L) (p : ℕ)
    (cur : CarriedLevelIn T N PhysIdx k (ℓ + 1) κ 𝕜) : CarriedLevelIn T N PhysIdx k ℓ κ 𝕜 :=
  let step := applySingleLevelStep hRank hℓ₀ hℓ p cur.bases cur.coeffs
    cur.Y_in cur.Z_in cur.Ω_in cur.Ψ_in
  let Y_S := carriedForwardSub step.coeffs (ℓ + 1) ((step.bases.U_S_level (ℓ + 1))ᴴ * cur.Y_in)
    ((step.bases.V_R_level (ℓ + 1))ᴴ * cur.Ω_in)
  let Z_S := carriedAdjointSub step.coeffs (ℓ + 1) ((step.bases.V_S_level (ℓ + 1))ᴴ * cur.Z_in)
    ((step.bases.U_R_level (ℓ + 1))ᴴ * cur.Ψ_in)
  let e := (survToNextInEquiv (T := T) (PhysIdx := PhysIdx) (k := k) (Nat.le_add_left 1 ℓ)).symm
  ⟨step.bases, step.coeffs, Y_S.submatrix e id, Z_S.submatrix e id,
    ((step.bases.V_S_level (ℓ + 1))ᴴ * cur.Ω_in).submatrix e id,
    ((step.bases.U_S_level (ℓ + 1))ᴴ * cur.Ψ_in).submatrix e id⟩
/-- Top-down carried recursion from `(Y₀, Z₀, Ω, Ψ)` down to incoming arrays at level `ℓ`. -/
def carriedLevelInFromSketches {ℓ : ℕ} (hℓ₀ : N.ℓ₀ ≤ ℓ) (hℓ : ℓ ≤ T.L) (p : ℕ)
    (Y₀ Z₀ Ω Ψ : Matrix (T.TotalPhysIdx PhysIdx) κ 𝕜) : CarriedLevelIn T N PhysIdx k ℓ κ 𝕜 :=
  if htop : ℓ = T.L then
    let B₀ := defaultNestedBases T PhysIdx k 𝕜
    ⟨B₀, zeroStoredH2Coeffs T N PhysIdx k (CanonicalResIdx T PhysIdx k) 𝕜,
      (B₀.calU_level ℓ)ᴴ * Y₀, (B₀.calV_level ℓ)ᴴ * Z₀,
      (B₀.calV_level ℓ)ᴴ * Ω, (B₀.calU_level ℓ)ᴴ * Ψ⟩
  else
    have hsucc : ℓ + 1 ≤ T.L := lt_of_le_of_ne hℓ htop
    carriedTransitionStep hRank (by omega) hsucc p
      (carriedLevelInFromSketches (by omega) hsucc p Y₀ Z₀ Ω Ψ)
termination_by T.L - ℓ
/-- Incoming carried arrays entering level `ℓ` when sampling `Y₀ := A * Ω` and `Z₀ := Aᴴ * Ψ`. -/
def carriedIncomingAt {ℓ : ℕ} (hℓ₀ : N.ℓ₀ ≤ ℓ) (hℓ : ℓ ≤ T.L) (p : ℕ)
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜)
    (Ω Ψ : Matrix (T.TotalPhysIdx PhysIdx) κ 𝕜) : CarriedLevelIn T N PhysIdx k ℓ κ 𝕜 :=
  carriedLevelInFromSketches hRank hℓ₀ hℓ p (A * Ω) (Aᴴ * Ψ) Ω Ψ
theorem carriedIncomingAt_def {ℓ : ℕ} (hℓ₀ : N.ℓ₀ ≤ ℓ) (hℓ : ℓ ≤ T.L) (p : ℕ)
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜)
    (Ω Ψ : Matrix (T.TotalPhysIdx PhysIdx) κ 𝕜) : carriedIncomingAt hRank hℓ₀ hℓ p A Ω Ψ =
      carriedLevelInFromSketches hRank hℓ₀ hℓ p (A * Ω) (Aᴴ * Ψ) Ω Ψ := by rfl
/-- Carried-sketch multilevel recovery from one-shot physical sketches `A * Ω` and `Aᴴ * Ψ`. -/
def carriedMultilevelRecovery (p : ℕ)
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜)
    (Ω Ψ : Matrix (T.TotalPhysIdx PhysIdx) κ 𝕜) : CarriedHierarchyOut T N PhysIdx k κ 𝕜 :=
  let finIn := carriedLevelInFromSketches hRank le_rfl N.ℓ₀_le p (A * Ω) (Aᴴ * Ψ) Ω Ψ
  let step₀ := applySingleLevelStep hRank le_rfl N.ℓ₀_le p finIn.bases finIn.coeffs
    finIn.Y_in finIn.Z_in finIn.Ω_in finIn.Ψ_in
  let Y_term := carriedForwardSub step₀.coeffs N.ℓ₀ ((step₀.bases.U_S_level N.ℓ₀)ᴴ * finIn.Y_in)
    ((step₀.bases.V_R_level N.ℓ₀)ᴴ * finIn.Ω_in)
  let Z_term := carriedAdjointSub step₀.coeffs N.ℓ₀ ((step₀.bases.V_S_level N.ℓ₀)ᴴ * finIn.Z_in)
    ((step₀.bases.U_R_level N.ℓ₀)ᴴ * finIn.Ψ_in)
  let Ω_term := (step₀.bases.V_S_level N.ℓ₀)ᴴ * finIn.Ω_in
  let Ψ_term := (step₀.bases.U_S_level N.ℓ₀)ᴴ * finIn.Ψ_in
  let C_car := { step₀.coeffs with C_term := Y_term * Ω_term.pinv }
  ⟨step₀.bases, C_car, Y_term, Z_term, Ω_term, Ψ_term, step₀.bases.assembledH2 N C_car⟩

section CarriedTheorems
variable (p : ℕ) (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜)
  (Ω Ψ : Matrix (T.TotalPhysIdx PhysIdx) κ 𝕜)
@[simp, grind =] theorem carriedMultilevelRecovery_C_term :
    (carriedMultilevelRecovery hRank p A Ω Ψ).coeffs.C_term =
      (carriedMultilevelRecovery hRank p A Ω Ψ).Y_term *
        (carriedMultilevelRecovery hRank p A Ω Ψ).Ω_term.pinv := by rfl
@[simp, grind =] theorem carriedMultilevelRecovery_approx :
    (carriedMultilevelRecovery hRank p A Ω Ψ).approx =
      (carriedMultilevelRecovery hRank p A Ω Ψ).bases.assembledH2 N
        (carriedMultilevelRecovery hRank p A Ω Ψ).coeffs := by rfl
private lemma carriedLevelInFromSketches_eq_top (Y₀ Z₀ : Matrix (T.TotalPhysIdx PhysIdx) κ 𝕜) :
    carriedLevelInFromSketches hRank N.ℓ₀_le le_rfl p Y₀ Z₀ Ω Ψ =
      let B₀ := defaultNestedBases T PhysIdx k 𝕜
      ⟨B₀, zeroStoredH2Coeffs T N PhysIdx k (CanonicalResIdx T PhysIdx k) 𝕜,
        (B₀.calU_level T.L)ᴴ * Y₀, (B₀.calV_level T.L)ᴴ * Z₀,
        (B₀.calV_level T.L)ᴴ * Ω, (B₀.calU_level T.L)ᴴ * Ψ⟩ := by
  rw [carriedLevelInFromSketches]; simp
private lemma carriedLevelInFromSketches_step {ℓ : ℕ} (hℓ₀ : N.ℓ₀ ≤ ℓ) (hℓ : ℓ + 1 ≤ T.L)
    (Y₀ Z₀ : Matrix (T.TotalPhysIdx PhysIdx) κ 𝕜) :
    carriedLevelInFromSketches hRank hℓ₀ (Nat.le_of_succ_le hℓ) p Y₀ Z₀ Ω Ψ =
      carriedTransitionStep hRank (by omega) hℓ p
        (carriedLevelInFromSketches hRank (by omega) hℓ p Y₀ Z₀ Ω Ψ) := by
  conv_lhs => rw [carriedLevelInFromSketches]
  simp [show ℓ ≠ T.L by omega]
theorem carriedIncomingAt_top_leafBlock (b : T.partitionBoxes T.L) :
    let hLeaf : T.IsLeaf b.1 := T.mem_leaves_iff.mp (T.partitionBoxes_L ▸ b.2)
    let init := carriedIncomingAt hRank N.ℓ₀_le le_rfl p A Ω Ψ
    let P_L := levelBoxPartition T N PhysIdx k hRank N.ℓ₀_le le_rfl
    let leafRow := fun idx ↦ (⟨⟨b.1, hLeaf⟩, inIdxLeafEquiv T PhysIdx k hLeaf idx⟩ :
      T.TotalPhysIdx PhysIdx)
    P_L.boxTestBlock init.Y_in b = (A * Ω).submatrix leafRow id ∧
      P_L.boxTestBlock init.Z_in b = (Aᴴ * Ψ).submatrix leafRow id ∧
      P_L.boxTestBlock init.Ω_in b = Ω.submatrix leafRow id ∧
      P_L.boxTestBlock init.Ψ_in b = Ψ.submatrix leafRow id := by
  intro hLeaf init P_L leafRow
  have hblk : ∀ (B' : NestedBases T PhysIdx k (CanonicalResIdx T PhysIdx k) 𝕜)
      (M : Matrix (T.TotalPhysIdx PhysIdx) κ 𝕜),
      P_L.boxTestBlock ((B'.calU_level T.L)ᴴ * M) b = M.submatrix leafRow id := fun B' M ↦ by
    rw [BoxPartition.boxTestBlock_def, conjTranspose_calU_level_mul_submatrix,
      B'.calU_of_isLeaf hLeaf]
    ext idx j; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
      Matrix.one_apply, id_eq, boxTestPhysBlock_apply]
    rw [← (T.leafBoxPhysEquiv PhysIdx ⟨b.1, hLeaf⟩).symm.sum_comp,
      Finset.sum_eq_single (inIdxLeafEquiv T PhysIdx k hLeaf idx)]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, star_one, one_mul]
      exact congrFun (congrArg M (T.boxPhysIncl_leafBoxPhysEquiv_symm PhysIdx ⟨b.1, hLeaf⟩ _)) j
    · intro x _ hx; simp [Equiv.apply_symm_apply, hx]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  change _ ∧ _ ∧ _ ∧ _
  rw [show init = carriedLevelInFromSketches hRank N.ℓ₀_le le_rfl p (A * Ω) (Aᴴ * Ψ) Ω Ψ from rfl,
    carriedLevelInFromSketches_eq_top]
  exact ⟨hblk _ _, hblk (defaultNestedBases T PhysIdx k 𝕜).swap _,
    hblk (defaultNestedBases T PhysIdx k 𝕜).swap _, hblk _ _⟩
private lemma isUnitaryComplete_carriedIncomingAt {ℓ : ℕ} (hℓ₀ : N.ℓ₀ ≤ ℓ) (hℓ : ℓ ≤ T.L) :
    (carriedIncomingAt hRank hℓ₀ hℓ p A Ω Ψ).bases.IsUnitaryComplete (ℓ + 1) := by
  induction hd : T.L - ℓ generalizing ℓ with
  | zero =>
    obtain rfl : ℓ = T.L := by omega
    rw [carriedIncomingAt_def, carriedLevelInFromSketches_eq_top]
    exact isUnitaryComplete_defaultNestedBases_succ_L T PhysIdx k 𝕜
  | succ _ ih =>
    have hsucc : ℓ + 1 ≤ T.L := by omega
    let cur := carriedIncomingAt hRank (by omega) hsucc p A Ω Ψ
    rw [carriedIncomingAt_def,
      carriedLevelInFromSketches_step hRank p Ω Ψ hℓ₀ hsucc (A * Ω) (Aᴴ * Ψ)]
    exact isUnitaryComplete_applySingleLevelStep hRank (by omega) hsucc p cur.bases cur.coeffs
      cur.Y_in cur.Z_in cur.Ω_in cur.Ψ_in (ih (by omega) hsucc (by omega))
theorem isUnitaryComplete_carriedBases :
    (carriedMultilevelRecovery hRank p A Ω Ψ).bases.IsUnitaryComplete N.ℓ₀ := by
  let finIn := carriedIncomingAt hRank le_rfl N.ℓ₀_le p A Ω Ψ
  exact isUnitaryComplete_applySingleLevelStep hRank le_rfl N.ℓ₀_le p finIn.bases finIn.coeffs
    finIn.Y_in finIn.Z_in finIn.Ω_in finIn.Ψ_in
    (isUnitaryComplete_carriedIncomingAt hRank p A Ω Ψ le_rfl N.ℓ₀_le)
private lemma carriedBases_agreeAbove_incoming {ℓ : ℕ} (hℓ₀ : N.ℓ₀ ≤ ℓ) (hℓ : ℓ ≤ T.L) :
    (carriedMultilevelRecovery hRank p A Ω Ψ).bases.AgreeAbove
      (carriedIncomingAt hRank hℓ₀ hℓ p A Ω Ψ).bases ℓ ∧
    ∀ j, ℓ < j → (carriedMultilevelRecovery hRank p A Ω Ψ).coeffs.AgreeAtLevel
      (carriedIncomingAt hRank hℓ₀ hℓ p A Ω Ψ).coeffs j := by
  induction hdiff : ℓ - N.ℓ₀ generalizing ℓ with
  | zero =>
    obtain rfl : ℓ = N.ℓ₀ := by omega
    let finIn := carriedIncomingAt hRank le_rfl N.ℓ₀_le p A Ω Ψ
    exact ⟨applySingleLevelStep_agreeAbove hRank le_rfl N.ℓ₀_le p finIn.bases finIn.coeffs
        finIn.Y_in finIn.Z_in finIn.Ω_in finIn.Ψ_in,
      fun _ hj ↦ applySingleLevelStep_agreeAtLevel_ne hRank le_rfl N.ℓ₀_le p
        finIn.bases finIn.coeffs finIn.Y_in finIn.Z_in finIn.Ω_in finIn.Ψ_in (by omega)⟩
  | succ _ ih =>
    obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
    have hm₀ : N.ℓ₀ ≤ m := by omega
    obtain ⟨hB_m, hC_m⟩ := ih hm₀ (Nat.le_of_succ_le hℓ) (by omega)
    let cur := carriedIncomingAt hRank hℓ₀ hℓ p A Ω Ψ
    have hstepEq : carriedIncomingAt hRank hm₀ (Nat.le_of_succ_le hℓ) p A Ω Ψ =
        carriedTransitionStep hRank hℓ₀ hℓ p cur :=
      carriedLevelInFromSketches_step hRank p Ω Ψ hm₀ hℓ (A * Ω) (Aᴴ * Ψ)
    refine ⟨(hB_m.mono (Nat.le_succ m)).trans ?_, fun j hj ↦ (hC_m j (by omega)).trans ?_⟩
    · rw [hstepEq]; exact applySingleLevelStep_agreeAbove hRank hℓ₀ hℓ p cur.bases cur.coeffs
        cur.Y_in cur.Z_in cur.Ω_in cur.Ψ_in
    · rw [hstepEq]; exact applySingleLevelStep_agreeAtLevel_ne hRank hℓ₀ hℓ p cur.bases cur.coeffs
        cur.Y_in cur.Z_in cur.Ω_in cur.Ψ_in (by omega)
private def IncomingInv {ℓ : ℕ} (cur : CarriedLevelIn T N PhysIdx k ℓ κ 𝕜) : Prop :=
  cur.Ω_in = (cur.bases.calV_level ℓ)ᴴ * Ω ∧ cur.Ψ_in = (cur.bases.calU_level ℓ)ᴴ * Ψ ∧
    cur.Y_in = cur.bases.incomingCore ℓ A * cur.Ω_in + (cur.bases.calU_level ℓ)ᴴ *
      (∑ j ∈ Finset.Ico (ℓ + 1) (T.L + 1), cur.bases.levelRecoveryErr N cur.coeffs A j) * Ω ∧
    cur.Z_in = (cur.bases.incomingCore ℓ A)ᴴ * cur.Ψ_in + (cur.bases.calV_level ℓ)ᴴ *
      (∑ j ∈ Finset.Ico (ℓ + 1) (T.L + 1), cur.bases.levelRecoveryErr N cur.coeffs A j)ᴴ * Ψ
private def SurvInv {m : ℕ}
    (B' : NestedBases T PhysIdx k (CanonicalResIdx T PhysIdx k) 𝕜)
    (C' : StoredH2Coeffs T N PhysIdx k (CanonicalResIdx T PhysIdx k) 𝕜)
    (Y_S Z_S Ω_S Ψ_S : Matrix (LevelSurvIdx T PhysIdx k m) κ 𝕜) : Prop :=
  Ω_S = (B'.calVS_level m)ᴴ * Ω ∧ Ψ_S = (B'.calUS_level m)ᴴ * Ψ ∧
    Y_S = B'.levelCore m A * Ω_S + (B'.calUS_level m)ᴴ *
      (∑ j ∈ Finset.Ico m (T.L + 1), B'.levelRecoveryErr N C' A j) * Ω ∧
    Z_S = (B'.levelCore m A)ᴴ * Ψ_S + (B'.calVS_level m)ᴴ *
      (∑ j ∈ Finset.Ico m (T.L + 1), B'.levelRecoveryErr N C' A j)ᴴ * Ψ
private lemma carriedSurvStep_invariant {m : ℕ} (hm₀ : N.ℓ₀ ≤ m) (hm : m ≤ T.L)
    (cur : CarriedLevelIn T N PhysIdx k m κ 𝕜) (hUnit : cur.bases.IsUnitaryComplete (m + 1))
    (hInv : IncomingInv A Ω Ψ cur) :
    let step := applySingleLevelStep hRank hm₀ hm p cur.bases cur.coeffs
      cur.Y_in cur.Z_in cur.Ω_in cur.Ψ_in
    SurvInv A Ω Ψ step.bases step.coeffs
      (carriedForwardSub step.coeffs m ((step.bases.U_S_level m)ᴴ * cur.Y_in)
        ((step.bases.V_R_level m)ᴴ * cur.Ω_in))
      (carriedAdjointSub step.coeffs m ((step.bases.V_S_level m)ᴴ * cur.Z_in)
        ((step.bases.U_R_level m)ᴴ * cur.Ψ_in))
      ((step.bases.V_S_level m)ᴴ * cur.Ω_in) ((step.bases.U_S_level m)ᴴ * cur.Ψ_in) := by
  obtain ⟨hΩ, hΨ, hY, hZ⟩ := hInv
  have hUnit' := isUnitaryComplete_applySingleLevelStep hRank hm₀ hm p
    cur.bases cur.coeffs cur.Y_in cur.Z_in cur.Ω_in cur.Ψ_in hUnit
  have hAg := applySingleLevelStep_agreeAbove hRank hm₀ hm p
    cur.bases cur.coeffs cur.Y_in cur.Z_in cur.Ω_in cur.Ψ_in
  have hAgC : ∀ j, m < j → StoredH2Coeffs.AgreeAtLevel (applySingleLevelStep hRank hm₀ hm p
      cur.bases cur.coeffs cur.Y_in cur.Z_in cur.Ω_in cur.Ψ_in).coeffs cur.coeffs j :=
    fun _ hj ↦ applySingleLevelStep_agreeAtLevel_ne hRank hm₀ hm p cur.bases cur.coeffs
      cur.Y_in cur.Z_in cur.Ω_in cur.Ψ_in (ne_of_gt hj)
  generalize applySingleLevelStep hRank hm₀ hm p
    cur.bases cur.coeffs cur.Y_in cur.Z_in cur.Ω_in cur.Ψ_in = step at *
  dsimp only [SurvInv]; have hUm := (calU_level_eq_of_agreeAbove hAg le_rfl).symm
  have hVm := (calV_level_eq_of_agreeAbove hAg le_rfl).symm
  have hInm := (incomingCore_eq_of_agreeAbove hAg le_rfl A).symm
  have hSumEq : ∑ j ∈ Finset.Ico (m + 1) (T.L + 1), cur.bases.levelRecoveryErr N cur.coeffs A j =
      ∑ j ∈ Finset.Ico (m + 1) (T.L + 1), step.bases.levelRecoveryErr N step.coeffs A j :=
    Finset.sum_congr rfl fun j hj ↦ (levelRecoveryErr_eq_of_agree hAg (Finset.mem_Ico.mp hj).1
      (hAgC j (Finset.mem_Ico.mp hj).1) A).symm
  have hSplit : ∑ j ∈ Finset.Ico m (T.L + 1), step.bases.levelRecoveryErr N step.coeffs A j =
      step.bases.levelRecoveryErr N step.coeffs A m +
        ∑ j ∈ Finset.Ico (m + 1) (T.L + 1), step.bases.levelRecoveryErr N step.coeffs A j := by
    rw [← Finset.sum_Ico_consecutive _ (Nat.le_succ m) (by omega), Nat.Ico_succ_singleton,
      Finset.sum_singleton]
  obtain ⟨hΩS, hYS_raw⟩ := survSub_core_identity step.bases hUnit'.isOrthonormal hm A
    (∑ j ∈ Finset.Ico (m + 1) (T.L + 1), step.bases.levelRecoveryErr N step.coeffs A j) Ω
    (step.coeffs.levelSR m) (step.coeffs.levelRS m) (step.coeffs.levelRR m)
  obtain ⟨hΨS, hZS_raw⟩ := survSub_core_identity step.bases.swap hUnit'.swap.isOrthonormal hm Aᴴ
    (∑ j ∈ Finset.Ico (m + 1) (T.L + 1), step.bases.levelRecoveryErr N step.coeffs A j)ᴴ Ψ
    (step.coeffs.levelRS m)ᴴ (step.coeffs.levelSR m)ᴴ (step.coeffs.levelRR m)ᴴ
  have hSwapDiff : step.bases.swap.levelDiff m Aᴴ = (step.bases.levelDiff m A)ᴴ := by
    have hW : ∀ n, step.bases.swap.levelApprox n Aᴴ = (step.bases.levelApprox n A)ᴴ := fun n ↦ by
      by_cases hn : n ≤ T.L
      · simp [hn, levelCore_def, calVS_level_def, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      · simp [lt_of_not_ge hn]
    simp [levelDiff_def, hW, Matrix.conjTranspose_sub]
  have hSwapZ : step.bases.swap.levelZeroSSMatrix m (step.coeffs.levelRS m)ᴴ
      (step.coeffs.levelSR m)ᴴ (step.coeffs.levelRR m)ᴴ =
      (step.bases.recoveredLevelContrib N step.coeffs m)ᴴ := by
    rw [recoveredLevelContrib_def, step.bases.swap.levelZeroSSMatrix_expand,
      step.bases.levelZeroSSMatrix_expand]
    simp only [calVS_level_def, calVR_level_def, NestedBases.swap_swap, Matrix.conjTranspose_add,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]; abel
  have hSwapIn : step.bases.swap.incomingCore m Aᴴ = (step.bases.incomingCore m A)ᴴ := by
    simp [incomingCore_def, calV_level_def, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hSwapCore : step.bases.swap.levelCore m Aᴴ = (step.bases.levelCore m A)ᴴ := by
    simp [levelCore_def, calVS_level_def, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  refine ⟨by rw [hΩ, hVm, hΩS], by rw [hΨ, hUm]; exact hΨS,
    by rw [carriedForwardSub_def, hY, hInm, hSumEq, hΩ, hVm, hUm, hYS_raw, hSplit]; rfl, ?_⟩
  rw [carriedAdjointSub_def, hZ, hInm, hSumEq, hΨ, hUm, hVm]
  have hs1 : step.bases.swap.V_S_level m = step.bases.U_S_level m := rfl
  have hs2 : step.bases.swap.V_R_level m = step.bases.U_R_level m := rfl
  have hs3 : step.bases.swap.calV_level m = step.bases.calU_level m := rfl
  have hs4 : step.bases.swap.U_S_level m = step.bases.V_S_level m := rfl
  rw [hs1, hs2, hs3, hs4] at hZS_raw
  simpa only [hSwapIn, hSwapCore, hSwapDiff, hSwapZ, ← step.bases.calV_level_def,
    ← step.bases.calVS_level_def, ← Matrix.conjTranspose_sub, ← Matrix.conjTranspose_add,
    ← levelRecoveryErr_def, ← hSplit, Matrix.mul_assoc] using hZS_raw
private lemma carriedIncomingAt_local_invariant {ℓ : ℕ} (hℓ₀ : N.ℓ₀ ≤ ℓ) (hℓ : ℓ ≤ T.L) :
    IncomingInv A Ω Ψ (carriedIncomingAt hRank hℓ₀ hℓ p A Ω Ψ) := by
  induction hd : T.L - ℓ generalizing ℓ with
  | zero =>
    obtain rfl : ℓ = T.L := by omega
    let B₀ := defaultNestedBases T PhysIdx k 𝕜
    have hcur := carriedLevelInFromSketches_eq_top hRank p Ω Ψ (A * Ω) (Aᴴ * Ψ)
    dsimp only [IncomingInv]; rw [carriedIncomingAt_def, hcur]; dsimp only
    refine ⟨rfl, rfl, ?_, ?_⟩
    · rw [NestedBases.incomingCore_def, NestedBases.calV_level_def]
      simp only [Finset.Ico_self, Finset.sum_empty, Matrix.mul_zero, Matrix.zero_mul, add_zero]
      calc (B₀.calU_level T.L)ᴴ * (A * Ω) = (B₀.calU_level T.L)ᴴ * A *
              (B₀.swap.calU_level T.L * (B₀.swap.calU_level T.L)ᴴ) * Ω := by
            rw [B₀.swap.isUnitaryMatrix_calU_level_L.2, Matrix.mul_one, Matrix.mul_assoc]
        _ = _ := by simp only [B₀, Matrix.mul_assoc]
    · rw [NestedBases.incomingCore_def]
      simp only [Finset.Ico_self, Finset.sum_empty, Matrix.conjTranspose_zero, Matrix.mul_zero,
        Matrix.zero_mul, add_zero, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc (B₀.calV_level T.L)ᴴ * (Aᴴ * Ψ) = (B₀.calV_level T.L)ᴴ * Aᴴ *
              (B₀.calU_level T.L * (B₀.calU_level T.L)ᴴ) * Ψ := by
            rw [B₀.isUnitaryMatrix_calU_level_L.2, Matrix.mul_one, Matrix.mul_assoc]
        _ = _ := by simp only [B₀, Matrix.mul_assoc]
  | succ _ ih =>
    have hsucc : ℓ + 1 ≤ T.L := by omega
    let prev := carriedIncomingAt hRank (by omega) hsucc p A Ω Ψ
    obtain ⟨hΩS, hΨS, hYS, hZS⟩ := carriedSurvStep_invariant hRank p A Ω Ψ (by omega) hsucc prev
      (isUnitaryComplete_carriedIncomingAt hRank p A Ω Ψ (by omega) hsucc)
      (ih (by omega) hsucc (by omega))
    have hstepEq : carriedIncomingAt hRank hℓ₀ hℓ p A Ω Ψ =
        carriedTransitionStep hRank (by omega) hsucc p prev :=
      carriedLevelInFromSketches_step hRank p Ω Ψ hℓ₀ hsucc (A * Ω) (Aᴴ * Ψ)
    dsimp only [IncomingInv]; rw [hstepEq]; dsimp only [carriedTransitionStep]
    generalize applySingleLevelStep hRank (by omega) hsucc p prev.bases prev.coeffs
      prev.Y_in prev.Z_in prev.Ω_in prev.Ψ_in = step at *
    let e := (survToNextInEquiv (T := T) (PhysIdx := PhysIdx) (k := k) (Nat.le_add_left 1 ℓ)).symm
    have hUe : step.bases.calU_level ℓ = (step.bases.calUS_level (ℓ + 1)).submatrix id e :=
      step.bases.calU_level_sub_one_eq_calUS_level (Nat.le_add_left 1 ℓ)
    have hVe : step.bases.calV_level ℓ = (step.bases.calVS_level (ℓ + 1)).submatrix id e :=
      step.bases.calV_level_sub_one_eq_calVS_level (Nat.le_add_left 1 ℓ)
    have hCore : step.bases.incomingCore ℓ A =
        (step.bases.levelCore (ℓ + 1) A).submatrix e e := by
      rw [step.bases.incomingCore_def, hUe, hVe, Matrix.conjTranspose_submatrix]; rfl
    have hsubU : ∀ M : Matrix (T.TotalPhysIdx PhysIdx) κ 𝕜,
        ((step.bases.calUS_level (ℓ + 1))ᴴ * M).submatrix e id =
          (step.bases.calU_level ℓ)ᴴ * M := fun _ ↦ by
      rw [hUe, Matrix.conjTranspose_submatrix]; rfl
    have hsubV : ∀ M : Matrix (T.TotalPhysIdx PhysIdx) κ 𝕜,
        ((step.bases.calVS_level (ℓ + 1))ᴴ * M).submatrix e id =
          (step.bases.calV_level ℓ)ᴴ * M := fun _ ↦ by
      rw [hVe, Matrix.conjTranspose_submatrix]; rfl
    refine ⟨by rw [hΩS, hsubV], by rw [hΨS, hsubU], ?_, ?_⟩
    · rw [hYS, Matrix.submatrix_add, Pi.add_apply, Pi.add_apply, hCore]; congr 1
      · exact (Matrix.submatrix_mul_equiv (step.bases.levelCore (ℓ + 1) A) _ e e
          (Equiv.refl κ)).symm
      · simpa only [Matrix.mul_assoc] using hsubU _
    · rw [hZS, Matrix.submatrix_add, Pi.add_apply, Pi.add_apply, hCore,
        Matrix.conjTranspose_submatrix]; congr 1
      · exact (Matrix.submatrix_mul_equiv (step.bases.levelCore (ℓ + 1) A)ᴴ _ e e
          (Equiv.refl κ)).symm
      · simpa only [Matrix.mul_assoc] using hsubV _
private lemma carriedErrSum_eq_of_incoming {ℓ : ℕ} (hℓ₀ : N.ℓ₀ ≤ ℓ) (hℓ : ℓ ≤ T.L) :
    ∑ j ∈ Finset.Ico (ℓ + 1) (T.L + 1),
        (carriedIncomingAt hRank hℓ₀ hℓ p A Ω Ψ).bases.levelRecoveryErr N
          (carriedIncomingAt hRank hℓ₀ hℓ p A Ω Ψ).coeffs A j =
      ∑ j ∈ Finset.Ico (ℓ + 1) (T.L + 1),
        (carriedMultilevelRecovery hRank p A Ω Ψ).bases.levelRecoveryErr N
          (carriedMultilevelRecovery hRank p A Ω Ψ).coeffs A j := by
  obtain ⟨hB, hC⟩ := carriedBases_agreeAbove_incoming hRank p A Ω Ψ hℓ₀ hℓ
  exact Finset.sum_congr rfl fun j hj ↦ (levelRecoveryErr_eq_of_agree hB (Finset.mem_Ico.mp hj).1
    (hC j (Finset.mem_Ico.mp hj).1) A).symm
theorem carriedIncomingAt_Ω_in {ℓ : ℕ} (hℓ₀ : N.ℓ₀ ≤ ℓ) (hℓ : ℓ ≤ T.L) :
    (carriedIncomingAt hRank hℓ₀ hℓ p A Ω Ψ).Ω_in =
      ((carriedMultilevelRecovery hRank p A Ω Ψ).bases.calV_level ℓ)ᴴ * Ω := by
  rw [(carriedIncomingAt_local_invariant hRank p A Ω Ψ hℓ₀ hℓ).1,
    calV_level_eq_of_agreeAbove (carriedBases_agreeAbove_incoming hRank p A Ω Ψ hℓ₀ hℓ).1 le_rfl]
theorem carriedIncomingAt_Ψ_in {ℓ : ℕ} (hℓ₀ : N.ℓ₀ ≤ ℓ) (hℓ : ℓ ≤ T.L) :
    (carriedIncomingAt hRank hℓ₀ hℓ p A Ω Ψ).Ψ_in =
      ((carriedMultilevelRecovery hRank p A Ω Ψ).bases.calU_level ℓ)ᴴ * Ψ := by
  rw [(carriedIncomingAt_local_invariant hRank p A Ω Ψ hℓ₀ hℓ).2.1,
    calU_level_eq_of_agreeAbove (carriedBases_agreeAbove_incoming hRank p A Ω Ψ hℓ₀ hℓ).1 le_rfl]
theorem carriedIncomingAt_Y_in {ℓ : ℕ} (hℓ₀ : N.ℓ₀ ≤ ℓ) (hℓ : ℓ ≤ T.L) :
    (carriedIncomingAt hRank hℓ₀ hℓ p A Ω Ψ).Y_in =
      (carriedMultilevelRecovery hRank p A Ω Ψ).bases.incomingCore ℓ A *
        (carriedIncomingAt hRank hℓ₀ hℓ p A Ω Ψ).Ω_in +
      ((carriedMultilevelRecovery hRank p A Ω Ψ).bases.calU_level ℓ)ᴴ *
        (∑ j ∈ Finset.Ico (ℓ + 1) (T.L + 1),
          (carriedMultilevelRecovery hRank p A Ω Ψ).bases.levelRecoveryErr N
            (carriedMultilevelRecovery hRank p A Ω Ψ).coeffs A j) * Ω := by
  have hB := (carriedBases_agreeAbove_incoming hRank p A Ω Ψ hℓ₀ hℓ).1
  rw [(carriedIncomingAt_local_invariant hRank p A Ω Ψ hℓ₀ hℓ).2.2.1,
    ← incomingCore_eq_of_agreeAbove hB le_rfl A, ← calU_level_eq_of_agreeAbove hB le_rfl,
    carriedErrSum_eq_of_incoming hRank p A Ω Ψ hℓ₀ hℓ]
theorem carriedIncomingAt_Z_in {ℓ : ℕ} (hℓ₀ : N.ℓ₀ ≤ ℓ) (hℓ : ℓ ≤ T.L) :
    (carriedIncomingAt hRank hℓ₀ hℓ p A Ω Ψ).Z_in =
      ((carriedMultilevelRecovery hRank p A Ω Ψ).bases.incomingCore ℓ A)ᴴ *
        (carriedIncomingAt hRank hℓ₀ hℓ p A Ω Ψ).Ψ_in +
      ((carriedMultilevelRecovery hRank p A Ω Ψ).bases.calV_level ℓ)ᴴ *
        (∑ j ∈ Finset.Ico (ℓ + 1) (T.L + 1),
          (carriedMultilevelRecovery hRank p A Ω Ψ).bases.levelRecoveryErr N
            (carriedMultilevelRecovery hRank p A Ω Ψ).coeffs A j)ᴴ * Ψ := by
  have hB := (carriedBases_agreeAbove_incoming hRank p A Ω Ψ hℓ₀ hℓ).1
  rw [(carriedIncomingAt_local_invariant hRank p A Ω Ψ hℓ₀ hℓ).2.2.2,
    ← incomingCore_eq_of_agreeAbove hB le_rfl A, ← calV_level_eq_of_agreeAbove hB le_rfl,
    carriedErrSum_eq_of_incoming hRank p A Ω Ψ hℓ₀ hℓ]
private lemma carriedMultilevelRecovery_term_invariants :
    let out := carriedMultilevelRecovery hRank p A Ω Ψ
    SurvInv A Ω Ψ out.bases out.coeffs out.Y_term out.Z_term out.Ω_term out.Ψ_term :=
  carriedSurvStep_invariant hRank p A Ω Ψ le_rfl N.ℓ₀_le _
    (isUnitaryComplete_carriedIncomingAt hRank p A Ω Ψ le_rfl N.ℓ₀_le)
    (carriedIncomingAt_local_invariant hRank p A Ω Ψ le_rfl N.ℓ₀_le)
theorem carriedMultilevelRecovery_Ω_term :
    (carriedMultilevelRecovery hRank p A Ω Ψ).Ω_term =
      ((carriedMultilevelRecovery hRank p A Ω Ψ).bases.calVS_level N.ℓ₀)ᴴ * Ω :=
  (carriedMultilevelRecovery_term_invariants hRank p A Ω Ψ).1
theorem carriedMultilevelRecovery_Ψ_term :
    (carriedMultilevelRecovery hRank p A Ω Ψ).Ψ_term =
      ((carriedMultilevelRecovery hRank p A Ω Ψ).bases.calUS_level N.ℓ₀)ᴴ * Ψ :=
  (carriedMultilevelRecovery_term_invariants hRank p A Ω Ψ).2.1
theorem carriedMultilevelRecovery_Y_term :
    (carriedMultilevelRecovery hRank p A Ω Ψ).Y_term =
      (carriedMultilevelRecovery hRank p A Ω Ψ).bases.levelCore N.ℓ₀ A *
        (carriedMultilevelRecovery hRank p A Ω Ψ).Ω_term +
      ((carriedMultilevelRecovery hRank p A Ω Ψ).bases.calUS_level N.ℓ₀)ᴴ *
        (∑ j ∈ Finset.Ico N.ℓ₀ (T.L + 1),
          (carriedMultilevelRecovery hRank p A Ω Ψ).bases.levelRecoveryErr N
            (carriedMultilevelRecovery hRank p A Ω Ψ).coeffs A j) * Ω :=
  (carriedMultilevelRecovery_term_invariants hRank p A Ω Ψ).2.2.1
theorem carriedMultilevelRecovery_Z_term :
    (carriedMultilevelRecovery hRank p A Ω Ψ).Z_term =
      ((carriedMultilevelRecovery hRank p A Ω Ψ).bases.levelCore N.ℓ₀ A)ᴴ *
        (carriedMultilevelRecovery hRank p A Ω Ψ).Ψ_term +
      ((carriedMultilevelRecovery hRank p A Ω Ψ).bases.calVS_level N.ℓ₀)ᴴ *
        (∑ j ∈ Finset.Ico N.ℓ₀ (T.L + 1),
          (carriedMultilevelRecovery hRank p A Ω Ψ).bases.levelRecoveryErr N
            (carriedMultilevelRecovery hRank p A Ω Ψ).coeffs A j)ᴴ * Ψ :=
  (carriedMultilevelRecovery_term_invariants hRank p A Ω Ψ).2.2.2
theorem carriedMultilevelRecovery_C_term_of_posDef
    (hPos : ((carriedMultilevelRecovery hRank p A Ω Ψ).Ω_term *
      (carriedMultilevelRecovery hRank p A Ω Ψ).Ω_termᴴ).PosDef) :
    (carriedMultilevelRecovery hRank p A Ω Ψ).coeffs.C_term =
      (carriedMultilevelRecovery hRank p A Ω Ψ).bases.levelCore N.ℓ₀ A +
      ((carriedMultilevelRecovery hRank p A Ω Ψ).bases.calUS_level N.ℓ₀)ᴴ *
        (∑ j ∈ Finset.Ico N.ℓ₀ (T.L + 1),
          (carriedMultilevelRecovery hRank p A Ω Ψ).bases.levelRecoveryErr N
            (carriedMultilevelRecovery hRank p A Ω Ψ).coeffs A j) *
        Ω * (carriedMultilevelRecovery hRank p A Ω Ψ).Ω_term.pinv := by
  rw [carriedMultilevelRecovery_C_term, carriedMultilevelRecovery_Y_term, Matrix.add_mul,
    Matrix.mul_assoc (_ : Matrix _ _ 𝕜) (carriedMultilevelRecovery hRank p A Ω Ψ).Ω_term,
    mul_pinv_eq_one_of_posDef hPos, Matrix.mul_one]
theorem carriedMultilevelRecovery_exact_of_sum_err_eq_zero
    (hPos : ((carriedMultilevelRecovery hRank p A Ω Ψ).Ω_term *
      (carriedMultilevelRecovery hRank p A Ω Ψ).Ω_termᴴ).PosDef)
    (hErr : ∑ j ∈ Finset.Ico N.ℓ₀ (T.L + 1),
      (carriedMultilevelRecovery hRank p A Ω Ψ).bases.levelRecoveryErr N
        (carriedMultilevelRecovery hRank p A Ω Ψ).coeffs A j = 0) :
    (carriedMultilevelRecovery hRank p A Ω Ψ).coeffs.C_term =
        (carriedMultilevelRecovery hRank p A Ω Ψ).bases.levelCore N.ℓ₀ A ∧
      (carriedMultilevelRecovery hRank p A Ω Ψ).approx = A := by
  have hC : (carriedMultilevelRecovery hRank p A Ω Ψ).coeffs.C_term =
      (carriedMultilevelRecovery hRank p A Ω Ψ).bases.levelCore N.ℓ₀ A := by
    rw [carriedMultilevelRecovery_C_term_of_posDef hRank p A Ω Ψ hPos, hErr]; simp
  refine ⟨hC, ?_⟩
  have hsub := (carriedMultilevelRecovery hRank p A Ω Ψ).bases.sub_assembledH2_eq N
    (carriedMultilevelRecovery hRank p A Ω Ψ).coeffs A
  rw [hC, sub_self, Matrix.mul_zero, Matrix.zero_mul, zero_add, hErr] at hsub
  rw [carriedMultilevelRecovery_approx, (sub_eq_zero.mp hsub).symm]
theorem carriedIncomingAt_boxTestBlock_Ω_in {ℓ : ℕ} (hℓ₀ : N.ℓ₀ ≤ ℓ) (hℓ : ℓ ≤ T.L)
    (b : T.partitionBoxes ℓ) :
    (levelBoxPartition T N PhysIdx k hRank hℓ₀ hℓ).boxTestBlock
      (carriedIncomingAt hRank hℓ₀ hℓ p A Ω Ψ).Ω_in b =
      ((carriedMultilevelRecovery hRank p A Ω Ψ).bases.calV b.1)ᴴ * boxTestPhysBlock Ω b.1 := by
  rw [BoxPartition.boxTestBlock_def, carriedIncomingAt_Ω_in,
    conjTranspose_calV_level_mul_submatrix]
theorem carriedIncomingAt_boxTestBlock_Ψ_in {ℓ : ℕ} (hℓ₀ : N.ℓ₀ ≤ ℓ) (hℓ : ℓ ≤ T.L)
    (b : T.partitionBoxes ℓ) :
    (levelBoxPartition T N PhysIdx k hRank hℓ₀ hℓ).boxTestBlock
      (carriedIncomingAt hRank hℓ₀ hℓ p A Ω Ψ).Ψ_in b =
      ((carriedMultilevelRecovery hRank p A Ω Ψ).bases.calU b.1)ᴴ * boxTestPhysBlock Ψ b.1 := by
  rw [BoxPartition.boxTestBlock_def, carriedIncomingAt_Ψ_in,
    conjTranspose_calU_level_mul_submatrix]
theorem carriedBases_calV_coisometry {ℓ : ℕ} (hℓ₀ : N.ℓ₀ ≤ ℓ) (b : T.partitionBoxes ℓ) :
    ((carriedMultilevelRecovery hRank p A Ω Ψ).bases.calV b.1)ᴴ *
        (((carriedMultilevelRecovery hRank p A Ω Ψ).bases.calV b.1)ᴴ)ᴴ = 1 ∧
      ((carriedMultilevelRecovery hRank p A Ω Ψ).bases.calU b.1)ᴴ *
        (((carriedMultilevelRecovery hRank p A Ω Ψ).bases.calU b.1)ᴴ)ᴴ = 1 := by
  let B_car := (carriedMultilevelRecovery hRank p A Ω Ψ).bases
  have hOrth := (isUnitaryComplete_carriedBases hRank p A Ω Ψ).isOrthonormal
  simp only [Matrix.conjTranspose_conjTranspose, ← isOrthonormalCols_iff]
  rcases T.mem_partitionBoxes_iff.mp b.2 with hlev | ⟨hLeaf, _⟩
  · exact ⟨B_car.isOrthonormalCols_calV hOrth (by omega),
      B_car.isOrthonormalCols_calU hOrth (by omega)⟩
  · exact ⟨(B_car.isUnitaryMatrix_calV_of_isLeaf hLeaf).isOrthonormalCols,
      (B_car.isUnitaryMatrix_calU_of_isLeaf hLeaf).isOrthonormalCols⟩
end CarriedTheorems
end CarriedRecursion
end CarriedMultilevel
end Papers.arxiv_2610_04574
