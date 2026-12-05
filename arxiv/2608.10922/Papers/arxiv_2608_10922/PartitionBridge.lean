module

/-
Source paper attribution (adapted work):
* Authors: Evagoras Stylianou, Holger Boche
* Title: Bounds for Pure Disjoint (r, δ)-Quantum Locally Recoverable Codes
* Source: arXiv:2608.10922 (v1), https://arxiv.org/abs/2608.10922
* Copyright: Copyright © 2026 Evagoras Stylianou, Holger Boche. Retained under CC BY 4.0.
* License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  https://creativecommons.org/licenses/by/4.0/
  Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
* Disclaimer of warranties: Provided "as-is" without warranty of any kind; see Section 5
  of the CC BY 4.0 legal code.
* Adaptation notice: This Lean 4 file is an AI-generated formalization adapted from the
  source preprint above.
* Non-endorsement: The authors and attribution parties do not endorse this adaptation.
-/

public import Papers.arxiv_2608_10922.Bounds

/-!
# Coordinate-Partition Bridge and Direct ONB Form of the Local KL Condition

This module bridges arbitrary disjoint recovery-set partitions on the flat $n$-qudit space
`Fin n → ZMod q` to `BlockCfg s N q` for `arXiv:2608.10922v1`, and provides the direct ONB form
of Theorem 1, under standard Lean axioms.

## Main declarations

* `local_kl_condition_onb`: direct ONB equivalence for Theorem 1.
* `exists_blockEquiv_of_disjoint_partition`: block equivalence `Fin s × Fin N ≃ Fin n` with
  `n = s * N` from any disjoint size-$N$ recovery-set family.
* `globalOpWeight`, `globalBasisOp`, `HasFlatGlobalDistanceAtLeast`: flat $n$-qudit basis
  operators and global minimum distance.
* `blockCfgOfPairEquiv`, `blockPullback`, `isCodeProjector_blockPullback_iff`,
  `hasGlobalDistanceAtLeast_blockPullback_iff`, `isDisjointQuantumLRC_blockPullback_iff`:
  transport of projectors, global distance, and operational disjoint $(r,\delta)$-qLRC structure.
* `pure_disjoint_singleton_bound_of_partition`, `lp_singleton_bound_of_partition`: flat-space
  Theorem 4 and Theorem 6.
-/

public section
noncomputable section

namespace Papers.arxiv_2608_10922

open Finset Matrix
open scoped ComplexOrder

/-! ### 1. Direct ONB Form of Theorem 1 (Local Knill–Laflamme Condition) -/

/-- Direct ONB form of **Theorem 1**: a CPTP error channel on block
$J_\ell$ is locally recoverable on $\mathcal{D}(P)$ iff there exist $C_{ab} \in \mathbb{C}$ with
$(W_\ell)^\dagger K_a^\dagger K_b W_\ell = C_{ab} \mathbb{I}_{a_\ell}$ for all $a, b \in A$. -/
theorem local_kl_condition_onb {s N q : ℕ} [NeZero q] {A : Type*} [Fintype A]
    {P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ}
    (hPHerm : P.IsHermitian) (hPidem : P * P = P) (hP : P.PosSemidef) (ℓ : Fin s)
    (K : A → Matrix (Fin N → ZMod q) (Fin N → ZMod q) ℂ) (hK : IsKrausFamily K) :
    (∃ (m : ℕ) (R : Fin m → Matrix (Fin N → ZMod q) (Fin N → ZMod q) ℂ),
        IsKrausFamily R ∧
        ∀ ρ ∈ CodeDensityStates P,
          krausApply (fun r ↦ subsystemLift ℓ (R r))
            (krausApply (fun a ↦ subsystemLift ℓ (K a)) ρ) = ρ) ↔
      (∃ C : A → A → ℂ,
        ∀ a b : A,
          (localSupportBasis hP ℓ)ᴴ * (K a)ᴴ * K b * localSupportBasis hP ℓ = C a b • 1) := by
  rw [local_kl_condition hPHerm hPidem hP ℓ K hK]
  exact exists_congr fun C ↦ local_kl_projector_iff_onb hP ℓ K C

/-! ### 2. Block Partition Equivalence from Disjoint Recovery Sets -/

/-- Any family of recovery sets $R : \mathrm{Fin}\; n \to \mathrm{Finset}\; (\mathrm{Fin}\; n)$
with $i \in R_i$, $|R_i| = N$, and pairwise disjointness or equality induces $s$ with $n = s N$
and `e : Fin s × Fin N ≃ Fin n` aligning each $R_{e(\ell, r')}$ with block $\ell$. -/
theorem exists_blockEquiv_of_disjoint_partition {n N : ℕ} (R : Fin n → Finset (Fin n))
    (hmem : ∀ i : Fin n, i ∈ R i) (hcard : ∀ i : Fin n, (R i).card = N)
    (hdisj : ∀ i j : Fin n, Disjoint (R i) (R j) ∨ R i = R j) :
    ∃ (s : ℕ), n = s * N ∧ ∃ e : Fin s × Fin N ≃ Fin n,
      ∀ ℓ r', R (e (ℓ, r')) = univ.image (fun x : Fin N ↦ e (ℓ, x)) := by
  classical
  let blocks : Finset (Finset (Fin n)) := univ.image R
  let s : ℕ := blocks.card
  let eBlocks : Fin s ≃ blocks := (blocks.equivFinOfCardEq rfl).symm
  have hcard_b (ℓ : Fin s) : (eBlocks ℓ).1.card = N := by
    obtain ⟨i, _, hi⟩ := mem_image.mp (eBlocks ℓ).2
    rw [← hi, hcard i]
  let eElem (ℓ : Fin s) : Fin N ≃ (eBlocks ℓ).1 :=
    ((eBlocks ℓ).1.equivFinOfCardEq (hcard_b ℓ)).symm
  have hReq (ℓ : Fin s) (i : Fin n) (hi : i ∈ (eBlocks ℓ).1) : R i = (eBlocks ℓ).1 := by
    obtain ⟨j, _, hj⟩ := mem_image.mp (eBlocks ℓ).2
    have hnd : ¬ Disjoint (R i) (R j) := Finset.not_disjoint_iff.mpr ⟨i, hmem i, hj.symm ▸ hi⟩
    exact (hdisj i j).resolve_left hnd |>.trans hj
  let blockOf : Fin n → Fin s := fun i ↦ eBlocks.symm ⟨R i, mem_image_of_mem R (mem_univ i)⟩
  have hblockOf_eq (i : Fin n) : (eBlocks (blockOf i)).1 = R i := by
    dsimp only [blockOf]; rw [Equiv.apply_symm_apply]
  let e : Fin s × Fin N ≃ Fin n :=
    { toFun := fun p ↦ (eElem p.1 p.2).1
      invFun := fun i ↦ (blockOf i, (eElem (blockOf i)).symm ⟨i, (hblockOf_eq i).symm ▸ hmem i⟩)
      left_inv := fun ⟨ℓ, r'⟩ ↦ by
        have hblk : blockOf (eElem ℓ r').1 = ℓ := by
          have hsub : (⟨R (eElem ℓ r').1, mem_image_of_mem R (mem_univ _)⟩ : blocks) =
              eBlocks ℓ := Subtype.ext (hReq ℓ _ (eElem ℓ r').2)
          dsimp only [blockOf]; rw [hsub, Equiv.symm_apply_apply]
        refine Prod.ext hblk ?_
        have hcast : ∀ (ℓ' : Fin s) (h : ℓ = ℓ') (hmem' : (eElem ℓ r').1 ∈ (eBlocks ℓ').1),
            (eElem ℓ').symm ⟨(eElem ℓ r').1, hmem'⟩ = r' := by
          rintro _ rfl hmem'
          exact (congrArg (eElem ℓ).symm (Subtype.ext rfl)).trans (Equiv.symm_apply_apply _ _)
        exact hcast (blockOf (eElem ℓ r').1) hblk.symm _
      right_inv := fun i ↦ congrArg Subtype.val (Equiv.apply_symm_apply (eElem (blockOf i)) _) }
  have hn : n = s * N := by
    simpa [Fintype.card_prod, Fintype.card_fin] using (Fintype.card_congr e).symm
  refine ⟨s, hn, e, fun ℓ r' ↦ ?_⟩
  rw [hReq ℓ (e (ℓ, r')) (eElem ℓ r').2]
  ext y
  simp only [mem_image, mem_univ, true_and]
  exact ⟨fun hy ↦ ⟨(eElem ℓ).symm ⟨y, hy⟩, congrArg Subtype.val (Equiv.apply_symm_apply _ _)⟩,
    fun ⟨x, hx⟩ ↦ hx ▸ (eElem ℓ x).2⟩

/-! ### 3. Flat $n$-Qudit Weyl–Heisenberg Operators and Block Pullback -/

/-- Hamming weight of a flat $n$-qudit Weyl–Heisenberg operator index. -/
def globalOpWeight {n q : ℕ} (u : Fin n → ZMod q × ZMod q) : ℕ :=
  (univ.filter (fun i : Fin n ↦ u i ≠ 0)).card

/-- Definitional expansion of `globalOpWeight`. -/
theorem globalOpWeight_def {n q : ℕ} (u : Fin n → ZMod q × ZMod q) :
    globalOpWeight u = (univ.filter (fun i : Fin n ↦ u i ≠ 0)).card := by rfl

/-- Flat $n$-qudit Weyl–Heisenberg basis operator $\bigotimes_{i=1}^n E_{u_i}$. -/
def globalBasisOp {n q : ℕ} [NeZero q] (u : Fin n → ZMod q × ZMod q) :
    Matrix (Fin n → ZMod q) (Fin n → ZMod q) ℂ :=
  piKronecker (fun i ↦ quditBasisOp (u i))

/-- Definitional expansion of `globalBasisOp`. -/
theorem globalBasisOp_def {n q : ℕ} [NeZero q] (u : Fin n → ZMod q × ZMod q) :
    globalBasisOp u = piKronecker (fun i ↦ quditBasisOp (u i)) := by rfl

/-- Global minimum distance condition $d$ on a flat $n$-qudit code projector $P$. -/
def HasFlatGlobalDistanceAtLeast {n q : ℕ} [NeZero q]
    (P : Matrix (Fin n → ZMod q) (Fin n → ZMod q) ℂ) (d : ℕ) : Prop :=
  ∀ u : Fin n → ZMod q × ZMod q, globalOpWeight u < d → IsDetectable P (globalBasisOp u)

/-- Definitional characterization of `HasFlatGlobalDistanceAtLeast`. -/
theorem hasFlatGlobalDistanceAtLeast_def {n q : ℕ} [NeZero q]
    (P : Matrix (Fin n → ZMod q) (Fin n → ZMod q) ℂ) (d : ℕ) :
    HasFlatGlobalDistanceAtLeast P d ↔
      ∀ u : Fin n → ZMod q × ZMod q, globalOpWeight u < d → IsDetectable P (globalBasisOp u) := by
  rfl

/-- Configuration equivalence `BlockCfg s N q ≃ (Fin n → ZMod q)` induced by `e`. -/
def blockCfgOfPairEquiv {n s N q : ℕ} (e : Fin s × Fin N ≃ Fin n) :
    BlockCfg s N q ≃ (Fin n → ZMod q) where
  toFun σ k := σ (e.symm k).1 (e.symm k).2
  invFun τ ℓ r := τ (e (ℓ, r))
  left_inv σ := by funext ℓ r; simp
  right_inv τ := by funext k; exact congrArg τ (Equiv.apply_symm_apply e k)

/-- Definitional characterization of `blockCfgOfPairEquiv`. -/
theorem blockCfgOfPairEquiv_def {n s N q : ℕ} (e : Fin s × Fin N ≃ Fin n) :
    (blockCfgOfPairEquiv (q := q) e : BlockCfg s N q → (Fin n → ZMod q)) =
      fun σ k ↦ σ (e.symm k).1 (e.symm k).2 := by rfl

/-- Forward evaluation of `blockCfgOfPairEquiv`. -/
@[simp]
theorem blockCfgOfPairEquiv_apply {n s N q : ℕ} (e : Fin s × Fin N ≃ Fin n)
    (σ : BlockCfg s N q) (k : Fin n) :
    blockCfgOfPairEquiv e σ k = σ (e.symm k).1 (e.symm k).2 := by rfl

/-- Inverse evaluation of `blockCfgOfPairEquiv`. -/
@[simp]
theorem blockCfgOfPairEquiv_symm_apply {n s N q : ℕ} (e : Fin s × Fin N ≃ Fin n)
    (τ : Fin n → ZMod q) (ℓ : Fin s) (r : Fin N) :
    (blockCfgOfPairEquiv e).symm τ ℓ r = τ (e (ℓ, r)) := by rfl

/-- Pullback of a flat $n$-qudit operator $P$ along `blockCfgOfPairEquiv e`. -/
def blockPullback {n s N q : ℕ} (e : Fin s × Fin N ≃ Fin n)
    (P : Matrix (Fin n → ZMod q) (Fin n → ZMod q) ℂ) :
    Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ :=
  P.submatrix (blockCfgOfPairEquiv e) (blockCfgOfPairEquiv e)

/-- Definitional expansion of `blockPullback`. -/
theorem blockPullback_def {n s N q : ℕ} (e : Fin s × Fin N ≃ Fin n)
    (P : Matrix (Fin n → ZMod q) (Fin n → ZMod q) ℂ) :
    blockPullback e P = P.submatrix (blockCfgOfPairEquiv e) (blockCfgOfPairEquiv e) := by rfl

/-! ### 4. Transport of Projectors, Global Distance, and Disjoint qLRC Structure -/

private lemma submatrix_equiv_eq_iff {α β : Type*} (ψ : α ≃ β) (A B : Matrix β β ℂ) :
    A.submatrix ψ ψ = B.submatrix ψ ψ ↔ A = B :=
  ⟨fun h ↦ by simpa [submatrix_submatrix] using congrArg (fun M ↦ M.submatrix ψ.symm ψ.symm) h,
    fun h ↦ by rw [h]⟩

private lemma isHermitian_submatrix_equiv_iff' {α β : Type*} (ψ : α ≃ β) (A : Matrix β β ℂ) :
    (A.submatrix ψ ψ).IsHermitian ↔ A.IsHermitian :=
  ⟨fun h ↦ by
      ext x y; simpa [conjTranspose_apply] using congrFun (congrFun h.eq (ψ.symm x)) (ψ.symm y),
    fun h ↦ by ext x y; simpa [conjTranspose_apply] using congrFun (congrFun h.eq (ψ x)) (ψ y)⟩

private lemma trace_submatrix_equiv' {α β : Type*} [Fintype α] [Fintype β]
    (ψ : α ≃ β) (A : Matrix β β ℂ) : (A.submatrix ψ ψ).trace = A.trace := by
  simp only [trace, diag_apply, submatrix_apply]
  exact Fintype.sum_equiv ψ _ _ fun _ ↦ rfl

private lemma posSemidef_submatrix_equiv_iff' {α β : Type*} (ψ : α ≃ β) (A : Matrix β β ℂ) :
    (A.submatrix ψ ψ).PosSemidef ↔ A.PosSemidef :=
  ⟨fun h ↦ by simpa [submatrix_submatrix] using h.submatrix ψ.symm, fun h ↦ h.submatrix ψ⟩

private lemma mem_codeDensityStates_submatrix_equiv_iff {α β : Type*} [Fintype α] [Fintype β]
    (ψ : α ≃ β) (P : Matrix β β ℂ) (ρ : Matrix α α ℂ) :
    ρ ∈ CodeDensityStates (P.submatrix ψ ψ) ↔
      ρ.submatrix ψ.symm ψ.symm ∈ CodeDensityStates P := by
  have hρ : ρ = (ρ.submatrix ψ.symm ψ.symm).submatrix ψ ψ := by ext x y; simp
  have hconj :
      P.submatrix ψ ψ * ρ * P.submatrix ψ ψ = ρ ↔
        P * ρ.submatrix ψ.symm ψ.symm * P = ρ.submatrix ψ.symm ψ.symm := by
    conv_lhs => rw [hρ]
    rw [Matrix.submatrix_mul_equiv P _ ψ ψ ψ, Matrix.submatrix_mul_equiv _ P ψ ψ ψ,
      submatrix_equiv_eq_iff]
  simp only [mem_codeDensityStates_iff, (posSemidef_submatrix_equiv_iff' ψ.symm ρ).symm,
    (trace_submatrix_equiv' ψ.symm ρ).symm]
  exact and_congr Iff.rfl (and_congr Iff.rfl hconj)

/-- Pulling back along `blockCfgOfPairEquiv e` preserves `IsCodeProjector`. -/
theorem isCodeProjector_blockPullback_iff {n s N q K : ℕ} [NeZero q]
    (e : Fin s × Fin N ≃ Fin n) (P : Matrix (Fin n → ZMod q) (Fin n → ZMod q) ℂ) :
    IsCodeProjector (blockPullback e P) K ↔ IsCodeProjector P K := by
  let ψ := blockCfgOfPairEquiv (q := q) e
  have hmul : blockPullback e P * blockPullback e P = blockPullback e P ↔ P * P = P := by
    rw [blockPullback_def, Matrix.submatrix_mul_equiv P P ψ ψ ψ, submatrix_equiv_eq_iff]
  simp only [isCodeProjector_def, blockPullback_def, isHermitian_submatrix_equiv_iff',
    trace_submatrix_equiv']
  exact and_congr Iff.rfl (and_congr hmul Iff.rfl)

private lemma isDetectable_submatrix_equiv_iff {α β : Type*} [Fintype α] [Fintype β]
    (ψ : α ≃ β) (P E : Matrix β β ℂ) :
    IsDetectable (P.submatrix ψ ψ) (E.submatrix ψ ψ) ↔ IsDetectable P E := by
  simp only [isDetectable_def]
  refine exists_congr fun c ↦ ?_
  rw [Matrix.submatrix_mul_equiv P E ψ ψ ψ, Matrix.submatrix_mul_equiv (P * E) P ψ ψ ψ]
  exact submatrix_equiv_eq_iff ψ (P * E * P) (c • P)

private lemma globalBasisOp_submatrix_blockCfgOfPairEquiv {n s N q : ℕ} [NeZero q]
    (e : Fin s × Fin N ≃ Fin n) (u : Fin s → Fin N → ZMod q × ZMod q) :
    (globalBasisOp (fun k ↦ u (e.symm k).1 (e.symm k).2)).submatrix
        (blockCfgOfPairEquiv e) (blockCfgOfPairEquiv e) =
      errorBasisOp u := by
  ext σ τ
  simp only [submatrix_apply, globalBasisOp_def, errorBasisOp_def, blockBasisOp_def,
    piKronecker_apply, blockCfgOfPairEquiv_apply]
  rw [Fintype.prod_equiv e.symm _ (fun p ↦ quditBasisOp (u p.1 p.2) (σ p.1 p.2) (τ p.1 p.2))
    (fun _ ↦ rfl), Fintype.prod_prod_type]

private lemma globalOpWeight_eq_errorTotalWeight {n s N q : ℕ}
    (e : Fin s × Fin N ≃ Fin n) (u : Fin s → Fin N → ZMod q × ZMod q) :
    globalOpWeight (fun k ↦ u (e.symm k).1 (e.symm k).2) = errorTotalWeight u := by
  classical
  simp only [globalOpWeight_def, errorTotalWeight_def, blockOpWeight_def, blockOpSupport_def,
    Finset.card_filter]
  rw [Fintype.sum_equiv e.symm _ (fun p ↦ if u p.1 p.2 ≠ 0 then 1 else 0) (fun _ ↦ rfl),
    Fintype.sum_prod_type]

/-- Pulling back along `blockCfgOfPairEquiv e` preserves global minimum distance:
`HasGlobalDistanceAtLeast (blockPullback e P) d ↔ HasFlatGlobalDistanceAtLeast P d`. -/
theorem hasGlobalDistanceAtLeast_blockPullback_iff {n s N q d : ℕ} [NeZero q]
    (e : Fin s × Fin N ≃ Fin n) (P : Matrix (Fin n → ZMod q) (Fin n → ZMod q) ℂ) :
    HasGlobalDistanceAtLeast (blockPullback e P) d ↔ HasFlatGlobalDistanceAtLeast P d := by
  rw [hasGlobalDistanceAtLeast_def, hasFlatGlobalDistanceAtLeast_def]
  refine ⟨fun h u hu ↦ ?_, fun h u hu ↦ ?_⟩
  · let uB : Fin s → Fin N → ZMod q × ZMod q := fun ℓ r ↦ u (e (ℓ, r))
    have hu_eq : (fun k ↦ uB (e.symm k).1 (e.symm k).2) = u := by funext k; simp [uB]
    have hdet := h uB (by rwa [← globalOpWeight_eq_errorTotalWeight e uB, hu_eq])
    rwa [blockPullback_def, ← globalBasisOp_submatrix_blockCfgOfPairEquiv e uB, hu_eq,
      isDetectable_submatrix_equiv_iff] at hdet
  · have hdet := h (fun k ↦ u (e.symm k).1 (e.symm k).2)
      (by rwa [globalOpWeight_eq_errorTotalWeight e u])
    rw [blockPullback_def, ← globalBasisOp_submatrix_blockCfgOfPairEquiv e u,
      isDetectable_submatrix_equiv_iff]
    exact hdet

private def subsetEquivOfMapEq {α β : Type*}
    (φ : α ≃ β) {J : Finset α} {I : Finset β} (hI : I = J.map φ.toEmbedding) : J ≃ I where
  toFun j := ⟨φ j.1, hI ▸ mem_map.mpr ⟨j.1, j.2, rfl⟩⟩
  invFun i := ⟨φ.symm i.1, by
    have hi : i.1 ∈ J.map φ.toEmbedding := hI ▸ i.2
    rcases mem_map.mp hi with ⟨j, hj, hEq⟩
    simpa [← hEq] using hj⟩
  left_inv j := Subtype.ext (Equiv.symm_apply_apply φ j.1)
  right_inv i := Subtype.ext (Equiv.apply_symm_apply φ i.1)

private lemma subsetLift_submatrix_arrowCongr {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {q : ℕ} (φ : α ≃ β) {J : Finset α} {I : Finset β}
    (hI : I = J.map φ.toEmbedding) (M : Matrix (I → ZMod q) (I → ZMod q) ℂ) :
    (subsetLift I M).submatrix
        (Equiv.arrowCongr φ (Equiv.refl (ZMod q)))
        (Equiv.arrowCongr φ (Equiv.refl (ZMod q))) =
      subsetLift J
        (M.submatrix
          (Equiv.arrowCongr (subsetEquivOfMapEq φ hI) (Equiv.refl (ZMod q)))
          (Equiv.arrowCongr (subsetEquivOfMapEq φ hI) (Equiv.refl (ZMod q)))) := by
  ext σ τ
  simp only [submatrix_apply, subsetLift_apply, Equiv.arrowCongr_apply]
  have hiff : (∀ k ∉ I, σ (φ.symm k) = τ (φ.symm k)) ↔ (∀ j ∉ J, σ j = τ j) := by
    subst hI
    refine ⟨fun h j hj ↦ ?_, fun h k hk ↦ ?_⟩
    · have hnot : φ j ∉ J.map φ.toEmbedding := fun hm ↦ by
        rcases mem_map.mp hm with ⟨j', hj', hEq⟩
        exact hj ((φ.injective hEq) ▸ hj')
      simpa using h (φ j) hnot
    · exact h (φ.symm k) fun hm ↦ hk (mem_map.mpr ⟨φ.symm k, hm, Equiv.apply_symm_apply φ k⟩)
  split_ifs with h1 h2 h2
  · rfl
  · exact (h2 (hiff.mp h1)).elim
  · exact (h1 (hiff.mpr h2)).elim
  · rfl

private lemma isQuantumLRC_of_coordEquiv {m n q : ℕ} [NeZero q] (r δ : ℕ)
    (φ : Fin m ≃ Fin n)
    {P : Matrix (Fin n → ZMod q) (Fin n → ZMod q) ℂ}
    {R : Fin n → Finset (Fin n)} {R' : Fin m → Finset (Fin m)}
    (hR : ∀ i : Fin m, R (φ i) = (R' i).map φ.toEmbedding)
    (hLRC : IsQuantumLRC r δ P R) :
    IsQuantumLRC r δ
      (P.submatrix (Equiv.arrowCongr φ (Equiv.refl (ZMod q)))
        (Equiv.arrowCongr φ (Equiv.refl (ZMod q)))) R' := by
  let Ψ : (Fin m → ZMod q) ≃ (Fin n → ZMod q) := Equiv.arrowCongr φ (Equiv.refl (ZMod q))
  rw [isQuantumLRC_def] at hLRC ⊢
  refine ⟨fun i ↦ ?_, fun i J hJsub hJcard ↦ ?_⟩
  · have hi := hLRC.1 (φ i)
    rw [hR i, mem_map_equiv, card_map] at hi
    simpa using hi
  · let I : Finset (Fin n) := J.map φ.toEmbedding
    have hIsub : I ⊆ R (φ i) := by rw [hR i]; exact map_subset_map.mpr hJsub
    obtain ⟨m', Rec, hRec_kraus, hRec_fix⟩ := hLRC.2 (φ i) I hIsub (by simpa [I] using hJcard)
    let ΨR := Equiv.arrowCongr (subsetEquivOfMapEq φ (hR i)) (Equiv.refl (ZMod q))
    let ΨJ := Equiv.arrowCongr (subsetEquivOfMapEq φ (rfl : I = J.map φ.toEmbedding))
      (Equiv.refl (ZMod q))
    let Rec' : Fin m' → Matrix (R' i → ZMod q) (R' i → ZMod q) ℂ :=
      fun a ↦ (Rec a).submatrix ΨR ΨR
    refine ⟨m', Rec', (isKrausFamily_submatrix_equiv ΨR.symm Rec).mpr hRec_kraus,
      fun m₀ K' hK'_kraus ρ' hρ' ↦ ?_⟩
    let K : Fin m₀ → Matrix (I → ZMod q) (I → ZMod q) ℂ :=
      fun b ↦ (K' b).submatrix ΨJ.symm ΨJ.symm
    have hK_kraus : IsKrausFamily K := (isKrausFamily_submatrix_equiv ΨJ K').mpr hK'_kraus
    let ρ : Matrix (Fin n → ZMod q) (Fin n → ZMod q) ℂ := ρ'.submatrix Ψ.symm Ψ.symm
    have hρ : ρ ∈ CodeDensityStates P := (mem_codeDensityStates_submatrix_equiv_iff Ψ P ρ').mp hρ'
    have hRec_lift (a : Fin m') :
        subsetLift (R' i) (Rec' a) = (subsetLift (R (φ i)) (Rec a)).submatrix Ψ Ψ :=
      (subsetLift_submatrix_arrowCongr φ (hR i) (Rec a)).symm
    have hK_lift (b : Fin m₀) : subsetLift J (K' b) = (subsetLift I (K b)).submatrix Ψ Ψ := by
      have h0 := subsetLift_submatrix_arrowCongr φ (rfl : I = J.map φ.toEmbedding) (K b)
      have hKb : (K b).submatrix ΨJ ΨJ = K' b := by ext x y; simp [K]
      rw [hKb] at h0; exact h0.symm
    have hρ_back : ρ.submatrix Ψ Ψ = ρ' := by ext x y; simp [ρ]
    calc krausApply (fun a ↦ subsetLift (R' i) (Rec' a))
            (krausApply (fun b ↦ subsetLift J (K' b)) ρ')
        = krausApply (fun a ↦ (subsetLift (R (φ i)) (Rec a)).submatrix Ψ Ψ)
            (krausApply (fun b ↦ (subsetLift I (K b)).submatrix Ψ Ψ) (ρ.submatrix Ψ Ψ)) := by
          simp_rw [hRec_lift, hK_lift, hρ_back]
      _ = krausApply (fun a ↦ (subsetLift (R (φ i)) (Rec a)).submatrix Ψ Ψ)
            ((krausApply (fun b ↦ subsetLift I (K b)) ρ).submatrix Ψ Ψ) :=
          congrArg _ (submatrix_krausApply_equiv Ψ.symm (fun b ↦ subsetLift I (K b)) ρ).symm
      _ = (krausApply (fun a ↦ subsetLift (R (φ i)) (Rec a))
            (krausApply (fun b ↦ subsetLift I (K b)) ρ)).submatrix Ψ Ψ :=
          (submatrix_krausApply_equiv Ψ.symm (fun a ↦ subsetLift (R (φ i)) (Rec a)) _).symm
      _ = ρ' := by rw [hRec_fix m₀ K hK_kraus ρ hρ, hρ_back]

private lemma isDisjointQuantumLRC_submatrix_equiv_iff {m n q : ℕ} [NeZero q] (r δ : ℕ)
    (φ : Fin m ≃ Fin n) (P : Matrix (Fin n → ZMod q) (Fin n → ZMod q) ℂ)
    (R : Fin n → Finset (Fin n)) (R' : Fin m → Finset (Fin m))
    (hR : ∀ i : Fin m, R (φ i) = (R' i).map φ.toEmbedding) :
    IsDisjointQuantumLRC r δ P R ↔
      IsDisjointQuantumLRC r δ
        (P.submatrix (Equiv.arrowCongr φ (Equiv.refl (ZMod q)))
          (Equiv.arrowCongr φ (Equiv.refl (ZMod q)))) R' := by
  have hR' : ∀ k : Fin n, R' (φ.symm k) = (R k).map φ.symm.toEmbedding := fun k ↦ by
    have hk := hR (φ.symm k); rw [Equiv.apply_symm_apply] at hk
    ext j; simp only [hk, mem_map_equiv, Equiv.symm_symm, Equiv.symm_apply_apply]
  have hdisj_iff :
      (∀ k₁ k₂ : Fin n, Disjoint (R k₁) (R k₂) ∨ R k₁ = R k₂) ↔
        (∀ i₁ i₂ : Fin m, Disjoint (R' i₁) (R' i₂) ∨ R' i₁ = R' i₂) := by
    refine ⟨fun h i₁ i₂ ↦ ?_, fun h k₁ k₂ ↦ ?_⟩
    · rcases h (φ i₁) (φ i₂) with hd | heq
      · left; rwa [hR i₁, hR i₂, Finset.disjoint_map] at hd
      · right; rw [hR i₁, hR i₂] at heq; exact Finset.map_injective φ.toEmbedding heq
    · rcases h (φ.symm k₁) (φ.symm k₂) with hd | heq
      · left; rwa [hR' k₁, hR' k₂, Finset.disjoint_map] at hd
      · right; rw [hR' k₁, hR' k₂] at heq; exact Finset.map_injective φ.symm.toEmbedding heq
  rw [isDisjointQuantumLRC_def, isDisjointQuantumLRC_def]
  refine and_congr ⟨isQuantumLRC_of_coordEquiv r δ φ hR, fun h' ↦ ?_⟩ hdisj_iff
  have hback := isQuantumLRC_of_coordEquiv r δ φ.symm hR' h'
  have hPeq :
      (P.submatrix (Equiv.arrowCongr φ (Equiv.refl (ZMod q)))
          (Equiv.arrowCongr φ (Equiv.refl (ZMod q)))).submatrix
        (Equiv.arrowCongr φ.symm (Equiv.refl (ZMod q)))
        (Equiv.arrowCongr φ.symm (Equiv.refl (ZMod q))) = P := by
    ext σ τ; simp only [submatrix_apply]; congr 1 <;> funext k <;> simp
  rwa [hPeq] at hback

/-- Transport of operational disjoint $(r,\delta)$-qLRC structure (`IsDisjointQuantumLRC`) between
an arbitrary recovery-set partition $R$ on `Fin n` and `uniformBlockRecoverySet s N` along any
aligned partition equivalence `e : Fin s × Fin N ≃ Fin n`. -/
theorem isDisjointQuantumLRC_blockPullback_iff {n s N q : ℕ} [NeZero q] (r δ : ℕ)
    (e : Fin s × Fin N ≃ Fin n)
    (P : Matrix (Fin n → ZMod q) (Fin n → ZMod q) ℂ)
    (R : Fin n → Finset (Fin n))
    (hR : ∀ ℓ r', R (e (ℓ, r')) = univ.image (fun x : Fin N ↦ e (ℓ, x))) :
    IsDisjointQuantumLRC r δ P R ↔
      IsDisjointQuantumLRC r δ (flattenProjector (blockPullback e P))
        (uniformBlockRecoverySet s N) := by
  let φ : Fin (s * N) ≃ Fin n := finProdFinEquiv.symm.trans e
  have hPeq :
      flattenProjector (blockPullback e P) =
        P.submatrix (Equiv.arrowCongr φ (Equiv.refl (ZMod q)))
          (Equiv.arrowCongr φ (Equiv.refl (ZMod q))) := by
    ext σ τ; simp only [flattenProjector_def, blockPullback_def, submatrix_apply]
    congr 1 <;> funext k <;> simp [φ]
  have hRφ : ∀ i : Fin (s * N), R (φ i) = (uniformBlockRecoverySet s N i).map φ.toEmbedding := by
    intro i
    have hi : φ i = e ((finProdFinEquiv.symm i).1, (finProdFinEquiv.symm i).2) := by simp [φ]
    rw [hi, hR]
    ext k
    simp only [mem_image, mem_univ, true_and, mem_map, mem_uniformBlockRecoverySet_iff,
      Equiv.toEmbedding_apply]
    refine ⟨fun ⟨x, hx⟩ ↦ ⟨finProdFinEquiv ((finProdFinEquiv.symm i).1, x), by simp, by
      simpa [φ] using hx⟩, fun ⟨j, hj, hk⟩ ↦ ⟨(finProdFinEquiv.symm j).2, ?_⟩⟩
    have hp : ((finProdFinEquiv.symm i).1, (finProdFinEquiv.symm j).2) = finProdFinEquiv.symm j :=
      Prod.ext hj.symm rfl
    rw [hp]
    exact hk
  rw [hPeq]
  exact isDisjointQuantumLRC_submatrix_equiv_iff r δ φ P R (uniformBlockRecoverySet s N) hRφ

/-! ### 5. Flat-Space Partition Formulations of Theorems 4 and 6 -/

/-- Flat-space **Theorem 4 (`\label{thm:puresing}`, Singleton-like bound)** for any disjoint
$(r,\delta)$-qLRC $(P, R)$ on `Fin n → ZMod q` aligned with a block partition equivalence
`e : Fin s × Fin (r + δ - 1) ≃ Fin n`:
$$K \le q^{n - 2(d-1) - 2\lfloor \frac{n-(d-1)}{r+\delta-1} \rfloor(\delta-1)}.$$ -/
theorem pure_disjoint_singleton_bound_of_partition {n s r δ q K d : ℕ} [NeZero q]
    {P : Matrix (Fin n → ZMod q) (Fin n → ZMod q) ℂ}
    {R : Fin n → Finset (Fin n)}
    (e : Fin s × Fin (r + δ - 1) ≃ Fin n)
    (hR : ∀ ℓ r', R (e (ℓ, r')) = univ.image (fun x : Fin (r + δ - 1) ↦ e (ℓ, x)))
    (hP : IsCodeProjector P K)
    (hglob : HasFlatGlobalDistanceAtLeast P d)
    (hLRC : IsDisjointQuantumLRC r δ P R)
    (hpure : IsPureDisjointQLRC (blockPullback e P) d δ)
    (hr : 1 ≤ r) (hδ : 1 ≤ δ) (hd1 : 1 ≤ d) (hdn : d ≤ n + 1) :
    (K : ℝ) ≤
      (q : ℝ) ^
        ((n : ℤ) - 2 * ((d : ℤ) - 1) -
          2 * (((n - (d - 1)) / (r + δ - 1) : ℕ) : ℤ) * ((δ : ℤ) - 1)) := by
  have hn : n = s * (r + δ - 1) := by
    simpa [Fintype.card_prod, Fintype.card_fin] using (Fintype.card_congr e).symm
  have hP' := (isCodeProjector_blockPullback_iff e P).mpr hP
  have hglob' := (hasGlobalDistanceAtLeast_blockPullback_iff e P).mpr hglob
  have hLRC' := (isDisjointQuantumLRC_blockPullback_iff r δ e P R hR).mp hLRC
  have hbound := pure_disjoint_singleton_bound_of_isDisjointQuantumLRC
    hP' hglob' hLRC' hpure hr hδ hd1 (hn ▸ hdn)
  rwa [← hn] at hbound

/-- Flat-space **Theorem 6 (`\label{thm:sing1}`, LP-based Singleton-like bound)** for any disjoint
$(r,\delta)$-qLRC $(P, R)$ on `Fin n → ZMod q` aligned with a block partition equivalence
`e : Fin s × Fin (r + δ - 1) ≃ Fin n` and minimum distance $d = t(r + \delta - 1) + \partial$
($1 \le \partial \le r + \delta - 1$, $t < s$). -/
theorem lp_singleton_bound_of_partition {n s r δ q K t rem : ℕ} [NeZero q]
    {P : Matrix (Fin n → ZMod q) (Fin n → ZMod q) ℂ}
    {R : Fin n → Finset (Fin n)}
    (e : Fin s × Fin (r + δ - 1) ≃ Fin n)
    (hR : ∀ ℓ r', R (e (ℓ, r')) = univ.image (fun x : Fin (r + δ - 1) ↦ e (ℓ, x)))
    (hP : IsCodeProjector P K)
    (hglob : HasFlatGlobalDistanceAtLeast P (t * (r + δ - 1) + rem))
    (hLRC : IsDisjointQuantumLRC r δ P R)
    (hpure : IsPureDisjointQLRC (blockPullback e P) (t * (r + δ - 1) + rem) δ)
    (hr : 1 ≤ r) (hδ : 1 ≤ δ) (hrem1 : 1 ≤ rem) (hremN : rem ≤ r + δ - 1)
    (hts : t < s) :
    (K : ℝ) ≤
      if δ ≤ rem then
        (q : ℝ) ^
          ((r : ℤ) * ((s : ℤ) - 2 * (t : ℤ)) -
            (s : ℤ) * ((δ : ℤ) - 1) + 2 * ((δ : ℤ) - (rem : ℤ)))
      else
        (q : ℝ) ^
          ((r : ℤ) * ((s : ℤ) - 2 * (t : ℤ)) - (s : ℤ) * ((δ : ℤ) - 1)) := by
  have hP' := (isCodeProjector_blockPullback_iff e P).mpr hP
  have hglob' := (hasGlobalDistanceAtLeast_blockPullback_iff e P).mpr hglob
  have hLRC' := (isDisjointQuantumLRC_blockPullback_iff r δ e P R hR).mp hLRC
  exact lp_singleton_bound_of_isDisjointQuantumLRC
    hP' hglob' hLRC' hpure hr hδ hrem1 hremN hts

end Papers.arxiv_2608_10922

end
end
