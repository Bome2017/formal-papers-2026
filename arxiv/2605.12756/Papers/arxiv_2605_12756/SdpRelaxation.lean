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

public import Papers.arxiv_2605_12756.GroupOrbits
public import Papers.arxiv_2605_12756.SoftmaxConvexity

import TauCeti.Analysis.Matrix.Sqrt

/-!
# Semidefinite Convex Relaxation and Group Reynolds Averaging

This module formalizes the Section 7 semidefinite convex relaxation of `arXiv:2605.12756`:

- Block Gram lift `sdpBlockMatrix`, feasible set `IsSDPFeasible`, and relaxation objective `sdpObj`.
- Convexity of the SDP feasible set and objective (`convex_isSDPFeasible`, `convexOn_sdpObj`).
- Relaxation lower bound (`isSDPFeasible_sdpBlockMatrix`, `sdpObj_sdpBlockMatrix_eq`) and exact
  tightness when `n + m ≤ d` (`exists_feasiblePair_of_isSDPFeasible`,
  `isSDPFeasible_iff_exists_sdpBlockMatrix`).
- Reynolds group-averaging theorem (`exists_commutant_isSDPFeasible_le_sdpObj`): averaging an
  SDP-feasible solution over the symmetry group `G` preserves SDP feasibility, does not increase
  `sdpObj`, and produces a bottom-right Gram block commuting with all `permMatrix g`.

## Main declarations

- `sdpBlockMatrix`, `IsSDPFeasible`, `sdpObj`, `sdpObj_eq_sum_ceSoftmaxFun`,
  `convex_isSDPFeasible`, `convexOn_sdpObj`, `isSDPFeasible_sdpBlockMatrix`,
  `sdpObj_sdpBlockMatrix_eq`, `exists_feasiblePair_of_isSDPFeasible`,
  `isSDPFeasible_iff_exists_sdpBlockMatrix`, `exists_commutant_isSDPFeasible_le_sdpObj`.

## Source correspondence

From `main.tex` (`arXiv:2605.12756`):
- Section 7, SDP convex relaxation: `sdpBlockMatrix`, `IsSDPFeasible`, `sdpObj`,
  `convex_isSDPFeasible`, `convexOn_sdpObj`, `isSDPFeasible_sdpBlockMatrix`,
  `sdpObj_sdpBlockMatrix_eq`, `exists_feasiblePair_of_isSDPFeasible`,
  `exists_commutant_isSDPFeasible_le_sdpObj`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_12756

open scoped Matrix Matrix.Norms.Frobenius MatrixOrder

/-! ### Semidefinite Convex Relaxation (Section 7) -/

section SDPRelaxation

/-- Block Gram lift `fromBlocks (Hᵀ * H) (Hᵀ * Wᵀ) (W * H) (W * Wᵀ)` of factors `(W, H)` into
`Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ`. -/
def sdpBlockMatrix {m d n : ℕ} (W : Matrix (Fin m) (Fin d) ℝ) (H : Matrix (Fin d) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  Matrix.fromBlocks (Hᵀ * H) (Hᵀ * Wᵀ) (W * H) (W * Wᵀ)
lemma sdpBlockMatrix_def {m d n : ℕ} (W : Matrix (Fin m) (Fin d) ℝ)
    (H : Matrix (Fin d) (Fin n) ℝ) :
    sdpBlockMatrix W H = Matrix.fromBlocks (Hᵀ * H) (Hᵀ * Wᵀ) (W * H) (W * Wᵀ) := rfl
@[simp, grind =] lemma sdpBlockMatrix_inl_inl {m d n : ℕ} (W : Matrix (Fin m) (Fin d) ℝ)
    (H : Matrix (Fin d) (Fin n) ℝ) (k₁ k₂ : Fin n) :
    sdpBlockMatrix W H (Sum.inl k₁) (Sum.inl k₂) = (Hᵀ * H) k₁ k₂ := rfl
@[simp, grind =] lemma sdpBlockMatrix_inl_inr {m d n : ℕ} (W : Matrix (Fin m) (Fin d) ℝ)
    (H : Matrix (Fin d) (Fin n) ℝ) (k : Fin n) (i : Fin m) :
    sdpBlockMatrix W H (Sum.inl k) (Sum.inr i) = (Hᵀ * Wᵀ) k i := rfl
@[simp, grind =] lemma sdpBlockMatrix_inr_inl {m d n : ℕ} (W : Matrix (Fin m) (Fin d) ℝ)
    (H : Matrix (Fin d) (Fin n) ℝ) (i : Fin m) (k : Fin n) :
    sdpBlockMatrix W H (Sum.inr i) (Sum.inl k) = (W * H) i k := rfl
@[simp, grind =] lemma sdpBlockMatrix_inr_inr {m d n : ℕ} (W : Matrix (Fin m) (Fin d) ℝ)
    (H : Matrix (Fin d) (Fin n) ℝ) (i₁ i₂ : Fin m) :
    sdpBlockMatrix W H (Sum.inr i₁) (Sum.inr i₂) = (W * Wᵀ) i₁ i₂ := rfl

/-- Feasibility predicate for the Section 7 semidefinite relaxation: `X.PosSemidef`, context Gram
trace `∑ k, X_{inl k, inl k} ≤ E_H`, and output Gram trace `∑ i, X_{inr i, inr i} ≤ E_W`. -/
def IsSDPFeasible {m n : ℕ} (E_W E_H : ℝ)
    (X : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ) : Prop :=
  X.PosSemidef ∧
    (∑ k : Fin n, X (Sum.inl k) (Sum.inl k) ≤ E_H) ∧
    (∑ i : Fin m, X (Sum.inr i) (Sum.inr i) ≤ E_W)
lemma isSDPFeasible_def {m n : ℕ} (E_W E_H : ℝ)
    (X : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ) :
    IsSDPFeasible E_W E_H X = (X.PosSemidef ∧
      (∑ k : Fin n, X (Sum.inl k) (Sum.inl k) ≤ E_H) ∧
      (∑ i : Fin m, X (Sum.inr i) (Sum.inr i) ≤ E_W)) := rfl
@[simp, grind =] lemma isSDPFeasible_iff {m n : ℕ} {E_W E_H : ℝ}
    {X : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ} :
    IsSDPFeasible E_W E_H X ↔ X.PosSemidef ∧
      (∑ k : Fin n, X (Sum.inl k) (Sum.inl k) ≤ E_H) ∧
      (∑ i : Fin m, X (Sum.inr i) (Sum.inr i) ≤ E_W) := Iff.rfl

/-- Semidefinite relaxation objective reading logits from the bottom-left `(Sum.inr, Sum.inl)`
block of `X`. -/
noncomputable def sdpObj {m n : ℕ} (Y : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ) : ℝ :=
  ∑ k : Fin n,
    crossEntropyLoss (Finset.univ.softmax (fun i ↦ X (Sum.inr i) (Sum.inl k))) (fun i ↦ Y i k)
lemma sdpObj_def {m n : ℕ} (Y : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ) :
    sdpObj Y X = ∑ k : Fin n,
      crossEntropyLoss (Finset.univ.softmax (fun i ↦ X (Sum.inr i) (Sum.inl k))) (fun i ↦ Y i k) :=
  rfl

/-- Rewriting `sdpObj Y X` in terms of `ceSoftmaxFun`. -/
theorem sdpObj_eq_sum_ceSoftmaxFun {m n : ℕ} (Y : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ) :
    sdpObj Y X =
      ∑ k : Fin n, ceSoftmaxFun (fun i ↦ Y i k) (fun i ↦ X (Sum.inr i) (Sum.inl k)) := by
  rw [sdpObj_def]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [crossEntropyLoss_def, ceSoftmaxFun_def]

/-- The SDP feasible set `{X | IsSDPFeasible E_W E_H X}` is convex. -/
theorem convex_isSDPFeasible {m n : ℕ} (E_W E_H : ℝ) :
    Convex ℝ {X : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ | IsSDPFeasible E_W E_H X} := by
  intro X₁ h₁ X₂ h₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, isSDPFeasible_iff] at h₁ h₂ ⊢
  refine ⟨(h₁.1.smul ha).add (h₂.1.smul hb), ?_, ?_⟩
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    calc a * ∑ k : Fin n, X₁ (Sum.inl k) (Sum.inl k) +
          b * ∑ k : Fin n, X₂ (Sum.inl k) (Sum.inl k)
        ≤ a * E_H + b * E_H :=
          add_le_add (mul_le_mul_of_nonneg_left h₁.2.1 ha) (mul_le_mul_of_nonneg_left h₂.2.1 hb)
      _ = (a + b) * E_H := by ring
      _ = E_H := by rw [hab, one_mul]
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    calc a * ∑ i : Fin m, X₁ (Sum.inr i) (Sum.inr i) +
          b * ∑ i : Fin m, X₂ (Sum.inr i) (Sum.inr i)
        ≤ a * E_W + b * E_W :=
          add_le_add (mul_le_mul_of_nonneg_left h₁.2.2 ha) (mul_le_mul_of_nonneg_left h₂.2.2 hb)
      _ = (a + b) * E_W := by ring
      _ = E_W := by rw [hab, one_mul]

/-- When every column of `Y` sums to `1`, `sdpObj Y` is convex on the space of block matrices. -/
theorem convexOn_sdpObj {m n : ℕ} {Y : Matrix (Fin m) (Fin n) ℝ}
    (hY : ∀ k : Fin n, ∑ i : Fin m, Y i k = 1) :
    ConvexOn ℝ Set.univ (sdpObj Y) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by simp [sdpObj_def]⟩
  · have hm : 0 < m := by
      by_contra hnm; have hm0 := Nat.eq_zero_of_not_pos hnm; subst hm0; simpa using hY ⟨0, hn⟩
    have hfun : sdpObj Y =
        ∑ k ∈ (Finset.univ : Finset (Fin n)), fun X ↦
          ceSoftmaxFun (fun i ↦ Y i k) (fun i ↦ X (Sum.inr i) (Sum.inl k)) := by
      ext X; rw [sdpObj_eq_sum_ceSoftmaxFun, Finset.sum_apply]
    rw [hfun]
    have hterm (k : Fin n) :
        ConvexOn ℝ Set.univ (fun X : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ ↦
          ceSoftmaxFun (fun i ↦ Y i k) (fun i ↦ X (Sum.inr i) (Sum.inl k))) := by
      let L : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ →ₗ[ℝ] (Fin m → ℝ) :=
        { toFun := fun X i ↦ X (Sum.inr i) (Sum.inl k)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      exact (convexOn_ceSoftmaxFun hm (hY k)).comp_linearMap L
    refine Finset.induction_on Finset.univ
      ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by simp⟩ fun k s hks ih ↦ ?_
    rw [Finset.sum_insert hks]
    exact (hterm k).add ih

/-- Every feasible factor pair `(W, H)` lifts to an SDP-feasible `sdpBlockMatrix W H`. -/
theorem isSDPFeasible_sdpBlockMatrix {m d n : ℕ} {E_W E_H : ℝ}
    {W : Matrix (Fin m) (Fin d) ℝ} {H : Matrix (Fin d) (Fin n) ℝ}
    (hfeas : IsFeasiblePair E_W E_H W H) :
    IsSDPFeasible E_W E_H (sdpBlockMatrix W H) := by
  let B : Matrix (Fin n ⊕ Fin m) (Fin d) ℝ :=
    Matrix.of fun p r ↦ Sum.elim (fun k ↦ H r k) (fun i ↦ W i r) p
  have hBB : sdpBlockMatrix W H = B * Bᴴ := by
    ext (k₁ | i₁) (k₂ | i₂) <;> simp [B, Matrix.mul_apply, Function.swap]
  rw [isSDPFeasible_iff]
  refine ⟨hBB ▸ Matrix.posSemidef_self_mul_conjTranspose B, ?_, ?_⟩
  · have htrH : ∑ k : Fin n, (Hᵀ * H) k k = ‖H‖ ^ 2 := by
      rw [frobenius_norm_sq_eq_sum_sq, Finset.sum_comm]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, sq]
    simpa [htrH] using hfeas.2
  · have htrW : ∑ i : Fin m, (W * Wᵀ) i i = ‖W‖ ^ 2 := by
      rw [frobenius_norm_sq_eq_sum_sq]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, sq]
    simpa [htrW] using hfeas.1

/-- `sdpObj Y (sdpBlockMatrix W H)` coincides with `layerPeeledObj Y W H`. -/
theorem sdpObj_sdpBlockMatrix_eq {m d n : ℕ} (Y : Matrix (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin m) (Fin d) ℝ) (H : Matrix (Fin d) (Fin n) ℝ) :
    sdpObj Y (sdpBlockMatrix W H) = layerPeeledObj Y W H := by
  simp [sdpObj_def, layerPeeledObj_def, softmaxCols_apply]

/-- Exact tightness of the SDP relaxation when `n + m ≤ d`: every `X` satisfying
`IsSDPFeasible E_W E_H X` factors as `X = sdpBlockMatrix W H` for a feasible pair `(W, H)`. -/
theorem exists_feasiblePair_of_isSDPFeasible {m d n : ℕ} (hd : n + m ≤ d) {E_W E_H : ℝ}
    {X : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ} (hX : IsSDPFeasible E_W E_H X) :
    ∃ (W : Matrix (Fin m) (Fin d) ℝ) (H : Matrix (Fin d) (Fin n) ℝ),
      IsFeasiblePair E_W E_H W H ∧ sdpBlockMatrix W H = X := by
  obtain ⟨hpsd, htrH, htrW⟩ := isSDPFeasible_iff.mp hX
  have hsqrt : CFC.sqrt X * (CFC.sqrt X)ᵀ = X := hpsd.sqrt_mul_transpose_sqrt
  let S : Matrix (Fin n ⊕ Fin m) (Fin (n + m)) ℝ :=
    (CFC.sqrt X).submatrix id finSumFinEquiv.symm
  let B : Matrix (Fin n ⊕ Fin m) (Fin d) ℝ :=
    Matrix.of fun p r ↦ if hr : r.1 < n + m then S p ⟨r.1, hr⟩ else 0
  have hBB : B * Bᵀ = X := by
    ext p q; rw [Matrix.mul_apply, ← hsqrt, Matrix.mul_apply]
    have hpad : (∑ r : Fin d, B p r * (Bᵀ) r q) = ∑ l : Fin (n + m), S p l * S q l := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hd)))]
      · rw [Finset.sum_image fun _ _ _ _ h ↦ Fin.castLE_injective hd h]
        exact Finset.sum_congr rfl fun l _ ↦ by simp [B, l.isLt]
      · intro r _ hr
        have hge : ¬ r.1 < n + m := fun hlt ↦
          hr (Finset.mem_image.mpr ⟨⟨r.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        simp [B, hge]
    exact hpad.trans (Fintype.sum_equiv finSumFinEquiv.symm _ _ fun _ ↦ rfl)
  let W : Matrix (Fin m) (Fin d) ℝ := Matrix.of fun i r ↦ B (Sum.inr i) r
  let H : Matrix (Fin d) (Fin n) ℝ := Matrix.of fun r k ↦ B (Sum.inl k) r
  have hblock : sdpBlockMatrix W H = X := by
    ext (k₁ | i₁) (k₂ | i₂) <;> simpa [W, H, Matrix.mul_apply] using congrFun (congrFun hBB _) _
  refine ⟨W, H, ⟨?_, ?_⟩, hblock⟩
  · have hWsq : ‖W‖ ^ 2 = ∑ i : Fin m, X (Sum.inr i) (Sum.inr i) := by
      rw [frobenius_norm_sq_eq_sum_sq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simpa [sdpBlockMatrix_inr_inr, Matrix.mul_apply, sq] using
        congrFun (congrFun hblock (Sum.inr i)) (Sum.inr i)
    exact hWsq ▸ htrW
  · have hHsq : ‖H‖ ^ 2 = ∑ k : Fin n, X (Sum.inl k) (Sum.inl k) := by
      rw [frobenius_norm_sq_eq_sum_sq, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simpa [sdpBlockMatrix_inl_inl, Matrix.mul_apply, sq] using
        congrFun (congrFun hblock (Sum.inl k)) (Sum.inl k)
    exact hHsq ▸ htrH

/-- When `n + m ≤ d`, `IsSDPFeasible E_W E_H X` holds iff `X` is the block Gram lift of a feasible
factor pair `(W, H)`. -/
theorem isSDPFeasible_iff_exists_sdpBlockMatrix {m d n : ℕ} (hd : n + m ≤ d) (E_W E_H : ℝ)
    (X : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ) :
    IsSDPFeasible E_W E_H X ↔
      ∃ (W : Matrix (Fin m) (Fin d) ℝ) (H : Matrix (Fin d) (Fin n) ℝ),
        IsFeasiblePair E_W E_H W H ∧ sdpBlockMatrix W H = X :=
  ⟨exists_feasiblePair_of_isSDPFeasible hd,
    fun ⟨_, _, hfeas, hX⟩ ↦ hX ▸ isSDPFeasible_sdpBlockMatrix hfeas⟩

/-- Reynolds group-averaging theorem for the Section 7 SDP relaxation: for any group `G`
enumerated by `enum : Fin n ≃ G` acting on `Fin m` and base vector `y` with `∑ i, y i = 1`,
every SDP-feasible `X` averages over `G` to an SDP-feasible `Xbar` with nonincreasing SDP
objective whose output Gram block `Xbar.toBlocks₂₂` commutes with `permMatrix g` for all `g : G`.
-/
theorem exists_commutant_isSDPFeasible_le_sdpObj {m n : ℕ} {G : Type*} [Group G]
    [MulAction G (Fin m)] (enum : Fin n ≃ G) {y : Fin m → ℝ} (hy : ∑ i : Fin m, y i = 1)
    {E_W E_H : ℝ} {X : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ}
    (hX : IsSDPFeasible E_W E_H X) :
    let Y : Matrix (Fin m) (Fin n) ℝ := (orbitMatrix (G := G) y).submatrix id enum
    ∃ Xbar : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ,
      IsSDPFeasible E_W E_H Xbar ∧ sdpObj Y Xbar ≤ sdpObj Y X ∧
        ∀ g : G, permMatrix g * Xbar.toBlocks₂₂ = Xbar.toBlocks₂₂ * permMatrix g := by
  intro Y
  let e_g (g : G) : Fin n ⊕ Fin m ≃ Fin n ⊕ Fin m :=
    Equiv.sumCongr (enum.trans ((Equiv.mulLeft g⁻¹).trans enum.symm)) (MulAction.toPerm g⁻¹)
  let T (g : G) : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ := X.submatrix (e_g g) (e_g g)
  have hT_feas (g : G) : IsSDPFeasible E_W E_H (T g) := by
    obtain ⟨hpsd, hH, hW⟩ := isSDPFeasible_iff.mp hX
    refine isSDPFeasible_iff.mpr ⟨hpsd.submatrix (e_g g), ?_, ?_⟩
    · have hsum : ∑ k : Fin n, T g (Sum.inl k) (Sum.inl k) =
          ∑ k : Fin n, X (Sum.inl k) (Sum.inl k) :=
        Fintype.sum_equiv (enum.trans ((Equiv.mulLeft g⁻¹).trans enum.symm))
          (fun k ↦ T g (Sum.inl k) (Sum.inl k)) (fun k ↦ X (Sum.inl k) (Sum.inl k)) fun _ ↦ rfl
      exact hsum ▸ hH
    · have hsum : ∑ i : Fin m, T g (Sum.inr i) (Sum.inr i) =
          ∑ i : Fin m, X (Sum.inr i) (Sum.inr i) :=
        Fintype.sum_equiv (MulAction.toPerm g⁻¹)
          (fun i ↦ T g (Sum.inr i) (Sum.inr i)) (fun i ↦ X (Sum.inr i) (Sum.inr i)) fun _ ↦ rfl
      exact hsum ▸ hW
  have hT_obj (g : G) : sdpObj Y (T g) = sdpObj Y X := by
    rw [sdpObj_def, sdpObj_def]
    let π : Fin n ≃ Fin n := enum.trans ((Equiv.mulLeft g⁻¹).trans enum.symm)
    refine Fintype.sum_equiv π _ _ fun k ↦ ?_
    have hz : (fun i : Fin m ↦ T g (Sum.inr i) (Sum.inl k)) =
        permActionVec g (fun i ↦ X (Sum.inr i) (Sum.inl (π k))) := rfl
    have hp : (fun i : Fin m ↦ Y i k) = permActionVec g (fun i ↦ Y i (π k)) := by
      ext i; simp [Y, π, permActionVec_apply, mul_inv_rev, mul_smul]
    rw [hz, hp, softmax_permActionVec, crossEntropyLoss_permActionVec]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Fin.pos (enum.symm 1))
  let w : Fin n → ℝ := fun _ ↦ (n : ℝ)⁻¹
  have hw_nn : ∀ t ∈ (Finset.univ : Finset (Fin n)), 0 ≤ w t := fun _ _ ↦ inv_nonneg.mpr hn_pos.le
  have hw_sum : ∑ t ∈ (Finset.univ : Finset (Fin n)), w t = 1 := by
    simp [w, Finset.sum_const, nsmul_eq_mul, hn_pos.ne']
  let Xbar : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ := ∑ t : Fin n, w t • T (enum t)
  have hXbar_feas : IsSDPFeasible E_W E_H Xbar :=
    (convex_isSDPFeasible E_W E_H).sum_mem hw_nn hw_sum fun t _ ↦ hT_feas (enum t)
  have hY_sum : ∀ k : Fin n, ∑ i : Fin m, Y i k = 1 := fun k ↦ by
    simpa [Y] using (sum_permActionVec (enum k) y).trans hy
  have hXbar_obj : sdpObj Y Xbar ≤ sdpObj Y X := by
    have hjensen := (convexOn_sdpObj hY_sum).map_sum_le hw_nn hw_sum
      fun t _ ↦ Set.mem_univ (T (enum t))
    have hrhs : ∑ t : Fin n, w t • sdpObj Y (T (enum t)) = sdpObj Y X := by
      simp_rw [hT_obj, smul_eq_mul, ← Finset.sum_mul, hw_sum, one_mul]
    exact hjensen.trans_eq hrhs
  refine ⟨Xbar, hXbar_feas, hXbar_obj, fun g ↦ Matrix.ext fun i j ↦ ?_⟩
  have hL : (permMatrix (m := m) g * Xbar.toBlocks₂₂) i j = Xbar.toBlocks₂₂ (g⁻¹ • i) j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (g⁻¹ • i)]
    · simp [permMatrix_apply]
    · intro r _ hr
      have hne : i ≠ g • r := fun h ↦ hr (inv_smul_eq_iff.mpr h).symm
      simp [permMatrix_apply, hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hR : (Xbar.toBlocks₂₂ * permMatrix (m := m) g) i j = Xbar.toBlocks₂₂ i (g • j) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (g • j)]
    · simp [permMatrix_apply]
    · intro r _ hr; simp [permMatrix_apply, hr]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hL, hR]
  simp only [Xbar, Matrix.toBlocks₂₂, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, ← Finset.mul_sum, w]
  congr 1
  exact Fintype.sum_equiv (enum.trans ((Equiv.mulLeft g).trans enum.symm)) _ _ fun t ↦ by
    simp [T, e_g, mul_inv_rev, mul_smul]

end SDPRelaxation

end Papers.arxiv_2605_12756
